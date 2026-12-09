module

public import PCSP45.F2Core.Ranks
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PCSP45.F2Core

open PCSP45.SpecGate PCSP45.Contracts
open scoped BigOperators

variable {s n m p t : ℕ}

theorem finset_sq_sum_le {α : Type*} (S : Finset α) (f : α → ℤ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℤ) * ∑ x ∈ S, f x ^ 2 := by
  have expand (x y : ℤ) : (x - y) ^ 2 = x ^ 2 + y ^ 2 - 2 * (x * y) := by
    simp only [sq, sub_mul, mul_sub]
    rw [mul_comm y x]
    omega
  have nonneg : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at nonneg
  rw [sq]
  omega

theorem finset_pow_two_sum_le {α : Type*} (S : Finset α) (f : α → ℤ) (k : ℕ) :
    (∑ x ∈ S, f x) ^ (2 ^ k) ≤ (S.card : ℤ) ^ (2 ^ k - 1) *
      ∑ x ∈ S, f x ^ (2 ^ k) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have he : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
    have hc : 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by omega
    calc
      _ = ((∑ x ∈ S, f x) ^ 2) ^ (2 ^ k) := by rw [he, pow_mul]
      _ ≤ ((S.card : ℤ) * ∑ x ∈ S, f x ^ 2) ^ (2 ^ k) :=
        pow_le_pow_left₀ (sq_nonneg _) (finset_sq_sum_le S f) _
      _ ≤ (S.card : ℤ) ^ (2 ^ k) *
          ((S.card : ℤ) ^ (2 ^ k - 1) * ∑ x ∈ S, (f x ^ 2) ^ (2 ^ k)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (ih (fun x => f x ^ 2))
          (pow_nonneg (Int.natCast_nonneg _) _)
      _ = _ := by simp only [← mul_assoc, ← pow_add, hc, ← pow_mul, ← he]

private abbrev Blocks {k : ℕ} (d : Fin k → ℕ) := (i : Fin k) → Cube (d i)

def mixedBlockDiff : (k : ℕ) → {dims : Fin k → ℕ} →
    (((i : Fin k) → Cube (dims i)) → Bool) →
    ((i : Fin k) → Cube (dims i)) → ((i : Fin k) → Cube (dims i)) → Bool
  | 0, _, f, _, _ => f (fun i => i.elim0)
  | k + 1, _, f, h, u => mixedBlockDiff k
      (fun z => rawDiff (h 0) (fun x => f (Fin.cons x z)) (u 0))
      (Fin.tail h) (Fin.tail u)

private theorem splitBlockSum {k : ℕ} {d : Fin (k + 1) → ℕ} (f : Blocks d → ℤ) :
    ∑ z, f z = ∑ x, ∑ y, f (Fin.cons x y) := by
  let e := Fin.consEquiv (fun i => Cube (d i))
  rw [← Fintype.sum_prod_type' (fun x y => f (Fin.cons x y))]
  exact (Fintype.sum_equiv e _ f (fun _ => rfl)).symm

private theorem cardBlocks {k : ℕ} (d : Fin k → ℕ) :
    Fintype.card (Blocks d) = 2 ^ ∑ i, d i := by
  simp [Blocks, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]

private theorem cardCube (k : ℕ) : Fintype.card (Cube k) = 2 ^ k := by
  simp

theorem block_cauchy_schwarz_bool (s : ℕ) (dims : Fin s → ℕ)
    (Φ T : ((i : Fin s) → Cube (dims i)) → Bool)
    (hd : ∀ h u, mixedBlockDiff s Φ h u = T h) :
    (∑ u, boolSign (Φ u)) ^ (2 ^ s) ≤
      ((2 : ℤ) ^ (∑ i, dims i)) ^ (2 ^ s - 1) * tensorBiasSum T := by
  classical
  induction s with
  | zero =>
    let z : Blocks dims := fun i => i.elim0
    have hzero : Φ z = T z := by simpa only [mixedBlockDiff] using hd z z
    simp only [pow_zero, pow_one, Nat.sub_self, one_mul, tensorBiasSum,
      Fintype.sum_subsingleton _ z, hzero, le_refl]
  | succ s ih =>
    let d : Fin s → ℕ := fun i => dims i.succ
    let X := Cube (dims 0)
    let Y := Blocks d
    let a : ℤ := 2 ^ dims 0
    let b : ℤ := 2 ^ ∑ i, d i
    let q : ℕ := 2 ^ s
    have ha : 0 ≤ a := pow_nonneg (by decide : (0 : ℤ) ≤ 2) _
    have hb : 0 ≤ b := pow_nonneg (by decide : (0 : ℤ) ≤ 2) _
    have hq : 0 < q := Nat.pow_pos (by decide)
    have hX : (Fintype.card X : ℤ) = a := by simp [X, a]
    have hY : (Fintype.card Y : ℤ) = b := by
      change (Fintype.card (Blocks d) : ℤ) = (2 : ℤ) ^ ∑ i, d i
      exact_mod_cast cardBlocks d
    let G (z : X × X) (y : Y) := rawDiff z.1 (fun x => Φ (Fin.cons x y)) z.2
    let H (z : X × X) : ℤ := ∑ y, boolSign (G z y)
    have hsplit : (∑ u, boolSign (Φ u)) = ∑ y : Y, ∑ x : X, boolSign (Φ (Fin.cons x y)) :=
      (splitBlockSum _).trans Finset.sum_comm
    have corr (y : Y) : (∑ x : X, boolSign (Φ (Fin.cons x y))) ^ 2 =
        ∑ z : X × X, boolSign (G z y) := by
      rw [Fintype.sum_prod_type]
      simpa only [biasSum, sumI_eq_univ_sum, G] using
        bias_sq_derivatives (fun x => Φ (Fin.cons x y))
    have hcs : (∑ u, boolSign (Φ u)) ^ 2 ≤ b * ∑ z, H z := by
      rw [hsplit]
      have hh := finset_sq_sum_le Finset.univ (fun y : Y => ∑ x : X, boolSign (Φ (Fin.cons x y)))
      simp only [Finset.card_univ, hY, corr] at hh
      exact hh.trans_eq (congrArg (b * ·) Finset.sum_comm)
    have hg (z : X × X) : H z ^ q ≤ b ^ (q - 1) *
        tensorBiasSum (fun h : Y => T (Fin.cons z.1 h)) := by
      apply ih d (G z)
      intro h u
      simpa only [mixedBlockDiff, Fin.tail_cons, Fin.cons_zero, G] using
        hd (Fin.cons z.1 h) (Fin.cons z.2 u)
    have hsum : (∑ z, H z ^ q) ≤ b ^ (q - 1) * (a * tensorBiasSum T) := by
      apply (Finset.sum_le_sum (fun z _ => hg z)).trans_eq
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hX, ← Finset.mul_sum]
      exact congrArg (fun w => b ^ (q - 1) * (a * w)) (splitBlockSum (fun h => boolSign (T h))).symm
    have hj : (∑ z, H z) ^ q ≤ (a * a) ^ (q - 1) * ∑ z, H z ^ q := by
      simpa only [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, hX] using
        finset_pow_two_sum_le Finset.univ H s
    have hpow : 2 ^ (s + 1) = 2 * q := by simp [q, pow_succ, Nat.mul_comm]
    have hdims : (2 : ℤ) ^ ∑ i, dims i = a * b := by
      exact (congrArg (fun z : ℕ => (2 : ℤ) ^ z) (Fin.sum_univ_succ dims)).trans (pow_add ..)
    have h₁ : q - 1 + (q - 1) + 1 = 2 * q - 1 := by omega
    have h₂ : q + (q - 1) = 2 * q - 1 := by omega
    calc
      _ = ((∑ u, boolSign (Φ u)) ^ 2) ^ q := by rw [hpow, pow_mul]
      _ ≤ (b * ∑ z, H z) ^ q := pow_le_pow_left₀ (sq_nonneg _) hcs _
      _ ≤ b ^ q * ((a * a) ^ (q - 1) * (b ^ (q - 1) * (a * tensorBiasSum T))) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (hj.trans (mul_le_mul_of_nonneg_left hsum (pow_nonneg (mul_nonneg ha ha) _)))
          (pow_nonneg hb _)
      _ = _ := by
        simp only [hdims, hpow, mul_pow]
        calc
          _ = (a ^ (q - 1) * a ^ (q - 1) * a ^ 1) *
              (b ^ q * b ^ (q - 1)) * tensorBiasSum T := by ring
          _ = _ := by simp only [← pow_add, h₁, h₂]

/- The independent increments can be averaged over translates of a single cube. -/

private def totalShift {n : ℕ} : (k : ℕ) → (Fin k → Cube n) → Cube n
  | 0, _ => vZero
  | k + 1, v => vAdd (v 0) (totalShift k (Fin.tail v))

private theorem mixedShift {k : ℕ} {d : Fin k → ℕ}
    (L : (i : Fin k) → Cube (d i) → Cube n) (lin : ∀ i, IsLinearMap (L i))
    (f : BoolOp n) (x : Cube n) (h u : Blocks d) :
    mixedBlockDiff k (fun z => f (vAdd x (totalShift k (fun i => L i (z i))))) h u =
      iterDiff k (fun i => L i (h i)) f (vAdd x (totalShift k (fun i => L i (u i)))) := by
  induction k generalizing f x with
  | zero => rfl
  | succ k ih =>
    let L' (i : Fin k) := L i.succ
    let x' := vAdd x (L 0 (u 0))
    have arg (a v w z : Cube n) : vAdd a (vAdd (vAdd v w) z) = vAdd (vAdd (vAdd a v) z) w := by
      rw [vAdd_assoc v w z, vAdd_comm w z, ← vAdd_assoc a v, ← vAdd_assoc]
    have eqn (z : Blocks (fun i : Fin k => d i.succ)) :
        rawDiff (h 0) (fun v => f (vAdd x (totalShift (k+1)
          (fun i => L i (Fin.cons (α := fun j => Cube (d j)) v z i))))) (u 0) =
        rawDiff (L 0 (h 0)) f (vAdd x' (totalShift k (fun i => L' i (z i)))) := by
      simp only [rawDiff, totalShift, Fin.cons_zero]
      rw [lin 0 (u 0) (h 0)]
      exact congrArg₂ xor (congrArg f (arg x (L 0 (u 0)) (L 0 (h 0)) _))
        (congrArg f (vAdd_assoc x (L 0 (u 0)) _).symm)
    change mixedBlockDiff k _ (Fin.tail h) (Fin.tail u) = _
    rw [funext eqn, ih (d := fun i => d i.succ) (L := L') (lin := fun i => lin i.succ), iterDiff_rawDiff]
    simp only [iterDiff, totalShift, x', L', vAdd_assoc]
    rfl

private theorem shiftBias {d : Fin s → ℕ} {D : ℕ} (hs : 2 ≤ s)
    (L : (i : Fin s) → Cube (d i) → Cube n) (lin : ∀ i, IsLinearMap (L i))
    (f : BoolOp n) (T : Blocks d → Bool)
    (der : ∀ h x, iterDiff s (fun i => L i (h i)) f x = T h)
    (rank : HasAnalyticRankGt (2 ^ s * (D + 2)) T) :
    (2 : ℤ) ^ (D + 2) * |∑ x, boolSign (f x)| < 2 ^ n := by
  classical
  let K : ℤ := 2 ^ (D + 2)
  let B : ℤ := 2 ^ ∑ i, d i
  let q : ℕ := 2 ^ s
  have hK : 0 < K := pow_pos (by decide : (0 : ℤ) < 2) _
  have hB : 0 < B := pow_pos (by decide : (0 : ℤ) < 2) _
  have hq : 0 < q := Nat.pow_pos (by decide)
  let g (x : Cube n) (u : Blocks d) := f (vAdd x (totalShift s (fun i => L i (u i))))
  have localBound (x : Cube n) : K * |∑ u, boolSign (g x u)| < B := by
    have h := block_cauchy_schwarz_bool s d (g x) T
      (fun h u => (mixedShift L lin f x h u).trans (der h _))
    have hr : K ^ q * tensorBiasSum T < B := by
      change ((2 : ℤ) ^ (D + 2)) ^ (2 ^ s) * tensorBiasSum T < B
      rw [← pow_mul, Nat.mul_comm (D + 2)]
      exact rank
    have evenPow (v : ℤ) : |v| ^ q = v ^ q := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
      change |v| ^ (2 ^ (l + 1)) = v ^ (2 ^ (l + 1))
      rw [pow_succ' (2 : ℕ), pow_abs_two_mul]
    apply (pow_lt_pow_iff_left₀ (mul_nonneg hK.le (abs_nonneg _)) hB.le hq.ne').mp
    rw [mul_pow, evenPow]
    calc
      _ ≤ K ^ q * (B ^ (q - 1) * tensorBiasSum T) := mul_le_mul_of_nonneg_left h (pow_nonneg hK.le _)
      _ = B ^ (q - 1) * (K ^ q * tensorBiasSum T) := by ac_rfl
      _ < B ^ (q - 1) * B := mul_lt_mul_of_pos_left hr (pow_pos hB _)
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hq]
  have mass : (∑ x, ∑ u, boolSign (g x u)) = B * ∑ x, boolSign (f x) := by
    rw [Finset.sum_comm]
    have each (u : Blocks d) : (∑ x, boolSign (g x u)) = ∑ x, boolSign (f x) := by
      simpa only [sumI_eq_univ_sum, g] using sumI_translate
        (totalShift s (fun i => L i (u i))) (fun x => boolSign (f x))
    simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Blocks d) : ℤ) = B := by
      change (Fintype.card (Blocks d) : ℤ) = (2 : ℤ) ^ ∑ i, d i
      exact_mod_cast cardBlocks d
    rw [hcard]
  have total : B * (K * |∑ x, boolSign (f x)|) < B * 2 ^ n := by
    calc
      _ = K * |∑ x, ∑ u, boolSign (g x u)| := by rw [mass, abs_mul, abs_of_pos hB]; ac_rfl
      _ ≤ K * ∑ x, |∑ u, boolSign (g x u)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hK.le
      _ = ∑ x, K * |∑ u, boolSign (g x u)| := Finset.mul_sum ..
      _ < ∑ _ : Cube n, B := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => localBound x)
      _ = B * 2 ^ n := by simp [mul_comm]
  exact lt_of_mul_lt_mul_left total hB.le

private def pushBits {k : ℕ} (e : Fin k → Fin n) (x : Cube k) : Cube n :=
  fun i => finsetXor Finset.univ (fun j => if e j = i then x j else false)

private theorem pushLinear {k : ℕ} (e : Fin k → Fin n) : IsLinearMap (pushBits e) := by
  intro u v
  funext i
  change finsetXor _ _ = xor (finsetXor _ _) (finsetXor _ _)
  rw [← finsetXor_xor]
  apply finsetXor_congr rfl
  intro j _
  by_cases h : e j = i <;> simp [h, vAdd]

private theorem pushAt {k : ℕ} {e : Fin k → Fin n} (he : Function.Injective e)
    (x : Cube k) (j : Fin k) : pushBits e x (e j) = x j := by
  simp only [pushBits, he.eq_iff, finsetXor_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem pushOutside {k : ℕ} {e : Fin k → Fin n} (x : Cube k) {i : Fin n}
    (h : ∀ j, e j ≠ i) : pushBits e x i = false := by simp [pushBits, h]

private theorem pushComp {k l : ℕ} {e : Fin k → Fin n} (he : Function.Injective e)
    (f : Fin l → Fin k) (x : Cube l) : pushBits e (pushBits f x) = pushBits (e ∘ f) x := by
  funext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [pushAt he]
    simp [pushBits, he.eq_iff]
  · exact (pushOutside (e := e) (pushBits f x) (fun j hj => hi ⟨j,hj⟩)).trans
      (pushOutside (e := e ∘ f) x (fun j hj => hi ⟨f j,hj⟩)).symm

private def RankWitness (s A R B : ℕ) : Prop :=
  ∀ (n : ℕ) (T : (Fin s → Cube n) → Bool), IsMultilinearForm T →
    (∀ r < R, ¬ HasEssentialPRLe r T) →
    ∃ (d : Fin s → ℕ) (e : (i : Fin s) → Fin (d i) → Fin n),
      (∀ i, d i ≤ B) ∧ (∀ i, Function.Injective (e i)) ∧
      (∀ i j, i ≠ j → ∀ u v, e i u ≠ e j v) ∧ HasAnalyticRankGt A (restrictTensor T e)

/- Apply the rank hypothesis in the coordinate space of the complement. A completion
there pulls back by projection and pays the deletion cost in the original space. -/
private theorem freshBlocks {A R B : ℕ} (hs : 2 ≤ s) (ar : RankWitness s A R B)
    (U : Finset (Fin n)) (T : (Fin s → Cube n) → Bool) (ml : IsMultilinearForm T)
    (high : ∀ r < R + s * U.card, ¬ HasEssentialPRLe r T) :
    ∃ (d : Fin s → ℕ) (e : (i : Fin s) → Fin (d i) → Fin n),
      (∀ i, d i ≤ B) ∧ (∀ i, Function.Injective (e i)) ∧ (∀ i j, e i j ∉ U) ∧
      (∀ i j, i ≠ j → ∀ u v, e i u ≠ e j v) ∧ HasAnalyticRankGt A (restrictTensor T e) := by
  classical
  let C := Uᶜ
  let q := C.equivFin
  let inc (i : Fin C.card) : Fin n := (q.symm i).val
  have inj : Function.Injective inc := Subtype.val_injective.comp q.symm.injective
  have outside (i) : inc i ∉ U := Finset.mem_compl.mp (q.symm i).property
  let proj (x : Cube n) : Cube C.card := fun i => x (inc i)
  have lin : IsLinearMap proj := fun _ _ => rfl
  have sectionEq (x : Cube n) : pushBits inc (proj x) = zeroOnSet U x := by
    funext i
    by_cases hi : i ∈ U
    · have miss (j : Fin C.card) : inc j ≠ i := by
        intro he
        exact outside j (he.symm ▸ hi)
      rw [pushOutside (e := inc) (proj x) miss]
      simp [zeroOnSet, hi]
    · let j := q ⟨i, Finset.mem_compl.mpr hi⟩
      have hj : inc j = i := by simp [j, inc]
      rw [← hj, pushAt inj]
      simp [proj, zeroOnSet, outside]
  let T' (x : Fin s → Cube C.card) := T (fun i => pushBits inc (x i))
  have ml' : IsMultilinearForm T' := multilinear_linear_comp ml (fun _ => pushLinear inc)
  have hsmall (r : ℕ) (hr : r < R) : ¬ HasEssentialPRLe r T' := by
    rintro ⟨M, mm, mr, agree⟩
    apply high (r + s * U.card) (by omega)
    apply epr_deletion_cost hs ml U
    refine ⟨fun x => M (fun i => proj (x i)), multilinear_linear_comp mm (fun _ => lin),
      partitionRank_linear_comp mr (A := fun _ => proj) (fun _ => lin), ?_⟩
    intro idx hidx
    let z (i : Fin s) := proj (stdBasis (idx i))
    change M z = T (fun i => zeroOnSet U (stdBasis (idx i)))
    simp_rw [← sectionEq]
    change M z = T' z
    by_cases hbad : ∃ i, idx i ∈ U
    · obtain ⟨i, hi⟩ := hbad
      have hz : z i = vZero := by
        funext j
        have hn : inc j ≠ idx i := fun h => outside j (h.symm ▸ hi)
        simp [z, proj, stdBasis, vZero, hn]
      rw [multilinear_zero_at mm hz, multilinear_zero_at ml' hz]
    · let idx' (i : Fin s) := q ⟨idx i, Finset.mem_compl.mpr (fun h => hbad ⟨i, h⟩)⟩
      have hi (i) : inc (idx' i) = idx i := by simp [idx', inc]
      have hinj : Function.Injective idx' := fun i j h => hidx <|
        (hi i).symm.trans ((congrArg inc h).trans (hi j))
      have hz : z = fun i => stdBasis (idx' i) := by
        funext i j
        change decide (inc j = idx i) = decide (j = idx' i)
        apply decide_eq_decide.mpr
        rw [← hi i, inj.eq_iff]
      rw [hz]
      exact agree idx' hinj
  obtain ⟨d,e,hd,hei,hdis,hr⟩ := ar C.card T' ml' hsmall
  refine ⟨d, fun i => inc ∘ e i, hd, fun i => inj.comp (hei i), fun i j => outside (e i j),
    fun i j hij u v h => hdis i j hij u v (inj h), ?_⟩
  have eqn : restrictTensor T' e = restrictTensor T (fun i => inc ∘ e i) := by
    funext x
    exact congrArg T (funext fun i => pushComp inj (e i) (x i))
  rwa [← eqn]

private def switchMap (b : Fin p) (label : Fin n → Fin p) (x : Cube n) (i : Fin n) : Fin p :=
  if x i then label i else b

private def rowInput (b : Fin p) (label : Fin n → Fin p) (y : Cube p) (x : Cube n) : Cube n :=
  fun i => y (switchMap b label x i)

private theorem unaryDegree (g : Bool → Bool) (i : Fin n) :
    HasDegLe 1 (fun x : Cube n => g (x i)) := by
  have eqn : (fun x : Cube n => g (x i)) =
      addF (fun _ => g false) (fun x => (xor (g false) (g true)) && x i) := by
    funext x
    change g (x i) = xor (g false) ((xor (g false) (g true)) && x i)
    cases x i <;> cases g false <;> cases g true <;> rfl
  rw [eqn]
  apply degree_add (degree_const _)
  cases xor (g false) (g true)
  · simpa using (degree_const (m := n) (d := 1) false)
  · simpa using degree_coord i

private theorem rowDegree {d : ℕ} {P : BoolOp n} (hp : HasDegLe d P)
    (b : Fin p) (label : Fin n → Fin p) (y : Cube p) :
    HasDegLe d (fun x => P (rowInput b label y x)) :=
  degree_affine_comp hp _ (fun i => unaryDegree (fun v => y (if v then label i else b)) i)

private def agreeAt (z : Cube m) (table : Cube n → Cube m) (x : Cube n) : Bool :=
  finsetProd Finset.univ (fun i => decide (table x i = z i))

private theorem agreeIff (z : Cube m) (table : Cube n → Cube m) (x : Cube n) :
    agreeAt z table x = true ↔ table x = z := by
  simp [agreeAt, finsetProd, funext_iff]

private theorem agreeDegree {d : ℕ} (z : Cube m) (table : Cube n → Cube m)
    (hd : ∀ j, HasDegLe d (fun x => table x j)) :
    HasDegLe (m * d) (agreeAt z table) := by
  have coord (i : Fin m) : HasDegLe d (fun x => decide (table x i = z i)) := by
    have eqn (v : Bool) : decide (v = z i) = xor (!(z i)) v := by
      cases z i <;> cases v <;> rfl
    simp_rw [eqn]
    exact degree_add (degree_const _) (hd i)
  change HasDegLe (m * d) (fun x => finsetProd Finset.univ (fun i => decide (table x i = z i)))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    degree_finsetProd Finset.univ (fun i x => decide (table x i = z i))
      (fun _ => d) (fun i _ => coord i)

private def rowMask (b : Fin p) (slots : Fin s → Fin p) (y : Cube p) : Bool :=
  decide (∀ i, y (slots i) ≠ y b)

private theorem paddedSlots {S : Finset (Fin p)} (hn : S.Nonempty) (hs : S.card ≤ s) :
    ∃ slots : Fin s → Fin p, ∀ i, i ∈ S ↔ ∃ j, slots j = i := by
  classical
  obtain ⟨c, hc⟩ := hn
  let e := S.equivFin.symm
  let slots (i : Fin s) : Fin p := if h : i.val < S.card then (e ⟨i.val,h⟩).val else c
  refine ⟨slots, fun i => ⟨fun hi => ?_, ?_⟩⟩
  · let j := S.equivFin ⟨i,hi⟩
    refine ⟨j.castLE hs, ?_⟩
    change (if h : j.val < S.card then (e ⟨j.val,h⟩).val else c) = i
    split
    · exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨i,hi⟩)
    next h => exact False.elim (h j.isLt)
  · rintro ⟨j, rfl⟩
    unfold slots
    split
    · exact (e _).property
    · exact hc

private theorem xorFilter {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P]
    (f : α → Bool) :
    finsetXor (S.filter P) f = finsetXor S (fun i => if P i then f i else false) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hfilter : j ∉ S.filter P := fun h => hj (Finset.mem_filter.mp h).1
    rw [Finset.filter_insert, finsetXor_insert hj]
    by_cases hp : P j
    · simp only [hp, ↓reduceIte, finsetXor_insert hfilter, ih]
    · simp only [hp, ↓reduceIte, Bool.false_xor, ih]

private theorem xorWitness {α : Type*} {S : Finset α} {f : α → Bool}
    (h : finsetXor S f = true) : ∃ j ∈ S, f j = true := by
  by_contra hn
  have he : finsetXor S f = finsetXor S (fun _ => false) := by
    apply finsetXor_congr rfl
    intro j hj
    cases hh : f j
    · rfl
    · exact False.elim (hn ⟨j, hj, hh⟩)
  simp [he] at h

private theorem monomialDetected (b : Fin p) (y : Fin m → Cube p) (w : Cube m)
    (P : BoolOp p) (hd : HasDegLe s P) (hz : P vZero = false)
    (hc : ∀ x, P (vAdd x vOne) = P x)
    (hit : finsetXor Finset.univ (fun j => w j && P (y j)) = true) :
    ∃ slots : Fin s → Fin p, finsetXor Finset.univ (fun j => w j && rowMask b slots (y j)) = true := by
  classical
  let dif (z : Cube p) : Cube p := fun i => xor (z i) (z b)
  have norm (z : Cube p) : P (dif z) = P z := by
    cases hb : z b
    · exact congrArg P (funext (fun i => by simp [dif, hb]))
    · rw [← hc z]
      exact congrArg P (funext (fun i => by simp [dif, hb, vAdd, vOne]))
  let ok (S : Finset (Fin p)) (j : Fin m) := ∀ i ∈ S, y j i ≠ y j b
  have expand (j : Fin m) : P (y j) = finsetXor Finset.univ
      (fun S : Finset (Fin p) => if ok S j then anfCoeff P S else false) := by
    rw [← norm, ← anf_involution P (dif (y j))]
    have powers : (Finset.univ.filter (fun i => dif (y j) i = true)).powerset =
        Finset.univ.filter (fun S => ok S j) := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i hi
        have he := (Finset.mem_filter.mp (h hi)).2
        intro eqn
        simp [dif, eqn] at he
      · intro h i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hn := h i hi
        cases h₁ : y j i <;> cases h₂ : y j b <;> simp_all [dif]
    rw [powers, xorFilter]
  let term (j : Fin m) (S : Finset (Fin p)) := w j && (if ok S j then anfCoeff P S else false)
  have hit' : finsetXor Finset.univ (fun S => finsetXor Finset.univ (fun j => term j S)) = true := by
    rw [← finsetXor_comm]
    simpa only [term, finsetXor_and_const_left, ← expand] using hit
  obtain ⟨S, _, hS⟩ := xorWitness hit'
  have active : anfCoeff P S = true := by
    obtain ⟨j, _, hj⟩ := xorWitness hS
    by_cases h : ok S j <;> simp [term, h] at hj
    exact hj.2
  have hn : S.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have h0 : indSet (∅ : Finset (Fin p)) = vZero := by funext i; simp [indSet, vZero]
    simp [he, anfCoeff, h0, hz] at active
  obtain ⟨slots, rangeEq⟩ := paddedSlots hn (hd S active)
  refine ⟨slots, ?_⟩
  refine Eq.trans ?_ hS
  apply finsetXor_congr rfl
  intro j _
  have ho : ok S j ↔ ∀ i, y j (slots i) ≠ y j b := by
    constructor
    · exact fun h i => h _ ((rangeEq _).mpr ⟨i,rfl⟩)
    · intro h i hi
      obtain ⟨v,rfl⟩ := (rangeEq i).mp hi
      exact h v
  by_cases h : ok S j
  · simp [term, h, active, rowMask, ho.mp h]
  · have off : rowMask b slots (y j) = false := decide_eq_false (fun hv => h (ho.mpr hv))
    simp only [term, h, ↓reduceIte, off]

private def coeffs (χ : Cube m) (tag : Fin m → Cube t) (mask : Cube m) : Cube t :=
  fun h => finsetXor Finset.univ (fun j => (χ j && tag j h) && mask j)

private def changeTable (tag : Fin m → Cube t) (y : Fin m → Cube p)
    (E : Fin t → BoolOp p) : Cube m :=
  fun j => finsetXor Finset.univ (fun h => tag j h && E h (y j))

private theorem detectSlots (b : Fin p) (tag : Fin m → Cube t) (y : Fin m → Cube p)
    (E : Fin t → BoolOp p) (hE : ∀ h, HasDegLe s (E h) ∧ E h vZero = false ∧
      ∀ z, E h (vAdd z vOne) = E h z)
    (χ : Cube m) (det : dotF2 χ (changeTable tag y E) = true) :
    ∃ slots : Fin s → Fin p, ∃ h, coeffs χ tag (fun j => rowMask b slots (y j)) h = true := by
  have det' : finsetXor Finset.univ (fun h => finsetXor Finset.univ
      (fun j => (χ j && tag j h) && E h (y j))) = true := by
    rw [finsetXor_comm]
    simpa only [Bool.and_assoc, finsetXor_and_const_left] using
      (show finsetXor Finset.univ (fun j => χ j && finsetXor Finset.univ
        (fun h => tag j h && E h (y j))) = true from det)
  obtain ⟨h, _, hh⟩ := xorWitness det'
  obtain ⟨slots, hs⟩ := monomialDetected b y (fun j => χ j && tag j h) (E h)
    (hE h).1 (hE h).2.1 (hE h).2.2 hh
  exact ⟨slots,h,hs⟩

private def polarCombination (lam : Cube t) (V : Fin t → BoolOp n) (x : Fin s → Cube n) : Bool :=
  finsetXor Finset.univ (fun h => lam h && polar s (V h) x)

private theorem combinationML (lam : Cube t) (V : Fin t → BoolOp n)
    (hd : ∀ h, HasDegLe s (V h)) : IsMultilinearForm (polarCombination (s := s) lam V) := by
  refine multilinear_finsetXor Finset.univ (fun h xs => lam h && polar s (V h) xs) ?_
  intro h _
  cases lam h
  · simp [IsMultilinearForm]
  · simpa using polar_isMultilinear s (V h) (hd h)

private def switchTable (P : Fin m → BoolOp n) (y : Fin m → Cube p) (b : Fin p)
    (label : Fin n → Fin p) (x : Cube n) : Cube m := fun j => P j (rowInput b label (y j) x)

private theorem iterWeighted (k : ℕ) (v : Fin k → Cube n) (P : Fin m → BoolOp n)
    (w : Cube m) (x : Cube n) :
    iterDiff k v (fun z => dotF2 w (fun j => P j z)) x =
      finsetXor Finset.univ (fun j => w j && iterDiff k v (P j) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [iterDiff, rawDiff, ih, ← finsetXor_xor]
    apply finsetXor_congr rfl
    intro j _
    cases w j <;> simp

private theorem iterAffine {k : ℕ} (v : Fin k → Cube n) (A L : Cube n → Cube m)
    (h : ∀ x u, A (vAdd x u) = vAdd (A x) (L u)) (f : BoolOp m) (x : Cube n) :
    iterDiff k v (fun z => f (A z)) x = iterDiff k (fun i => L (v i)) f (A x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [iterDiff, rawDiff, ih, h]

private theorem phaseDerivative {d : Fin s → ℕ} (e : (i : Fin s) → Fin (d i) → Fin n)
    (b : Fin p) (slots : Fin s → Fin p) (label : Fin n → Fin p)
    (assigned : ∀ i j, label (e i j) = slots i)
    (P : Fin m → BoolOp n) (V : Fin t → BoolOp n) (tag : Fin m → Cube t)
    (y : Fin m → Cube p) (χ : Cube m) (deg : ∀ j, HasDegLe s (P j))
    (top : ∀ j v, polar s (P j) v = polarCombination (tag j) V v)
    (h : Blocks d) (x : Cube n) :
    iterDiff s (fun i => pushBits (e i) (h i))
      (fun z => dotF2 χ (switchTable P y b label z)) x =
      restrictTensor (polarCombination (coeffs χ tag (fun j => rowMask b slots (y j))) V) e h := by
  classical
  let v (i : Fin s) := pushBits (e i) (h i)
  let mask (j : Fin m) := rowMask b slots (y j)
  have each (j : Fin m) :
      iterDiff s v (fun z => P j (rowInput b label (y j) z)) x =
        (mask j && polar s (P j) v) := by
    let A := rowInput b label (y j)
    let L (u : Cube n) : Cube n := fun i => (xor (y j (label i)) (y j b)) && u i
    have aff (z u : Cube n) : A (vAdd z u) = vAdd (A z) (L u) := by
      funext i
      have toggle (g : Bool → Bool) (a c : Bool) :
          g (xor a c) = xor (g a) ((xor (g true) (g false)) && c) := by
        cases a <;> cases c <;>
          simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] <;>
          cases g false <;> cases g true <;> rfl
      exact toggle (fun on => y j (if on then label i else b)) (z i) (u i)
    have scale (i : Fin s) : L (v i) = if y j (slots i) ≠ y j b then v i else vZero := by
      funext k
      by_cases hk : ∃ z, e i z = k
      · obtain ⟨z,rfl⟩ := hk
        have bit (a c w : Bool) : ((xor a c) && w) = (if a ≠ c then w else false) := by
          cases a <;> cases c <;> cases w <;> rfl
        change ((xor (y j (label (e i z))) (y j b)) && v i (e i z)) = _
        rw [assigned i z, bit]
        by_cases hb : y j (slots i) ≠ y j b
        · simp [hb]
        · simp [hb, vZero]
      · have hz : v i k = false := pushOutside _ (fun z he => hk ⟨z,he⟩)
        by_cases hb : y j (slots i) ≠ y j b <;> simp [L, hz, hb, vZero]
    rw [iterAffine v A L aff, iterDiff_eq_polar _ (deg j)]
    by_cases hm : ∀ i, y j (slots i) ≠ y j b
    · have on : mask j = true := decide_eq_true hm
      have dirs : (fun i => L (v i)) = v := by
        funext i
        have hsi := scale i
        simp [hm i] at hsi
        exact hsi
      rw [dirs, on, Bool.true_and]
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp hm
      have hz : L (v i) = vZero := by
        have hsi := scale i
        simp [hi] at hsi
        exact hsi
      have off : mask j = false := decide_eq_false hm
      rw [multilinear_zero_at (polar_isMultilinear s _ (deg j)) (x := fun l => L (v l)) hz,
        off, Bool.false_and]
  change iterDiff s v (fun z => dotF2 χ (fun j => P j (rowInput b label (y j) z))) x =
    polarCombination (coeffs χ tag mask) V v
  rw [iterWeighted]
  simp_rw [each, top]
  unfold polarCombination coeffs
  let term (j : Fin m) (i : Fin t) := ((χ j && tag j i) && mask j) && polar s (V i) v
  have transpose : finsetXor Finset.univ (fun j => finsetXor Finset.univ (term j)) =
      finsetXor Finset.univ (fun i => (finsetXor Finset.univ
        (fun j => (χ j && tag j i) && mask j)) && polar s (V i) v) := by
    rw [finsetXor_comm]
    exact finsetXor_congr rfl (fun i _ => finsetXor_and_const_right _ _ _)
  rw [← transpose]
  dsimp only [term]
  apply finsetXor_congr rfl
  intro j _
  cases χ j <;> cases mask j <;> simp

private theorem putLabels {d : Fin s → ℕ} {U : Finset (Fin n)}
    (e : (i : Fin s) → Fin (d i) → Fin n) (outside : ∀ i j, e i j ∉ U)
    (dis : ∀ i j, i ≠ j → ∀ u v, e i u ≠ e j v)
    (label : Fin n → Fin p) (slots : Fin s → Fin p) {B : ℕ} (size : ∀ i, d i ≤ B) :
    ∃ (W : Finset (Fin n)) (l : Fin n → Fin p),
      U ⊆ W ∧ W.card ≤ U.card + s * B ∧ (∀ j ∈ U, l j = label j) ∧
      ∀ l' : Fin n → Fin p, (∀ j ∈ W, l' j = l j) → ∀ i j, l' (e i j) = slots i := by
  classical
  let group (i : Fin s) := Finset.univ.image (e i)
  let S := Finset.univ.biUnion group
  let l (j : Fin n) := if h : ∃ i, j ∈ group i then slots h.choose else label j
  have mem (i) (j) : e i j ∈ group i := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hS : S.card ≤ s * B := by
    have card (i) : (group i).card ≤ B := (Finset.card_image_le.trans
      (show (Finset.univ : Finset (Fin (d i))).card ≤ B by simpa using size i))
    simpa [S] using Finset.card_biUnion_le_card_mul Finset.univ group B (fun i _ => card i)
  refine ⟨U ∪ S,l,Finset.subset_union_left, (Finset.card_union_le ..).trans
    (Nat.add_le_add_left hS _), ?_, ?_⟩
  · intro j hj
    have h : ¬ ∃ i, j ∈ group i := by
      rintro ⟨i, hi⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact outside i k hj
    simp [l, h]
  · intro l' agree i j
    have hm : e i j ∈ S := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem i j⟩
    rw [agree _ (Finset.mem_union_right _ hm)]
    unfold l
    split
    next h =>
      apply congrArg slots
      by_contra hn
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h.choose_spec
      exact dis _ _ hn k j hk
    next h => exact False.elim (h ⟨i,mem i j⟩)

private theorem reserveAll {α : Type*} [DecidableEq α] (C : Finset α)
    (U₀ : Finset (Fin n)) (l₀ : Fin n → Fin p) (K : ℕ)
    (Good : α → (Fin n → Fin p) → Prop)
    (step : ∀ c ∈ C, ∀ (U : Finset (Fin n)) (l : Fin n → Fin p),
      U.card ≤ U₀.card + C.card * K →
      ∃ (W : Finset (Fin n)) (l' : Fin n → Fin p), U ⊆ W ∧ W.card ≤ U.card + K ∧
        (∀ j ∈ U, l' j = l j) ∧ ∀ L, (∀ j ∈ W, L j = l' j) → Good c L) :
    ∃ L : Fin n → Fin p, (∀ j ∈ U₀, L j = l₀ j) ∧ ∀ c ∈ C, Good c L := by
  classical
  have aux (S : Finset α) (hS : S ⊆ C) :
      ∃ (U : Finset (Fin n)) (l : Fin n → Fin p), U₀ ⊆ U ∧
        U.card ≤ U₀.card + S.card * K ∧ (∀ j ∈ U₀, l j = l₀ j) ∧
        ∀ L, (∀ j ∈ U, L j = l j) → ∀ c ∈ S, Good c L := by
    induction S using Finset.induction_on with
    | empty => exact ⟨U₀,l₀,Finset.Subset.rfl,by simp,fun _ _ => rfl,by simp⟩
    | insert c S hc ih =>
      have sub : S ⊆ C := (Finset.subset_insert _ _).trans hS
      obtain ⟨U,l,h₀,hsize,hl,good⟩ := ih sub
      obtain ⟨W,l',hu,hw,hold,hnew⟩ := step c (hS (Finset.mem_insert_self ..)) U l
        (hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_card sub)) _))
      refine ⟨W,l',h₀.trans hu, ?_,fun j hj => (hold j (h₀ hj)).trans (hl j hj), ?_⟩
      · rw [Finset.card_insert_of_notMem hc, Nat.add_mul, Nat.one_mul]
        omega
      · intro L hL a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hnew L hL
        · exact good L (fun j hj => (hL j (hu hj)).trans (hold j hj)) a ha'
  obtain ⟨_,l,_,_,hl,good⟩ := aux C Finset.Subset.rfl
  exact ⟨l,hl,good l (fun _ _ => rfl)⟩

private theorem fourierHits (table : Cube n → Cube m) (z δ : Cube m) (D : ℕ)
    (density : (2 : ℤ) ^ n ≤ 2 ^ D * (Finset.univ.filter (fun x => table x = z)).card)
    (bound : ∀ χ, dotF2 χ δ = true →
      (2 : ℤ) ^ (D+2) * |∑ x, boolSign (dotF2 χ (table x))| < 2 ^ n) :
    ∃ x, table x = vAdd z δ := by
  classical
  let count (v : Cube m) : ℤ := ∑ x : Cube n, if table x = v then 1 else 0
  let H (χ : Cube m) : ℤ := ∑ x, boolSign (dotF2 χ (table x))
  let sign (v χ : Cube m) := boolSign (dotF2 χ v)
  let K : ℤ := 2 ^ (D+2)
  have hK : 0 ≤ K := pow_nonneg (by decide : (0 : ℤ) ≤ 2) _
  have transform (χ : Cube m) : (∑ v, count v * boolSign (dotF2 χ v)) = H χ := by
    simp only [count, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp [ite_mul]
  have inv (v : Cube m) : (∑ χ, H χ * sign v χ) = (2 : ℤ) ^ m * count v := by
    simpa only [transform, sign, dotF2_comm v] using fourier_inversion_cube count v
  have est (χ : Cube m) : K * (H χ * sign z χ - H χ * sign (vAdd z δ) χ) ≤ 2 * 2 ^ n := by
    cases hc : dotF2 χ δ
    · simp only [sign, dotF2_add_right, hc, Bool.xor_false, sub_self, mul_zero]
      exact mul_nonneg (by decide) (pow_nonneg (by decide) _)
    · have h := (bound χ hc).le
      change K * |H χ| ≤ (2 : ℤ)^n at h
      have hp := mul_le_mul_of_nonneg_left (le_abs_self (H χ)) hK
      have hn := mul_le_mul_of_nonneg_left (neg_le_abs (H χ)) hK
      rw [mul_neg] at hn
      have side (v : Cube m) :
          -(K * |H χ|) ≤ K * (H χ * sign v χ) ∧ K * (H χ * sign v χ) ≤ K * |H χ| := by
        cases hv : dotF2 χ v <;> simp [sign, hv, boolSign] <;> omega
      obtain ⟨_,up⟩ := side z
      obtain ⟨lo,_⟩ := side (vAdd z δ)
      rw [mul_sub]
      omega
  by_contra hmiss
  have zero : count (vAdd z δ) = 0 := by
    have h (x : Cube n) : table x ≠ vAdd z δ := fun hh => hmiss ⟨x,hh⟩
    simp [count, h]
  have reduced : K * count z ≤ 2 * (2 : ℤ)^n := by
    apply le_of_mul_le_mul_left (a := (2 : ℤ)^m) _ (pow_pos (by decide) _)
    calc
      _ = K * ((∑ χ, H χ * sign z χ) - ∑ χ, H χ * sign (vAdd z δ) χ) := by
        rw [inv, inv, zero, mul_zero, sub_zero, mul_left_comm]
      _ = ∑ χ, K * (H χ * sign z χ - H χ * sign (vAdd z δ) χ) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ _ : Cube m, 2 * (2 : ℤ)^n := Finset.sum_le_sum (fun χ _ => est χ)
      _ = _ := by simp
  have mass : (2 : ℤ)^n ≤ 2 ^ D * count z := by
    simpa only [count, Finset.sum_boole] using density
  have hpos : 0 < (2 : ℤ)^n := pow_pos (by decide) _
  have scale : K * count z = 4 * ((2 : ℤ)^D * count z) := by
    dsimp only [K]
    rw [pow_add]
    change ((2 : ℤ)^D * 4) * count z = _
    ac_rfl
  rw [scale] at reduced
  omega

private theorem basisPair (i : Fin t) (v : Cube t) :
    finsetXor Finset.univ (fun h => stdBasis i h && v h) = v i := by
  have he (h : Fin t) : (stdBasis i h && v h) = if h = i then v h else false := by
    by_cases hh : h = i <;> simp [stdBasis, hh]
  simp only [he, finsetXor_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- One substitution lifts all prescribed complement-invariant changes of table. -/
theorem th_simultaneous_lift (s : ℕ) : ThSimultaneousLiftStmt s := by
  classical
  intro hs ar p a t hp
  let I := (Fin a ⊕ Fin t) × Cube p
  let m := Fintype.card I
  let key := Fintype.equivFin I
  let ty (j : Fin m) : Fin a ⊕ Fin t := (key.symm j).1
  let row (j : Fin m) : Cube p := (key.symm j).2
  let tag (j : Fin m) : Cube t := (ty j).elim (fun _ => vZero) stdBasis
  let D := m * s
  let A := 2 ^ s * (D + 2)
  obtain ⟨R,B,hAR⟩ := ar A
  let K := s * B
  refine ⟨R + s * (D + 2 ^ m * K), ?_⟩
  intro n F V hF hV high π₀ E hE
  by_cases trivialChange : ∀ h y, E h y = false
  · exact ⟨π₀,fun _ => rfl,fun h y => by rw [trivialChange, Bool.xor_false]⟩
  let b : Fin p := ⟨0,by omega⟩
  let P (j : Fin m) : BoolOp n := (ty j).elim F V
  have deg (j) : HasDegLe s (P j) := by
    cases hj : ty j with
    | inl i => simpa [P, hj] using degree_mono (hF i) (Nat.sub_le s 1)
    | inr h => simpa [P, hj] using (hV h).2
  have top (j : Fin m) (v : Fin s → Cube n) :
      polar s (P j) v = polarCombination (tag j) V v := by
    cases hj : ty j with
    | inl i =>
      simp only [P, tag, hj, Sum.elim_inl, polarCombination, vZero, Bool.false_and, finsetXor_false]
      exact polar_eq_false_of_deg_lt (hF i) (by omega) v
    | inr h =>
      exact (by simpa only [P, tag, hj, Sum.elim_inr, polarCombination] using
        (basisPair h (fun l => polar s (V l) v)).symm)
  let z : Cube m := fun j => minor (P j) π₀ (row j)
  let δ := changeTable tag row E
  let tab := switchTable P row b
  have degreeTable (l : Fin n → Fin p) : HasDegLe D (agreeAt z (tab l)) :=
    agreeDegree z _ (fun j => rowDegree (deg j) b l (row j))
  have on : tab π₀ vOne = z := by
    funext j
    exact congrArg (P j) (funext (fun i => by simp [rowInput, switchMap, vOne]))
  obtain ⟨x₀,hx₀,hwt⟩ := anf_sparse_nonvanishing (degreeTable π₀)
    ⟨vOne,(agreeIff ..).mpr on⟩
  let U₀ := Finset.univ.filter (fun i : Fin n => x₀ i = true)
  let C := Finset.univ.filter (fun χ : Cube m => dotF2 χ δ = true)
  have hcard : C.card ≤ 2 ^ m := by
    simpa only [Finset.card_univ, cardCube] using
      (Finset.card_le_card (Finset.filter_subset (fun χ : Cube m => dotF2 χ δ = true) Finset.univ))
  let Good (χ : Cube m) (l : Fin n → Fin p) :=
    (2 : ℤ) ^ (D+2) * |∑ x, boolSign (dotF2 χ (tab l x))| < 2 ^ n
  obtain ⟨l,base,small⟩ := reserveAll C U₀ π₀ K Good (by
    intro χ hχ U old hsize
    obtain ⟨slots, hlam⟩ := detectSlots b tag row E hE χ (Finset.mem_filter.mp hχ).2
    let lam := coeffs χ tag (fun j => rowMask b slots (row j))
    let T : (Fin s → Cube n) → Bool := polarCombination lam V
    have ml : IsMultilinearForm T := combinationML lam V (fun h => (hV h).2)
    have hU : U.card ≤ D + 2 ^ m * K := hsize.trans <| Nat.add_le_add hwt
      (Nat.mul_le_mul_right _ hcard)
    have rank : ∀ r < R + s * U.card, ¬ HasEssentialPRLe r T := fun r hr =>
      high lam hlam r (hr.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left s hU) R))
    obtain ⟨d,e,hsize',_,hfree,hdis,hr⟩ := freshBlocks (A := A) (R := R) (B := B) hs hAR U T ml rank
    obtain ⟨W,new,hsub,hw,hold,assigned⟩ := putLabels e hfree hdis old slots hsize'
    refine ⟨W,new,hsub,hw,hold,fun L hL => ?_⟩
    exact shiftBias hs (fun i => pushBits (e i)) (fun i => pushLinear (e i))
      (fun x => dotF2 χ (tab L x)) (restrictTensor T e)
      (phaseDerivative e b slots L (assigned L hL) P V tag row χ deg top) hr)
  have original : tab l x₀ = z := by
    apply Eq.trans _ ((agreeIff ..).mp hx₀)
    funext j
    apply congrArg (P j)
    funext i
    by_cases hi : x₀ i = true
    · have h := base i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      simp [rowInput, switchMap, hi, h]
    · simp [rowInput, switchMap, hi]
  have dens := anf_density_lower_bound (degreeTable l) ⟨x₀,(agreeIff ..).mpr original⟩
  have mass : (2 : ℤ) ^ n ≤ 2 ^ D * (Finset.univ.filter (fun x => tab l x = z)).card := by
    simp only [agreeIff] at dens
    exact_mod_cast dens
  obtain ⟨x,hx⟩ := fourierHits (tab l) z δ D mass
    (fun χ hc => small χ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))
  refine ⟨switchMap b l x, ?_, ?_⟩
  · intro i
    funext y
    have h := congrFun hx (key (Sum.inl i,y))
    change F i (rowInput b l y x) = F i (fun j => y (π₀ j))
    simpa [tab, switchTable, z, δ, changeTable, tag, ty, row, P, minor, vAdd, vZero] using h
  · intro h y
    have he := congrFun hx (key (Sum.inr h,y))
    change V h (rowInput b l y x) = xor (V h (fun j => y (π₀ j))) (E h y)
    simpa [tab, switchTable, z, δ, changeTable, tag, ty, row, P, minor, vAdd,
      basisPair] using he

end PCSP45.F2Core
