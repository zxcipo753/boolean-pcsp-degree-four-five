module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.Quartic.F2Tools

@[expose] public section

namespace PCSP45.Quartic

open PCSP45.SpecGate PCSP45.Contracts
open scoped BigOperators

def pfaffian {n : ℕ} (B : Cube n → Cube n → Bool) (xs : Fin 4 → Cube n) : Bool :=
  xor (xor (B (xs 0) (xs 1) && B (xs 2) (xs 3))
           (B (xs 0) (xs 2) && B (xs 1) (xs 3)))
      (B (xs 0) (xs 3) && B (xs 1) (xs 2))

def quadOfAlt {n : ℕ} (B : Cube n → Cube n → Bool) (x : Cube n) : Bool :=
  finsetXor Finset.univ (fun p : Fin n × Fin n =>
    decide (p.1 < p.2) && B (stdBasis p.1) (stdBasis p.2) && x p.1 && x p.2)

private theorem xorSucc {m : ℕ} (f : Fin (m + 1) → Bool) :
    finsetXor Finset.univ f = xor (f 0) (finsetXor Finset.univ (fun i : Fin m => f i.succ)) := by
  apply b2z_inj
  simpa only [b2z_finsetXor, b2z_xor] using Fin.sum_univ_succ (fun i => b2z (f i))

private theorem xorEquiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → Bool) :
    finsetXor Finset.univ (fun a => f (e a)) = finsetXor Finset.univ f := by
  apply b2z_inj
  simpa only [b2z_finsetXor] using e.sum_comp (fun b => b2z (f b))

/-- Group ordered pairs into diagonal entries and two-element swap orbits. -/
private theorem xorPairs {n : ℕ} (f : Fin n → Fin n → Bool) :
    finsetXor Finset.univ (fun p : Fin n × Fin n => f p.1 p.2) =
      xor (finsetXor Finset.univ (fun i => f i i))
        (finsetXor Finset.univ (fun p : Fin n × Fin n =>
          if p.1 < p.2 then xor (f p.1 p.2) (f p.2 p.1) else false)) := by
  let D (p : Fin n × Fin n) := if p.2 = p.1 then f p.1 p.1 else false
  let U (p : Fin n × Fin n) := if p.1 < p.2 then f p.1 p.2 else false
  let L (p : Fin n × Fin n) := if p.1 < p.2 then f p.2 p.1 else false
  have hd : finsetXor Finset.univ D = finsetXor Finset.univ (fun i => f i i) := by
    apply b2z_inj
    simp only [b2z_finsetXor, Fintype.sum_prod_type, D]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hs : finsetXor Finset.univ (fun p : Fin n × Fin n => L p.swap) = finsetXor Finset.univ L :=
    xorEquiv (Equiv.prodComm (Fin n) (Fin n)) L
  calc
    _ = finsetXor Finset.univ (fun p => xor (D p) (xor (U p) (L p.swap))) := by
      apply finsetXor_congr
      rintro ⟨i, j⟩ _
      rcases lt_trichotomy i j with h | rfl | h
      · simp [D, U, L, h, h.ne', h.not_gt]
      · simp [D, U, L]
      · simp [D, U, L, h, h.ne, h.not_gt]
    _ = xor (finsetXor Finset.univ (fun i => f i i))
          (finsetXor Finset.univ (fun p => xor (U p) (L p))) := by
      simp only [finsetXor_xor, hd, hs]
    _ = _ := by
      apply congrArg (xor _)
      apply finsetXor_congr
      intro p _
      by_cases h : p.1 < p.2 <;> simp [U, L, h]

private theorem bilinSymm {n : ℕ} {B : Cube n → Cube n → Bool} (hB : IsBilin B)
    (ha : ∀ x, B x x = false) (x y : Cube n) : B x y = B y x := by
  have h := ha (vAdd x y)
  rw [hB.1, hB.2, hB.2, ha, ha] at h
  cases hx : B x y <;> cases hy : B y x <;> simp_all

theorem degree_quadOfAlt {n : ℕ} (B : Cube n → Cube n → Bool) : HasDegLe 2 (quadOfAlt B) := by
  unfold quadOfAlt
  apply degree_finsetXor
  intro p _
  cases decide (p.1 < p.2) && B (stdBasis p.1) (stdBasis p.2)
  · simpa using (degree_false (n := n) (d := 2))
  · simpa using degree_mul (degree_var p.1) (degree_var p.2)

private theorem polarPairBits (b a c d e : Bool) :
    xor (xor (b && xor a d && xor c e) (b && a && c))
        (xor (b && d && e) false) = xor (b && a && e) (b && d && c) := by
  decide +revert

private theorem polarPair {n : ℕ} (b : Bool) (i j : Fin n) (x y : Cube n) :
    polar 2 (fun z => b && z i && z j) ![x, y] =
      xor (b && x i && y j) (b && y i && x j) := by
  simpa [polar, iterDiff, rawDiff, vZero, vAdd] using
    polarPairBits b (x i) (x j) (y i) (y j)

theorem polar2_quadOfAlt {n : ℕ} (B : Cube n → Cube n → Bool) (hB : IsBilin B)
    (halt : ∀ x, B x x = false) : ∀ x y, polar 2 (quadOfAlt B) ![x, y] = B x y := by
  intro x y
  let c (i j : Fin n) := B (stdBasis i) (stdBasis j)
  let f (i j : Fin n) := c i j && x i && y j
  have he : B x y = finsetXor Finset.univ (fun p : Fin n × Fin n => f p.1 p.2) := by
    calc
      B x y = matBilin (bilinMatrix B) x y := congrFun₂ (bilin_eq_matBilin hB) x y
      _ = _ := by
        apply b2z_inj
        simp only [matBilin, b2z_z2b, b2z_finsetXor, Fintype.sum_prod_type, f, c,
          b2z_and, bilinMatrix, cubeToVec]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hdiag : finsetXor Finset.univ (fun i => f i i) = false := by simp [f, c, halt]
  rw [he, xorPairs, hdiag, Bool.false_xor]
  unfold quadOfAlt
  rw [polar_finsetXor]
  apply finsetXor_congr
  rintro ⟨i, j⟩ _
  rw [polarPair]
  by_cases h : i < j
  · have hc : c j i = c i j := bilinSymm hB halt _ _
    simp only [h, decide_true, Bool.true_and, ite_true, f, hc]
    apply b2z_inj
    simp only [b2z_xor, b2z_and]
    ring
  · simp [h]

theorem polar4_quadOfAlt_mul {n : ℕ} (B₁ B₂ : Cube n → Cube n → Bool)
    (h₁ : IsBilin B₁) (ha₁ : ∀ x, B₁ x x = false)
    (h₂ : IsBilin B₂) (ha₂ : ∀ x, B₂ x x = false) (xs : Fin 4 → Cube n) :
    polar 4 (fun x => quadOfAlt B₁ x && quadOfAlt B₂ x) xs =
      xor (xor (xor (B₁ (xs 0) (xs 1) && B₂ (xs 2) (xs 3))
                    (B₂ (xs 0) (xs 1) && B₁ (xs 2) (xs 3)))
               (xor (B₁ (xs 0) (xs 2) && B₂ (xs 1) (xs 3))
                    (B₂ (xs 0) (xs 2) && B₁ (xs 1) (xs 3))))
          (xor (B₁ (xs 0) (xs 3) && B₂ (xs 1) (xs 2))
               (B₂ (xs 0) (xs 3) && B₁ (xs 1) (xs 2))) := by
  rw [polar4_mul_quadratics (degree_quadOfAlt _) (degree_quadOfAlt _)]
  simp only [polar2_quadOfAlt B₁ h₁ ha₁, polar2_quadOfAlt B₂ h₂ ha₂, Bool.xor_assoc]

theorem pfaffian_xor {n : ℕ} (B₁ B₂ : Cube n → Cube n → Bool)
    (h₁ : IsBilin B₁) (ha₁ : ∀ x, B₁ x x = false)
    (h₂ : IsBilin B₂) (ha₂ : ∀ x, B₂ x x = false) (xs : Fin 4 → Cube n) :
    pfaffian (fun x y => xor (B₁ x y) (B₂ x y)) xs =
      xor (xor (pfaffian B₁ xs) (pfaffian B₂ xs))
          (polar 4 (fun x => quadOfAlt B₁ x && quadOfAlt B₂ x) xs) := by
  rw [polar4_quadOfAlt_mul B₁ B₂ h₁ ha₁ h₂ ha₂]
  apply b2z_inj
  simp only [pfaffian, b2z_xor, b2z_and]
  ring

private theorem bilinXor {n : ℕ} {B C : Cube n → Cube n → Bool}
    (hb : IsBilin B) (hc : IsBilin C) : IsBilin (fun x y => xor (B x y) (C x y)) := by
  constructor
  · intro x y z
    dsimp only
    rw [hb.1, hc.1]
    apply b2z_inj
    simp only [b2z_xor]
    abel
  · intro x y z
    dsimp only
    rw [hb.2, hc.2]
    apply b2z_inj
    simp only [b2z_xor]
    abel

private theorem xorCollect (a b c d : Bool) :
    xor a (xor b d) = xor (xor (xor a b) c) (xor c d) := by decide +revert

theorem combine_pfaffians {n k : ℕ} (B : Fin k → Cube n → Cube n → Bool)
    (hB : ∀ i, IsBilin (B i)) (halt : ∀ i x, B i x x = false) :
    ∃ (Btot : Cube n → Cube n → Bool) (G P : Fin k → BoolOp n),
      IsBilin Btot ∧ (∀ x, Btot x x = false) ∧
      (∀ i, HasDegLe 2 (G i) ∧ HasDegLe 2 (P i)) ∧
      ∀ xs, finsetXor Finset.univ (fun i => pfaffian (B i) xs) =
        xor (pfaffian Btot xs) (finsetXor Finset.univ (fun i => polar 4 (fun x => G i x && P i x) xs)) := by
  induction k with
  | zero =>
    exact ⟨fun _ _ => false, Fin.elim0, Fin.elim0, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
      fun _ => rfl, fun i => i.elim0, fun xs => by simp [pfaffian]⟩
  | succ k ih =>
    obtain ⟨C, G, P, hc, ha, hd, he⟩ := ih (fun i => B i.succ) (fun i => hB i.succ)
      (fun i => halt i.succ)
    refine ⟨fun x y => xor (B 0 x y) (C x y), Fin.cons (quadOfAlt (B 0)) G,
      Fin.cons (quadOfAlt C) P, bilinXor (hB 0) hc, fun x => by simp [halt, ha], ?_, ?_⟩
    · exact Fin.cases (by simpa using And.intro (degree_quadOfAlt (B 0)) (degree_quadOfAlt C))
        (fun i => by simpa using hd i)
    · intro xs
      simp only [xorSucc, Fin.cons_zero, Fin.cons_succ, he,
        pfaffian_xor (B 0) C (hB 0) (halt 0) hc ha]
      exact xorCollect ..

private theorem elemBasis {m s : ℕ} (idx : Fin s → Fin m) (hi : Function.Injective idx) :
    polar s (elemSym s) (fun i => stdBasis (idx i)) = true := by
  let T := Finset.univ.image idx
  have ht : T ∈ (Finset.univ : Finset (Fin m)).powersetCard s := by
    simp [T, Finset.mem_powersetCard, Finset.card_image_of_injective _ hi]
  rw [polar_stdBasis_eq_anfCoeff degree_elemSym idx hi]
  change anfCoeff (elemSym s) T = true
  rw [funext (elemSym_eq_finsetXor (n := m) s), anfCoeff_finsetXor]
  calc
    _ = finsetXor (Finset.univ.powersetCard s) (fun a => if a = T then true else false) := by
      apply finsetXor_congr
      intro a _
      by_cases h : a = T
      · subst a
        simp [anfCoeff_monoEval]
      · simp [anfCoeff_monoEval, h, Ne.symm h]
    _ = true := by rw [finsetXor_ite_eq, ite_eq_left ht]

private def elemPair {m : ℕ} (x y : Cube m) := polar 2 (elemSym 2) ![x, y]

private theorem elemPair_bilin {m : ℕ} : IsBilin (elemPair (m := m)) := by
  apply (isMultilinearForm_toForm2_iff _).mp
  have he : toForm2 (elemPair (m := m)) = polar 2 (elemSym 2) := by
    funext xs
    apply congrArg (polar 2 (elemSym 2))
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact polar_isMultilinear degree_elemSym

private theorem elemPair_alt {m : ℕ} (x : Cube m) : elemPair x x = false :=
  polar_isAlternating (elemSym 2) (by decide : 2 ≤ 2) ![x, x] 0 1 (by decide) rfl

private theorem elemPair_basis {m : ℕ} (i j : Fin m) (h : i ≠ j) :
    elemPair (stdBasis i) (stdBasis j) = true := by
  let p : Fin 2 → Fin m := ![i, j]
  have hi : Function.Injective p := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [p, Ne.symm h]
  have he : (fun k => stdBasis (p k)) = ![stdBasis i, stdBasis j] := by
    funext k
    fin_cases k <;> rfl
  rw [elemPair, ← he]
  exact elemBasis p hi

private def parityPair {m : ℕ} (x y : Cube m) :=
  xor (finsetXor Finset.univ x && finsetXor Finset.univ y) (dotF2 x y)

private theorem parityPair_bilin {m : ℕ} : IsBilin (parityPair (m := m)) := by
  have hp (x y : Cube m) :
      finsetXor Finset.univ (vAdd x y) = xor (finsetXor Finset.univ x) (finsetXor Finset.univ y) :=
    finsetXor_xor _ _ _
  constructor
  · intro x y z
    simp only [parityPair, hp, dotF2_vAdd_left]
    apply b2z_inj
    simp only [b2z_xor, b2z_and]
    ring
  · intro x y z
    simp only [parityPair, hp, dotF2_vAdd_right]
    apply b2z_inj
    simp only [b2z_xor, b2z_and]
    ring

theorem polar2_elemSym2_eq {m : ℕ} (x y : Cube m) :
    polar 2 (elemSym 2) ![x, y] =
      xor (finsetXor Finset.univ x && finsetXor Finset.univ y) (dotF2 x y) := by
  change elemPair x y = parityPair x y
  have hp (i : Fin m) : finsetXor Finset.univ (stdBasis i) = true := by
    calc
      _ = dotF2 vOne (stdBasis i) := by simp only [dotF2, vOne, Bool.true_and]
      _ = true := dotF2_stdBasis_right _ _
  have hm : bilinMatrix (elemPair (m := m)) = bilinMatrix parityPair := by
    funext i j
    unfold bilinMatrix
    apply congrArg b2z
    by_cases h : i = j
    · subst j
      rw [elemPair_alt, parityPair, hp, dotF2_stdBasis_left]
      simp [stdBasis]
    · rw [elemPair_basis i j h, parityPair, hp, hp, dotF2_stdBasis_left]
      simp [stdBasis, h]
  rw [bilin_eq_matBilin elemPair_bilin, bilin_eq_matBilin parityPair_bilin, hm]

private theorem pfaffian_multi {n : ℕ} {B : Cube n → Cube n → Bool} (hb : IsBilin B) :
    IsMultilinearForm (pfaffian B) := by
  intro i xs x y
  fin_cases i <;> apply b2z_inj <;>
    simp [pfaffian, Function.update, hb.1, hb.2] <;> ring

private theorem pfaffian_alt {n : ℕ} {B : Cube n → Cube n → Bool}
    (hb : IsBilin B) (ha : ∀ x, B x x = false) : IsAlternatingForm (pfaffian B) := by
  have hs := bilinSymm hb ha
  intro xs i j hij he
  have pair01 (h : xs 0 = xs 1) : pfaffian B xs = false := by
    unfold pfaffian; rw [h, ha]; simp [Bool.and_comm]
  have pair02 (h : xs 0 = xs 2) : pfaffian B xs = false := by
    unfold pfaffian; rw [h, ha, hs (xs 1) (xs 2)]; simp [Bool.and_comm]
  have pair03 (h : xs 0 = xs 3) : pfaffian B xs = false := by
    unfold pfaffian; rw [h, ha, hs (xs 3) (xs 1), hs (xs 2) (xs 3)]; simp [Bool.and_comm]
  have pair12 (h : xs 1 = xs 2) : pfaffian B xs = false := by
    unfold pfaffian; rw [h, ha]; simp [Bool.and_comm]
  have pair13 (h : xs 1 = xs 3) : pfaffian B xs = false := by
    unfold pfaffian; rw [h, ha, hs (xs 2) (xs 3)]; simp [Bool.and_comm]
  have pair23 (h : xs 2 = xs 3) : pfaffian B xs = false := by
    unfold pfaffian; rw [h, ha]; simp [Bool.and_comm]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => exact (hij rfl).elim
  | ⟨0, _⟩, ⟨1, _⟩ => exact pair01 he
  | ⟨1, _⟩, ⟨0, _⟩ => exact pair01 he.symm
  | ⟨0, _⟩, ⟨2, _⟩ => exact pair02 he
  | ⟨2, _⟩, ⟨0, _⟩ => exact pair02 he.symm
  | ⟨0, _⟩, ⟨3, _⟩ => exact pair03 he
  | ⟨3, _⟩, ⟨0, _⟩ => exact pair03 he.symm
  | ⟨1, _⟩, ⟨2, _⟩ => exact pair12 he
  | ⟨2, _⟩, ⟨1, _⟩ => exact pair12 he.symm
  | ⟨1, _⟩, ⟨3, _⟩ => exact pair13 he
  | ⟨3, _⟩, ⟨1, _⟩ => exact pair13 he.symm
  | ⟨2, _⟩, ⟨3, _⟩ => exact pair23 he
  | ⟨3, _⟩, ⟨2, _⟩ => exact pair23 he.symm

theorem polar4_elemSym4_eq_pfaffian {m : ℕ} (xs : Fin 4 → Cube m) :
    polar 4 (elemSym 4) xs = pfaffian (fun x y => polar 2 (elemSym 2) ![x, y]) xs := by
  refine congrFun (f := polar 4 (elemSym 4)) (g := pfaffian elemPair) ?_ xs
  apply alternating_ext_stdBasis (polar_isMultilinear degree_elemSym) (pfaffian_multi elemPair_bilin)
    (polar_isAlternating _ (by decide)) (pfaffian_alt elemPair_bilin elemPair_alt)
  intro idx hi
  rw [elemBasis idx hi]
  simp (disch := exact hi.ne (by decide)) [pfaffian, elemPair_basis]

private theorem pullPair_bilin {n m : ℕ} {A : Cube n → Cube m} (ha : SpecGate.IsLinearMap A) :
    IsBilin (fun x y => elemPair (A x) (A y)) := by
  constructor
  · intro x y z
    dsimp only
    rw [ha, elemPair_bilin.1]
  · intro x y z
    dsimp only
    rw [ha, elemPair_bilin.2]

theorem polar4_elemSym4_linear {n m : ℕ} (A : Fin m → Cube n) (xs : Fin 4 → Cube n) :
    polar 4 (fun x => elemSym 4 (fun j => dotF2 (A j) x)) xs =
      pfaffian (fun x y => polar 2 (elemSym 2) ![linMapOfMatrix A x, linMapOfMatrix A y]) xs := by
  exact (polar_comp_linear (isLinearMap_linMapOfMatrix A) 4 (elemSym 4) xs).trans
    (polar4_elemSym4_eq_pfaffian _)

theorem polar4_colorMask_elemSym4_eq_pfaffian {n : ℕ} (C : Finset (Fin n)) :
    ∃ B : Cube n → Cube n → Bool, IsBilin B ∧ (∀ x, B x x = false) ∧
      ∀ xs, polar 4 (fun x => elemSym 4 (fun i => if i ∈ C then x i else false)) xs = pfaffian B xs := by
  let A (x : Cube n) : Cube n := fun i => if i ∈ C then x i else false
  have ha : SpecGate.IsLinearMap A := by
    intro x y
    funext i
    by_cases h : i ∈ C <;> simp [A, vAdd, h]
  exact ⟨fun x y => elemPair (A x) (A y), pullPair_bilin ha, fun x => elemPair_alt (A x),
    fun xs => (polar_comp_linear ha 4 (elemSym 4) xs).trans (polar4_elemSym4_eq_pfaffian _)⟩

/-- Adding the tail parity to both new coordinates makes the new plane orthogonal to the tail. -/
private theorem shiftBits (a b c d s t q : Bool) :
    xor ((xor (xor a s) (xor (xor b s) s)) && (xor (xor c t) (xor (xor d t) t)))
        (xor ((xor a s) && (xor c t)) (xor ((xor b s) && (xor d t)) q)) =
      xor (xor (a && d) (b && c)) (xor (s && t) q) := by decide +revert

private theorem shiftPair {m : ℕ} (a b c d : Bool) (x y : Cube m) :
    parityPair
      (Fin.cons (xor a (finsetXor Finset.univ x)) (Fin.cons (xor b (finsetXor Finset.univ x)) x))
      (Fin.cons (xor c (finsetXor Finset.univ y)) (Fin.cons (xor d (finsetXor Finset.univ y)) y)) =
      xor (xor (a && d) (b && c)) (parityPair x y) := by
  simp only [parityPair, dotF2, xorSucc, Fin.cons_zero, Fin.cons_succ]
  exact shiftBits ..

private theorem matrixCons {n m : ℕ} (v : Cube n) (A : Fin m → Cube n) (x : Cube n) :
    linMapOfMatrix (Fin.cons v A) x = Fin.cons (dotF2 v x) (linMapOfMatrix A x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [linMapOfMatrix]

private theorem pairedRows {n r : ℕ} (u v : Fin r → Cube n) :
    ∃ (m : ℕ) (A : Fin m → Cube n), m = 2 * r ∧ ∀ x y,
      parityPair (linMapOfMatrix A x) (linMapOfMatrix A y) =
        finsetXor Finset.univ (fun k =>
          xor (dotF2 (u k) x && dotF2 (v k) y) (dotF2 (v k) x && dotF2 (u k) y)) := by
  induction r with
  | zero =>
    exact ⟨0, Fin.elim0, rfl, fun x y => by simp [parityPair, dotF2]⟩
  | succ r ih =>
    obtain ⟨m, A, hm, hA⟩ := ih (fun i => u i.succ) (fun i => v i.succ)
    let t : Cube n := fun i => finsetXor Finset.univ (fun j => A j i)
    have ht (x : Cube n) : dotF2 t x = finsetXor Finset.univ (linMapOfMatrix A x) := by
      simp only [dotF2, t, ← finsetXor_and_right]
      exact finsetXor_comm _ _ _
    refine ⟨m + 2, Fin.cons (vAdd (u 0) t) (Fin.cons (vAdd (v 0) t) A), by omega, ?_⟩
    intro x y
    rw [xorSucc (fun k => xor (dotF2 (u k) x && dotF2 (v k) y)
      (dotF2 (v k) x && dotF2 (u k) y))]
    simp only [matrixCons, dotF2_vAdd_left, ht, shiftPair, hA]

theorem exists_linear_pullback_pfaffian {n : ℕ} (B : Cube n → Cube n → Bool)
    (hB : IsBilin B) (halt : ∀ x, B x x = false) :
    ∃ (m : ℕ) (A : Fin m → Cube n), ∀ xs : Fin 4 → Cube n,
      pfaffian B xs = polar 4 (fun x => elemSym 4 (fun j => dotF2 (A j) x)) xs := by
  obtain ⟨r, u, v, _, he⟩ := alternating_symplectic_decomp B hB halt
  obtain ⟨m, A, _, hA⟩ := pairedRows u v
  have hb : B = fun x y => polar 2 (elemSym 2) ![linMapOfMatrix A x, linMapOfMatrix A y] := by
    funext x y
    rw [polar2_elemSym2_eq]
    exact (he x y).trans (hA x y).symm
  exact ⟨m, A, fun xs => by rw [polar4_elemSym4_linear, hb]⟩

def symPairingTensor {n r : ℕ} (S : Fin r → Cube n → Cube n → Bool)
    (μbar : Fin r → Fin r → Bool) (xs : Fin 4 → Cube n) : Bool :=
  let pv (u v : Fin r → Bool) : Bool :=
    finsetXor Finset.univ (fun p : Fin r × Fin r => μbar p.1 p.2 && u p.1 && v p.2)
  xor (xor
    (pv (fun k => S k (xs 0) (xs 1)) (fun k => S k (xs 2) (xs 3)))
    (pv (fun k => S k (xs 0) (xs 2)) (fun k => S k (xs 1) (xs 3))))
    (pv (fun k => S k (xs 0) (xs 3)) (fun k => S k (xs 1) (xs 2)))

private def pairedValue {n : ℕ} (B C : Cube n → Cube n → Bool) (xs : Fin 4 → Cube n) :=
  xor (xor (B (xs 0) (xs 1) && C (xs 2) (xs 3))
           (B (xs 0) (xs 2) && C (xs 1) (xs 3)))
      (B (xs 0) (xs 3) && C (xs 1) (xs 2))

private theorem pairedProduct {n : ℕ} (B C : Cube n → Cube n → Bool)
    (hb : IsBilin B) (ab : ∀ x, B x x = false) (hc : IsBilin C) (ac : ∀ x, C x x = false)
    (xs : Fin 4 → Cube n) :
    xor (pairedValue B C xs) (pairedValue C B xs) =
      polar 4 (fun x => quadOfAlt B x && quadOfAlt C x) xs := by
  rw [polar4_quadOfAlt_mul B C hb ab hc ac]
  apply b2z_inj
  simp only [pairedValue, b2z_xor]
  abel

private theorem xorAdd {a b : ℕ} (f : Fin (a + b) → Bool) :
    finsetXor Finset.univ f = xor (finsetXor Finset.univ (fun i => f (Fin.castAdd b i)))
      (finsetXor Finset.univ (fun i => f (Fin.natAdd a i))) := by
  apply b2z_inj
  simpa only [b2z_finsetXor, b2z_xor] using Fin.sum_univ_add (fun i => b2z (f i))

theorem expand_symPairingTensor {n r : ℕ} (S : Fin r → Cube n → Cube n → Bool)
    (μbar : Fin r → Fin r → Bool)
    (hS : ∀ k, IsBilin (S k) ∧ ∀ x, S k x x = false)
    (hμ : ∀ a b, μbar a b = μbar b a) :
    ∃ (Btot : Cube n → Cube n → Bool) (G P : Fin (r + r * r) → BoolOp n),
      IsBilin Btot ∧ (∀ x, Btot x x = false) ∧
      (∀ ν, HasDegLe 2 (G ν) ∧ HasDegLe 2 (P ν)) ∧
      ∀ xs : Fin 4 → Cube n, symPairingTensor S μbar xs =
        xor (pfaffian Btot xs) (finsetXor Finset.univ (fun ν => polar 4 (fun x => G ν x && P ν x) xs)) := by
  let D (i : Fin r) := if μbar i i then S i else fun _ _ => false
  have hD (i : Fin r) : IsBilin (D i) ∧ ∀ x, D i x x = false := by
    cases h : μbar i i
    · simp [D, h, IsBilin]
    · simpa [D, h] using hS i
  obtain ⟨B, G, P, hb, ha, hd, he⟩ := combine_pfaffians D (fun i => (hD i).1) (fun i => (hD i).2)
  let keep (p : Fin r × Fin r) := decide (p.1 < p.2) && μbar p.1 p.2
  let Q (p : Fin r × Fin r) : BoolOp n := if keep p then quadOfAlt (S p.1) else fun _ => false
  let R (p : Fin r × Fin r) : BoolOp n := if keep p then quadOfAlt (S p.2) else fun _ => false
  let e : Fin (r * r) ≃ Fin r × Fin r := finProdFinEquiv.symm
  have hQR (p : Fin r × Fin r) : HasDegLe 2 (Q p) ∧ HasDegLe 2 (R p) := by
    by_cases h : keep p
    · simpa [Q, R, h] using And.intro (degree_quadOfAlt (S p.1)) (degree_quadOfAlt (S p.2))
    · simp [Q, R, h, degree_false]
  refine ⟨B, Fin.append G (fun j => Q (e j)), Fin.append P (fun j => R (e j)), hb, ha, ?_, ?_⟩
  · exact Fin.addCases (fun i => by simpa using hd i) (fun j => by simpa using hQR (e j))
  · intro xs
    let w (i j : Fin r) := if μbar i j then pairedValue (S i) (S j) xs else false
    let prodTerm (p : Fin r × Fin r) := polar 4 (fun x => Q p x && R p x) xs
    have hw : symPairingTensor S μbar xs =
        finsetXor Finset.univ (fun p : Fin r × Fin r => w p.1 p.2) := by
      simp only [symPairingTensor, ← finsetXor_xor]
      apply finsetXor_congr
      rintro ⟨i, j⟩ _
      cases h : μbar i j <;> simp [w, h, pairedValue]
    have hdiag (i : Fin r) : w i i = pfaffian (D i) xs := by
      cases h : μbar i i <;> simp [w, D, h, pfaffian, pairedValue]
    have hoff (p : Fin r × Fin r) :
        (if p.1 < p.2 then xor (w p.1 p.2) (w p.2 p.1) else false) = prodTerm p := by
      rcases p with ⟨i, j⟩
      have hs := hμ j i
      by_cases hij : i < j
      · cases h : μbar i j
        · simp [prodTerm, Q, R, keep, w, hij, hs, h, polar]
        · simpa [prodTerm, Q, R, keep, w, hij, hs, h] using
            pairedProduct (S i) (S j) (hS i).1 (hS i).2 (hS j).1 (hS j).2 xs
      · simp [prodTerm, Q, R, keep, hij, polar]
    rw [hw, xorPairs]
    simp only [hdiag, hoff, he, xorAdd (a := r) (b := r * r), Fin.append_left, Fin.append_right]
    change xor (xor (pfaffian B xs) _) (finsetXor Finset.univ prodTerm) =
      xor (pfaffian B xs) (xor _ (finsetXor Finset.univ (fun j => prodTerm (e j))))
    rw [xorEquiv e prodTerm, Bool.xor_assoc]

private theorem bilinOnPair {n : ℕ} {B : Cube n → Cube n → Bool} (hb : IsBilin B)
    (a b : Fin 4) (hab : a ≠ b) :
    IsMultilinearOn (dims := fun _ : Fin 4 => n) {a, b} (fun xs => B (xs a) (xs b)) := by
  constructor
  · intro x y h
    dsimp only
    rw [h a (by simp), h b (by simp)]
  · intro i hi xs x y
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa only [Function.update_self, Function.update_of_ne (Ne.symm hab)] using hb.1 x y (xs b)
    · simpa only [Function.update_self, Function.update_of_ne hab] using hb.2 (xs a) x y

private def matchingTerm {n : ℕ} (B : Cube n → Cube n → Bool) (a b c d : Fin 4)
    (xs : Fin 4 → Cube n) := B (xs a) (xs b) && B (xs c) (xs d)

private theorem matchingRankOne {n : ℕ} {B : Cube n → Cube n → Bool} (hb : IsBilin B)
    (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d) (hp : ({a, b} : Finset (Fin 4)) ≠ Finset.univ)
    (hc : (Finset.univ \ {a, b} : Finset (Fin 4)) = {c, d}) :
    IsPartitionRankOne (matchingTerm B a b c d) := by
  refine ⟨{a, b}, ⟨a, by simp⟩, hp, (fun xs => B (xs a) (xs b)), (fun xs => B (xs c) (xs d)),
    bilinOnPair hb a b hab, ?_, fun _ => rfl⟩
  rw [hc]
  exact bilinOnPair hb c d hcd

theorem hasPartitionRankLe_pfaffian {n : ℕ} (B : Cube n → Cube n → Bool) (hB : IsBilin B) :
    HasPartitionRankLe 3 (pfaffian B) := by
  refine ⟨![matchingTerm B 0 1 2 3, matchingTerm B 0 2 1 3, matchingTerm B 0 3 1 2], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact matchingRankOne hB 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    · exact matchingRankOne hB 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
    · exact matchingRankOne hB 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
  · intro xs
    simp [xorSucc, pfaffian, matchingTerm]

theorem hasPartitionRankLe_of_hasQuarticDecomp (b n : ℕ) (H : BoolOp n)
    (hH : HasQuarticDecomp b H) : HasPartitionRankLe (3 + 6 * b) (polar 4 H) := by
  obtain ⟨C, m, A, G, P, dG, dP, hc, hd, he⟩ := hH
  let B (x y : Cube n) := elemPair (linMapOfMatrix A x) (linMapOfMatrix A y)
  let T (i : Fin b) := polar 4 (fun x => G i x && P i x)
  have hT (i : Fin b) : HasPartitionRankLe 6 (T i) := by
    obtain ⟨hg, hp, hs, hG, hP⟩ := hd i
    exact hasPartitionRankLe_polar4_mul hg hp hs hG hP
  have hsum : HasPartitionRankLe (6 * b) (fun xs => finsetXor Finset.univ (fun i => T i xs)) := by
    simpa [Nat.mul_comm] using hasPartitionRankLe_finsetXor (fun _ : Fin b => 6) T hT
  have hpolar : polar 4 H = fun xs => xor (pfaffian B xs) (finsetXor Finset.univ (fun i => T i xs)) := by
    rw [funext he]
    funext xs
    simp only [polar_xor, polar_eq_zero_of_deg_lt xs hc (by decide : 3 < 4), Bool.false_xor,
      polar4_elemSym4_linear, polar_finsetXor, T, B, elemPair]
  rw [hpolar]
  exact hasPartitionRankLe_xor (hasPartitionRankLe_pfaffian B (pullPair_bilin (isLinearMap_linMapOfMatrix A))) hsum

end PCSP45.Quartic
