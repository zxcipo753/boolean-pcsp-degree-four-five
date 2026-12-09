module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.Quartic.F2Tools

@[expose] public section

/-!
# Bilinear readings on disjoint supports

For fixed values of the linear constraints and bilinear readings, a basis
of the corresponding columns gives witnesses with small supports. Reserve a
witness for each attainable reading, exclude its support, and annihilate its
contractions. One reserved pair and one free pair then isolate each matching
coefficient. On the span of the surviving readings these tests also detect
the radical, which allows recovery from globally alternating slices.
-/

namespace PCSP45.Quartic

open PCSP45.SpecGate PCSP45.Contracts
open scoped BigOperators

def DisjointSupp2 {n : ℕ} (x y : Cube n) : Prop :=
  ∀ i : Fin n, ¬ (x i = true ∧ y i = true)

def DisjointSupp4 {n : ℕ} (xs : Fin 4 → Cube n) : Prop :=
  ∀ (ν₁ ν₂ : Fin 4), ν₁ ≠ ν₂ → ∀ i : Fin n, ¬ (xs ν₁ i = true ∧ xs ν₂ i = true)

def pairingVal {r : ℕ} (μbar : Fin r → Fin r → Bool) (u v : Fin r → Bool) : Bool :=
  finsetXor Finset.univ (fun p : Fin r × Fin r => μbar p.1 p.2 && u p.1 && v p.2)

def pairingTensor {n r : ℕ} (S : Fin r → Cube n → Cube n → Bool)
    (μbar : Fin r → Fin r → Bool) (xs : Fin 4 → Cube n) : Bool :=
  xor (xor
    (pairingVal μbar (fun k => S k (xs 0) (xs 1)) (fun k => S k (xs 2) (xs 3)))
    (pairingVal μbar (fun k => S k (xs 0) (xs 2)) (fun k => S k (xs 1) (xs 3))))
    (pairingVal μbar (fun k => S k (xs 0) (xs 3)) (fun k => S k (xs 1) (xs 2)))

theorem pairingTensor_isMultilinear {n r : ℕ} (S : Fin r → Cube n → Cube n → Bool)
    (μbar : Fin r → Fin r → Bool) (hS : ∀ k, IsBilin (S k)) :
    IsMultilinearForm (pairingTensor S μbar) := by
  intro i xs u v
  apply b2z_inj
  fin_cases i <;>
    simp (disch := decide) [pairingTensor, pairingVal, Function.update, b2z_finsetXor,
      fun k => (hS k).1, fun k => (hS k).2, add_mul, mul_add, Finset.sum_add_distrib] <;> abel

private theorem pairingVal_swap {r : ℕ} {μ : Fin r → Fin r → Bool}
    (hμ : ∀ i j, μ i j = μ j i) (u v : Cube r) :
    pairingVal μ u v = pairingVal μ v u := by
  apply b2z_inj
  simp only [pairingVal, b2z_finsetXor, b2z_and]
  apply Fintype.sum_equiv (Equiv.prodComm _ _)
  intro ⟨i, j⟩
  change b2z (μ i j) * b2z (u i) * b2z (v j) = b2z (μ j i) * b2z (v j) * b2z (u i)
  rw [hμ i j]
  ring

private theorem altBilin_swap {n : ℕ} {B : Cube n → Cube n → Bool}
    (hb : IsBilin B) (ha : ∀ x, B x x = false) (x y : Cube n) : B x y = B y x := by
  have h := ha (vAdd x y)
  rw [hb.1, hb.2, hb.2, ha, ha] at h
  cases hxy : B x y <;> cases hyx : B y x <;> simp_all

/-- Sorting each edge and then sorting the two edges leaves its reading unchanged. -/
private theorem matching_rules {n r : ℕ} (S : Fin r → Cube n → Cube n → Bool)
    (μ : Fin r → Fin r → Bool) (hS : ∀ k, IsBilin (S k) ∧ ∀ x, S k x x = false)
    (hμ : ∀ a b, μ a b = μ b a) (x : Fin 4 → Cube n) :
    let E := fun i j k l : Fin 4 =>
      pairingVal μ (fun t => S t (x i) (x j)) (fun t => S t (x k) (x l))
    (∀ i j k l, E i j k l = E j i k l) ∧
    (∀ i j k l, E i j k l = E i j l k) ∧
    (∀ i j k l, E i j k l = E k l i j) := by
  dsimp only
  have hs (i j : Fin 4) :
      (fun k => S k (x i) (x j)) = (fun k => S k (x j) (x i)) :=
    funext fun k => altBilin_swap (hS k).1 (hS k).2 _ _
  exact ⟨fun i j k l => congrArg (fun z => pairingVal μ z (fun t => S t (x k) (x l))) (hs i j),
    fun i j k l => congrArg (pairingVal μ (fun t => S t (x i) (x j))) (hs k l),
    fun _ _ _ _ => pairingVal_swap hμ _ _⟩

set_option maxHeartbeats 1200000 in
theorem pairingTensor_isSymmetric {n r : ℕ} (S : Fin r → Cube n → Cube n → Bool)
    (μbar : Fin r → Fin r → Bool)
    (hS : ∀ k, IsBilin (S k) ∧ ∀ x, S k x x = false)
    (hμ : ∀ a b, μbar a b = μbar b a) :
    IsSymmetricForm (pairingTensor S μbar) := by
  have sw (i j : Fin 4) (x : Fin 4 → Cube n) :
      pairingTensor S μbar (fun k => x (Equiv.swap i j k)) = pairingTensor S μbar x := by
    let E (i j k l : Fin 4) :=
      pairingVal μbar (fun t => S t (x i) (x j)) (fun t => S t (x k) (x l))
    obtain ⟨h₁, h₂, h₃⟩ := matching_rules S μbar hS hμ x
    change ∀ i j k l, E i j k l = E j i k l at h₁
    change ∀ i j k l, E i j k l = E i j l k at h₂
    change ∀ i j k l, E i j k l = E k l i j at h₃
    let value (a b c d : Fin 4) := xor (xor (E a b c d) (E a c b d)) (E a d b c)
    change value (Equiv.swap i j 0) (Equiv.swap i j 1) (Equiv.swap i j 2) (Equiv.swap i j 3) =
      value 0 1 2 3
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | change value 1 0 2 3 = value 0 1 2 3
      | change value 2 1 0 3 = value 0 1 2 3
      | change value 3 1 2 0 = value 0 1 2 3
      | change value 0 2 1 3 = value 0 1 2 3
      | change value 0 3 2 1 = value 0 1 2 3
      | change value 0 1 3 2 = value 0 1 2 3
    all_goals
      apply b2z_inj
      simp only [value, b2z_xor, h₁, h₂, h₃]; abel
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro x; rfl
  | swap_mul f i j _ ih =>
    intro x
    exact (ih (fun k => x (Equiv.swap i j k))).trans (sw i j x)

theorem pairingTensor_isAlternating {n r : ℕ} (S : Fin r → Cube n → Cube n → Bool)
    (μbar : Fin r → Fin r → Bool)
    (hS : ∀ k, IsBilin (S k) ∧ ∀ x, S k x x = false)
    (hμ : ∀ a b, μbar a b = μbar b a) :
    IsAlternatingForm (pairingTensor S μbar) := by
  intro x i j hij he
  have symm := pairingTensor_isSymmetric S μbar hS hμ
  let τ := Equiv.swap (0 : Fin 4) i
  let k := τ.symm j
  have hk : k ≠ 0 := by
    intro h
    have e := congrArg τ h
    change τ (τ.symm j) = τ 0 at e
    rw [τ.apply_symm_apply, show τ 0 = i from Equiv.swap_apply_left ..] at e
    exact hij e.symm
  let σ := (Equiv.swap (1 : Fin 4) k).trans τ
  have h₀ : σ 0 = i := by simp [σ, τ, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hk.symm]
  have h₁ : σ 1 = j := by simp [σ, k]
  rw [← symm σ x]
  have hread : (fun t => S t (x i) (x j)) = fun _ => false :=
    funext fun t => by rw [he, (hS t).2]
  have hz (w : Cube r) : pairingVal μbar (fun _ => false) w = false := by
    simp [pairingVal]
  simp only [pairingTensor, h₀, h₁]
  rw [hread, hz, Bool.false_xor, he]
  have cancel (a b : Cube r) : xor (pairingVal μbar a b) (pairingVal μbar b a) = false := by
    rw [pairingVal_swap hμ a b]
    simp
  exact cancel _ _

private theorem linear_reading {n : ℕ} {f : Cube n → Bool}
    (hf : ∀ x y, f (vAdd x y) = xor (f x) (f y)) (x : Cube n) :
    f x = dotF2 (fun i => f (stdBasis i)) x := by
  have hlin : IsMultilinearForm (s := 1) (dims := fun _ => n)
      (fun z => f (z 0)) := by
    intro i z u v
    fin_cases i
    change f (Function.update z 0 (vAdd u v) 0) =
      xor (f (Function.update z 0 u 0)) (f (Function.update z 0 v 0))
    simpa only [Function.update_self] using hf u v
  have hdot : IsMultilinearForm (s := 1) (dims := fun _ => n)
      (fun z => dotF2 (fun i => f (stdBasis i)) (z 0)) := by
    intro i z u v
    fin_cases i
    change dotF2 (fun i => f (stdBasis i)) (Function.update z 0 (vAdd u v) 0) =
      xor (dotF2 (fun i => f (stdBasis i)) (Function.update z 0 u 0))
        (dotF2 (fun i => f (stdBasis i)) (Function.update z 0 v 0))
    simpa only [Function.update_self] using dotF2_vAdd_right (fun i => f (stdBasis i)) u v
  exact congrFun (multilinear_ext_stdBasis hlin hdot (by simp)) (fun _ => x)

private theorem supported_agree {n : ℕ} {f g : Cube n → Bool}
    (hf : ∀ x y, f (vAdd x y) = xor (f x) (f y))
    (hg : ∀ x y, g (vAdd x y) = xor (g x) (g y)) (x : Cube n)
    (he : ∀ i, x i = true → f (stdBasis i) = g (stdBasis i)) : f x = g x := by
  rw [linear_reading hf x, linear_reading hg x]
  apply finsetXor_congr
  intro i _
  cases h : x i <;> simp [he, h]

theorem disjointSupp4_agree {n : ℕ} {T U : (Fin 4 → Cube n) → Bool}
    (ht : IsMultilinearForm T) (hu : IsMultilinearForm U)
    (hb : ∀ idx : Fin 4 → Fin n, Function.Injective idx →
      T (fun i => stdBasis (idx i)) = U (fun i => stdBasis (idx i)))
    (xs : Fin 4 → Cube n) (hd : DisjointSupp4 xs) : T xs = U xs := by
  classical
  have aux (A : Finset (Fin 4)) (z : Fin 4 → Cube n) (hz : DisjointSupp4 z)
      (ha : ∀ i ∉ A, ∃ j, z i = stdBasis j) : T z = U z := by
    induction A using Finset.induction_on generalizing z with
    | empty =>
      choose idx hi using fun i => ha i (Finset.notMem_empty i)
      have hinj : Function.Injective idx := by
        intro i j he
        by_contra hn
        exact hz i j hn (idx j) ⟨by simp [hi, stdBasis, he], by simp [hi, stdBasis]⟩
      simpa only [funext hi] using hb idx hinj
    | @insert i A hi ih =>
      have h := supported_agree (f := fun t => T (Function.update z i t))
        (g := fun t => U (Function.update z i t)) (ht i z) (hu i z) (z i) (by
          intro j hj
          apply ih
          · intro a b hab l hp
            have sub (k : Fin 4) (hk : Function.update z i (stdBasis j) k l = true) :
                z k l = true := by
              by_cases e : k = i
              · subst k
                have hlj : l = j := by simpa [stdBasis] using hk
                simpa only [hlj] using hj
              · simpa only [Function.update_of_ne e] using hk
            exact hz a b hab l ⟨sub a hp.1, sub b hp.2⟩
          · intro k hk
            by_cases e : k = i
            · subst k
              exact ⟨j, Function.update_self ..⟩
            · rw [Function.update_of_ne e]
              exact ha k (by simp [e, hk]))
      simpa using h
  exact aux Finset.univ xs hd (by simp)

private abbrev Scalar := ZMod 2
private abbrev Coeff (m : ℕ) := Vec m →ₗ[Scalar] Vec m →ₗ[Scalar] Scalar

private def partner (k : Fin 3) : Fin 4 := ![1, 2, 3] k
private def otherL (k : Fin 3) : Fin 4 := ![2, 1, 1] k
private def otherR (k : Fin 3) : Fin 4 := ![3, 3, 2] k

private def annihilates {n : ℕ} (D : Finset (Cube n)) (x : Cube n) : Prop :=
  ∀ a ∈ D, dotF2 a x = false

private def readings {n m : ℕ} (B : Fin m → Cube n → Cube n → Bool)
    (x y : Cube n) : Vec m := fun j => b2z (B j x y)

private def matchingSum4 {n m : ℕ} (B : Fin m → Cube n → Cube n → Bool)
    (C : Fin 3 → Coeff m) (xs : Fin 4 → Cube n) : Scalar :=
  ∑ k, C k (readings B (xs 0) (xs (partner k)))
    (readings B (xs (otherL k)) (xs (otherR k)))

private theorem factor_one {n : ℕ} {F : (Fin 4 → Cube n) → Bool} {i : Fin 4}
    (h : IsMultilinearOn {i} F) : ∃ a, ∀ xs, F xs = dotF2 a (xs i) := by
  let g (u : Cube n) := F (fun _ => u)
  have he (xs : Fin 4 → Cube n) : F xs = g (xs i) :=
    h.1 _ _ (by intro k hk; obtain rfl := Finset.mem_singleton.mp hk; rfl)
  have hg (u v : Cube n) : g (vAdd u v) = xor (g u) (g v) := by
    simpa only [he, Function.update_self] using h.2 i (by simp) (fun _ => vZero) u v
  exact ⟨_, fun xs => (he xs).trans (linear_reading hg _)⟩

private theorem factor_two {n : ℕ} {F : (Fin 4 → Cube n) → Bool} {i j : Fin 4}
    (hne : i ≠ j) (h : IsMultilinearOn {i, j} F) :
    ∃ B, IsBilin B ∧ ∀ xs, F xs = B (xs i) (xs j) := by
  let B (u v : Cube n) := F (Function.update (fun _ => v) i u)
  have he (xs : Fin 4 → Cube n) : F xs = B (xs i) (xs j) := by
    apply h.1
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hk1 | hk2
    · rw [hk1]; exact (Function.update_self i (xs i) (fun _ => xs j)).symm
    · rw [hk2]; exact (Function.update_of_ne hne.symm (xs i) (fun _ => xs j)).symm
  refine ⟨B, ⟨?_, ?_⟩, he⟩
  · intro u v w
    simpa only [he, Function.update_self, Function.update_of_ne hne.symm] using
      h.2 i (by simp) (fun _ => w) u v
  · intro u v w
    simpa only [he, Function.update_self, Function.update_of_ne hne] using
      h.2 j (by simp) (fun _ => u) v w

set_option maxRecDepth 4096 in
private theorem split_term {n : ℕ} {P : (Fin 4 → Cube n) → Bool}
    (h : IsPartitionRankOne P) :
    ∃ (a : Cube n) (k : Fin 3) (L N : Cube n → Cube n → Bool),
      IsBilin L ∧ IsBilin N ∧ ∀ xs, (∀ i, dotF2 a (xs i) = false) →
        P xs = (L (xs 0) (xs (partner k)) && N (xs (otherL k)) (xs (otherR k))) := by
  obtain ⟨I, hn, ht, A, B, ha, hb, hp⟩ := h
  have cls : ∀ J : Finset (Fin 4), J.Nonempty → J ≠ Finset.univ →
      (∃ i, J = {i}) ∨ (∃ i, Finset.univ \ J = {i}) ∨
      ∃ k : Fin 3,
        (J = {0, partner k} ∧ Finset.univ \ J = {otherL k, otherR k}) ∨
        (Finset.univ \ J = {0, partner k} ∧ J = {otherL k, otherR k}) := by decide
  have zeroB : IsBilin (fun _ _ : Cube n => false) := ⟨by intros; rfl, by intros; rfl⟩
  rcases cls I hn ht with ⟨i, e⟩ | ⟨i, e⟩ | ⟨k, e | e⟩
  · rw [e] at ha
    obtain ⟨a, ea⟩ := factor_one ha
    exact ⟨a, 0, _, _, zeroB, zeroB, fun xs hx => by simp [hp, ea, hx]⟩
  · rw [e] at hb
    obtain ⟨a, ea⟩ := factor_one hb
    exact ⟨a, 0, _, _, zeroB, zeroB, fun xs hx => by simp [hp, ea, hx]⟩
  · rw [e.2] at hb
    rw [e.1] at ha
    obtain ⟨L, hL, eL⟩ := factor_two (by fin_cases k <;> decide) ha
    obtain ⟨N, hN, eN⟩ := factor_two (by fin_cases k <;> decide) hb
    exact ⟨vZero, k, L, N, hL, hN, fun xs _ => by rw [hp, eL, eN]⟩
  · rw [e.1] at hb
    rw [e.2] at ha
    obtain ⟨L, hL, eL⟩ := factor_two (by fin_cases k <;> decide) hb
    obtain ⟨N, hN, eN⟩ := factor_two (by fin_cases k <;> decide) ha
    exact ⟨vZero, k, L, N, hL, hN, fun xs _ => by rw [hp, eL, eN, Bool.and_comm]⟩

private def entryForm {m : ℕ} (i j : Fin m) : Coeff m :=
  LinearMap.mk₂ Scalar (fun (x y : Vec m) => x i * y j)
    (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
    (by intros; simp [mul_add]) (by intros; simp [mul_left_comm])

private theorem split_completion {n R : ℕ} {T : (Fin 4 → Cube n) → Bool}
    (ht : IsMultilinearForm T) (hr : HasEssentialPRLe R T) :
    ∃ (D : Finset (Cube n)) (B : Fin (R + R) → Cube n → Cube n → Bool)
      (C : Fin 3 → Coeff (R + R)), D.card ≤ R ∧ (∀ k, IsBilin (B k)) ∧
      ∀ xs, DisjointSupp4 xs → (∀ i, annihilates D (xs i)) →
        b2z (T xs) = matchingSum4 B C xs := by
  classical
  obtain ⟨U, hu, ⟨P, hp, hsum⟩, he⟩ := hr
  choose a k L N hL hN e using fun j => split_term (hp j)
  let B := Fin.append L N
  let C (t : Fin 3) : Coeff (R + R) := ∑ j : Fin R, if k j = t
    then entryForm (Fin.castAdd R j) (Fin.natAdd R j) else 0
  refine ⟨Finset.univ.image a, B, C, (Finset.card_image_le.trans (by simp)), ?_, ?_⟩
  · exact Fin.addCases (fun i => by rw [show B (Fin.castAdd R i) = L i from Fin.append_left L N i]; exact hL i)
      (fun i => by rw [show B (Fin.natAdd R i) = N i from Fin.append_right L N i]; exact hN i)
  · intro xs hd hx
    rw [← disjointSupp4_agree hu ht he xs hd, hsum, b2z_finsetXor, matchingSum4]
    simp only [C, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hj := e j xs (fun i => hx i (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j)))
    rw [hj, b2z_and]
    symm
    rw [Finset.sum_eq_single (k j)]
    · simp only [↓reduceIte, entryForm, LinearMap.mk₂_apply, readings, B, Fin.append_left,
        Fin.append_right]
    · intro t _ ht'
      simp [Ne.symm ht']
    · simp

private def supp {n : ℕ} (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

private theorem supp_ind {n : ℕ} (s : Finset (Fin n)) : supp (indSet s) = s := by
  ext i
  simp [supp, indSet]

private theorem ind_supp {n : ℕ} (x : Cube n) : indSet (supp x) = x := by
  funext i
  simp [supp, indSet]

private theorem mem_supp {n : ℕ} {x : Cube n} {i : Fin n} :
    i ∈ supp x ↔ x i = true := by simp [supp]

/-- In characteristic two, a sum of columns is the sum of a subset of any
column basis. In particular, that subset has size at most the number of rows. -/
private theorem thin_sum {α ι : Type*} [DecidableEq α] [Fintype ι]
    (f : α → ι → Scalar) (s : Finset α) :
    ∃ t ⊆ s, t.card ≤ Fintype.card ι ∧ ∑ i ∈ t, f i = ∑ i ∈ s, f i := by
  classical
  let v (i : s) := f i.val
  obtain ⟨κ, p, hp, hspan, hli⟩ := exists_linearIndependent' Scalar v
  let _ : Finite κ := Finite.of_injective p hp
  let _ := Fintype.ofFinite κ
  have hmem : ∑ i ∈ s, f i ∈ Submodule.span Scalar (Set.range (v ∘ p)) := by
    rw [hspan]
    exact Submodule.sum_mem _ (fun i hi => Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Scalar).mp hmem
  let pos (i : κ) : α := (p i).val
  let F := Finset.univ.filter (fun i => c i = 1)
  refine ⟨F.image pos, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact (p i).property
  · exact Finset.card_image_le.trans (F.card_le_univ.trans
      (hli.fintype_card_le_finrank.trans_eq (Module.finrank_pi Scalar)))
  · rw [Finset.sum_image (fun i _ j _ e => hp (Subtype.ext e)), ← hc]
    change (∑ i ∈ Finset.univ.filter (fun i => c i = 1), f (pos i)) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    have cases₂ : ∀ z : Scalar, z = 0 ∨ z = 1 := by decide
    rcases cases₂ (c i) with h | h <;> simp [h, pos, v]

private theorem shrink_readings {n : ℕ} {ι : Type*} [Fintype ι]
    (L : ι → Cube n → Bool) (hL : ∀ j x y, L j (vAdd x y) = xor (L j x) (L j y))
    (x : Cube n) : ∃ u, supp u ⊆ supp x ∧ (supp u).card ≤ Fintype.card ι ∧
      ∀ j, L j u = L j x := by
  classical
  let col (i : Fin n) (j : ι) := b2z (L j (stdBasis i))
  obtain ⟨t, htx, ht, he⟩ := thin_sum col (supp x)
  refine ⟨indSet t, by simpa only [supp_ind] using htx, by simpa only [supp_ind] using ht, ?_⟩
  have eval (s : Finset (Fin n)) (j : ι) :
      b2z (L j (indSet s)) = ∑ i ∈ s, col i j := by
    rw [linear_reading (hL j), b2z_dotF2]
    have term (i : Fin n) :
        cubeToVec (fun a => L j (stdBasis a)) i * cubeToVec (indSet s) i =
          if i ∈ s then col i j else 0 := by
      by_cases hi : i ∈ s <;> simp [cubeToVec, indSet, col, hi]
    simp only [term, Finset.sum_ite_mem_eq]
  intro j
  apply b2z_inj
  calc
    _ = ∑ i ∈ t, col i j := eval t j
    _ = ∑ i ∈ supp x, col i j := by simpa only [Finset.sum_apply] using congrFun he j
    _ = _ := by rw [← eval, ind_supp]

private noncomputable def pool {n m : ℕ} (B : Fin m → Cube n → Cube n → Bool)
    (D : Finset (Cube n)) : Finset (Vec m) := by
  classical
  exact Finset.univ.filter fun a => ∃ x y, DisjointSupp2 x y ∧ annihilates D x ∧
    annihilates D y ∧ readings B x y = a

private theorem mem_pool {n m : ℕ} {B : Fin m → Cube n → Cube n → Bool}
    {D : Finset (Cube n)} {a : Vec m} : a ∈ pool B D ↔
      ∃ x y, DisjointSupp2 x y ∧ annihilates D x ∧ annihilates D y ∧ readings B x y = a := by
  classical
  simp [pool]

private theorem small_witness {n m : ℕ} {B : Fin m → Cube n → Cube n → Bool}
    (hB : ∀ i, IsBilin (B i)) {D : Finset (Cube n)} {a : Vec m} (ha : a ∈ pool B D) :
    ∃ u v, DisjointSupp2 u v ∧ annihilates D u ∧ annihilates D v ∧ readings B u v = a ∧
      (supp u).card ≤ D.card + m ∧ (supp v).card ≤ D.card + m := by
  classical
  obtain ⟨x, y, hd, hx, hy, he⟩ := mem_pool.mp ha
  let L : (D ⊕ Fin m) → Cube n → Bool := Sum.elim (fun w => dotF2 w.val) (fun i z => B i z y)
  obtain ⟨u, hux, hu, hL⟩ := shrink_readings L (by
    intro i z w
    cases i with
    | inl t => exact dotF2_vAdd_right _ _ _
    | inr i => exact (hB i).1 _ _ _) x
  let N : (D ⊕ Fin m) → Cube n → Bool := Sum.elim (fun w => dotF2 w.val) (fun i => B i u)
  obtain ⟨v, hvy, hv, hN⟩ := shrink_readings N (by
    intro i z w
    cases i with
    | inl t => exact dotF2_vAdd_right _ _ _
    | inr i => exact (hB i).2 _ _ _) y
  refine ⟨u, v, ?_, fun w hw => (hL (.inl ⟨w, hw⟩)).trans (hx w hw),
    fun w hw => (hN (.inl ⟨w, hw⟩)).trans (hy w hw), ?_, by simpa using hu, by simpa using hv⟩
  · intro i h
    exact hd i ⟨mem_supp.mp (hux (mem_supp.mpr h.1)), mem_supp.mp (hvy (mem_supp.mpr h.2))⟩
  · rw [← he]
    exact funext fun i => congrArg b2z ((hN (.inr i)).trans (hL (.inr i)))

private def locks {n m : ℕ} (B : Fin m → Cube n → Cube n → Bool) (u : Cube n) :
    Finset (Cube n) :=
  ((supp u).image stdBasis ∪ Finset.univ.image (fun j i => B j u (stdBasis i))) ∪
    Finset.univ.image (fun j i => B j (stdBasis i) u)

private theorem locks_card {n m : ℕ} (B : Fin m → Cube n → Cube n → Bool) (u : Cube n) :
    (locks B u).card ≤ (supp u).card + m + m := by
  unfold locks
  calc
    _ ≤ ((supp u).image stdBasis).card +
        (Finset.univ.image (fun j i => B j u (stdBasis i))).card +
        (Finset.univ.image (fun j i => B j (stdBasis i) u)).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ (supp u).card + (Finset.univ : Finset (Fin m)).card + (Finset.univ : Finset (Fin m)).card :=
      Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le) Finset.card_image_le
    _ = _ := by simp

private theorem locks_spec {n m : ℕ} {B : Fin m → Cube n → Cube n → Bool}
    (hB : ∀ i, IsBilin (B i)) {u x : Cube n} (hx : annihilates (locks B u) x) :
    DisjointSupp2 u x ∧ readings B u x = 0 ∧ readings B x u = 0 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have e := hx (stdBasis i) (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (mem_supp.mpr hi.1))))
    simp [hi.2] at e
  · funext j
    have h := hx (fun i => B j u (stdBasis i)) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    change b2z (B j u x) = 0
    rw [linear_reading ((hB j).2 u), h, b2z_false]
  · funext j
    have h := hx (fun i => B j (stdBasis i) u) (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    change b2z (B j x u) = 0
    rw [linear_reading (f := fun z => B j z u) (fun z w => (hB j).1 z w u), h, b2z_false]

def stepRank (d s : ℕ) : ℕ := (6 * s + 1) + 2 * d

def threshH0 (d s : ℕ) : ℕ := 5 * stepRank d s + 2 * (12 * (2 ^ s) * stepRank d s)

def boundD (d s : ℕ) : ℕ :=
  match s with
  | 0 => d
  | t + 1 => boundD (d + 2 * threshH0 d (t + 1)) t

theorem boundD_mono_left (s : ℕ) : Monotone (fun d => boundD d s) := by
  induction s with
  | zero => exact fun _ _ h => h
  | succ s ih =>
    intro d e h
    change boundD (d + 2 * threshH0 d (s + 1)) s ≤ boundD (e + 2 * threshH0 e (s + 1)) s
    apply ih
    unfold threshH0 stepRank
    gcongr

theorem boundD_mono_right (d : ℕ) : Monotone (boundD d) := by
  apply monotone_nat_of_le_succ
  intro s
  exact boundD_mono_left s (Nat.le_add_right d (2 * threshH0 d (s + 1)))

private def reservationSize (m d : ℕ) := d + 2 ^ m * (2 * (d + m + m + m))

/-- Reserve witnesses for the original readings. Each surviving reading can
still use its original witness when paired with a free pair. -/
private theorem reserve {n m : ℕ} {B : Fin m → Cube n → Cube n → Bool}
    (hB : ∀ i, IsBilin (B i)) (D₀ : Finset (Cube n)) (d : ℕ) (hd : D₀.card ≤ d) :
    ∃ D : Finset (Cube n), D₀ ⊆ D ∧ D.card ≤ reservationSize m d ∧
      ∀ a ∈ pool B D, ∃ u v, DisjointSupp2 u v ∧ annihilates D₀ u ∧ annihilates D₀ v ∧
        readings B u v = a ∧ locks B u ⊆ D ∧ locks B v ⊆ D := by
  classical
  let A := pool B D₀
  choose u v huv hu hv he hs hs' using fun a : A => small_witness hB a.property
  let block (a : A) := locks B (u a) ∪ locks B (v a)
  let D := D₀ ∪ Finset.univ.biUnion block
  have hsub : D₀ ⊆ D := Finset.subset_union_left
  have incl (a : A) : block a ⊆ D :=
    fun _ hj => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hj⟩)
  have hc : A.card ≤ 2 ^ m := by
    simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using A.card_le_univ
  have hb (a : A) : (block a).card ≤ 2 * (d + m + m + m) := by
    have h₁ := locks_card B (u a)
    have h₂ := locks_card B (v a)
    have h₃ := Finset.card_union_le (locks B (u a)) (locks B (v a))
    dsimp only [block]
    have := hs a
    have := hs' a
    omega
  have hsize : D.card ≤ reservationSize m d := by
    have hb' := Finset.card_biUnion_le_card_mul (Finset.univ : Finset A) block _
      (fun a _ => hb a)
    simp only [Finset.card_univ, Fintype.card_coe] at hb'
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hd (hb'.trans
      (Nat.mul_le_mul_right _ hc)))
  refine ⟨D, hsub, hsize, ?_⟩
  intro a ha
  obtain ⟨x, y, hh, hx, hy, e⟩ := mem_pool.mp ha
  let i : A := ⟨a, mem_pool.mpr ⟨x, y, hh, fun w hw => hx w (hsub hw),
    fun w hw => hy w (hsub hw), e⟩⟩
  exact ⟨u i, v i, huv i, hu i, hv i, he i,
    Finset.subset_union_left.trans (incl i), Finset.subset_union_right.trans (incl i)⟩

private theorem disjoint_flip {n : ℕ} {x y : Cube n} (h : DisjointSupp2 x y) :
    DisjointSupp2 y x := fun i hi => h i ⟨hi.2, hi.1⟩

private theorem tuple_disjoint {n : ℕ} {u v x y : Cube n}
    (h₀₁ : DisjointSupp2 u v) (h₀₂ : DisjointSupp2 u x) (h₀₃ : DisjointSupp2 u y)
    (h₁₂ : DisjointSupp2 v x) (h₁₃ : DisjointSupp2 v y) (h₂₃ : DisjointSupp2 x y) :
    DisjointSupp4 ![u, v, x, y] := by
  intro i j hij
  change DisjointSupp2 (![u,v,x,y] i) (![u,v,x,y] j)
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim (hij rfl)
    | assumption
    | apply disjoint_flip; assumption

private def allowed {n : ℕ} (D : Finset (Cube n)) (x y : Cube n) : Prop :=
  DisjointSupp2 x y ∧ annihilates D x ∧ annihilates D y

private theorem isolate {n m : ℕ} {T : (Fin 4 → Cube n) → Bool}
    (hs : IsSymmetricForm T) {B : Fin m → Cube n → Cube n → Bool} (hB : ∀ k, IsBilin (B k))
    {C : Fin 3 → Coeff m} {D₀ D : Finset (Cube n)} (inc : D₀ ⊆ D)
    (ht : ∀ xs, DisjointSupp4 xs → (∀ i, annihilates D₀ (xs i)) →
      b2z (T xs) = matchingSum4 B C xs)
    {u v x y : Cube n} (ha : allowed D₀ u v) (hb : allowed D x y)
    (hu : locks B u ⊆ D) (hv : locks B v ⊆ D) :
    let a := readings B u v
    let b := readings B x y
    b2z (T ![u,v,x,y]) = C 0 a b ∧ (∀ k, C k a b = C 0 a b) ∧ C 0 a b = C 0 b a := by
  obtain ⟨hux, ux, xu⟩ := locks_spec hB (u := u) (x := x) (fun w hw => hb.2.1 w (hu hw))
  obtain ⟨huy, uy, _⟩ := locks_spec hB (u := u) (x := y) (fun w hw => hb.2.2 w (hu hw))
  obtain ⟨hvx, _, xv⟩ := locks_spec hB (u := v) (x := x) (fun w hw => hb.2.1 w (hv hw))
  obtain ⟨hvy, _, _⟩ := locks_spec hB (u := v) (x := y) (fun w hw => hb.2.2 w (hv hw))
  let z : Fin 4 → Cube n := ![u,v,x,y]
  have hd : DisjointSupp4 z := tuple_disjoint ha.1 hux huy hvx hvy hb.1
  have hh (i : Fin 4) : annihilates D₀ (z i) := by
    fin_cases i
    · exact ha.2.1
    · exact ha.2.2
    · exact fun w hw => hb.2.1 w (inc hw)
    · exact fun w hw => hb.2.2 w (inc hw)
  have perm (p : Fin 4 → Fin 4) (hp : Function.Bijective p) :
      b2z (T z) = matchingSum4 B C (fun i => z (p i)) :=
    (congrArg b2z (hs (Equiv.ofBijective p hp) z)).symm.trans
      (ht _ (fun i j hij => hd _ _ (hp.1.ne hij)) (fun i => hh (p i)))
  have e₀ : b2z (T z) = C 0 (readings B u v) (readings B x y) := by
    simpa [matchingSum4, Fin.sum_univ_succ, partner, otherL, otherR, z, ux, uy] using ht z hd hh
  have e₁ : b2z (T z) = C 1 (readings B u v) (readings B x y) := by
    simpa [matchingSum4, Fin.sum_univ_succ, partner, otherL, otherR, z, ux, uy] using
      perm ![0,2,1,3] (by decide)
  have e₂ : b2z (T z) = C 2 (readings B u v) (readings B x y) := by
    simpa [matchingSum4, Fin.sum_univ_succ, partner, otherL, otherR, z, ux, uy] using
      perm ![0,2,3,1] (by decide)
  have e₃ : b2z (T z) = C 0 (readings B x y) (readings B u v) := by
    simpa [matchingSum4, Fin.sum_univ_succ, partner, otherL, otherR, z, xu, xv] using
      perm ![2,3,0,1] (by decide)
  exact ⟨e₀, fun k => by fin_cases k <;> first | rfl | exact e₁.symm.trans e₀ | exact e₂.symm.trans e₀,
    e₀.symm.trans e₃⟩

private theorem slice_alt {n : ℕ} {T : (Fin 4 → Cube n) → Bool}
    (hT : IsMultilinearForm T) (hA : IsAlternatingForm T) (u v : Cube n) :
    IsBilin (fun x y => T ![u,v,x,y]) ∧ ∀ x, T ![u,v,x,x] = false := by
  have l' (x y : Cube n) : Function.update (![u,v,vZero,y] : Fin 4 → Cube n) 2 x = ![u,v,x,y] := by
    funext i
    fin_cases i <;> rfl
  have r' (x y : Cube n) : Function.update (![u,v,x,vZero] : Fin 4 → Cube n) 3 y = ![u,v,x,y] := by
    funext i
    fin_cases i <;> rfl
  exact ⟨⟨fun a b c => by simpa only [l'] using hT 2 ![u,v,vZero,c] a b,
    fun a b c => by simpa only [r'] using hT 3 ![u,v,a,vZero] b c⟩,
    fun x => hA ![u,v,x,x] 2 3 (by decide) rfl⟩

private theorem span_agree {m : ℕ} (A : Finset (Vec m)) (L N : Vec m →ₗ[Scalar] Scalar)
    (h : ∀ a ∈ A, L a = N a) (v : Submodule.span Scalar (A : Set (Vec m))) :
    L v.val = N v.val := by
  have hk : Submodule.span Scalar (A : Set (Vec m)) ≤ LinearMap.ker (L - N) :=
    Submodule.span_le.mpr fun a ha => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h a ha))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hk v.property))

private theorem inner_inverse {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module Scalar X] [Module Scalar Y] (L : X →ₗ[Scalar] Y) :
    ∃ J : Y →ₗ[Scalar] X, ∀ x, L (J (L x)) = L x := by
  obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let π := (LinearMap.range L).subtype.leftInverse
  refine ⟨s.comp π, fun x => ?_⟩
  have hp : π (L x) = L.rangeRestrict x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.range L).ker_subtype (L.rangeRestrict x)
  change L (s (π (L x))) = L x
  rw [hp]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (L.rangeRestrict x))

private def unitVec {m : ℕ} (i : Fin m) : Vec m := Pi.single i 1

private theorem coeff_eval {m : ℕ} (G : Coeff m) (x y : Vec m) :
    b2z (pairingVal (fun i j => z2b (G (unitVec i) (unitVec j))) (vecToCube x) (vecToCube y)) =
      G x y := by
  classical
  have expand (z : Vec m) : ∑ i, z i • unitVec i = z := by
    funext j
    simp [unitVec, Pi.single_apply, Finset.sum_apply]
  calc
    _ = ∑ i, ∑ j, x i * (y j * G (unitVec i) (unitVec j)) := by
      simp only [pairingVal, b2z_finsetXor, Fintype.sum_prod_type, vecToCube, b2z_and, b2z_z2b]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = G (∑ i, x i • unitVec i) (∑ j, y j • unitVec j) := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [expand, expand]

set_option maxHeartbeats 800000 in
/-- A linear section recovers a representative modulo the radical. The coordinates
of this representative are linear combinations of alternating slices of the polar. -/
private theorem recover {n m : ℕ} {T : (Fin 4 → Cube n) → Bool}
    (hm : IsMultilinearForm T) (hs : IsSymmetricForm T) (ha : IsAlternatingForm T)
    {B : Fin m → Cube n → Cube n → Bool} (hB : ∀ k, IsBilin (B k))
    {C : Fin 3 → Coeff m} {D₀ D : Finset (Cube n)} (inc : D₀ ⊆ D)
    (ht : ∀ xs, DisjointSupp4 xs → (∀ i, annihilates D₀ (xs i)) →
      b2z (T xs) = matchingSum4 B C xs)
    (hw : ∀ a ∈ pool B D, ∃ u v, DisjointSupp2 u v ∧ annihilates D₀ u ∧ annihilates D₀ v ∧
      readings B u v = a ∧ locks B u ⊆ D ∧ locks B v ⊆ D) :
    ∃ (S : Fin m → Cube n → Cube n → Bool) (μ : Fin m → Fin m → Bool),
      (∀ k, IsBilin (S k) ∧ ∀ x, S k x x = false) ∧ (∀ i j, μ i j = μ j i) ∧
      ∀ xs, DisjointSupp4 xs → (∀ i, annihilates D (xs i)) → T xs = pairingTensor S μ xs := by
  classical
  let A := pool B D
  let V := Submodule.span Scalar (A : Set (Vec m))
  choose u v hd₀ hu hv he hlock₁ hlock₂ using fun a : A => hw a.val a.property
  have test (a : A) (x y : Cube n) (h : allowed D x y) :
      b2z (T ![u a, v a, x, y]) = C 0 a.val (readings B x y) ∧
      (∀ k, C k a.val (readings B x y) = C 0 a.val (readings B x y)) ∧
      C 0 a.val (readings B x y) = C 0 (readings B x y) a.val := by
    simpa only [he a] using isolate hs hB inc ht
      (show allowed D₀ (u a) (v a) from ⟨hd₀ a, hu a, hv a⟩) h (hlock₁ a) (hlock₂ a)
  have symA (a b : A) : C 0 a.val b.val = C 0 b.val a.val := by
    obtain ⟨x, y, hxy, hx, hy, e⟩ := mem_pool.mp b.property
    simpa only [e] using (test a x y ⟨hxy, hx, hy⟩).2.2
  have symV (z w : V) : C 0 z.val w.val = C 0 w.val z.val := by
    refine span_agree A ((C 0).flip w.val) (C 0 w.val) ?_ z
    intro a h
    exact span_agree A (C 0 a) ((C 0).flip a) (fun b hb => symA ⟨a,h⟩ ⟨b,hb⟩) w
  let obs : V →ₗ[Scalar] (A → Scalar) :=
    LinearMap.pi (fun a : A => (C 0 a.val).comp V.subtype)
  obtain ⟨J, hj⟩ := inner_inverse obs
  let π := V.subtype.leftInverse
  have proj (z : V) : π z.val = z := LinearMap.leftInverse_apply_of_inj V.ker_subtype z
  let G : Coeff m := (C 0).compl₁₂ (V.subtype.comp π) (V.subtype.comp π)
  let μ (i j : Fin m) := z2b (G (unitVec i) (unitVec j))
  let slice (x y : Cube n) (a : A) := b2z (T ![u a, v a, x, y])
  let lift (x y : Cube n) : V := J (slice x y)
  let S (i : Fin m) (x y : Cube n) := z2b ((lift x y).val i)
  have hd (a : A) := slice_alt hm ha (u a) (v a)
  have addL (x y z : Cube n) : slice (vAdd x y) z = slice x z + slice y z :=
    funext fun a => (congrArg b2z ((hd a).1.1 x y z)).trans (b2z_xor ..)
  have addR (x y z : Cube n) : slice x (vAdd y z) = slice x y + slice x z :=
    funext fun a => (congrArg b2z ((hd a).1.2 x y z)).trans (b2z_xor ..)
  have diag (x : Cube n) : slice x x = 0 := funext fun a => by simp [slice, (hd a).2 x]
  refine ⟨S, μ, ?_, fun i j => congrArg z2b (symV (π (unitVec i)) (π (unitVec j))), ?_⟩
  · intro i
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x y z
      apply b2z_inj
      simp [S, lift, addL]
    · intro x y z
      apply b2z_inj
      simp [S, lift, addR]
    · intro x
      simp [S, lift, diag, z2b]
  · have equivRead (z w : V) (e : obs z = obs w) (t : V) :
        C 0 t.val z.val = C 0 t.val w.val :=
      span_agree A ((C 0).flip z.val) ((C 0).flip w.val)
        (fun a h => congrFun e ⟨a,h⟩) t
    have obsLift (x y : Cube n) (h : allowed D x y) :
        ∃ z : V, z.val = readings B x y ∧ obs (lift x y) = obs z := by
      have hmem : readings B x y ∈ A := mem_pool.mpr ⟨x, y, h.1, h.2.1, h.2.2, rfl⟩
      let z : V := ⟨_, Submodule.subset_span (s := (A : Set (Vec m))) hmem⟩
      have e : slice x y = obs z := funext fun a => (test a x y h).1
      exact ⟨z, rfl, by change obs (J (slice x y)) = obs z; rw [e, hj]⟩
    have edge (k : Fin 3) (x y z w : Cube n) (h : allowed D x y) (h' : allowed D z w) :
        b2z (pairingVal μ (fun i => S i x y) (fun i => S i z w)) =
          C k (readings B x y) (readings B z w) := by
      obtain ⟨a, ea, h₁⟩ := obsLift x y h
      obtain ⟨b, eb, h₂⟩ := obsLift z w h'
      have hmem : readings B x y ∈ A := mem_pool.mpr ⟨x, y, h.1, h.2.1, h.2.2, rfl⟩
      calc
        _ = G (lift x y).val (lift z w).val := coeff_eval G _ _
        _ = C 0 (lift x y).val (lift z w).val := by
          change C 0 (π (lift x y).val).val (π (lift z w).val).val = _
          rw [proj, proj]
        _ = C 0 (lift z w).val (lift x y).val := symV _ _
        _ = C 0 (lift z w).val a.val := equivRead _ _ h₁ _
        _ = C 0 a.val (lift z w).val := symV _ _
        _ = C 0 a.val b.val := equivRead _ _ h₂ _
        _ = _ := by rw [ea, eb]; exact ((test ⟨_, hmem⟩ z w h').2.1 k).symm
    intro xs hdis hann
    have ok (i j : Fin 4) (hij : i ≠ j) : allowed D (xs i) (xs j) :=
      ⟨hdis i j hij, hann i, hann j⟩
    apply b2z_inj
    rw [ht xs hdis (fun i w hw' => hann i w (inc hw'))]
    simp only [pairingTensor, b2z_xor, edge 0 _ _ _ _ (ok 0 1 (by decide)) (ok 2 3 (by decide)),
      edge 1 _ _ _ _ (ok 0 2 (by decide)) (ok 1 3 (by decide)),
      edge 2 _ _ _ _ (ok 0 3 (by decide)) (ok 1 2 (by decide))]
    simp [matchingSum4, Fin.sum_univ_succ, partner, otherL, otherR, add_assoc]

theorem extract_pairings_and_residual (R : ℕ) :
    ∃ Dbound : ℕ, ∀ (n : ℕ) (H : BoolOp n),
      HasDegLe 4 H →
      HasEssentialPRLe R (polar 4 H) →
      ∃ (r : ℕ) (S : Fin r → Cube n → Cube n → Bool) (μbar : Fin r → Fin r → Bool)
        (d : ℕ) (D : Fin d → Cube n),
        r ≤ 4 * R ∧
        d ≤ Dbound ∧
        (∀ k, IsBilin (S k) ∧ ∀ x, S k x x = false) ∧
        (∀ a b, μbar a b = μbar b a) ∧
        ∀ xs : Fin 4 → Cube n,
          DisjointSupp4 xs →
          (∀ ν j, dotF2 (D j) (xs ν) = false) →
          xor (polar 4 H xs) (pairingTensor S μbar xs) = false := by
  classical
  let m := R + R
  let b := boundD R (4 * R)
  refine ⟨b + 24 * 2 ^ (4 * R) * stepRank b (4 * R) + 4 * (4 * R) * (4 * R), ?_⟩
  intro n H hdeg hr
  have hm := polar_isMultilinear hdeg
  obtain ⟨D₀, B, C, hd₀, hB, ht⟩ := split_completion hm hr
  obtain ⟨D, inc, hsize, hw⟩ := reserve hB D₀ R hd₀
  have hb : R ≤ b := boundD_mono_right R (Nat.zero_le (4 * R))
  have hp : (2 : ℕ) ^ m ≤ 2 ^ (4 * R) := by
    have h : m ≤ 4 * R := by dsimp [m]; omega
    exact Nat.pow_le_pow_right (by decide) h
  have hl : 2 * (R + m + m + m) ≤ stepRank b (4 * R) := by
    dsimp [stepRank, m]
    omega
  have hbound : D.card ≤ b + 24 * 2 ^ (4 * R) * stepRank b (4 * R) + 4 * (4 * R) * (4 * R) := calc
    _ ≤ reservationSize m R := hsize
    _ ≤ b + 2 ^ (4 * R) * stepRank b (4 * R) := Nat.add_le_add hb (Nat.mul_le_mul hp hl)
    _ ≤ _ := by rw [Nat.mul_assoc 24]; omega
  obtain ⟨S, μ, hS, hμ, he⟩ := recover hm (polar_isSymmetric H)
    (polar_isAlternating H (by decide)) hB inc ht hw
  refine ⟨m, S, μ, D.card, fun j => (D.equivFin.symm j).val, by dsimp [m]; omega,
    hbound, hS, hμ, ?_⟩
  intro xs hd hx
  have hh (ν : Fin 4) : annihilates D (xs ν) := by
    intro w hw'
    simpa using hx ν (D.equivFin ⟨w, hw'⟩)
  rw [he xs hd hh]
  simp

end PCSP45.Quartic
