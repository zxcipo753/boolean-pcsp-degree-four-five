module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.F2Core.Poly
public import PCSP45.F2Core.Ranks
public import PCSP45.F2Core.MixedLift
public import PCSP45.MixedFactors.AvoidHierarchy
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# Section 6.2–6.3: Anchored Mixed Presentations, Pullbacks, Complement Identities, and Bucket Filling

This module sets up the core infrastructure for Theorems 1.2(1) and 1.2(2):
1. `groupEval` and `MixedPres`: anchored mixed presentations with complement-closure decoders.
2. Pullback of `Mod4Quad`, `AnchoredOp`, and `MixedPres` along `Option`-valued avoiding
   substitutions `π : Fin n → Option (Fin p)`.
3. Complement identities for `Mod4Quad` (`eq:compR`) and `AnchoredOp`.
4. Frequent-weight subgroup `freqSubgroup`, size bound on outside coordinates, and the
   symmetric bucket-filling substitution (`bucket_fill_symmetric`) when `σ ∈ K`.
5. Uniform Boolean degree bound for `HasMixedGroupCubicPresentation` and initial `MixedPres`
   constructors for both Theorem 1.2(1) and Theorem 1.2(2).
-/

namespace PCSP45.MixedFactors

open PCSP45.SpecGate PCSP45.Contracts PCSP45.F2Core
open scoped BigOperators

/-! ## 1. Group Evaluation and Subgroup Cardinality -/

/-- Evaluate an anchored linear group reading `L(x, u) = ∑_i x_i w_i + u wA ∈ G`. -/
def groupEval {G : Type*} [AddCommGroup G] {n : ℕ}
    (w : Fin n → G) (wA : G) (x : Cube n) (u : Bool) : G :=
  (∑ i : Fin n, if x i then w i else 0) + (if u then wA else 0)

open Classical in
/-- Cardinality of an additive subgroup of a finite `AddCommGroup` via `Finset.filter`. -/
noncomputable def subgroupSize {G : Type} [AddCommGroup G] [Fintype G] (K : AddSubgroup G) : ℕ :=
  (Finset.univ.filter (fun g : G => g ∈ K)).card

theorem subgroupSize_pos {G : Type} [AddCommGroup G] [Fintype G] (K : AddSubgroup G) :
    1 ≤ subgroupSize K := by
  classical
  unfold subgroupSize
  exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.zero_mem⟩⟩

theorem subgroupSize_le_card {G : Type} [AddCommGroup G] [Fintype G] (K : AddSubgroup G) :
    subgroupSize K ≤ Fintype.card G := by
  classical
  unfold subgroupSize
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem subgroupSize_mono {G : Type} [AddCommGroup G] [Fintype G] {K₁ K₂ : AddSubgroup G}
    (h : K₁ ≤ K₂) : subgroupSize K₁ ≤ subgroupSize K₂ := by
  classical
  unfold subgroupSize
  apply Finset.card_le_card
  intro g hg
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hg).2⟩

theorem subgroupSize_lt_of_lt {G : Type} [AddCommGroup G] [Fintype G] {K₁ K₂ : AddSubgroup G}
    (hle : K₁ ≤ K₂) (hstrict : ∃ g ∈ K₂, g ∉ K₁) : subgroupSize K₁ < subgroupSize K₂ := by
  classical
  unfold subgroupSize
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle (Finset.mem_filter.mp hg).2⟩, ?_⟩
  intro heq
  obtain ⟨g, hg2, hg1⟩ := hstrict
  have hmem : g ∈ Finset.univ.filter (fun x : G => x ∈ K₂) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg2⟩
  rw [← heq] at hmem
  exact hg1 (Finset.mem_filter.mp hmem).2

/-! ## 2. Anchored Mixed Presentations (`MixedPres`) -/

/-- A complement-closed anchored mixed presentation of `f : BoolOp n`:
reads the anchor `u`, a weighted sum in an abelian `2`-group `G` of order `≤ Gord`,
`aR` mod-4 quadratics `R`, `aQ` binary quadratics `Q`, `aC` binary cubics `C`, and
`aF` binary quartics `F`, with every complement difference determined by strictly lower levels
and the decoder recovering `f x` for both values of `u`. -/
structure MixedPres (n Gord aF aC aR aQ : ℕ) (f : BoolOp n) where
  G : Type
  instGrp : AddCommGroup G
  instFin : Fintype G
  card_pow : ∃ e : ℕ, @Fintype.card G instFin = 2 ^ e
  card_le : @Fintype.card G instFin ≤ Gord
  w : Fin n → G
  wA : G
  R : Fin aR → Mod4Quad n
  Q : Fin aQ → AnchoredOp n
  C : Fin aC → AnchoredOp n
  F : Fin aF → AnchoredOp n
  Q_norm : ∀ l, IsNormAnchoredDegLe 2 (Q l)
  C_norm : ∀ c, IsNormAnchoredDegLe 3 (C c)
  F_norm : ∀ q, IsNormAnchoredDegLe 4 (F q)
  compR : Fin aR → Bool → G → ZMod 4
  compQ : Fin aQ → Bool → G → Bool
  compC : Fin aC → Bool → G → (Fin aR → ZMod 4) → (Fin aQ → Bool) → Bool
  compF : Fin aF → Bool → G → (Fin aR → ZMod 4) → (Fin aQ → Bool) → (Fin aC → Bool) → Bool
  compR_eq : ∀ h x u,
    (R h).eval (vAdd x vOne) (!u) - (R h).eval x u =
      compR h u (@groupEval G instGrp n w wA x u)
  compQ_eq : ∀ l x u,
    xor (Q l (vAdd x vOne) (!u)) (Q l x u) =
      compQ l u (@groupEval G instGrp n w wA x u)
  compC_eq : ∀ c x u,
    xor (C c (vAdd x vOne) (!u)) (C c x u) =
      compC c u (@groupEval G instGrp n w wA x u) (fun i => (R i).eval x u) (fun l => Q l x u)
  compF_eq : ∀ q x u,
    xor (F q (vAdd x vOne) (!u)) (F q x u) =
      compF q u (@groupEval G instGrp n w wA x u) (fun i => (R i).eval x u)
        (fun l => Q l x u) (fun c => C c x u)
  dec : Bool → G → (Fin aR → ZMod 4) → (Fin aQ → Bool) → (Fin aC → Bool) → (Fin aF → Bool) → Bool
  eval_eq : ∀ x u,
    f x = dec u (@groupEval G instGrp n w wA x u) (fun i => (R i).eval x u)
            (fun l => Q l x u) (fun c => C c x u) (fun q => F q x u)

attribute [instance] MixedPres.instGrp MixedPres.instFin

/-- The ordinary weight subgroup `H = ⟨w_i : i ∈ Fin n⟩ ≤ G`. -/
def MixedPres.ordSubgroup {n Gord aF aC aR aQ : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord aF aC aR aQ f) : AddSubgroup P.G :=
  AddSubgroup.closure (Set.range P.w)

/-- Size of the ordinary weight subgroup `|H|`. -/
noncomputable def MixedPres.ordSubgroupSize {n Gord aF aC aR aQ : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord aF aC aR aQ f) : ℕ :=
  subgroupSize P.ordSubgroup

/-! ## 3. Pullbacks of `Mod4Quad`, `AnchoredOp`, and `MixedPres` -/

/-- Pull back a `Mod4Quad n` along an `Option`-valued avoiding substitution `π : Fin n → Option (Fin p)`,
identifying `none` with the new anchor `t`. -/
def pullbackMod4Quad {n p : ℕ} (R : Mod4Quad n) (π : Fin n → Option (Fin p)) : Mod4Quad p where
  linAnchor :=
    R.linAnchor +
    (∑ i : Fin n, if π i = none then R.linOrd i else 0) +
    (∑ i : Fin n, if π i = none then R.crossAnchor i else 0) +
    (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ π i = none ∧ π j = none then R.quadOrd i j else 0)
  linOrd k :=
    (∑ i : Fin n, if π i = some k then R.linOrd i else 0) +
    (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ π i = some k ∧ π j = some k then R.quadOrd i j else 0)
  crossAnchor k :=
    (∑ i : Fin n, if π i = some k then R.crossAnchor i else 0) +
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ ((π i = some k ∧ π j = none) ∨ (π i = none ∧ π j = some k))
      then R.quadOrd i j else 0)
  quadOrd k l :=
    ∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ ((π i = some k ∧ π j = some l) ∨ (π i = some l ∧ π j = some k))
      then R.quadOrd i j else 0

private theorem sum_ite_opt_eq {p : ℕ} {α : Type*} [AddCommMonoid α]
    (o : Option (Fin p)) (y : Cube p) (t : Bool) (c : α) :
    (if (match o with | some k => y k | none => t) then c else 0) =
      (if t then (if o = none then c else 0) else 0) +
      ∑ k : Fin p, if y k then (if o = some k then c else 0) else 0 := by
  cases o with
  | none =>
    simp
  | some k₀ =>
    cases t <;> simp only [↓reduceIte, Bool.false_eq_true, reduceCtorEq, zero_add]
    all_goals
      symm
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ k₀) h

private theorem sum_ite_opt_pair {p : ℕ} {α : Type*} [AddCommMonoid α]
    (oi oj : Option (Fin p)) (y : Cube p) (t : Bool) (c : α) :
    (if (match oi with | some k => y k | none => t) = true ∧
        (match oj with | some l => y l | none => t) = true then c else 0) =
      (if t then (if oi = none ∧ oj = none then c else 0) else 0) +
      (∑ k : Fin p, if y k then (if oi = some k ∧ oj = some k then c else 0) else 0) +
      (if t then ∑ k : Fin p, if y k then
        (if (oi = some k ∧ oj = none) ∨ (oi = none ∧ oj = some k) then c else 0) else 0 else 0) +
      (∑ k : Fin p, ∑ l : Fin p, if k < l ∧ y k = true ∧ y l = true then
        (if (oi = some k ∧ oj = some l) ∨ (oi = some l ∧ oj = some k) then c else 0) else 0) := by
  cases oi with
  | none =>
    cases oj with
    | none =>
      cases t <;> simp
    | some l₀ =>
      cases t
      · simp
      · simp only [↓reduceIte, true_and, reduceCtorEq, and_false, zero_add, false_and, false_or,
          Option.some.injEq, ite_self, Finset.sum_const_zero, add_zero]
        symm
        rw [Finset.sum_eq_single l₀]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ l₀) h
  | some k₀ =>
    cases oj with
    | none =>
      cases t
      · simp
      · simp only [↓reduceIte, and_true, reduceCtorEq, and_false, zero_add, or_false,
          Option.some.injEq, ite_self, Finset.sum_const_zero, add_zero]
        symm
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ k₀) h
    | some l₀ =>
      have hcross0 : (∑ k : Fin p, if y k then
          (if (some k₀ = some k ∧ (some l₀ : Option (Fin p)) = none) ∨
              ((some k₀ : Option (Fin p)) = none ∧ some l₀ = some k) then c else 0) else 0) = 0 := by
        simp
      have hnone0 : (if t then (if (some k₀ : Option (Fin p)) = none ∧ (some l₀ : Option (Fin p)) = none
          then c else 0) else 0) = 0 := by
        cases t <;> simp
      rw [hnone0, hcross0]
      simp only [ite_self, zero_add, add_zero]
      rcases lt_trichotomy k₀ l₀ with hlt | rfl | hgt
      · have hdiag : (∑ k : Fin p, if y k then
            (if some k₀ = some k ∧ some l₀ = some k then c else 0) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : k₀ = k
          · subst hk; simp [hlt.ne']
          · simp [hk]
        have hpair : (∑ k : Fin p, ∑ l : Fin p, if k < l ∧ y k = true ∧ y l = true then
            (if (some k₀ = some k ∧ some l₀ = some l) ∨ (some k₀ = some l ∧ some l₀ = some k)
             then c else 0) else 0) = if y k₀ = true ∧ y l₀ = true then c else 0 := by
          rw [Finset.sum_eq_single k₀]
          · rw [Finset.sum_eq_single l₀]
            · simp [hlt]
            · intro l _ hl
              by_cases h1 : k₀ = l
              · subst h1; simp
              · simp [Ne.symm hl, h1]
            · intro h; exact absurd (Finset.mem_univ l₀) h
          · intro k _ hk
            apply Finset.sum_eq_zero
            intro l _
            by_cases hkl : k < l
            · have hne1 : ¬ (k₀ = k ∧ l₀ = l) := fun h => hk h.1.symm
              have hne2 : ¬ (k₀ = l ∧ l₀ = k) := by
                rintro ⟨rfl, rfl⟩; exact not_lt_of_gt hlt hkl
              simp [hne1, hne2]
            · simp [hkl]
          · intro h; exact absurd (Finset.mem_univ k₀) h
        rw [hdiag, zero_add, hpair]
      · have hdiag : (∑ k : Fin p, if y k then
            (if some k₀ = some k ∧ some k₀ = some k then c else 0) else 0) =
            if y k₀ = true then c else 0 := by
          rw [Finset.sum_eq_single k₀]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ k₀) h
        have hpair : (∑ k : Fin p, ∑ l : Fin p, if k < l ∧ y k = true ∧ y l = true then
            (if (some k₀ = some k ∧ some k₀ = some l) ∨ (some k₀ = some l ∧ some k₀ = some k)
             then c else 0) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          apply Finset.sum_eq_zero; intro l _
          by_cases hkl : k < l
          · have hno : ¬ (k₀ = k ∧ k₀ = l) := by
              rintro ⟨rfl, h⟩; exact hkl.ne h
            have hno2 : ¬ (k₀ = l ∧ k₀ = k) := by
              rintro ⟨rfl, h⟩; exact hkl.ne' h
            simp [hno, hno2]
          · simp [hkl]
        rw [hdiag, hpair, add_zero]
        simp
      · have hdiag : (∑ k : Fin p, if y k then
            (if some k₀ = some k ∧ some l₀ = some k then c else 0) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : k₀ = k
          · subst hk; simp [hgt.ne]
          · simp [hk]
        have hpair : (∑ k : Fin p, ∑ l : Fin p, if k < l ∧ y k = true ∧ y l = true then
            (if (some k₀ = some k ∧ some l₀ = some l) ∨ (some k₀ = some l ∧ some l₀ = some k)
             then c else 0) else 0) = if y k₀ = true ∧ y l₀ = true then c else 0 := by
          rw [Finset.sum_eq_single l₀]
          · rw [Finset.sum_eq_single k₀]
            · simp [hgt, and_comm]
            · intro l _ hl
              by_cases h1 : l₀ = l
              · subst h1; simp
              · simp [Ne.symm hl, h1]
            · intro h; exact absurd (Finset.mem_univ k₀) h
          · intro k _ hk
            apply Finset.sum_eq_zero
            intro l _
            by_cases hkl : k < l
            · have hne1 : ¬ (k₀ = k ∧ l₀ = l) := by
                rintro ⟨rfl, rfl⟩; exact not_lt_of_gt hgt hkl
              have hne2 : ¬ (k₀ = l ∧ l₀ = k) := fun h => hk h.2.symm
              simp [hne1, hne2]
            · simp [hkl]
          · intro h; exact absurd (Finset.mem_univ l₀) h
        rw [hdiag, zero_add, hpair]

private theorem sum_swap3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (f : α → β → γ → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  have h1 : (∑ a, ∑ b, ∑ c, f a b c) = ∑ a, ∑ c, ∑ b, f a b c :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [h1, Finset.sum_comm]

private theorem sum_swap4 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  rw [sum_swap3 (f := fun a b c => ∑ d, f a b c d)]
  exact Finset.sum_congr rfl (fun c _ => sum_swap3 (f := fun a b d => f a b c d))

theorem eval_pullbackMod4Quad {n p : ℕ} (R : Mod4Quad n) (π : Fin n → Option (Fin p))
    (y : Cube p) (t : Bool) :
    (pullbackMod4Quad R π).eval y t = R.eval (evalOpt π y t) t := by
  have h1 : (∑ i : Fin n, if evalOpt π y t i then R.linOrd i else 0) =
      (if t then ∑ i : Fin n, if π i = none then R.linOrd i else 0 else 0) +
      ∑ k : Fin p, if y k then ∑ i : Fin n, if π i = some k then R.linOrd i else 0 else 0 := by
    have hpt (i : Fin n) : (if evalOpt π y t i then R.linOrd i else 0) =
        (if t then (if π i = none then R.linOrd i else 0) else 0) +
        ∑ k : Fin p, if y k then (if π i = some k then R.linOrd i else 0) else 0 :=
      sum_ite_opt_eq (π i) y t (R.linOrd i)
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · cases t <;> simp
    · apply Finset.sum_congr rfl; intro k _; cases y k <;> simp
  have h2 : (if t then ∑ i : Fin n, if evalOpt π y t i then R.crossAnchor i else 0 else 0) =
      (if t then ∑ i : Fin n, if π i = none then R.crossAnchor i else 0 else 0) +
      (if t then ∑ k : Fin p, if y k then ∑ i : Fin n, if π i = some k
        then R.crossAnchor i else 0 else 0 else 0) := by
    cases t
    · simp
    · simp only [↓reduceIte]
      have hpt (i : Fin n) : (if evalOpt π y true i then R.crossAnchor i else 0) =
          (if true then (if π i = none then R.crossAnchor i else 0) else 0) +
          ∑ k : Fin p, if y k then (if π i = some k then R.crossAnchor i else 0) else 0 :=
        sum_ite_opt_eq (π i) y true (R.crossAnchor i)
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl; intro k _; cases y k <;> simp
  have h3 : (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ evalOpt π y t i = true ∧ evalOpt π y t j = true then R.quadOrd i j else 0) =
      (if t then ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ π i = none ∧ π j = none then R.quadOrd i j else 0 else 0) +
      (∑ k : Fin p, if y k then ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ π i = some k ∧ π j = some k then R.quadOrd i j else 0 else 0) +
      (if t then ∑ k : Fin p, if y k then ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ ((π i = some k ∧ π j = none) ∨ (π i = none ∧ π j = some k))
        then R.quadOrd i j else 0 else 0 else 0) +
      (∑ k : Fin p, ∑ l : Fin p, if k < l ∧ y k = true ∧ y l = true then
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ ((π i = some k ∧ π j = some l) ∨ (π i = some l ∧ π j = some k))
          then R.quadOrd i j else 0 else 0) := by
    have hpt (i j : Fin n) :
        (if i < j ∧ evalOpt π y t i = true ∧ evalOpt π y t j = true then R.quadOrd i j else 0) =
        (if t then (if i < j ∧ π i = none ∧ π j = none then R.quadOrd i j else 0) else 0) +
        (∑ k : Fin p, if y k then (if i < j ∧ π i = some k ∧ π j = some k then R.quadOrd i j else 0) else 0) +
        (if t then ∑ k : Fin p, if y k then
          (if i < j ∧ ((π i = some k ∧ π j = none) ∨ (π i = none ∧ π j = some k))
           then R.quadOrd i j else 0) else 0 else 0) +
        (∑ k : Fin p, ∑ l : Fin p, if k < l ∧ y k = true ∧ y l = true then
          (if i < j ∧ ((π i = some k ∧ π j = some l) ∨ (π i = some l ∧ π j = some k))
           then R.quadOrd i j else 0) else 0) := by
      by_cases hij : i < j
      · simp only [hij, true_and]
        exact sum_ite_opt_pair (π i) (π j) y t (R.quadOrd i j)
      · simp [hij]
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · congr 1
        · cases t <;> simp
        · rw [sum_swap3]
          apply Finset.sum_congr rfl; intro k _
          cases y k <;> simp
      · cases t
        · simp
        · simp only [↓reduceIte]
          rw [sum_swap3]
          apply Finset.sum_congr rfl; intro k _
          cases y k <;> simp
    · rw [sum_swap4]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro l _
      by_cases hkl : k < l ∧ y k = true ∧ y l = true <;> simp [hkl]
  have hL1 : (if t then R.linAnchor +
      (∑ i : Fin n, if π i = none then R.linOrd i else 0) +
      (∑ i : Fin n, if π i = none then R.crossAnchor i else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ π i = none ∧ π j = none then R.quadOrd i j else 0)
      else 0) =
      (if t then R.linAnchor else 0) +
      (if t then ∑ i : Fin n, if π i = none then R.linOrd i else 0 else 0) +
      (if t then ∑ i : Fin n, if π i = none then R.crossAnchor i else 0 else 0) +
      (if t then ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ π i = none ∧ π j = none then R.quadOrd i j else 0 else 0) := by
    cases t <;> simp
  have hL2 : (∑ k : Fin p, if y k then
      (∑ i : Fin n, if π i = some k then R.linOrd i else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ π i = some k ∧ π j = some k then R.quadOrd i j else 0)
      else 0) =
      (∑ k : Fin p, if y k then ∑ i : Fin n, if π i = some k then R.linOrd i else 0 else 0) +
      (∑ k : Fin p, if y k then ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ π i = some k ∧ π j = some k then R.quadOrd i j else 0 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; cases y k <;> simp
  have hL3 : (if t then ∑ k : Fin p, if y k then
      (∑ i : Fin n, if π i = some k then R.crossAnchor i else 0) +
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ ((π i = some k ∧ π j = none) ∨ (π i = none ∧ π j = some k))
        then R.quadOrd i j else 0)
      else 0 else 0) =
      (if t then ∑ k : Fin p, if y k then ∑ i : Fin n, if π i = some k then R.crossAnchor i else 0 else 0 else 0) +
      (if t then ∑ k : Fin p, if y k then ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ ((π i = some k ∧ π j = none) ∨ (π i = none ∧ π j = some k))
        then R.quadOrd i j else 0 else 0 else 0) := by
    cases t
    · simp
    · simp only [↓reduceIte]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _; cases y k <;> simp
  unfold Mod4Quad.eval pullbackMod4Quad
  rw [hL1, hL2, hL3, h1, h2, h3]
  abel

/-- Pull back an `AnchoredOp n` along an `Option`-valued substitution `π : Fin n → Option (Fin p)`. -/
def pullbackAnchored {n p : ℕ} (f : AnchoredOp n) (π : Fin n → Option (Fin p)) : AnchoredOp p :=
  fun y t => f (evalOpt π y t) t

theorem isNormAnchoredDegLe_pullbackAnchored {n p d : ℕ} {f : AnchoredOp n}
    (hf : IsNormAnchoredDegLe d f) (π : Fin n → Option (Fin p)) :
    IsNormAnchoredDegLe d (pullbackAnchored f π) := by
  refine ⟨?_, ?_⟩
  · have hz : evalOpt π vZero false = vZero := by
      funext i; cases hpi : π i <;> simp [evalOpt, hpi, vZero]
    simpa [pullbackAnchored, hz] using hf.1
  · let A : Cube (p + 1) → Cube (n + 1) :=
      fun z => cons (z 0) (evalOpt π (tail z) (z 0))
    have hA : IsLinearMap A := by
      intro x y
      funext i
      induction i using Fin.cases with
      | zero => simp [A, vAdd]
      | succ i =>
        cases hpi : π i <;> simp [A, evalOpt, hpi, vAdd, cons, tail]
    have hcomp := degree_linear_comp hf.2 A hA
    have heq : (fun z : Cube (p + 1) => pullbackAnchored f π (fun i => z i.succ) (z 0)) =
        (fun z => f (fun i => A z i.succ) (A z 0)) := by
      funext z
      rfl
    rwa [heq]

theorem evalOpt_complement {n p : ℕ} (π : Fin n → Option (Fin p)) (y : Cube p) (t : Bool) :
    evalOpt π (vAdd y vOne) (!t) = vAdd (evalOpt π y t) vOne := by
  funext i
  cases hpi : π i <;> simp [evalOpt, hpi, vAdd, vOne]

/-- Pull back a `MixedPres` along an `Option`-valued avoiding realization `f (evalOpt π y t) = h y`,
preserving `G`, `aF`, `aC`, `aR`, `aQ`, and all complement-closure decoders identically. -/
def MixedPres.pullbackOpt {n p Gord aF aC aR aQ : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord aF aC aR aQ f)
    (π : Fin n → Option (Fin p)) (h : BoolOp p)
    (hval : ∀ (y : Cube p) (t : Bool), f (evalOpt π y t) = h y) :
    MixedPres p Gord aF aC aR aQ h :=
  let w' : Fin p → P.G := fun k => ∑ i : Fin n, if π i = some k then P.w i else 0
  let wA' : P.G := P.wA + ∑ i : Fin n, if π i = none then P.w i else 0
  have hgroup (y : Cube p) (t : Bool) :
      groupEval w' wA' y t = groupEval P.w P.wA (evalOpt π y t) t := by
    have h1 : (∑ i : Fin n, if evalOpt π y t i then P.w i else 0) =
        (if t then ∑ i : Fin n, if π i = none then P.w i else 0 else 0) +
        ∑ k : Fin p, if y k then ∑ i : Fin n, if π i = some k then P.w i else 0 else 0 := by
      have hpt (i : Fin n) : (if evalOpt π y t i then P.w i else 0) =
          (if t then (if π i = none then P.w i else 0) else 0) +
          ∑ k : Fin p, if y k then (if π i = some k then P.w i else 0) else 0 :=
        sum_ite_opt_eq (π i) y t (P.w i)
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · cases t <;> simp
      · apply Finset.sum_congr rfl; intro k _; cases y k <;> simp
    have h2 : (if t then wA' else 0) =
        (if t then P.wA else 0) + (if t then ∑ i : Fin n, if π i = none then P.w i else 0 else 0) := by
      cases t <;> simp [wA']
    unfold groupEval
    rw [h1, h2]
    change (∑ k : Fin p, if y k then ∑ i : Fin n, if π i = some k then P.w i else 0 else 0) + _ = _
    abel
  { G := P.G
    instGrp := P.instGrp
    instFin := P.instFin
    card_pow := P.card_pow
    card_le := P.card_le
    w := w'
    wA := wA'
    R := fun i => pullbackMod4Quad (P.R i) π
    Q := fun l => pullbackAnchored (P.Q l) π
    C := fun c => pullbackAnchored (P.C c) π
    F := fun q => pullbackAnchored (P.F q) π
    Q_norm := fun l => isNormAnchoredDegLe_pullbackAnchored (P.Q_norm l) π
    C_norm := fun c => isNormAnchoredDegLe_pullbackAnchored (P.C_norm c) π
    F_norm := fun q => isNormAnchoredDegLe_pullbackAnchored (P.F_norm q) π
    compR := P.compR
    compQ := P.compQ
    compC := P.compC
    compF := P.compF
    compR_eq := fun i y t => by
      simp only [eval_pullbackMod4Quad, evalOpt_complement, hgroup]
      exact P.compR_eq i (evalOpt π y t) t
    compQ_eq := fun l y t => by
      simp only [pullbackAnchored, evalOpt_complement, hgroup]
      exact P.compQ_eq l (evalOpt π y t) t
    compC_eq := fun c y t => by
      simp only [pullbackAnchored, eval_pullbackMod4Quad, evalOpt_complement, hgroup]
      exact P.compC_eq c (evalOpt π y t) t
    compF_eq := fun q y t => by
      simp only [pullbackAnchored, eval_pullbackMod4Quad, evalOpt_complement, hgroup]
      exact P.compF_eq q (evalOpt π y t) t
    dec := P.dec
    eval_eq := fun y t => by
      simp only [pullbackAnchored, eval_pullbackMod4Quad, hgroup, ← hval y t]
      exact P.eval_eq (evalOpt π y t) t }

theorem MixedPres.pullbackOpt_ordSubgroupSize_le {n p Gord aF aC aR aQ : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord aF aC aR aQ f)
    (K : AddSubgroup P.G) (π : Fin n → Option (Fin p)) (h : BoolOp p)
    (hval : ∀ (y : Cube p) (t : Bool), f (evalOpt π y t) = h y)
    (havoid : ∀ i : Fin n, P.w i ∉ K → π i = none) :
    (P.pullbackOpt π h hval).ordSubgroupSize ≤ subgroupSize K := by
  have hle : AddSubgroup.closure (Set.range (fun k : Fin p =>
      ∑ i : Fin n, if π i = some k then P.w i else 0)) ≤ K := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    apply K.sum_mem
    intro i _
    by_cases hpi : π i = some k
    · simp only [hpi, ↓reduceIte]
      by_contra hnot
      have hnone := havoid i hnot
      rw [hnone] at hpi
      cases hpi
    · simp [hpi, K.zero_mem]
  exact subgroupSize_mono hle

/-! ## 4. Complement Identities for `Mod4Quad` (`eq:compR`) and `AnchoredOp` -/

/-- Ordinary linear coefficients of `D_R(x, u)` in `eq:compR`. -/
def mod4CompLinOrd {n : ℕ} (R : Mod4Quad n) (i : Fin n) : ZMod 4 :=
  2 * R.linOrd i + R.crossAnchor i +
    ∑ j : Fin n, if i < j then R.quadOrd i j else if j < i then R.quadOrd j i else 0

/-- Anchor linear coefficient of `D_R(x, u)` in `eq:compR`. -/
def mod4CompLinAnchor {n : ℕ} (R : Mod4Quad n) : ZMod 4 :=
  2 * R.linAnchor + ∑ i : Fin n, R.crossAnchor i

/-- Equation `eq:compR`: `R(1 - x, 1 - u) - R(x, u) = R(1, 1) - D_R(x, u)` in `ZMod 4`. -/
theorem mod4Quad_eval_complement_sub {n : ℕ} (R : Mod4Quad n) (x : Cube n) (u : Bool) :
    R.eval (vAdd x vOne) (!u) - R.eval x u =
      R.eval vOne true - groupEval (mod4CompLinOrd R) (mod4CompLinAnchor R) x u := by
  have linSub (b : Bool) (c : ZMod 4) :
      (if !b then c else 0) - (if b then c else 0) = c - (if b then 2 * c else 0) := by
    cases b <;> (simp; try ring)
  have pairSub (a b : Bool) (c : ZMod 4) :
      (if (!a) = true ∧ (!b) = true then c else 0) - (if a = true ∧ b = true then c else 0) =
      c - (if a then c else 0) - (if b then c else 0) := by
    cases a <;> cases b <;> simp
  have hpair_ord :
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ (vAdd x vOne) i = true ∧ (vAdd x vOne) j = true then R.quadOrd i j else 0) -
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ x i = true ∧ x j = true then R.quadOrd i j else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then R.quadOrd i j else 0) -
      (∑ i : Fin n, if x i then
        ∑ j : Fin n, (if i < j then R.quadOrd i j else if j < i then R.quadOrd j i else 0) else 0) := by
    have hstep (i j : Fin n) :
        (if i < j ∧ (vAdd x vOne) i = true ∧ (vAdd x vOne) j = true then R.quadOrd i j else 0) -
        (if i < j ∧ x i = true ∧ x j = true then R.quadOrd i j else 0) =
        (if i < j then R.quadOrd i j else 0) -
        (if x i then (if i < j then R.quadOrd i j else 0) else 0) -
        (if x j then (if i < j then R.quadOrd i j else 0) else 0) := by
      by_cases hij : i < j
      · have hnot (k : Fin n) : (vAdd x vOne) k = !(x k) := by simp [vAdd, vOne]
        simp only [hij, true_and, hnot, ↓reduceIte]
        exact pairSub (x i) (x j) (R.quadOrd i j)
      · simp [hij]
    simp_rw [← Finset.sum_sub_distrib, hstep, Finset.sum_sub_distrib]
    have hsplit :
        (∑ i : Fin n, if x i then
          ∑ j : Fin n, (if i < j then R.quadOrd i j else if j < i then R.quadOrd j i else 0) else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if x i then (if i < j then R.quadOrd i j else 0) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if x j then (if i < j then R.quadOrd i j else 0) else 0) := by
      rw [Finset.sum_comm (f := fun i j => if x j then (if i < j then R.quadOrd i j else 0) else 0)]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      cases hxi : x i
      · simp
      · simp only [↓reduceIte, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt, hlt.not_gt]
        · simp
        · simp [hgt, hgt.not_gt]
    rw [hsplit]
    abel
  have hcross :
      (if !u then ∑ i : Fin n, if (vAdd x vOne) i then R.crossAnchor i else 0 else 0) -
      (if u then ∑ i : Fin n, if x i then R.crossAnchor i else 0 else 0) =
      (∑ i : Fin n, R.crossAnchor i) -
      (if u then ∑ i : Fin n, R.crossAnchor i else 0) -
      (∑ i : Fin n, if x i then R.crossAnchor i else 0) := by
    have h1 : (if !u then ∑ i : Fin n, if (vAdd x vOne) i then R.crossAnchor i else 0 else 0) =
        ∑ i : Fin n, if (!u) = true ∧ (!(x i)) = true then R.crossAnchor i else 0 := by
      cases u <;> simp [vAdd, vOne]
    have h2 : (if u then ∑ i : Fin n, if x i then R.crossAnchor i else 0 else 0) =
        ∑ i : Fin n, if u = true ∧ x i = true then R.crossAnchor i else 0 := by
      cases u <;> simp
    rw [h1, h2, ← Finset.sum_sub_distrib]
    simp_rw [pairSub, Finset.sum_sub_distrib]
    have h3 : (∑ i : Fin n, if u then R.crossAnchor i else 0) =
        if u then ∑ i : Fin n, R.crossAnchor i else 0 := by cases u <;> simp
    rw [h3]
  have hlin :
      (∑ i : Fin n, if (vAdd x vOne) i then R.linOrd i else 0) -
      (∑ i : Fin n, if x i then R.linOrd i else 0) =
      (∑ i : Fin n, R.linOrd i) - (∑ i : Fin n, if x i then 2 * R.linOrd i else 0) := by
    rw [← Finset.sum_sub_distrib]
    have hpt (i : Fin n) : (if (vAdd x vOne) i then R.linOrd i else 0) -
        (if x i then R.linOrd i else 0) =
        R.linOrd i - (if x i then 2 * R.linOrd i else 0) := by
      simpa [vAdd, vOne] using linSub (x i) (R.linOrd i)
    simp_rw [hpt, Finset.sum_sub_distrib]
  have hanc : (if !u then R.linAnchor else 0) - (if u then R.linAnchor else 0) =
      R.linAnchor - (if u then 2 * R.linAnchor else 0) := linSub u R.linAnchor
  have hgrp : groupEval (mod4CompLinOrd R) (mod4CompLinAnchor R) x u =
      (∑ i : Fin n, if x i then 2 * R.linOrd i else 0) +
      (∑ i : Fin n, if x i then R.crossAnchor i else 0) +
      (∑ i : Fin n, if x i then
        ∑ j : Fin n, (if i < j then R.quadOrd i j else if j < i then R.quadOrd j i else 0) else 0) +
      (if u then 2 * R.linAnchor else 0) +
      (if u then ∑ i : Fin n, R.crossAnchor i else 0) := by
    unfold groupEval mod4CompLinOrd mod4CompLinAnchor
    have hA : (∑ i : Fin n, if x i then 2 * R.linOrd i + R.crossAnchor i +
        ∑ j : Fin n, (if i < j then R.quadOrd i j else if j < i then R.quadOrd j i else 0) else 0) =
        (∑ i : Fin n, if x i then 2 * R.linOrd i else 0) +
        (∑ i : Fin n, if x i then R.crossAnchor i else 0) +
        (∑ i : Fin n, if x i then
          ∑ j : Fin n, (if i < j then R.quadOrd i j else if j < i then R.quadOrd j i else 0) else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; cases x i <;> simp
    have hB : (if u then 2 * R.linAnchor + ∑ i : Fin n, R.crossAnchor i else 0) =
        (if u then 2 * R.linAnchor else 0) + (if u then ∑ i : Fin n, R.crossAnchor i else 0) := by
      cases u <;> simp
    rw [hA, hB]
    abel
  have hone : R.eval vOne true =
      R.linAnchor + (∑ i : Fin n, R.linOrd i) + (∑ i : Fin n, R.crossAnchor i) +
      (∑ i : Fin n, ∑ j : Fin n, if i < j then R.quadOrd i j else 0) := by
    simp [Mod4Quad.eval, vOne]
  rw [hgrp, hone]
  unfold Mod4Quad.eval
  linear_combination hanc + hlin + hcross + hpair_ord

/-- Any normalized degree-`≤ 1` Boolean function is `𝔽₂`-linear. -/
theorem degLe_one_isLinear {n : ℕ} {f : BoolOp n} (hf : HasDegLe 1 f) (h0 : f vZero = false) :
    ∀ x y : Cube n, f (vAdd x y) = xor (f x) (f y) := by
  intro x y
  have hconst := degree_zero_constant (degree_rawDiff hf y) x vZero
  simp only [rawDiff, zero_vAdd, h0, Bool.xor_false] at hconst
  cases a : f (vAdd x y) <;> cases b : f x <;> cases c : f y <;> simp_all

/-- Normalized complement derivative of an anchored Boolean operation `f(x, u)`. -/
def anchoredNormCompDeriv {n : ℕ} (f : AnchoredOp n) : AnchoredOp n :=
  fun x u => xor (xor (f (vAdd x vOne) (!u)) (f x u)) (f vOne true)

theorem isNormAnchoredDegLe_anchoredNormCompDeriv {n d : ℕ} {f : AnchoredOp n}
    (hf : IsNormAnchoredDegLe d f) :
    IsNormAnchoredDegLe (d - 1) (anchoredNormCompDeriv f) := by
  refine ⟨?_, ?_⟩
  · unfold anchoredNormCompDeriv
    have hv : vAdd (vZero : Cube n) vOne = vOne := zero_vAdd vOne
    simp [hv, hf.1]
  · let F : BoolOp (n + 1) := fun z => f (tail z) (z 0)
    have hF : HasDegLe (d - 1) (normCompDeriv F) := degree_normCompDeriv hf.2
    have heq : (fun z : Cube (n + 1) => anchoredNormCompDeriv f (fun i => z i.succ) (z 0)) =
        normCompDeriv F := by
      funext z
      have h1 : vAdd (fun i : Fin n => z i.succ) vOne = tail (vAdd vOne z) := by
        funext i; simp [tail, vAdd, vOne, Bool.xor_comm]
      have h2 : (!(z 0)) = (vAdd vOne z) 0 := by simp [vAdd, vOne]
      unfold anchoredNormCompDeriv normCompDeriv F
      rw [h1, h2]
      rfl
    rwa [heq]

/-- An ordinary `BoolOp n` viewed as an `AnchoredOp n` independent of `u`, normalized at zero. -/
def liftNormOrd {n : ℕ} (f : BoolOp n) : AnchoredOp n :=
  fun x _ => xor (f x) (f vZero)

theorem isNormAnchoredDegLe_liftNormOrd {n d : ℕ} {f : BoolOp n} (hf : HasDegLe d f) :
    IsNormAnchoredDegLe d (liftNormOrd f) := by
  refine ⟨by simp [liftNormOrd], ?_⟩
  have hcomp : HasDegLe d (fun z : Cube (n + 1) => f (tail z)) :=
    degree_linear_comp hf tail (fun _ _ => rfl)
  exact degree_add hcomp (degree_const (f vZero))

/-- Extract the linear `ZMod 2` weights representing `anchoredNormCompDeriv Q` for a quadratic `Q`. -/
theorem anchoredQuad_comp_linear {n : ℕ} {Q : AnchoredOp n} (hQ : IsNormAnchoredDegLe 2 Q) :
    ∃ (wQ : Fin n → ZMod 2) (wAQ : ZMod 2) (c : Bool),
      ∀ x u, xor (Q (vAdd x vOne) (!u)) (Q x u) =
        xor (decide (groupEval wQ wAQ x u = 1)) c := by
  let g : BoolOp (n + 1) := fun z => anchoredNormCompDeriv Q (tail z) (z 0)
  have hg_deg : HasDegLe 1 g := (isNormAnchoredDegLe_anchoredNormCompDeriv hQ).2
  have hg_zero : g vZero = false := (isNormAnchoredDegLe_anchoredNormCompDeriv hQ).1
  have hg_lin : ∀ x y, g (vAdd x y) = xor (g x) (g y) := degLe_one_isLinear hg_deg hg_zero
  let wQ : Fin n → ZMod 2 := fun i => if g (stdBasis i.succ) then 1 else 0
  let wAQ : ZMod 2 := if g (stdBasis 0) then 1 else 0
  refine ⟨wQ, wAQ, Q vOne true, fun x u => ?_⟩
  have hdot : g (cons u x) = dotF2 (fun i => g (stdBasis i)) (cons u x) :=
    (linear_coordinates g hg_lin (cons u x)).symm
  have hcons_eq : (fun i : Fin (n + 1) => g (stdBasis i)) =
      cons (g (stdBasis 0)) (fun i : Fin n => g (stdBasis i.succ)) := by
    funext i; induction i using Fin.cases <;> rfl
  have hval : decide (groupEval wQ wAQ x u = 1) = g (cons u x) := by
    rw [hdot, hcons_eq, dotF2_cons]
    have hsum : (∑ i : Fin n, if x i then wQ i else 0) =
        if dotF2 (fun i => g (stdBasis i.succ)) x then (1 : ZMod 2) else 0 := by
      unfold dotF2
      have haux (S : Finset (Fin n)) (p : Fin n → Bool) :
          (∑ i ∈ S, if p i then (1 : ZMod 2) else 0) = if finsetXor S p then 1 else 0 := by
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, finsetXor_insert ha, ih]
          cases p a <;> cases finsetXor S p <;> decide
      have hite (i : Fin n) : (if x i then wQ i else 0) =
          if (g (stdBasis i.succ) && x i) then (1 : ZMod 2) else 0 := by
        cases x i <;> cases hg : g (stdBasis i.succ) <;> simp [wQ, hg]
      simp_rw [hite]
      exact haux Finset.univ (fun i => g (stdBasis i.succ) && x i)
    unfold groupEval
    rw [hsum]
    cases u <;> cases h0 : g (stdBasis 0) <;> cases dotF2 (fun i => g (stdBasis i.succ)) x <;>
      simp [wAQ, h0]
  rw [hval]
  simp only [g, anchoredNormCompDeriv, tail_cons, cons_zero]
  cases Q (vAdd x vOne) (!u) <;> cases Q x u <;> cases Q vOne true <;> rfl

/-! ## 5. Frequent-Weight Subgroup and Symmetric Bucket Filling -/

open Classical in
/-- Set of weights occurring at least `r * |G|` times among the ordinary coordinates. -/
noncomputable def freqSet {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (r : ℕ) (w : Fin n → G) : Finset G :=
  Finset.univ.filter (fun a : G => r * Fintype.card G ≤ (Finset.univ.filter (fun i : Fin n => w i = a)).card)

/-- Subgroup `K ≤ G` generated by the frequent ordinary weights. -/
noncomputable def freqSubgroup {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (r : ℕ) (w : Fin n → G) : AddSubgroup G :=
  AddSubgroup.closure (freqSet r w : Set G)

theorem freqSubgroup_le_ordSubgroup {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    {r : ℕ} (hr : 1 ≤ r) (w : Fin n → G) :
    freqSubgroup r w ≤ AddSubgroup.closure (Set.range w) := by
  classical
  rw [freqSubgroup, AddSubgroup.closure_le]
  intro a ha
  have hmem : a ∈ freqSet r w := ha
  have hge := (Finset.mem_filter.mp hmem).2
  have hpos : 0 < (Finset.univ.filter (fun i : Fin n => w i = a)).card := by
    have hgpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
    have hmul : 0 < r * Fintype.card G := Nat.mul_pos hr hgpos
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact AddSubgroup.subset_closure ⟨i, (Finset.mem_filter.mp hi).2⟩

open Classical in
/-- At most `r * |G|^2` ordinary coordinates have weight outside `K = freqSubgroup r w`. -/
theorem card_outside_freqSubgroup_le {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (r : ℕ) (w : Fin n → G) :
    (Finset.univ.filter (fun i : Fin n => w i ∉ freqSubgroup r w)).card ≤
      r * Fintype.card G * Fintype.card G := by
  let S := Finset.univ.filter (fun i : Fin n => w i ∉ freqSubgroup r w)
  have hpart : S.card = ∑ a : G, (S.filter (fun i => w i = a)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp
    · intro a _ b _ hab
      exact Finset.disjoint_left.mpr (fun i ha hb =>
        hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
  rw [hpart]
  have hterm (a : G) : (S.filter (fun i => w i = a)).card ≤ r * Fintype.card G := by
    by_cases ha : a ∈ freqSubgroup r w
    · have hempty : S.filter (fun i => w i = a) = ∅ := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hnot, rfl⟩
        exact hnot ha
      simp [hempty]
    · have hnotfreq : a ∉ freqSet r w := fun hf => ha (AddSubgroup.subset_closure hf)
      have hlt : (Finset.univ.filter (fun i : Fin n => w i = a)).card < r * Fintype.card G := by
        by_contra hge
        push Not at hge
        exact hnotfreq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      have hsub : S.filter (fun i => w i = a) ⊆ Finset.univ.filter (fun i : Fin n => w i = a) :=
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      exact (Finset.card_le_card hsub).trans (Nat.le_of_lt hlt)
  calc
    (∑ a : G, (S.filter (fun i => w i = a)).card)
      ≤ ∑ _a : G, r * Fintype.card G := Finset.sum_le_sum (fun a _ => hterm a)
    _ = Fintype.card G * (r * Fintype.card G) := by simp
    _ = r * Fintype.card G * Fintype.card G := by ring

/-- Every element of `AddSubgroup.closure S` in a finite abelian group `G` is a nonnegative
combination `∑ a, c a • a` supported on `S` with all coefficients `< |G|`. -/
private theorem exists_bounded_nat_comb {G : Type} [AddCommGroup G] [Fintype G]
    (S : Finset G) {τ : G} (hτ : τ ∈ AddSubgroup.closure (S : Set G)) :
    ∃ c : G → ℕ, (∀ a, a ∉ S → c a = 0) ∧ (∀ a, c a < Fintype.card G) ∧
      (∑ a : G, c a • a) = τ := by
  classical
  let N := Fintype.card G
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨0⟩
  have hNzero (a : G) : N • a = 0 := card_nsmul_eq_zero
  have hmod_smul (k : ℕ) (a : G) : (k % N) • a = k • a := by
    have hdiv : k = N * (k / N) + k % N := (Nat.div_add_mod k N).symm
    conv_rhs => rw [hdiv, add_nsmul, mul_comm N (k / N), mul_nsmul, hNzero, zero_add]
  refine AddSubgroup.closure_induction
    (p := fun g _ => ∃ c : G → ℕ, (∀ a, a ∉ S → c a = 0) ∧ (∀ a, c a < N) ∧
      (∑ a : G, c a • a) = g) ?_ ?_ ?_ ?_ hτ
  · intro x hx
    refine ⟨fun a => if a = x then 1 % N else 0, ?_, ?_, ?_⟩
    · intro a ha
      have hne : a ≠ x := fun h => ha (h ▸ hx)
      simp [hne]
    · intro a
      by_cases hax : a = x
      · simp [hax, Nat.mod_lt 1 hNpos]
      · simp [hax, hNpos]
    · rw [Finset.sum_eq_single x]
      · simp [hmod_smul]
      · intro a _ hax; simp [hax]
      · intro h; exact absurd (Finset.mem_univ x) h
  · refine ⟨fun _ => 0, fun _ _ => rfl, fun _ => hNpos, by simp⟩
  · rintro x y _ _ ⟨c₁, hs₁, hlt₁, heq₁⟩ ⟨c₂, hs₂, hlt₂, heq₂⟩
    refine ⟨fun a => (c₁ a + c₂ a) % N, ?_, fun a => Nat.mod_lt _ hNpos, ?_⟩
    · intro a ha; simp [hs₁ a ha, hs₂ a ha]
    · simp_rw [hmod_smul, add_nsmul, Finset.sum_add_distrib, heq₁, heq₂]
  · rintro x _ ⟨c₁, hs₁, hlt₁, heq₁⟩
    refine ⟨fun a => (N - c₁ a) % N, ?_, fun a => Nat.mod_lt _ hNpos, ?_⟩
    · intro a ha; simp [hs₁ a ha]
    · apply eq_neg_of_add_eq_zero_left
      rw [← heq₁, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro a _
      rw [hmod_smul, ← add_nsmul, Nat.sub_add_cancel (Nat.le_of_lt (hlt₁ a)), hNzero]

/-- **Bucket Filling Lemma** (Section 6.3):
When `σ = ∑ i, w i` belongs to `K = freqSubgroup r w` for odd `r ≥ 3` and a `2`-group `G`,
there is an ordinary substitution `π₀ : Fin n → Fin r` making the anchored group table
`y ↦ groupEval w wA (y ∘ π₀) (parityOp r y)` symmetric. -/
theorem bucket_fill_symmetric {r e n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (hr : 3 ≤ r) (hodd : r % 2 = 1) (hcard : Fintype.card G = 2 ^ e)
    (w : Fin n → G) (wA : G) (hmem : (∑ i : Fin n, w i) ∈ freqSubgroup r w) :
    ∃ π₀ : Fin n → Fin r,
      ∀ y₁ y₂ : Cube r, wt y₁ = wt y₂ →
        groupEval w wA (fun i => y₁ (π₀ i)) (parityOp r y₁) =
        groupEval w wA (fun i => y₂ (π₀ i)) (parityOp r y₂) := by
  classical
  let N := Fintype.card G
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨0⟩
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  have hNzero (g : G) : N • g = 0 := card_nsmul_eq_zero
  -- Since `r` is odd and `N = 2^e`, `r` is coprime to `N`, so `∃ k, r * k ≡ 1 [MOD N]`.
  have hcop : Nat.Coprime r N := by
    dsimp only [N]
    rw [hcard]
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)).pow_right e
  have hinv_exists : ∃ k : ℕ, (r * k) % N = 1 % N := by
    let u : ZMod N := (r : ZMod N)
    have hunit : IsUnit u := (ZMod.isUnit_iff_coprime r N).mpr hcop
    obtain ⟨v, hv⟩ := hunit.exists_right_inv
    refine ⟨v.val, ?_⟩
    have hcast : ((r * v.val : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
      simpa [u, Nat.cast_mul, ZMod.natCast_zmod_val] using hv
    have hmod := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hmod
  obtain ⟨k, hk⟩ := hinv_exists
  let σ : G := ∑ i : Fin n, w i
  let τ : G := k • σ
  have hrτ : r • τ = σ := by
    have hmod : (r * k) • σ = (1 % N) • σ := by
      have hdiv1 : r * k = N * ((r * k) / N) + (r * k) % N := (Nat.div_add_mod (r * k) N).symm
      rw [hdiv1, add_nsmul, mul_comm N _, mul_nsmul, hNzero, zero_add, hk]
    have h1 : (1 % N) • σ = σ := by
      have hdiv : 1 = N * (1 / N) + 1 % N := (Nat.div_add_mod 1 N).symm
      conv_rhs => rw [← one_nsmul σ, hdiv, add_nsmul, mul_comm N _, mul_nsmul, hNzero, zero_add]
    rw [show r • τ = (r * k) • σ from (mul_nsmul' σ r k).symm, hmod, h1]
  have hτ_mem : τ ∈ freqSubgroup r w := (freqSubgroup r w).nsmul_mem hmem k
  obtain ⟨c, hc_supp, hc_lt, hc_sum⟩ := exists_bounded_nat_comb (freqSet r w) hτ_mem
  -- Enumerate each weight fiber `fib a = {i : Fin n | w i = a}` via `Fin (fib a).card`.
  let fib (a : G) : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => w i = a)
  let pos (i : Fin n) : ℕ :=
    ((fib (w i)).equivFin ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val
  have pos_eq (i : Fin n) (a : G) (h : w i = a) :
      pos i = ((fib a).equivFin ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).val := by
    subst h; rfl
  let π₀ : Fin n → Fin r := fun i =>
    if hlt : 0 < c (w i) ∧ pos i < (r - 1) * c (w i) then
      ⟨pos i / c (w i), by
        have hdiv : pos i / c (w i) < r - 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt.2)
        omega⟩
    else
      ⟨r - 1, by omega⟩
  -- Compute the weight sum of each bucket `b : Fin r`.
  have hbucket_lt (b : Fin r) (hb : b.val < r - 1) :
      (∑ i : Fin n, if π₀ i = b then w i else 0) = τ := by
    have hpart : (∑ i : Fin n, if π₀ i = b then w i else 0) =
        ∑ a : G, ∑ i ∈ fib a, if π₀ i = b then a else 0 := by
      have h1 : (∑ i : Fin n, if π₀ i = b then w i else 0) =
          ∑ a : G, ∑ i ∈ fib a, if π₀ i = b then w i else 0 := by
        symm
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext i; simp [fib]
        · intro a _ b' _ hab
          exact Finset.disjoint_left.mpr (fun i ha hb' =>
            hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb').2))
      rw [h1]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [hpart, ← hc_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hca : c a = 0
    · simp only [hca, zero_smul]
      apply Finset.sum_eq_zero
      intro i hi
      have hwi : w i = a := (Finset.mem_filter.mp hi).2
      have hne : π₀ i ≠ b := by
        simp only [π₀, hwi, hca, lt_self_iff_false, false_and, ↓reduceDIte]
        intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      simp [hne]
    · have hca_pos : 0 < c a := Nat.pos_of_ne_zero hca
      have hafreq : a ∈ freqSet r w := by
        by_contra hnot
        exact hca (hc_supp a hnot)
      have hfib_big : (r - 1) * c a ≤ (fib a).card := by
        have h1 : r * N ≤ (fib a).card := (Finset.mem_filter.mp hafreq).2
        have h2 : c a ≤ N := Nat.le_of_lt (hc_lt a)
        have h3 : (r - 1) * c a ≤ r * N := Nat.mul_le_mul (by omega) h2
        exact h3.trans h1
      have hcard_b : ((fib a).filter (fun i => π₀ i = b)).card = c a := by
        let e := (fib a).equivFin
        have hbij : ((fib a).filter (fun i => π₀ i = b)).card =
            (Finset.univ : Finset (Fin (c a))).card := by
          refine Finset.card_bij (fun i hi => ⟨pos i - b.val * c a, ?_⟩) ?_ ?_ ?_
          · have hi_fib : i ∈ fib a := (Finset.mem_filter.mp hi).1
            have hwi : w i = a := (Finset.mem_filter.mp hi_fib).2
            have hpi : π₀ i = b := (Finset.mem_filter.mp hi).2
            have hlt : pos i < (r - 1) * c a := by
              by_contra hge
              have : π₀ i = ⟨r - 1, by omega⟩ := by simp [π₀, hwi, hge]
              rw [this] at hpi
              have hv := congrArg Fin.val hpi
              dsimp at hv; omega
            have hdiv : pos i / c a = b.val := by
              have hval : (π₀ i).val = b.val := congrArg Fin.val hpi
              simpa [π₀, hwi, hca_pos, hlt] using hval
            have hmul_le : b.val * c a ≤ pos i := by
              rw [← hdiv, mul_comm]; exact Nat.mul_div_le (pos i) (c a)
            have hlt_next : pos i < (b.val + 1) * c a := by
              have := Nat.lt_mul_div_succ (pos i) hca_pos
              rw [hdiv, mul_comm] at this
              exact this
            have : (b.val + 1) * c a = b.val * c a + c a := by ring
            omega
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ hi₁ i₂ hi₂ heq
            have hi₁_fib : i₁ ∈ fib a := (Finset.mem_filter.mp hi₁).1
            have hi₂_fib : i₂ ∈ fib a := (Finset.mem_filter.mp hi₂).1
            have hw₁ : w i₁ = a := (Finset.mem_filter.mp hi₁_fib).2
            have hw₂ : w i₂ = a := (Finset.mem_filter.mp hi₂_fib).2
            have hpi₁ : π₀ i₁ = b := (Finset.mem_filter.mp hi₁).2
            have hpi₂ : π₀ i₂ = b := (Finset.mem_filter.mp hi₂).2
            have hge1 : b.val * c a ≤ pos i₁ := by
              have hlt1 : pos i₁ < (r - 1) * c a := by
                by_contra hge; have : π₀ i₁ = ⟨r - 1, by omega⟩ := by simp [π₀, hw₁, hge]
                rw [this] at hpi₁; have := congrArg Fin.val hpi₁; dsimp at this; omega
              have hd1 : pos i₁ / c a = b.val := by
                have := congrArg Fin.val hpi₁; simpa [π₀, hw₁, hca_pos, hlt1] using this
              rw [← hd1, mul_comm]; exact Nat.mul_div_le _ _
            have hge2 : b.val * c a ≤ pos i₂ := by
              have hlt2 : pos i₂ < (r - 1) * c a := by
                by_contra hge; have : π₀ i₂ = ⟨r - 1, by omega⟩ := by simp [π₀, hw₂, hge]
                rw [this] at hpi₂; have := congrArg Fin.val hpi₂; dsimp at this; omega
              have hd2 : pos i₂ / c a = b.val := by
                have := congrArg Fin.val hpi₂; simpa [π₀, hw₂, hca_pos, hlt2] using this
              rw [← hd2, mul_comm]; exact Nat.mul_div_le _ _
            have hval_eq : pos i₁ - b.val * c a = pos i₂ - b.val * c a := congrArg Fin.val heq
            have hpos_eq : pos i₁ = pos i₂ := by omega
            have he1 : (e ⟨i₁, hi₁_fib⟩).val = pos i₁ := (pos_eq i₁ a hw₁).symm
            have he2 : (e ⟨i₂, hi₂_fib⟩).val = pos i₂ := (pos_eq i₂ a hw₂).symm
            have hsub : (⟨i₁, hi₁_fib⟩ : fib a) = ⟨i₂, hi₂_fib⟩ :=
              e.injective (Fin.ext (by omega))
            exact congrArg Subtype.val hsub
          · intro t _
            have hidx_lt : b.val * c a + t.val < (fib a).card := by
              have h1 : b.val * c a + t.val < (b.val + 1) * c a := by
                have ht := t.isLt; nlinarith
              have h2 : (b.val + 1) * c a ≤ (r - 1) * c a :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            let idx : Fin (fib a).card := ⟨b.val * c a + t.val, hidx_lt⟩
            let x := e.symm idx
            have hx_fib : x.1 ∈ fib a := x.2
            have hwx : w x.1 = a := (Finset.mem_filter.mp hx_fib).2
            have hpos_x : pos x.1 = b.val * c a + t.val := by
              rw [pos_eq x.1 a hwx]
              have h2 : e ⟨x.1, hx_fib⟩ = idx := by
                change e x = idx; exact e.apply_symm_apply idx
              exact congrArg Fin.val h2
            have hlt_x : pos x.1 < (r - 1) * c a := by
              rw [hpos_x]
              have h1 : b.val * c a + t.val < (b.val + 1) * c a := by
                have ht := t.isLt; nlinarith
              have h2 : (b.val + 1) * c a ≤ (r - 1) * c a :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            have hdiv_x : pos x.1 / c a = b.val := by
              rw [hpos_x, Nat.mul_comm, Nat.mul_add_div hca_pos, Nat.div_eq_of_lt t.isLt, add_zero]
            have hpi_x : π₀ x.1 = b := by
              apply Fin.ext
              simp only [π₀, hwx, hca_pos, hlt_x, and_self, ↓reduceDIte, hdiv_x]
            refine ⟨x.1, Finset.mem_filter.mpr ⟨hx_fib, hpi_x⟩, Fin.ext ?_⟩
            dsimp; omega
        simpa using hbij
      rw [← Finset.sum_filter, Finset.sum_const, hcard_b]
  have hbucket_last : (∑ i : Fin n, if π₀ i = ⟨r - 1, by omega⟩ then w i else 0) = τ := by
    have htotal : (∑ b : Fin r, ∑ i : Fin n, if π₀ i = b then w i else 0) = σ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (π₀ i)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ (π₀ i)) h
    have hsplit : (∑ b : Fin r, ∑ i : Fin n, if π₀ i = b then w i else 0) =
        (∑ b ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r), ∑ i : Fin n, if π₀ i = b then w i else 0) +
        (∑ i : Fin n, if π₀ i = ⟨r - 1, by omega⟩ then w i else 0) := by
      rw [add_comm]
      exact (Finset.add_sum_erase Finset.univ
        (fun b : Fin r => ∑ i : Fin n, if π₀ i = b then w i else 0) (Finset.mem_univ _)).symm
    have hfirst : (∑ b ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r),
          ∑ i : Fin n, if π₀ i = b then w i else 0) = (r - 1) • τ := by
      have hterm (b : Fin r) (hb : b ∈ Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r)) :
          (∑ i : Fin n, if π₀ i = b then w i else 0) = τ := by
        have hne : b ≠ ⟨r - 1, by omega⟩ := (Finset.mem_erase.mp hb).1
        have hlt : b.val < r - 1 := by
          have hb_lt := b.isLt
          have hval_ne : b.val ≠ r - 1 := fun hv => hne (Fin.ext hv)
          omega
        exact hbucket_lt b hlt
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hsplit, hfirst, ← hrτ] at htotal
    have hr1 : r • τ = (r - 1) • τ + τ := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      rw [add_nsmul, one_nsmul]
    rw [hr1] at htotal
    exact add_left_cancel htotal
  have hbucket_all (b : Fin r) : (∑ i : Fin n, if π₀ i = b then w i else 0) = τ := by
    by_cases hb : b.val < r - 1
    · exact hbucket_lt b hb
    · have hbe : b = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; have := b.isLt; omega)
      rw [hbe]
      exact hbucket_last
  refine ⟨π₀, fun y₁ y₂ hwt => ?_⟩
  have heval (y : Cube r) :
      groupEval w wA (fun i => y (π₀ i)) (parityOp r y) =
        (wt y) • τ + (if decide (wt y % 2 = 1) then wA else 0) := by
    unfold groupEval parityOp
    congr 1
    have hsum : (∑ i : Fin n, if y (π₀ i) then w i else 0) =
        ∑ b : Fin r, if y b then (∑ i : Fin n, if π₀ i = b then w i else 0) else 0 := by
      have hpt (i : Fin n) : (if y (π₀ i) then w i else 0) =
          ∑ b : Fin r, if y b then (if π₀ i = b then w i else 0) else 0 := by
        rw [Finset.sum_eq_single (π₀ i)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ (π₀ i)) h
      simp_rw [hpt]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      cases y b <;> simp
    rw [hsum]
    simp_rw [hbucket_all]
    rw [← Finset.sum_filter, Finset.sum_const]
    rfl
  rw [heval y₁, heval y₂, hwt]

/-! ## 6. Uniform Degree Bound and Initial `MixedPres` Constructors -/

/-- Any operation with a `HasMixedGroupCubicPresentation Gord m` has Boolean algebraic degree
bounded uniformly by `Gord * Gord + 3 * m`. -/
theorem hasDegLe_of_hasMixedGroupCubic {Gord m n : ℕ} {f : BoolOp n}
    (h : HasMixedGroupCubicPresentation Gord m f) :
    HasDegLe (Gord * Gord + 3 * m) f := by
  classical
  obtain ⟨G, instG, instF, ⟨e, hcard⟩, hle, w, P, dec, hPdeg, heval⟩ := h
  obtain ⟨k, ι, hk_le, hι_inj⟩ := finite_abelian_two_group_embed G e hcard
  have he_le : e ≤ Gord := (Nat.lt_two_pow_self.le).trans (hcard ▸ hle)
  have hk_gord : k ≤ Gord := hk_le.trans he_le
  have hsum_pow : (∑ j : Fin e, 1 * 2 ^ j.val) ≤ 2 ^ e := by
    have aux (t : ℕ) : (∑ j : Fin t, 2 ^ j.val) + 1 = 2 ^ t := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
        omega
    have := aux e
    simp only [one_mul]
    omega
  let indGV (g : G) (v : Fin m → Bool) (x : Cube n) : Bool :=
    decide ((∑ i : Fin n, if x i then w i else 0) = g) &&
    decide ((fun j => P j x) = v)
  have hind_deg (g : G) (v : Fin m → Bool) : HasDegLe (Gord * Gord + 3 * m) (indGV g v) := by
    apply degree_mul
    · let coordTest (t : Fin k) (x : Cube n) : Bool :=
        decide (((∑ i : Fin n, (ι (w i) t).val * (x i).toNat : ℕ) : ZMod (2 ^ e)) = ι g t)
      have hcoord_deg (t : Fin k) : HasDegLe (∑ j : Fin e, 1 * 2 ^ j.val) (coordTest t) :=
        degree_cyclic_agreement e (fun i => (ι (w i) t).val) (fun i x => x i)
          (fun i => degree_coord i) (ι g t)
      have hcoord_eval (x : Cube n) (t : Fin k) :
          ι (∑ i : Fin n, if x i then w i else 0) t =
            (((∑ i : Fin n, (ι (w i) t).val * (x i).toNat : ℕ) : ZMod (2 ^ e))) := by
        rw [map_sum, Finset.sum_apply]
        push_cast
        apply Finset.sum_congr rfl
        intro i _
        cases x i <;> simp
      have hgrp_eq (x : Cube n) :
          decide ((∑ i : Fin n, if x i then w i else 0) = g) =
            finsetProd (Finset.univ : Finset (Fin k)) (fun t => coordTest t x) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, finsetProd, Finset.mem_univ, forall_const, coordTest]
        constructor
        · intro hx t
          rw [← hcoord_eval x t, hx]
        · intro ht
          apply hι_inj
          funext t
          exact (hcoord_eval x t).trans (ht t)
      have hprod := degree_finsetProd (Finset.univ : Finset (Fin k)) coordTest
        (fun _ => ∑ j : Fin e, 1 * 2 ^ j.val) (fun t _ => hcoord_deg t)
      have hbound : (∑ _t : Fin k, ∑ j : Fin e, 1 * 2 ^ j.val) ≤ Gord * Gord := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_le_mul hk_gord (hsum_pow.trans (hcard ▸ hle))
      have heq_fn : (fun x : Cube n => decide ((∑ i : Fin n, if x i then w i else 0) = g)) =
          (fun x => finsetProd Finset.univ (fun t => coordTest t x)) := funext hgrp_eq
      rw [heq_fn]
      exact degree_mono hprod hbound
    · let bitTest (j : Fin m) (x : Cube n) : Bool := decide (P j x = v j)
      have hbit_deg (j : Fin m) : HasDegLe 3 (bitTest j) := by
        have heq : bitTest j = addF (P j) (fun _ => !(v j)) := by
          funext x; simp only [bitTest, addF]; cases P j x <;> cases v j <;> rfl
        rw [heq]
        exact degree_add (hPdeg j) (degree_const _)
      have hcub_eq (x : Cube n) : decide ((fun j => P j x) = v) =
          finsetProd (Finset.univ : Finset (Fin m)) (fun j => bitTest j x) := by
        apply Bool.eq_iff_iff.mpr
        simp [finsetProd, bitTest, funext_iff]
      have hprod := degree_finsetProd (Finset.univ : Finset (Fin m)) bitTest
        (fun _ => 3) (fun j _ => hbit_deg j)
      have hsum : (∑ _j : Fin m, 3) = 3 * m := by simp [Nat.mul_comm]
      have heq_fn : (fun x : Cube n => decide ((fun j => P j x) = v)) =
          (fun x => finsetProd Finset.univ (fun j => bitTest j x)) := funext hcub_eq
      rw [heq_fn]
      simpa only [hsum] using hprod
  have hf_eq : f = fun x =>
      finsetXor (Finset.univ : Finset (G × (Fin m → Bool)))
        (fun gv => if dec gv.1 gv.2 then indGV gv.1 gv.2 x else false) := by
    funext x
    let target : G × (Fin m → Bool) := (∑ i : Fin n, if x i then w i else 0, fun j => P j x)
    have hsingle : finsetXor (Finset.univ : Finset (G × (Fin m → Bool)))
        (fun gv => if dec gv.1 gv.2 then indGV gv.1 gv.2 x else false) =
        (if dec target.1 target.2 then indGV target.1 target.2 x else false) := by
      have hcongr : finsetXor (Finset.univ : Finset (G × (Fin m → Bool)))
          (fun gv => if dec gv.1 gv.2 then indGV gv.1 gv.2 x else false) =
          finsetXor Finset.univ (fun gv => if gv = target then
            (if dec gv.1 gv.2 then indGV gv.1 gv.2 x else false) else false) := by
        apply finsetXor_congr rfl
        intro gv _
        by_cases hgv : gv = target
        · simp [hgv]
        · have hind_false : indGV gv.1 gv.2 x = false := by
            unfold indGV
            by_contra htrue
            have ht : decide ((∑ i : Fin n, if x i then w i else 0) = gv.1) = true ∧
                decide ((fun j => P j x) = gv.2) = true := by
              cases h1 : decide ((∑ i : Fin n, if x i then w i else 0) = gv.1) <;>
                cases h2 : decide ((fun j => P j x) = gv.2) <;> simp_all
            exact hgv (Prod.ext (of_decide_eq_true ht.1).symm (of_decide_eq_true ht.2).symm)
          simp [hgv, hind_false]
      rw [hcongr, finsetXor_ite_eq]
      simp
    rw [hsingle, heval x]
    have ht_true : indGV target.1 target.2 x = true := by simp [indGV, target]
    rw [ht_true]
    cases dec target.1 target.2 <;> rfl
  rw [hf_eq]
  apply degree_finsetXor
  intro gv _
  by_cases hd : dec gv.1 gv.2
  · simp [hd, hind_deg gv.1 gv.2]
  · simp [hd, degree_const]

/-- Initial `MixedPres` from `HasMixedGroupCubicPresentation Gord m f` (for Theorem 1.2(1)):
`aF = 0, aC = m, aR = 0, aQ = m, Gord' = Gord * 2^m`. -/
theorem initMixedPres_of_groupCubic {Gord m n : ℕ} {f : BoolOp n}
    (h : HasMixedGroupCubicPresentation Gord m f) :
    Nonempty (MixedPres n (Gord * 2 ^ m) 0 m 0 m f) := by
  classical
  obtain ⟨G, instG, instF, ⟨e, hcard⟩, hle, w, P, dec, hPdeg, heval⟩ := h
  let C : Fin m → AnchoredOp n := fun j => liftNormOrd (P j)
  have hC_norm (j : Fin m) : IsNormAnchoredDegLe 3 (C j) :=
    isNormAnchoredDegLe_liftNormOrd (hPdeg j)
  let Q : Fin m → AnchoredOp n := fun j => anchoredNormCompDeriv (C j)
  have hQ_norm (j : Fin m) : IsNormAnchoredDegLe 2 (Q j) :=
    isNormAnchoredDegLe_anchoredNormCompDeriv (hC_norm j)
  choose wQ wAQ cQ hQ_comp using fun j => anchoredQuad_comp_linear (hQ_norm j)
  let G' := G × (Fin m → ZMod 2)
  let w' : Fin n → G' := fun i => (w i, fun j => wQ j i)
  let wA' : G' := (0, wAQ)
  have hcard' : Fintype.card G' = 2 ^ (e + m) := by
    simp [G', Fintype.card_prod, Fintype.card_pi, hcard, pow_add]
  have hle' : Fintype.card G' ≤ Gord * 2 ^ m := by
    rw [hcard', pow_add]
    exact Nat.mul_le_mul_right (2 ^ m) (hcard ▸ hle)
  have hgrp1 (x : Cube n) (u : Bool) : (groupEval w' wA' x u).1 = ∑ i : Fin n, if x i then w i else 0 := by
    unfold groupEval
    rw [Prod.fst_add, Prod.fst_sum]
    have hsum : (∑ i : Fin n, (if x i then w' i else 0).1) = ∑ i : Fin n, if x i then w i else 0 :=
      Finset.sum_congr rfl (fun i _ => by cases x i <;> rfl)
    have hanc : (if u then wA' else 0).1 = 0 := by cases u <;> rfl
    rw [hsum, hanc, add_zero]
  have hgrp2 (x : Cube n) (u : Bool) (j : Fin m) :
      (groupEval w' wA' x u).2 j = groupEval (wQ j) (wAQ j) x u := by
    unfold groupEval
    rw [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
    · cases u <;> rfl
  refine ⟨{
    G := G'
    instGrp := inferInstance
    instFin := inferInstance
    card_pow := ⟨e + m, hcard'⟩
    card_le := hle'
    w := w'
    wA := wA'
    R := Fin.elim0
    Q := Q
    C := C
    F := Fin.elim0
    Q_norm := hQ_norm
    C_norm := hC_norm
    F_norm := fun q => q.elim0
    compR := fun i => i.elim0
    compQ := fun j _ g => xor (decide (g.2 j = 1)) (cQ j)
    compC := fun j _ _ _ qvals => xor (qvals j) (C j vOne true)
    compF := fun q => q.elim0
    compR_eq := fun i => i.elim0
    compQ_eq := fun j x u => by
      rw [hgrp2 x u j]
      exact hQ_comp j x u
    compC_eq := fun j x u => by
      simp only [Q, anchoredNormCompDeriv]
      cases C j (vAdd x vOne) (!u) <;> cases C j x u <;> cases C j vOne true <;> rfl
    compF_eq := fun q => q.elim0
    dec := fun _ g _ _ cvals _ => dec g.1 (fun j => xor (cvals j) (P j vZero))
    eval_eq := fun x u => by
      rw [hgrp1 x u, heval x]
      congr 1
      funext j
      simp only [C, liftNormOrd]
      cases P j x <;> cases P j vZero <;> rfl
  }⟩

/-- Initial `MixedPres` from `HasBoundedDegFactors 4 M f` (for Theorem 1.2(2)):
`aF = M, aC = M, aR = 0, aQ = M, Gord' = 2^M`. -/
theorem initMixedPres_of_deg4Factors {M n : ℕ} {f : BoolOp n}
    (h : HasBoundedDegFactors 4 M f) :
    Nonempty (MixedPres n (2 ^ M) M M 0 M f) := by
  classical
  obtain ⟨Fraw, dec, hFdeg, heval⟩ := h
  let F : Fin M → AnchoredOp n := fun q => liftNormOrd (Fraw q)
  have hF_norm (q : Fin M) : IsNormAnchoredDegLe 4 (F q) :=
    isNormAnchoredDegLe_liftNormOrd (hFdeg q)
  let C : Fin M → AnchoredOp n := fun q => anchoredNormCompDeriv (F q)
  have hC_norm (q : Fin M) : IsNormAnchoredDegLe 3 (C q) :=
    isNormAnchoredDegLe_anchoredNormCompDeriv (hF_norm q)
  let Q : Fin M → AnchoredOp n := fun q => anchoredNormCompDeriv (C q)
  have hQ_norm (q : Fin M) : IsNormAnchoredDegLe 2 (Q q) :=
    isNormAnchoredDegLe_anchoredNormCompDeriv (hC_norm q)
  choose wQ wAQ cQ hQ_comp using fun q => anchoredQuad_comp_linear (hQ_norm q)
  let G' := Fin M → ZMod 2
  let w' : Fin n → G' := fun i q => wQ q i
  let wA' : G' := wAQ
  have hcard' : Fintype.card G' = 2 ^ M := by
    simp [G', Fintype.card_pi]
  have hgrp (x : Cube n) (u : Bool) (q : Fin M) :
      groupEval w' wA' x u q = groupEval (wQ q) (wAQ q) x u := by
    unfold groupEval
    rw [Pi.add_apply, Finset.sum_apply]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
    · cases u <;> rfl
  refine ⟨{
    G := G'
    instGrp := inferInstance
    instFin := inferInstance
    card_pow := ⟨M, hcard'⟩
    card_le := hcard'.le
    w := w'
    wA := wA'
    R := Fin.elim0
    Q := Q
    C := C
    F := F
    Q_norm := hQ_norm
    C_norm := hC_norm
    F_norm := hF_norm
    compR := fun i => i.elim0
    compQ := fun q _ g => xor (decide (g q = 1)) (cQ q)
    compC := fun q _ _ _ qvals => xor (qvals q) (C q vOne true)
    compF := fun q _ _ _ _ cvals => xor (cvals q) (F q vOne true)
    compR_eq := fun i => i.elim0
    compQ_eq := fun q x u => by
      rw [hgrp x u q]
      exact hQ_comp q x u
    compC_eq := fun q x u => by
      simp only [Q, anchoredNormCompDeriv]
      cases C q (vAdd x vOne) (!u) <;> cases C q x u <;> cases C q vOne true <;> rfl
    compF_eq := fun q x u => by
      simp only [C, anchoredNormCompDeriv]
      cases F q (vAdd x vOne) (!u) <;> cases F q x u <;> cases F q vOne true <;> rfl
    dec := fun _ _ _ _ _ fvals => dec (fun q => xor (fvals q) (Fraw q vZero))
    eval_eq := fun x u => by
      rw [heval x]
      congr 1
      funext q
      simp only [F, liftNormOrd]
      cases Fraw q x <;> cases Fraw q vZero <;> rfl
  }⟩

end PCSP45.MixedFactors
