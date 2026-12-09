module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.F2Core.Poly

@[expose] public section

/-!
# Section 6.1: Hierarchy of Avoiding Minors (`lem:avoid`)

This module proves Lemma 6.1 (`lem_avoid_hierarchy : LemAvoidHierarchyStmt`),
100% unconditionally:
1. Basic monotonicity and minor-closure of `IsSAvoidingMinor` and `InAvoidLevel`.
2. Sparse compression of avoiding-minor realizations via `F2Core.anf_sparse_nonvanishing`.
3. Finite branching tree extracting a bounded-size coordinate set avoiding all `B`-point
   transversals.
4. Bounded-arity minor outside `𝒟_j` by induction on `j`.
5. Marking `S(f) ∪ T(f)` at the minimal level `j ≥ 1` and adjacent overlap on every
   chain of `L` arrows.
-/

namespace PCSP45.MixedFactors

open PCSP45.SpecGate PCSP45.Contracts PCSP45.F2Core
open scoped BigOperators

/-! ## 1. Evaluation and Basic Closure of Avoiding Minors -/

/-- Evaluate a substitution `π : Fin n → Option (Fin p)` at `(y, t)`, sending `none` to `t`. -/
def evalOpt {n p : ℕ} (π : Fin n → Option (Fin p)) (y : Cube p) (t : Bool) : Cube n :=
  fun i => match π i with
    | some j => y j
    | none => t

/-- Support of an `Option`-valued substitution: coordinates not sent to the default `none`. -/
def optSupport {n p : ℕ} (π : Fin n → Option (Fin p)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => π i ≠ none)

theorem mem_optSupport {n p : ℕ} (π : Fin n → Option (Fin p)) (i : Fin n) :
    i ∈ optSupport π ↔ π i ≠ none := by
  simp [optSupport]

theorem disjoint_optSupport_iff {n p : ℕ} (S : Finset (Fin n)) (π : Fin n → Option (Fin p)) :
    Disjoint S (optSupport π) ↔ ∀ i ∈ S, π i = none := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i hi
    have hn : i ∉ optSupport π := h hi
    simpa [optSupport] using hn
  · intro h i hi hmem
    exact (mem_optSupport π i).mp hmem (h i hi)

/-- Every `S`-avoiding minor is in particular an ordinary minor. -/
theorem isSAvoidingMinor_isMinor {n p : ℕ} {f : BoolOp n} {S : Finset (Fin n)} {h : BoolOp p}
    (hav : IsSAvoidingMinor f S h) :
    ∃ σ : Fin n → Fin p, minor f σ = h := by
  obtain ⟨hp, π, _, hval⟩ := hav
  let d0 : Fin p := ⟨0, by omega⟩
  refine ⟨fun i => (π i).getD d0, funext fun y => ?_⟩
  have heq : (fun i => y ((π i).getD d0)) = evalOpt π y (y d0) := by
    funext i
    cases hpi : π i <;> simp [evalOpt, hpi]
  change f (fun i => y ((π i).getD d0)) = h y
  rw [heq]
  exact hval y (y d0)

/-- An ordinary minor of an `S`-avoiding minor is again an `S`-avoiding minor. -/
theorem isSAvoidingMinor_comp_minor {n p q : ℕ} {f : BoolOp n} {S : Finset (Fin n)} {h : BoolOp p}
    (hav : IsSAvoidingMinor f S h) (σ : Fin p → Fin q) (hq : 1 ≤ q) :
    IsSAvoidingMinor f S (minor h σ) := by
  obtain ⟨_, π, hS, hval⟩ := hav
  refine ⟨hq, fun i => (π i).map σ, ?_, ?_⟩
  · intro i hi
    simp [hS i hi]
  · intro z t
    have heq : evalOpt (fun i => (π i).map σ) z t = evalOpt π (fun j => z (σ j)) t := by
      funext i
      cases hpi : π i <;> simp [evalOpt, hpi]
    change f (evalOpt (fun i => (π i).map σ) z t) = h (fun j => z (σ j))
    rw [heq]
    exact hval (fun j => z (σ j)) t

/-- An ordinary minor is an `∅`-avoiding minor (never using the default `none`). -/
theorem isSAvoidingMinor_of_minor {n p : ℕ} {f : BoolOp n} (π : Fin n → Fin p) (hp : 1 ≤ p) :
    IsSAvoidingMinor f ∅ (minor f π) := by
  refine ⟨hp, fun i => some (π i), by simp, fun y _ => rfl⟩

/-- Pulling back an avoiding minor through an ordinary minor map `f →_π g`. -/
theorem isSAvoidingMinor_of_minor_avoid {n p q : ℕ} {f : BoolOp n} {S : Finset (Fin n)}
    (π : Fin n → Fin p) {h : BoolOp q}
    (hav : IsSAvoidingMinor (minor f π) (S.image π) h) :
    IsSAvoidingMinor f S h := by
  obtain ⟨hq, σ, hS, hval⟩ := hav
  refine ⟨hq, fun i => σ (π i), ?_, ?_⟩
  · intro i hi
    exact hS (π i) (Finset.mem_image_of_mem π hi)
  · intro y t
    exact hval y t

/-- `InAvoidLevel` is monotone in the budget `B`. -/
theorem inAvoidLevel_mono_budget {B₁ B₂ j n : ℕ} {f : BoolOp n} (hB : B₁ ≤ B₂)
    (h : InAvoidLevel B₁ j f) : InAvoidLevel B₂ j f := by
  induction j generalizing n f with
  | zero => exact h
  | succ j ih =>
    obtain ⟨S, hcard, hstep⟩ := h
    exact ⟨S, hcard.trans hB, fun p g hg => ih (hstep p g hg)⟩

/-- Advancing one level in `InAvoidLevel`. -/
theorem inAvoidLevel_succ {B j n : ℕ} {f : BoolOp n}
    (h : InAvoidLevel B j f) : InAvoidLevel B (j + 1) f := by
  induction j generalizing n f with
  | zero => exact False.elim h
  | succ j ih =>
    obtain ⟨S, hcard, hstep⟩ := h
    exact ⟨S, hcard, fun p g hg => ih (hstep p g hg)⟩

/-- `InAvoidLevel` is monotone in the level `j`. -/
theorem inAvoidLevel_mono_level {B j₁ j₂ n : ℕ} {f : BoolOp n} (hj : j₁ ≤ j₂)
    (h : InAvoidLevel B j₁ f) : InAvoidLevel B j₂ f := by
  induction hj with
  | refl => exact h
  | @step m _ ih => exact inAvoidLevel_succ ih

/-- `InAvoidLevel B j` is closed under ordinary minors. -/
theorem inAvoidLevel_minor {B j n p : ℕ} {f : BoolOp n} (π : Fin n → Fin p)
    (h : InAvoidLevel B j f) : InAvoidLevel B j (minor f π) := by
  induction j generalizing n p f with
  | zero => exact h
  | succ j ih =>
    obtain ⟨S, hcard, hstep⟩ := h
    refine ⟨S.image π, (Finset.card_image_le).trans hcard, fun q g hg => ?_⟩
    exact hstep q g (isSAvoidingMinor_of_minor_avoid π hg)

/-! ## 2. Sparse Compression of Avoiding Realizations -/

/-- Degree of an affine switch `x ↦ if x i then a else b` is at most 1. -/
private theorem degree_switch_coord {n : ℕ} (i : Fin n) (a b : Bool) :
    HasDegLe 1 (fun x : Cube n => if x i then a else b) := by
  have heq : (fun x : Cube n => if x i then a else b) =
      addF (fun _ => b) (fun x => (xor a b) && x i) := by
    funext x
    cases hxi : x i <;> cases a <;> cases b <;> simp [addF, hxi]
  rw [heq]
  apply degree_add (degree_const b)
  cases xor a b
  · simpa using (degree_const (m := n) (d := 1) false)
  · simpa using degree_coord i

/-- Compressing an avoiding realization `π` to at most `d * 2^(p + 1)` non-default coordinates
while keeping its support inside `optSupport π`. -/
theorem compress_avoiding_realization {n p d : ℕ} {f : BoolOp n} {h : BoolOp p}
    (hf : HasDegLe d f) (π : Fin n → Option (Fin p))
    (hval : ∀ (y : Cube p) (t : Bool), f (evalOpt π y t) = h y) :
    ∃ π' : Fin n → Option (Fin p),
      optSupport π' ⊆ optSupport π ∧
      (optSupport π').card ≤ d * 2 ^ (p + 1) ∧
      ∀ (y : Cube p) (t : Bool), f (evalOpt π' y t) = h y := by
  classical
  let masked (x : Cube n) : Fin n → Option (Fin p) :=
    fun i => if x i then π i else none
  let rowTest (yt : Cube p × Bool) (x : Cube n) : Bool :=
    decide (f (evalOpt (masked x) yt.1 yt.2) = h yt.1)
  have hrow_deg (yt : Cube p × Bool) : HasDegLe d (rowTest yt) := by
    let A (x : Cube n) : Cube n := evalOpt (masked x) yt.1 yt.2
    have hA (i : Fin n) : HasDegLe 1 (fun x => A x i) := by
      have heq : (fun x : Cube n => A x i) =
          (fun x : Cube n => if x i then (match π i with | some j => yt.1 j | none => yt.2)
            else yt.2) := by
        funext x
        cases hx : x i <;> simp [A, evalOpt, masked, hx]
      rw [heq]
      exact degree_switch_coord i _ _
    have hcomp : HasDegLe d (fun x => f (A x)) := degree_affine_comp hf A hA
    have heq : rowTest yt = addF (fun x => f (A x)) (fun _ => !(h yt.1)) := by
      funext x
      simp only [rowTest, addF, A]
      cases f (evalOpt (masked x) yt.1 yt.2) <;> cases h yt.1 <;> rfl
    rw [heq]
    exact degree_add hcomp (degree_const _)
  let indAll (x : Cube n) : Bool :=
    finsetProd (Finset.univ : Finset (Cube p × Bool)) (fun yt => rowTest yt x)
  have hind_deg : HasDegLe (d * 2 ^ (p + 1)) indAll := by
    have hprod := degree_finsetProd (Finset.univ : Finset (Cube p × Bool))
      rowTest (fun _ => d) (fun yt _ => hrow_deg yt)
    have hsum : (∑ _yt : Cube p × Bool, d) = d * 2 ^ (p + 1) := by
      simp [Cube, pow_succ, Nat.mul_comm]
    simpa only [hsum] using hprod
  have hnonempty : ∃ x : Cube n, indAll x = true := by
    refine ⟨vOne, ?_⟩
    have hmask : masked vOne = π := by
      funext i
      simp [masked, vOne]
    simp [indAll, finsetProd, rowTest, hmask, hval]
  obtain ⟨x, hx_true, hx_wt⟩ := anf_sparse_nonvanishing hind_deg hnonempty
  refine ⟨masked x, ?_, ?_, ?_⟩
  · intro i hi
    simp only [optSupport, Finset.mem_filter, Finset.mem_univ, true_and, masked] at hi ⊢
    cases hxi : x i
    · simp [hxi] at hi
    · simpa [hxi] using hi
  · refine le_trans ?_ hx_wt
    unfold optSupport wt
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, masked] at hi ⊢
    cases hxi : x i
    · simp [hxi] at hi
    · rfl
  · intro y t
    have hyt : rowTest (y, t) x = true := by
      simp only [indAll, finsetProd, decide_eq_true_eq] at hx_true
      exact hx_true (y, t) (Finset.mem_univ _)
    exact of_decide_eq_true hyt

/-! ## 3. Branching Tree Avoiding All `B`-Point Transversals -/

/-- Uniform cardinality bound for the depth-`k` branching tree of supports of size `≤ h`. -/
def treeBound (h : ℕ) : ℕ → ℕ
  | 0 => h
  | k + 1 => h + h * treeBound h k

/-- If every set of size `≤ B` misses some member of `𝒞` (each of size `≤ h`), then a
bounded union `U` of members of `𝒞` already contains a member missing every set of size `≤ k`
(together with any fixed forbidden prefix `P` of size `≤ B - k`). -/
private theorem hitting_tree {α : Type*} [DecidableEq α] {h B : ℕ}
    (𝒞 : Finset α → Prop) (hsize : ∀ T, 𝒞 T → T.card ≤ h)
    (hmiss : ∀ S : Finset α, S.card ≤ B → ∃ T, 𝒞 T ∧ Disjoint S T) :
    ∀ (k : ℕ) (P : Finset α), P.card + k ≤ B →
      ∃ U : Finset α, U.card ≤ treeBound h k ∧
        ∀ S : Finset α, S.card ≤ k → ∃ T, 𝒞 T ∧ T ⊆ U ∧ Disjoint (P ∪ S) T := by
  intro k
  induction k with
  | zero =>
    intro P hP
    obtain ⟨T, hCT, hdisj⟩ := hmiss P (by omega)
    refine ⟨T, hsize T hCT, fun S hS => ?_⟩
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hSe
    exact ⟨T, hCT, Finset.Subset.refl T, by simpa using hdisj⟩
  | succ k ih =>
    intro P hP
    obtain ⟨T₀, hCT₀, hdisj₀⟩ := hmiss P (by omega)
    have hex (x : {a // a ∈ T₀}) :
        ∃ U : Finset α, U.card ≤ treeBound h k ∧
          ∀ S' : Finset α, S'.card ≤ k → ∃ T, 𝒞 T ∧ T ⊆ U ∧ Disjoint (insert x.1 P ∪ S') T :=
      ih (insert x.1 P) (by
        have hcard := Finset.card_insert_le x.1 P
        omega)
    choose Usub hUcard hUhit using hex
    let U : Finset α := T₀ ∪ T₀.attach.biUnion Usub
    refine ⟨U, ?_, ?_⟩
    · have h1 : U.card ≤ T₀.card + (T₀.attach.biUnion Usub).card := Finset.card_union_le _ _
      have h2 : (T₀.attach.biUnion Usub).card ≤ ∑ x ∈ T₀.attach, (Usub x).card :=
        Finset.card_biUnion_le
      have h3 : (∑ x ∈ T₀.attach, (Usub x).card) ≤ ∑ _x ∈ T₀.attach, treeBound h k :=
        Finset.sum_le_sum (fun x _ => hUcard x)
      have h4 : (∑ _x ∈ T₀.attach, treeBound h k) = T₀.card * treeBound h k := by
        simp
      have hT0 : T₀.card ≤ h := hsize T₀ hCT₀
      have hmul : T₀.card * treeBound h k ≤ h * treeBound h k := Nat.mul_le_mul_right _ hT0
      unfold treeBound
      omega
    · intro S hS
      by_cases hdisjS : Disjoint S T₀
      · refine ⟨T₀, hCT₀, Finset.subset_union_left, ?_⟩
        exact Finset.disjoint_union_left.mpr ⟨hdisj₀, hdisjS⟩
      · rw [Finset.not_disjoint_iff] at hdisjS
        obtain ⟨x, hxS, hxT₀⟩ := hdisjS
        let S' : Finset α := S.erase x
        have hS' : S'.card ≤ k := by
          have hc : S'.card + 1 = S.card := by
            rw [Finset.card_erase_of_mem hxS]
            have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hxS⟩
            omega
          omega
        obtain ⟨T, hCT, hTU, hdisjT⟩ := hUhit ⟨x, hxT₀⟩ S' hS'
        refine ⟨T, hCT, ?_, ?_⟩
        · exact hTU.trans ((Finset.subset_biUnion_of_mem Usub (Finset.mem_attach T₀ ⟨x, hxT₀⟩)).trans
            Finset.subset_union_right)
        · apply Finset.disjoint_of_subset_left _ hdisjT
          intro y hy
          rcases Finset.mem_union.mp hy with hyP | hyS
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hyP)
          · by_cases hyx : y = x
            · subst hyx
              exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyx, hyS⟩)

/-! ## 4. Bounded-Arity Minor Outside `𝒟_j` -/

/-- Uniform arity bound for witnessing `¬ InAvoidLevel B j` by a small minor. -/
def avoidArityBound (d B : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => treeBound (d * 2 ^ (avoidArityBound d B j + 1)) B + 1

theorem avoidArityBound_pos (d B j : ℕ) : 1 ≤ avoidArityBound d B j := by
  cases j <;> simp [avoidArityBound]

theorem avoidArityBound_mono (d B : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    avoidArityBound d B j₁ ≤ avoidArityBound d B j₂ := by
  have step (j : ℕ) : avoidArityBound d B j ≤ avoidArityBound d B (j + 1) := by
    have htree (h k : ℕ) : h ≤ treeBound h k := by
      cases k <;> simp [treeBound]
    have hpow (a : ℕ) : a ≤ 2 ^ (a + 1) := by
      exact Nat.le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ a)))
    cases hd : d with
    | zero =>
      cases j with
      | zero => simp [avoidArityBound]
      | succ j =>
        have hz (k : ℕ) : treeBound 0 k = 0 := by
          induction k with
          | zero => rfl
          | succ k ih => simp [treeBound, ih]
        simp [avoidArityBound, hz]
    | succ d' =>
      have h1 : avoidArityBound (d' + 1) B j ≤ (d' + 1) * 2 ^ (avoidArityBound (d' + 1) B j + 1) := by
        calc
          avoidArityBound (d' + 1) B j
            ≤ 2 ^ (avoidArityBound (d' + 1) B j + 1) := hpow _
          _ = 1 * 2 ^ (avoidArityBound (d' + 1) B j + 1) := (Nat.one_mul _).symm
          _ ≤ (d' + 1) * 2 ^ (avoidArityBound (d' + 1) B j + 1) :=
              Nat.mul_le_mul_right _ (Nat.succ_pos d')
      have h2 := htree ((d' + 1) * 2 ^ (avoidArityBound (d' + 1) B j + 1)) B
      have h3 : avoidArityBound (d' + 1) B (j + 1) =
          treeBound ((d' + 1) * 2 ^ (avoidArityBound (d' + 1) B j + 1)) B + 1 := rfl
      omega
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (step m)

/-- Every operation in a degree-`≤ d` minion outside `𝒟_j` admits a minor of arity at most
`avoidArityBound d B j` that also lies outside `𝒟_j`. -/
theorem exists_bounded_minor_outside_avoidLevel {d B : ℕ} {ℱ : OpFamily}
    (hmin : IsMinion ℱ) (hdeg : ∀ n f, ℱ n f → HasDegLe d f) :
    ∀ (j n : ℕ) (f : BoolOp n), ℱ n f → ¬ InAvoidLevel B j f →
      ∃ (q : ℕ) (π : Fin n → Fin q),
        1 ≤ q ∧ q ≤ avoidArityBound d B j ∧ ¬ InAvoidLevel B j (minor f π) := by
  intro j
  induction j with
  | zero =>
    intro n f _ _
    exact ⟨1, fun _ => 0, le_rfl, le_rfl, fun h => h⟩
  | succ j ih =>
    intro n f hf hnot
    classical
    let qj := avoidArityBound d B j
    let hj := d * 2 ^ (qj + 1)
    let 𝒞 (T : Finset (Fin n)) : Prop :=
      T.card ≤ hj ∧ ∃ (p : ℕ) (g : BoolOp p) (π : Fin n → Option (Fin p)),
        1 ≤ p ∧ p ≤ qj ∧ optSupport π = T ∧
        (∀ y t, f (evalOpt π y t) = g y) ∧ ¬ InAvoidLevel B j g
    have hmiss : ∀ S : Finset (Fin n), S.card ≤ B → ∃ T, 𝒞 T ∧ Disjoint S T := by
      intro S hS
      have hex : ∃ (p : ℕ) (h : BoolOp p), IsSAvoidingMinor f S h ∧ ¬ InAvoidLevel B j h := by
        by_contra hall
        push Not at hall
        exact hnot ⟨S, hS, hall⟩
      obtain ⟨p, h, hav, hnot_h⟩ := hex
      obtain ⟨σ₀, hσ₀⟩ := isSAvoidingMinor_isMinor hav
      have hh_mem : ℱ p h := hσ₀ ▸ hmin.2 n p f σ₀ hav.1 hf
      obtain ⟨q, τ, hq1, hqle, hnot_g⟩ := ih p h hh_mem hnot_h
      have hav_g : IsSAvoidingMinor f S (minor h τ) := isSAvoidingMinor_comp_minor hav τ hq1
      obtain ⟨_, π₀, hSπ₀, hval₀⟩ := hav_g
      obtain ⟨π', hsub, hcard', hval'⟩ := compress_avoiding_realization (hdeg n f hf) π₀ hval₀
      have hcard_le : (optSupport π').card ≤ hj := by
        refine hcard'.trans ?_
        exact Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hqle 1))
      refine ⟨optSupport π', ⟨hcard_le, q, minor h τ, π', hq1, hqle, rfl, hval', hnot_g⟩, ?_⟩
      rw [disjoint_optSupport_iff]
      intro i hi
      by_contra hne
      have hmem : i ∈ optSupport π₀ := hsub ((mem_optSupport π' i).mpr hne)
      exact (mem_optSupport π₀ i).mp hmem (hSπ₀ i hi)
    obtain ⟨U, hUcard, hUhit⟩ := hitting_tree 𝒞 (fun _ hT => hT.1) hmiss B ∅ (by simp)
    let e : Fin U.card ≃ U := U.equivFin.symm
    let τ : Fin n → Fin (U.card + 1) := fun i =>
      if hi : i ∈ U then (e.symm ⟨i, hi⟩).castSucc else Fin.last U.card
    refine ⟨U.card + 1, τ, by omega, by simpa [avoidArityBound, qj, hj] using Nat.add_le_add_right hUcard 1, ?_⟩
    intro hin
    obtain ⟨S', hS'card, hS'step⟩ := hin
    let S : Finset (Fin n) := U.filter (fun i => τ i ∈ S')
    have hScard : S.card ≤ B := by
      refine le_trans ?_ hS'card
      have hinj : Set.InjOn τ (S : Set (Fin n)) := by
        intro a ha b hb hab
        have haU : a ∈ U := (Finset.mem_filter.mp ha).1
        have hbU : b ∈ U := (Finset.mem_filter.mp hb).1
        simp only [τ, haU, hbU, ↓reduceDIte] at hab
        have heq : e.symm ⟨a, haU⟩ = e.symm ⟨b, hbU⟩ := Fin.castSucc_injective _ hab
        exact congrArg Subtype.val (e.symm.injective heq)
      have hsub : S.image τ ⊆ S' := by
        intro j hj'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj'
        exact (Finset.mem_filter.mp ha).2
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    obtain ⟨T, hCT, hTU, hdisj⟩ := hUhit S hScard
    simp only [Finset.empty_union] at hdisj
    obtain ⟨_, p, g, π, hp1, _, hsupp, hval, hnot_g⟩ := hCT
    let πU : Fin (U.card + 1) → Option (Fin p) :=
      Fin.lastCases none (fun k => π (e k).1)
    have hcomp (i : Fin n) : πU (τ i) = π i := by
      by_cases hi : i ∈ U
      · simp only [τ, hi, ↓reduceDIte, πU, Fin.lastCases_castSucc, Equiv.apply_symm_apply]
      · simp only [τ, hi, ↓reduceDIte, πU, Fin.lastCases_last]
        by_contra hne
        have hmem : i ∈ T := hsupp ▸ (mem_optSupport π i).mpr (Ne.symm hne)
        exact hi (hTU hmem)
    have havU : IsSAvoidingMinor (minor f τ) S' g := by
      refine ⟨hp1, πU, ?_, ?_⟩
      · intro j hjS'
        refine Fin.lastCases ?_ (fun k => ?_) j hjS'
        · intro _
          simp [πU]
        · intro hkS'
          simp only [πU, Fin.lastCases_castSucc]
          have hmemU : (e k).1 ∈ U := (e k).2
          have hτek : τ (e k).1 = k.castSucc := by
            simp only [τ, hmemU, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
          have hmemS : (e k).1 ∈ S := Finset.mem_filter.mpr ⟨hmemU, hτek ▸ hkS'⟩
          have hnotT : (e k).1 ∉ T := Finset.disjoint_left.mp hdisj hmemS
          by_contra hne
          exact hnotT (hsupp ▸ (mem_optSupport π _).mpr hne)
      · intro y t
        change f (fun i => evalOpt πU y t (τ i)) = g y
        have heq : (fun i => evalOpt πU y t (τ i)) = evalOpt π y t := by
          funext i
          simp only [evalOpt, hcomp i]
        rw [heq]
        exact hval y t
    exact hnot_g (hS'step p g havU)

/-! ## 5. Proof of Lemma 6.1 (`lem_avoid_hierarchy`) -/

/-- Least avoiding level `j ≥ 1` of an operation `f` satisfying `InAvoidLevel B L f`. -/
private theorem exists_min_avoidLevel {B L n : ℕ} {f : BoolOp n} (h : InAvoidLevel B L f) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ L ∧ InAvoidLevel B j f ∧ ¬ InAvoidLevel B (j - 1) f := by
  classical
  have hex : ∃ j : ℕ, InAvoidLevel B j f := ⟨L, h⟩
  let j := Nat.find hex
  have hj : InAvoidLevel B j f := Nat.find_spec hex
  have hj_le : j ≤ L := Nat.find_min' hex h
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hz : j = 0 := by omega
    rw [hz] at hj
    exact hj
  have hprev : ¬ InAvoidLevel B (j - 1) f :=
    Nat.find_min hex (by omega : j - 1 < j)
  exact ⟨j, hj_pos, hj_le, hj, hprev⟩

/-- Pigeonhole along a monotone chain of levels in `{1, ..., L}`: some adjacent arrow
preserves the level. -/
private theorem exists_equal_step_of_antitone {L : ℕ} (lvl : Fin (L + 1) → ℕ)
    (hpos : ∀ i, 1 ≤ lvl i) (hle : ∀ i, lvl i ≤ L)
    (hmono : ∀ i : Fin L, lvl i.succ ≤ lvl i.castSucc) :
    ∃ i : Fin L, lvl i.succ = lvl i.castSucc := by
  by_contra hne
  have hlt : ∀ i : Fin L, lvl i.succ < lvl i.castSucc := fun i =>
    Nat.lt_of_le_of_ne (hmono i) (fun he => hne ⟨i, he⟩)
  have hdrop : ∀ m (hm : m ≤ L), lvl ⟨m, by omega⟩ + m ≤ lvl ⟨0, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hlt ⟨m, by omega⟩
      change lvl ⟨m + 1, by omega⟩ < lvl ⟨m, by omega⟩ at h2
      omega
  have hfinal := hdrop L le_rfl
  have h0 := hle ⟨0, by omega⟩
  have hL := hpos ⟨L, by omega⟩
  omega

/-- **Lemma 6.1** (`lem:avoid`, Hierarchy of avoiding minors): 100% unconditional. -/
theorem lem_avoid_hierarchy : LemAvoidHierarchyStmt := by
  intro d B L
  classical
  let Tbound := d * 2 ^ (avoidArityBound d B (L - 1) + 1)
  refine ⟨B + Tbound, ?_⟩
  intro ℱ hmin hall
  by_cases hL0 : L = 0
  · subst hL0
    refine ⟨fun _ _ => ∅, fun _ _ _ => by simp, fun ch => ?_⟩
    exact False.elim (hall (ch.arity 0) (ch.op 0) (ch.mem 0)).2.2
  have hLpos : 1 ≤ L := by omega
  -- For every `f ∈ ℱ`, extract minimal level `lvl`, qualifying set `S`, and compressed witness `πT`.
  have hdata (n : ℕ) (f : BoolOp n) (hf : ℱ n f) :
      ∃ (j : ℕ) (S : Finset (Fin n)) (q : ℕ) (g : BoolOp q) (πT : Fin n → Option (Fin q)),
        1 ≤ j ∧ j ≤ L ∧
        InAvoidLevel B j f ∧ ¬ InAvoidLevel B (j - 1) f ∧
        S.card ≤ B ∧ (∀ (p : ℕ) (h : BoolOp p), IsSAvoidingMinor f S h → InAvoidLevel B (j - 1) h) ∧
        1 ≤ q ∧ (optSupport πT).card ≤ Tbound ∧
        (∀ y t, f (evalOpt πT y t) = g y) ∧ ¬ InAvoidLevel B (j - 1) g := by
    obtain ⟨_, hdeg_f, hav_f⟩ := hall n f hf
    obtain ⟨j, hj1, hjL, hin_j, hnot_prev⟩ := exists_min_avoidLevel hav_f
    have hin_j' : InAvoidLevel B ((j - 1) + 1) f := by
      rwa [Nat.sub_add_cancel hj1]
    obtain ⟨S, hScard, hSstep⟩ := hin_j'
    obtain ⟨q, σ, hq1, hqle, hnot_g⟩ :=
      exists_bounded_minor_outside_avoidLevel hmin (fun m g hg => (hall m g hg).2.1)
        (j - 1) n f hf hnot_prev
    obtain ⟨πT, _, hTcard, hTval⟩ :=
      compress_avoiding_realization (h := minor f σ) hdeg_f (fun i => some (σ i)) (fun y _ => rfl)
    have hTle : (optSupport πT).card ≤ Tbound := by
      refine hTcard.trans ?_
      have hmono := avoidArityBound_mono d B (show j - 1 ≤ L - 1 by omega)
      exact Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨j, S, q, minor f σ, πT, hj1, hjL, hin_j, hnot_prev, hScard, hSstep,
      hq1, hTle, hTval, hnot_g⟩
  -- Define the coordinate list `I n f := S(f) ∪ optSupport (πT(f))`.
  let I : CoordLists := fun n f =>
    if hf : ℱ n f then
      let dspec := hdata n f hf
      dspec.choose_spec.choose ∪ optSupport dspec.choose_spec.choose_spec.choose_spec.choose_spec.choose
    else ∅
  refine ⟨I, ?_, ?_⟩
  · intro n f hf
    simp only [I, hf, ↓reduceDIte]
    have hspec := (hdata n f hf).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hS := hspec.2.2.2.2.1
    have hT := hspec.2.2.2.2.2.2.2.1
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hS hT)
  · intro ch
    let lvl (k : Fin (L + 1)) : ℕ := (hdata (ch.arity k) (ch.op k) (ch.mem k)).choose
    have hpos (k : Fin (L + 1)) : 1 ≤ lvl k :=
      (hdata _ _ (ch.mem k)).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hle (k : Fin (L + 1)) : lvl k ≤ L :=
      (hdata _ _ (ch.mem k)).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hmono (i : Fin L) : lvl i.succ ≤ lvl i.castSucc := by
      by_contra hgt
      have hlt : lvl i.castSucc ≤ lvl i.succ - 1 := by omega
      have hsrc := (hdata _ _ (ch.mem i.castSucc)).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
      have hdst_not := (hdata _ _ (ch.mem i.succ)).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
      have hminor := inAvoidLevel_minor (ch.step i) hsrc
      rw [ch.minor_eq i] at hminor
      exact hdst_not (inAvoidLevel_mono_level hlt hminor)
    obtain ⟨i, heq_lvl⟩ := exists_equal_step_of_antitone lvl hpos hle hmono
    -- Unpack source and target data at arrow `i`.
    let hf := ch.mem i.castSucc
    let hg := ch.mem i.succ
    let S := (hdata _ _ hf).choose_spec.choose
    let hspec_f := (hdata _ _ hf).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    let q := (hdata _ _ hg).choose_spec.choose_spec.choose
    let g_wit := (hdata _ _ hg).choose_spec.choose_spec.choose_spec.choose
    let πT := (hdata _ _ hg).choose_spec.choose_spec.choose_spec.choose_spec.choose
    let hspec_g := (hdata _ _ hg).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    by_contra hno_ov
    have hmiss : ∀ a ∈ S, ch.step i a ∉ optSupport πT := by
      intro a haS hmemT
      apply hno_ov
      refine ⟨i, a, ?_, ?_⟩
      · simp only [I, hf, ↓reduceDIte]
        exact Finset.mem_union_left _ haS
      · simp only [I, hg, ↓reduceDIte]
        exact Finset.mem_union_right _ hmemT
    have hav_fg : IsSAvoidingMinor (ch.op i.castSucc) S g_wit := by
      refine ⟨hspec_g.2.2.2.2.2.2.1, fun a => πT (ch.step i a), ?_, ?_⟩
      · intro a haS
        have hnot := hmiss a haS
        by_contra hne
        exact hnot ((mem_optSupport πT _).mpr hne)
      · intro y t
        have heval : evalOpt (fun a => πT (ch.step i a)) y t =
            fun a => evalOpt πT y t (ch.step i a) := rfl
        change ch.op i.castSucc (evalOpt (fun a => πT (ch.step i a)) y t) = g_wit y
        rw [heval]
        change minor (ch.op i.castSucc) (ch.step i) (evalOpt πT y t) = g_wit y
        rw [ch.minor_eq i]
        exact hspec_g.2.2.2.2.2.2.2.2.1 y t
    have hin_prev : InAvoidLevel B (lvl i.castSucc - 1) g_wit :=
      hspec_f.2.2.2.2.2.1 q g_wit hav_fg
    rw [← heq_lvl] at hin_prev
    exact hspec_g.2.2.2.2.2.2.2.2.2 hin_prev

end PCSP45.MixedFactors
