module

public import PCSP45.SpecGate

@[expose] public section

/-!
# Shared Definitions, Normalization Lemmas, and Cross-Module Contracts (`PCSP45.Contracts`)

This module defines:
1. Elementary algebra on `Cube`, `vAdd`, `minor`, and diagonal normalization `diagNormalize`,
   together with proved reduction lemmas (pullback of bounded adjacent overlap, absence of
   odd symmetric/parity minors from missing width `k ≥ 2`, width-1 existence for `Pol(Γ)`).
2. Inter-module interface signatures (`Prop` contracts) shared across `F2Core`,
   `Quartic`, `CubicFactors`, `MixedFactors`, and `Examples`.
-/

namespace PCSP45.Contracts

open PCSP45.SpecGate

/-! ## 1. Elementary `Cube` and `minor` Algebra -/

@[simp] theorem vAdd_zero {n : ℕ} (x : Cube n) : vAdd x vZero = x := by
  funext i; simp [vAdd, vZero]

@[simp] theorem zero_vAdd {n : ℕ} (x : Cube n) : vAdd vZero x = x := by
  funext i; simp [vAdd, vZero]

@[simp] theorem vAdd_self {n : ℕ} (x : Cube n) : vAdd x x = vZero := by
  funext i; simp [vAdd, vZero]

theorem vAdd_comm {n : ℕ} (x y : Cube n) : vAdd x y = vAdd y x := by
  funext i; simp [vAdd, Bool.xor_comm]

theorem vAdd_assoc {n : ℕ} (x y z : Cube n) : vAdd (vAdd x y) z = vAdd x (vAdd y z) := by
  funext i; simp [vAdd]

@[simp] theorem vAdd_cancel_right {n : ℕ} (x u : Cube n) : vAdd (vAdd x u) u = x := by
  rw [vAdd_assoc, vAdd_self, vAdd_zero]

@[simp] theorem vAdd_cancel_left {n : ℕ} (u x : Cube n) : vAdd u (vAdd u x) = x := by
  rw [← vAdd_assoc, vAdd_self, zero_vAdd]

theorem minor_comp {n p q : ℕ} (f : BoolOp n) (π : Fin n → Fin p) (σ : Fin p → Fin q) :
    minor (minor f π) σ = minor f (σ ∘ π) := rfl

theorem minor_id {n : ℕ} (f : BoolOp n) : minor f id = f := rfl

@[simp] theorem minor_vZero {n p : ℕ} (f : BoolOp n) (π : Fin n → Fin p) :
    minor f π vZero = f vZero := rfl

@[simp] theorem minor_vOne {n p : ℕ} (f : BoolOp n) (π : Fin n → Fin p) :
    minor f π vOne = f vOne := rfl

/-! ## 2. Diagonal Normalization and Missing-Width Basics -/

/-- Diagonal normalization `f̂(x) = f(x) + f(0)`. -/
def diagNormalize {n : ℕ} (f : BoolOp n) : BoolOp n :=
  fun x => xor (f x) (f vZero)

theorem diagNormalize_minor {n p : ℕ} (f : BoolOp n) (π : Fin n → Fin p) :
    diagNormalize (minor f π) = minor (diagNormalize f) π := rfl

@[simp] theorem diagNormalize_vZero {n : ℕ} (f : BoolOp n) :
    diagNormalize f vZero = false := by
  simp [diagNormalize]

/-- Normalized image of an operation family `ℱ`. -/
def diagNormalizeFamily (ℱ : OpFamily) : OpFamily :=
  fun n g => ∃ f : BoolOp n, ℱ n f ∧ diagNormalize f = g

theorem diagNormalizeFamily_isMinion {ℱ : OpFamily} (hℱ : IsMinion ℱ) :
    IsMinion (diagNormalizeFamily ℱ) := by
  refine ⟨?_, ?_⟩
  · rintro n _ ⟨f, hf, rfl⟩
    exact hℱ.1 n f hf
  · rintro n p _ π hp ⟨f, hf, rfl⟩
    exact ⟨minor f π, hℱ.2 n p f π hp hf, (diagNormalize_minor f π).symm⟩

/-- Every finite Boolean promise template has width 1 (via a unary homomorphism on slot 0). -/
theorem pol_hasWidth_one (Γ : BoolTemplate) : HasWidth 1 (Pol Γ) := by
  obtain ⟨h, hh⟩ := Γ.hom
  refine ⟨1, fun x => h (x 0), ⟨Nat.le_refl 1, ?_⟩, fun _ => 0, ?_⟩
  · intro r M hM
    exact hh r (M 0) (hM 0)
  · intro x y hL _
    have hx : x 0 = y 0 := by
      have hcard : ∀ z : Cube 3, widthLeftWt 1 z = if z 0 = true then 1 else 0 := by
        intro z
        unfold widthLeftWt
        have hsub : Finset.univ.filter (fun i : Fin 3 => i.val < 1 ∧ z i = true) =
            if z 0 = true then {0} else ∅ := by
          ext i
          cases hz0 : z 0 <;> fin_cases i <;> simp [hz0]
        rw [hsub]
        split <;> simp
      have h0 := hL
      rw [hcard x, hcard y] at h0
      cases hx0 : x 0 <;> cases hy0 : y 0 <;> simp_all
    simp [minor, hx]

/-- If `f` has no width-`k` minor, its diagonal is nonconstant, so `diagNormalize f` is pinned. -/
theorem diagNormalize_pinned_of_no_width {n k : ℕ} {f : BoolOp n}
    (hno : ∀ π : Fin n → Fin (2 * k + 1), ¬ IsBlockSym k (minor f π)) :
    IsPinned (diagNormalize f) := by
  refine ⟨diagNormalize_vZero f, ?_⟩
  simp only [diagNormalize]
  by_contra h
  have heq : f vOne = f vZero := by
    cases h1 : f vOne <;> cases h0 : f vZero <;> simp_all
  apply hno (fun _ => ⟨0, by omega⟩)
  intro x y _ _
  have hconst : ∀ z : Cube (2 * k + 1),
      minor f (fun _ => ⟨0, by omega⟩) z = f vZero := by
    intro z
    cases hz : z ⟨0, by omega⟩
    · change f (fun _ => z ⟨0, by omega⟩) = f vZero
      have harg : (fun _ : Fin n => z ⟨0, by omega⟩) = vZero := by funext _; exact hz
      rw [harg]
    · change f (fun _ => z ⟨0, by omega⟩) = f vZero
      have harg : (fun _ : Fin n => z ⟨0, by omega⟩) = vOne := by funext _; exact hz
      rw [harg, heq]
  rw [hconst x, hconst y]

theorem diagNormalizeFamily_missesWidth {ℱ : OpFamily} {k : ℕ}
    (hmiss : MissesWidth k ℱ) : MissesWidth k (diagNormalizeFamily ℱ) := by
  rintro ⟨n, _, ⟨f, hf, rfl⟩, π, hsym⟩
  apply hmiss
  refine ⟨n, f, hf, π, ?_⟩
  intro x y hL hR
  have h := hsym x y hL hR
  simp only [minor, diagNormalize] at h ⊢
  cases a : f (fun i => x (π i)) <;> cases b : f (fun i => y (π i)) <;>
    cases c : f vZero <;> simp_all

theorem diagNormalizeFamily_pinned {ℱ : OpFamily} {k : ℕ}
    (hmiss : MissesWidth k ℱ) {n : ℕ} {g : BoolOp n} (hg : diagNormalizeFamily ℱ n g) :
    IsPinned g := by
  rcases hg with ⟨f, hf, rfl⟩
  exact diagNormalize_pinned_of_no_width (fun π hsym => hmiss ⟨n, f, hf, π, hsym⟩)

/-- Bounded adjacent-overlap lists pull back along `diagNormalize`. -/
theorem hasBoundedAdjacentOverlap_of_diagNormalize {ℱ : OpFamily} {B L : ℕ}
    (h : HasBoundedAdjacentOverlap (diagNormalizeFamily ℱ) B L) :
    HasBoundedAdjacentOverlap ℱ B L := by
  rcases h with ⟨I, hcard, hov⟩
  refine ⟨fun n f => I n (diagNormalize f), ?_, ?_⟩
  · intro n f hf
    exact hcard n (diagNormalize f) ⟨f, hf, rfl⟩
  · intro ch
    let ch' : MinorChain (diagNormalizeFamily ℱ) L := {
      arity := ch.arity
      op := fun i => diagNormalize (ch.op i)
      mem := fun i => ⟨ch.op i, ch.mem i, rfl⟩
      step := ch.step
      minor_eq := fun i => by
        rw [← diagNormalize_minor, ch.minor_eq i]
    }
    exact hov ch'

/-- The odd member `r` of `{k, k + 1}`. For `k ≥ 2`, `3 ≤ r` and `r` is odd. -/
def oddWidthArity (k : ℕ) : ℕ := if k % 2 = 1 then k else k + 1

theorem oddWidthArity_ge_three {k : ℕ} (hk : 2 ≤ k) : 3 ≤ oddWidthArity k := by
  unfold oddWidthArity; split <;> omega

theorem oddWidthArity_odd (k : ℕ) : oddWidthArity k % 2 = 1 := by
  unfold oddWidthArity; split <;> omega

/-- Parity operation `x_0 ⊕ ⋯ ⊕ x_{r-1}` on `r` variables. -/
def parityOp (r : ℕ) : BoolOp r := fun y => decide (wt y % 2 = 1)

/-- `f` admits the `r`-ary odd parity minor. -/
def HasOddParityMinor (r : ℕ) {n : ℕ} (f : BoolOp n) : Prop :=
  ∃ π : Fin n → Fin r, minor f π = parityOp r

/-- An operation with no width-`k` minor cannot have a symmetric minor on `oddWidthArity k` inputs. -/
theorem no_sym_oddWidthArity_of_no_width {n k : ℕ} {f : BoolOp n}
    (hno : ∀ π : Fin n → Fin (2 * k + 1), ¬ IsBlockSym k (minor f π)) :
    ∀ σ : Fin n → Fin (oddWidthArity k), ¬ IsSymmetric (minor f σ) := by
  intro σ hsym
  by_cases hk : k % 2 = 1
  · have hr : oddWidthArity k = k := by simp [oddWidthArity, hk]
    let emb : Fin (oddWidthArity k) → Fin (2 * k + 1) := fun j => ⟨j.val, by omega⟩
    apply hno (emb ∘ σ)
    intro x y hL _
    change minor f σ (fun j => x (emb j)) = minor f σ (fun j => y (emb j))
    apply hsym
    have hwt : ∀ z : Cube (2 * k + 1),
        wt (fun j : Fin (oddWidthArity k) => z (emb j)) = widthLeftWt k z := by
      intro z
      unfold wt widthLeftWt
      refine Finset.card_bij (fun j _ => emb j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨by have := j.isLt; dsimp [emb]; omega, hj⟩
      · intro a _ b _ hab
        have hv : (emb a).val = (emb b).val := congrArg Fin.val hab
        exact Fin.ext hv
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.val, by omega⟩, by simp [emb, hi.2], Fin.ext rfl⟩
    rw [hwt x, hwt y, hL]
  · have hr : oddWidthArity k = k + 1 := by simp [oddWidthArity, hk]
    let emb : Fin (oddWidthArity k) → Fin (2 * k + 1) := fun j => ⟨k + j.val, by omega⟩
    apply hno (emb ∘ σ)
    intro x y _ hR
    change minor f σ (fun j => x (emb j)) = minor f σ (fun j => y (emb j))
    apply hsym
    have hwt : ∀ z : Cube (2 * k + 1),
        wt (fun j : Fin (oddWidthArity k) => z (emb j)) = widthRightWt k z := by
      intro z
      unfold wt widthRightWt
      refine Finset.card_bij (fun j _ => emb j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨Nat.le_add_right k j.val, hj⟩
      · intro a _ b _ hab
        have hv : k + a.val = k + b.val := congrArg Fin.val hab
        exact Fin.ext (by omega)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨i.val - k, by omega⟩, ?_, Fin.ext (by simp [emb]; omega)⟩
        have hidx : emb ⟨i.val - k, by omega⟩ = i := Fin.ext (by simp [emb]; omega)
        simp [hidx, hi.2]
    rw [hwt x, hwt y, hR]

theorem no_oddParityMinor_of_no_width {n k : ℕ} {f : BoolOp n}
    (hno : ∀ π : Fin n → Fin (2 * k + 1), ¬ IsBlockSym k (minor f π)) :
    ¬ HasOddParityMinor (oddWidthArity k) f := by
  rintro ⟨σ, hσ⟩
  apply no_sym_oddWidthArity_of_no_width hno σ
  rw [hσ]
  intro x y hwt
  simp [parityOp, hwt]

theorem diagNormalize_hasBoundedDegFactors {d m n : ℕ} {f : BoolOp n}
    (h : HasBoundedDegFactors d m f) : HasBoundedDegFactors d m (diagNormalize f) := by
  rcases h with ⟨P, dec, hdeg, hdec⟩
  refine ⟨P, fun v => xor (dec v) (f vZero), hdeg, fun x => ?_⟩
  simp [diagNormalize, hdec x]

theorem diagNormalize_hasMixedGroupCubic {Gord m n : ℕ} {f : BoolOp n}
    (h : HasMixedGroupCubicPresentation Gord m f) :
    HasMixedGroupCubicPresentation Gord m (diagNormalize f) := by
  rcases h with ⟨G, inst1, inst2, h2g, hcard, w, P, dec, hdeg, hdec⟩
  refine ⟨G, inst1, inst2, h2g, hcard, w, P, fun g v => xor (dec g v) (f vZero), hdeg, fun x => ?_⟩
  simp [diagNormalize, hdec x]

/-! ## 3. Shared Cross-Module Contracts -/

/-- Pullback of an order-`s` multilinear form along a map `φ : Cube k → Cube n`. -/
def pullbackForm {s k n : ℕ} (φ : Cube k → Cube n) (T : (Fin s → Cube n) → Bool) :
    (Fin s → Cube k) → Bool :=
  fun xs => T (fun ν => φ (xs ν))

/-- **Degree Reduction** (Peng–Wu, *Basic SDP and the cubic dichotomy for Boolean promise CSPs*,
Theorem 5.1): missing an odd parity minor forces bounded lower-degree functional rank. -/
def MissingParityFunctionalRankStmt : Prop :=
  ∀ (d r : ℕ), 2 ≤ d → 3 ≤ r → r % 2 = 1 →
    ∃ M : ℕ, ∀ (n : ℕ) (f : BoolOp n),
      IsPinned f → HasDegLe d f → ¬ HasOddParityMinor r f →
      HasBoundedDegFactors (d - 1) M f

/-- **Lovett's inequality** (`ar ≤ pr` for all orders `s ≥ 2`):
If `T` has partition rank `≤ r`, then `2^r · tensorBiasSum T ≥ 2^{∑ dims}`. -/
def LovettARLePRStmt : Prop :=
  ∀ (s : ℕ), 2 ≤ s →
    ∀ (dims : Fin s → ℕ) (r : ℕ) (T : ((ν : Fin s) → Cube (dims ν)) → Bool),
      IsMultilinearForm T → HasPartitionRankLe r T →
      ¬ HasAnalyticRankGt r T

/-- **Qualitative Milićević in order 3** (unconditional):
Bounded analytic rank implies bounded slice rank over `𝔽₂`. -/
def QualitativeMilicevic3Stmt : Prop :=
  ∀ A : ℕ, ∃ R : ℕ, ∀ (dims : Fin 3 → ℕ) (T : ((ν : Fin 3) → Cube (dims ν)) → Bool),
    IsMultilinearForm T → ¬ HasAnalyticRankGt A T → HasSliceRankLe R T

/-- **Random-subspace analytic-rank witness in order 3** (unconditional):
Replaces Karam Theorem 1.4 in Lemma 4.3 (`lem:minimum`): if `T` restricted to a subspace
parameterized by `φ : Cube k → Cube n` has analytic rank `> A + 1`, some subspace of
dimension `≤ A + 4` inside `im(φ)` already has analytic rank `> A`. -/
def RandomSubspaceWitness3Stmt : Prop :=
  ∀ (A k n : ℕ) (φ : Cube k → Cube n) (T : (Fin 3 → Cube n) → Bool),
    IsLinearMap φ → IsMultilinearForm T →
    HasAnalyticRankGt (A + 1) (pullbackForm φ T) →
    ∃ ψ : Cube (A + 4) → Cube k, IsLinearMap ψ ∧
      HasAnalyticRankGt A (pullbackForm (fun v => φ (ψ v)) T)

/-- **Mod-8 weight expansion** (eq. (4), unconditional):
For any binary matrix `A : Fin m → Cube n`, the integer Hamming weight `|Ax| mod 8` expands as
`∑_i c_i x_i - 2 ∑_{i < j} c_{ij} x_i x_j + 4 ∑_{i < j < h} c_{ijh} x_i x_j x_h (mod 8)`,
and its bit 2 equals `e_4(Ax)`. -/
def Mod8WeightExpansionStmt : Prop :=
  ∀ (m n : ℕ) (A : Fin m → Cube n),
    let c1 (i : Fin n) : ZMod 8 :=
      ∑ r : Fin m, if A r i = true then (1 : ZMod 8) else 0
    let c2 (i j : Fin n) : ZMod 8 :=
      ∑ r : Fin m, if A r i = true ∧ A r j = true then (1 : ZMod 8) else 0
    let c3 (i j h : Fin n) : ZMod 8 :=
      ∑ r : Fin m, if A r i = true ∧ A r j = true ∧ A r h = true then (1 : ZMod 8) else 0
    ∀ x : Cube n,
      ((wt (fun r => dotF2 (A r) x) : ℕ) : ZMod 8) =
        (∑ i : Fin n, if x i then c1 i else 0) -
        2 * (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ x i = true ∧ x j = true then c2 i j else 0) +
        4 * (∑ i : Fin n, ∑ j : Fin n, ∑ h : Fin n,
          if i < j ∧ j < h ∧ x i = true ∧ x j = true ∧ x h = true then c3 i j h else 0) ∧
      elemSym 4 (fun r => dotF2 (A r) x) =
        decide (((wt (fun r => dotF2 (A r) x) : ℕ) : ZMod 8).val / 4 % 2 = 1)

/-! ### Section 6 Shared Mixed-Presentation Structures -/

/-- A normalized integer quadratic modulo 4 on `n` ordinary bits `x` and one anchor bit `u`:
`R(x, u) = l_* u + ∑_i l_i x_i + u ∑_i c_i x_i + ∑_{i < j} a_{ij} x_i x_j mod 4`. -/
structure Mod4Quad (n : ℕ) where
  linAnchor : ZMod 4
  linOrd : Fin n → ZMod 4
  crossAnchor : Fin n → ZMod 4
  quadOrd : Fin n → Fin n → ZMod 4

/-- Evaluate a `Mod4Quad` at `(x, u)`. -/
def Mod4Quad.eval {n : ℕ} (R : Mod4Quad n) (x : Cube n) (u : Bool) : ZMod 4 :=
  (if u then R.linAnchor else 0) +
  (∑ i : Fin n, if x i then R.linOrd i else 0) +
  (if u then ∑ i : Fin n, if x i then R.crossAnchor i else 0 else 0) +
  (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ x i = true ∧ x j = true then R.quadOrd i j else 0)

/-- Ordinary binary off-diagonal bilinear form of a `Mod4Quad`. -/
def Mod4Quad.ordBinForm {n : ℕ} (R : Mod4Quad n) : (Fin 2 → Cube n) → Bool :=
  carryBinForm R.quadOrd

/-- A mod-4 target table change `E : Cube r → ZMod 4`: normalized at zero,
complement-invariant, and of integer multilinear degree `≤ 2` mod 4. -/
def IsValidMod4Change {r : ℕ} (E : Cube r → ZMod 4) : Prop :=
  E vZero = 0 ∧
  (∀ y : Cube r, E (vAdd y vOne) = E y) ∧
  ∃ (l : Fin r → ZMod 4) (q : Fin r → Fin r → ZMod 4),
    ∀ y : Cube r, E y =
      (∑ i : Fin r, if y i then l i else 0) +
      (∑ i : Fin r, ∑ j : Fin r, if i < j ∧ y i = true ∧ y j = true then q i j else 0)

/-- An anchored Boolean operation `f(x, u)` on `n` ordinary bits and one anchor bit `u`. -/
abbrev AnchoredOp (n : ℕ) : Type := Cube n → Bool → Bool

/-- Embed `(x, u)` into `Cube (n + 1)` with anchor at slot 0. -/
def consAnchor {n : ℕ} (u : Bool) (x : Cube n) : Cube (n + 1) :=
  Fin.cases u x

/-- An anchored Boolean operation has total degree `≤ d` (on `n + 1` variables) and vanishes at `(0, 0)`. -/
def IsNormAnchoredDegLe (d : ℕ) {n : ℕ} (f : AnchoredOp n) : Prop :=
  f vZero false = false ∧ HasDegLe d (fun z : Cube (n + 1) => f (fun i => z i.succ) (z 0))

/-- Ordinary slice `f(x, 0)` of an anchored Boolean operation. -/
def ordSlice {n : ℕ} (f : AnchoredOp n) : BoolOp n := fun x => f x false

/-- **Lemma 6.2** (`lem:mixedlift`, Level 2, unconditional):
Simultaneous lifting of mod-4 and mod-2 quadratics with `u = parity(y)`, keeping the
abelian `2`-group table fixed. -/
def LemMixedLift2Stmt : Prop :=
  ∀ (r Gord aR aQ : ℕ), 3 ≤ r → r % 2 = 1 →
    ∃ R₂ : ℕ, ∀ (n : ℕ)
      (G : Type) [AddCommGroup G] [Fintype G],
      (∃ e : ℕ, Fintype.card G = 2 ^ e) → Fintype.card G ≤ Gord →
      ∀ (w : Fin n → G) (wA : G)
        (R : Fin aR → Mod4Quad n)
        (Q : Fin aQ → AnchoredOp n),
        (∀ l, IsNormAnchoredDegLe 2 (Q l)) →
        (∀ (lamR : Fin aR → Bool) (lamQ : Fin aQ → Bool),
          ((∃ h, lamR h = true) ∨ (∃ l, lamQ l = true)) →
          ∀ rk < R₂, ¬ HasEssentialPRLe rk (fun xs =>
            xor (finsetXor Finset.univ (fun h => lamR h && (R h).ordBinForm xs))
                (finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (Q l)) xs)))) →
        ∀ (π₀ : Fin n → Fin r)
          (ER : Fin aR → Cube r → ZMod 4)
          (EQ : Fin aQ → BoolOp r),
          (∀ h, IsValidMod4Change (ER h)) →
          (∀ l, HasDegLe 2 (EQ l) ∧ EQ l vZero = false ∧ ∀ y, EQ l (vAdd y vOne) = EQ l y) →
          ∃ π : Fin n → Fin r,
            (∀ y : Cube r,
              (∑ i : Fin n, if y (π i) then w i else 0) + (if parityOp r y then wA else 0) =
              (∑ i : Fin n, if y (π₀ i) then w i else 0) + (if parityOp r y then wA else 0)) ∧
            (∀ h (y : Cube r),
              (R h).eval (fun i => y (π i)) (parityOp r y) =
              (R h).eval (fun i => y (π₀ i)) (parityOp r y) + ER h y) ∧
            (∀ l (y : Cube r),
              Q l (fun i => y (π i)) (parityOp r y) =
              xor (Q l (fun i => y (π₀ i)) (parityOp r y)) (EQ l y))

/-- **Lemma 6.2** (`lem:mixedlift`, Level 3, given `DisjointSubtensorARHyp 3`):
Simultaneous lifting of anchored cubics keeping the group, mod-4, and mod-2 quadratic tables fixed. -/
def LemMixedLift3Stmt : Prop :=
  DisjointSubtensorARHyp 3 →
  ∀ (r Gord aR aQ aC : ℕ), 3 ≤ r → r % 2 = 1 →
    ∃ R₃ : ℕ, ∀ (n : ℕ)
      (G : Type) [AddCommGroup G] [Fintype G],
      (∃ e : ℕ, Fintype.card G = 2 ^ e) → Fintype.card G ≤ Gord →
      ∀ (w : Fin n → G) (wA : G)
        (R : Fin aR → Mod4Quad n)
        (Q : Fin aQ → AnchoredOp n)
        (C : Fin aC → AnchoredOp n),
        (∀ l, IsNormAnchoredDegLe 2 (Q l)) →
        (∀ h, IsNormAnchoredDegLe 3 (C h)) →
        (∀ lam : Fin aC → Bool, (∃ h, lam h = true) →
          ∀ rk < R₃, ¬ HasEssentialPRLe rk (fun xs =>
            finsetXor Finset.univ (fun h => lam h && polar 3 (ordSlice (C h)) xs))) →
        ∀ (π₀ : Fin n → Fin r) (EC : Fin aC → BoolOp r),
          (∀ h, HasDegLe 3 (EC h) ∧ EC h vZero = false ∧ ∀ y, EC h (vAdd y vOne) = EC h y) →
          ∃ π : Fin n → Fin r,
            (∀ y : Cube r,
              (∑ i : Fin n, if y (π i) then w i else 0) + (if parityOp r y then wA else 0) =
              (∑ i : Fin n, if y (π₀ i) then w i else 0) + (if parityOp r y then wA else 0)) ∧
            (∀ h (y : Cube r),
              (R h).eval (fun i => y (π i)) (parityOp r y) =
              (R h).eval (fun i => y (π₀ i)) (parityOp r y)) ∧
            (∀ l (y : Cube r),
              Q l (fun i => y (π i)) (parityOp r y) =
              Q l (fun i => y (π₀ i)) (parityOp r y)) ∧
            (∀ h (y : Cube r),
              C h (fun i => y (π i)) (parityOp r y) =
              xor (C h (fun i => y (π₀ i)) (parityOp r y)) (EC h y))

/-- **Lemma 6.2** (`lem:mixedlift`, Level 4, given `DisjointSubtensorARHyp 4`):
Simultaneous lifting of anchored quartics keeping group, mod-4/mod-2 quadratic, and cubic tables fixed. -/
def LemMixedLift4Stmt : Prop :=
  DisjointSubtensorARHyp 4 →
  ∀ (r Gord aR aQ aC aF : ℕ), 3 ≤ r → r % 2 = 1 →
    ∃ R₄ : ℕ, ∀ (n : ℕ)
      (G : Type) [AddCommGroup G] [Fintype G],
      (∃ e : ℕ, Fintype.card G = 2 ^ e) → Fintype.card G ≤ Gord →
      ∀ (w : Fin n → G) (wA : G)
        (R : Fin aR → Mod4Quad n)
        (Q : Fin aQ → AnchoredOp n)
        (C : Fin aC → AnchoredOp n)
        (F : Fin aF → AnchoredOp n),
        (∀ l, IsNormAnchoredDegLe 2 (Q l)) →
        (∀ h, IsNormAnchoredDegLe 3 (C h)) →
        (∀ h, IsNormAnchoredDegLe 4 (F h)) →
        (∀ lam : Fin aF → Bool, (∃ h, lam h = true) →
          ∀ rk < R₄, ¬ HasEssentialPRLe rk (fun xs =>
            finsetXor Finset.univ (fun h => lam h && polar 4 (ordSlice (F h)) xs))) →
        ∀ (π₀ : Fin n → Fin r) (EF : Fin aF → BoolOp r),
          (∀ h, HasDegLe 4 (EF h) ∧ EF h vZero = false ∧ ∀ y, EF h (vAdd y vOne) = EF h y) →
          ∃ π : Fin n → Fin r,
            (∀ y : Cube r,
              (∑ i : Fin n, if y (π i) then w i else 0) + (if parityOp r y then wA else 0) =
              (∑ i : Fin n, if y (π₀ i) then w i else 0) + (if parityOp r y then wA else 0)) ∧
            (∀ h (y : Cube r),
              (R h).eval (fun i => y (π i)) (parityOp r y) =
              (R h).eval (fun i => y (π₀ i)) (parityOp r y)) ∧
            (∀ l (y : Cube r),
              Q l (fun i => y (π i)) (parityOp r y) =
              Q l (fun i => y (π₀ i)) (parityOp r y)) ∧
            (∀ h (y : Cube r),
              C h (fun i => y (π i)) (parityOp r y) =
              C h (fun i => y (π₀ i)) (parityOp r y)) ∧
            (∀ h (y : Cube r),
              F h (fun i => y (π i)) (parityOp r y) =
              xor (F h (fun i => y (π₀ i)) (parityOp r y)) (EF h y))

/-! ### Section 4 Shared Closed Cubic Presentation -/

/-- A closed presentation `(W, Q, C)` of `P` as in eq. (1) (`eq:closed`):
- `W` is spanned by `w` linear covectors `L : Fin w → Cube n`,
- `Q : Fin j → BoolOp n` are normalized quadratics with `∂Q_i ∈ span(L)`,
- `C : Fin t → BoolOp n` are normalized cubics with `∂C_h = ∑_i a_{hi} Q_i + D_h(L)` (`deg D_h ≤ 2`),
- `dec` reconstructs `P(x)` pointwise from `(L(x), Q(x), C(x))`. -/
structure ClosedCubicPres {n : ℕ} (w j t : ℕ) (P : BoolOp n) where
  L : Fin w → Cube n
  Q : Fin j → BoolOp n
  C : Fin t → BoolOp n
  dec : (Fin w → Bool) → (Fin j → Bool) → (Fin t → Bool) → Bool
  Q_norm : ∀ i, Q i vZero = false ∧ HasDegLe 2 (Q i)
  C_norm : ∀ h, C h vZero = false ∧ HasDegLe 3 (C h)
  Q_closed : ∀ i, ∃ c : Fin w → Bool, ∀ x,
    normCompDeriv (Q i) x = finsetXor Finset.univ (fun a => c a && dotF2 (L a) x)
  C_closed : ∀ h, ∃ (a : Fin j → Bool) (D : BoolOp w),
    HasDegLe 2 D ∧ ∀ x,
      normCompDeriv (C h) x =
        xor (finsetXor Finset.univ (fun i => a i && Q i x))
            (D (fun b => dotF2 (L b) x))
  eval_eq : ∀ x, P x = dec (fun b => dotF2 (L b) x) (fun i => Q i x) (fun h => C h x)

end PCSP45.Contracts
