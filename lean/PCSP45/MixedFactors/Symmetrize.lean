module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.F2Core.Poly
public import PCSP45.F2Core.Ranks
public import PCSP45.F2Core.MixedLift
public import PCSP45.MixedFactors.Presentation

@[expose] public section

/-!
# Section 6.3: Classical Symmetrization and Ternary Cyclic Averaging (`eq:average`)

This module proves:
1. Elementary properties of `parityOp r` (`parityOp_vZero`, `parityOp_complement`, `degree_parityOp`).
2. `classicalSymChange`: given a normalized anchored Boolean slot `V` of degree `≤ s` (`1 ≤ s`)
   whose raw complement difference after `(y ∘ π₀, parityOp r y)` is symmetric, the change
   `E(y) = V₀(y) ⊕ (parityOp r y && g(y))` has degree `≤ s`, vanishes at `0`, is complement-invariant,
   and makes `V₀ ⊕ E` symmetric.
3. `ternaryAvgChange`: at `r = 3`, the cyclic average `3 * (V₀ + V₀ ∘ ρ + V₀ ∘ ρ²) - V₀` in
   `ZMod 4` satisfies `IsValidMod4Change` and makes `V₀ + E` symmetric whenever the raw
   complement difference of `V₀` is symmetric.
4. `symmetrize_groupCubic` and `symmetrize_deg5`: when all joint essential rank tests pass and
   `∑ P.w ∈ freqSubgroup r P.w`, bucket filling + `lem_mixed_lift2/3/4` produces a symmetric
   `r`-ary minor of `f`.
-/

namespace PCSP45.MixedFactors

open PCSP45.SpecGate PCSP45.Contracts PCSP45.F2Core
open scoped BigOperators

/-! ## 1. Parity Operation Helpers -/

theorem parityOp_eq_finsetXor (r : ℕ) (y : Cube r) :
    parityOp r y = finsetXor Finset.univ y := rfl

@[simp] theorem parityOp_vZero (r : ℕ) : parityOp r vZero = false := by
  simp [parityOp, wt, vZero]

theorem parityOp_vAdd (r : ℕ) (x y : Cube r) :
    parityOp r (vAdd x y) = xor (parityOp r x) (parityOp r y) :=
  finsetXor_xor Finset.univ x y

theorem parityOp_vOne (r : ℕ) : parityOp r vOne = decide (r % 2 = 1) := by
  simp [parityOp, wt, vOne]

theorem parityOp_complement {r : ℕ} (hodd : r % 2 = 1) (y : Cube r) :
    parityOp r (vAdd y vOne) = !(parityOp r y) := by
  rw [parityOp_vAdd, parityOp_vOne, hodd]
  cases parityOp r y <;> rfl

theorem degree_parityOp (r : ℕ) : HasDegLe 1 (parityOp r) := by
  have heq : parityOp r = fun y => finsetXor Finset.univ (fun i : Fin r => y i) := rfl
  rw [heq]
  exact degree_finsetXor Finset.univ (fun i y => y i) (fun i _ => degree_coord i)

theorem isSymmetric_parityOp (r : ℕ) : IsSymmetric (parityOp r) := by
  intro x y hwt
  simp [parityOp, hwt]

/-! ## 2. Classical Symmetrization Change (`p(y) g(y) ⊕ V₀(y)`) -/

/-- Pullback of an anchored Boolean operation along `π : Fin n → Fin r` with anchor `parityOp r`. -/
def evalAnchoredParity {n r : ℕ} (V : AnchoredOp n) (π : Fin n → Fin r) : BoolOp r :=
  fun y => V (fun i => y (π i)) (parityOp r y)

theorem evalAnchoredParity_vZero {n r d : ℕ} {V : AnchoredOp n}
    (hV : IsNormAnchoredDegLe d V) (π : Fin n → Fin r) :
    evalAnchoredParity V π vZero = false := by
  have h0 : (fun i : Fin n => (vZero : Cube r) (π i)) = vZero := rfl
  simpa [evalAnchoredParity, parityOp_vZero, h0] using hV.1

theorem hasDegLe_evalAnchoredParity {n r d : ℕ} {V : AnchoredOp n}
    (hV : IsNormAnchoredDegLe d V) (π : Fin n → Fin r) :
    HasDegLe d (evalAnchoredParity V π) := by
  let A : Cube r → Cube (n + 1) := fun y => cons (parityOp r y) (fun i => y (π i))
  have hA : IsLinearMap A := by
    intro x y
    funext i
    induction i using Fin.cases with
    | zero => simp [A, vAdd, parityOp_vAdd]
    | succ j => simp [A, vAdd, cons]
  have hcomp := degree_linear_comp hV.2 A hA
  have heq : evalAnchoredParity V π = fun y => V (fun i => A y i.succ) (A y 0) := by
    funext y; rfl
  rwa [heq]

/-- Classical symmetrization change `E(y) = V₀(y) ⊕ (parityOp r y && (V₀(y + 1) ⊕ V₀(y)))`. -/
def classicalSymChange {r : ℕ} (V₀ : BoolOp r) : BoolOp r :=
  fun y => xor (V₀ y) (parityOp r y && xor (V₀ (vAdd y vOne)) (V₀ y))

theorem classicalSymChange_spec {r s : ℕ} (hs : 1 ≤ s) (hodd : r % 2 = 1)
    {V₀ : BoolOp r} (hdeg : HasDegLe s V₀) (hzero : V₀ vZero = false)
    (hsym_diff : IsSymmetric (fun y => xor (V₀ (vAdd y vOne)) (V₀ y))) :
    HasDegLe s (classicalSymChange V₀) ∧
    classicalSymChange V₀ vZero = false ∧
    (∀ y : Cube r, classicalSymChange V₀ (vAdd y vOne) = classicalSymChange V₀ y) ∧
    IsSymmetric (fun y => xor (V₀ y) (classicalSymChange V₀ y)) := by
  let g : BoolOp r := fun y => xor (V₀ (vAdd y vOne)) (V₀ y)
  have hg_deg : HasDegLe (s - 1) g := degree_rawDiff hdeg vOne
  have hpg_deg : HasDegLe s (fun y => parityOp r y && g y) := by
    have hm := degree_mul (degree_parityOp r) hg_deg
    have hsum : 1 + (s - 1) = s := by omega
    rwa [hsum] at hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact degree_add hdeg hpg_deg
  · simp [classicalSymChange, hzero]
  · intro y
    have hp : parityOp r (vAdd y vOne) = !(parityOp r y) := parityOp_complement hodd y
    have hg : g (vAdd y vOne) = g y := by
      simp only [g, vAdd_cancel_right]
      cases V₀ y <;> cases V₀ (vAdd y vOne) <;> rfl
    change xor (V₀ (vAdd y vOne)) (parityOp r (vAdd y vOne) && g (vAdd y vOne)) =
      xor (V₀ y) (parityOp r y && g y)
    rw [hp, hg]
    dsimp only [g]
    cases V₀ (vAdd y vOne) <;> cases V₀ y <;> cases parityOp r y <;> rfl
  · intro x y hwt
    have hsimp (z : Cube r) : xor (V₀ z) (classicalSymChange V₀ z) = (parityOp r z && g z) := by
      dsimp only [classicalSymChange, g]
      cases V₀ z <;> cases parityOp r z <;> cases V₀ (vAdd z vOne) <;> rfl
    change xor (V₀ x) (classicalSymChange V₀ x) = xor (V₀ y) (classicalSymChange V₀ y)
    rw [hsimp x, hsimp y, isSymmetric_parityOp r x y hwt]
    congr 1
    exact hsym_diff x y hwt

/-! ## 3. Ternary Cyclic Averaging in `ZMod 4` (`eq:average`) -/

/-- Cyclic shift on `Fin 3`: `0 ↦ 1 ↦ 2 ↦ 0`. -/
def rot3 (i : Fin 3) : Fin 3 :=
  ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- Cyclic shift of a ternary Boolean vector. -/
def rotCube3 (y : Cube 3) : Cube 3 := fun i => y (rot3 i)

theorem rotCube3_cubed (y : Cube 3) : rotCube3 (rotCube3 (rotCube3 y)) = y := by
  funext i; fin_cases i <;> rfl

theorem rotCube3_vZero : rotCube3 vZero = vZero := by
  funext i; fin_cases i <;> rfl

theorem rotCube3_vOne : rotCube3 vOne = vOne := by
  funext i; fin_cases i <;> rfl

theorem rotCube3_vAdd_vOne (y : Cube 3) :
    rotCube3 (vAdd y vOne) = vAdd (rotCube3 y) vOne := by
  funext i; fin_cases i <;> rfl

theorem wt_rotCube3 (y : Cube 3) : wt (rotCube3 y) = wt y := by
  have hall : ∀ x : Cube 3, wt (rotCube3 x) = wt x := by decide
  exact hall y

theorem cube3_same_wt_orbit (x y : Cube 3) (hwt : wt x = wt y) :
    x = y ∨ x = rotCube3 y ∨ x = rotCube3 (rotCube3 y) := by
  have hall : ∀ a b : Cube 3, wt a = wt b →
      a = b ∨ a = rotCube3 b ∨ a = rotCube3 (rotCube3 b) := by decide
  exact hall x y hwt

/-- Ternary cyclic average `V_sym = 3 * (V₀ + V₀ ∘ ρ + V₀ ∘ ρ²)` in `ZMod 4`. -/
def ternaryAvg (V₀ : Cube 3 → ZMod 4) (y : Cube 3) : ZMod 4 :=
  3 * (V₀ y + V₀ (rotCube3 y) + V₀ (rotCube3 (rotCube3 y)))

/-- Ternary cyclic averaging change `E = V_sym - V₀` in `ZMod 4`. -/
def ternaryAvgChange (V₀ : Cube 3 → ZMod 4) (y : Cube 3) : ZMod 4 :=
  ternaryAvg V₀ y - V₀ y

theorem ternaryAvg_rot (V₀ : Cube 3 → ZMod 4) (y : Cube 3) :
    ternaryAvg V₀ (rotCube3 y) = ternaryAvg V₀ y := by
  unfold ternaryAvg
  rw [rotCube3_cubed]
  ring

theorem isSymmetricZ4_ternaryAvg (V₀ : Cube 3 → ZMod 4) :
    IsSymmetricZ4 (ternaryAvg V₀) := by
  intro x y hwt
  rcases cube3_same_wt_orbit x y hwt with rfl | rfl | rfl
  · rfl
  · exact ternaryAvg_rot V₀ y
  · rw [ternaryAvg_rot, ternaryAvg_rot]

theorem ternaryAvgChange_spec (V₀ : Cube 3 → ZMod 4)
    (hzero : V₀ vZero = 0)
    (hsym_diff : IsSymmetricZ4 (fun y => V₀ (vAdd y vOne) - V₀ y)) :
    IsValidMod4Change (ternaryAvgChange V₀) ∧
    IsSymmetricZ4 (fun y => V₀ y + ternaryAvgChange V₀ y) := by
  have hadd_eq : (fun y => V₀ y + ternaryAvgChange V₀ y) = ternaryAvg V₀ := by
    funext y; simp [ternaryAvgChange]
  refine ⟨⟨?_, ?_, ?_⟩, hadd_eq ▸ isSymmetricZ4_ternaryAvg V₀⟩
  · simp [ternaryAvgChange, ternaryAvg, rotCube3_vZero, hzero]
  · intro y
    set d : ZMod 4 := V₀ (vAdd y vOne) - V₀ y
    have hd1 : V₀ (vAdd (rotCube3 y) vOne) - V₀ (rotCube3 y) = d :=
      hsym_diff (rotCube3 y) y (wt_rotCube3 y)
    have hd2 : V₀ (vAdd (rotCube3 (rotCube3 y)) vOne) - V₀ (rotCube3 (rotCube3 y)) = d :=
      hsym_diff (rotCube3 (rotCube3 y)) y ((wt_rotCube3 _).trans (wt_rotCube3 y))
    have havg_diff : ternaryAvg V₀ (vAdd y vOne) - ternaryAvg V₀ y = d := by
      have h9 : (9 : ZMod 4) = 1 := by decide
      calc
        ternaryAvg V₀ (vAdd y vOne) - ternaryAvg V₀ y
          = 3 * ((V₀ (vAdd y vOne) - V₀ y) +
                 (V₀ (vAdd (rotCube3 y) vOne) - V₀ (rotCube3 y)) +
                 (V₀ (vAdd (rotCube3 (rotCube3 y)) vOne) - V₀ (rotCube3 (rotCube3 y)))) := by
            unfold ternaryAvg
            rw [rotCube3_vAdd_vOne, rotCube3_vAdd_vOne]
            ring
        _ = 3 * (d + d + d) := by rw [hd1, hd2]
        _ = 9 * d := by ring
        _ = d := by rw [h9, one_mul]
    unfold ternaryAvgChange
    linear_combination havg_diff
  · -- Degree ≤ 2 over `ZMod 4`: top cubic coefficient cancels because `8 = 0` in `ZMod 4`.
    let E := ternaryAvgChange V₀
    let l : Fin 3 → ZMod 4 := fun i => E (stdBasis i)
    let q : Fin 3 → Fin 3 → ZMod 4 := fun i j =>
      E (vAdd (stdBasis i) (stdBasis j)) - E (stdBasis i) - E (stdBasis j)
    refine ⟨l, q, fun y => ?_⟩
    have hE0 : E vZero = 0 := by
      simp [E, ternaryAvgChange, ternaryAvg, rotCube3_vZero, hzero]
    have h8 : (8 : ZMod 4) = 0 := by decide
    have hE111 : E vOne = 0 := by
      have : E vOne = 8 * V₀ vOne := by
        unfold E ternaryAvgChange ternaryAvg
        rw [rotCube3_vOne, rotCube3_vOne]
        ring
      rw [this, h8, zero_mul]
    let e0 : Cube 3 := stdBasis 0
    let e1 : Cube 3 := stdBasis 1
    let e2 : Cube 3 := stdBasis 2
    let e01 : Cube 3 := vAdd e0 e1
    let e02 : Cube 3 := vAdd e0 e2
    let e12 : Cube 3 := vAdd e1 e2
    have hr0 : rotCube3 e0 = e2 := by funext i; fin_cases i <;> rfl
    have hr2 : rotCube3 e2 = e1 := by funext i; fin_cases i <;> rfl
    have hr1 : rotCube3 e1 = e0 := by funext i; fin_cases i <;> rfl
    have hr01 : rotCube3 e01 = e02 := by funext i; fin_cases i <;> rfl
    have hr02 : rotCube3 e02 = e12 := by funext i; fin_cases i <;> rfl
    have hr12 : rotCube3 e12 = e01 := by funext i; fin_cases i <;> rfl
    have hsum1 : E e0 + E e1 + E e2 = 0 := by
      have : E e0 + E e1 + E e2 = 8 * (V₀ e0 + V₀ e1 + V₀ e2) := by
        unfold E ternaryAvgChange ternaryAvg
        rw [hr0, hr2, hr1, hr0]
        ring
      rw [this, h8, zero_mul]
    have hsum2 : E e01 + E e02 + E e12 = 0 := by
      have : E e01 + E e02 + E e12 = 8 * (V₀ e01 + V₀ e02 + V₀ e12) := by
        unfold E ternaryAvgChange ternaryAvg
        rw [hr01, hr02, hr12, hr01]
        ring
      rw [this, h8, zero_mul]
    change E y = _
    rcases hy0 : y 0 with _ | _ <;> rcases hy1 : y 1 with _ | _ <;> rcases hy2 : y 2 with _ | _
    · have hy : y = vZero := by funext i; fin_cases i <;> simp [vZero, hy0, hy1, hy2]
      rw [hy, hE0]
      simp [vZero]
    · have hy : y = e2 := by funext i; fin_cases i <;> simp [e2, stdBasis, hy0, hy1, hy2]
      rw [hy]
      simp [Fin.sum_univ_three, e2, stdBasis, l]
    · have hy : y = e1 := by funext i; fin_cases i <;> simp [e1, stdBasis, hy0, hy1, hy2]
      rw [hy]
      simp [Fin.sum_univ_three, e1, stdBasis, l]
    · have hy : y = e12 := by funext i; fin_cases i <;> simp [e12, e1, e2, stdBasis, vAdd, hy0, hy1, hy2]
      rw [hy]
      simp only [Fin.sum_univ_three]
      have hb0 : e12 0 = false := rfl
      have hb1 : e12 1 = true := rfl
      have hb2 : e12 2 = true := rfl
      simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, and_false, and_true,
        Fin.isValue, show (1 : Fin 3) < 2 by decide, show ¬ ((0 : Fin 3) < 0) by decide,
        show ¬ ((1 : Fin 3) < 0) by decide, show ¬ ((1 : Fin 3) < 1) by decide,
        show ¬ ((2 : Fin 3) < 0) by decide, show ¬ ((2 : Fin 3) < 1) by decide,
        show ¬ ((2 : Fin 3) < 2) by decide, zero_add, add_zero]
      dsimp only [l, q, e12, e1, e2]
      ring
    · have hy : y = e0 := by funext i; fin_cases i <;> simp [e0, stdBasis, hy0, hy1, hy2]
      rw [hy]
      simp [Fin.sum_univ_three, e0, stdBasis, l]
    · have hy : y = e02 := by funext i; fin_cases i <;> simp [e02, e0, e2, stdBasis, vAdd, hy0, hy1, hy2]
      rw [hy]
      simp only [Fin.sum_univ_three]
      have hb0 : e02 0 = true := rfl
      have hb1 : e02 1 = false := rfl
      have hb2 : e02 2 = true := rfl
      simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, and_false, and_true,
        Fin.isValue, show (0 : Fin 3) < 2 by decide, show ¬ ((0 : Fin 3) < 0) by decide,
        show ¬ ((1 : Fin 3) < 0) by decide, show ¬ ((1 : Fin 3) < 1) by decide,
        show ¬ ((2 : Fin 3) < 0) by decide, show ¬ ((2 : Fin 3) < 1) by decide,
        show ¬ ((2 : Fin 3) < 2) by decide, zero_add, add_zero]
      dsimp only [l, q, e02, e0, e2]
      ring
    · have hy : y = e01 := by funext i; fin_cases i <;> simp [e01, e0, e1, stdBasis, vAdd, hy0, hy1, hy2]
      rw [hy]
      simp only [Fin.sum_univ_three]
      have hb0 : e01 0 = true := rfl
      have hb1 : e01 1 = true := rfl
      have hb2 : e01 2 = false := rfl
      simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, and_false, and_true,
        Fin.isValue, show (0 : Fin 3) < 1 by decide, show ¬ ((0 : Fin 3) < 0) by decide,
        show ¬ ((1 : Fin 3) < 0) by decide, show ¬ ((1 : Fin 3) < 1) by decide,
        show ¬ ((2 : Fin 3) < 0) by decide, show ¬ ((2 : Fin 3) < 1) by decide,
        show ¬ ((2 : Fin 3) < 2) by decide, zero_add, add_zero]
      dsimp only [l, q, e01, e0, e1]
      ring
    · have hy : y = vOne := by funext i; fin_cases i <;> simp [vOne, hy0, hy1, hy2]
      rw [hy, hE111]
      simp only [Fin.sum_univ_three, vOne, ↓reduceIte, and_true, Fin.isValue,
        show (0 : Fin 3) < 1 by decide, show (0 : Fin 3) < 2 by decide,
        show (1 : Fin 3) < 2 by decide, show ¬ ((0 : Fin 3) < 0) by decide,
        show ¬ ((1 : Fin 3) < 0) by decide, show ¬ ((1 : Fin 3) < 1) by decide,
        show ¬ ((2 : Fin 3) < 0) by decide, show ¬ ((2 : Fin 3) < 1) by decide,
        show ¬ ((2 : Fin 3) < 2) by decide, zero_add, add_zero]
      dsimp only [l, q]
      change 0 = E e0 + E e1 + E e2 + ((E e01 - E e0 - E e1) + (E e02 - E e0 - E e2) + (E e12 - E e1 - E e2))
      linear_combination -(hsum2 - hsum1)

/-! ## 4. Full Symmetrization Contradiction Lemmas -/

/-- Helper: `Mod4Quad.eval` vanishes at `(vZero, false)`. -/
theorem mod4Quad_eval_vZero {n : ℕ} (R : Mod4Quad n) : R.eval vZero false = 0 := by
  simp [Mod4Quad.eval, vZero]

/-- Helper: `(vAdd y vOne) ∘ π = vAdd (y ∘ π) vOne`. -/
private theorem comp_vAdd_vOne {n r : ℕ} (π : Fin n → Fin r) (y : Cube r) :
    (fun i : Fin n => (vAdd y vOne) (π i)) = vAdd (fun i => y (π i)) vOne := by
  funext i; rfl

/-- **Symmetrization for Theorem 1.2(1)** (`aF = 0, aR = 0`, arbitrary odd `r ≥ 3`):
If a presentation `P` passes the level-2 and level-3 joint essential rank thresholds
and `∑ P.w ∈ freqSubgroup r P.w`, then `f` admits a symmetric `r`-ary minor. -/
theorem symmetrize_groupCubic (h3 : DisjointSubtensorARHyp 3)
    (r Gord aC aQ : ℕ) (hr : 3 ≤ r) (hodd : r % 2 = 1) :
    ∃ R₂ R₃ : ℕ, ∀ (n : ℕ) (f : BoolOp n) (P : MixedPres n Gord 0 aC 0 aQ f),
      (∀ (lamQ : Fin aQ → Bool), (∃ l, lamQ l = true) →
        ∀ rk < R₂, ¬ HasEssentialPRLe rk (fun xs =>
          finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs))) →
      (∀ (lamC : Fin aC → Bool), (∃ c, lamC c = true) →
        ∀ rk < R₃, ¬ HasEssentialPRLe rk (fun xs =>
          finsetXor Finset.univ (fun c => lamC c && polar 3 (ordSlice (P.C c)) xs))) →
      (∑ i : Fin n, P.w i) ∈ freqSubgroup r P.w →
      ∃ π : Fin n → Fin r, IsSymmetric (minor f π) := by
  obtain ⟨R₂, hLift2⟩ := lem_mixed_lift2 r Gord 0 aQ hr hodd
  obtain ⟨R₃, hLift3⟩ := lem_mixed_lift3 h3 r Gord 0 aQ aC hr hodd
  refine ⟨R₂, R₃, fun n f P hRk2 hRk3 hmem => ?_⟩
  obtain ⟨e, hcard⟩ := P.card_pow
  -- Step 1: Bucket fill to make the anchored group table symmetric.
  obtain ⟨π₀, hGsym0⟩ := bucket_fill_symmetric hr hodd hcard P.w P.wA hmem
  -- Step 2: Lift level-2 binary quadratics `Q` to symmetric tables.
  let Q₀ (l : Fin aQ) : BoolOp r := evalAnchoredParity (P.Q l) π₀
  let EQ (l : Fin aQ) : BoolOp r := classicalSymChange (Q₀ l)
  have hEQ_spec (l : Fin aQ) :
      HasDegLe 2 (EQ l) ∧ EQ l vZero = false ∧
      (∀ y, EQ l (vAdd y vOne) = EQ l y) ∧
      IsSymmetric (fun y => xor (Q₀ l y) (EQ l y)) := by
    apply classicalSymChange_spec (by decide) hodd
      (hasDegLe_evalAnchoredParity (P.Q_norm l) π₀)
      (evalAnchoredParity_vZero (P.Q_norm l) π₀)
    intro y₁ y₂ hwt
    have hcomp (y : Cube r) :
        xor (Q₀ l (vAdd y vOne)) (Q₀ l y) =
          P.compQ l (parityOp r y) (groupEval P.w P.wA (fun i => y (π₀ i)) (parityOp r y)) := by
      dsimp only [Q₀, evalAnchoredParity]
      rw [comp_vAdd_vOne, parityOp_complement hodd]
      exact P.compQ_eq l (fun i => y (π₀ i)) (parityOp r y)
    change xor (Q₀ l (vAdd y₁ vOne)) (Q₀ l y₁) = xor (Q₀ l (vAdd y₂ vOne)) (Q₀ l y₂)
    rw [hcomp y₁, hcomp y₂, hGsym0 y₁ y₂ hwt, isSymmetric_parityOp r y₁ y₂ hwt]
  have hRk2' : ∀ (lamR : Fin 0 → Bool) (lamQ : Fin aQ → Bool),
      ((∃ h, lamR h = true) ∨ (∃ l, lamQ l = true)) →
      ∀ rk < R₂, ¬ HasEssentialPRLe rk (fun xs =>
        xor (finsetXor Finset.univ (fun h => lamR h && (P.R h).ordBinForm xs))
            (finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs))) := by
    intro lamR lamQ hne rk hrk
    rcases hne with ⟨h, _⟩ | hneQ
    · exact h.elim0
    · have hzero : (fun xs =>
          xor (finsetXor (Finset.univ : Finset (Fin 0)) (fun h => lamR h && (P.R h).ordBinForm xs))
              (finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs))) =
          (fun xs => finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs)) := by
        funext xs; simp
      rw [hzero]
      exact hRk2 lamQ hneQ rk hrk
  obtain ⟨π₁, hG1, _, hQ1⟩ := hLift2 n P.G ⟨e, hcard⟩ P.card_le P.w P.wA P.R P.Q
    P.Q_norm hRk2' π₀ Fin.elim0 EQ (fun h => h.elim0)
    (fun l => ⟨(hEQ_spec l).1, (hEQ_spec l).2.1, (hEQ_spec l).2.2.1⟩)
  have hGsym1 (y₁ y₂ : Cube r) (hwt : wt y₁ = wt y₂) :
      groupEval P.w P.wA (fun i => y₁ (π₁ i)) (parityOp r y₁) =
      groupEval P.w P.wA (fun i => y₂ (π₁ i)) (parityOp r y₂) := by
    change (∑ i, if y₁ (π₁ i) then P.w i else 0) + _ = (∑ i, if y₂ (π₁ i) then P.w i else 0) + _
    rw [hG1 y₁, hG1 y₂]
    exact hGsym0 y₁ y₂ hwt
  have hQsym1 (l : Fin aQ) (y₁ y₂ : Cube r) (hwt : wt y₁ = wt y₂) :
      P.Q l (fun i => y₁ (π₁ i)) (parityOp r y₁) =
      P.Q l (fun i => y₂ (π₁ i)) (parityOp r y₂) := by
    rw [hQ1 l y₁, hQ1 l y₂]
    exact (hEQ_spec l).2.2.2 y₁ y₂ hwt
  -- Step 3: Lift level-3 cubics `C` to symmetric tables while fixing group and `Q`.
  let C₀ (c : Fin aC) : BoolOp r := evalAnchoredParity (P.C c) π₁
  let EC (c : Fin aC) : BoolOp r := classicalSymChange (C₀ c)
  have hEC_spec (c : Fin aC) :
      HasDegLe 3 (EC c) ∧ EC c vZero = false ∧
      (∀ y, EC c (vAdd y vOne) = EC c y) ∧
      IsSymmetric (fun y => xor (C₀ c y) (EC c y)) := by
    apply classicalSymChange_spec (by decide) hodd
      (hasDegLe_evalAnchoredParity (P.C_norm c) π₁)
      (evalAnchoredParity_vZero (P.C_norm c) π₁)
    intro y₁ y₂ hwt
    have hcomp (y : Cube r) :
        xor (C₀ c (vAdd y vOne)) (C₀ c y) =
          P.compC c (parityOp r y) (groupEval P.w P.wA (fun i => y (π₁ i)) (parityOp r y))
            (fun i => (P.R i).eval (fun j => y (π₁ j)) (parityOp r y))
            (fun l => P.Q l (fun j => y (π₁ j)) (parityOp r y)) := by
      dsimp only [C₀, evalAnchoredParity]
      rw [comp_vAdd_vOne, parityOp_complement hodd]
      exact P.compC_eq c (fun i => y (π₁ i)) (parityOp r y)
    change xor (C₀ c (vAdd y₁ vOne)) (C₀ c y₁) = xor (C₀ c (vAdd y₂ vOne)) (C₀ c y₂)
    rw [hcomp y₁, hcomp y₂]
    congr 1
    · exact isSymmetric_parityOp r y₁ y₂ hwt
    · exact hGsym1 y₁ y₂ hwt
    · funext i; exact i.elim0
    · funext l; exact hQsym1 l y₁ y₂ hwt
  obtain ⟨π₂, hG2, _, hQ2, hC2⟩ := hLift3 n P.G ⟨e, hcard⟩ P.card_le P.w P.wA P.R P.Q P.C
    P.Q_norm P.C_norm hRk3 π₁ EC
    (fun c => ⟨(hEC_spec c).1, (hEC_spec c).2.1, (hEC_spec c).2.2.1⟩)
  -- Step 4: Conclude `minor f π₂` is symmetric via `P.eval_eq` at `u = parityOp r y`.
  refine ⟨π₂, fun y₁ y₂ hwt => ?_⟩
  change f (fun i => y₁ (π₂ i)) = f (fun i => y₂ (π₂ i))
  rw [P.eval_eq (fun i => y₁ (π₂ i)) (parityOp r y₁),
      P.eval_eq (fun i => y₂ (π₂ i)) (parityOp r y₂)]
  have hGeq : groupEval P.w P.wA (fun i => y₁ (π₂ i)) (parityOp r y₁) =
      groupEval P.w P.wA (fun i => y₂ (π₂ i)) (parityOp r y₂) := by
    change (∑ i, if y₁ (π₂ i) then P.w i else 0) + _ = (∑ i, if y₂ (π₂ i) then P.w i else 0) + _
    rw [hG2 y₁, hG2 y₂]
    exact hGsym1 y₁ y₂ hwt
  have hReq : (fun i : Fin 0 => (P.R i).eval (fun j => y₁ (π₂ j)) (parityOp r y₁)) =
      (fun i : Fin 0 => (P.R i).eval (fun j => y₂ (π₂ j)) (parityOp r y₂)) :=
    funext (fun i => i.elim0)
  have hQeq : (fun l => P.Q l (fun j => y₁ (π₂ j)) (parityOp r y₁)) =
      (fun l => P.Q l (fun j => y₂ (π₂ j)) (parityOp r y₂)) := by
    funext l; rw [hQ2 l y₁, hQ2 l y₂]; exact hQsym1 l y₁ y₂ hwt
  have hCeq : (fun c => P.C c (fun j => y₁ (π₂ j)) (parityOp r y₁)) =
      (fun c => P.C c (fun j => y₂ (π₂ j)) (parityOp r y₂)) := by
    funext c; rw [hC2 c y₁, hC2 c y₂]; exact (hEC_spec c).2.2.2 y₁ y₂ hwt
  have hFeq : (fun q : Fin 0 => P.F q (fun j => y₁ (π₂ j)) (parityOp r y₁)) =
      (fun q : Fin 0 => P.F q (fun j => y₂ (π₂ j)) (parityOp r y₂)) :=
    funext (fun q => q.elim0)
  rw [hGeq, hReq, hQeq, hCeq, hFeq, isSymmetric_parityOp r y₁ y₂ hwt]

/-- **Symmetrization for Theorem 1.2(2)** (`r = 3`, arbitrary `aF, aC, aR, aQ`):
If a presentation `P` passes the level-2, level-3, and level-4 joint essential rank thresholds
and `∑ P.w ∈ freqSubgroup 3 P.w`, then `f` admits a symmetric ternary minor. -/
theorem symmetrize_deg5 (h3 : DisjointSubtensorARHyp 3) (h4 : DisjointSubtensorARHyp 4)
    (Gord aF aC aR aQ : ℕ) :
    ∃ R₂ R₃ R₄ : ℕ, ∀ (n : ℕ) (f : BoolOp n) (P : MixedPres n Gord aF aC aR aQ f),
      (∀ (lamR : Fin aR → Bool) (lamQ : Fin aQ → Bool),
        ((∃ h, lamR h = true) ∨ (∃ l, lamQ l = true)) →
        ∀ rk < R₂, ¬ HasEssentialPRLe rk (fun xs =>
          xor (finsetXor Finset.univ (fun h => lamR h && (P.R h).ordBinForm xs))
              (finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs)))) →
      (∀ (lamC : Fin aC → Bool), (∃ c, lamC c = true) →
        ∀ rk < R₃, ¬ HasEssentialPRLe rk (fun xs =>
          finsetXor Finset.univ (fun c => lamC c && polar 3 (ordSlice (P.C c)) xs))) →
      (∀ (lamF : Fin aF → Bool), (∃ q, lamF q = true) →
        ∀ rk < R₄, ¬ HasEssentialPRLe rk (fun xs =>
          finsetXor Finset.univ (fun q => lamF q && polar 4 (ordSlice (P.F q)) xs))) →
      (∑ i : Fin n, P.w i) ∈ freqSubgroup 3 P.w →
      ∃ π : Fin n → Fin 3, IsSymmetric (minor f π) := by
  obtain ⟨R₂, hLift2⟩ := lem_mixed_lift2 3 Gord aR aQ (by decide) (by decide)
  obtain ⟨R₃, hLift3⟩ := lem_mixed_lift3 h3 3 Gord aR aQ aC (by decide) (by decide)
  obtain ⟨R₄, hLift4⟩ := lem_mixed_lift4 h4 3 Gord aR aQ aC aF (by decide) (by decide)
  refine ⟨R₂, R₃, R₄, fun n f P hRk2 hRk3 hRk4 hmem => ?_⟩
  obtain ⟨e, hcard⟩ := P.card_pow
  -- Step 1: Bucket fill at `r = 3`.
  obtain ⟨π₀, hGsym0⟩ := bucket_fill_symmetric (by decide) (by decide) hcard P.w P.wA hmem
  -- Step 2: Lift level-2 mod-4 quadratics `R` (ternary averaging) and binary quadratics `Q`.
  let R₀ (h : Fin aR) : Cube 3 → ZMod 4 := fun y => (P.R h).eval (fun i => y (π₀ i)) (parityOp 3 y)
  let ER (h : Fin aR) : Cube 3 → ZMod 4 := ternaryAvgChange (R₀ h)
  have hER_spec (h : Fin aR) :
      IsValidMod4Change (ER h) ∧ IsSymmetricZ4 (fun y => R₀ h y + ER h y) := by
    apply ternaryAvgChange_spec (R₀ h)
    · have hz : (fun i : Fin n => (vZero : Cube 3) (π₀ i)) = vZero := rfl
      simp [R₀, parityOp_vZero, hz, mod4Quad_eval_vZero]
    · intro y₁ y₂ hwt
      have hcomp (y : Cube 3) :
          R₀ h (vAdd y vOne) - R₀ h y =
            P.compR h (parityOp 3 y) (groupEval P.w P.wA (fun i => y (π₀ i)) (parityOp 3 y)) := by
        dsimp only [R₀]
        rw [comp_vAdd_vOne, parityOp_complement (by decide)]
        exact P.compR_eq h (fun i => y (π₀ i)) (parityOp 3 y)
      change R₀ h (vAdd y₁ vOne) - R₀ h y₁ = R₀ h (vAdd y₂ vOne) - R₀ h y₂
      rw [hcomp y₁, hcomp y₂, hGsym0 y₁ y₂ hwt, isSymmetric_parityOp 3 y₁ y₂ hwt]
  let Q₀ (l : Fin aQ) : BoolOp 3 := evalAnchoredParity (P.Q l) π₀
  let EQ (l : Fin aQ) : BoolOp 3 := classicalSymChange (Q₀ l)
  have hEQ_spec (l : Fin aQ) :
      HasDegLe 2 (EQ l) ∧ EQ l vZero = false ∧
      (∀ y, EQ l (vAdd y vOne) = EQ l y) ∧
      IsSymmetric (fun y => xor (Q₀ l y) (EQ l y)) := by
    apply classicalSymChange_spec (by decide) (by decide)
      (hasDegLe_evalAnchoredParity (P.Q_norm l) π₀)
      (evalAnchoredParity_vZero (P.Q_norm l) π₀)
    intro y₁ y₂ hwt
    have hcomp (y : Cube 3) :
        xor (Q₀ l (vAdd y vOne)) (Q₀ l y) =
          P.compQ l (parityOp 3 y) (groupEval P.w P.wA (fun i => y (π₀ i)) (parityOp 3 y)) := by
      dsimp only [Q₀, evalAnchoredParity]
      rw [comp_vAdd_vOne, parityOp_complement (by decide)]
      exact P.compQ_eq l (fun i => y (π₀ i)) (parityOp 3 y)
    change xor (Q₀ l (vAdd y₁ vOne)) (Q₀ l y₁) = xor (Q₀ l (vAdd y₂ vOne)) (Q₀ l y₂)
    rw [hcomp y₁, hcomp y₂, hGsym0 y₁ y₂ hwt, isSymmetric_parityOp 3 y₁ y₂ hwt]
  obtain ⟨π₁, hG1, hR1, hQ1⟩ := hLift2 n P.G ⟨e, hcard⟩ P.card_le P.w P.wA P.R P.Q
    P.Q_norm hRk2 π₀ ER EQ
    (fun h => (hER_spec h).1)
    (fun l => ⟨(hEQ_spec l).1, (hEQ_spec l).2.1, (hEQ_spec l).2.2.1⟩)
  have hGsym1 (y₁ y₂ : Cube 3) (hwt : wt y₁ = wt y₂) :
      groupEval P.w P.wA (fun i => y₁ (π₁ i)) (parityOp 3 y₁) =
      groupEval P.w P.wA (fun i => y₂ (π₁ i)) (parityOp 3 y₂) := by
    change (∑ i, if y₁ (π₁ i) then P.w i else 0) + _ = (∑ i, if y₂ (π₁ i) then P.w i else 0) + _
    rw [hG1 y₁, hG1 y₂]; exact hGsym0 y₁ y₂ hwt
  have hRsym1 (h : Fin aR) (y₁ y₂ : Cube 3) (hwt : wt y₁ = wt y₂) :
      (P.R h).eval (fun i => y₁ (π₁ i)) (parityOp 3 y₁) =
      (P.R h).eval (fun i => y₂ (π₁ i)) (parityOp 3 y₂) := by
    rw [hR1 h y₁, hR1 h y₂]; exact (hER_spec h).2 y₁ y₂ hwt
  have hQsym1 (l : Fin aQ) (y₁ y₂ : Cube 3) (hwt : wt y₁ = wt y₂) :
      P.Q l (fun i => y₁ (π₁ i)) (parityOp 3 y₁) =
      P.Q l (fun i => y₂ (π₁ i)) (parityOp 3 y₂) := by
    rw [hQ1 l y₁, hQ1 l y₂]; exact (hEQ_spec l).2.2.2 y₁ y₂ hwt
  -- Step 3: Lift level-3 cubics `C`.
  let C₀ (c : Fin aC) : BoolOp 3 := evalAnchoredParity (P.C c) π₁
  let EC (c : Fin aC) : BoolOp 3 := classicalSymChange (C₀ c)
  have hEC_spec (c : Fin aC) :
      HasDegLe 3 (EC c) ∧ EC c vZero = false ∧
      (∀ y, EC c (vAdd y vOne) = EC c y) ∧
      IsSymmetric (fun y => xor (C₀ c y) (EC c y)) := by
    apply classicalSymChange_spec (by decide) (by decide)
      (hasDegLe_evalAnchoredParity (P.C_norm c) π₁)
      (evalAnchoredParity_vZero (P.C_norm c) π₁)
    intro y₁ y₂ hwt
    have hcomp (y : Cube 3) :
        xor (C₀ c (vAdd y vOne)) (C₀ c y) =
          P.compC c (parityOp 3 y) (groupEval P.w P.wA (fun i => y (π₁ i)) (parityOp 3 y))
            (fun h => (P.R h).eval (fun j => y (π₁ j)) (parityOp 3 y))
            (fun l => P.Q l (fun j => y (π₁ j)) (parityOp 3 y)) := by
      dsimp only [C₀, evalAnchoredParity]
      rw [comp_vAdd_vOne, parityOp_complement (by decide)]
      exact P.compC_eq c (fun i => y (π₁ i)) (parityOp 3 y)
    change xor (C₀ c (vAdd y₁ vOne)) (C₀ c y₁) = xor (C₀ c (vAdd y₂ vOne)) (C₀ c y₂)
    rw [hcomp y₁, hcomp y₂]
    congr 1
    · exact isSymmetric_parityOp 3 y₁ y₂ hwt
    · exact hGsym1 y₁ y₂ hwt
    · funext h; exact hRsym1 h y₁ y₂ hwt
    · funext l; exact hQsym1 l y₁ y₂ hwt
  obtain ⟨π₂, hG2, hR2, hQ2, hC2⟩ := hLift3 n P.G ⟨e, hcard⟩ P.card_le P.w P.wA P.R P.Q P.C
    P.Q_norm P.C_norm hRk3 π₁ EC
    (fun c => ⟨(hEC_spec c).1, (hEC_spec c).2.1, (hEC_spec c).2.2.1⟩)
  have hGsym2 (y₁ y₂ : Cube 3) (hwt : wt y₁ = wt y₂) :
      groupEval P.w P.wA (fun i => y₁ (π₂ i)) (parityOp 3 y₁) =
      groupEval P.w P.wA (fun i => y₂ (π₂ i)) (parityOp 3 y₂) := by
    change (∑ i, if y₁ (π₂ i) then P.w i else 0) + _ = (∑ i, if y₂ (π₂ i) then P.w i else 0) + _
    rw [hG2 y₁, hG2 y₂]; exact hGsym1 y₁ y₂ hwt
  have hRsym2 (h : Fin aR) (y₁ y₂ : Cube 3) (hwt : wt y₁ = wt y₂) :
      (P.R h).eval (fun i => y₁ (π₂ i)) (parityOp 3 y₁) =
      (P.R h).eval (fun i => y₂ (π₂ i)) (parityOp 3 y₂) := by
    rw [hR2 h y₁, hR2 h y₂]; exact hRsym1 h y₁ y₂ hwt
  have hQsym2 (l : Fin aQ) (y₁ y₂ : Cube 3) (hwt : wt y₁ = wt y₂) :
      P.Q l (fun i => y₁ (π₂ i)) (parityOp 3 y₁) =
      P.Q l (fun i => y₂ (π₂ i)) (parityOp 3 y₂) := by
    rw [hQ2 l y₁, hQ2 l y₂]; exact hQsym1 l y₁ y₂ hwt
  have hCsym2 (c : Fin aC) (y₁ y₂ : Cube 3) (hwt : wt y₁ = wt y₂) :
      P.C c (fun i => y₁ (π₂ i)) (parityOp 3 y₁) =
      P.C c (fun i => y₂ (π₂ i)) (parityOp 3 y₂) := by
    rw [hC2 c y₁, hC2 c y₂]; exact (hEC_spec c).2.2.2 y₁ y₂ hwt
  -- Step 4: Lift level-4 quartics `F`.
  let F₀ (q : Fin aF) : BoolOp 3 := evalAnchoredParity (P.F q) π₂
  let EF (q : Fin aF) : BoolOp 3 := classicalSymChange (F₀ q)
  have hEF_spec (q : Fin aF) :
      HasDegLe 4 (EF q) ∧ EF q vZero = false ∧
      (∀ y, EF q (vAdd y vOne) = EF q y) ∧
      IsSymmetric (fun y => xor (F₀ q y) (EF q y)) := by
    apply classicalSymChange_spec (by decide) (by decide)
      (hasDegLe_evalAnchoredParity (P.F_norm q) π₂)
      (evalAnchoredParity_vZero (P.F_norm q) π₂)
    intro y₁ y₂ hwt
    have hcomp (y : Cube 3) :
        xor (F₀ q (vAdd y vOne)) (F₀ q y) =
          P.compF q (parityOp 3 y) (groupEval P.w P.wA (fun i => y (π₂ i)) (parityOp 3 y))
            (fun h => (P.R h).eval (fun j => y (π₂ j)) (parityOp 3 y))
            (fun l => P.Q l (fun j => y (π₂ j)) (parityOp 3 y))
            (fun c => P.C c (fun j => y (π₂ j)) (parityOp 3 y)) := by
      dsimp only [F₀, evalAnchoredParity]
      rw [comp_vAdd_vOne, parityOp_complement (by decide)]
      exact P.compF_eq q (fun i => y (π₂ i)) (parityOp 3 y)
    change xor (F₀ q (vAdd y₁ vOne)) (F₀ q y₁) = xor (F₀ q (vAdd y₂ vOne)) (F₀ q y₂)
    rw [hcomp y₁, hcomp y₂]
    congr 1
    · exact isSymmetric_parityOp 3 y₁ y₂ hwt
    · exact hGsym2 y₁ y₂ hwt
    · funext h; exact hRsym2 h y₁ y₂ hwt
    · funext l; exact hQsym2 l y₁ y₂ hwt
    · funext c; exact hCsym2 c y₁ y₂ hwt
  obtain ⟨π₃, hG3, hR3, hQ3, hC3, hF3⟩ := hLift4 n P.G ⟨e, hcard⟩ P.card_le P.w P.wA P.R P.Q P.C P.F
    P.Q_norm P.C_norm P.F_norm hRk4 π₂ EF
    (fun q => ⟨(hEF_spec q).1, (hEF_spec q).2.1, (hEF_spec q).2.2.1⟩)
  -- Step 5: Conclude `minor f π₃` is symmetric via `P.eval_eq` at `u = parityOp 3 y`.
  refine ⟨π₃, fun y₁ y₂ hwt => ?_⟩
  change f (fun i => y₁ (π₃ i)) = f (fun i => y₂ (π₃ i))
  rw [P.eval_eq (fun i => y₁ (π₃ i)) (parityOp 3 y₁),
      P.eval_eq (fun i => y₂ (π₃ i)) (parityOp 3 y₂)]
  have hGeq : groupEval P.w P.wA (fun i => y₁ (π₃ i)) (parityOp 3 y₁) =
      groupEval P.w P.wA (fun i => y₂ (π₃ i)) (parityOp 3 y₂) := by
    change (∑ i, if y₁ (π₃ i) then P.w i else 0) + _ = (∑ i, if y₂ (π₃ i) then P.w i else 0) + _
    rw [hG3 y₁, hG3 y₂]; exact hGsym2 y₁ y₂ hwt
  have hReq : (fun h => (P.R h).eval (fun j => y₁ (π₃ j)) (parityOp 3 y₁)) =
      (fun h => (P.R h).eval (fun j => y₂ (π₃ j)) (parityOp 3 y₂)) := by
    funext h; rw [hR3 h y₁, hR3 h y₂]; exact hRsym2 h y₁ y₂ hwt
  have hQeq : (fun l => P.Q l (fun j => y₁ (π₃ j)) (parityOp 3 y₁)) =
      (fun l => P.Q l (fun j => y₂ (π₃ j)) (parityOp 3 y₂)) := by
    funext l; rw [hQ3 l y₁, hQ3 l y₂]; exact hQsym2 l y₁ y₂ hwt
  have hCeq : (fun c => P.C c (fun j => y₁ (π₃ j)) (parityOp 3 y₁)) =
      (fun c => P.C c (fun j => y₂ (π₃ j)) (parityOp 3 y₂)) := by
    funext c; rw [hC3 c y₁, hC3 c y₂]; exact hCsym2 c y₁ y₂ hwt
  have hFeq : (fun q => P.F q (fun j => y₁ (π₃ j)) (parityOp 3 y₁)) =
      (fun q => P.F q (fun j => y₂ (π₃ j)) (parityOp 3 y₂)) := by
    funext q; rw [hF3 q y₁, hF3 q y₂]; exact (hEF_spec q).2.2.2 y₁ y₂ hwt
  rw [hGeq, hReq, hQeq, hCeq, hFeq, isSymmetric_parityOp 3 y₁ y₂ hwt]

end PCSP45.MixedFactors
