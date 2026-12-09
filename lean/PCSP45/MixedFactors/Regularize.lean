module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.F2Core.Poly
public import PCSP45.F2Core.Ranks
public import PCSP45.F2Core.MixedLift
public import PCSP45.Quartic
public import PCSP45.MixedFactors.Presentation

@[expose] public section

/-!
# Section 6.4: Regularization and Pivot Elimination in Anchored Mixed Presentations

This module provides:
1. Modular `MixedPres` combinators (`extendGroup`, `addMod4Quad`, `addQuads`, `addCubics`,
   `dropQuartic`, `dropCubic`, `dropQuad`, `dropMod4Quad`).
2. `ZMod 4` / `ZMod 8` / `𝔽₂` bridge lemmas (`zmod4_bit0`, `zmod4_mul2_to_zmod8`,
   `zmod8_mul4_parity`, `polar_finsetXor`, `mod4Quad_bit0_spec`, `quad_split_linear_carry`).
3. The four pivot elimination theorems when a joint essential rank test fails:
   - `eliminate_quartic` (drops `aF + 1 → aF`, via Theorem 5.1 + eq. (4)),
   - `eliminate_cubic` (drops `aC + 1 → aC`, keeping `aF, aR` unchanged, via Lemma 3.1 + eq. (2)),
   - `eliminate_binQuad` (drops `aQ + 1 → aQ`, keeping `aF, aC, aR` unchanged, via Lemma 5.2 mod 2),
   - `eliminate_mod4Quad` (drops `aR + 1 → aR`, keeping `aF, aC` unchanged, via Lemma 5.2).
-/

namespace PCSP45.MixedFactors

open PCSP45.SpecGate PCSP45.Contracts PCSP45.F2Core
open scoped BigOperators

/-! ## 1. Elementary `Fin`, `finsetXor`, `ZMod 4`, and `ZMod 8` Bridges -/

/-- `finsetXor` over `Fin (k + 1)` splits into a pivot `p` and `p.succAbove`. -/
theorem finsetXor_univ_succAbove {k : ℕ} (f : Fin (k + 1) → Bool) (p : Fin (k + 1)) :
    finsetXor Finset.univ f =
      xor (f p) (finsetXor Finset.univ (fun j : Fin k => f (p.succAbove j))) := by
  have huniv : (Finset.univ : Finset (Fin (k + 1))) = insert p (Finset.univ.erase p) :=
    (Finset.insert_erase (Finset.mem_univ p)).symm
  conv_lhs => rw [huniv]
  rw [finsetXor_insert (Finset.notMem_erase p _)]
  congr 1
  unfold finsetXor
  congr 1; congr 1; congr 1
  symm
  refine Finset.card_bij (fun j _ => p.succAbove j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
    exact ⟨⟨p.succAbove_ne j, trivial⟩, hj⟩
  · intro a _ b _ hab
    exact Fin.succAbove_right_injective hab
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hi
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi.1
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩

/-- `Fin.insertNth` recovers `f` from `f p` and `f ∘ p.succAbove`. -/
theorem insertNth_succAbove_eq {k : ℕ} {α : Type*} (p : Fin (k + 1)) (v : α)
    (f : Fin (k + 1) → α) (hv : v = f p) :
    p.insertNth v (fun j => f (p.succAbove j)) = f := by
  funext i
  refine p.succAboveCases ?_ ?_ i
  · simp [hv]
  · intro j; simp

/-- Bit 0 of an element of `ZMod 4` (ring homomorphism `ZMod 4 → 𝔽₂`). -/
def zmod4Bit0 (z : ZMod 4) : Bool := decide (z.val % 2 = 1)

@[simp] theorem zmod4Bit0_zero : zmod4Bit0 0 = false := by decide

theorem zmod4Bit0_add (a b : ZMod 4) : zmod4Bit0 (a + b) = xor (zmod4Bit0 a) (zmod4Bit0 b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem zmod4Bit0_mul (a b : ZMod 4) : zmod4Bit0 (a * b) = (zmod4Bit0 a && zmod4Bit0 b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem zmod4Bit0_two : zmod4Bit0 2 = false := by decide

theorem zmod4Bit0_ite_two (b : Bool) : zmod4Bit0 (if b then (2 : ZMod 4) else 0) = false := by
  cases b <;> decide

theorem zmod4Bit0_sum {α : Type*} (S : Finset α) (g : α → ZMod 4) :
    zmod4Bit0 (∑ i ∈ S, g i) = finsetXor S (fun i => zmod4Bit0 (g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zmod4Bit0_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, zmod4Bit0_add, finsetXor_insert ha, ih]

/-- Canonical doubling map `ZMod 4 →+ ZMod 8`, sending `z ↦ 2 * z.val`. -/
def zmod4Mul2 (z : ZMod 4) : ZMod 8 := 2 * (z.val : ZMod 8)

@[simp] theorem zmod4Mul2_zero : zmod4Mul2 0 = 0 := by decide

theorem zmod4Mul2_add (a b : ZMod 4) : zmod4Mul2 (a + b) = zmod4Mul2 a + zmod4Mul2 b := by
  fin_cases a <;> fin_cases b <;> decide

theorem zmod4Mul2_of_zmod8 (a : ZMod 8) : zmod4Mul2 (a.val : ZMod 4) = 2 * a := by
  fin_cases a <;> decide

theorem zmod4Mul2_sum {α : Type*} (S : Finset α) (g : α → ZMod 4) :
    zmod4Mul2 (∑ i ∈ S, g i) = ∑ i ∈ S, zmod4Mul2 (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zmod4Mul2_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, zmod4Mul2_add, Finset.sum_insert ha, ih]

theorem zmod8_mul4_eq_ite (a : ZMod 8) :
    4 * a = if decide (a.val % 2 = 1) then (4 : ZMod 8) else 0 := by
  fin_cases a <;> decide

theorem zmod8_mul4_sum {α : Type*} (S : Finset α) (g : α → ZMod 8) :
    4 * (∑ i ∈ S, g i) =
      if finsetXor S (fun i => decide ((g i).val % 2 = 1)) then (4 : ZMod 8) else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, mul_add, zmod8_mul4_eq_ite (g a), ih, finsetXor_insert ha]
    cases decide ((g a).val % 2 = 1) <;>
      cases finsetXor S (fun i => decide ((g i).val % 2 = 1)) <;> decide

/-- Convert a binary covector `v : Cube n` to `ZMod 2` weights for `groupEval`. -/
def dotToZ2 {n : ℕ} (v : Cube n) : Fin n → ZMod 2 := fun i => if v i then 1 else 0

theorem groupEval_dotToZ2 {n : ℕ} (v x : Cube n) (u : Bool) :
    decide (groupEval (dotToZ2 v) (0 : ZMod 2) x u = 1) = dotF2 v x := by
  have haux (S : Finset (Fin n)) (p : Fin n → Bool) :
      (∑ i ∈ S, if p i then (1 : ZMod 2) else 0) = if finsetXor S p then 1 else 0 := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, finsetXor_insert ha, ih]
      cases p a <;> cases finsetXor S p <;> decide
  have hite (i : Fin n) : (if x i then dotToZ2 v i else 0) =
      if (v i && x i) then (1 : ZMod 2) else 0 := by
    by_cases hx : x i = true <;> by_cases hv : v i = true <;> simp [dotToZ2, hx, hv]
  unfold groupEval dotF2
  have hanc : (if u then (0 : ZMod 2) else 0) = 0 := by cases u <;> rfl
  rw [hanc, add_zero]
  simp_rw [hite]
  rw [haux Finset.univ (fun i => v i && x i)]
  cases finsetXor Finset.univ (fun i => v i && x i) <;> decide

/-- Convert a binary mask `u : Cube n` to `ZMod 8` weights for `cyclicLinMod8`. -/
def maskToZ8 {n : ℕ} (u : Cube n) : Fin n → ZMod 8 := fun i => if u i then 1 else 0

theorem groupEval_maskToZ8 {n : ℕ} (u x : Cube n) (b : Bool) :
    groupEval (maskToZ8 u) (0 : ZMod 8) x b = cyclicLinMod8 u x := by
  unfold groupEval cyclicLinMod8
  have hanc : (if b then (0 : ZMod 8) else 0) = 0 := by cases b <;> rfl
  rw [hanc, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hu : u i = true <;> by_cases hx : x i = true <;> simp [maskToZ8, hu, hx]

/-! ## 2. Polar, `carryBinForm`, and Quadratic Split Lemmas -/

theorem polar_const_false {n : ℕ} (s : ℕ) (xs : Fin s → Cube n) :
    polar s (fun _ => false) xs = false := by
  have hiter : ∀ (t : ℕ) (hs : Fin t → Cube n) (x : Cube n),
      iterDiff t hs (fun _ => false) x = false := by
    intro t
    induction t with
    | zero => intro _ _; rfl
    | succ t ih =>
      intro hs x
      simp [iterDiff, rawDiff, ih]
  exact hiter s xs vZero

theorem polar_finsetXor {α : Type*} {n : ℕ} (s : ℕ) (S : Finset α)
    (g : α → BoolOp n) (xs : Fin s → Cube n) :
    polar s (fun x => finsetXor S (fun a => g a x)) xs =
      finsetXor S (fun a => polar s (g a) xs) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa [finsetXor] using polar_const_false s xs
  | insert a S ha ih =>
    have heq : (fun x => finsetXor (insert a S) (fun b => g b x)) =
        fun x => xor (g a x) (finsetXor S (fun b => g b x)) := by
      funext x; exact finsetXor_insert ha _
    rw [heq, polar_add, ih, finsetXor_insert ha]

theorem polar_const_and {n : ℕ} (s : ℕ) (b : Bool) (f : BoolOp n) (xs : Fin s → Cube n) :
    polar s (fun x => b && f x) xs = (b && polar s f xs) := by
  cases b
  · simpa using polar_const_false s xs
  · simp

theorem carryBinForm_isMultilinear {n : ℕ} (c : Fin n → Fin n → ZMod 4) :
    IsMultilinearForm (carryBinForm c) := by
  intro ν xs u v
  unfold carryBinForm
  rw [← finsetXor_xor]
  apply finsetXor_congr rfl
  intro p _
  fin_cases ν
  · simp only [Fin.zero_eta, Fin.isValue, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), vAdd]
    cases decide (p.1 ≠ p.2) <;>
      cases decide ((if p.1 < p.2 then c p.1 p.2 else c p.2 p.1).val % 2 = 1) <;>
      cases u p.1 <;> cases v p.1 <;> cases xs 1 p.2 <;> rfl
  · simp only [Fin.mk_one, Fin.isValue, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), vAdd]
    cases decide (p.1 ≠ p.2) <;>
      cases decide ((if p.1 < p.2 then c p.1 p.2 else c p.2 p.1).val % 2 = 1) <;>
      cases xs 0 p.1 <;> cases u p.2 <;> cases v p.2 <;> rfl

theorem carryBinForm_stdBasis {n : ℕ} (c : Fin n → Fin n → ZMod 4) (i j : Fin n) :
    carryBinForm c (fun ν => if ν = 0 then stdBasis i else stdBasis j) =
      (decide (i ≠ j) && zmod4Bit0 (if i < j then c i j else c j i)) := by
  unfold carryBinForm zmod4Bit0
  have hcongr : finsetXor (Finset.univ : Finset (Fin n × Fin n))
      (fun p => decide (p.1 ≠ p.2) &&
        decide ((if p.1 < p.2 then c p.1 p.2 else c p.2 p.1).val % 2 = 1) &&
        stdBasis i p.1 && stdBasis j p.2) =
      finsetXor Finset.univ (fun p : Fin n × Fin n => if p = (i, j) then
        (decide (p.1 ≠ p.2) &&
         decide ((if p.1 < p.2 then c p.1 p.2 else c p.2 p.1).val % 2 = 1)) else false) := by
    apply finsetXor_congr rfl
    intro p _
    by_cases hp : p = (i, j)
    · subst hp; simp [stdBasis]
    · have hfalse : (stdBasis i p.1 && stdBasis j p.2) = false := by
        simp only [stdBasis, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_contra h
        push Not at h
        exact hp (Prod.ext h.1 h.2)
      rw [Bool.and_assoc]
      have : (decide (p.1 ≠ p.2) &&
        decide ((if p.1 < p.2 then c p.1 p.2 else c p.2 p.1).val % 2 = 1) &&
        (stdBasis i p.1 && stdBasis j p.2)) = false := by
        rw [hfalse, Bool.and_false]
      simpa [hp, Bool.and_assoc] using this
  have h1 : (fun p : Fin n × Fin n => decide (p.1 ≠ p.2) &&
      decide ((if p.1 < p.2 then c p.1 p.2 else c p.2 p.1).val % 2 = 1) &&
      (if (0 : Fin 2) = 0 then stdBasis i else stdBasis j) p.1 &&
      (if (1 : Fin 2) = 0 then stdBasis i else stdBasis j) p.2) =
      (fun p => decide (p.1 ≠ p.2) &&
        decide ((if p.1 < p.2 then c p.1 p.2 else c p.2 p.1).val % 2 = 1) &&
        stdBasis i p.1 && stdBasis j p.2) := rfl
  change finsetXor Finset.univ (fun p : Fin n × Fin n => decide (p.1 ≠ p.2) &&
      decide ((if p.1 < p.2 then c p.1 p.2 else c p.2 p.1).val % 2 = 1) &&
      (if (0 : Fin 2) = 0 then stdBasis i else stdBasis j) p.1 &&
      (if (1 : Fin 2) = 0 then stdBasis i else stdBasis j) p.2) = _
  rw [h1, hcongr, finsetXor_ite_eq]
  simp

/-- Binary reduction `R(x, u) mod 2` of a `Mod4Quad n`. -/
def mod4QuadBit0 {n : ℕ} (R : Mod4Quad n) : AnchoredOp n :=
  fun x u => zmod4Bit0 (R.eval x u)

theorem mod4QuadBit0_isNormAnchoredDegLe {n : ℕ} (R : Mod4Quad n) :
    IsNormAnchoredDegLe 2 (mod4QuadBit0 R) := by
  refine ⟨?_, ?_⟩
  · simp [mod4QuadBit0, Mod4Quad.eval, vZero]
  · have hexp : (fun z : Cube (n + 1) => mod4QuadBit0 R (fun i => z i.succ) (z 0)) =
        fun z =>
          xor (xor (xor
            (zmod4Bit0 R.linAnchor && z 0)
            (finsetXor Finset.univ (fun i : Fin n => zmod4Bit0 (R.linOrd i) && z i.succ)))
            (finsetXor Finset.univ (fun i : Fin n => zmod4Bit0 (R.crossAnchor i) && z 0 && z i.succ)))
            (finsetXor Finset.univ (fun p : Fin n × Fin n =>
              decide (p.1 < p.2) && zmod4Bit0 (R.quadOrd p.1 p.2) && z p.1.succ && z p.2.succ)) := by
      funext z
      unfold mod4QuadBit0 Mod4Quad.eval
      rw [← Fintype.sum_prod_type' (f := fun i j =>
        if i < j ∧ z i.succ = true ∧ z j.succ = true then R.quadOrd i j else 0)]
      simp only [zmod4Bit0_add, zmod4Bit0_sum]
      congr 1
      · congr 1
        · congr 1
          · by_cases hz0 : z 0 = true <;> simp [hz0]
          · apply finsetXor_congr rfl; intro i _; by_cases hz : z i.succ = true <;> simp [hz]
        · split_ifs with hz0
          · simp only [hz0, Bool.and_true]
            rw [zmod4Bit0_sum]
            apply finsetXor_congr rfl; intro i _; by_cases hz : z i.succ = true <;> simp [hz]
          · simp only [Bool.eq_false_iff.mpr hz0, Bool.and_false, Bool.false_and]
            symm; exact finsetXor_false _
      · apply finsetXor_congr rfl
        intro p _
        by_cases hlt : p.1 < p.2 <;> by_cases h1 : z p.1.succ = true <;> by_cases h2 : z p.2.succ = true <;>
          simp [hlt, h1, h2]
    rw [hexp]
    apply degree_add
    · apply degree_add
      · apply degree_add
        · exact degree_mono (degree_mul (degree_const (d := 0) _) (degree_coord 0)) (by decide)
        · apply degree_finsetXor; intro i _
          exact degree_mono (degree_mul (degree_const (d := 0) _) (degree_coord i.succ)) (by decide)
      · apply degree_finsetXor; intro i _
        have h1 : HasDegLe 1 (fun z : Cube (n + 1) => zmod4Bit0 (R.crossAnchor i) && z 0) :=
          degree_mono (degree_mul (degree_const (d := 0) _) (degree_coord 0)) (by decide)
        exact degree_mul h1 (degree_coord i.succ)
    · apply degree_finsetXor; intro p _
      have h1 : HasDegLe 1 (fun z : Cube (n + 1) =>
          (decide (p.1 < p.2) && zmod4Bit0 (R.quadOrd p.1 p.2)) && z p.1.succ) :=
        degree_mono (degree_mul (degree_const (d := 0) _) (degree_coord p.1.succ)) (by decide)
      exact degree_mul h1 (degree_coord p.2.succ)

theorem polar2_ordSlice_mod4QuadBit0 {n : ℕ} (R : Mod4Quad n) :
    polar 2 (ordSlice (mod4QuadBit0 R)) = R.ordBinForm := by
  have hdeg : HasDegLe 2 (ordSlice (mod4QuadBit0 R)) :=
    degree_fixed_anchor (mod4QuadBit0_isNormAnchoredDegLe R) false
  have hml1 : IsMultilinearForm (polar 2 (ordSlice (mod4QuadBit0 R))) :=
    polar_isMultilinear 2 _ hdeg
  have hml2 : IsMultilinearForm R.ordBinForm := carryBinForm_isMultilinear R.quadOrd
  refine multilinear_expand_basis hml1 hml2 (fun idx => ?_)
  let i := idx 0
  let j := idx 1
  have hidx : (fun ν : Fin 2 => stdBasis (idx ν)) = (fun ν => if ν = 0 then stdBasis i else stdBasis j) := by
    funext ν; fin_cases ν <;> rfl
  rw [hidx]
  change polar 2 (ordSlice (mod4QuadBit0 R)) (fun ν => if ν = 0 then stdBasis i else stdBasis j) =
    carryBinForm R.quadOrd (fun ν => if ν = 0 then stdBasis i else stdBasis j)
  rw [carryBinForm_stdBasis]
  by_cases hij : i = j
  · rw [hij]
    have halt := polar_isAlternating 2 (ordSlice (mod4QuadBit0 R)) (by decide)
      (fun ν => if ν = 0 then stdBasis j else stdBasis j) 0 1 (by decide) rfl
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and]
    exact halt
  · simp only [hij, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    -- Evaluate `polar 2` directly on `(stdBasis i, stdBasis j)`.
    have hpol : polar 2 (ordSlice (mod4QuadBit0 R)) (fun ν => if ν = 0 then stdBasis i else stdBasis j) =
        xor (xor (mod4QuadBit0 R (vAdd (stdBasis j) (stdBasis i)) false)
                 (mod4QuadBit0 R (stdBasis j) false))
            (xor (mod4QuadBit0 R (stdBasis i) false)
                 (mod4QuadBit0 R vZero false)) := by
      dsimp only [polar, iterDiff, rawDiff, ordSlice]
      simp only [zero_vAdd, Fin.isValue, ↓reduceIte,
        show ¬ (Fin.succ (0 : Fin 1) = (0 : Fin 2)) by decide]
      rw [vAdd_comm (stdBasis i) (stdBasis j)]
      cases mod4QuadBit0 R (vAdd (stdBasis j) (stdBasis i)) false <;>
        cases mod4QuadBit0 R (stdBasis j) false <;>
        cases mod4QuadBit0 R (stdBasis i) false <;>
        cases mod4QuadBit0 R vZero false <;> rfl
    rw [hpol]
    have hzero : R.eval vZero false = 0 := by simp [Mod4Quad.eval, vZero]
    have hsingle (a : Fin n) : R.eval (stdBasis a) false = R.linOrd a := by
      unfold Mod4Quad.eval
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
      have hlin : (∑ k : Fin n, if stdBasis a k then R.linOrd k else 0) = R.linOrd a := by
        rw [Finset.sum_eq_single a]
        · simp [stdBasis]
        · intro k _ hk; simp [stdBasis, hk]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hquad : (∑ k : Fin n, ∑ l : Fin n,
          if k < l ∧ stdBasis a k = true ∧ stdBasis a l = true then R.quadOrd k l else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        apply Finset.sum_eq_zero; intro l _
        by_cases hk : k = a
        · by_cases hl : l = a
          · simp [hk, hl]
          · simp [stdBasis, hl]
        · simp [stdBasis, hk]
      rw [hlin, hquad, add_zero]
    have hpair : R.eval (vAdd (stdBasis j) (stdBasis i)) false =
        R.linOrd i + R.linOrd j + (if i < j then R.quadOrd i j else R.quadOrd j i) := by
      unfold Mod4Quad.eval
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
      have hbit (k : Fin n) : (vAdd (stdBasis j) (stdBasis i) k = true) ↔ (k = i ∨ k = j) := by
        simp only [vAdd, stdBasis]
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exact absurd (hki.symm.trans hkj) hij
        · simp [hki, hij]
        · simp [hkj, Ne.symm hij]
        · simp [hki, hkj]
      have hlin : (∑ k : Fin n, if vAdd (stdBasis j) (stdBasis i) k then R.linOrd k else 0) =
          R.linOrd i + R.linOrd j := by
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun k : Fin n => vAdd (stdBasis j) (stdBasis i) k = true) =
            {i, j} := by
          ext k; simp [hbit]
        rw [hfilt, Finset.sum_pair hij]
      have hquad : (∑ k : Fin n, ∑ l : Fin n,
          if k < l ∧ vAdd (stdBasis j) (stdBasis i) k = true ∧ vAdd (stdBasis j) (stdBasis i) l = true
          then R.quadOrd k l else 0) = if i < j then R.quadOrd i j else R.quadOrd j i := by
        rcases lt_trichotomy i j with hlt | heq | hgt
        · simp only [hlt, ↓reduceIte]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp [hlt, hbit]
            · intro l _ hl
              have : ¬ (i < l ∧ (l = i ∨ l = j)) := by rintro ⟨h1, rfl | h2⟩; exact h1.ne rfl; exact hl h2
              simp [hbit, this]
            · intro h; exact absurd (Finset.mem_univ j) h
          · intro k _ hk
            apply Finset.sum_eq_zero; intro l _
            by_cases hkj : k = j
            · subst hkj
              have : ¬ (j < l ∧ (l = i ∨ l = j)) := by
                rintro ⟨h1, rfl | rfl⟩; exact not_lt_of_gt hlt h1; exact h1.ne rfl
              simp [hbit, this]
            · simp [hbit, hk, hkj]
          · intro h; exact absurd (Finset.mem_univ i) h
        · exact absurd heq hij
        · simp only [hgt.not_gt, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single i]
            · simp [hgt, hbit]
            · intro l _ hl
              have : ¬ (j < l ∧ (l = i ∨ l = j)) := by rintro ⟨h1, h2 | rfl⟩; exact hl h2; exact h1.ne rfl
              simp [hbit, this]
            · intro h; exact absurd (Finset.mem_univ i) h
          · intro k _ hk
            apply Finset.sum_eq_zero; intro l _
            by_cases hki : k = i
            · subst hki
              have : ¬ (i < l ∧ (l = i ∨ l = j)) := by
                rintro ⟨h1, rfl | rfl⟩; exact h1.ne rfl; exact not_lt_of_gt hgt h1
              simp [hbit, this]
            · simp [hbit, hk, hki]
          · intro h; exact absurd (Finset.mem_univ j) h
      rw [hlin, hquad]
    unfold mod4QuadBit0
    rw [hzero, hsingle i, hsingle j, hpair, zmod4Bit0_zero, zmod4Bit0_add, zmod4Bit0_add]
    cases zmod4Bit0 (R.linOrd i) <;> cases zmod4Bit0 (R.linOrd j) <;>
      cases zmod4Bit0 (if i < j then R.quadOrd i j else R.quadOrd j i) <;> rfl

/-- Split any normalized degree-`≤ 2` Boolean polynomial `H` into `dotF2 v x ⊕ zmod4Bit0 (carryQuadSum c x)`
with `carryBinForm c = polar 2 H`. -/
theorem quad_split_linear_carry {n : ℕ} {H : BoolOp n} (hH : HasDegLe 2 H) (h0 : H vZero = false) :
    ∃ (v : Cube n) (c : Fin n → Fin n → ZMod 4),
      carryBinForm c = polar 2 H ∧
      ∀ x : Cube n, H x = xor (dotF2 v x) (zmod4Bit0 (carryQuadSum c x)) := by
  let c : Fin n → Fin n → ZMod 4 :=
    fun i j => if polar 2 H (fun ν => if ν = 0 then stdBasis i else stdBasis j) then 1 else 0
  have hcarry_eq : carryBinForm c = polar 2 H := by
    refine multilinear_expand_basis (carryBinForm_isMultilinear c) (polar_isMultilinear 2 H hH)
      (fun idx => ?_)
    let i := idx 0
    let j := idx 1
    have hidx : (fun ν : Fin 2 => stdBasis (idx ν)) =
        (fun ν => if ν = 0 then stdBasis i else stdBasis j) := by
      funext ν; fin_cases ν <;> rfl
    rw [hidx, carryBinForm_stdBasis]
    by_cases hij : i = j
    · rw [hij]
      have halt := polar_isAlternating 2 H (by decide)
        (fun ν => if ν = 0 then stdBasis j else stdBasis j) 0 1 (by decide) rfl
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and]
      exact halt.symm
    · simp only [hij, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
      by_cases hlt : i < j
      · simp only [hlt, ↓reduceIte, c]
        cases polar 2 H (fun ν => if ν = 0 then stdBasis i else stdBasis j) <;> decide
      · simp only [hlt, ↓reduceIte, c]
        have hsym := polar_isSymmetric 2 H (Equiv.swap (0 : Fin 2) 1)
          (fun ν => if ν = 0 then stdBasis i else stdBasis j)
        have hswap : (fun ν : Fin 2 => if Equiv.swap (0 : Fin 2) 1 ν = 0 then stdBasis i else stdBasis j) =
            (fun ν => if ν = 0 then stdBasis j else stdBasis i) := by
          funext ν; fin_cases ν <;> rfl
        rw [hswap] at hsym
        rw [hsym]
        cases polar 2 H (fun ν => if ν = 0 then stdBasis i else stdBasis j) <;> decide
  let Rc : Mod4Quad n := ⟨0, fun _ => 0, fun _ => 0, c⟩
  let Hq : BoolOp n := ordSlice (mod4QuadBit0 Rc)
  have hHq_eq (x : Cube n) : Hq x = zmod4Bit0 (carryQuadSum c x) := by
    simp [Hq, ordSlice, mod4QuadBit0, Rc, Mod4Quad.eval, carryQuadSum]
  have hHq_deg : HasDegLe 2 Hq := degree_fixed_anchor (mod4QuadBit0_isNormAnchoredDegLe Rc) false
  have hHq_zero : Hq vZero = false := by simp [hHq_eq, carryQuadSum, vZero]
  have hHq_pol : polar 2 Hq = polar 2 H :=
    (polar2_ordSlice_mod4QuadBit0 Rc).trans hcarry_eq
  let Hlin : BoolOp n := fun x => xor (H x) (Hq x)
  have hHlin_deg : HasDegLe 1 Hlin := by
    refine hasDegLe_of_polar_zero (s := 2) (by decide) (degree_add hH hHq_deg) (fun xs => ?_)
    rw [polar_add, hHq_pol]
    simp
  have hHlin_zero : Hlin vZero = false := by simp [Hlin, h0, hHq_zero]
  have hHlin_lin := degLe_one_isLinear hHlin_deg hHlin_zero
  refine ⟨fun i => Hlin (stdBasis i), c, hcarry_eq, fun x => ?_⟩
  have hdot : dotF2 (fun i => Hlin (stdBasis i)) x = Hlin x := linear_coordinates Hlin hHlin_lin x
  rw [hdot, ← hHq_eq x]
  dsimp only [Hlin]
  cases H x <;> cases Hq x <;> rfl

/-! ## 3. Modular `MixedPres` Combinators -/

/-- Enlarge the ambient `2`-group `P.G` to `P.G × G_ext`, leaving all nonlinear slots unchanged. -/
def MixedPres.extendGroup {n Gord aF aC aR aQ : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord aF aC aR aQ f)
    (G_ext : Type) [AddCommGroup G_ext] [Fintype G_ext]
    {e_ext E : ℕ} (hcard : Fintype.card G_ext = 2 ^ e_ext) (hle : Fintype.card G_ext ≤ E)
    (w_ext : Fin n → G_ext) (wA_ext : G_ext) :
    MixedPres n (Gord * E) aF aC aR aQ f where
  G := P.G × G_ext
  instGrp := inferInstance
  instFin := inferInstance
  card_pow := by
    obtain ⟨e, he⟩ := P.card_pow
    exact ⟨e + e_ext, by rw [Fintype.card_prod, he, hcard, pow_add]⟩
  card_le := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul P.card_le hle
  w := fun i => (P.w i, w_ext i)
  wA := (P.wA, wA_ext)
  R := P.R
  Q := P.Q
  C := P.C
  F := P.F
  Q_norm := P.Q_norm
  C_norm := P.C_norm
  F_norm := P.F_norm
  compR := fun h u g => P.compR h u g.1
  compQ := fun l u g => P.compQ l u g.1
  compC := fun c u g r q => P.compC c u g.1 r q
  compF := fun q u g r qv cv => P.compF q u g.1 r qv cv
  compR_eq := fun h x u => by
    have h1 : (groupEval (fun i => (P.w i, w_ext i)) (P.wA, wA_ext) x u).1 =
        groupEval P.w P.wA x u := by
      unfold groupEval
      rw [Prod.fst_add, Prod.fst_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
      · cases u <;> rfl
    simpa [h1] using P.compR_eq h x u
  compQ_eq := fun l x u => by
    have h1 : (groupEval (fun i => (P.w i, w_ext i)) (P.wA, wA_ext) x u).1 =
        groupEval P.w P.wA x u := by
      unfold groupEval
      rw [Prod.fst_add, Prod.fst_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
      · cases u <;> rfl
    simpa [h1] using P.compQ_eq l x u
  compC_eq := fun c x u => by
    have h1 : (groupEval (fun i => (P.w i, w_ext i)) (P.wA, wA_ext) x u).1 =
        groupEval P.w P.wA x u := by
      unfold groupEval
      rw [Prod.fst_add, Prod.fst_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
      · cases u <;> rfl
    simpa [h1] using P.compC_eq c x u
  compF_eq := fun q x u => by
    have h1 : (groupEval (fun i => (P.w i, w_ext i)) (P.wA, wA_ext) x u).1 =
        groupEval P.w P.wA x u := by
      unfold groupEval
      rw [Prod.fst_add, Prod.fst_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
      · cases u <;> rfl
    simpa [h1] using P.compF_eq q x u
  dec := fun u g r q c fv => P.dec u g.1 r q c fv
  eval_eq := fun x u => by
    have h1 : (groupEval (fun i => (P.w i, w_ext i)) (P.wA, wA_ext) x u).1 =
        groupEval P.w P.wA x u := by
      unfold groupEval
      rw [Prod.fst_add, Prod.fst_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
      · cases u <;> rfl
    simpa [h1] using P.eval_eq x u

theorem groupEval_extendGroup_fst {n Gord aF aC aR aQ : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord aF aC aR aQ f)
    (G_ext : Type) [AddCommGroup G_ext] [Fintype G_ext]
    {e_ext E : ℕ} (hcard : Fintype.card G_ext = 2 ^ e_ext) (hle : Fintype.card G_ext ≤ E)
    (w_ext : Fin n → G_ext) (wA_ext : G_ext) (x : Cube n) (u : Bool) :
    (groupEval (P.extendGroup G_ext hcard hle w_ext wA_ext).w
      (P.extendGroup G_ext hcard hle w_ext wA_ext).wA x u).1 = groupEval P.w P.wA x u := by
  unfold MixedPres.extendGroup groupEval
  rw [Prod.fst_add, Prod.fst_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
  · cases u <;> rfl

theorem groupEval_extendGroup_snd {n Gord aF aC aR aQ : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord aF aC aR aQ f)
    (G_ext : Type) [AddCommGroup G_ext] [Fintype G_ext]
    {e_ext E : ℕ} (hcard : Fintype.card G_ext = 2 ^ e_ext) (hle : Fintype.card G_ext ≤ E)
    (w_ext : Fin n → G_ext) (wA_ext : G_ext) (x : Cube n) (u : Bool) :
    (groupEval (P.extendGroup G_ext hcard hle w_ext wA_ext).w
      (P.extendGroup G_ext hcard hle w_ext wA_ext).wA x u).2 = groupEval w_ext wA_ext x u := by
  unfold MixedPres.extendGroup groupEval
  rw [Prod.snd_add, Prod.snd_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
  · cases u <;> rfl

/-- Adjoin one new `Mod4Quad n` slot `R_new` together with its `ZMod 4` complement linear reading. -/
def MixedPres.addMod4Quad {n Gord aF aC aR aQ : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord aF aC aR aQ f) (R_new : Mod4Quad n) :
    MixedPres n (Gord * 4) aF aC (aR + 1) aQ f :=
  let P1 := P.extendGroup (ZMod 4) (e_ext := 2) (E := 4) (by decide) (by decide)
    (mod4CompLinOrd R_new) (mod4CompLinAnchor R_new)
  { G := P1.G
    instGrp := P1.instGrp
    instFin := P1.instFin
    card_pow := P1.card_pow
    card_le := P1.card_le
    w := P1.w
    wA := P1.wA
    R := Fin.append P1.R (fun _ : Fin 1 => R_new)
    Q := P1.Q
    C := P1.C
    F := P1.F
    Q_norm := P1.Q_norm
    C_norm := P1.C_norm
    F_norm := P1.F_norm
    compR := Fin.addCases P1.compR (fun _ _ g => R_new.eval vOne true - g.2)
    compQ := P1.compQ
    compC := fun c u g r q => P1.compC c u g (fun i => r (Fin.castAdd 1 i)) q
    compF := fun q u g r qv cv => P1.compF q u g (fun i => r (Fin.castAdd 1 i)) qv cv
    compR_eq := fun h x u => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) h
      · simpa only [Fin.append_left, Fin.addCases_left] using P1.compR_eq i x u
      · simp only [Fin.append_right, Fin.addCases_right]
        rw [groupEval_extendGroup_snd]
        exact mod4Quad_eval_complement_sub R_new x u
    compQ_eq := P1.compQ_eq
    compC_eq := fun c x u => by
      simpa only [Fin.append_left] using P1.compC_eq c x u
    compF_eq := fun q x u => by
      simpa only [Fin.append_left] using P1.compF_eq q x u
    dec := fun u g r q c fv => P1.dec u g (fun i => r (Fin.castAdd 1 i)) q c fv
    eval_eq := fun x u => by
      simpa only [Fin.append_left] using P1.eval_eq x u }

/-- Adjoin `k` new anchored binary quadratics `Qs : Fin k → AnchoredOp n` together with their
`ZMod 2` complement linear readings. -/
noncomputable def MixedPres.addQuads {n Gord aF aC aR aQ k : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord aF aC aR aQ f)
    (Qs : Fin k → AnchoredOp n) (hQs : ∀ j, IsNormAnchoredDegLe 2 (Qs j)) :
    MixedPres n (Gord * 2 ^ k) aF aC aR (aQ + k) f :=
  let wQ : Fin k → Fin n → ZMod 2 := fun j => (anchoredQuad_comp_linear (hQs j)).choose
  let wAQ : Fin k → ZMod 2 := fun j => (anchoredQuad_comp_linear (hQs j)).choose_spec.choose
  let cQ : Fin k → Bool := fun j => (anchoredQuad_comp_linear (hQs j)).choose_spec.choose_spec.choose
  have hQ_comp (j : Fin k) : ∀ x u,
      xor (Qs j (vAdd x vOne) (!u)) (Qs j x u) =
        xor (decide (groupEval (wQ j) (wAQ j) x u = 1)) (cQ j) :=
    (anchoredQuad_comp_linear (hQs j)).choose_spec.choose_spec.choose_spec
  let P1 := P.extendGroup (Fin k → ZMod 2) (e_ext := k) (E := 2 ^ k)
    (by simp [Fintype.card_pi]) (by simp [Fintype.card_pi])
    (fun i j => wQ j i) wAQ
  { G := P1.G
    instGrp := P1.instGrp
    instFin := P1.instFin
    card_pow := P1.card_pow
    card_le := P1.card_le
    w := P1.w
    wA := P1.wA
    R := P1.R
    Q := Fin.append P1.Q Qs
    C := P1.C
    F := P1.F
    Q_norm := fun l => Fin.addCases (fun i => by simpa only [Fin.append_left] using P1.Q_norm i)
      (fun j => by simpa only [Fin.append_right] using hQs j) l
    C_norm := P1.C_norm
    F_norm := P1.F_norm
    compR := P1.compR
    compQ := Fin.addCases P1.compQ (fun j _ g => xor (decide (g.2 j = 1)) (cQ j))
    compC := fun c u g r q => P1.compC c u g r (fun l => q (Fin.castAdd k l))
    compF := fun q u g r qv cv => P1.compF q u g r (fun l => qv (Fin.castAdd k l)) cv
    compR_eq := P1.compR_eq
    compQ_eq := fun l x u => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) l
      · simpa only [Fin.append_left, Fin.addCases_left] using P1.compQ_eq i x u
      · simp only [Fin.append_right, Fin.addCases_right]
        rw [groupEval_extendGroup_snd]
        have hproj : groupEval (fun i j => wQ j i) wAQ x u j = groupEval (wQ j) (wAQ j) x u := by
          unfold groupEval
          rw [Pi.add_apply, Finset.sum_apply]
          congr 1
          · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
          · cases u <;> rfl
        rw [hproj]
        exact hQ_comp j x u
    compC_eq := fun c x u => by
      simpa only [Fin.append_left] using P1.compC_eq c x u
    compF_eq := fun q x u => by
      simpa only [Fin.append_left] using P1.compF_eq q x u
    dec := fun u g r q c fv => P1.dec u g r (fun l => q (Fin.castAdd k l)) c fv
    eval_eq := fun x u => by
      simpa only [Fin.append_left] using P1.eval_eq x u }

/-- Adjoin `k` new anchored binary cubics `Cs : Fin k → AnchoredOp n` together with their
normalized complement derivatives as `k` new quadratics (and their `ZMod 2` linear readings). -/
noncomputable def MixedPres.addCubics {n Gord aF aC aR aQ k : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord aF aC aR aQ f)
    (Cs : Fin k → AnchoredOp n) (hCs : ∀ j, IsNormAnchoredDegLe 3 (Cs j)) :
    MixedPres n (Gord * 2 ^ k) aF (aC + k) aR (aQ + k) f :=
  let Qs : Fin k → AnchoredOp n := fun j => anchoredNormCompDeriv (Cs j)
  have hQs : ∀ j, IsNormAnchoredDegLe 2 (Qs j) :=
    fun j => isNormAnchoredDegLe_anchoredNormCompDeriv (hCs j)
  let P1 := P.addQuads Qs hQs
  { G := P1.G
    instGrp := P1.instGrp
    instFin := P1.instFin
    card_pow := P1.card_pow
    card_le := P1.card_le
    w := P1.w
    wA := P1.wA
    R := P1.R
    Q := P1.Q
    C := Fin.append P1.C Cs
    F := P1.F
    Q_norm := P1.Q_norm
    C_norm := fun c => Fin.addCases (fun i => by simpa only [Fin.append_left] using P1.C_norm i)
      (fun j => by simpa only [Fin.append_right] using hCs j) c
    F_norm := P1.F_norm
    compR := P1.compR
    compQ := P1.compQ
    compC := Fin.addCases P1.compC (fun j _ _ _ qvals => xor (qvals (Fin.natAdd aQ j)) (Cs j vOne true))
    compF := fun q u g r qv cv => P1.compF q u g r qv (fun c => cv (Fin.castAdd k c))
    compR_eq := P1.compR_eq
    compQ_eq := P1.compQ_eq
    compC_eq := fun c x u => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) c
      · simpa only [Fin.append_left, Fin.addCases_left] using P1.compC_eq i x u
      · simp only [Fin.append_right, Fin.addCases_right]
        change xor (Cs j (vAdd x vOne) (!u)) (Cs j x u) =
          xor (Fin.append P.Q Qs (Fin.natAdd aQ j) x u) (Cs j vOne true)
        simp only [Fin.append_right, Qs, anchoredNormCompDeriv]
        cases Cs j (vAdd x vOne) (!u) <;> cases Cs j x u <;> cases Cs j vOne true <;> rfl
    compF_eq := fun q x u => by
      simpa only [Fin.append_left] using P1.compF_eq q x u
    dec := fun u g r q c fv => P1.dec u g r q (fun i => c (Fin.castAdd k i)) fv
    eval_eq := fun x u => by
      simpa only [Fin.append_left] using P1.eval_eq x u }

/-- Drop a redundant quartic slot `q₀` once expressed in terms of the remaining quartics and lower slots. -/
def MixedPres.dropQuartic {n Gord aF aC aR aQ : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord (aF + 1) aC aR aQ f) (q₀ : Fin (aF + 1))
    (recon : Bool → P.G → (Fin aR → ZMod 4) → (Fin aQ → Bool) → (Fin aC → Bool) → (Fin aF → Bool) → Bool)
    (hrecon : ∀ x u,
      P.F q₀ x u = recon u (groupEval P.w P.wA x u) (fun i => (P.R i).eval x u)
        (fun l => P.Q l x u) (fun c => P.C c x u) (fun q => P.F (q₀.succAbove q) x u)) :
    MixedPres n Gord aF aC aR aQ f where
  G := P.G
  instGrp := P.instGrp
  instFin := P.instFin
  card_pow := P.card_pow
  card_le := P.card_le
  w := P.w
  wA := P.wA
  R := P.R
  Q := P.Q
  C := P.C
  F := fun q => P.F (q₀.succAbove q)
  Q_norm := P.Q_norm
  C_norm := P.C_norm
  F_norm := fun q => P.F_norm (q₀.succAbove q)
  compR := P.compR
  compQ := P.compQ
  compC := P.compC
  compF := fun q => P.compF (q₀.succAbove q)
  compR_eq := P.compR_eq
  compQ_eq := P.compQ_eq
  compC_eq := P.compC_eq
  compF_eq := fun q => P.compF_eq (q₀.succAbove q)
  dec := fun u g r qv cv fv => P.dec u g r qv cv (q₀.insertNth (recon u g r qv cv fv) fv)
  eval_eq := fun x u => by
    have hF : q₀.insertNth (recon u (groupEval P.w P.wA x u) (fun i => (P.R i).eval x u)
        (fun l => P.Q l x u) (fun c => P.C c x u) (fun q => P.F (q₀.succAbove q) x u))
        (fun q => P.F (q₀.succAbove q) x u) = (fun q => P.F q x u) :=
      insertNth_succAbove_eq q₀ _ (fun q => P.F q x u) (hrecon x u).symm
    rw [hF]
    exact P.eval_eq x u

/-- Drop a redundant cubic slot `c₀` once expressed in terms of the remaining cubics and lower slots. -/
def MixedPres.dropCubic {n Gord aF aC aR aQ : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord aF (aC + 1) aR aQ f) (c₀ : Fin (aC + 1))
    (recon : Bool → P.G → (Fin aR → ZMod 4) → (Fin aQ → Bool) → (Fin aC → Bool) → Bool)
    (hrecon : ∀ x u,
      P.C c₀ x u = recon u (groupEval P.w P.wA x u) (fun i => (P.R i).eval x u)
        (fun l => P.Q l x u) (fun c => P.C (c₀.succAbove c) x u)) :
    MixedPres n Gord aF aC aR aQ f where
  G := P.G
  instGrp := P.instGrp
  instFin := P.instFin
  card_pow := P.card_pow
  card_le := P.card_le
  w := P.w
  wA := P.wA
  R := P.R
  Q := P.Q
  C := fun c => P.C (c₀.succAbove c)
  F := P.F
  Q_norm := P.Q_norm
  C_norm := fun c => P.C_norm (c₀.succAbove c)
  F_norm := P.F_norm
  compR := P.compR
  compQ := P.compQ
  compC := fun c => P.compC (c₀.succAbove c)
  compF := fun q u g r qv cv => P.compF q u g r qv (c₀.insertNth (recon u g r qv cv) cv)
  compR_eq := P.compR_eq
  compQ_eq := P.compQ_eq
  compC_eq := fun c => P.compC_eq (c₀.succAbove c)
  compF_eq := fun q x u => by
    have hC : c₀.insertNth (recon u (groupEval P.w P.wA x u) (fun i => (P.R i).eval x u)
        (fun l => P.Q l x u) (fun c => P.C (c₀.succAbove c) x u))
        (fun c => P.C (c₀.succAbove c) x u) = (fun c => P.C c x u) :=
      insertNth_succAbove_eq c₀ _ (fun c => P.C c x u) (hrecon x u).symm
    rw [hC]
    exact P.compF_eq q x u
  dec := fun u g r qv cv fv => P.dec u g r qv (c₀.insertNth (recon u g r qv cv) cv) fv
  eval_eq := fun x u => by
    have hC : c₀.insertNth (recon u (groupEval P.w P.wA x u) (fun i => (P.R i).eval x u)
        (fun l => P.Q l x u) (fun c => P.C (c₀.succAbove c) x u))
        (fun c => P.C (c₀.succAbove c) x u) = (fun c => P.C c x u) :=
      insertNth_succAbove_eq c₀ _ (fun c => P.C c x u) (hrecon x u).symm
    rw [hC]
    exact P.eval_eq x u

/-- Drop a redundant binary quadratic slot `l₀` once expressed in terms of the remaining quadratics
and lower slots. -/
def MixedPres.dropQuad {n Gord aF aC aR aQ : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord aF aC aR (aQ + 1) f) (l₀ : Fin (aQ + 1))
    (recon : Bool → P.G → (Fin aR → ZMod 4) → (Fin aQ → Bool) → Bool)
    (hrecon : ∀ x u,
      P.Q l₀ x u = recon u (groupEval P.w P.wA x u) (fun i => (P.R i).eval x u)
        (fun l => P.Q (l₀.succAbove l) x u)) :
    MixedPres n Gord aF aC aR aQ f where
  G := P.G
  instGrp := P.instGrp
  instFin := P.instFin
  card_pow := P.card_pow
  card_le := P.card_le
  w := P.w
  wA := P.wA
  R := P.R
  Q := fun l => P.Q (l₀.succAbove l)
  C := P.C
  F := P.F
  Q_norm := fun l => P.Q_norm (l₀.succAbove l)
  C_norm := P.C_norm
  F_norm := P.F_norm
  compR := P.compR
  compQ := fun l => P.compQ (l₀.succAbove l)
  compC := fun c u g r qv => P.compC c u g r (l₀.insertNth (recon u g r qv) qv)
  compF := fun q u g r qv cv => P.compF q u g r (l₀.insertNth (recon u g r qv) qv) cv
  compR_eq := P.compR_eq
  compQ_eq := fun l => P.compQ_eq (l₀.succAbove l)
  compC_eq := fun c x u => by
    have hQ : l₀.insertNth (recon u (groupEval P.w P.wA x u) (fun i => (P.R i).eval x u)
        (fun l => P.Q (l₀.succAbove l) x u))
        (fun l => P.Q (l₀.succAbove l) x u) = (fun l => P.Q l x u) :=
      insertNth_succAbove_eq l₀ _ (fun l => P.Q l x u) (hrecon x u).symm
    rw [hQ]
    exact P.compC_eq c x u
  compF_eq := fun q x u => by
    have hQ : l₀.insertNth (recon u (groupEval P.w P.wA x u) (fun i => (P.R i).eval x u)
        (fun l => P.Q (l₀.succAbove l) x u))
        (fun l => P.Q (l₀.succAbove l) x u) = (fun l => P.Q l x u) :=
      insertNth_succAbove_eq l₀ _ (fun l => P.Q l x u) (hrecon x u).symm
    rw [hQ]
    exact P.compF_eq q x u
  dec := fun u g r qv cv fv => P.dec u g r (l₀.insertNth (recon u g r qv) qv) cv fv
  eval_eq := fun x u => by
    have hQ : l₀.insertNth (recon u (groupEval P.w P.wA x u) (fun i => (P.R i).eval x u)
        (fun l => P.Q (l₀.succAbove l) x u))
        (fun l => P.Q (l₀.succAbove l) x u) = (fun l => P.Q l x u) :=
      insertNth_succAbove_eq l₀ _ (fun l => P.Q l x u) (hrecon x u).symm
    rw [hQ]
    exact P.eval_eq x u

/-- Drop a redundant mod-4 quadratic slot `h₀` once expressed in terms of the remaining mod-4
quadratics, binary quadratics, and group readings. -/
def MixedPres.dropMod4Quad {n Gord aF aC aR aQ : ℕ} {f : BoolOp n}
    (P : MixedPres n Gord aF aC (aR + 1) aQ f) (h₀ : Fin (aR + 1))
    (recon : Bool → P.G → (Fin aR → ZMod 4) → (Fin aQ → Bool) → ZMod 4)
    (hrecon : ∀ x u,
      (P.R h₀).eval x u = recon u (groupEval P.w P.wA x u)
        (fun h => (P.R (h₀.succAbove h)).eval x u) (fun l => P.Q l x u)) :
    MixedPres n Gord aF aC aR aQ f where
  G := P.G
  instGrp := P.instGrp
  instFin := P.instFin
  card_pow := P.card_pow
  card_le := P.card_le
  w := P.w
  wA := P.wA
  R := fun h => P.R (h₀.succAbove h)
  Q := P.Q
  C := P.C
  F := P.F
  Q_norm := P.Q_norm
  C_norm := P.C_norm
  F_norm := P.F_norm
  compR := fun h => P.compR (h₀.succAbove h)
  compQ := P.compQ
  compC := fun c u g rv qv => P.compC c u g (h₀.insertNth (recon u g rv qv) rv) qv
  compF := fun q u g rv qv cv => P.compF q u g (h₀.insertNth (recon u g rv qv) rv) qv cv
  compR_eq := fun h => P.compR_eq (h₀.succAbove h)
  compQ_eq := P.compQ_eq
  compC_eq := fun c x u => by
    have hR : h₀.insertNth (recon u (groupEval P.w P.wA x u)
        (fun h => (P.R (h₀.succAbove h)).eval x u) (fun l => P.Q l x u))
        (fun h => (P.R (h₀.succAbove h)).eval x u) = (fun h => (P.R h).eval x u) :=
      insertNth_succAbove_eq h₀ _ (fun h => (P.R h).eval x u) (hrecon x u).symm
    rw [hR]
    exact P.compC_eq c x u
  compF_eq := fun q x u => by
    have hR : h₀.insertNth (recon u (groupEval P.w P.wA x u)
        (fun h => (P.R (h₀.succAbove h)).eval x u) (fun l => P.Q l x u))
        (fun h => (P.R (h₀.succAbove h)).eval x u) = (fun h => (P.R h).eval x u) :=
      insertNth_succAbove_eq h₀ _ (fun h => (P.R h).eval x u) (hrecon x u).symm
    rw [hR]
    exact P.compF_eq q x u
  dec := fun u g rv qv cv fv => P.dec u g (h₀.insertNth (recon u g rv qv) rv) qv cv fv
  eval_eq := fun x u => by
    have hR : h₀.insertNth (recon u (groupEval P.w P.wA x u)
        (fun h => (P.R (h₀.succAbove h)).eval x u) (fun l => P.Q l x u))
        (fun h => (P.R (h₀.succAbove h)).eval x u) = (fun h => (P.R h).eval x u) :=
      insertNth_succAbove_eq h₀ _ (fun h => (P.R h).eval x u) (hrecon x u).symm
    rw [hR]
    exact P.eval_eq x u

/-! ## 4. The Four Pivot Elimination Theorems -/

/-- **Elimination 1 (Quartic Pivot)**:
When a nonzero combination of ordinary quartics has essential partition rank `< R₄`,
eliminate one quartic (`aF + 1 → aF`), increasing only strictly lower counts by uniform
bounds depending only on `R₄`. -/
theorem eliminate_quartic (Gord aF aC aR aQ R₄ : ℕ) :
    ∃ Gord' aC' aR' aQ' : ℕ,
      ∀ (n : ℕ) (f : BoolOp n) (P : MixedPres n Gord (aF + 1) aC aR aQ f)
        (lam : Fin (aF + 1) → Bool) (q₀ : Fin (aF + 1)),
        lam q₀ = true →
        ∀ rk < R₄,
          HasEssentialPRLe rk (fun xs =>
            finsetXor Finset.univ (fun q => lam q && polar 4 (ordSlice (P.F q)) xs)) →
          Nonempty (MixedPres n Gord' aF aC' aR' aQ' f) := by
  obtain ⟨b, hb⟩ := Quartic.th_quartic_structure.2.2.1 R₄
  refine ⟨Gord * 8 * 4 * 2 ^ (3 + 2 * b), aC + (3 + 2 * b), aR + 1, aQ + (3 + 2 * b), ?_⟩
  intro n f P lam q₀ hlam0 rk hrk hepr
  -- Combine the indicated quartics and split off the anchor part.
  let Fcomb : AnchoredOp n := fun x u => finsetXor Finset.univ (fun q => lam q && P.F q x u)
  have hFcomb_norm : IsNormAnchoredDegLe 4 Fcomb := by
    refine ⟨?_, ?_⟩
    · simp only [Fcomb]
      have h0 : (fun q : Fin (aF + 1) => lam q && P.F q vZero false) = fun _ => false := by
        funext q; simp [(P.F_norm q).1]
      rw [h0]
      exact finsetXor_false _
    · apply degree_finsetXor
      intro q _
      cases lam q
      · simpa using (degree_const (m := n + 1) (d := 4) false)
      · simpa using (P.F_norm q).2
  let H : BoolOp n := ordSlice Fcomb
  let Fcomb₁ : BoolOp n := fun x => xor (Fcomb x true) (Fcomb x false)
  have hH_deg : HasDegLe 4 H := degree_fixed_anchor hFcomb_norm false
  have hF1_deg : HasDegLe 3 Fcomb₁ := degree_anchor_difference hFcomb_norm
  have hH_pol : polar 4 H = fun xs => finsetXor Finset.univ (fun q => lam q && polar 4 (ordSlice (P.F q)) xs) := by
    funext xs
    change polar 4 (fun x => finsetXor Finset.univ (fun q => lam q && P.F q x false)) xs = _
    rw [polar_finsetXor 4 Finset.univ (fun q x => lam q && P.F q x false)]
    apply finsetXor_congr rfl
    intro q _
    exact polar_const_and 4 (lam q) (ordSlice (P.F q)) xs
  have hH_epr : HasEssentialPRLe R₄ (polar 4 H) := by
    rw [hH_pol]
    exact essentialPR_mono (by decide) (Nat.le_of_lt hrk) hepr
  -- Apply Theorem 5.1 (`th:quartic`) to the ordinary quartic `H`.
  obtain ⟨C₀, m, A, Gf, Pf, dG, dP, hC₀_deg, hGP_deg, hH_eq⟩ := hb n H hH_deg hH_epr
  -- Apply eq. (4) (`mod8_weight_expansion`) to `e_4(Ax)`.
  let c1 (i : Fin n) : ZMod 8 := ∑ r : Fin m, if A r i = true then (1 : ZMod 8) else 0
  let c2 (i j : Fin n) : ZMod 8 := ∑ r : Fin m, if A r i = true ∧ A r j = true then (1 : ZMod 8) else 0
  let c3 (i j h : Fin n) : ZMod 8 :=
    ∑ r : Fin m, if A r i = true ∧ A r j = true ∧ A r h = true then (1 : ZMod 8) else 0
  have hmod8 := Quartic.mod8_weight_expansion m n A
  let Rnew : Mod4Quad n := ⟨0, fun _ => 0, fun _ => 0, fun i j => ((c2 i j).val : ZMod 4)⟩
  let Ctri : BoolOp n := fun x =>
    finsetXor Finset.univ (fun t : Fin n × Fin n × Fin n =>
      decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ (c3 t.1 t.2.1 t.2.2).val % 2 = 1) &&
        x t.1 && x t.2.1 && x t.2.2)
  have hCtri_deg : HasDegLe 3 Ctri := by
    apply degree_finsetXor
    intro t _
    have h1 : HasDegLe 1 (fun x : Cube n =>
        decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ (c3 t.1 t.2.1 t.2.2).val % 2 = 1) && x t.1) :=
      degree_mono (degree_mul (degree_const (d := 0) _) (degree_coord t.1)) (by decide)
    have h2 : HasDegLe 2 (fun x : Cube n =>
        (decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ (c3 t.1 t.2.1 t.2.2).val % 2 = 1) && x t.1) && x t.2.1) :=
      degree_mul h1 (degree_coord t.2.1)
    exact degree_mul h2 (degree_coord t.2.2)
  have he4_eq (x : Cube n) (u : Bool) :
      elemSym 4 (fun r => dotF2 (A r) x) =
        decide ((groupEval c1 (0 : ZMod 8) x u - zmod4Mul2 (Rnew.eval x u) +
          (if Ctri x then (4 : ZMod 8) else 0)).val / 4 % 2 = 1) := by
    have hspec := hmod8 x
    rw [hspec.2]
    congr 1; congr 1; congr 1
    rw [hspec.1]
    have hL : groupEval c1 (0 : ZMod 8) x u = ∑ i : Fin n, if x i then c1 i else 0 := by
      unfold groupEval; cases u <;> simp
    have hR : zmod4Mul2 (Rnew.eval x u) =
        2 * (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ x i = true ∧ x j = true then c2 i j else 0) := by
      have hreval : Rnew.eval x u = ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ x i = true ∧ x j = true then ((c2 i j).val : ZMod 4) else 0 := by
        simp [Rnew, Mod4Quad.eval]
      rw [hreval, zmod4Mul2_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [zmod4Mul2_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      split_ifs with hij
      · exact zmod4Mul2_of_zmod8 (c2 i j)
      · simp
    have hT : (if Ctri x then (4 : ZMod 8) else 0) =
        4 * (∑ i : Fin n, ∑ j : Fin n, ∑ h : Fin n,
          if i < j ∧ j < h ∧ x i = true ∧ x j = true ∧ x h = true then c3 i j h else 0) := by
      have hsum3 : (∑ i : Fin n, ∑ j : Fin n, ∑ h : Fin n,
          if i < j ∧ j < h ∧ x i = true ∧ x j = true ∧ x h = true then c3 i j h else 0) =
          ∑ t : Fin n × Fin n × Fin n,
            if t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ x t.1 = true ∧ x t.2.1 = true ∧ x t.2.2 = true
            then c3 t.1 t.2.1 t.2.2 else 0 := by
        symm
        simp only [Fintype.sum_prod_type]
      rw [hsum3, zmod8_mul4_sum]
      congr 1; congr 1
      dsimp only [Ctri]
      apply finsetXor_congr rfl
      intro t _
      by_cases h1 : t.1 < t.2.1 <;> by_cases h2 : t.2.1 < t.2.2 <;>
        by_cases hx1 : x t.1 = true <;> by_cases hx2 : x t.2.1 = true <;> by_cases hx3 : x t.2.2 = true <;>
        simp [h1, h2, hx1, hx2, hx3]
    rw [hL, hR, hT]
  -- Pack the `3 + 2 * b` new anchored cubics:
  -- index 0: Fcomb₁, index 1: C₀, index 2: Ctri, 3..3+b-1: Gf, 3+b..3+2b-1: Pf.
  let newCubics : Fin (3 + 2 * b) → AnchoredOp n := fun idx =>
    if h0 : idx.val = 0 then liftNormOrd Fcomb₁
    else if h1 : idx.val = 1 then liftNormOrd C₀
    else if h2 : idx.val = 2 then liftNormOrd Ctri
    else if h3 : idx.val < 3 + b then liftNormOrd (Gf ⟨idx.val - 3, by omega⟩)
    else liftNormOrd (Pf ⟨idx.val - (3 + b), by omega⟩)
  have hnewCubics_norm (idx : Fin (3 + 2 * b)) : IsNormAnchoredDegLe 3 (newCubics idx) := by
    dsimp only [newCubics]
    split_ifs with h0 h1 h2 h3
    · exact isNormAnchoredDegLe_liftNormOrd hF1_deg
    · exact isNormAnchoredDegLe_liftNormOrd hC₀_deg
    · exact isNormAnchoredDegLe_liftNormOrd hCtri_deg
    · have hspec := hGP_deg ⟨idx.val - 3, by omega⟩
      exact isNormAnchoredDegLe_liftNormOrd (degree_mono hspec.2.2.2.1 (by omega))
    · have hspec := hGP_deg ⟨idx.val - (3 + b), by omega⟩
      exact isNormAnchoredDegLe_liftNormOrd (degree_mono hspec.2.2.2.2 (by omega))
  -- Chain `extendGroup (ZMod 8)` → `addMod4Quad Rnew` → `addCubics newCubics` → `dropQuartic q₀`.
  let P1 := P.extendGroup (ZMod 8) (e_ext := 3) (E := 8) (by decide) (by decide) c1 0
  let P2 := P1.addMod4Quad Rnew
  let P3 := P2.addCubics newCubics hnewCubics_norm
  let idx0 : Fin (3 + 2 * b) := ⟨0, by omega⟩
  let idx1 : Fin (3 + 2 * b) := ⟨1, by omega⟩
  let idx2 : Fin (3 + 2 * b) := ⟨2, by omega⟩
  let idxG (ν : Fin b) : Fin (3 + 2 * b) := ⟨3 + ν.val, by omega⟩
  let idxP (ν : Fin b) : Fin (3 + 2 * b) := ⟨3 + b + ν.val, by omega⟩
  let recon : Bool → P3.G → (Fin (aR + 1) → ZMod 4) → (Fin (aQ + (3 + 2 * b)) → Bool) →
      (Fin (aC + (3 + 2 * b)) → Bool) → (Fin aF → Bool) → Bool :=
    fun u g rv _ cv fv =>
      let l1 : ZMod 8 := g.1.1.2
      let rnew : ZMod 4 := rv (Fin.natAdd aR 0)
      let f1val : Bool := xor (cv (Fin.natAdd aC idx0)) (Fcomb₁ vZero)
      let c0val : Bool := xor (cv (Fin.natAdd aC idx1)) (C₀ vZero)
      let ctrival : Bool := xor (cv (Fin.natAdd aC idx2)) (Ctri vZero)
      let e4val : Bool := decide ((l1 - zmod4Mul2 rnew + (if ctrival then (4 : ZMod 8) else 0)).val / 4 % 2 = 1)
      let prodval : Bool := finsetXor Finset.univ (fun ν : Fin b =>
        xor (cv (Fin.natAdd aC (idxG ν))) (Gf ν vZero) &&
        xor (cv (Fin.natAdd aC (idxP ν))) (Pf ν vZero))
      let hval : Bool := xor (xor c0val e4val) prodval
      let fcombval : Bool := xor hval (u && f1val)
      xor fcombval (finsetXor Finset.univ (fun q : Fin aF => lam (q₀.succAbove q) && fv q))
  refine ⟨P3.dropQuartic q₀ recon (fun x u => ?_)⟩
  have hl1 : (groupEval P3.w P3.wA x u).1.1.2 = groupEval c1 (0 : ZMod 8) x u := by
    have h3 : (groupEval P3.w P3.wA x u).1 = groupEval P2.w P2.wA x u :=
      groupEval_extendGroup_fst P2 (Fin (3 + 2 * b) → ZMod 2) (e_ext := 3 + 2 * b)
        (E := 2 ^ (3 + 2 * b)) (by simp [Fintype.card_pi]) (by simp [Fintype.card_pi]) _ _ x u
    have h2 : (groupEval P2.w P2.wA x u).1 = groupEval P1.w P1.wA x u :=
      groupEval_extendGroup_fst P1 (ZMod 4) (e_ext := 2) (E := 4) (by decide) (by decide) _ _ x u
    have h1 : (groupEval P1.w P1.wA x u).2 = groupEval c1 (0 : ZMod 8) x u :=
      groupEval_extendGroup_snd P _ _ _ _ _ x u
    rw [h3, h2, h1]
  have hrnew : (P3.R (Fin.natAdd aR 0)).eval x u = Rnew.eval x u := by
    change (Fin.append P.R (fun _ : Fin 1 => Rnew) (Fin.natAdd aR 0)).eval x u = Rnew.eval x u
    simp
  have hcv (idx : Fin (3 + 2 * b)) : P3.C (Fin.natAdd aC idx) x u = newCubics idx x u := by
    change Fin.append P.C newCubics (Fin.natAdd aC idx) x u = newCubics idx x u
    simp
  have hf1 : xor (P3.C (Fin.natAdd aC idx0) x u) (Fcomb₁ vZero) = Fcomb₁ x := by
    rw [hcv idx0]; simp [newCubics, idx0, liftNormOrd]
  have hc0 : xor (P3.C (Fin.natAdd aC idx1) x u) (C₀ vZero) = C₀ x := by
    rw [hcv idx1]; simp [newCubics, idx1, liftNormOrd]
  have hctri : xor (P3.C (Fin.natAdd aC idx2) x u) (Ctri vZero) = Ctri x := by
    rw [hcv idx2]; simp [newCubics, idx2, liftNormOrd]
  have hgf (ν : Fin b) : xor (P3.C (Fin.natAdd aC (idxG ν)) x u) (Gf ν vZero) = Gf ν x := by
    rw [hcv (idxG ν)]
    have h1 : (idxG ν).val ≠ 0 := by dsimp [idxG]; omega
    have h2 : (idxG ν).val ≠ 1 := by dsimp [idxG]; omega
    have h3 : (idxG ν).val ≠ 2 := by dsimp [idxG]; omega
    have h4 : (idxG ν).val < 3 + b := by dsimp [idxG]; omega
    have hsub : (⟨(idxG ν).val - 3, by omega⟩ : Fin b) = ν := Fin.ext (by dsimp [idxG]; omega)
    simp only [newCubics, h1, h2, h3, h4, ↓reduceDIte, hsub, liftNormOrd]
    cases Gf ν x <;> cases Gf ν vZero <;> rfl
  have hpf (ν : Fin b) : xor (P3.C (Fin.natAdd aC (idxP ν)) x u) (Pf ν vZero) = Pf ν x := by
    rw [hcv (idxP ν)]
    have h1 : (idxP ν).val ≠ 0 := by dsimp [idxP]; omega
    have h2 : (idxP ν).val ≠ 1 := by dsimp [idxP]; omega
    have h3 : (idxP ν).val ≠ 2 := by dsimp [idxP]; omega
    have h4 : ¬ (idxP ν).val < 3 + b := by dsimp [idxP]; omega
    have hsub : (⟨(idxP ν).val - (3 + b), by omega⟩ : Fin b) = ν := Fin.ext (by dsimp [idxP]; omega)
    simp only [newCubics, h1, h2, h3, h4, ↓reduceDIte, hsub, liftNormOrd]
    cases Pf ν x <;> cases Pf ν vZero <;> rfl
  have hFcomb_split : Fcomb x u = xor (H x) (u && Fcomb₁ x) := by
    dsimp only [H, ordSlice, Fcomb₁]
    cases u <;> cases Fcomb x true <;> cases Fcomb x false <;> rfl
  have hpivot : P.F q₀ x u =
      xor (Fcomb x u) (finsetXor Finset.univ (fun q : Fin aF => lam (q₀.succAbove q) && P.F (q₀.succAbove q) x u)) := by
    have hsplit := finsetXor_univ_succAbove (fun q => lam q && P.F q x u) q₀
    change Fcomb x u = xor (lam q₀ && P.F q₀ x u) _ at hsplit
    rw [hlam0, Bool.true_and] at hsplit
    rw [hsplit]
    cases P.F q₀ x u <;> cases finsetXor Finset.univ (fun q : Fin aF => lam (q₀.succAbove q) && P.F (q₀.succAbove q) x u) <;> rfl
  change P.F q₀ x u = _
  dsimp only [recon]
  simp only [hl1, hrnew, hf1, hc0, hctri, hgf, hpf]
  rw [← he4_eq x u, ← hH_eq x, ← hFcomb_split]
  exact hpivot

/-- **Elimination 2 (Cubic Pivot)**:
When a nonzero combination of ordinary cubics has essential partition rank `< R₃`,
eliminate one cubic (`aC + 1 → aC`), leaving `aF` and `aR` UNCHANGED. -/
theorem eliminate_cubic (Gord aF aC aR aQ R₃ : ℕ) :
    ∃ Gord' aQ' : ℕ,
      ∀ (n : ℕ) (f : BoolOp n) (P : MixedPres n Gord aF (aC + 1) aR aQ f)
        (lam : Fin (aC + 1) → Bool) (c₀ : Fin (aC + 1)),
        lam c₀ = true →
        ∀ rk < R₃,
          HasEssentialPRLe rk (fun xs =>
            finsetXor Finset.univ (fun c => lam c && polar 3 (ordSlice (P.C c)) xs)) →
          Nonempty (MixedPres n Gord' aF aC aR aQ' f) := by
  let a := 21 * R₃
  refine ⟨Gord * 2 ^ a * 2 ^ (2 + a), aQ + (2 + a), ?_⟩
  intro n f P lam c₀ hlam0 rk hrk hepr
  let Ccomb : AnchoredOp n := fun x u => finsetXor Finset.univ (fun c => lam c && P.C c x u)
  have hCcomb_norm : IsNormAnchoredDegLe 3 Ccomb := by
    refine ⟨?_, ?_⟩
    · simp only [Ccomb]
      have h0 : (fun c : Fin (aC + 1) => lam c && P.C c vZero false) = fun _ => false := by
        funext c; simp [(P.C_norm c).1]
      rw [h0]; exact finsetXor_false _
    · apply degree_finsetXor
      intro c _
      cases lam c
      · simpa using (degree_const (m := n + 1) (d := 3) false)
      · simpa using (P.C_norm c).2
  let H : BoolOp n := ordSlice Ccomb
  let Ccomb₁ : BoolOp n := fun x => xor (Ccomb x true) (Ccomb x false)
  have hH_deg : HasDegLe 3 H := degree_fixed_anchor hCcomb_norm false
  have hC1_deg : HasDegLe 2 Ccomb₁ := degree_anchor_difference hCcomb_norm
  have hH_pol : polar 3 H = fun xs => finsetXor Finset.univ (fun c => lam c && polar 3 (ordSlice (P.C c)) xs) := by
    funext xs
    change polar 3 (fun x => finsetXor Finset.univ (fun c => lam c && P.C c x false)) xs = _
    rw [polar_finsetXor 3 Finset.univ (fun c x => lam c && P.C c x false)]
    apply finsetXor_congr rfl
    intro c _
    exact polar_const_and 3 (lam c) (ordSlice (P.C c)) xs
  have hH_epr : HasEssentialPRLe R₃ (polar 3 H) := by
    rw [hH_pol]
    exact essentialPR_mono (by decide) (Nat.le_of_lt hrk) hepr
  -- Apply Lemma 3.1 (`lem:21`) + cubic slice elimination (`eq:cubeliminate`).
  have hH_sr : HasSliceRankLe a (polar 3 H) :=
    lem_alternating_cubic_polar n R₃ (polar 3 H) (polar_isMultilinear 3 H hH_deg)
      (polar_isSymmetric 3 H) (polar_isAlternating 3 H (by decide)) hH_epr
  obtain ⟨q0, L, q, hq0_deg, _, hq_deg, hH_eq⟩ := cubic_slice_elimination hH_deg hH_sr
  -- Adjoin `L : Fin a → Cube n` as `ZMod 2` linear readings and `2 + a` anchored quadratics.
  let P1 := P.extendGroup (Fin a → ZMod 2) (e_ext := a) (E := 2 ^ a)
    (by simp [Fintype.card_pi]) (by simp [Fintype.card_pi])
    (fun i j => dotToZ2 (L j) i) (fun _ => 0)
  let newQuads : Fin (2 + a) → AnchoredOp n := fun idx =>
    if h0 : idx.val = 0 then liftNormOrd Ccomb₁
    else if h1 : idx.val = 1 then liftNormOrd q0
    else liftNormOrd (q ⟨idx.val - 2, by omega⟩)
  have hnewQuads_norm (idx : Fin (2 + a)) : IsNormAnchoredDegLe 2 (newQuads idx) := by
    dsimp only [newQuads]
    split_ifs with h0 h1
    · exact isNormAnchoredDegLe_liftNormOrd hC1_deg
    · exact isNormAnchoredDegLe_liftNormOrd hq0_deg
    · exact isNormAnchoredDegLe_liftNormOrd (hq_deg ⟨idx.val - 2, by omega⟩)
  let P2 := P1.addQuads newQuads hnewQuads_norm
  let idx0 : Fin (2 + a) := ⟨0, by omega⟩
  let idx1 : Fin (2 + a) := ⟨1, by omega⟩
  let idxQ (j : Fin a) : Fin (2 + a) := ⟨2 + j.val, by omega⟩
  let recon : Bool → P2.G → (Fin aR → ZMod 4) → (Fin (aQ + (2 + a)) → Bool) → (Fin aC → Bool) → Bool :=
    fun u g _ qv cv =>
      let lbits : Fin a → Bool := fun j => decide (g.1.2 j = 1)
      let c1val : Bool := xor (qv (Fin.natAdd aQ idx0)) (Ccomb₁ vZero)
      let q0val : Bool := xor (qv (Fin.natAdd aQ idx1)) (q0 vZero)
      let hval : Bool := xor q0val (finsetXor Finset.univ (fun j : Fin a =>
        lbits j && xor (qv (Fin.natAdd aQ (idxQ j))) (q j vZero)))
      let ccombval : Bool := xor hval (u && c1val)
      xor ccombval (finsetXor Finset.univ (fun c : Fin aC => lam (c₀.succAbove c) && cv c))
  refine ⟨P2.dropCubic c₀ recon (fun x u => ?_)⟩
  have hlbit (j : Fin a) : decide ((groupEval P2.w P2.wA x u).1.2 j = 1) = dotF2 (L j) x := by
    have h2 : (groupEval P2.w P2.wA x u).1 = groupEval P1.w P1.wA x u :=
      groupEval_extendGroup_fst P1 (Fin (2 + a) → ZMod 2) (e_ext := 2 + a) (E := 2 ^ (2 + a))
        (by simp [Fintype.card_pi]) (by simp [Fintype.card_pi]) _ _ x u
    have h1 : (groupEval P1.w P1.wA x u).2 = groupEval (fun i j => dotToZ2 (L j) i) (fun _ => 0) x u :=
      groupEval_extendGroup_snd P _ _ _ _ _ x u
    rw [h2, h1]
    have hproj : groupEval (fun i j => dotToZ2 (L j) i) (fun _ => 0) x u j =
        groupEval (dotToZ2 (L j)) (0 : ZMod 2) x u := by
      unfold groupEval
      rw [Pi.add_apply, Finset.sum_apply]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
      · cases u <;> rfl
    rw [hproj]
    exact groupEval_dotToZ2 (L j) x u
  have hqv (idx : Fin (2 + a)) : P2.Q (Fin.natAdd aQ idx) x u = newQuads idx x u := by
    change Fin.append P.Q newQuads (Fin.natAdd aQ idx) x u = newQuads idx x u
    simp
  have hc1 : xor (P2.Q (Fin.natAdd aQ idx0) x u) (Ccomb₁ vZero) = Ccomb₁ x := by
    rw [hqv idx0]; simp [newQuads, idx0, liftNormOrd]
  have hq0v : xor (P2.Q (Fin.natAdd aQ idx1) x u) (q0 vZero) = q0 x := by
    rw [hqv idx1]; simp [newQuads, idx1, liftNormOrd]
  have hqjv (j : Fin a) : xor (P2.Q (Fin.natAdd aQ (idxQ j)) x u) (q j vZero) = q j x := by
    rw [hqv (idxQ j)]
    have h0 : (idxQ j).val ≠ 0 := by dsimp [idxQ]; omega
    have h1 : (idxQ j).val ≠ 1 := by dsimp [idxQ]; omega
    have hsub : (⟨(idxQ j).val - 2, by omega⟩ : Fin a) = j := Fin.ext (by dsimp [idxQ]; omega)
    simp only [newQuads, h0, h1, ↓reduceDIte, hsub, liftNormOrd]
    cases q j x <;> cases q j vZero <;> rfl
  have hCcomb_split : Ccomb x u = xor (H x) (u && Ccomb₁ x) := by
    dsimp only [H, ordSlice, Ccomb₁]
    cases u <;> cases Ccomb x true <;> cases Ccomb x false <;> rfl
  have hpivot : P.C c₀ x u =
      xor (Ccomb x u) (finsetXor Finset.univ (fun c : Fin aC => lam (c₀.succAbove c) && P.C (c₀.succAbove c) x u)) := by
    have hsplit := finsetXor_univ_succAbove (fun c => lam c && P.C c x u) c₀
    change Ccomb x u = xor (lam c₀ && P.C c₀ x u) _ at hsplit
    rw [hlam0, Bool.true_and] at hsplit
    rw [hsplit]
    cases P.C c₀ x u <;> cases finsetXor Finset.univ (fun c : Fin aC => lam (c₀.succAbove c) && P.C (c₀.succAbove c) x u) <;> rfl
  change P.C c₀ x u = _
  dsimp only [recon]
  simp_rw [hlbit, hc1, hq0v, hqjv]
  rw [← hH_eq x, ← hCcomb_split]
  exact hpivot

/-- **Elimination 3 (Binary Quadratic Pivot)**:
When a level-2 failing combination has a nonzero binary coefficient `lamQ l₀ = true`,
eliminate `P.Q l₀` (`aQ + 1 → aQ`), leaving `aF, aC, aR` UNCHANGED, using `lem_eliminate_carry`
reduced modulo 2. -/
theorem eliminate_binQuad (Gord aF aC aR aQ R₂ : ℕ) :
    ∃ Gord' : ℕ,
      ∀ (n : ℕ) (f : BoolOp n) (P : MixedPres n Gord aF aC aR (aQ + 1) f)
        (lamR : Fin aR → Bool) (lamQ : Fin (aQ + 1) → Bool) (l₀ : Fin (aQ + 1)),
        lamQ l₀ = true →
        ∀ rk < R₂,
          HasEssentialPRLe rk (fun xs =>
            xor (finsetXor Finset.univ (fun h => lamR h && (P.R h).ordBinForm xs))
                (finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs))) →
          Nonempty (MixedPres n Gord' aF aC aR aQ f) := by
  let Kmax := R₂ + R₂ * (R₂ - 1) / 2
  refine ⟨Gord * (8 ^ Kmax * 4), ?_⟩
  intro n f P lamR lamQ l₀ hlam0 rk hrk hepr
  let Qcomb : AnchoredOp n := fun x u =>
    xor (finsetXor Finset.univ (fun h => lamR h && mod4QuadBit0 (P.R h) x u))
        (finsetXor Finset.univ (fun l => lamQ l && P.Q l x u))
  have hQcomb_norm : IsNormAnchoredDegLe 2 Qcomb := by
    refine ⟨?_, ?_⟩
    · simp only [Qcomb]
      have h1 : (fun h : Fin aR => lamR h && mod4QuadBit0 (P.R h) vZero false) = fun _ => false := by
        funext h; simp [(mod4QuadBit0_isNormAnchoredDegLe (P.R h)).1]
      have h2 : (fun l : Fin (aQ + 1) => lamQ l && P.Q l vZero false) = fun _ => false := by
        funext l; simp [(P.Q_norm l).1]
      rw [h1, h2, finsetXor_false, finsetXor_false]; rfl
    · apply degree_add
      · apply degree_finsetXor; intro h _
        cases lamR h
        · simpa using (degree_const (m := n + 1) (d := 2) false)
        · simpa using (mod4QuadBit0_isNormAnchoredDegLe (P.R h)).2
      · apply degree_finsetXor; intro l _
        cases lamQ l
        · simpa using (degree_const (m := n + 1) (d := 2) false)
        · simpa using (P.Q_norm l).2
  let H : BoolOp n := ordSlice Qcomb
  let Qcomb₁ : BoolOp n := fun x => xor (Qcomb x true) (Qcomb x false)
  have hH_deg : HasDegLe 2 H := degree_fixed_anchor hQcomb_norm false
  have hH_zero : H vZero = false := hQcomb_norm.1
  have hQ1_deg : HasDegLe 1 Qcomb₁ := degree_anchor_difference hQcomb_norm
  have hQ1_lin : ∀ x y, xor (Qcomb₁ (vAdd x y)) (Qcomb₁ vZero) =
      xor (xor (Qcomb₁ x) (Qcomb₁ vZero)) (xor (Qcomb₁ y) (Qcomb₁ vZero)) := by
    let q1norm : BoolOp n := fun x => xor (Qcomb₁ x) (Qcomb₁ vZero)
    have hdeg : HasDegLe 1 q1norm := degree_add hQ1_deg (degree_const _)
    have hz : q1norm vZero = false := by simp [q1norm]
    exact degLe_one_isLinear hdeg hz
  let vA : Cube n := fun i => xor (Qcomb₁ (stdBasis i)) (Qcomb₁ vZero)
  have hQ1_eq (x : Cube n) : Qcomb₁ x = xor (dotF2 vA x) (Qcomb₁ vZero) := by
    have hlin := linear_coordinates (fun x => xor (Qcomb₁ x) (Qcomb₁ vZero)) hQ1_lin x
    have : dotF2 vA x = xor (Qcomb₁ x) (Qcomb₁ vZero) := hlin
    rw [this]
    cases Qcomb₁ x <;> cases Qcomb₁ vZero <;> rfl
  -- Split `H` into a binary linear `dotF2 vH x` and a carry quadratic `zmod4Bit0 (carryQuadSum c x)`.
  obtain ⟨vH, c, hcarry_pol, hH_split⟩ := quad_split_linear_carry hH_deg hH_zero
  have hH_pol : polar 2 H = fun xs =>
      xor (finsetXor Finset.univ (fun h => lamR h && (P.R h).ordBinForm xs))
          (finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs)) := by
    funext xs
    change polar 2 (fun x =>
      xor (finsetXor Finset.univ (fun h => lamR h && mod4QuadBit0 (P.R h) x false))
          (finsetXor Finset.univ (fun l => lamQ l && P.Q l x false))) xs = _
    rw [polar_add, polar_finsetXor 2 Finset.univ (fun h x => lamR h && mod4QuadBit0 (P.R h) x false),
        polar_finsetXor 2 Finset.univ (fun l x => lamQ l && P.Q l x false)]
    congr 1
    · apply finsetXor_congr rfl; intro h _
      change polar 2 (fun x => lamR h && ordSlice (mod4QuadBit0 (P.R h)) x) xs = _
      rw [polar_const_and 2 (lamR h) (ordSlice (mod4QuadBit0 (P.R h))) xs,
          polar2_ordSlice_mod4QuadBit0 (P.R h)]
    · apply finsetXor_congr rfl; intro l _
      exact polar_const_and 2 (lamQ l) (ordSlice (P.Q l)) xs
  have hc_epr : HasEssentialPRLe R₂ (carryBinForm c) := by
    rw [hcarry_pol, hH_pol]
    exact essentialPR_mono (by decide) (Nat.le_of_lt hrk) hepr
  -- Apply Lemma 5.2 (`lem_eliminate_carry.1`) and reduce modulo 2 so `2 * Q_err` drops out!
  obtain ⟨K, uvec, decC, Qerr, hKle, _, hcarry_eq⟩ := Quartic.lem_eliminate_carry.1 n R₂ c hc_epr
  let uPad : Fin Kmax → Cube n := fun k => if hk : k.val < K then uvec ⟨k.val, hk⟩ else vZero
  let Gext := (Fin Kmax → ZMod 8) × (ZMod 2 × ZMod 2)
  have hGext_card : Fintype.card Gext = 2 ^ (3 * Kmax + 2) := by
    simp only [Gext, Fintype.card_prod, Fintype.card_pi, ZMod.card]
    have h1 : (∏ _x : Fin Kmax, 8) = 2 ^ (3 * Kmax) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
    rw [h1, pow_add]
    ring
  have hGext_le : Fintype.card Gext ≤ 8 ^ Kmax * 4 := by
    rw [hGext_card, pow_add, pow_mul]
    norm_num
  let P1 := P.extendGroup Gext hGext_card hGext_le
    (fun i => (fun k => maskToZ8 (uPad k) i, (dotToZ2 vH i, dotToZ2 vA i)))
    (0, (0, 0))
  let recon : Bool → P1.G → (Fin aR → ZMod 4) → (Fin aQ → Bool) → Bool :=
    fun u g rv qv =>
      let cyc : Fin K → ZMod 8 := fun k => g.2.1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt hKle⟩
      let hqbit : Bool := zmod4Bit0 (decC cyc)
      let vhbit : Bool := decide (g.2.2.1 = 1)
      let vabit : Bool := decide (g.2.2.2 = 1)
      let hval : Bool := xor vhbit hqbit
      let qcombval : Bool := xor hval (u && xor vabit (Qcomb₁ vZero))
      let rsum : Bool := finsetXor Finset.univ (fun h : Fin aR => lamR h && zmod4Bit0 (rv h))
      let qrest : Bool := finsetXor Finset.univ (fun l : Fin aQ => lamQ (l₀.succAbove l) && qv l)
      xor (xor qcombval rsum) qrest
  refine ⟨P1.dropQuad l₀ recon (fun x u => ?_)⟩
  have hg2 : (groupEval P1.w P1.wA x u).2 =
      groupEval (fun i => (fun k => maskToZ8 (uPad k) i, (dotToZ2 vH i, dotToZ2 vA i))) (0, (0, 0)) x u :=
    groupEval_extendGroup_snd P _ _ _ _ _ x u
  have hcyc (k : Fin K) :
      (groupEval P1.w P1.wA x u).2.1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt hKle⟩ =
        cyclicLinMod8 (uvec k) x := by
    rw [hg2]
    have hproj : (groupEval (fun i => (fun k' => maskToZ8 (uPad k') i, (dotToZ2 vH i, dotToZ2 vA i)))
        (0, (0, 0)) x u).1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt hKle⟩ =
        groupEval (maskToZ8 (uPad ⟨k.val, Nat.lt_of_lt_of_le k.isLt hKle⟩)) (0 : ZMod 8) x u := by
      unfold groupEval
      rw [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
      · cases u <;> rfl
    rw [hproj, groupEval_maskToZ8]
    simp [uPad, k.isLt]
  have hvh : decide ((groupEval P1.w P1.wA x u).2.2.1 = 1) = dotF2 vH x := by
    rw [hg2]
    have hproj : (groupEval (fun i => (fun k' => maskToZ8 (uPad k') i, (dotToZ2 vH i, dotToZ2 vA i)))
        (0, (0, 0)) x u).2.1 = groupEval (dotToZ2 vH) (0 : ZMod 2) x u := by
      unfold groupEval
      rw [Prod.snd_add, Prod.snd_sum, Prod.fst_add, Prod.fst_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
      · cases u <;> rfl
    rw [hproj, groupEval_dotToZ2]
  have hva : decide ((groupEval P1.w P1.wA x u).2.2.2 = 1) = dotF2 vA x := by
    rw [hg2]
    have hproj : (groupEval (fun i => (fun k' => maskToZ8 (uPad k') i, (dotToZ2 vH i, dotToZ2 vA i)))
        (0, (0, 0)) x u).2.2 = groupEval (dotToZ2 vA) (0 : ZMod 2) x u := by
      unfold groupEval
      rw [Prod.snd_add, Prod.snd_sum, Prod.snd_add, Prod.snd_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
      · cases u <;> rfl
    rw [hproj, groupEval_dotToZ2]
  have hhq : zmod4Bit0 (decC (fun k => cyclicLinMod8 (uvec k) x)) = zmod4Bit0 (carryQuadSum c x) := by
    rw [hcarry_eq x, zmod4Bit0_add, zmod4Bit0_ite_two, Bool.xor_false]
  have hQcomb_split : Qcomb x u = xor (H x) (u && Qcomb₁ x) := by
    dsimp only [H, ordSlice, Qcomb₁]
    cases u <;> cases Qcomb x true <;> cases Qcomb x false <;> rfl
  have hpivot : P.Q l₀ x u =
      xor (xor (Qcomb x u) (finsetXor Finset.univ (fun h => lamR h && mod4QuadBit0 (P.R h) x u)))
          (finsetXor Finset.univ (fun l : Fin aQ => lamQ (l₀.succAbove l) && P.Q (l₀.succAbove l) x u)) := by
    have hsplit := finsetXor_univ_succAbove (fun l => lamQ l && P.Q l x u) l₀
    have hq : Qcomb x u = xor (finsetXor Finset.univ (fun h => lamR h && mod4QuadBit0 (P.R h) x u))
        (xor (P.Q l₀ x u) (finsetXor Finset.univ (fun l : Fin aQ => lamQ (l₀.succAbove l) && P.Q (l₀.succAbove l) x u))) := by
      dsimp only [Qcomb]
      rw [hsplit, hlam0, Bool.true_and]
    rw [hq]
    cases finsetXor Finset.univ (fun h => lamR h && mod4QuadBit0 (P.R h) x u) <;>
      cases P.Q l₀ x u <;>
      cases finsetXor Finset.univ (fun l : Fin aQ => lamQ (l₀.succAbove l) && P.Q (l₀.succAbove l) x u) <;> rfl
  change P.Q l₀ x u = _
  dsimp only [recon]
  have hcyc_fn : (fun k : Fin K => (groupEval P1.w P1.wA x u).2.1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt hKle⟩) =
      fun k => cyclicLinMod8 (uvec k) x := funext hcyc
  rw [hcyc_fn, hhq, hvh, hva, ← hH_split x, ← hQ1_eq x, ← hQcomb_split]
  exact hpivot

/-- **Elimination 4 (Mod-4 Quadratic Pivot, no binary pivot)**:
When a level-2 failing combination has `lamQ = 0` and `lamR h₀ = true`, eliminate `P.R h₀`
(`aR + 1 → aR`), leaving `aF, aC` UNCHANGED, adding at most `1` binary quadratic (`aQ → aQ + 1`),
using `lem_eliminate_carry`. -/
theorem eliminate_mod4Quad (Gord aF aC aR aQ R₂ : ℕ) :
    ∃ Gord' aQ' : ℕ,
      ∀ (n : ℕ) (f : BoolOp n) (P : MixedPres n Gord aF aC (aR + 1) aQ f)
        (lamR : Fin (aR + 1) → Bool) (h₀ : Fin (aR + 1)),
        lamR h₀ = true →
        ∀ rk < R₂,
          HasEssentialPRLe rk (fun xs =>
            finsetXor Finset.univ (fun h => lamR h && (P.R h).ordBinForm xs)) →
          Nonempty (MixedPres n Gord' aF aC aR aQ' f) := by
  let Kmax := R₂ + R₂ * (R₂ - 1) / 2
  refine ⟨Gord * (8 ^ Kmax * 16) * 2 ^ 1, aQ + 1, ?_⟩
  intro n f P lamR h₀ hlam0 rk hrk hepr
  let Rcomb : Mod4Quad n := {
    linAnchor := ∑ h : Fin (aR + 1), if lamR h then (P.R h).linAnchor else 0
    linOrd := fun i => ∑ h : Fin (aR + 1), if lamR h then (P.R h).linOrd i else 0
    crossAnchor := fun i => ∑ h : Fin (aR + 1), if lamR h then (P.R h).crossAnchor i else 0
    quadOrd := fun i j => ∑ h : Fin (aR + 1), if lamR h then (P.R h).quadOrd i j else 0
  }
  have hRcomb_eval (x : Cube n) (u : Bool) :
      Rcomb.eval x u = ∑ h : Fin (aR + 1), if lamR h then (P.R h).eval x u else 0 := by
    have h1 : (if u then Rcomb.linAnchor else 0) =
        ∑ h : Fin (aR + 1), if lamR h then (if u then (P.R h).linAnchor else 0) else 0 := by
      cases u <;> simp [Rcomb]
    have h2 : (∑ i : Fin n, if x i then Rcomb.linOrd i else 0) =
        ∑ h : Fin (aR + 1), if lamR h then (∑ i : Fin n, if x i then (P.R h).linOrd i else 0) else 0 := by
      simp only [Rcomb]
      have hpt (i : Fin n) : (if x i then ∑ h, if lamR h then (P.R h).linOrd i else 0 else 0) =
          ∑ h, if lamR h then (if x i then (P.R h).linOrd i else 0) else 0 := by
        cases x i <;> simp
      simp_rw [hpt]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro h _; cases lamR h <;> simp
    have h3 : (if u then ∑ i : Fin n, if x i then Rcomb.crossAnchor i else 0 else 0) =
        ∑ h : Fin (aR + 1), if lamR h then
          (if u then ∑ i : Fin n, if x i then (P.R h).crossAnchor i else 0 else 0) else 0 := by
      cases u
      · simp
      · simp only [↓reduceIte, Rcomb]
        have hpt (i : Fin n) : (if x i then ∑ h, if lamR h then (P.R h).crossAnchor i else 0 else 0) =
            ∑ h, if lamR h then (if x i then (P.R h).crossAnchor i else 0) else 0 := by
          cases x i <;> simp
        simp_rw [hpt]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h _; cases lamR h <;> simp
    have h4 : (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ x i = true ∧ x j = true then Rcomb.quadOrd i j else 0) =
        ∑ h : Fin (aR + 1), if lamR h then
          (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ x i = true ∧ x j = true then (P.R h).quadOrd i j else 0) else 0 := by
      simp only [Rcomb]
      have hpt (i j : Fin n) : (if i < j ∧ x i = true ∧ x j = true then
            ∑ h, if lamR h then (P.R h).quadOrd i j else 0 else 0) =
          ∑ h, if lamR h then (if i < j ∧ x i = true ∧ x j = true then (P.R h).quadOrd i j else 0) else 0 := by
        by_cases hc : i < j ∧ x i = true ∧ x j = true <;> simp [hc]
      simp_rw [hpt]
      have hswap : (∑ i : Fin n, ∑ j : Fin n, ∑ h : Fin (aR + 1),
            if lamR h then (if i < j ∧ x i = true ∧ x j = true then (P.R h).quadOrd i j else 0) else 0) =
          ∑ h : Fin (aR + 1), ∑ i : Fin n, ∑ j : Fin n,
            if lamR h then (if i < j ∧ x i = true ∧ x j = true then (P.R h).quadOrd i j else 0) else 0 := by
        have hinner : ∀ i : Fin n, (∑ j : Fin n, ∑ h : Fin (aR + 1),
              if lamR h then (if i < j ∧ x i = true ∧ x j = true then (P.R h).quadOrd i j else 0) else 0) =
            ∑ h : Fin (aR + 1), ∑ j : Fin n,
              if lamR h then (if i < j ∧ x i = true ∧ x j = true then (P.R h).quadOrd i j else 0) else 0 :=
          fun _ => Finset.sum_comm
        simp_rw [hinner]
        exact Finset.sum_comm
      rw [hswap]
      apply Finset.sum_congr rfl; intro h _; cases lamR h <;> simp
    unfold Mod4Quad.eval
    rw [h1, h2, h3, h4]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro h _; cases lamR h <;> simp
  have hRcomb_form : Rcomb.ordBinForm = fun xs =>
      finsetXor Finset.univ (fun h => lamR h && (P.R h).ordBinForm xs) := by
    have hml1 : IsMultilinearForm Rcomb.ordBinForm := carryBinForm_isMultilinear Rcomb.quadOrd
    have hml2 : IsMultilinearForm (fun xs => finsetXor Finset.univ (fun h => lamR h && (P.R h).ordBinForm xs)) := by
      apply multilinear_finsetXor
      intro h _
      cases lamR h
      · intro ν xs u v; simp
      · exact carryBinForm_isMultilinear (P.R h).quadOrd
    refine multilinear_expand_basis hml1 hml2 (fun idx => ?_)
    let i := idx 0
    let j := idx 1
    have hidx : (fun ν : Fin 2 => stdBasis (idx ν)) =
        (fun ν => if ν = 0 then stdBasis i else stdBasis j) := by
      funext ν; fin_cases ν <;> rfl
    rw [hidx]
    change carryBinForm Rcomb.quadOrd (fun ν => if ν = 0 then stdBasis i else stdBasis j) =
      finsetXor Finset.univ (fun h => lamR h && carryBinForm (P.R h).quadOrd
        (fun ν => if ν = 0 then stdBasis i else stdBasis j))
    simp_rw [carryBinForm_stdBasis]
    by_cases hij : i = j
    · rw [hij]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.and_false]
      symm; exact finsetXor_false _
    · simp only [hij, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
      have hite : (if i < j then Rcomb.quadOrd i j else Rcomb.quadOrd j i) =
          ∑ h : Fin (aR + 1), if lamR h then (if i < j then (P.R h).quadOrd i j else (P.R h).quadOrd j i) else 0 := by
        split_ifs <;> rfl
      rw [hite, zmod4Bit0_sum]
      apply finsetXor_congr rfl; intro h _; cases lamR h <;> simp
  have hRcomb_epr : HasEssentialPRLe R₂ (carryBinForm Rcomb.quadOrd) := by
    change HasEssentialPRLe R₂ Rcomb.ordBinForm
    rw [hRcomb_form]
    exact essentialPR_mono (by decide) (Nat.le_of_lt hrk) hepr
  -- Apply Lemma 5.2 (`lem_eliminate_carry.1`) to `Rcomb.quadOrd`.
  obtain ⟨K, uvec, decC, Qerr, hKle, hQerr_deg, hcarry_eq⟩ :=
    Quartic.lem_eliminate_carry.1 n R₂ Rcomb.quadOrd hRcomb_epr
  let uPad : Fin Kmax → Cube n := fun k => if hk : k.val < K then uvec ⟨k.val, hk⟩ else vZero
  let Gext := (Fin Kmax → ZMod 8) × (ZMod 4 × ZMod 4)
  have hGext_card : Fintype.card Gext = 2 ^ (3 * Kmax + 4) := by
    simp only [Gext, Fintype.card_prod, Fintype.card_pi, ZMod.card]
    have h1 : (∏ _x : Fin Kmax, 8) = 2 ^ (3 * Kmax) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
    rw [h1, pow_add]
    ring
  have hGext_le : Fintype.card Gext ≤ 8 ^ Kmax * 16 := by
    rw [hGext_card, pow_add, pow_mul]
    norm_num
  let P1 := P.extendGroup Gext hGext_card hGext_le
    (fun i => (fun k => maskToZ8 (uPad k) i, (Rcomb.linOrd i, Rcomb.crossAnchor i)))
    (0, (0, 0))
  let P2 := P1.addQuads (fun _ : Fin 1 => liftNormOrd Qerr)
    (fun _ => isNormAnchoredDegLe_liftNormOrd hQerr_deg)
  let recon : Bool → P2.G → (Fin aR → ZMod 4) → (Fin (aQ + 1) → Bool) → ZMod 4 :=
    fun u g rv qv =>
      let cyc : Fin K → ZMod 8 := fun k => g.1.2.1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt hKle⟩
      let linval : ZMod 4 := g.1.2.2.1
      let crossval : ZMod 4 := g.1.2.2.2
      let qerrval : Bool := xor (qv (Fin.natAdd aQ 0)) (Qerr vZero)
      let rcombval : ZMod 4 :=
        (if u then Rcomb.linAnchor else 0) + linval + (if u then crossval else 0) +
        decC cyc + (if qerrval then (2 : ZMod 4) else 0)
      rcombval - ∑ h : Fin aR, if lamR (h₀.succAbove h) then rv h else 0
  refine ⟨P2.dropMod4Quad h₀ recon (fun x u => ?_)⟩
  have hg12 : (groupEval P2.w P2.wA x u).1.2 =
      groupEval (fun i => (fun k => maskToZ8 (uPad k) i, (Rcomb.linOrd i, Rcomb.crossAnchor i)))
        (0, (0, 0)) x u := by
    have h2 : (groupEval P2.w P2.wA x u).1 = groupEval P1.w P1.wA x u :=
      groupEval_extendGroup_fst P1 (Fin 1 → ZMod 2) (e_ext := 1) (E := 2 ^ 1)
        (by decide) (by decide) _ _ x u
    have h1 : (groupEval P1.w P1.wA x u).2 = _ :=
      groupEval_extendGroup_snd P _ _ _ _ _ x u
    rw [h2, h1]
  have hcyc (k : Fin K) :
      (groupEval P2.w P2.wA x u).1.2.1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt hKle⟩ =
        cyclicLinMod8 (uvec k) x := by
    rw [hg12]
    have hproj : (groupEval (fun i => (fun k' => maskToZ8 (uPad k') i, (Rcomb.linOrd i, Rcomb.crossAnchor i)))
        (0, (0, 0)) x u).1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt hKle⟩ =
        groupEval (maskToZ8 (uPad ⟨k.val, Nat.lt_of_lt_of_le k.isLt hKle⟩)) (0 : ZMod 8) x u := by
      unfold groupEval
      rw [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
      · cases u <;> rfl
    rw [hproj, groupEval_maskToZ8]
    simp [uPad, k.isLt]
  have hlin : (groupEval P2.w P2.wA x u).1.2.2.1 = ∑ i : Fin n, if x i then Rcomb.linOrd i else 0 := by
    rw [hg12]
    unfold groupEval
    rw [Prod.snd_add, Prod.snd_sum, Prod.fst_add, Prod.fst_sum]
    have hanc : (if u then ((0 : Fin Kmax → ZMod 8), ((0 : ZMod 4), (0 : ZMod 4))) else 0).2.1 = 0 := by
      cases u <;> rfl
    rw [hanc, add_zero]
    apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
  have hcross : (groupEval P2.w P2.wA x u).1.2.2.2 = ∑ i : Fin n, if x i then Rcomb.crossAnchor i else 0 := by
    rw [hg12]
    unfold groupEval
    rw [Prod.snd_add, Prod.snd_sum, Prod.snd_add, Prod.snd_sum]
    have hanc : (if u then ((0 : Fin Kmax → ZMod 8), ((0 : ZMod 4), (0 : ZMod 4))) else 0).2.2 = 0 := by
      cases u <;> rfl
    rw [hanc, add_zero]
    apply Finset.sum_congr rfl; intro i _; cases x i <;> rfl
  have hqerr : xor (P2.Q (Fin.natAdd aQ 0) x u) (Qerr vZero) = Qerr x := by
    change xor (Fin.append P.Q (fun _ : Fin 1 => liftNormOrd Qerr) (Fin.natAdd aQ 0) x u) (Qerr vZero) = Qerr x
    simp only [Fin.append_right, liftNormOrd]
    cases Qerr x <;> cases Qerr vZero <;> rfl
  have hRcomb_recon :
      (if u then Rcomb.linAnchor else 0) + (∑ i : Fin n, if x i then Rcomb.linOrd i else 0) +
      (if u then ∑ i : Fin n, if x i then Rcomb.crossAnchor i else 0 else 0) +
      decC (fun k => cyclicLinMod8 (uvec k) x) + (if Qerr x then (2 : ZMod 4) else 0) =
      Rcomb.eval x u := by
    unfold Mod4Quad.eval
    have hq := hcarry_eq x
    unfold carryQuadSum at hq
    rw [add_assoc _ (decC _), ← hq]
  have hpivot : (P.R h₀).eval x u =
      Rcomb.eval x u - ∑ h : Fin aR, if lamR (h₀.succAbove h) then (P.R (h₀.succAbove h)).eval x u else 0 := by
    rw [hRcomb_eval x u, Fin.sum_univ_succAbove (fun h => if lamR h then (P.R h).eval x u else 0) h₀]
    simp [hlam0]
  change (P.R h₀).eval x u = _
  dsimp only [recon]
  have hcyc_fn : (fun k : Fin K => (groupEval P2.w P2.wA x u).1.2.1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt hKle⟩) =
      fun k => cyclicLinMod8 (uvec k) x := funext hcyc
  rw [hcyc_fn, hlin, hcross, hqerr, hRcomb_recon]
  exact hpivot

end PCSP45.MixedFactors
