module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.Quartic.F2Tools

@[expose] public section

namespace PCSP45.Quartic

open PCSP45.SpecGate PCSP45.Contracts
open scoped BigOperators

variable {α β γ δ R : Type*}

/- Counting an increasing tuple by its first element. -/
private theorem choose_by_first [LinearOrder α] (s : Finset α) (k : ℕ) :
    s.card.choose (k + 1) = ∑ i ∈ s, (s.filter (i < ·)).card.choose k := by
  classical
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s h ih =>
    have ha : a ∉ s := fun hmem => (lt_irrefl a) (h a hmem)
    have hfirst : (insert a s).filter (a < ·) = s := by
      rw [Finset.filter_insert]
      simp [Finset.filter_true_of_mem h]
    rw [Finset.card_insert_of_notMem ha, Nat.choose_succ_succ, Finset.sum_insert ha,
      hfirst, ih]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.filter_insert]
    simp [(h i hi).not_gt]

private def pick {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (k : ℕ) : ℕ :=
  (Finset.univ.filter P).card.choose k

private theorem pick_next {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (k : ℕ) :
    pick P (k + 1) = ∑ i, if P i then pick (fun j => P j ∧ i < j) k else 0 := by
  unfold pick
  rw [choose_by_first, Finset.sum_filter]
  simp only [Finset.filter_filter]

private theorem pick_one {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    pick P 1 = ∑ i, if P i then 1 else 0 := by
  simp [pick]

private theorem pick_two {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    pick P 2 = ∑ i, ∑ j, if i < j ∧ P i ∧ P j then 1 else 0 := by
  rw [pick_next P 1]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : P i
  · simp only [hi, ite_true, pick_one, true_and]
    apply Finset.sum_congr rfl
    intro j _
    simp only [and_comm]
  · simp [hi]

private theorem pick_three {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    pick P 3 = ∑ i, ∑ j, ∑ h, if i < j ∧ j < h ∧ P i ∧ P j ∧ P h then 1 else 0 := by
  rw [pick_next P 2]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : P i
  · simp only [hi, ite_true, pick_two, true_and]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro h _
    have cond : (j < h ∧ (P j ∧ i < j) ∧ P h ∧ i < h) ↔
        (i < j ∧ j < h ∧ P j ∧ P h) := by
      constructor
      · rintro ⟨hjh, ⟨hpj, hij⟩, hph, _⟩
        exact ⟨hij, hjh, hpj, hph⟩
      · rintro ⟨hij, hjh, hpj, hph⟩
        exact ⟨hjh, ⟨hpj, hij⟩, hph, hij.trans hjh⟩
    simp only [cond]
  · simp [hi]

private theorem parity_expansion (k : ℕ) :
    (if k % 2 = 1 then (1 : ZMod 8) else 0) =
      (k : ZMod 8) - 2 * (k.choose 2 : ZMod 8) + 4 * (k.choose 3 : ZMod 8) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have flip : (if (k + 1) % 2 = 1 then (1 : ZMod 8) else 0) =
        1 - (if k % 2 = 1 then 1 else 0) := by
      by_cases h : k % 2 = 1
      · have h' : (k + 1) % 2 ≠ 1 := by omega
        simp [h, h']
      · have h' : (k + 1) % 2 = 1 := by omega
        simp [h, h']
    rw [flip, ih, Nat.choose_succ_succ k 1, Nat.choose_succ_succ k 2,
      Nat.choose_one_right, Nat.cast_succ, Nat.cast_add, Nat.cast_add]
    have hz : (8 : ZMod 8) * (k.choose 3 : ZMod 8) = 0 := by
      rw [show (8 : ZMod 8) = 0 by decide, zero_mul]
    linear_combination -hz

/- Pascal's rule propagates the initial eight-step congruence to every row. -/
private theorem choose_period (b t : ℕ)
    (base : ∀ j ≤ t, Nat.choose 8 j % b = Nat.choose 0 j % b) (w : ℕ) :
    ∀ j ≤ t, (w + 8).choose j % b = w.choose j % b := by
  induction w with
  | zero => exact base
  | succ w ih =>
    intro j hj
    cases j with
    | zero => simp
    | succ j =>
      change ((w + 8) + 1).choose (j + 1) % b = (w + 1).choose (j + 1) % b
      rw [Nat.choose_succ_succ (w + 8) j, Nat.choose_succ_succ w j,
        Nat.add_mod, ih j (by omega), ih (j + 1) hj, ← Nat.add_mod]

private theorem choose_residue (b t : ℕ)
    (base : ∀ j ≤ t, Nat.choose 8 j % b = Nat.choose 0 j % b) (w j : ℕ) (hj : j ≤ t) :
    w.choose j % b = (w % 8).choose j % b := by
  have shift (q r : ℕ) : (8 * q + r).choose j % b = r.choose j % b := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 8 * (q + 1) + r = (8 * q + r) + 8 by omega,
        choose_period b t base _ j hj, ih]
  have h := shift (w / 8) (w % 8)
  rwa [show 8 * (w / 8) + w % 8 = w by omega] at h

private theorem fourth_bit (w : ℕ) :
    w.choose 4 % 2 = (w % 8) / 4 % 2 := by
  rw [choose_residue 2 4 (by intro j hj; interval_cases j <;> decide) w 4 le_rfl]
  generalize hr : w % 8 = r
  have : r < 8 := hr ▸ Nat.mod_lt w (by decide)
  interval_cases r <;> decide

private theorem move_two [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid R]
    (f : α → β → γ → R) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm (f := fun a b => ∑ c, f a b c)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem move_three [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid R] (f : α → β → γ → δ → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm (f := fun a b => ∑ c, ∑ d, f a b c d)]
  exact Finset.sum_congr rfl fun b _ => move_two (fun a c d => f a b c d)

private theorem row_expansion {n : ℕ} (u x : Cube n) :
    (if dotF2 u x then (1 : ZMod 8) else 0) =
      (∑ i, if x i then (if u i then (1 : ZMod 8) else 0) else 0) -
      2 * (∑ i, ∑ j, if i < j ∧ x i = true ∧ x j = true then
        (if u i = true ∧ u j = true then (1 : ZMod 8) else 0) else 0) +
      4 * (∑ i, ∑ j, ∑ h, if i < j ∧ j < h ∧ x i = true ∧ x j = true ∧ x h = true
        then (if u i = true ∧ u j = true ∧ u h = true then (1 : ZMod 8) else 0) else 0) := by
  let P (i : Fin n) := (u i && x i) = true
  let s := Finset.univ.filter P
  change (if decide (s.card % 2 = 1) = true then (1 : ZMod 8) else 0) = _
  simp only [decide_eq_true_eq]
  rw [parity_expansion]
  have h₁ : s.card = pick P 1 := (Nat.choose_one_right _).symm
  change (s.card : ZMod 8) - 2 * (pick P 2 : ZMod 8) + 4 * (pick P 3 : ZMod 8) = _
  rw [h₁, pick_one, pick_two, pick_three]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, P,
    Bool.and_eq_true_iff, ← ite_and, and_assoc, and_left_comm, and_comm]

theorem mod8_weight_expansion : Mod8WeightExpansionStmt := by
  intro m n A
  dsimp only
  intro x
  constructor
  · rw [wt, Finset.natCast_card_filter]
    simp_rw [row_expansion]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun r i => if x i then (if A r i then (1 : ZMod 8) else 0)
      else 0), move_two (fun r i j => if i < j ∧ x i = true ∧ x j = true then
        (if A r i = true ∧ A r j = true then (1 : ZMod 8) else 0) else 0),
      move_three (fun r i j h => if i < j ∧ j < h ∧ x i = true ∧ x j = true ∧ x h = true then
        (if A r i = true ∧ A r j = true ∧ A r h = true then (1 : ZMod 8) else 0) else 0)]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  · simp only [elemSym, ZMod.val_natCast, fourth_bit]

/- Ordered coordinate pairs index the coefficients of a square-free quadratic. -/
private abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private theorem edge_sum {n : ℕ} [AddCommMonoid R] (f : Fin n → Fin n → R) :
    (∑ e : Edge n, f e.val.1 e.val.2) = ∑ i, ∑ j, if i < j then f i j else 0 := by
  let s := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  rw [← Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 < p.2)
    s (fun _ => by simp [s]) (fun p => f p.1 p.2)]
  simp only [s, Finset.sum_filter, Fintype.sum_prod_type]

private theorem card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  calc
    _ = ∑ _e : Edge n, (1 : ℕ) := by simp
    _ = ∑ i : Fin n, ∑ j : Fin n, if i < j then 1 else 0 := edge_sum (fun _ _ => 1)
    _ = pick (n := n) (fun _ => True) 2 := by
      simpa only [and_true] using (pick_two (n := n) (fun _ => True)).symm
    _ = _ := by simp [pick]

private theorem square_split {n : ℕ} [AddCommMonoid R] (f : Fin n → Fin n → R) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) +
      ∑ e : Edge n, (f e.val.1 e.val.2 + f e.val.2 e.val.1) := by
  have splitEntry (i j : Fin n) : f i j =
      (if j = i then f i i else 0) + (if i < j then f i j else 0) +
      (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, h.ne']
    · simp
    · simp [h, h.not_gt, h.ne]
  have splitAdd (i j : Fin n) :
      (if i < j then f i j + f j i else 0) =
      (if i < j then f i j else 0) + (if i < j then f j i else 0) := by
    by_cases h : i < j <;> simp [h]
  calc
    _ = ∑ i, ∑ j, ((if j = i then f i i else 0) + (if i < j then f i j else 0) +
          (if j < i then f i j else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => splitEntry i j
    _ = _ := by
      rw [edge_sum (fun i j => f i j + f j i)]
      simp only [splitAdd, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => if j < i then f i j else 0)]
      simp [add_assoc]

private def mod42 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
private def mod84 : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)
private def bit4 (b : Bool) : ZMod 4 := if b then 1 else 0

private theorem mod_bit4 (b : Bool) : mod42 (bit4 b) = b2z b := by
  cases b <;> decide

private def quad {n : ℕ} (d : Edge n → ZMod 4) (x : Cube n) : ZMod 4 :=
  ∑ e, if x e.val.1 = true ∧ x e.val.2 = true then d e else 0

private theorem carry_eq_quad {n : ℕ} (c : Fin n → Fin n → ZMod 4) (x : Cube n) :
    carryQuadSum c x = quad (fun e => c e.val.1 e.val.2) x := by
  unfold carryQuadSum quad
  rw [edge_sum (fun i j => if x i = true ∧ x j = true then c i j else 0)]
  simp only [← ite_and]

private theorem quad_sum {n : ℕ} [Fintype α] (d : α → Edge n → ZMod 4) (x : Cube n) :
    quad (fun e => ∑ k, d k e) x = ∑ k, quad (d k) x := by
  unfold quad
  rw [Finset.sum_comm (f := fun k (e : Edge n) =>
    if x e.val.1 = true ∧ x e.val.2 = true then d k e else 0)]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : x e.val.1 = true ∧ x e.val.2 = true <;> simp [h]

private theorem quad_gate {n : ℕ} (b : Bool) (d : Edge n → ZMod 4) (x : Cube n) :
    quad (fun e => if b then d e else 0) x = if b then quad d x else 0 := by
  cases b <;> simp [quad]

private def diagCoeff {n : ℕ} (u : Cube n) (e : Edge n) : ZMod 4 :=
  bit4 (u e.val.1) * bit4 (u e.val.2)

private def crossCoeff {n : ℕ} (u v : Cube n) (e : Edge n) : ZMod 4 :=
  bit4 (u e.val.1) * bit4 (v e.val.2) + bit4 (v e.val.1) * bit4 (u e.val.2)

private def diagRead (z : ZMod 8) : ZMod 4 := z.val.choose 2
private def crossRead (u v uv : ZMod 8) : ZMod 4 := mod84 u * mod84 v - mod84 uv

private theorem diagonal_read {n : ℕ} (u x : Cube n) :
    diagRead (cyclicLinMod8 u x) = quad (diagCoeff u) x := by
  let P (i : Fin n) := u i = true ∧ x i = true
  let w := (Finset.univ.filter P).card
  have hw : cyclicLinMod8 u x = (w : ZMod 8) := by
    exact (Finset.natCast_card_filter P Finset.univ).symm
  have hc : (((w % 8).choose 2 : ℕ) : ZMod 4) = (w.choose 2 : ZMod 4) := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
    exact (choose_residue 4 2 (by intro j hj; interval_cases j <;> decide) w 2 le_rfl).symm
  rw [hw, diagRead, ZMod.val_natCast, hc]
  change (pick P 2 : ZMod 4) = _
  rw [pick_two]
  unfold quad diagCoeff
  rw [edge_sum (fun i j => if x i = true ∧ x j = true then bit4 (u i) * bit4 (u j) else 0)]
  have bits (a b : Bool) : bit4 a * bit4 b = (if a = true ∧ b = true then 1 else 0) := by
    cases a <;> cases b <;> decide
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, P, bits,
    ← ite_and, and_assoc, and_left_comm, and_comm]

private theorem linear_read {n : ℕ} (u x : Cube n) :
    mod84 (cyclicLinMod8 u x) = ∑ i, bit4 (u i) * bit4 (x i) := by
  rw [cyclicLinMod8, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases u i <;> cases x i <;> decide

private theorem cross_read {n : ℕ} (u v x : Cube n) :
    crossRead (cyclicLinMod8 u x) (cyclicLinMod8 v x)
        (cyclicLinMod8 (fun i => u i && v i) x) = quad (crossCoeff u v) x := by
  let f (i j : Fin n) := (bit4 (u i) * bit4 (x i)) * (bit4 (v j) * bit4 (x j))
  have prodEq : (∑ i, bit4 (u i) * bit4 (x i)) * (∑ j, bit4 (v j) * bit4 (x j)) =
      ∑ i, ∑ j, f i j := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, f]
  have diag (i : Fin n) : f i i = bit4 (u i && v i) * bit4 (x i) := by
    dsimp only [f]
    cases u i <;> cases v i <;> cases x i <;> decide
  simp only [crossRead, linear_read, prodEq, square_split f, diag, add_sub_cancel_left]
  unfold quad
  apply Finset.sum_congr rfl
  intro e _
  by_cases hi : x e.val.1 = true <;> by_cases hj : x e.val.2 = true <;>
    simp [f, bit4, crossCoeff, hi, hj, mul_comm]

private theorem twice_xor (s : Finset α) (f : α → Bool) :
    (if finsetXor s f then (2 : ZMod 4) else 0) = ∑ i ∈ s, if f i then 2 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [finsetXor_insert hi, Finset.sum_insert hi, ← ih]
    cases f i <;> cases finsetXor s f <;> decide

private abbrev CarryBound {n : ℕ} (c : Fin n → Fin n → ZMod 4) (b : ℕ) :=
  ∃ (K : ℕ) (u : Fin K → Cube n) (dec : (Fin K → ZMod 8) → ZMod 4) (Q : BoolOp n),
    K ≤ b ∧ HasDegLe 2 Q ∧ ∀ x, carryQuadSum c x =
      dec (fun k => cyclicLinMod8 (u k) x) + (if Q x then (2 : ZMod 4) else 0)

/- After lifting the binary coefficients, every remaining edge contributes zero or two. -/
private theorem assemble {n b : ℕ} [Fintype α] [Fintype β]
    (c : Fin n → Fin n → ZMod 4) (vectors : α → Cube n)
    (readout : β → (α → ZMod 8) → ZMod 4) (coeff : β → Edge n → ZMod 4)
    (budget : Fintype.card α ≤ b)
    (reads : ∀ k x, readout k (fun l => cyclicLinMod8 (vectors l) x) = quad (coeff k) x)
    (parity : ∀ e : Edge n, (∑ k, mod42 (coeff k e)) = mod42 (c e.val.1 e.val.2)) :
    CarryBound c b := by
  classical
  let d (e : Edge n) := ∑ k, coeff k e
  let remn (e : Edge n) := c e.val.1 e.val.2 - d e
  have even (e : Edge n) : mod42 (remn e) = 0 := by
    simp only [remn, d, map_sub, map_sum, parity, sub_self]
  have classify : ∀ z : ZMod 4, mod42 z = 0 → z = (if z = 2 then 2 else 0) := by decide
  have point (e : Edge n) : c e.val.1 e.val.2 = d e + (if remn e = 2 then 2 else 0) := by
    calc
      _ = d e + remn e := by dsimp [remn]; abel
      _ = _ := congrArg (d e + ·) (classify _ (even e))
  let term (e : Edge n) (x : Cube n) := if remn e = 2 then x e.val.1 && x e.val.2 else false
  let Q (x : Cube n) := finsetXor Finset.univ (fun e => term e x)
  have degQ : HasDegLe 2 Q := by
    apply degree_finsetXor Finset.univ term
    intro e _
    by_cases h : remn e = 2
    · simpa only [term, h, ite_true] using
        (degree_mul (degree_var e.val.1) (degree_var e.val.2))
    · simpa only [term, h, ite_false] using (degree_false (n := n) (d := 2))
  let equiv := Fintype.equivFin α
  refine ⟨Fintype.card α, fun k => vectors (equiv.symm k),
    fun vals => ∑ k, readout k (fun l => vals (equiv l)), Q, budget, degQ, ?_⟩
  intro x
  simp only [Equiv.symm_apply_apply, reads, ← quad_sum]
  change carryQuadSum c x = quad d x + (if finsetXor Finset.univ (fun e => term e x) then 2 else 0)
  rw [carry_eq_quad, twice_xor]
  unfold quad
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases active : x e.val.1 = true ∧ x e.val.2 = true
  · obtain ⟨hi, hj⟩ := active
    by_cases hr : remn e = 2 <;> simpa [term, hi, hj, hr] using point e
  · have hz : (x e.val.1 && x e.val.2) = false := by
      cases hi : x e.val.1 <;> cases hj : x e.val.2
      · rfl
      · rfl
      · rfl
      · exact False.elim (active ⟨hi, hj⟩)
    simp [active, term, hz]

private def carryMatrix {n : ℕ} (c : Fin n → Fin n → ZMod 4) :
    Matrix (Fin n) (Fin n) (ZMod 2) := fun i j =>
  b2z (decide (i ≠ j) && decide ((if i < j then c i j else c j i).val % 2 = 1))

private theorem carryMatrix_symm {n : ℕ} (c : Fin n → Fin n → ZMod 4) (i j : Fin n) :
    carryMatrix c i j = carryMatrix c j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [carryMatrix, h, h.not_gt, h.ne, h.ne']
  · rfl
  · simp [carryMatrix, h, h.not_gt, h.ne, h.ne']

private theorem carryMatrix_upper {n : ℕ} (c : Fin n → Fin n → ZMod 4) {i j : Fin n}
    (h : i < j) : carryMatrix c i j = mod42 (c i j) := by
  have bit : ∀ z : ZMod 4, b2z (decide (z.val % 2 = 1)) = mod42 z := by decide
  simp [carryMatrix, h, h.ne, bit]

private theorem carry_form {n : ℕ} (c : Fin n → Fin n → ZMod 4) :
    carryBinForm c = toForm2 (matBilin (carryMatrix c)) := by
  funext xs
  apply b2z_inj
  simp only [carryBinForm, toForm2, matBilin, b2z_z2b, b2z_finsetXor,
    Fintype.sum_prod_type, cubeToVec, carryMatrix, b2z_and]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem carry_alternates {n : ℕ} (c : Fin n → Fin n → ZMod 4) (x : Cube n) :
    matBilin (carryMatrix c) x x = false := by
  let f (i j : Fin n) := cubeToVec x i * carryMatrix c i j * cubeToVec x j
  have diag (i : Fin n) : f i i = 0 := by simp [f, carryMatrix]
  have cancel (i j : Fin n) : f i j + f j i = 0 := by
    have h : f j i = f i j := by
      dsimp [f]
      rw [carryMatrix_symm c j i]
      ring
    rw [h, CharTwo.add_self_eq_zero]
  change z2b (∑ i, ∑ j, f i j) = false
  rw [square_split]
  simp only [diag, cancel, Finset.sum_const_zero, add_zero]
  decide

private theorem recover_form {n : ℕ} (T : (Fin 2 → Cube n) → Bool) :
    toForm2 (ofForm2 T) = T := by
  funext xs
  apply congrArg T
  funext i
  fin_cases i <;> rfl

private theorem completion {n a : ℕ} (c : Fin n → Fin n → ZMod 4)
    (h : HasEssentialPRLe a (carryBinForm c)) :
    ∃ M : Matrix (Fin n) (Fin n) (ZMod 2), M.rank ≤ a ∧ M.transpose = M ∧
      ∀ i j, i ≠ j → M i j = carryMatrix c i j := by
  obtain ⟨T, hm, hp, he⟩ := h
  have hb : IsBilin (ofForm2 T) := (isMultilinearForm_toForm2_iff _).mp (by rwa [recover_form])
  let M := bilinMatrix (ofForm2 T)
  have agree (i j : Fin n) (hij : i ≠ j) : M i j = carryMatrix c i j := by
    let idx : Fin 2 → Fin n := ![i, j]
    have inj : Function.Injective idx := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp_all [idx, Ne.symm hij]
    have args : (fun k => stdBasis (idx k)) = ![stdBasis i, stdBasis j] := by
      funext k
      fin_cases k <;> rfl
    have hval := he idx inj
    rw [args, carry_form] at hval
    change T ![stdBasis i, stdBasis j] = matBilin (carryMatrix c) (stdBasis i) (stdBasis j) at hval
    simpa only [M, bilinMatrix, ofForm2, matBilin_basis, b2z_z2b] using congrArg b2z hval
  refine ⟨M, (hasPartitionRankLe_toForm2_iff_rank_le hb).mp (by rwa [recover_form]), ?_, agree⟩
  ext i j
  change M j i = M i j
  by_cases h : i = j
  · subst j
    rfl
  · rw [agree j i (Ne.symm h), agree i j h, carryMatrix_symm]

private theorem essential_carry {n a : ℕ} (c : Fin n → Fin n → ZMod 4)
    (h : HasEssentialPRLe a (carryBinForm c)) : CarryBound c (a + a * (a - 1) / 2) := by
  classical
  obtain ⟨M, hm, hs, agree⟩ := completion c h
  obtain ⟨r, u, S, hr, symmS, factor⟩ := symmetric_UMUt_decomp M hs
  let vectors : Fin r ⊕ Edge r → Cube n := Sum.elim u
    (fun e i => u e.val.1 i && u e.val.2 i)
  let readout : Fin r ⊕ Edge r → ((Fin r ⊕ Edge r) → ZMod 8) → ZMod 4 := Sum.elim
    (fun p vals => if S p p then diagRead (vals (.inl p)) else 0)
    (fun e vals => if S e.val.1 e.val.2 then
      crossRead (vals (.inl e.val.1)) (vals (.inl e.val.2)) (vals (.inr e)) else 0)
  let coeff : Fin r ⊕ Edge r → Edge n → ZMod 4 := Sum.elim
    (fun p e => if S p p then diagCoeff (u p) e else 0)
    (fun t e => if S t.val.1 t.val.2 then crossCoeff (u t.val.1) (u t.val.2) e else 0)
  apply assemble c vectors readout coeff
  · have hle : r ≤ a := by simpa only [hr] using hm
    simpa only [Fintype.card_sum, Fintype.card_fin, card_edge, ← Nat.choose_two_right] using
      (show r + r.choose 2 ≤ a + a.choose 2 from Nat.add_le_add hle (Nat.choose_le_choose 2 hle))
  · intro k x
    cases k with
    | inl p =>
      change (if S p p then diagRead (cyclicLinMod8 (u p) x) else 0) =
        quad (fun e => if S p p then diagCoeff (u p) e else 0) x
      rw [quad_gate, diagonal_read]
    | inr t =>
      change (if S t.val.1 t.val.2 then crossRead (cyclicLinMod8 (u t.val.1) x)
        (cyclicLinMod8 (u t.val.2) x) (cyclicLinMod8 (fun i => u t.val.1 i && u t.val.2 i) x)
        else 0) =
        quad (fun e => if S t.val.1 t.val.2 then crossCoeff (u t.val.1) (u t.val.2) e else 0) x
      rw [quad_gate, cross_read]
  · intro e
    let f (p q : Fin r) := b2z (S p q && u p e.val.1 && u q e.val.2)
    have dg (p : Fin r) : mod42 (coeff (.inl p) e) = f p p := by
      cases hS : S p p <;> simp [coeff, f, hS, diagCoeff, mod_bit4]
    have cr (t : Edge r) : mod42 (coeff (.inr t) e) =
        f t.val.1 t.val.2 + f t.val.2 t.val.1 := by
      have rev := symmS t.val.2 t.val.1
      cases hS : S t.val.1 t.val.2 <;>
        simp [coeff, f, rev, hS, crossCoeff, mod_bit4]
    calc
      _ = (∑ p, f p p) + ∑ t : Edge r, (f t.val.1 t.val.2 + f t.val.2 t.val.1) := by
        rw [Fintype.sum_sum_type]
        simp only [dg, cr]
      _ = ∑ p, ∑ q, f p q := (square_split f).symm
      _ = M e.val.1 e.val.2 := (factor _ _).symm
      _ = mod42 (c e.val.1 e.val.2) :=
        (agree _ _ e.property.ne).trans (carryMatrix_upper c e.property)

private theorem alternating_carry {n s : ℕ} (c : Fin n → Fin n → ZMod 4)
    (h : HasPartitionRankLe (2 * s) (carryBinForm c)) : CarryBound c (3 * s) := by
  classical
  let B := matBilin (carryMatrix c)
  have bilin : IsBilin B := isBilin_matBilin _
  have rankBound := (hasPartitionRankLe_toForm2_iff_rank_le bilin).mp
    (show HasPartitionRankLe (2 * s) (toForm2 B) from carry_form c ▸ h)
  obtain ⟨r, u, v, hr, decomp⟩ := alternating_symplectic_decomp B bilin (carry_alternates c)
  let vectors : Fin r ⊕ (Fin r ⊕ Fin r) → Cube n := Sum.elim u
    (Sum.elim v (fun k i => u k i && v k i))
  let readout (k : Fin r) (vals : (Fin r ⊕ (Fin r ⊕ Fin r)) → ZMod 8) :=
    crossRead (vals (.inl k)) (vals (.inr (.inl k))) (vals (.inr (.inr k)))
  apply assemble c vectors readout (fun k => crossCoeff (u k) (v k))
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · intro k x
    exact cross_read (u k) (v k) x
  · intro e
    have he := congrArg b2z (decomp (stdBasis e.val.1) (stdBasis e.val.2))
    simp only [B, matBilin_basis, b2z_z2b, b2z_finsetXor, b2z_xor, b2z_and,
      dotF2_stdBasis_right] at he
    rw [← carryMatrix_upper c e.property]
    simpa only [crossCoeff, map_add, map_mul, mod_bit4] using he.symm

theorem lem_eliminate_carry : LemEliminateCarryStmt :=
  ⟨fun _ _ c h => essential_carry c h, fun _ _ c h => alternating_carry c h⟩

end PCSP45.Quartic
