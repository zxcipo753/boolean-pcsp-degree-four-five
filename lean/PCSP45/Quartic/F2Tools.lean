module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.List.FinRange
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

@[expose] public section

namespace PCSP45.Quartic

open PCSP45.SpecGate PCSP45.Contracts
open scoped BigOperators

variable {α β : Type*}

def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

def z2b (z : ZMod 2) : Bool := decide (z = 1)

@[simp] theorem b2z_false : b2z false = 0 := rfl
@[simp] theorem b2z_true : b2z true = 1 := rfl

@[simp] theorem z2b_b2z (b : Bool) : z2b (b2z b) = b := by cases b <;> decide

@[simp] theorem b2z_z2b : ∀ z : ZMod 2, b2z (z2b z) = z := by decide

theorem b2z_inj : Function.Injective b2z := fun _ _ h => by
  simpa only [z2b_b2z] using congrArg z2b h

@[simp] theorem b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

@[simp] theorem b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

private theorem b2z_parity (k : ℕ) : b2z (decide (k % 2 = 1)) = k := by
  rw [← ZMod.natCast_mod k 2]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

theorem b2z_finsetXor (s : Finset α) (f : α → Bool) :
    b2z (finsetXor s f) = ∑ a ∈ s, b2z (f a) := by
  rw [finsetXor, b2z_parity]
  calc
    _ = ∑ _a ∈ s.filter (fun a => f a = true), (1 : ZMod 2) := by simp
    _ = _ := by simp only [Finset.sum_filter, b2z]

@[simp] theorem finsetXor_empty (f : α → Bool) : finsetXor ∅ f = false := by
  apply b2z_inj
  simp [b2z_finsetXor]

@[simp] theorem finsetXor_singleton (a : α) (f : α → Bool) :
    finsetXor {a} f = f a := by
  apply b2z_inj
  simp [b2z_finsetXor]

theorem finsetXor_insert [DecidableEq α] {s : Finset α} {a : α} (ha : a ∉ s)
    (f : α → Bool) : finsetXor (insert a s) f = xor (f a) (finsetXor s f) := by
  apply b2z_inj
  simp [b2z_finsetXor, ha]

theorem finsetXor_union [DecidableEq α] {s t : Finset α} (h : Disjoint s t)
    (f : α → Bool) : finsetXor (s ∪ t) f = xor (finsetXor s f) (finsetXor t f) := by
  apply b2z_inj
  simp only [b2z_finsetXor, b2z_xor, Finset.sum_union h]

theorem finsetXor_xor (s : Finset α) (f g : α → Bool) :
    finsetXor s (fun i => xor (f i) (g i)) = xor (finsetXor s f) (finsetXor s g) := by
  apply b2z_inj
  simp only [b2z_finsetXor, b2z_xor, Finset.sum_add_distrib]

theorem finsetXor_comm (s : Finset α) (t : Finset β) (f : α → β → Bool) :
    finsetXor s (fun i => finsetXor t (f i)) =
      finsetXor t (fun j => finsetXor s (fun i => f i j)) := by
  apply b2z_inj
  simp only [b2z_finsetXor]
  exact Finset.sum_comm

@[simp] theorem finsetXor_const_false (s : Finset α) :
    finsetXor s (fun _ => false) = false := by
  apply b2z_inj
  simp [b2z_finsetXor]

theorem finsetXor_congr {s : Finset α} {f g : α → Bool}
    (h : ∀ a ∈ s, f a = g a) : finsetXor s f = finsetXor s g := by
  apply b2z_inj
  simpa only [b2z_finsetXor] using Finset.sum_congr rfl (fun a ha => congrArg b2z (h a ha))

theorem finsetXor_eq_false_of_all_false {s : Finset α} {f : α → Bool}
    (h : ∀ a ∈ s, f a = false) : finsetXor s f = false :=
  (finsetXor_congr h).trans (finsetXor_const_false s)

theorem finsetXor_and_left (s : Finset α) (b : Bool) (f : α → Bool) :
    finsetXor s (fun i => b && f i) = (b && finsetXor s f) := by
  apply b2z_inj
  simp only [b2z_finsetXor, b2z_and, Finset.mul_sum]

theorem finsetXor_and_right (s : Finset α) (f : α → Bool) (b : Bool) :
    finsetXor s (fun i => f i && b) = (finsetXor s f && b) := by
  apply b2z_inj
  simp only [b2z_finsetXor, b2z_and, Finset.sum_mul]

theorem finsetXor_bij {s : Finset α} {t : Finset β} {f : α → Bool} {g : β → Bool}
    (i : ∀ a ∈ s, β) (hi : ∀ a ha, i a ha ∈ t)
    (hinj : ∀ a ha b hb, i a ha = i b hb → a = b)
    (hsurj : ∀ b ∈ t, ∃ a, ∃ ha : a ∈ s, i a ha = b)
    (h : ∀ a ha, f a = g (i a ha)) : finsetXor s f = finsetXor t g := by
  apply b2z_inj
  simpa only [b2z_finsetXor] using
    Finset.sum_bij i hi hinj hsurj (fun a ha => congrArg b2z (h a ha))

theorem finsetXor_ite_eq [DecidableEq α] (s : Finset α) (a₀ : α) (f : α → Bool) :
    finsetXor s (fun a => if a = a₀ then f a else false) =
      if a₀ ∈ s then f a₀ else false := by
  apply b2z_inj
  simp only [b2z_finsetXor, apply_ite b2z, b2z_false, Finset.sum_ite_eq']

theorem finsetXor_filter (s : Finset α) (p : α → Prop) [DecidablePred p] (f : α → Bool) :
    finsetXor (s.filter p) f = finsetXor s (fun a => if p a then f a else false) := by
  apply b2z_inj
  simp only [b2z_finsetXor, Finset.sum_filter, apply_ite b2z, b2z_false]

abbrev Vec (n : ℕ) := Fin n → ZMod 2

def cubeToVec {n : ℕ} (x : Cube n) : Vec n := fun i => b2z (x i)
def vecToCube {n : ℕ} (v : Vec n) : Cube n := fun i => z2b (v i)

@[simp] theorem vecToCube_cubeToVec {n : ℕ} (x : Cube n) : vecToCube (cubeToVec x) = x :=
  funext fun i => z2b_b2z (x i)

@[simp] theorem cubeToVec_vecToCube {n : ℕ} (v : Vec n) : cubeToVec (vecToCube v) = v :=
  funext fun i => b2z_z2b (v i)

@[simp] theorem cubeToVec_vZero {n : ℕ} : cubeToVec (vZero (n := n)) = 0 := rfl

@[simp] theorem cubeToVec_vAdd {n : ℕ} (x y : Cube n) :
    cubeToVec (vAdd x y) = cubeToVec x + cubeToVec y :=
  funext fun i => b2z_xor (x i) (y i)

private theorem cubeToVec_injective {n : ℕ} : Function.Injective (cubeToVec (n := n)) :=
  (show Function.LeftInverse vecToCube cubeToVec from vecToCube_cubeToVec).injective

theorem cubeToVec_stdBasis {n : ℕ} (i : Fin n) :
    cubeToVec (stdBasis i) = fun j => if j = i then 1 else 0 := by
  funext j
  by_cases h : j = i <;> simp [cubeToVec, stdBasis, h]

theorem b2z_dotF2 {n : ℕ} (u v : Cube n) :
    b2z (dotF2 u v) = ∑ i, cubeToVec u i * cubeToVec v i := by
  simp only [dotF2, b2z_finsetXor, b2z_and, cubeToVec]

theorem dotF2_comm {n : ℕ} (u v : Cube n) : dotF2 u v = dotF2 v u := by
  apply b2z_inj
  simp only [b2z_dotF2, mul_comm]

theorem dotF2_vAdd_left {n : ℕ} (u v w : Cube n) :
    dotF2 (vAdd u v) w = xor (dotF2 u w) (dotF2 v w) := by
  apply b2z_inj
  simp only [b2z_dotF2, cubeToVec_vAdd, Pi.add_apply, add_mul, Finset.sum_add_distrib, b2z_xor]

theorem dotF2_vAdd_right {n : ℕ} (u v w : Cube n) :
    dotF2 u (vAdd v w) = xor (dotF2 u v) (dotF2 u w) := by
  simpa only [dotF2_comm u] using dotF2_vAdd_left v w u

@[simp] theorem dotF2_vZero_left {n : ℕ} (u : Cube n) : dotF2 vZero u = false := by
  apply b2z_inj
  simp [b2z_dotF2]

@[simp] theorem dotF2_vZero_right {n : ℕ} (u : Cube n) : dotF2 u vZero = false := by
  rw [dotF2_comm, dotF2_vZero_left]

@[simp] theorem dotF2_stdBasis_left {n : ℕ} (i : Fin n) (u : Cube n) :
    dotF2 (stdBasis i) u = u i := by
  apply b2z_inj
  change b2z (dotF2 (stdBasis i) u) = cubeToVec u i
  simp [b2z_dotF2, cubeToVec_stdBasis, ite_mul]

@[simp] theorem dotF2_stdBasis_right {n : ℕ} (u : Cube n) (i : Fin n) :
    dotF2 u (stdBasis i) = u i := by rw [dotF2_comm, dotF2_stdBasis_left]

theorem linear_vZero {n m : ℕ} {A : Cube n → Cube m} (hA : SpecGate.IsLinearMap A) :
    A vZero = vZero := by simpa using hA vZero vZero

def linMapOfMatrix {n m : ℕ} (rows : Fin m → Cube n) (x : Cube n) : Cube m :=
  fun j => dotF2 (rows j) x

theorem isLinearMap_linMapOfMatrix {n m : ℕ} (rows : Fin m → Cube n) :
    SpecGate.IsLinearMap (linMapOfMatrix rows) :=
  fun x y => funext fun j => dotF2_vAdd_right (rows j) x y

def cubeLinearMap {n m : ℕ} {A : Cube n → Cube m} (hA : SpecGate.IsLinearMap A) :
    Vec n →ₗ[ZMod 2] Vec m where
  toFun v := cubeToVec (A (vecToCube v))
  map_add' x y := by
    have h : vecToCube (x + y) = vAdd (vecToCube x) (vecToCube y) := by
      apply cubeToVec_injective
      simp
    rw [h, hA, cubeToVec_vAdd]
  map_smul' c x := by
    have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hc c with rfl | rfl
    · have hz : vecToCube (0 : Vec n) = vZero := by
        simpa only [cubeToVec_vZero] using vecToCube_cubeToVec (vZero (n := n))
      simp [hz, linear_vZero hA]
    · simp

theorem isLinearMap_iff {n m : ℕ} (A : Cube n → Cube m) :
    SpecGate.IsLinearMap A ↔ ∃ L : Vec n →ₗ[ZMod 2] Vec m,
      ∀ x, cubeToVec (A x) = L (cubeToVec x) := by
  constructor
  · exact fun h => ⟨cubeLinearMap h, fun x => by simp [cubeLinearMap]⟩
  · rintro ⟨L, h⟩ x y
    apply cubeToVec_injective
    simp only [h, cubeToVec_vAdd, map_add]

private def supportSet {n : ℕ} (x : Cube n) := Finset.univ.filter (fun i => x i = true)

private theorem indSet_support {n : ℕ} (x : Cube n) : indSet (supportSet x) = x := by
  funext i
  simp [indSet, supportSet]

def monoEval {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : Bool :=
  decide (∀ i ∈ S, x i = true)

@[simp] theorem monoEval_empty {n : ℕ} (x : Cube n) : monoEval ∅ x = true := by
  simp [monoEval]

@[simp] theorem monoEval_singleton {n : ℕ} (i : Fin n) (x : Cube n) :
    monoEval {i} x = x i := by simp [monoEval]

theorem monoEval_union {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    monoEval (S ∪ T) x = (monoEval S x && monoEval T x) := by
  rw [Bool.eq_iff_iff]
  simp [monoEval]
  grind

@[simp] theorem monoEval_indSet {n : ℕ} (S T : Finset (Fin n)) :
    monoEval S (indSet T) = decide (S ⊆ T) := by simp [monoEval, indSet, Finset.subset_iff]

theorem anfCoeff_xor {n : ℕ} (f g : BoolOp n) (S : Finset (Fin n)) :
    anfCoeff (fun x => xor (f x) (g x)) S = xor (anfCoeff f S) (anfCoeff g S) :=
  finsetXor_xor _ _ _

theorem anfCoeff_finsetXor {n : ℕ} (s : Finset α) (f : α → BoolOp n) (S : Finset (Fin n)) :
    anfCoeff (fun x => finsetXor s (fun a => f a x)) S =
      finsetXor s (fun a => anfCoeff (f a) S) := finsetXor_comm _ _ _

@[simp] theorem anfCoeff_false {n : ℕ} (S : Finset (Fin n)) :
    anfCoeff (fun _ => false) S = false := finsetXor_const_false _

theorem anfCoeff_monoEval {n : ℕ} (A S : Finset (Fin n)) :
    anfCoeff (monoEval A) S = decide (S = A) := by
  classical
  have hfilter : (S.powerset.filter (fun t => monoEval A (indSet t) = true)) =
      Finset.Icc A S := by
    ext t
    simp [Finset.mem_Icc, and_comm]
  unfold anfCoeff finsetXor
  rw [hfilter]
  by_cases h : A ⊆ S
  · rw [Finset.card_Icc_finset h]
    by_cases he : S = A
    · simp [he]
    · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm he⟩)
      have hd : S.card - A.card = (S.card - A.card - 1) + 1 := by omega
      rw [hd, pow_succ]
      simp [he]
  · have he : S ≠ A := by rintro rfl; exact h Finset.Subset.rfl
    simp [Finset.Icc_eq_empty h, he]

private def anfSum {n : ℕ} (c : Finset (Fin n) → Bool) (x : Cube n) : Bool :=
  finsetXor Finset.univ (fun S => c S && monoEval S x)

private theorem coeff_anfSum {n : ℕ} (c : Finset (Fin n) → Bool) (S : Finset (Fin n)) :
    anfCoeff (anfSum c) S = c S := by
  unfold anfSum
  rw [anfCoeff_finsetXor]
  calc
    _ = finsetXor Finset.univ (fun t => if t = S then c t else false) := by
      apply finsetXor_congr
      intro t _
      by_cases ht : t = S
      · subst t
        cases c S <;> simp [anfCoeff_monoEval]
      · cases c t <;> simp [ht, Ne.symm ht, anfCoeff_monoEval]
    _ = _ := by rw [finsetXor_ite_eq, ite_eq_left (Finset.mem_univ S)]

theorem anfCoeff_unique {n : ℕ} {f : BoolOp n} {c : Finset (Fin n) → Bool}
    (h : ∀ x, f x = finsetXor Finset.univ (fun S => c S && monoEval S x)) :
    anfCoeff f = c := by
  have he : f = anfSum c := funext h
  rw [he]
  exact funext (coeff_anfSum c)

private theorem anfSum_indSet {n : ℕ} (c : Finset (Fin n) → Bool) (T : Finset (Fin n)) :
    anfSum c (indSet T) = finsetXor T.powerset c := by
  have he : T.powerset = Finset.univ.filter (fun S => S ⊆ T) := by ext; simp
  rw [he, finsetXor_filter]
  apply finsetXor_congr
  intro S _
  by_cases h : S ⊆ T <;> simp [h]

theorem anf_eval {n : ℕ} (f : BoolOp n) (x : Cube n) :
    f x = finsetXor Finset.univ (fun S => anfCoeff f S && monoEval S x) := by
  let c : Finset (Fin n) → Bool := fun T => f (indSet T)
  have h (T : Finset (Fin n)) : anfSum c (indSet T) = anfCoeff f T := anfSum_indSet c T
  calc
    f x = c (supportSet x) := by simp [c, indSet_support]
    _ = anfCoeff (anfSum c) (supportSet x) := (coeff_anfSum c _).symm
    _ = finsetXor (supportSet x).powerset (anfCoeff f) :=
      finsetXor_congr fun T _ => h T
    _ = anfSum (anfCoeff f) (indSet (supportSet x)) := (anfSum_indSet _ _).symm
    _ = _ := by simp only [indSet_support, anfSum]

theorem degree_mono {n d e : ℕ} {f : BoolOp n} (h : d ≤ e) (hf : HasDegLe d f) :
    HasDegLe e f := fun S hS => (hf S hS).trans h

theorem degree_monoEval {n : ℕ} (S : Finset (Fin n)) : HasDegLe S.card (monoEval S) := by
  intro T h
  rw [anfCoeff_monoEval] at h
  exact (congrArg Finset.card (of_decide_eq_true h)).le

theorem degree_false {n d : ℕ} : HasDegLe d (fun _ : Cube n => false) := by
  intro S h
  simp at h

theorem degree_const {n : ℕ} (b : Bool) : HasDegLe 0 (fun _ : Cube n => b) := by
  cases b
  · exact degree_false
  · have he : monoEval (∅ : Finset (Fin n)) = fun _ => true := funext monoEval_empty
    simpa only [he, Finset.card_empty] using degree_monoEval (n := n) ∅

theorem degree_var {n : ℕ} (i : Fin n) : HasDegLe 1 (fun x : Cube n => x i) := by
  have he := funext (monoEval_singleton i)
  simpa only [he, Finset.card_singleton] using degree_monoEval {i}

theorem degree_xor {n d : ℕ} {f g : BoolOp n} (hf : HasDegLe d f) (hg : HasDegLe d g) :
    HasDegLe d (fun x => xor (f x) (g x)) := by
  intro S h
  rw [anfCoeff_xor] at h
  by_cases h₁ : anfCoeff f S = true
  · exact hf S h₁
  · have hz : anfCoeff f S = false := by cases hc : anfCoeff f S <;> simp_all
    exact hg S (by simpa [hz] using h)

theorem degree_finsetXor {n d : ℕ} (s : Finset α) (f : α → BoolOp n)
    (h : ∀ a ∈ s, HasDegLe d (f a)) : HasDegLe d (fun x => finsetXor s (fun a => f a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (degree_false (n := n) (d := d))
  | @insert a s ha ih =>
    simp only [finsetXor_insert ha]
    exact degree_xor (h a (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem degree_dotF2 {n : ℕ} (a : Cube n) : HasDegLe 1 (dotF2 a) := by
  apply degree_finsetXor
  intro i _
  cases a i
  · simpa using (degree_false (n := n) (d := 1))
  · simpa using degree_var i

private theorem degree_induction {n d : ℕ} {f : BoolOp n} (hf : HasDegLe d f)
    (P : BoolOp n → Prop) (hz : P (fun _ => false))
    (hadd : ∀ g h, P g → P h → P (fun x => xor (g x) (h x)))
    (hm : ∀ S : Finset (Fin n), S.card ≤ d → P (monoEval S)) : P f := by
  classical
  have aux (s : Finset (Finset (Fin n))) :
      P (fun x => finsetXor s (fun S => anfCoeff f S && monoEval S x)) := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert S s hS ih =>
      simp only [finsetXor_insert hS]
      cases hc : anfCoeff f S
      · simpa using ih
      · simpa using hadd _ _ (hm S (hf S hc)) ih
  rw [show f = anfSum (anfCoeff f) from funext (anf_eval f)]
  exact aux Finset.univ

theorem degree_mul {n d e : ℕ} {f g : BoolOp n} (hf : HasDegLe d f) (hg : HasDegLe e g) :
    HasDegLe (d + e) (fun x => f x && g x) := by
  apply degree_induction hf (fun a => HasDegLe (d + e) (fun x => a x && g x))
  · simpa using (degree_false (n := n) (d := d + e))
  · intro a b ha hb
    simpa only [Bool.and_xor_distrib_right] using degree_xor ha hb
  · intro S hS
    apply degree_induction hg (fun b => HasDegLe (d + e) (fun x => monoEval S x && b x))
    · simpa using (degree_false (n := n) (d := d + e))
    · intro a b ha hb
      simpa only [Bool.and_xor_distrib_left] using degree_xor ha hb
    · intro T hT
      rw [← funext (monoEval_union S T)]
      exact degree_mono ((Finset.card_union_le S T).trans (Nat.add_le_add hS hT))
        (degree_monoEval (S ∪ T))

theorem elemSym_eq_finsetXor {n : ℕ} (j : ℕ) (x : Cube n) :
    elemSym j x = finsetXor (Finset.univ.powersetCard j) (fun S => monoEval S x) := by
  have h : ((Finset.univ.powersetCard j).filter (fun S => monoEval S x = true)) =
      (supportSet x).powersetCard j := by
    ext S
    simp [Finset.mem_powersetCard, monoEval, supportSet, Finset.subset_iff, and_comm]
  unfold elemSym finsetXor
  apply decide_eq_decide.mpr
  change ((supportSet x).card.choose j % 2 = 1) ↔ _
  rw [h, Finset.card_powersetCard]

theorem degree_elemSym {n j : ℕ} : HasDegLe j (elemSym j (n := n)) := by
  rw [show elemSym j (n := n) = _ from funext (elemSym_eq_finsetXor (n := n) j)]
  exact degree_finsetXor _ _ fun S h =>
    degree_mono (Finset.mem_powersetCard.mp h).2.le (degree_monoEval S)

private theorem additive_dot {n : ℕ} {f : BoolOp n}
    (hf : ∀ x y, f (vAdd x y) = xor (f x) (f y)) (x : Cube n) :
    f x = dotF2 (fun i => f (stdBasis i)) x := by
  have hz : f vZero = false := by simpa using hf vZero vZero
  have h (S : Finset (Fin n)) : f (indSet S) = dotF2 (fun i => f (stdBasis i)) (indSet S) := by
    induction S using Finset.induction_on with
    | empty =>
      have he : indSet (∅ : Finset (Fin n)) = vZero := by funext i; simp [indSet, vZero]
      rw [he, hz, dotF2_vZero_right]
    | @insert i S hi ih =>
      have he : indSet (insert i S) = vAdd (stdBasis i) (indSet S) := by
        funext j
        by_cases hj : j = i <;> simp [indSet, stdBasis, vAdd, hj, hi]
      rw [he, hf, dotF2_vAdd_right, dotF2_stdBasis_right, ih]
  simpa only [indSet_support] using h (supportSet x)

theorem degree_comp_linear {n m d : ℕ} {A : Cube n → Cube m} {f : BoolOp m}
    (hA : SpecGate.IsLinearMap A) (hf : HasDegLe d f) : HasDegLe d (fun x => f (A x)) := by
  have hc (j : Fin m) : HasDegLe 1 (fun x => A x j) := by
    have h (x y : Cube n) := congrFun (hA x y) j
    rw [funext (additive_dot (f := fun x => A x j) h)]
    exact degree_dotF2 _
  have hm (S : Finset (Fin m)) : HasDegLe S.card (fun x => monoEval S (A x)) := by
    induction S using Finset.induction_on with
    | empty => simpa using (degree_const (n := n) true)
    | @insert j S hj ih =>
      have he : insert j S = {j} ∪ S := by simp
      rw [Finset.card_insert_of_notMem hj]
      simp only [he, monoEval_union, monoEval_singleton]
      simpa only [Nat.add_comm 1] using degree_mul (hc j) ih
  exact degree_induction hf (fun g => HasDegLe d (fun x => g (A x))) degree_false
    (fun _ _ => degree_xor) (fun S hS => degree_mono hS (hm S))

private theorem xor_interchange : ∀ a b c d : Bool,
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide

theorem rawDiff_xor {n : ℕ} (h : Cube n) (f g : BoolOp n) :
    rawDiff h (fun x => xor (f x) (g x)) = fun x => xor (rawDiff h f x) (rawDiff h g x) := by
  funext x
  exact xor_interchange ..

theorem rawDiff_comm {n : ℕ} (h k : Cube n) (f : BoolOp n) :
    rawDiff h (rawDiff k f) = rawDiff k (rawDiff h f) := by
  funext x
  simp only [rawDiff, vAdd_assoc, vAdd_comm h k]
  exact xor_interchange ..

@[simp] theorem rawDiff_self {n : ℕ} (h : Cube n) (f : BoolOp n) :
    rawDiff h (rawDiff h f) = fun _ => false := by
  funext x
  simp [rawDiff, Bool.xor_comm]

@[simp] theorem rawDiff_const {n : ℕ} (h : Cube n) (b : Bool) :
    rawDiff h (fun _ => b) = fun _ => false := by funext x; simp [rawDiff]

theorem rawDiff_deg_zero {n : ℕ} (h : Cube n) {f : BoolOp n} (hf : HasDegLe 0 f) :
    rawDiff h f = fun _ => false := by
  apply degree_induction hf (fun g => rawDiff h g = fun _ => false) (rawDiff_const ..)
  · intro a b ha hb
    simp [rawDiff_xor, ha, hb]
  · intro S hS
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    rw [show monoEval (∅ : Finset (Fin n)) = fun _ => true from funext monoEval_empty]
    exact rawDiff_const h true

private theorem monoEval_insert {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (x : Cube n) :
    monoEval (insert i S) x = (x i && monoEval S x) := by
  rw [Bool.eq_iff_iff]
  simp [monoEval]

private theorem degree_diff_mono {n : ℕ} (h : Cube n) (S : Finset (Fin n)) (d : ℕ)
    (hS : S.card ≤ d + 1) : HasDegLe d (rawDiff h (monoEval S)) := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    rw [show monoEval (∅ : Finset (Fin n)) = fun _ => true from funext monoEval_empty,
      rawDiff_const]
    exact degree_false
  | @insert i S hi ih =>
    have hcard : S.card ≤ d := by simpa [hi] using hS
    cases d with
    | zero =>
      have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst S
      have hc : rawDiff h (monoEval (insert i ∅)) = fun _ => h i := by
        funext x
        simp only [rawDiff, monoEval_insert, monoEval_empty, Bool.and_true, vAdd]
        cases x i <;> cases h i <;> rfl
      rw [hc]
      exact degree_const _
    | succ d =>
      let g := monoEval S
      have hc : HasDegLe 1 (fun x : Cube n => xor (x i) (h i)) :=
        degree_xor (degree_var i) (degree_mono (by decide : 0 ≤ 1) (degree_const _))
      have h₁ := degree_mul hc (ih d hcard)
      have h₂ : HasDegLe (d + 1) (fun x => h i && g x) := by
        cases h i
        · simpa using (degree_false (n := n) (d := d + 1))
        · simpa [g] using degree_mono hcard (degree_monoEval S)
      have he : rawDiff h (monoEval (insert i S)) = fun x =>
          xor ((xor (x i) (h i)) && rawDiff h g x) (h i && g x) := by
        funext x
        simp only [rawDiff, monoEval_insert]
        change xor ((xor (x i) (h i)) && g (vAdd x h)) (x i && g x) = _
        generalize g (vAdd x h) = a, g x = b, x i = c, h i = e
        cases a <;> cases b <;> cases c <;> cases e <;> rfl
      rw [he]
      exact degree_xor (by simpa only [Nat.add_comm 1] using h₁) h₂

theorem degree_rawDiff {n d : ℕ} (h : Cube n) {f : BoolOp n} (hf : HasDegLe (d + 1) f) :
    HasDegLe d (rawDiff h f) := by
  apply degree_induction hf (fun g => HasDegLe d (rawDiff h g))
  · simpa using (degree_false (n := n) (d := d))
  · intro a b ha hb
    rw [rawDiff_xor]
    exact degree_xor ha hb
  · exact fun S hS => degree_diff_mono h S d hS

theorem iterDiff_xor {n : ℕ} (s : ℕ) (hs : Fin s → Cube n) (f g : BoolOp n) :
    iterDiff s hs (fun x => xor (f x) (g x)) =
      fun x => xor (iterDiff s hs f x) (iterDiff s hs g x) := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [iterDiff, ih, rawDiff_xor]

theorem polar_xor {n : ℕ} (s : ℕ) (f g : BoolOp n) (hs : Fin s → Cube n) :
    polar s (fun x => xor (f x) (g x)) hs = xor (polar s f hs) (polar s g hs) :=
  congrFun (iterDiff_xor s hs f g) vZero

@[simp] theorem iterDiff_false {n : ℕ} (s : ℕ) (hs : Fin s → Cube n) :
    iterDiff s hs (fun _ => false) = fun _ => false := by
  induction s with
  | zero => rfl
  | succ s ih => rw [iterDiff, ih, rawDiff_const]

theorem polar_finsetXor {n : ℕ} (s : ℕ) (t : Finset α) (f : α → BoolOp n) (hs : Fin s → Cube n) :
    polar s (fun x => finsetXor t (fun i => f i x)) hs = finsetXor t (fun i => polar s (f i) hs) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [polar]
  | @insert i t hi ih => simp only [finsetXor_insert hi, polar_xor, ih]

theorem iterDiff_rawDiff {n : ℕ} (s : ℕ) (xs : Fin s → Cube n) (h : Cube n) (f : BoolOp n) :
    iterDiff s xs (rawDiff h f) = rawDiff h (iterDiff s xs f) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change rawDiff _ (iterDiff s _ (rawDiff h f)) = rawDiff h (rawDiff _ _)
    rw [ih]
    exact rawDiff_comm _ _ _

theorem iterDiff_eq_zero_of_deg_lt {n d s : ℕ} {f : BoolOp n} (hs : Fin s → Cube n)
    (hf : HasDegLe d f) (hlt : d < s) : iterDiff s hs f = fun _ => false := by
  induction s generalizing d f with
  | zero => omega
  | succ s ih =>
    rw [iterDiff, ← iterDiff_rawDiff]
    cases d with
    | zero => rw [rawDiff_deg_zero _ hf, iterDiff_false]
    | succ d =>
      apply ih (d := d)
      · exact degree_rawDiff _ hf
      · omega

theorem polar_eq_zero_of_deg_lt {n d s : ℕ} {f : BoolOp n} (hs : Fin s → Cube n)
    (hf : HasDegLe d f) (hlt : d < s) : polar s f hs = false :=
  congrFun (iterDiff_eq_zero_of_deg_lt hs hf hlt) vZero

theorem iterDiff_comp_linear {n m : ℕ} {A : Cube n → Cube m} (hA : SpecGate.IsLinearMap A)
    (s : ℕ) (xs : Fin s → Cube n) (f : BoolOp m) (x : Cube n) :
    iterDiff s xs (fun y => f (A y)) x = iterDiff s (fun i => A (xs i)) f (A x) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    simp only [iterDiff, rawDiff, ih]
    rw [hA x (xs 0)]

theorem polar_comp_linear {n m : ℕ} {A : Cube n → Cube m} (hA : SpecGate.IsLinearMap A)
    (s : ℕ) (f : BoolOp m) (xs : Fin s → Cube n) :
    polar s (fun x => f (A x)) xs = polar s f (fun i => A (xs i)) := by
  simp only [polar, iterDiff_comp_linear hA, linear_vZero hA]

private theorem iterDiff_fold {n : ℕ} (s : ℕ) (xs : Fin s → Cube n) (f : BoolOp n) :
    iterDiff s xs f = (List.ofFn xs).foldr rawDiff f := by
  induction s with
  | zero => simp [iterDiff]
  | succ s ih => simp only [List.ofFn_succ, List.foldr_cons, iterDiff, ih]

private theorem fold_perm {n : ℕ} {l l' : List (Cube n)} (hp : l.Perm l') (f : BoolOp n) :
    l.foldr rawDiff f = l'.foldr rawDiff f := by
  induction hp with
  | nil => rfl
  | cons a _ ih => exact congrArg (rawDiff a) ih
  | swap _ _ _ => exact rawDiff_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem iterDiff_perm {n s : ℕ} (f : BoolOp n) (xs : Fin s → Cube n) (σ : Equiv.Perm (Fin s)) :
    iterDiff s (fun i => xs (σ i)) f = iterDiff s xs f := by
  rw [iterDiff_fold, iterDiff_fold]
  exact fold_perm (σ.ofFn_comp_perm xs) f

theorem polar_isSymmetric {n s : ℕ} (f : BoolOp n) : IsSymmetricForm (polar s f) :=
  fun σ xs => congrFun (iterDiff_perm f xs σ) vZero

private def otherMode {s : ℕ} (i : Fin (s + 1)) (j : Fin s) : Fin (s + 1) :=
  Equiv.swap 0 i j.succ

private theorem otherMode_ne {s : ℕ} (i : Fin (s + 1)) (j : Fin s) : otherMode i j ≠ i := by
  have h := (Equiv.swap 0 i).injective.ne (Fin.succ_ne_zero j)
  simpa [otherMode] using h

private theorem iterDiff_pick {n s : ℕ} (i : Fin (s + 1)) (xs : Fin (s + 1) → Cube n)
    (f : BoolOp n) : iterDiff (s + 1) xs f =
      rawDiff (xs i) (iterDiff s (fun j => xs (otherMode i j)) f) := by
  rw [← iterDiff_perm f xs (Equiv.swap 0 i)]
  simp only [iterDiff, Equiv.swap_apply_left, otherMode]

private theorem degree_iterDiff {n s d : ℕ} (xs : Fin s → Cube n) {f : BoolOp n}
    (hf : HasDegLe (d + s) f) : HasDegLe d (iterDiff s xs f) := by
  induction s generalizing f with
  | zero => exact hf
  | succ s ih =>
    rw [iterDiff, ← iterDiff_rawDiff]
    apply ih
    exact degree_rawDiff _ hf

theorem polar_isMultilinear {n s : ℕ} {f : BoolOp n} (hf : HasDegLe s f) :
    IsMultilinearForm (polar s f) := by
  cases s with
  | zero => intro i; exact i.elim0
  | succ s =>
    intro i xs u v
    let g := iterDiff s (fun j => xs (otherMode i j)) f
    have hg : HasDegLe 1 g := degree_iterDiff _ (by simpa [Nat.add_comm] using hf)
    have he (h : Cube n) : polar (s + 1) f (Function.update xs i h) = rawDiff h g vZero := by
      have ht : (fun j => Function.update xs i h (otherMode i j)) =
          (fun j => xs (otherMode i j)) := funext fun j => Function.update_of_ne (otherMode_ne i j) _ _
      rw [polar, iterDiff_pick i, Function.update_self, ht]
    have hz := congrFun (rawDiff_deg_zero u (degree_rawDiff (d := 0) v hg)) vZero
    simp only [rawDiff, zero_vAdd] at hz
    simp only [he, rawDiff, zero_vAdd]
    revert hz
    generalize g (vAdd u v) = a, g u = b, g v = c, g vZero = e
    decide +revert

theorem polar_isAlternating {n s : ℕ} (f : BoolOp n) (hs : 2 ≤ s) :
    IsAlternatingForm (polar s f) := by
  obtain ⟨s, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  intro xs i j hij he
  let σ := Equiv.swap (0 : Fin (s + 2)) i
  have hσ : σ 0 = i := Equiv.swap_apply_left _ _
  have hn : σ.symm j ≠ 0 := by
    intro h
    have := congrArg σ h
    simp only [Equiv.apply_symm_apply, hσ] at this
    exact hij this.symm
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hn
  have hother : otherMode i k = j := by
    change σ k.succ = j
    rw [hk, Equiv.apply_symm_apply]
  unfold polar
  rw [iterDiff_pick i, iterDiff_pick k, hother, he, rawDiff_self]

theorem finsetXor_powerset_insert [DecidableEq α] {a : α} {S : Finset α} (ha : a ∉ S)
    (f : Finset α → Bool) : finsetXor (insert a S).powerset f =
      xor (finsetXor S.powerset f) (finsetXor S.powerset (fun T => f (insert a T))) := by
  apply b2z_inj
  simp only [b2z_finsetXor, b2z_xor, Finset.sum_powerset_insert ha]

private theorem iterDiff_basis {n s : ℕ} (f : BoolOp n) (idx : Fin s → Fin n)
    (hi : Function.Injective idx) (x : Cube n) :
    iterDiff s (fun i => stdBasis (idx i)) f x =
      finsetXor (Finset.univ.image idx).powerset (fun T => f (vAdd x (indSet T))) := by
  classical
  induction s generalizing x with
  | zero =>
    have hz : indSet (∅ : Finset (Fin n)) = vZero := by funext j; simp [indSet, vZero]
    simp [iterDiff, hz]
  | succ s ih =>
    let t := fun i : Fin s => idx i.succ
    let S := Finset.univ.image t
    have ht : Function.Injective t := hi.comp (Fin.succ_injective _)
    have h0 : idx 0 ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i h => Fin.succ_ne_zero i (hi h)
    have hS : Finset.univ.image idx = insert (idx 0) S := by
      ext j
      simp [S, t, Fin.exists_fin_succ, eq_comm]
    rw [hS, finsetXor_powerset_insert h0, iterDiff, rawDiff, ih t ht, ih t ht, Bool.xor_comm]
    congr 1
    apply finsetXor_congr
    intro T hT
    have hn : idx 0 ∉ T := fun h => h0 (Finset.mem_powerset.mp hT h)
    have he : vAdd (stdBasis (idx 0)) (indSet T) = indSet (insert (idx 0) T) := by
      funext j
      by_cases hj : j = idx 0 <;> simp [vAdd, stdBasis, indSet, hj, hn]
    rw [vAdd_assoc, he]

theorem polar_stdBasis_eq_anfCoeff {n s : ℕ} {f : BoolOp n} (_hf : HasDegLe s f)
    (idx : Fin s → Fin n) (hi : Function.Injective idx) :
    polar s f (fun i => stdBasis (idx i)) = anfCoeff f (Finset.univ.image idx) := by
  simpa only [polar, anfCoeff, zero_vAdd] using iterDiff_basis f idx hi vZero

theorem hasDegLe_of_polar_eq_zero {n s : ℕ} {f : BoolOp n} (hf : HasDegLe (s + 1) f)
    (h : ∀ xs, polar (s + 1) f xs = false) : HasDegLe s f := by
  intro S hS
  have hle := hf S hS
  by_contra hn
  have he : S.card = s + 1 := by omega
  let e := S.orderEmbOfFin he
  have hh := polar_stdBasis_eq_anfCoeff hf e e.injective
  simp [e, h, hS] at hh

theorem hasDegLe_of_polar_eq {n s : ℕ} {f g : BoolOp n}
    (hf : HasDegLe (s + 1) f) (hg : HasDegLe (s + 1) g) (h : polar (s + 1) f = polar (s + 1) g) :
    HasDegLe s (fun x => xor (f x) (g x)) := by
  apply hasDegLe_of_polar_eq_zero (degree_xor hf hg)
  intro xs
  simp [polar_xor, h]

theorem multilinear_ext_stdBasis {n s : ℕ} {T₁ T₂ : (Fin s → Cube n) → Bool}
    (h₁ : IsMultilinearForm T₁) (h₂ : IsMultilinearForm T₂)
    (h : ∀ idx : Fin s → Fin n, T₁ (fun i => stdBasis (idx i)) = T₂ (fun i => stdBasis (idx i))) :
    T₁ = T₂ := by
  classical
  have aux (S : Finset (Fin s)) (x : Fin s → Cube n)
      (hx : ∀ i ∉ S, ∃ j, x i = stdBasis j) : T₁ x = T₂ x := by
    induction S using Finset.induction_on generalizing x with
    | empty =>
      choose idx hi using fun i => hx i (Finset.notMem_empty i)
      simpa only [funext hi] using h idx
    | @insert i S hi ih =>
      let F (T : (Fin s → Cube n) → Bool) (u : Cube n) := T (Function.update x i u)
      have ha (T : (Fin s → Cube n) → Bool) (ht : IsMultilinearForm T) :
          ∀ u v, F T (vAdd u v) = xor (F T u) (F T v) := ht i x
      have he (j : Fin n) : F T₁ (stdBasis j) = F T₂ (stdBasis j) := by
        apply ih
        intro k hk
        by_cases he : k = i
        · subst k; exact ⟨j, Function.update_self ..⟩
        · rw [Function.update_of_ne he]
          exact hx k (by simp [he, hk])
      have e := (additive_dot (ha T₁ h₁) (x i)).trans <|
        (congrArg (fun v => dotF2 v (x i)) (funext he)).trans (additive_dot (ha T₂ h₂) (x i)).symm
      simpa [F] using e
  exact funext fun x => aux Finset.univ x (by simp)

theorem alternating_ext_stdBasis {n s : ℕ} {T₁ T₂ : (Fin s → Cube n) → Bool}
    (h₁ : IsMultilinearForm T₁) (h₂ : IsMultilinearForm T₂)
    (a₁ : IsAlternatingForm T₁) (a₂ : IsAlternatingForm T₂)
    (h : ∀ idx : Fin s → Fin n, Function.Injective idx →
      T₁ (fun i => stdBasis (idx i)) = T₂ (fun i => stdBasis (idx i))) : T₁ = T₂ := by
  classical
  apply multilinear_ext_stdBasis h₁ h₂
  intro idx
  by_cases hi : Function.Injective idx
  · exact h idx hi
  · simp only [Function.Injective, not_forall] at hi
    obtain ⟨i, j, he, hn⟩ := hi
    exact (a₁ _ i j hn (congrArg stdBasis he)).trans (a₂ _ i j hn (congrArg stdBasis he)).symm

theorem isPartitionRankOne_zero {s : ℕ} {dims : Fin s → ℕ} (hs : 2 ≤ s) :
    IsPartitionRankOne (dims := dims) (fun _ => false) := by
  let i : Fin s := ⟨0, by omega⟩
  let j : Fin s := ⟨1, by omega⟩
  have hij : j ≠ i := by intro h; have := congrArg Fin.val h; simp [i, j] at this
  have hz (S : Finset (Fin s)) : IsMultilinearOn (dims := dims) S (fun _ => false) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  refine ⟨{i}, Finset.singleton_nonempty _, ?_, _, _, hz _, hz _, fun _ => rfl⟩
  intro he
  have hj : j ∈ ({i} : Finset _) := he ▸ Finset.mem_univ _
  simp [hij] at hj

theorem hasPartitionRankLe_zero {s : ℕ} {dims : Fin s → ℕ} (_hs : 2 ≤ s) :
    HasPartitionRankLe (dims := dims) 0 (fun _ => false) :=
  ⟨Fin.elim0, fun j => j.elim0, fun _ => by simp⟩

theorem hasPartitionRankLe_xor {s a b : ℕ} {dims : Fin s → ℕ}
    {F G : ((i : Fin s) → Cube (dims i)) → Bool} (hf : HasPartitionRankLe a F)
    (hg : HasPartitionRankLe b G) : HasPartitionRankLe (a + b) (fun x => xor (F x) (G x)) := by
  obtain ⟨P, hp, he⟩ := hf
  obtain ⟨Q, hq, hf⟩ := hg
  refine ⟨Fin.append P Q, ?_, fun x => ?_⟩
  · exact Fin.addCases (fun i => by simpa using hp i) (fun j => by simpa using hq j)
  · apply b2z_inj
    simp only [he, hf, b2z_xor, b2z_finsetXor, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem hasPartitionRankLe_mono {s a b : ℕ} {dims : Fin s → ℕ}
    {F : ((i : Fin s) → Cube (dims i)) → Bool} (hs : 2 ≤ s) (hab : a ≤ b)
    (hf : HasPartitionRankLe a F) : HasPartitionRankLe b F := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hz : HasPartitionRankLe (dims := dims) k (fun _ => false) :=
    ⟨fun _ _ => false, fun _ => isPartitionRankOne_zero hs, fun _ => (finsetXor_const_false _).symm⟩
  simpa using hasPartitionRankLe_xor hf hz

theorem hasPartitionRankLe_finsetXor {s k : ℕ} {dims : Fin s → ℕ}
    (r : Fin k → ℕ) (T : Fin k → ((i : Fin s) → Cube (dims i)) → Bool)
    (h : ∀ j, HasPartitionRankLe (r j) (T j)) :
    HasPartitionRankLe (∑ j, r j) (fun x => finsetXor Finset.univ (fun j => T j x)) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, finsetXor_empty, Finset.sum_empty]
    exact ⟨Fin.elim0, fun j => j.elim0, by simp⟩
  | succ k ih =>
    have he (x : (i : Fin s) → Cube (dims i)) :
        finsetXor Finset.univ (fun j => T j x) =
          xor (T 0 x) (finsetXor Finset.univ (fun j : Fin k => T j.succ x)) := by
      apply b2z_inj
      simp only [b2z_finsetXor, b2z_xor, Fin.sum_univ_succ (fun j => b2z (T j x))]
    simp only [he, Fin.sum_univ_succ r]
    exact hasPartitionRankLe_xor (h 0) (ih _ _ (fun j => h j.succ))

private theorem coeff_weight {n : ℕ} (b : Bool) (f : BoolOp n) (T : Finset (Fin n)) :
    anfCoeff (fun x => b && f x) T = (b && anfCoeff f T) := finsetXor_and_left _ _ _

theorem anfCoeff_mul {n : ℕ} (f g : BoolOp n) (T : Finset (Fin n)) :
    anfCoeff (fun x => f x && g x) T = finsetXor Finset.univ (fun A =>
      finsetXor Finset.univ (fun B => (anfCoeff f A && anfCoeff g B) && decide (T = A ∪ B))) := by
  have he : (fun x => f x && g x) = fun x =>
      finsetXor Finset.univ (fun A => finsetXor Finset.univ (fun B =>
        (anfCoeff f A && anfCoeff g B) && monoEval (A ∪ B) x)) := by
    funext x
    apply b2z_inj
    conv_lhs => rw [anf_eval f x, anf_eval g x]
    simp only [b2z_and, b2z_finsetXor, monoEval_union]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    ring
  rw [he]
  simp only [anfCoeff_finsetXor, coeff_weight, anfCoeff_monoEval]

private def sliceMap {n s : ℕ} (xs : Fin s → Cube n) (t : Cube s) : Cube n :=
  fun j => dotF2 (fun i => xs i j) t

private theorem slice_linear {n s : ℕ} (xs : Fin s → Cube n) : SpecGate.IsLinearMap (sliceMap xs) :=
  isLinearMap_linMapOfMatrix _

private theorem slice_basis {n s : ℕ} (xs : Fin s → Cube n) (i : Fin s) :
    sliceMap xs (stdBasis i) = xs i := funext fun _ => dotF2_stdBasis_right _ _

private theorem slice_coeff {n s k : ℕ} (f : BoolOp n) (xs : Fin s → Cube n)
    (idx : Fin k → Fin s) (hi : Function.Injective idx) :
    anfCoeff (fun t => f (sliceMap xs t)) (Finset.univ.image idx) =
      polar k f (fun j => xs (idx j)) := by
  have h := iterDiff_basis (fun t => f (sliceMap xs t)) idx hi vZero
  simpa only [iterDiff_comp_linear (slice_linear xs), linear_vZero (slice_linear xs),
    slice_basis, zero_vAdd, polar, anfCoeff] using h.symm

private theorem slice_coeff_full {n s : ℕ} (f : BoolOp n) (xs : Fin s → Cube n) :
    anfCoeff (fun t => f (sliceMap xs t)) Finset.univ = polar s f xs := by
  simpa using slice_coeff f xs id Function.injective_id

private theorem top_product_coeff {s d e : ℕ} {f g : BoolOp s} (hf : HasDegLe d f)
    (hg : HasDegLe e g) (hs : d + e = s) :
    anfCoeff (fun t => f t && g t) Finset.univ =
      finsetXor (Finset.univ.powersetCard d) (fun A =>
        anfCoeff f A && anfCoeff g (Finset.univ \ A)) := by
  classical
  have hp : (Finset.univ : Finset (Fin s)).powersetCard d =
      Finset.univ.filter (fun A : Finset (Fin s) => A.card = d) := by ext; simp
  rw [anfCoeff_mul, hp, finsetXor_filter]
  apply finsetXor_congr
  intro A _
  calc
    _ = finsetXor Finset.univ (fun B : Finset (Fin s) =>
        if B = Finset.univ \ A then
          (if A.card = d then anfCoeff f A && anfCoeff g B else false) else false) := by
      apply finsetXor_congr
      intro B _
      by_cases hu : A ∪ B = Finset.univ
      · by_cases hc : (anfCoeff f A && anfCoeff g B) = true
        · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hc
          have hA := hf A ha
          have hB := hg B hb
          have hcard := Finset.card_union_add_card_inter A B
          rw [hu, Finset.card_univ, Fintype.card_fin] at hcard
          have had : A.card = d := by omega
          have dis : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr
            (Finset.card_eq_zero.mp (by omega))
          have he : B = Finset.univ \ A := by
            ext i
            have hm : i ∈ A ∨ i ∈ B := Finset.mem_union.mp (hu.symm ▸ Finset.mem_univ i)
            have hd : i ∈ A → i ∉ B := fun hi => Finset.disjoint_left.mp dis hi
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
            tauto
          rw [ite_eq_left he, ite_eq_left had]
          simp [hu]
        · cases hv : (anfCoeff f A && anfCoeff g B) <;> simp_all
      · have hn : B ≠ Finset.univ \ A := by
          rintro rfl
          exact hu (by ext i; by_cases h : i ∈ A <;> simp [h])
        simp [Ne.symm hu, hn]
    _ = _ := by rw [finsetXor_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- Each complementary pair contributes one product of polars on the two sets of modes. -/
theorem polar_mul_partition_sum {n s d e : ℕ} {G P : BoolOp n} (hG : HasDegLe d G)
    (hP : HasDegLe e P) (hs : d + e = s) (xs : Fin s → Cube n) :
    polar s (fun x => G x && P x) xs =
      finsetXor (Finset.univ.powersetCard d) (fun A : Finset (Fin s) =>
        polar A.card G (fun i => xs (A.orderEmbOfFin rfl i)) &&
        polar (Finset.univ \ A).card P
          (fun i => xs ((Finset.univ \ A).orderEmbOfFin rfl i))) := by
  rw [← slice_coeff_full]
  rw [top_product_coeff (degree_comp_linear (slice_linear xs) hG)
    (degree_comp_linear (slice_linear xs) hP) hs]
  apply finsetXor_congr
  intro A _
  have h (S : Finset (Fin s)) (f : BoolOp n) := slice_coeff f xs (S.orderEmbOfFin rfl)
    (S.orderEmbOfFin rfl).injective
  simpa only [Finset.image_orderEmbOfFin_univ] using congrArg₂ Bool.and (h A G) (h _ P)

theorem polar4_mul_of_lt {n d e : ℕ} {G P : BoolOp n} (hG : HasDegLe d G)
    (hP : HasDegLe e P) (hlt : d + e < 4) (xs : Fin 4 → Cube n) :
    polar 4 (fun x => G x && P x) xs = false := polar_eq_zero_of_deg_lt xs (degree_mul hG hP) hlt

private theorem multilinear_modes {s n : ℕ} (A : Finset (Fin s)) {f : BoolOp n}
    (hf : HasDegLe A.card f) : IsMultilinearOn A (fun xs : Fin s → Cube n =>
      polar A.card f (fun j => xs (A.orderEmbOfFin rfl j))) := by
  let e := A.orderEmbOfFin rfl
  constructor
  · intro x y h
    exact congrArg (polar A.card f) (funext fun j => h _ (A.orderEmbOfFin_mem rfl j))
  · intro i hi x u v
    obtain ⟨j, hj⟩ : i ∈ Set.range e := by
      change i ∈ Set.range (A.orderEmbOfFin rfl)
      rwa [Finset.range_orderEmbOfFin]
    subst i
    have he (w : Cube n) : (fun k => Function.update x (e j) w (e k)) =
        Function.update (fun k => x (e k)) j w := by
      funext k
      by_cases hk : k = j
      · subst k; simp
      · simp [Function.update_of_ne, hk, e.injective.ne hk]
    change polar A.card f (fun k => Function.update x (e j) (vAdd u v) (e k)) =
      xor (polar A.card f (fun k => Function.update x (e j) u (e k)))
        (polar A.card f (fun k => Function.update x (e j) v (e k)))
    rw [he, he, he]
    exact polar_isMultilinear hf j _ u v

theorem hasPartitionRankLe_polar_mul_top {s n d e : ℕ} {G P : BoolOp n} (hd : 1 ≤ d)
    (he : 1 ≤ e) (hs : d + e = s) (hG : HasDegLe d G) (hP : HasDegLe e P) :
    HasPartitionRankLe (s.choose d) (polar s (fun x => G x && P x)) := by
  classical
  let C := (Finset.univ : Finset (Fin s)).powersetCard d
  have hc : C.card = s.choose d := by simp [C]
  let E := (Finset.equivFinOfCardEq hc).symm
  let term (A : Finset (Fin s)) (xs : Fin s → Cube n) :=
    polar A.card G (fun i => xs (A.orderEmbOfFin rfl i)) &&
    polar (Finset.univ \ A).card P (fun i => xs ((Finset.univ \ A).orderEmbOfFin rfl i))
  refine ⟨fun k => term (E k).val, fun k => ?_, fun x => ?_⟩
  · let A := (E k).val
    have ha : A.card = d := (Finset.mem_powersetCard.mp (E k).property).2
    have hb : (Finset.univ \ A).card = e := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, ha]
      omega
    refine ⟨A, Finset.card_pos.mp (by omega), ?_, _, _,
      multilinear_modes A (ha.symm ▸ hG), multilinear_modes _ (hb.symm ▸ hP), fun _ => rfl⟩
    intro hu
    rw [hu, Finset.card_univ, Fintype.card_fin] at ha
    omega
  · rw [polar_mul_partition_sum hG hP hs]
    apply b2z_inj
    simp only [b2z_finsetXor]
    change (∑ A ∈ C, b2z (term A x)) = _
    exact (Finset.sum_coe_sort C (fun A => b2z (term A x))).symm.trans
      (E.sum_comp (fun A => b2z (term A.val x))).symm

theorem hasPartitionRankLe_polar4_mul {n dG dP : ℕ} {G P : BoolOp n} (hd : 1 ≤ dG)
    (he : 1 ≤ dP) (hs : dG + dP ≤ 4) (hG : HasDegLe dG G) (hP : HasDegLe dP P) :
    HasPartitionRankLe 6 (polar 4 (fun x => G x && P x)) := by
  rcases hs.lt_or_eq with h | h
  · rw [funext (polar4_mul_of_lt hG hP h)]
    exact hasPartitionRankLe_mono (by decide) (by decide : 0 ≤ 6) (hasPartitionRankLe_zero (by decide))
  · refine hasPartitionRankLe_mono (s := 4) (by decide) ?_ (hasPartitionRankLe_polar_mul_top hd he h hG hP)
    have hd' : dG ≤ 3 := by omega
    interval_cases dG <;> decide

theorem polar4_mul_quadratics {n : ℕ} {G P : BoolOp n} (hG : HasDegLe 2 G)
    (hP : HasDegLe 2 P) (xs : Fin 4 → Cube n) :
    polar 4 (fun x => G x && P x) xs =
      xor (polar 2 G ![xs 0, xs 1] && polar 2 P ![xs 2, xs 3])
        (xor (polar 2 P ![xs 0, xs 1] && polar 2 G ![xs 2, xs 3])
          (xor (polar 2 G ![xs 0, xs 2] && polar 2 P ![xs 1, xs 3])
            (xor (polar 2 P ![xs 0, xs 2] && polar 2 G ![xs 1, xs 3])
              (xor (polar 2 G ![xs 0, xs 3] && polar 2 P ![xs 1, xs 2])
                (polar 2 P ![xs 0, xs 3] && polar 2 G ![xs 1, xs 2]))))) := by
  let C (f : BoolOp n) := anfCoeff (fun t => f (sliceMap xs t))
  have hp (f : BoolOp n) (i j : Fin 4) (hij : i ≠ j) :
      C f {i, j} = polar 2 f ![xs i, xs j] := by
    let p : Fin 2 → Fin 4 := ![i, j]
    have hi : Function.Injective p := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [p, Ne.symm hij]
    have he : Finset.univ.image p = {i, j} := by ext; simp [p, Fin.exists_fin_two, eq_comm]
    have hx : (fun k => xs (p k)) = ![xs i, xs j] := by funext k; fin_cases k <;> rfl
    simpa only [C, he, hx] using slice_coeff f xs p hi
  have hall : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {2, 3}, {0, 2}, {1, 3}, {0, 3}, {1, 2}} := by decide
  rw [← slice_coeff_full]
  change anfCoeff (fun t => G (sliceMap xs t) && P (sliceMap xs t)) _ = _
  rw [top_product_coeff (degree_comp_linear (slice_linear xs) hG)
    (degree_comp_linear (slice_linear xs) hP) (by decide), hall]
  change finsetXor _ (fun A => C G A && C P (Finset.univ \ A)) = _
  simp (disch := decide) only [finsetXor_insert, finsetXor_singleton,
    show (Finset.univ : Finset (Fin 4)) \ {0, 1} = {2, 3} by decide,
    show (Finset.univ : Finset (Fin 4)) \ {2, 3} = {0, 1} by decide,
    show (Finset.univ : Finset (Fin 4)) \ {0, 2} = {1, 3} by decide,
    show (Finset.univ : Finset (Fin 4)) \ {1, 3} = {0, 2} by decide,
    show (Finset.univ : Finset (Fin 4)) \ {0, 3} = {1, 2} by decide,
    show (Finset.univ : Finset (Fin 4)) \ {1, 2} = {0, 3} by decide,
    hp G 0 1 (by decide), hp P 0 1 (by decide),
    hp G 2 3 (by decide), hp P 2 3 (by decide),
    hp G 0 2 (by decide), hp P 0 2 (by decide),
    hp G 1 3 (by decide), hp P 1 3 (by decide),
    hp G 0 3 (by decide), hp P 0 3 (by decide),
    hp G 1 2 (by decide), hp P 1 2 (by decide)]
  apply b2z_inj
  simp only [b2z_xor, b2z_and]
  ring

def IsBilin {n : ℕ} (B : Cube n → Cube n → Bool) : Prop :=
  (∀ x₁ x₂ y, B (vAdd x₁ x₂) y = xor (B x₁ y) (B x₂ y)) ∧
  (∀ x y₁ y₂, B x (vAdd y₁ y₂) = xor (B x y₁) (B x y₂))

def toForm2 {n : ℕ} (B : Cube n → Cube n → Bool) (xs : Fin 2 → Cube n) : Bool :=
  B (xs 0) (xs 1)

def ofForm2 {n : ℕ} (T : (Fin 2 → Cube n) → Bool) (x y : Cube n) : Bool := T ![x, y]

def bilinMatrix {n : ℕ} (B : Cube n → Cube n → Bool) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => b2z (B (stdBasis i) (stdBasis j))

def matBilin {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (x y : Cube n) : Bool :=
  z2b (∑ i, ∑ j, cubeToVec x i * M i j * cubeToVec y j)

theorem isBilin_matBilin {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : IsBilin (matBilin M) := by
  constructor <;> intro x y z <;> apply b2z_inj <;>
    simp only [matBilin, b2z_xor, b2z_z2b, cubeToVec_vAdd, Pi.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib]

@[simp] theorem matBilin_basis {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    matBilin M (stdBasis i) (stdBasis j) = z2b (M i j) := by
  simp [matBilin, cubeToVec_stdBasis, ite_mul, mul_ite]

@[simp] theorem bilinMatrix_matBilin {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    bilinMatrix (matBilin M) = M := by ext i j; simp [bilinMatrix]

private theorem bilin_ext {n : ℕ} {B C : Cube n → Cube n → Bool} (hb : IsBilin B) (hc : IsBilin C)
    (h : ∀ i j, B (stdBasis i) (stdBasis j) = C (stdBasis i) (stdBasis j)) : B = C := by
  funext x y
  have he (i : Fin n) : B (stdBasis i) y = C (stdBasis i) y := by
    rw [additive_dot (hb.2 (stdBasis i)), additive_dot (hc.2 (stdBasis i)), funext (h i)]
  calc
    B x y = dotF2 (fun i => B (stdBasis i) y) x :=
      additive_dot (f := fun a => B a y) (fun a b => hb.1 a b y) x
    _ = dotF2 (fun i => C (stdBasis i) y) x := congrArg (fun z => dotF2 z x) (funext he)
    _ = C x y := (additive_dot (f := fun a => C a y) (fun a b => hc.1 a b y) x).symm

theorem bilin_eq_matBilin {n : ℕ} {B : Cube n → Cube n → Bool} (hB : IsBilin B) :
    B = matBilin (bilinMatrix B) := bilin_ext hB (isBilin_matBilin _) (by simp [bilinMatrix])

theorem isMultilinearForm_toForm2_iff {n : ℕ} (B : Cube n → Cube n → Bool) :
    IsMultilinearForm (toForm2 B) ↔ IsBilin B := by
  constructor
  · intro h
    constructor
    · intro a b c
      simpa [toForm2, Function.update] using h 0 ![a, c] a b
    · intro a b c
      simpa [toForm2, Function.update] using h 1 ![a, b] b c
  · intro h i xs a b
    fin_cases i
    · simpa [toForm2, Function.update] using h.1 a b (xs 1)
    · simpa [toForm2, Function.update] using h.2 (xs 0) a b

private theorem to_of_form {n : ℕ} (T : (Fin 2 → Cube n) → Bool) : toForm2 (ofForm2 T) = T := by
  funext xs
  apply congrArg T
  funext i
  fin_cases i <;> rfl

private theorem singleton_factor {n : ℕ} (i : Fin 2) {F : (Fin 2 → Cube n) → Bool}
    (h : IsMultilinearOn {i} F) : ∃ a : Cube n, ∀ xs, F xs = dotF2 a (xs i) := by
  let g (x : Cube n) := F (fun _ => x)
  have he (xs : Fin 2 → Cube n) : F xs = g (xs i) :=
    h.1 _ _ (by intro j hj; obtain rfl := Finset.mem_singleton.mp hj; rfl)
  have hg (x y : Cube n) : g (vAdd x y) = xor (g x) (g y) := by
    have ha := h.2 i (Finset.mem_singleton_self i) (fun _ => vZero) x y
    simpa only [he, Function.update_self] using ha
  exact ⟨_, fun xs => (he xs).trans (additive_dot hg _)⟩

private theorem outer_of_rankOne {n : ℕ} {F : (Fin 2 → Cube n) → Bool} (h : IsPartitionRankOne F) :
    ∃ u v : Cube n, ∀ xs, F xs = (dotF2 u (xs 0) && dotF2 v (xs 1)) := by
  obtain ⟨I, hn, ht, A, C, hA, hC, he⟩ := h
  have classify : ∀ I : Finset (Fin 2), I.Nonempty → I ≠ Finset.univ → I = {0} ∨ I = {1} := by
    decide
  rcases classify I hn ht with rfl | rfl
  · rw [show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide] at hC
    obtain ⟨u, hu⟩ := singleton_factor _ hA
    obtain ⟨v, hv⟩ := singleton_factor _ hC
    exact ⟨u, v, fun xs => by rw [he, hu, hv]⟩
  · rw [show (Finset.univ : Finset (Fin 2)) \ {1} = {0} by decide] at hC
    obtain ⟨v, hv⟩ := singleton_factor _ hA
    obtain ⟨u, hu⟩ := singleton_factor _ hC
    exact ⟨u, v, fun xs => by rw [he, hu, hv, Bool.and_comm]⟩

theorem exists_outer_decomp_of_hasPartitionRankLe {n r : ℕ} {B : Cube n → Cube n → Bool}
    (h : HasPartitionRankLe r (toForm2 B)) : ∃ u v : Fin r → Cube n, ∀ x y,
      B x y = finsetXor Finset.univ (fun k => dotF2 (u k) x && dotF2 (v k) y) := by
  obtain ⟨P, hp, he⟩ := h
  choose u v huv using fun k => outer_of_rankOne (hp k)
  exact ⟨u, v, fun x y => (he ![x,y]).trans (finsetXor_congr fun k _ => huv k ![x,y])⟩

private theorem outer_rankOne {n : ℕ} (u v : Cube n) :
    IsPartitionRankOne (fun xs : Fin 2 → Cube n => dotF2 u (xs 0) && dotF2 v (xs 1)) := by
  have h (i : Fin 2) (w : Cube n) : IsMultilinearOn {i} (fun xs : Fin 2 → Cube n => dotF2 w (xs i)) := by
    refine ⟨fun x y he => congrArg _ (he i (Finset.mem_singleton_self i)), ?_⟩
    intro j hj xs a b
    obtain rfl := Finset.mem_singleton.mp hj
    simp only [Function.update_self, dotF2_vAdd_right]
  refine ⟨{0}, by decide, by decide, _, _, h 0 u, ?_, fun _ => rfl⟩
  rw [show (Finset.univ : Finset (Fin 2)) \ {0} = {1} by decide]
  exact h 1 v

/-- The projection onto the column space in basis coordinates. -/
private theorem column_projection {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∃ (U : Matrix (Fin n) (Fin M.rank) (ZMod 2)) (L : Matrix (Fin M.rank) (Fin n) (ZMod 2)),
      U * (L * M) = M := by
  classical
  let W := LinearMap.range M.mulVecLin
  let e : W ≃ₗ[ZMod 2] (Fin M.rank → ZMod 2) := (Module.finBasis (ZMod 2) W).equivFun
  obtain ⟨p, hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let u := W.subtype.comp e.symm.toLinearMap
  let l := e.toLinearMap.comp p
  have he : u.comp (l.comp M.mulVecLin) = M.mulVecLin := by
    apply LinearMap.ext
    intro x
    let w : W := ⟨M.mulVecLin x, ⟨x, rfl⟩⟩
    have h : p (W.subtype w) = w := LinearMap.congr_fun hp w
    change W.subtype (e.symm (e (p (W.subtype w)))) = W.subtype w
    rw [h, e.symm_apply_apply]
  refine ⟨u.toMatrix', l.toMatrix', ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  exact he

private theorem rank_factor_form {n r : ℕ} (U : Matrix (Fin n) (Fin r) (ZMod 2))
    (V : Matrix (Fin r) (Fin n) (ZMod 2)) : HasPartitionRankLe r (toForm2 (matBilin (U * V))) := by
  let u (k : Fin r) := vecToCube (fun i => U i k)
  let v (k : Fin r) := vecToCube (V k)
  let C (x y : Cube n) := finsetXor Finset.univ (fun k => dotF2 (u k) x && dotF2 (v k) y)
  have hc : IsBilin C := by
    constructor <;> intro x y z <;>
      simp only [C, dotF2_vAdd_right, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, finsetXor_xor]
  have he : matBilin (U * V) = C := by
    apply bilin_ext (isBilin_matBilin _) hc
    intro i j
    apply b2z_inj
    simp [C, u, v, b2z_finsetXor, Matrix.mul_apply, vecToCube]
  rw [he]
  exact ⟨_, fun k => outer_rankOne (u k) (v k), fun _ => rfl⟩

theorem hasPartitionRankLe_toForm2_iff_rank_le {n r : ℕ} {B : Cube n → Cube n → Bool}
    (hB : IsBilin B) : HasPartitionRankLe r (toForm2 B) ↔ (bilinMatrix B).rank ≤ r := by
  constructor
  · intro h
    obtain ⟨u, v, he⟩ := exists_outer_decomp_of_hasPartitionRankLe h
    let U : Matrix (Fin n) (Fin r) (ZMod 2) := fun i k => b2z (u k i)
    let V : Matrix (Fin r) (Fin n) (ZMod 2) := fun k j => b2z (v k j)
    have hm : bilinMatrix B = U * V := by
      funext i j
      change b2z (B (stdBasis i) (stdBasis j)) = ∑ k, b2z (u k i) * b2z (v k j)
      rw [he]
      simp only [b2z_finsetXor, b2z_and, dotF2_stdBasis_right]
    rw [hm]
    exact (Matrix.rank_mul_le_left _ _).trans U.rank_le_width
  · intro hr
    obtain ⟨U, L, he⟩ := column_projection (bilinMatrix B)
    apply hasPartitionRankLe_mono (by decide) hr
    have h := rank_factor_form U (L * bilinMatrix B)
    rwa [he, ← bilin_eq_matBilin hB] at h

theorem symmetric_UMUt_decomp {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hsym : M.transpose = M) : ∃ (r : ℕ) (u : Fin r → Cube n) (S : Fin r → Fin r → Bool),
      r = M.rank ∧ (∀ p q, S p q = S q p) ∧
      ∀ i j, M i j = ∑ p : Fin r, ∑ q : Fin r, b2z (S p q && u p i && u q j) := by
  obtain ⟨U, L, hu⟩ := column_projection M
  let D := L * M * L.transpose
  have hd : D.transpose = D := by simp [D, Matrix.transpose_mul, hsym, Matrix.mul_assoc]
  have ht := congrArg Matrix.transpose hu
  simp only [Matrix.transpose_mul, hsym, Matrix.mul_assoc] at ht
  have he : U * (D * U.transpose) = M := by
    simpa only [D, Matrix.mul_assoc, ht] using hu
  refine ⟨M.rank, fun p i => z2b (U i p), fun p q => z2b (D p q), rfl,
    fun p q => congrArg z2b (congrFun (congrFun hd q) p), fun i j => ?_⟩
  have hij := congrFun₂ he.symm i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum] at hij
  rw [hij]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  simp only [b2z_and, b2z_z2b]
  ring

private def pivotResidual {α β : Type*} (M : Matrix α β (ZMod 2)) (i : α) (j : β) :
    Matrix α β (ZMod 2) := fun a b => M a b - M a j * M i b

private theorem pivot_rank {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β (ZMod 2))
    (i : α) (j : β) (hp : M i j = 1) : (pivotResidual M i j).rank + 1 = M.rank := by
  classical
  let W := LinearMap.range M.mulVecLin
  let w : W := ⟨M.col j, Pi.single j 1, M.mulVec_single_one j⟩
  let ev : W →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i).comp W.subtype
  let p := W.subtype - ev.smulRight w.val
  have hw : ev w = 1 := hp
  have hn : w ≠ 0 := fun h => by simp [h] at hw
  have hk : p.ker = Submodule.span (ZMod 2) {w} := by
    ext z
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change z.val - ev z • w.val = 0 ↔ _
    constructor
    · exact fun h => ⟨ev z, Subtype.ext (sub_eq_zero.mp h).symm⟩
    · rintro ⟨c, rfl⟩
      simp [map_smul, hw]
  have hmap : (pivotResidual M i j).mulVecLin = p.comp M.mulVecLin.rangeRestrict := by
    apply LinearMap.ext
    intro x
    funext a
    change (∑ b, (M a b - M a j * M i b) * x b) =
      (∑ b, M a b * x b) - (∑ b, M i b * x b) * M a j
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    ring
  have h := p.finrank_range_add_finrank_ker
  rw [hk, finrank_span_singleton hn] at h
  change Module.finrank (ZMod 2) (LinearMap.range (pivotResidual M i j).mulVecLin) + 1 =
    Module.finrank (ZMod 2) W
  rw [hmap, LinearMap.range_comp_of_range_eq_top p M.mulVecLin.range_rangeRestrict]
  exact h

private theorem matrix_pairs {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hs : ∀ i j, M i j = M j i) (ha : ∀ i, M i i = 0) :
    ∃ (r : ℕ) (u v : Fin r → Vec n), 2 * r = M.rank ∧
      ∀ a b, M a b = ∑ k, (u k a * v k b + v k a * u k b) := by
  classical
  revert hs ha
  induction M using (measure (fun A : Matrix (Fin n) (Fin n) (ZMod 2) => A.rank)).wf.induction with
  | _ M ih
  intro hs ha
  by_cases hz : ∀ i j, M i j = 0
  · have he : M = 0 := funext fun i => funext (hz i)
    exact ⟨0, Fin.elim0, Fin.elim0, by simp [he], by simp [he]⟩
  · simp only [not_forall] at hz
    obtain ⟨i, j, hn⟩ := hz
    have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hij := one _ hn
    let N := pivotResidual M i j
    have hji : N j i = 1 := by
      calc
        N j i = M j i := by simp [N, pivotResidual, ha]
        _ = 1 := (hs j i).trans hij
    let D := pivotResidual N j i
    have hdim : D.rank + 2 = M.rank := by
      have h₁ := pivot_rank M i j hij
      have h₂ := pivot_rank N j i hji
      change D.rank + 1 = N.rank at h₂
      change N.rank + 1 = M.rank at h₁
      omega
    have hd (a b : Fin n) : D a b =
        M a b - M a j * M b i - M a i * M b j := by
      simp only [D, N, pivotResidual, ha, mul_zero, zero_mul, sub_zero]
      rw [hs i b, hs j b]
    have symmD (a b : Fin n) : D a b = D b a := by
      rw [hd, hd, hs a b]
      ring
    have altD (a : Fin n) : D a a = 0 := by
      simp [hd, ha, CharTwo.sub_eq_add, mul_comm]
    have hlt : D.rank < M.rank := by omega
    obtain ⟨r, u, v, hr, he⟩ := ih D hlt symmD altD
    refine ⟨r + 1, Fin.cons (fun a => M a j) u, Fin.cons (fun a => M a i) v,
      by omega, fun a b => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← he, hd]
    ring

theorem alternating_symplectic_decomp {n : ℕ} (B : Cube n → Cube n → Bool) (hB : IsBilin B)
    (halt : ∀ x, B x x = false) : ∃ (r : ℕ) (u v : Fin r → Cube n),
      2 * r = (bilinMatrix B).rank ∧ ∀ x y, B x y = finsetXor Finset.univ (fun k =>
        xor (dotF2 (u k) x && dotF2 (v k) y) (dotF2 (v k) x && dotF2 (u k) y)) := by
  have hs (x y : Cube n) : B x y = B y x := by
    have h := halt (vAdd x y)
    rw [hB.1, hB.2, hB.2, halt, halt] at h
    cases hx : B x y <;> cases hy : B y x <;> simp_all
  obtain ⟨r, u, v, hr, he⟩ := matrix_pairs (bilinMatrix B)
    (fun i j => congrArg b2z (hs _ _)) (fun i => by simp [bilinMatrix, halt])
  let C (x y : Cube n) := finsetXor Finset.univ (fun k => xor
    (dotF2 (vecToCube (u k)) x && dotF2 (vecToCube (v k)) y)
    (dotF2 (vecToCube (v k)) x && dotF2 (vecToCube (u k)) y))
  have hc : IsBilin C := by
    constructor <;> intro x y z <;> unfold C <;>
      simp only [dotF2_vAdd_right, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right,
        finsetXor_xor] <;> exact xor_interchange ..
  have hBC : B = C := by
    apply bilin_ext hB hc
    intro i j
    apply b2z_inj
    simpa only [C, b2z_finsetXor, b2z_xor, b2z_and, dotF2_stdBasis_right, vecToCube,
      b2z_z2b, bilinMatrix] using he i j
  exact ⟨r, fun k => vecToCube (u k), fun k => vecToCube (v k), hr, congrFun₂ hBC⟩

private theorem rank_add_bound {α β : Type*} [Fintype α] [Fintype β]
    (M N : Matrix α β (ZMod 2)) : (M + N).rank ≤ M.rank + N.rank := by
  let U := LinearMap.range M.mulVecLin
  let V := LinearMap.range N.mulVecLin
  have h : LinearMap.range (M + N).mulVecLin ≤ U ⊔ V := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank U V)

private theorem epr_matrix_iff {n k : ℕ} {B : Cube n → Cube n → Bool} :
    HasEssentialPRLe k (toForm2 B) ↔ ∃ M : Matrix (Fin n) (Fin n) (ZMod 2),
      M.rank ≤ k ∧ ∀ i j, i ≠ j → M i j = bilinMatrix B i j := by
  constructor
  · rintro ⟨R, hm, hp, he⟩
    have hb : IsBilin (ofForm2 R) := (isMultilinearForm_toForm2_iff _).mp (by rwa [to_of_form])
    refine ⟨_, (hasPartitionRankLe_toForm2_iff_rank_le hb).mp (by rwa [to_of_form]), ?_⟩
    intro i j hij
    let idx : Fin 2 → Fin n := ![i, j]
    have hi : Function.Injective idx := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [idx, Ne.symm hij]
    have hx : (fun k => stdBasis (idx k)) = ![stdBasis i, stdBasis j] := by
      funext k; fin_cases k <;> rfl
    have hh := he idx hi
    rw [hx] at hh
    exact congrArg b2z hh
  · rintro ⟨M, hk, he⟩
    refine ⟨toForm2 (matBilin M), (isMultilinearForm_toForm2_iff _).mpr (isBilin_matBilin _),
      (hasPartitionRankLe_toForm2_iff_rank_le (isBilin_matBilin _)).mpr (by simpa using hk), ?_⟩
    intro idx hi
    apply b2z_inj
    simpa [toForm2, bilinMatrix] using he (idx 0) (idx 1) (hi.ne (by decide))

private def maskMatrix {n : ℕ} (U : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => if i ∈ U ∨ j ∈ U then 0 else M i j

private theorem patch_rows_cols {n k : ℕ} (U : Finset (Fin n))
    (M R : Matrix (Fin n) (Fin n) (ZMod 2)) (hr : R.rank ≤ k)
    (he : ∀ i j, i ≠ j → R i j = maskMatrix U M i j) :
    ∃ N : Matrix (Fin n) (Fin n) (ZMod 2), N.rank ≤ k + 2 * U.card ∧
      ∀ i j, i ≠ j → N i j = M i j := by
  let A : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => if i ∈ U then M i j else 0
  let C : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j => if i ∉ U ∧ j ∈ U then M i j else 0
  have ha : A.rank ≤ U.card := by
    apply A.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    funext j
    change i ∉ U at hi
    change (if i ∈ U then M i j else 0) = 0
    exact ite_eq_right hi
  have hc : C.rank ≤ U.card := by
    rw [← Matrix.rank_transpose]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro j hj
    funext i
    change j ∉ U at hj
    change (if i ∉ U ∧ j ∈ U then M i j else 0) = 0
    exact ite_eq_right (fun h => hj h.2)
  refine ⟨R + A + C, ?_, fun i j hij => ?_⟩
  · have h₁ := rank_add_bound R A
    have h₂ := rank_add_bound (R + A) C
    omega
  · change R i j + A i j + C i j = M i j
    rw [he i j hij]
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [maskMatrix, A, C, hi, hj]

theorem epr2_restrict_compl {n : ℕ} (B : Cube n → Cube n → Bool) (hB : IsBilin B)
    (U : Finset (Fin n)) (k : ℕ) :
    let B' : Cube n → Cube n → Bool := fun x y =>
      B (fun i => if i ∈ U then false else x i) (fun i => if i ∈ U then false else y i)
    HasEssentialPRLe k (toForm2 B') → HasEssentialPRLe (k + 2 * U.card) (toForm2 B) := by
  dsimp only
  intro h
  obtain ⟨R, hr, he⟩ := epr_matrix_iff.mp h
  apply epr_matrix_iff.mpr
  apply patch_rows_cols U (bilinMatrix B) R hr
  intro i j hij
  rw [he i j hij]
  have hm (a : Fin n) : (fun b => if b ∈ U then false else stdBasis a b) =
      if a ∈ U then vZero else stdBasis a := by
    funext b
    by_cases hb : b = a <;> by_cases ha : a ∈ U <;> by_cases hbu : b ∈ U <;>
      simp_all [vZero, stdBasis]
  have hL (y : Cube n) : B vZero y = false := by simpa using hB.1 vZero vZero y
  have hR (x : Cube n) : B x vZero = false := by simpa using hB.2 x vZero vZero
  simp only [bilinMatrix, hm, maskMatrix]
  split_ifs <;> simp_all

private theorem nonzero_rows {r : ℕ} (M : Matrix (Fin r) (Fin r) (ZMod 2)) (hr : M.rank = r)
    (a : Fin r) : ∃ b, M a b ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ := ((Matrix.mulVec_surjective_iff_rank_eq_card (M := M)).mpr
    (by simpa using hr)) (fun _ => (1 : ZMod 2))
  by_contra! h
  have hh := congrFun hv a
  simp [Matrix.mulVec, dotProduct, h] at hh

private theorem minor_or_completion {n : ℕ} (r : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (∃ p q : Fin r → Fin n, Function.Injective p ∧ Function.Injective q ∧
      (∀ a b, p a ≠ q b) ∧ (M.submatrix p q).rank = r) ∨
    (∃ k < 5 * r, ∃ R : Matrix (Fin n) (Fin n) (ZMod 2), R.rank ≤ k ∧
      ∀ i j, i ≠ j → R i j = M i j) := by
  classical
  induction r generalizing M with
  | zero =>
    left
    exact ⟨Fin.elim0, Fin.elim0, Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _, fun a => a.elim0, Nat.eq_zero_of_le_zero (Matrix.rank_le_width _)⟩
  | succ r ih =>
    by_cases h : ∃ i j, i ≠ j ∧ M i j ≠ 0
    · obtain ⟨i, j, hij, hne⟩ := h
      have one : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
      have hp := one _ hne
      let U : Finset (Fin n) := {i, j}
      let N := pivotResidual M i j
      let D := maskMatrix U N
      rcases ih D with ⟨p, q, hp₁, hq₁, hd, hr⟩ | ⟨k, hk, R, hR, he⟩
      · left
        have pr (a : Fin r) : p a ∉ U := by
          obtain ⟨b, hb⟩ := nonzero_rows _ hr a
          intro ha
          exact hb (by simp [Matrix.submatrix, D, maskMatrix, ha])
        have qr (b : Fin r) : q b ∉ U := by
          obtain ⟨a, ha⟩ := nonzero_rows (D.submatrix p q).transpose
            ((Matrix.rank_transpose _).trans hr) b
          intro hb
          exact ha (by simp [Matrix.transpose, Matrix.submatrix, D, maskMatrix, hb])
        have pi' (a : Fin r) : p a ≠ i ∧ p a ≠ j := by simpa [U] using pr a
        have qj' (b : Fin r) : q b ≠ i ∧ q b ≠ j := by simpa [U] using qr b
        let H := M.submatrix (Fin.cons i p) (Fin.cons j q)
        refine ⟨Fin.cons i p, Fin.cons j q,
          Fin.cons_injective_of_injective (fun ⟨a, ha⟩ => (pi' a).1 ha) hp₁,
          Fin.cons_injective_of_injective (fun ⟨b, hb⟩ => (qj' b).2 hb) hq₁, ?_, ?_⟩
        · intro a b
          refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
          · exact hij
          · exact Ne.symm (qj' _).1
          · exact (pi' _).2
          · exact hd _ _
        · have hh : H 0 0 = 1 := by simpa [H] using hp
          have hrank := pivot_rank H 0 0 hh
          have hsub : (pivotResidual H 0 0).submatrix Fin.succ Fin.succ = D.submatrix p q := by
            ext a b
            simp [pivotResidual, H, D, N, maskMatrix, pr a, qr b, Matrix.submatrix]
          have hle := (pivotResidual H 0 0).rank_submatrix_le (Fin.succ : Fin r → Fin (r + 1)) Fin.succ
          rw [hsub, hr] at hle
          change H.rank = r + 1
          have hmax := H.rank_le_width
          omega
      · right
        obtain ⟨C, hc, hC⟩ := patch_rows_cols U N R hR he
        let E := Matrix.vecMulVec (M.col j) (M.row i)
        refine ⟨k + 2 * U.card + 1, ?_, C + E, ?_, ?_⟩
        · have hcard : U.card = 2 := by simp [U, hij]
          omega
        · have he₁ := Matrix.rank_vecMulVec_le (M.col j) (M.row i)
          have he₂ := rank_add_bound C E
          change E.rank ≤ 1 at he₁
          omega
        · intro a b hab
          change C a b + M a j * M i b = M a b
          rw [hC a b hab]
          exact sub_add_cancel _ _
    · right
      refine ⟨0, by omega, 0, by simp, fun i j hij => ?_⟩
      by_contra hn
      exact h ⟨i, j, hij, Ne.symm hn⟩

theorem order2_schur_disjoint_submatrix {n r : ℕ} (B : Cube n → Cube n → Bool) (_hB : IsBilin B)
    (hepr : ∀ k < 5 * r, ¬ HasEssentialPRLe k (toForm2 B)) :
    ∃ I J : Finset (Fin n), Disjoint I J ∧ I.card = r ∧ J.card = r ∧
      ((bilinMatrix B).submatrix (fun i : I => i.val) (fun j : J => j.val)).rank = r := by
  classical
  rcases minor_or_completion r (bilinMatrix B) with ⟨p, q, hp, hq, hd, hr⟩ | ⟨k, hk, hh⟩
  · let I := Finset.univ.image p
    let J := Finset.univ.image q
    let equivImage (f : Fin r → Fin n) (hf : Function.Injective f) :
        Fin r ≃ (Finset.univ.image f : Finset (Fin n)) :=
      Equiv.ofBijective (fun i => ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun _ _ h => hf (congrArg Subtype.val h), fun ⟨_, hi⟩ => by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
          exact ⟨a, rfl⟩⟩
    refine ⟨I, J, ?_, by simp [I, Finset.card_image_of_injective _ hp],
      by simp [J, Finset.card_image_of_injective _ hq], ?_⟩
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hj
      exact hd a b hb.symm
    · let N := (bilinMatrix B).submatrix (fun i : I => i.val) (fun j : J => j.val)
      let ep := equivImage p hp
      let eq := equivImage q hq
      have hmat : N.submatrix ep eq = (bilinMatrix B).submatrix p q := rfl
      exact (N.rank_submatrix ep eq).symm.trans ((congrArg Matrix.rank hmat).trans hr)
  · exact False.elim (hepr k hk (epr_matrix_iff.mpr hh))

private theorem ker_restrict_le {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod 2) X] [Module (ZMod 2) Y] [Module.Finite (ZMod 2) X]
    (f : X →ₗ[ZMod 2] Y) (U : Submodule (ZMod 2) X) :
    Module.finrank (ZMod 2) (f.comp U.subtype).ker ≤ Module.finrank (ZMod 2) f.ker := by
  let j := (U.subtype.comp (f.comp U.subtype).ker.subtype).codRestrict f.ker
    (fun x => x.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := j)
  intro a b h
  have hv := congrArg (fun z : f.ker => (z : X)) h
  exact Subtype.ext (Subtype.ext hv)

private theorem rank_postcomp_bound {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module (ZMod 2) X] [Module (ZMod 2) Y] [Module (ZMod 2) Z] [Module.Finite (ZMod 2) Y]
    (f : X →ₗ[ZMod 2] Y) (g : Y →ₗ[ZMod 2] Z) :
    Module.finrank (ZMod 2) (LinearMap.range f) ≤ Module.finrank (ZMod 2) (LinearMap.range (g.comp f)) +
      Module.finrank (ZMod 2) g.ker := by
  let p := g.comp (LinearMap.range f).subtype
  have he : g.comp f = p.comp f.rangeRestrict := rfl
  rw [he, LinearMap.range_comp_of_range_eq_top _ f.range_rangeRestrict]
  have h₁ := p.finrank_range_add_finrank_ker
  have h₂ := ker_restrict_le g (LinearMap.range f)
  change Module.finrank (ZMod 2) p.ker ≤ _ at h₂
  omega

noncomputable def restrictedBilin {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β (ZMod 2)) (U : Submodule (ZMod 2) (α → ZMod 2))
    (V : Submodule (ZMod 2) (β → ZMod 2)) : U →ₗ[ZMod 2] Module.Dual (ZMod 2) V :=
  V.dualRestrict.comp (((dotProductEquiv (ZMod 2) β).toLinearMap.comp M.transpose.mulVecLin).comp U.subtype)

theorem rank_restrict_bilin {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β (ZMod 2)) (U : Submodule (ZMod 2) (α → ZMod 2))
    (V : Submodule (ZMod 2) (β → ZMod 2)) :
    M.rank ≤ Module.finrank (ZMod 2) (LinearMap.range (restrictedBilin M U V)) +
      (Fintype.card α - Module.finrank (ZMod 2) U) + (Fintype.card β - Module.finrank (ZMod 2) V) := by
  let L := (dotProductEquiv (ZMod 2) β).toLinearMap.comp M.transpose.mulVecLin
  have hdim : Module.finrank (ZMod 2) (LinearMap.range L) = M.rank := by
    rw [show LinearMap.range L = _ from LinearMap.range_comp _ _, LinearEquiv.finrank_map_eq]
    exact Matrix.rank_transpose M
  have h₁ := L.finrank_range_add_finrank_ker
  have h₂ := (L.comp U.subtype).finrank_range_add_finrank_ker
  have h₃ := ker_restrict_le L U
  have h₄ := rank_postcomp_bound (L.comp U.subtype) V.dualRestrict
  have h₅ := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [V.dualRestrict_ker_eq_dualAnnihilator] at h₄
  rw [hdim, Module.finrank_pi] at h₁
  rw [Module.finrank_pi] at h₅
  change M.rank ≤ Module.finrank (ZMod 2) (LinearMap.range (V.dualRestrict.comp (L.comp U.subtype))) + _ + _
  omega

end PCSP45.Quartic
