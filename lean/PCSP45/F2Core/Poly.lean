module

public import Std
public import PCSP45.Contracts
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.Pairwise

@[expose] public section

/-!
# Boolean polynomials, Fourier analysis and linear algebra on the cube

Coordinate recursion implements the Möbius transform and finite sums. The
comparison lemmas identify these operations with the finite-set definitions.
-/

namespace PCSP45.F2Core

open PCSP45.SpecGate PCSP45.Contracts
open scoped BigOperators

variable {m n d e w u v t c k : ℕ} {α β : Type*}

/-! ## Parity on finite sets -/

private theorem parity_add (a b : ℕ) :
    decide ((a + b) % 2 = 1) = xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) := by
  rw [Nat.add_mod]
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha <;>
    rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb <;>
    simp [ha, hb]

@[simp] theorem finsetXor_empty (f : α → Bool) :
    finsetXor ∅ f = false := by simp [finsetXor]

@[simp] theorem finsetXor_singleton (a : α) (f : α → Bool) :
    finsetXor {a} f = f a := by
  unfold finsetXor
  cases h : f a <;> simp [Finset.filter_singleton, h]

theorem finsetXor_insert [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∉ s) (f : α → Bool) :
    finsetXor (insert a s) f = xor (f a) (finsetXor s f) := by
  unfold finsetXor
  rw [Finset.filter_insert]
  by_cases h : f a = true
  · simp only [h, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (fun hi => ha (Finset.mem_filter.mp hi).1),
      Nat.add_comm _ 1, parity_add]
    rfl
  · have hf : f a = false := by cases hb : f a <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]

@[simp] theorem finsetXor_false (s : Finset α) :
    finsetXor s (fun _ => false) = false := by simp [finsetXor]

theorem finsetXor_congr {s t : Finset α} {f g : α → Bool}
    (hs : s = t) (h : ∀ a ∈ t, f a = g a) : finsetXor s f = finsetXor t g := by
  subst t
  have eqn : s.filter (fun a => f a = true) = s.filter (fun a => g a = true) := by
    ext a
    by_cases ha : a ∈ s
    · simp [ha, h a ha]
    · simp [ha]
  simp only [finsetXor, eqn]

theorem finsetXor_xor (s : Finset α) (f g : α → Bool) :
    finsetXor s (fun a => xor (f a) (g a)) = xor (finsetXor s f) (finsetXor s g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [finsetXor_insert ha, ih]
    cases f a <;> cases g a <;> cases finsetXor s f <;> cases finsetXor s g <;> rfl

theorem finsetXor_union [DecidableEq α] {s t : Finset α} (hd : Disjoint s t) (f : α → Bool) :
    finsetXor (s ∪ t) f = xor (finsetXor s f) (finsetXor t f) := by
  unfold finsetXor
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
  exact parity_add _ _

theorem finsetXor_disjUnion (s t : Finset α) (hd : Disjoint s t) (f : α → Bool) :
    finsetXor (s.disjUnion t hd) f = xor (finsetXor s f) (finsetXor t f) := by
  classical
  rw [Finset.disjUnion_eq_union, finsetXor_union hd]

theorem finsetXor_ite_eq [DecidableEq α] (s : Finset α) (a : α) (f : α → Bool) :
    finsetXor s (fun i => if i = a then f i else false) = if a ∈ s then f a else false := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [finsetXor_insert hb, ih]
    by_cases h : b = a
    · subst b
      simp [hb]
    · simp [h, Ne.symm h]

theorem finsetXor_and_const_left (s : Finset α) (b : Bool) (f : α → Bool) :
    finsetXor s (fun i => b && f i) = (b && finsetXor s f) := by cases b <;> simp

theorem finsetXor_and_const_right (s : Finset α) (f : α → Bool) (b : Bool) :
    finsetXor s (fun i => f i && b) = (finsetXor s f && b) := by cases b <;> simp

theorem finsetXor_comm (s : Finset α) (t : Finset β) (f : α → β → Bool) :
    finsetXor s (fun a => finsetXor t (f a)) =
      finsetXor t (fun b => finsetXor s (fun a => f a b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [finsetXor_insert ha, finsetXor_xor, ih]

theorem finsetXor_equiv (e : α ≃ β) {s : Finset α} {t : Finset β}
    (hst : ∀ a, a ∈ s ↔ e a ∈ t) {f : α → Bool} {g : β → Bool}
    (hfg : ∀ a ∈ s, f a = g (e a)) : finsetXor s f = finsetXor t g := by
  unfold finsetXor
  have hc : (s.filter (fun a => f a = true)).card = (t.filter (fun b => g b = true)).card := by
    apply Finset.card_bij (fun a _ => e a)
    · intro a ha
      obtain ⟨hs, hf⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(hst a).mp hs, (hfg a hs).symm.trans hf⟩
    · exact fun _ _ _ _ he => e.injective he
    · intro b hb
      obtain ⟨ht, hg⟩ := Finset.mem_filter.mp hb
      have hs : e.symm b ∈ s := (hst _).mpr (by simpa using ht)
      exact ⟨e.symm b, Finset.mem_filter.mpr ⟨hs, (hfg _ hs).trans (by simpa using hg)⟩,
        e.apply_symm_apply b⟩
  rw [hc]

theorem finsetXor_bijective [Fintype α] [Fintype β] (e : α → β)
    (he : Function.Bijective e) (f : β → Bool) :
    finsetXor Finset.univ (fun a => f (e a)) = finsetXor Finset.univ f :=
  finsetXor_equiv (Equiv.ofBijective e he) (by simp) (fun _ _ => rfl)

/-! ## Coordinates and Hamming weight -/

def addF (f g : BoolOp m) : BoolOp m := fun x => f x ^^ g x
def mulF (f g : BoolOp m) : BoolOp m := fun x => f x && g x
def cons (b : Bool) (x : Cube m) : Cube (m+1) := Fin.cases b x
def tail (x : Cube (m+1)) : Cube m := fun i => x i.succ

@[simp] theorem cons_zero (b : Bool) (x : Cube m) : cons b x 0 = b := rfl
@[simp] theorem tail_cons (b : Bool) (x : Cube m) : tail (cons b x) = x := by
  funext i
  simp [tail, cons]
@[simp] theorem cons_tail (x : Cube (m+1)) : cons (x 0) (tail x) = x := by
  funext i
  induction i using Fin.cases <;> simp [cons, tail]

theorem cube_zero_unique (x y : Cube 0) : x = y := funext fun i => Fin.elim0 i

def supportList : {m : Nat} → Cube m → List (Fin m)
  | 0, _ => []
  | _+1, x =>
    let t := (supportList (tail x)).map Fin.succ
    if x 0 then 0 :: t else t

def wtRec (x : Cube m) := (supportList x).length
def ind (s : List (Fin m)) : Cube m := fun i => decide (i ∈ s)

@[simp] theorem wtRec_cons (b : Bool) (x : Cube m) :
    wtRec (cons b x) = wtRec x + b.toNat := by cases b <;> simp [wtRec, supportList]

@[simp] theorem mem_supportList (x : Cube m) (i : Fin m) : i ∈ supportList x ↔ x i = true := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    induction i using Fin.cases with
    | zero =>
      cases h : x 0 <;> simp [supportList, h, Fin.succ_ne_zero]
    | succ i =>
      cases h : x 0 <;> simp [supportList, h, ih, tail, Fin.succ_ne_zero]

theorem vZero_cons : (vZero : Cube (m + 1)) = cons false vZero :=
  (cons_tail vZero).symm

theorem vOne_cons : (vOne : Cube (m + 1)) = cons true vOne :=
  (cons_tail vOne).symm

@[simp] theorem wt_cons (b : Bool) (x : Cube m) :
    wt (cons b x) = wt x + b.toNat := by
  unfold wt
  rw [Fin.card_filter_univ_succ]
  cases b <;> simp [cons] <;> congr 1

theorem wt_eq_wtRec (x : Cube m) : wt x = wtRec x := by
  induction m with
  | zero => simp [wt, wtRec, supportList]
  | succ m ih =>
    rw [← cons_tail x, wt_cons, wtRec_cons, ih]

@[simp] theorem wt_vZero : wt (vZero : Cube m) = 0 := by simp [wt, vZero]

@[simp] theorem wt_vOne : wt (vOne : Cube m) = m := by simp [wt, vOne]

theorem wt_mono {x y : Cube m} (h : ∀ i, x i = true → y i = true) : wt x ≤ wt y := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i (Finset.mem_filter.mp hi).2⟩

@[simp] theorem filter_indSet (S : Finset (Fin m)) :
    Finset.univ.filter (fun i => indSet S i = true) = S := by ext i; simp [indSet]

@[simp] theorem wt_indSet (S : Finset (Fin m)) : wt (indSet S) = S.card := by
  simp [wt]

@[simp] theorem indSet_filter (x : Cube m) :
    indSet (Finset.univ.filter (fun i => x i = true)) = x := by
  funext i
  simp [indSet]

def sect (b : Bool) (f : BoolOp (m+1)) : BoolOp m := fun x => f (cons b x)
def diff (f : BoolOp (m+1)) : BoolOp m := addF (sect false f) (sect true f)

/-- Submask parity. A live head bit includes both choices for the submask head. -/
def anfRec : {m : Nat} → BoolOp m → BoolOp m
  | 0, f => f
  | _+1, f => fun s =>
    if s 0 then anfRec (diff f) (tail s) else anfRec (sect false f) (tail s)

@[simp] theorem anf_cons_false (f : BoolOp (m+1)) (s : Cube m) :
    anfRec f (cons false s) = anfRec (sect false f) s := by simp [anfRec]
@[simp] theorem anf_cons_true (f : BoolOp (m+1)) (s : Cube m) :
    anfRec f (cons true s) = anfRec (diff f) s := by simp [anfRec]

theorem anfRec_add (f g : BoolOp m) : anfRec (addF f g) = addF (anfRec f) (anfRec g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext s
    have e : diff (addF f g) = addF (diff f) (diff g) := by
      funext x
      simp only [diff, sect, addF]
      cases f (cons false x) <;> cases g (cons false x) <;>
        cases f (cons true x) <;> cases g (cons true x) <;> rfl
    rw [← cons_tail s]
    cases s 0
    · exact congrFun (ih (sect false f) (sect false g)) _
    · simpa only [anf_cons_true, e, addF] using congrFun (ih (diff f) (diff g)) (tail s)

/-- Summing the squarefree coefficients of all submasks evaluates their polynomial.
Applying the same transform twice recovers the original truth table. -/
theorem anfRec_involution (f : BoolOp m) : anfRec (anfRec f) = f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e₀ : sect false (anfRec f) = anfRec (sect false f) :=
      funext (anf_cons_false f)
    have e₁ : diff (anfRec f) = anfRec (sect true f) := by
      funext x
      simp [diff, sect, addF, anfRec_add]
    funext s
    rw [← cons_tail s]
    cases s 0 <;> simp [e₀, e₁, ih, sect]

theorem multilinear_unique {a b : BoolOp m} (h : anfRec a = anfRec b) : a = b := by
  simpa [anfRec_involution] using congrArg anfRec h

def cubeList : (m : Nat) → List (Cube m)
  | 0 => [vZero]
  | m+1 => (cubeList m).map (cons false) ++ (cubeList m).map (cons true)

@[simp] theorem mem_cubeList (x : Cube m) : x ∈ cubeList m := by
  induction m with
  | zero => simp [cubeList, cube_zero_unique x vZero]
  | succ m ih =>
    rw [← cons_tail x]
    cases x 0 <;> simp [cubeList, ih]

def RecDegree (d : Nat) (f : BoolOp m) : Prop :=
  ∀ s, anfRec f s = true → wtRec s ≤ d

private theorem rec_degree_mono {f : BoolOp m} (h : RecDegree d f) (hle : d ≤ e) : RecDegree e f :=
  fun s hs => Nat.le_trans (h s hs) hle

private theorem rec_degree_add {f g : BoolOp m} (hf : RecDegree d f) (hg : RecDegree d g) :
    RecDegree d (addF f g) := by
  intro s h
  simp only [anfRec_add, addF] at h
  cases a : anfRec f s <;> cases b : anfRec g s <;> simp_all <;> first | exact hf s a | exact hg s b

/-- An offset lets the zero section and the first difference share one induction,
including the case in which a difference must vanish identically. -/
def DegreeAt (d w : Nat) (f : BoolOp m) := ∀ s, anfRec f s = true → wtRec s + w ≤ d

private theorem degree_split {f : BoolOp (m+1)} :
    DegreeAt d w f ↔ DegreeAt d w (sect false f) ∧ DegreeAt d (w+1) (diff f) := by
  constructor
  · intro h
    constructor
    · intro s hs
      simpa using h (cons false s) (by simpa using hs)
    · intro s hs
      have H := h (cons true s) (by simpa using hs)
      simp at H
      omega
  · rintro ⟨h₀, h₁⟩ s
    rw [← cons_tail s]
    cases s 0
    · simpa using h₀ (tail s)
    · intro hs
      have H := h₁ (tail s) (by simpa using hs)
      simp
      omega

private theorem at_add {f g : BoolOp m} (hf : DegreeAt d w f) (hg : DegreeAt d w g) :
    DegreeAt d w (addF f g) := by
  intro s h
  simp only [anfRec_add, addF] at h
  cases a : anfRec f s <;> cases b : anfRec g s <;> simp_all <;> first | exact hf s a | exact hg s b

private theorem at_sect {f : BoolOp (m+1)} (hf : DegreeAt d w f) (b : Bool) : DegreeAt d w (sect b f) := by
  obtain ⟨h₀, hd⟩ := degree_split.mp hf
  cases b
  · exact h₀
  · have e : sect true f = addF (sect false f) (diff f) := by
      funext x
      simp [diff, addF]
    rw [e]
    exact at_add h₀ (fun s h => by specialize hd s h; omega)

private theorem at_mul {f g : BoolOp m} (hf : DegreeAt d u f) (hg : DegreeAt e v g) :
    DegreeAt (d+e) (u+v) (mulF f g) := by
  induction m generalizing u v with
  | zero =>
    intro s h
    have hh : f s = true ∧ g s = true := Bool.and_eq_true_iff.mp h
    have h₁ := hf s hh.1
    have h₂ := hg s hh.2
    omega
  | succ m ih =>
    apply degree_split.mpr
    constructor
    · exact ih (at_sect hf false) (at_sect hg false)
    · have eqn : diff (mulF f g) =
          addF (mulF (sect false f) (diff g)) (mulF (diff f) (sect true g)) := by
        funext x
        simp only [sect, diff, mulF, addF]
        generalize f (cons false x) = a
        generalize f (cons true x) = b
        generalize g (cons false x) = c
        generalize g (cons true x) = e'
        cases a <;> cases b <;> cases c <;> cases e' <;> decide
      rw [eqn]
      apply at_add
      · simpa [Nat.add_assoc] using ih (at_sect hf false) (degree_split.mp hg).2
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih (degree_split.mp hf).2 (at_sect hg true)

private theorem rec_degree_mul {f g : BoolOp m} (hf : RecDegree d f) (hg : RecDegree e g) :
    RecDegree (d+e) (mulF f g) := at_mul (u := 0) (v := 0) hf hg

@[simp] theorem vAdd_cons (b c : Bool) (x y : Cube m) :
    vAdd (cons b x) (cons c y) = cons (b ^^ c) (vAdd x y) := by
  funext i
  induction i using Fin.cases <;> simp [cons, vAdd]

def deriv2 (u v : Cube m) (f : BoolOp m) := rawDiff u (rawDiff v f)
def deriv3 (u v w : Cube m) (f : BoolOp m) := rawDiff u (deriv2 v w f)

theorem deriv_comm (u v : Cube m) (f : BoolOp m) : rawDiff u (rawDiff v f) = rawDiff v (rawDiff u f) := by
  funext x
  simp only [rawDiff, vAdd_assoc, vAdd_comm u v]
  cases f (vAdd x (vAdd v u)) <;> cases f (vAdd x u) <;> cases f (vAdd x v) <;>
    cases f x <;> rfl

theorem deriv3_symm (u v w : Cube m) (f : BoolOp m) :
    deriv3 u v w f = deriv3 v u w f ∧ deriv3 u v w f = deriv3 u w v f :=
  ⟨deriv_comm u v _, congrArg (rawDiff u) (deriv_comm v w f)⟩

theorem deriv3_alt (u v : Cube m) (f : BoolOp m) : deriv3 u u v f = fun _ => false := by
  funext x
  simp [deriv3, deriv2, rawDiff, vAdd_assoc, Bool.xor_comm]

private theorem at_deriv (f : BoolOp m) (h : DegreeAt d w f) (u : Cube m) :
    DegreeAt d (w+1) (rawDiff u f) := by
  induction m generalizing w with
  | zero =>
    intro s hs
    change (f (vAdd s u) ^^ f s) = true at hs
    simp [cube_zero_unique (vAdd s u) s] at hs
  | succ m ih =>
    rw [← cons_tail u]
    generalize u 0 = b
    generalize tail u = t
    obtain ⟨h₀, hd⟩ := degree_split.mp h
    apply degree_split.mpr
    constructor
    · cases b
      · have e : sect false (rawDiff (cons false t) f) = rawDiff t (sect false f) := by
          funext x; simp [sect, rawDiff]
        exact e ▸ ih _ h₀ t
      · have e : sect false (rawDiff (cons true t) f) =
            addF (rawDiff t (sect true f)) (diff f) := by
          funext x; simp [sect, rawDiff, addF, diff, Bool.xor_comm,
            Bool.xor_left_comm]
        rw [e]
        exact at_add (ih _ (at_sect h true) _) hd
    · have e : diff (rawDiff (cons b t) f) = rawDiff t (diff f) := by
        funext x
        cases b <;> simp [diff, rawDiff, sect, addF, Bool.xor_comm,
          Bool.xor_left_comm]
      exact e ▸ ih _ hd t

private theorem hasRecDegree_deriv {f : BoolOp m} (hf : RecDegree d f) (u : Cube m) :
    RecDegree (d-1) (rawDiff u f) := by
  intro s hs
  have h := at_deriv f (w := 0) hf u s hs
  omega

private theorem rec_degree_translate {f : BoolOp m} (hf : RecDegree d f) (u : Cube m) :
    RecDegree d (fun x => f (vAdd x u)) := by
  have eqn : (fun x => f (vAdd x u)) = addF (rawDiff u f) f := by
    funext x; simp [rawDiff, addF]
  rw [eqn]
  exact rec_degree_add (rec_degree_mono (hasRecDegree_deriv hf u) (Nat.sub_le ..)) hf

/-- Across every translate, one of these at most 2^d shifts hits the support.
Each shift has weight at most d. -/
private theorem rec_sparse_shift_cover {f : BoolOp m} (hf : RecDegree d f) (hn : ∃ x, f x = true) :
    ∃ a : List (Cube m), a.length ≤ 2^d ∧ (∀ u ∈ a, wtRec u ≤ d) ∧
      ∀ x, ∃ u ∈ a, f (vAdd x u) = true := by
  induction m generalizing d with
  | zero =>
    obtain ⟨y, hy⟩ := hn
    refine ⟨[vZero], by simp [Nat.one_le_two_pow], ?_, ?_⟩
    · simp [wtRec, supportList]
    · intro x
      exact ⟨_, List.mem_singleton_self _, by simpa [cube_zero_unique x y] using hy⟩
  | succ m ih =>
    have H : DegreeAt d 0 f := hf
    by_cases hn' : ∃ t, diff f t = true
    · have hd' : ∃ s, anfRec (diff f) s = true := by
        apply Classical.byContradiction
        intro no
        have z : anfRec (diff f) = anfRec (addF (diff f) (diff f)) := by
          rw [anfRec_add]; funext s
          have : anfRec (diff f) s = false := by cases h : anfRec (diff f) s <;> simp_all
          simp [addF, this]
        obtain ⟨x, hx⟩ := hn'
        have e := congrFun (multilinear_unique z) x
        simp [hx, addF] at e
      obtain ⟨s, hs⟩ := hd'
      have pos := (degree_split.mp H).2 s hs
      have hd : RecDegree (d-1) (diff f) := fun a ha => by
        have := (degree_split.mp H).2 a ha
        omega
      obtain ⟨a, size, weight, hit⟩ := ih hd hn'
      refine ⟨a.map (cons false) ++ a.map (cons true), ?_, ?_, ?_⟩
      · have e : d = (d-1)+1 := by omega
        conv => rhs; rw [e, Nat.pow_succ]
        simp; omega
      · intro u hu
        simp only [List.mem_append, List.mem_map] at hu
        rcases hu with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ <;> specialize weight v hv <;> simp <;> omega
      · intro x
        obtain ⟨u, hu, hv⟩ := hit (tail x)
        have good : ∃ b, f (cons b (vAdd (tail x) u)) = true := by
          cases e : f (cons false (vAdd (tail x) u))
          · exact ⟨true, by simpa [diff, sect, addF, e] using hv⟩
          · exact ⟨false, e⟩
        obtain ⟨b, hb⟩ := good
        refine ⟨cons (x 0 ^^ b) u, ?_, ?_⟩
        · cases x 0 ^^ b
          · exact List.mem_append_left _ (List.mem_map_of_mem hu)
          · exact List.mem_append_right _ (List.mem_map_of_mem hu)
        · conv => lhs; arg 1; arg 1; rw [← cons_tail x]
          rw [vAdd_cons]
          cases x 0 <;> simp_all
    · have eqn (x : Cube (m+1)) : f x = sect false f (tail x) := by
        have h : diff f (tail x) = false := by cases e : diff f (tail x) <;> simp_all
        conv => lhs; rw [← cons_tail x]
        cases x 0 <;> simp_all [diff, addF, sect]
      obtain ⟨x, hx⟩ := hn
      obtain ⟨a, size, weight, hit⟩ := ih (d := d) (at_sect H false) ⟨tail x, eqn x ▸ hx⟩
      refine ⟨a.map (cons false), by simpa using size, ?_, ?_⟩
      · simpa using weight
      · intro y
        obtain ⟨u,hu,hy⟩ := hit (tail y)
        exact ⟨cons false u, List.mem_map_of_mem hu, by rw [eqn]; exact hy⟩

private theorem nonzero_has_sparse_one {f : BoolOp m} (hf : RecDegree d f) (hn : ∃ x, f x = true) :
    ∃ x, f x = true ∧ wtRec x ≤ d := by
  obtain ⟨_, _, w, hit⟩ := rec_sparse_shift_cover hf hn
  obtain ⟨u, hu, hv⟩ := hit vZero
  exact ⟨u, by simpa using hv, w u hu⟩

/-- The unnormalised sum over the Boolean cube, split at its first coordinate. -/
def sumI : {m : Nat} → (Cube m → Int) → Int
  | 0, g => g vZero
  | _+1, g => sumI (fun x => g (cons false x)) + sumI (fun x => g (cons true x))

theorem sumI_add (g h : Cube m → Int) : sumI (fun x => g x + h x) = sumI g + sumI h := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumI, ih]; omega

theorem sumI_mul (a : Int) (g : Cube m → Int) : sumI (fun x => a * g x) = a * sumI g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumI, ih, Int.mul_add]

theorem sumI_const (a : Int) : sumI (m := m) (fun _ => a) = 2^m * a := by
  induction m with
  | zero => simp [sumI]
  | succ m ih => simp only [sumI, ih, Int.pow_succ]; grind

theorem sumI_mono {g h : Cube m → Int} (le : ∀ x, g x ≤ h x) : sumI g ≤ sumI h := by
  induction m with
  | zero => exact le _
  | succ m ih => exact Int.add_le_add (ih fun _ => le _) (ih fun _ => le _)

theorem sumI_swap (g : Cube m → Cube n → Int) :
    sumI (fun x => sumI (g x)) = sumI (fun y => sumI (fun x => g x y)) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumI, ih, sumI_add]

theorem sumI_translate (u : Cube m) (g : Cube m → Int) :
    sumI (fun x => g (vAdd x u)) = sumI g := by
  induction m with
  | zero => simp only [sumI, zero_vAdd]; rw [cube_zero_unique u vZero]
  | succ m ih =>
    rw [← cons_tail u]
    have hf := ih (tail u) (fun x => g (cons false x))
    have ht := ih (tail u) (fun x => g (cons true x))
    cases u 0
    · simp only [sumI, vAdd_cons, Bool.xor_false, hf, ht]
    · simp only [sumI, vAdd_cons, Bool.xor_true, Bool.not_true, Bool.not_false, hf, ht]; omega

@[simp] theorem boolSign_xor (a b : Bool) : boolSign (a ^^ b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> decide

def biasSum (f : BoolOp m) : Int := sumI fun x => boolSign (f x)
def countOnes : {m : Nat} → BoolOp m → Nat
  | 0, f => (f vZero).toNat
  | _+1, f => countOnes (sect false f) + countOnes (sect true f)

theorem sumI_indicator (f : BoolOp m) :
    sumI (fun x => ((f x).toNat : Int)) = (countOnes f : Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change sumI (fun x => ((sect false f x).toNat : Int)) +
      sumI (fun x => ((sect true f x).toNat : Int)) = (_ + _ : Nat)
    simp [ih]

private def splitCube (m : ℕ) : Cube (m + 1) ≃ Bool × Cube m where
  toFun x := (x 0, tail x)
  invFun p := cons p.1 p.2
  left_inv := cons_tail
  right_inv := fun ⟨b, x⟩ => by simp

theorem sumI_eq_univ_sum {m : ℕ} (g : Cube m → ℤ) :
    sumI g = ∑ x : Cube m, g x := by
  induction m with
  | zero => exact (Fintype.sum_subsingleton g vZero).symm
  | succ m ih =>
    have h := Fintype.sum_equiv (splitCube m).symm
      (fun p : Bool × Cube m => g (cons p.1 p.2)) g (fun _ => rfl)
    rw [← h, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [sumI, ih, _root_.add_comm]

theorem biasSum_eq_univ_sum (f : BoolOp m) :
    biasSum f = ∑ x : Cube m, boolSign (f x) := sumI_eq_univ_sum _

theorem countOnes_eq_filter_card {m : ℕ} (p : BoolOp m) :
    countOnes p = (Finset.univ.filter (fun x : Cube m => p x = true)).card := by
  have h := sumI_indicator p
  rw [sumI_eq_univ_sum] at h
  have bit (b : Bool) : (b.toNat : ℤ) = if b = true then 1 else 0 := by cases b <;> rfl
  simp only [bit, Finset.sum_boole] at h
  exact Int.ofNat_inj.mp h.symm

private theorem sum_shift_list (a : List (Cube m)) (g : Cube m → Int) :
    sumI (fun x => (a.map fun u => g (vAdd x u)).sum) = (a.length : Int) * sumI g := by
  induction a with
  | nil => simp [sumI_const]
  | cons u a ih => simp only [List.map_cons, List.sum_cons, sumI_add, sumI_translate,
      ih, List.length_cons, Int.natCast_add, Int.cast_ofNat_Int]; grind

private theorem nonzero_density_lower_bound {f : BoolOp m} (hf : RecDegree d f) (hn : ∃ x, f x = true) :
    2^d * countOnes f ≥ 2^m := by
  obtain ⟨a, hsize, _, hit⟩ := rec_sparse_shift_cover hf hn
  have bound (x : Cube m) : (1 : Int) ≤
      (a.map fun u => ((f (vAdd x u)).toNat : Int)).sum := by
    obtain ⟨u, hu, hv⟩ := hit x
    have single (l : List (Cube m)) :
        (∀ u ∈ l, (0 : Int) ≤ (f (vAdd x u)).toNat) ∧
        (0 : Int) ≤ (l.map fun y => ((f (vAdd x y)).toNat : Int)).sum := by
      induction l with
      | nil => simp
      | cons v l ih => simp_all; omega
    have lower (l : List (Cube m)) (mem : u ∈ l) :
        (1 : Int) ≤ (l.map fun y => ((f (vAdd x y)).toNat : Int)).sum := by
      induction l with
      | nil => simp at mem
      | cons v l ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp mem with rfl | h
        · have := (single l).2
          simp [hv]; omega
        · have := ih h
          omega
    exact lower a hu
  have H := sumI_mono bound
  rw [sumI_const, Int.mul_one, sum_shift_list a (fun x => ((f x).toNat : Int)), sumI_indicator] at H
  exact Nat.le_trans (by exact Int.ofNat_le.mp (by simpa using H) : 2^m ≤ a.length * countOnes f)
    (Nat.mul_le_mul_right _ hsize)

/-! ## Characters, Fourier inversion and convolution -/

def dotRec : {m : Nat} → Cube m → Cube m → Bool
  | 0, _, _ => false
  | _+1, x, y => (x 0 && y 0) ^^ dotRec (tail x) (tail y)

@[simp] theorem dotRec_cons (a b : Bool) (x y : Cube m) :
    dotRec (cons a x) (cons b y) = ((a && b) ^^ dotRec x y) := by simp [dotRec]

theorem dotRec_comm (x y : Cube m) : dotRec x y = dotRec y x := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [dotRec, Bool.and_comm, ih (tail x)]

theorem dotRec_add (x y z : Cube m) : dotRec x (vAdd y z) = (dotRec x y ^^ dotRec x z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change ((x 0 && (y 0 ^^ z 0)) ^^ dotRec (tail x) (vAdd (tail y) (tail z))) = _
    rw [ih]
    simp only [dotRec]
    cases x 0 <;> cases y 0 <;> cases z 0 <;> simp

theorem dotF2_eq_dotRec {m : ℕ} (x y : Cube m) : dotF2 x y = dotRec x y := by
  induction m with
  | zero => simp [dotF2, finsetXor, dotRec]
  | succ m ih =>
    change dotF2 x y = ((x 0 && y 0) ^^ dotRec (tail x) (tail y))
    rw [← ih]
    unfold dotF2 finsetXor
    rw [Fin.card_filter_univ_succ', parity_add]
    have hcard :
        (Finset.univ.filter (fun i : Fin m => (x i.succ && y i.succ) = true)).card =
        (Finset.univ.filter (fun i : Fin m => (tail x i && tail y i) = true)).card := by
      congr 1
    rw [hcard]
    cases h0 : (x 0 && y 0) <;> simp [h0]

@[simp] theorem dotF2_cons (a b : Bool) (x y : Cube m) :
    dotF2 (cons a x) (cons b y) = ((a && b) ^^ dotF2 x y) := by
  simp only [dotF2_eq_dotRec, dotRec_cons]

theorem dotF2_comm (x y : Cube m) : dotF2 x y = dotF2 y x := by
  simpa only [dotF2_eq_dotRec] using dotRec_comm x y

theorem dotF2_add_right (x y z : Cube m) : dotF2 x (vAdd y z) = xor (dotF2 x y) (dotF2 x z) := by
  simpa only [dotF2_eq_dotRec] using dotRec_add x y z

theorem dotF2_add_left (x y z : Cube m) : dotF2 (vAdd x y) z = xor (dotF2 x z) (dotF2 y z) := by
  rw [dotF2_comm, dotF2_add_right, dotF2_comm z x, dotF2_comm z y]

def fourierSum (g : Cube m → Int) (chi : Cube m) := sumI fun x => g x * boolSign (dotF2 chi x)
def convolution (g h : Cube m → Int) (x : Cube m) := sumI fun u => g u * h (vAdd x u)

open Classical in
theorem char_orthogonality (x : Cube m) :
    sumI (fun y => boolSign (dotF2 y x)) = if x = vZero then 2^m else 0 := by
  classical
  induction m with
  | zero => simp [sumI, dotF2_eq_dotRec, dotRec, boolSign, cube_zero_unique x vZero]
  | succ m ih =>
    have hz : ∀ b (t : Cube m), cons b t = vZero ↔ b = false ∧ t = vZero := by
      intro b t
      constructor
      · intro h
        exact ⟨congrFun h 0, by change t = tail (vZero : Cube (m+1)); simpa only [tail_cons] using congrArg tail h⟩
      · rintro ⟨rfl,rfl⟩
        exact cons_tail (vZero : Cube (m+1))
    rw [← cons_tail x]
    generalize tail x = t
    cases x 0
    · simp only [sumI, dotF2_cons, Bool.and_false, Bool.false_xor, ih, hz, true_and]
      split
      · simp [Int.pow_succ]; omega
      · simp
    · have hn (b : Bool) : boolSign (!b) = -1 * boolSign b := by cases b <;> decide
      simp only [sumI, dotF2_cons, Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor,
        hn, sumI_mul, hz]
      simp

theorem fourier_inversion (g : Cube m → Int) (x : Cube m) :
    fourierSum (fourierSum g) x = 2^m * g x := by
  classical
  have eval_delta {n : Nat} (a : Cube n) (h : Cube n → Int) :
      sumI (fun t => if t = a then h t else 0) = h a := by
    induction n with
    | zero => simp [sumI, cube_zero_unique vZero a]
    | succ n ih =>
      rw [← cons_tail a]
      have hc (b c : Bool) (s t : Cube n) : cons b s = cons c t ↔ b = c ∧ s = t :=
        ⟨fun h => ⟨congrFun h 0, by simpa using congrArg tail h⟩,
          fun ⟨e,e'⟩ => e ▸ e' ▸ rfl⟩
      cases a 0 <;> simp only [sumI, hc] <;> simp [sumI_const, ih _ (fun s => h (cons false s)),
        ih _ (fun s => h (cons true s))]
  have eqn (y : Cube m) : fourierSum g y * boolSign (dotF2 x y) =
      sumI (fun t => g t * boolSign (dotF2 y (vAdd t x))) := by
    rw [Int.mul_comm, fourierSum, ← sumI_mul]
    apply congrArg sumI
    funext t
    simp only [dotF2_add_right, boolSign_xor, dotF2_comm x y]
    grind
  unfold fourierSum
  change sumI (fun y => fourierSum g y * boolSign (dotF2 x y)) = _
  calc
    _ = sumI (fun y => sumI (fun t => g t * boolSign (dotF2 y (vAdd t x)))) :=
      congrArg sumI (funext eqn)
    _ = sumI (fun t => g t * sumI (fun y => boolSign (dotF2 y (vAdd t x)))) := by
      rw [sumI_swap]; simp only [sumI_mul]
    _ = sumI (fun t => if t = x then 2^m * g t else 0) := by
      apply congrArg sumI; funext t
      rw [char_orthogonality]
      by_cases e : t = x
      · simp [e, Int.mul_comm]
      · have ne : vAdd t x ≠ vZero := fun h => e (by simpa using congrArg (vAdd · x) h)
        simp [e, ne]
    _ = _ := eval_delta _ _

theorem fourier_pairing (g h : Cube m → Int) :
    sumI (fun x => fourierSum g x * h x) = sumI (fun y => g y * fourierSum h y) := by
  have eqn (x : Cube m) : fourierSum g x * h x =
      sumI (fun y => g y * (h x * boolSign (dotF2 y x))) := by
    rw [Int.mul_comm, fourierSum, ← sumI_mul]
    apply congrArg sumI; funext y; rw [dotF2_comm x y]; grind
  rw [congrArg sumI (funext eqn), sumI_swap]
  simp only [sumI_mul, fourierSum]

theorem parseval_int (g : Cube m → Int) :
    sumI (fun x => (fourierSum g x)^2) = 2^m * sumI (fun y => (g y)^2) := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [fourier_pairing g (fourierSum g)]
  simp only [fourier_inversion]
  rw [← sumI_mul]
  apply congrArg sumI; funext y; grind

theorem fourier_convolution (g h : Cube m → Int) (χ : Cube m) :
    fourierSum (convolution g h) χ = fourierSum g χ * fourierSum h χ := by
  have step (x : Cube m) : convolution g h x * boolSign (dotF2 χ x) =
      sumI (fun u => g u * (h (vAdd x u) * boolSign (dotF2 χ x))) := by
    rw [Int.mul_comm, convolution, ← sumI_mul]
    apply congrArg sumI; funext u; grind
  unfold fourierSum
  rw [congrArg sumI (funext step), sumI_swap]
  have inner (u : Cube m) : sumI (fun x => h (vAdd x u) * boolSign (dotF2 χ x)) =
      boolSign (dotF2 χ u) * fourierSum h χ := by
    rw [← sumI_translate u (fun x => h (vAdd x u) * boolSign (dotF2 χ x))]
    simp only [vAdd_cancel_right, dotF2_add_right, boolSign_xor, fourierSum]
    rw [← sumI_mul]; apply congrArg sumI; funext; grind
  simp only [sumI_mul, inner]
  rw [Int.mul_comm _ (sumI _), ← sumI_mul]
  apply congrArg sumI; funext; unfold fourierSum; grind

theorem conv4_int (g : Cube m → Int) (x : Cube m) :
    2^m * convolution (convolution g g) (convolution g g) x =
      sumI (fun χ => fourierSum g χ ^ 4 * boolSign (dotF2 x χ)) := by
  rw [← fourier_inversion]
  unfold fourierSum
  apply congrArg sumI
  funext χ
  change fourierSum (convolution (convolution g g) (convolution g g)) χ * _ = _
  simp only [fourier_convolution]
  unfold fourierSum
  grind

theorem fourier_inversion_cube {m : ℕ} (g : Cube m → ℤ) (x : Cube m) :
    ∑ χ : Cube m, (∑ y : Cube m, g y * boolSign (dotF2 χ y)) * boolSign (dotF2 x χ) =
      (2 : ℤ) ^ m * g x := by
  simpa only [fourierSum, sumI_eq_univ_sum] using fourier_inversion g x

@[simp] theorem anf_false : anfRec (m := m) (fun _ => false) = (fun _ => false) := by
  have h := anfRec_add (m := m) (fun _ => false) (fun _ => false)
  have e : addF (m := m) (fun _ => false) (fun _ => false) = (fun _ => false) := rfl
  rw [e] at h
  funext s
  simpa only [addF, Bool.xor_self] using congrFun h s

theorem eq_false_of_coeff (f : BoolOp m) (h : ∀ s, anfRec f s = false) : f = fun _ => false :=
  multilinear_unique (by rw [anf_false]; exact funext h)

private theorem rec_degree_const (b : Bool) : RecDegree d (m := m) (fun _ => b) := by
  change DegreeAt d 0 _
  induction m with
  | zero => intro s _; simp [wtRec, supportList]
  | succ m ih =>
    apply degree_split.mpr
    refine ⟨ih, ?_⟩
    have e : diff (m := m) (fun _ => b) = (fun _ => false) := by funext x; simp [diff, addF, sect]
    rw [e]; intro s; simp

private theorem rec_degree_zero_constant {f : BoolOp m} (hf : RecDegree 0 f) (x y : Cube m) : f x = f y := by
  have he : rawDiff (vAdd x y) f = fun _ => false := by
    apply eq_false_of_coeff
    intro s
    cases e : anfRec (rawDiff (vAdd x y) f) s
    · rfl
    · have := at_deriv f (w := 0) hf (vAdd x y) s e
      omega
  have hh := congrFun he y
  simpa [rawDiff, ← vAdd_assoc, vAdd_comm y x] using hh

private theorem rec_degree_coord (i : Fin m) : RecDegree 1 (fun x : Cube m => x i) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    induction i using Fin.cases with
    | zero =>
      apply (degree_split (w := 0)).mpr
      constructor
      · exact rec_degree_const false
      · have h : RecDegree 0 (m := m) (fun _ => true) := rec_degree_const true
        intro s hs
        have e : diff (fun x : Cube (m+1) => x 0) = (fun _ => true) := rfl
        rw [e] at hs
        have := h s hs
        omega
    | succ i =>
      apply (degree_split (w := 0)).mpr
      constructor
      · have e : sect false (fun x : Cube (m+1) => x i.succ) = (fun x => x i) := by
          funext x; simp [sect, cons]
        rw [e]; exact ih i
      · have e : diff (fun x : Cube (m+1) => x i.succ) = (fun _ => false) := by
          funext t; simp [diff, addF, sect, cons]
        rw [e]; intro s; simp

/-- Substitution of affine functions preserves the degree filtration. -/
private theorem rec_degree_affine_comp {f : BoolOp m} (hf : RecDegree d f) (J : Cube n → Cube m)
    (hJ : ∀ i, RecDegree 1 (fun x => J x i)) : RecDegree d (fun x => f (J x)) := by
  induction m generalizing d with
  | zero =>
    have eqn : (fun x => f (J x)) = fun _ => f vZero := funext fun x =>
      congrArg f (cube_zero_unique _ _)
    rw [eqn]; exact rec_degree_const _
  | succ m ih =>
    cases d with
    | zero =>
      have eqn : (fun x => f (J x)) = fun _ => f vZero :=
        funext fun _ => rec_degree_zero_constant hf _ _
      rw [eqn]; exact rec_degree_const _
    | succ d =>
      have hh : DegreeAt (d+1) 0 f := hf
      have e : (fun x => f (J x)) =
          addF (fun x => sect false f (tail (J x)))
            (mulF (fun x => diff f (tail (J x))) (fun x => J x 0)) := by
        funext x
        conv => lhs; rw [← cons_tail (J x)]
        cases eh : J x 0 <;> simp [sect, diff, addF, mulF, eh]
      rw [e]
      apply rec_degree_add
      · exact ih (at_sect hh false) _ (fun i => hJ i.succ)
      · apply rec_degree_mul _ (hJ 0)
        apply ih (J := fun x => tail (J x)) _ (fun i => hJ i.succ)
        intro s hs
        have := (degree_split.mp hh).2 s hs
        omega

def pullback (pi : Fin m → Fin n) (y : Cube n) : Cube m := fun i => y (pi i)
/-- The polar radical consists of the directions with constant first difference. -/
def InPolarRad (q : BoolOp m) (u : Cube m) := ∀ x, rawDiff u q x = rawDiff u q vZero
open Classical in
noncomputable def radCard (q : BoolOp m) := countOnes (fun u => decide (InPolarRad q u))

theorem deriv2_constant {q : BoolOp m} (hq : RecDegree 2 q) (u v x y : Cube m) :
    deriv2 u v q x = deriv2 u v q y :=
  rec_degree_zero_constant (hasRecDegree_deriv (hasRecDegree_deriv hq v) u) x y

theorem deriv3_constant {f : BoolOp m} (hf : RecDegree 3 f) (u v w x y : Cube m) :
    deriv3 u v w f x = deriv3 u v w f y :=
  rec_degree_zero_constant (hasRecDegree_deriv (hasRecDegree_deriv (hasRecDegree_deriv hf w) v) u) x y

theorem deriv3_add {f : BoolOp m} (hf : RecDegree 3 f) (a b v w : Cube m) :
    deriv3 (vAdd a b) v w f = addF (deriv3 a v w f) (deriv3 b v w f) := by
  funext x
  have h := deriv3_constant hf b v w (vAdd x a) x
  change (deriv2 v w f (vAdd (vAdd x a) b) ^^ _) = _ at h
  simp only [deriv3, rawDiff, addF, ← vAdd_assoc] at *
  cases e₁ : deriv2 v w f (vAdd (vAdd x a) b) <;> cases e₂ : deriv2 v w f (vAdd x a) <;>
    cases e₃ : deriv2 v w f (vAdd x b) <;> cases e₄ : deriv2 v w f x <;> simp_all

theorem bias_sq_derivatives (f : BoolOp m) :
    biasSum f ^ 2 = sumI (fun u => biasSum (rawDiff u f)) := by
  have inner (x : Cube m) : sumI (fun u => boolSign (rawDiff u f x)) = boolSign (f x) * biasSum f := by
    simp only [rawDiff, boolSign_xor, vAdd_comm x, Int.mul_comm _ (boolSign (f x)), sumI_mul]
    rw [sumI_translate x (fun y => boolSign (f y))]; rfl
  conv => rhs; unfold biasSum; rw [sumI_swap]; change sumI (fun x => sumI (fun u => boolSign (rawDiff u f x)))
  simp only [inner, Int.mul_comm _ (biasSum f), sumI_mul]
  change _ = biasSum f * biasSum f
  grind

private theorem rec_quadratic_bias_sq_le_rad_card {q : BoolOp m} (hq : RecDegree 2 q) :
    biasSum q ^ 2 ≤ 2^m * (radCard q : Int) := by
  classical
  rw [bias_sq_derivatives, radCard, ← sumI_indicator, ← sumI_mul]
  apply sumI_mono
  intro u
  by_cases h : InPolarRad q u
  · simp only [h, decide_true, Bool.toNat_true, Int.natCast_one, Int.mul_one]
    unfold biasSum
    calc
      _ ≤ sumI (m := m) (fun _ => (1 : Int)) := sumI_mono (fun x => by
        cases rawDiff u q x <;> decide)
      _ = _ := by simp [sumI_const]
  · simp only [h, decide_false, Bool.toNat_false, Int.natCast_zero, Int.mul_zero]
    obtain ⟨v,hv⟩ := Classical.not_forall.mp h
    have flip (x : Cube m) : rawDiff u q (vAdd x v) ^^ rawDiff u q x = true := by
      have e := deriv2_constant hq v u x vZero
      change _ = (rawDiff u q (vAdd vZero v) ^^ rawDiff u q vZero) at e
      rw [zero_vAdd] at e
      have he : (rawDiff u q v ^^ rawDiff u q vZero) = true := by simp [hv]
      exact e.trans he
    have hn (x : Cube m) : boolSign (rawDiff u q (vAdd x v)) = -1 * boolSign (rawDiff u q x) := by
      specialize flip x
      cases e : rawDiff u q (vAdd x v) <;> cases e' : rawDiff u q x <;> simp_all [boolSign]
    have e := sumI_translate v (fun x => boolSign (rawDiff u q x))
    rw [congrArg sumI (funext hn), sumI_mul] at e
    unfold biasSum; omega

@[simp] theorem dotF2_zero_right (a : Cube m) : dotF2 a vZero = false := by
  have := dotF2_add_right a vZero vZero
  simpa using this

@[simp] theorem dotF2_zero_left (x : Cube m) : dotF2 vZero x = false := by
  rw [dotF2_comm, dotF2_zero_right]

@[simp] theorem dotF2_stdBasis_left (j : Fin m) (x : Cube m) : dotF2 (stdBasis j) x = x j := by
  unfold dotF2
  calc
    _ = finsetXor Finset.univ (fun i => if i = j then x i else false) := by
      apply finsetXor_congr rfl
      intro i _
      by_cases h : i = j <;> simp [stdBasis, h]
    _ = _ := by rw [finsetXor_ite_eq]; simp

@[simp] theorem dotF2_stdBasis_right (x : Cube m) (j : Fin m) : dotF2 x (stdBasis j) = x j := by
  rw [dotF2_comm, dotF2_stdBasis_left]

/-- The coordinates of the pullback of a linear functional under a linear map. -/
def dualMap (J : Cube n → Cube m) (a : Cube m) : Cube n := fun i => dotF2 a (J (stdBasis i))

theorem linear_coordinates (l : BoolOp n) (h : ∀ x y, l (vAdd x y) = (l x ^^ l y))
    (x : Cube n) : dotF2 (fun i => l (stdBasis i)) x = l x := by
  rw [dotF2_eq_dotRec]
  induction n with
  | zero =>
    have := h x x
    simpa [dotRec, cube_zero_unique vZero x] using this.symm
  | succ n ih =>
    have hu (i : Fin n) : stdBasis i.succ = cons false (stdBasis i) := by
      funext j; induction j using Fin.cases <;> simp [stdBasis, cons, Ne.symm (Fin.succ_ne_zero i)]
    have h₀ : stdBasis (0 : Fin (n+1)) = cons true vZero := by
      funext j; induction j using Fin.cases <;> simp [stdBasis, cons, vZero, Fin.succ_ne_zero]
    have ht := ih (fun t => l (cons false t)) (fun s t => by
      simpa using h (cons false s) (cons false t)) (tail x)
    rw [← cons_tail x]
    change (((l (stdBasis 0) && x 0) ^^ dotRec (fun i => l (stdBasis i.succ))
      (tail (cons (x 0) (tail x)))) = _)
    simp only [tail_cons, hu, ht, h₀]
    cases x 0
    · simp
    · simpa using (h (cons true vZero) (cons false (tail x))).symm

theorem dotF2_dualMap (J : Cube n → Cube m) (hJ : IsLinearMap J)
    (a : Cube m) (x : Cube n) : dotF2 (dualMap J a) x = dotF2 a (J x) :=
  linear_coordinates (fun t => dotF2 a (J t)) (fun s t => by rw [hJ s t, dotF2_add_right]) x

def ker (A : List (Cube m)) (x : Cube m) := ∀ a ∈ A, dotF2 a x = false
def pullbackDual (pi : Fin m → Fin n) (A : List (Cube m)) :=
  A.map (dualMap (pullback pi))

theorem ker_pullbackDual (pi : Fin m → Fin n) (A : List (Cube m)) :
    ker (pullbackDual pi A) = fun x => ker A (pullback pi x) := by
  funext x
  simp [ker, pullbackDual, dotF2_dualMap (pullback pi) (fun _ _ => rfl)]

open Classical in
noncomputable def dim (A : List (Cube m)) :=
  m - (countOnes fun x => decide (ker A x)).log2

/-! ## Finite graph Ramsey bounds -/

private theorem pigeonhole_lists (l : List α) (cs : List β) [DecidableEq β]
    (col : α → β) (cover : ∀ x ∈ l, col x ∈ cs)
    (h : ∀ c ∈ cs, (l.filter fun x => decide (col x = c)).length ≤ t) :
    l.length ≤ cs.length * t := by
  induction cs generalizing l with
  | nil =>
    cases l with
    | nil => simp
    | cons x l => simpa using cover x List.mem_cons_self
  | cons c cs ih =>
    let rest := l.filter fun x => decide (col x ≠ c)
    have hr := ih rest (fun x hx => by
      obtain ⟨hl,hn⟩ := List.mem_filter.mp hx
      simpa [of_decide_eq_true hn] using cover x hl) (fun k hk => by
        apply Nat.le_trans _ (h k (by simp [hk]))
        exact ((List.filter_sublist (l := l) (p := fun x => decide (col x ≠ c))).filter _).length_le)
    have splitSize (l : List α) :
        (l.filter fun x => decide (col x ≠ c)).length +
          (l.filter fun x => decide (col x = c)).length = l.length := by
      induction l with
      | nil => rfl
      | cons x l ih => by_cases e : col x = c <;> simp [e] at ih ⊢ <;> omega
    have hc := h c (by simp)
    simp only [List.length_cons, Nat.succ_mul]
    change (l.filter fun x => decide (col x ≠ c)).length ≤ cs.length * t at hr
    have := splitSize l
    omega

theorem thick_color (l : List α) (col : α → Fin c) (h : c*t < l.length) :
    ∃ k, t < (l.filter fun x => decide (col x = k)).length := by
  apply Classical.byContradiction
  intro hn
  have H := pigeonhole_lists l (List.finRange c) col (by simp)
    (t := t) (fun k _ => Nat.le_of_not_gt fun hk => hn ⟨k, hk⟩)
  simp at H
  omega

def thinningSize (c : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => c * thinningSize c t + 2

private theorem thin_vertices (color : α → α → Fin c) (R : α → α → Prop)
    (l : List α) (hl : l.Pairwise R) (hs : thinningSize c t ≤ l.length) :
    ∃ a : List (α × Fin c), a.length = t ∧ (∀ p ∈ a, p.1 ∈ l) ∧
      a.Pairwise (fun p q => R p.1 q.1 ∧ color p.1 q.1 = p.2) := by
  induction t generalizing l with
  | zero => exact ⟨[], rfl, by simp, .nil⟩
  | succ t ih =>
    cases l with
    | nil => simp [thinningSize] at hs
    | cons x l =>
      simp only [thinningSize, List.length_cons] at hs
      obtain ⟨k, hk⟩ := thick_color l (color x) (t := thinningSize c t) (by omega)
      obtain ⟨a, ha, mem, hp⟩ := ih _ ((List.pairwise_cons.mp hl).2.filter _) (Nat.le_of_lt hk)
      refine ⟨(x,k)::a, by simp [ha], ?_, List.pairwise_cons.mpr ⟨?_,hp⟩⟩
      · intro p h
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_filter.mp (mem p h)).1
      · intro p h
        obtain ⟨hm, he⟩ := List.mem_filter.mp (mem p h)
        exact ⟨(List.pairwise_cons.mp hl).1 _ hm, of_decide_eq_true he⟩

def ramseyBound (c k : Nat) := thinningSize c (c*k+1)

theorem graph_ramsey_bound (color : Fin (ramseyBound c k) → Fin (ramseyBound c k) → Fin c) :
    ∃ (b : Fin c) (l : List (Fin (ramseyBound c k))), k ≤ l.length ∧ l.Pairwise (fun x y => x < y ∧ color x y = b) := by
  obtain ⟨a, size, _, hp⟩ := thin_vertices color (· < ·) (List.finRange _)
    (List.pairwise_lt_finRange _) (t := c*k+1) (by simp [ramseyBound])
  obtain ⟨b,hb⟩ := thick_color a Prod.snd (t := k) (by omega)
  let sel := a.filter fun p => decide (p.2 = b)
  refine ⟨b, sel.map Prod.fst, by simpa [sel] using Nat.le_of_lt hb, ?_⟩
  apply List.pairwise_map.mpr
  exact (hp.filter _).imp_of_mem (fun {p q} pm _ h => by
    have e := of_decide_eq_true (List.mem_filter.mp pm).2
    exact ⟨h.1, h.2.trans e⟩)

theorem ramsey_multicolor_graph (c k : Nat) : ∃ N, ∀ color : Fin N → Fin N → Fin c,
    ∃ (b : Fin c) (l : List (Fin N)), k ≤ l.length ∧ l.Pairwise (fun x y => x < y ∧ color x y = b) :=
  ⟨ramseyBound c k, graph_ramsey_bound⟩

theorem ramsey_multicolor_clique (c k : ℕ) :
    ∃ N : ℕ, ∀ color : Fin N → Fin N → Fin c, ∃ (b : Fin c) (f : Fin k → Fin N),
      StrictMono f ∧ ∀ i j : Fin k, i < j → color (f i) (f j) = b := by
  obtain ⟨N, hN⟩ := ramsey_multicolor_graph c k
  refine ⟨N, fun color => ?_⟩
  obtain ⟨b, l, hl, hp⟩ := hN color
  let ix (i : Fin k) : Fin l.length := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hl⟩
  have hpair (i j : Fin k) (hij : i < j) :
      l.get (ix i) < l.get (ix j) ∧ color (l.get (ix i)) (l.get (ix j)) = b :=
    List.pairwise_iff_get.mp hp (ix i) (ix j) hij
  exact ⟨b, fun i => l.get (ix i), fun _ _ hij => (hpair _ _ hij).1,
    fun i j hij => (hpair i j hij).2⟩

private theorem rec_degree_section {f : BoolOp (m+1)} (hf : RecDegree d f) (b : Bool) :
    RecDegree d (sect b f) := at_sect (w := 0) hf b

private theorem rec_degree_of_deriv {f : BoolOp m} (h : ∀ u, RecDegree d (rawDiff u f)) : RecDegree (d+1) f := by
  induction m with
  | zero => intro s _; simp [wtRec, supportList]
  | succ m ih =>
    apply (degree_split (w := 0)).mpr
    constructor
    · apply ih
      intro u
      have e : rawDiff u (sect false f) = sect false (rawDiff (cons false u) f) := by
        funext x; simp [sect, rawDiff]
      exact e ▸ rec_degree_section (h _) false
    · have e : diff f = sect false (rawDiff (cons true vZero) f) := by
        funext x; simp [diff, sect, addF, rawDiff, Bool.xor_comm]
      intro s hs
      have hh := rec_degree_section (h (cons true vZero)) false s (e ▸ hs)
      omega

private theorem rec_degree_two_of_third_zero {f : BoolOp m} (h : ∀ u v w x, deriv3 u v w f x = false) :
    RecDegree 2 f := by
  apply rec_degree_of_deriv
  intro w
  apply rec_degree_of_deriv
  intro v
  have e : rawDiff v (rawDiff w f) = (fun _ => deriv2 v w f vZero) := by
    funext x
    have hx := h x v w vZero
    change (deriv2 v w f (vAdd vZero x) ^^ deriv2 v w f vZero) = false at hx
    change deriv2 v w f x = _
    simpa using hx
  rw [e]; exact rec_degree_const _

theorem length_filter_cube (p : BoolOp m) : ((cubeList m).filter p).length = countOnes p := by
  induction m with
  | zero => cases h : p vZero <;> simp [cubeList, countOnes, h]
  | succ m ih =>
    simp only [cubeList, List.filter_append, List.length_append, List.filter_map,
      List.length_map, countOnes]
    exact congr (congrArg (· + ·) (ih (sect false p))) (ih (sect true p))

theorem sumI_zero_or_one (p : BoolOp m) (g : Cube m → Int) :
    sumI (fun x => if p x then g x else 0) =
      (((cubeList m).filter p).map g).sum := by
  induction m with
  | zero => cases h : p vZero <;> simp [sumI, cubeList, h]
  | succ m ih =>
    simp only [sumI, cubeList, List.filter_append, List.filter_map, List.map_append,
      List.map_map, List.sum_append]
    exact congr (congrArg (· + ·) (ih (sect false p) (fun x => g (cons false x))))
      (ih (sect true p) (fun x => g (cons true x)))

theorem ker_add {A : List (Cube m)} {x y : Cube m} (hx : ker A x) (hy : ker A y) :
    ker A (vAdd x y) := fun a ha => by simp [dotF2_add_right, hx a ha, hy a ha]

@[simp] theorem ker_zero (A : List (Cube m)) : ker A vZero := by simp [ker]

@[simp] theorem ker_cons (a : Cube m) (A : List (Cube m)) (x : Cube m) :
    ker (a :: A) x ↔ dotF2 a x = false ∧ ker A x := by simp [ker]

open Classical in
noncomputable def kerCard (A : List (Cube m)) := countOnes fun x => decide (ker A x)

def Independent : List (Cube m) → Prop
  | [] => True
  | a::A => (∃ x, ker A x ∧ dotF2 a x = true) ∧ Independent A

private theorem split_kernel {A : List (Cube m)} {a : Cube m} (x : Cube m)
    (hx : ker A x) (ha : dotF2 a x = true) : kerCard A = 2 * kerCard (a::A) := by
  classical
  let p (y : Cube m) := (decide (ker (a::A) y)).toNat
  have eqn (y : Cube m) : ((decide (ker A y)).toNat : Int) = p y + (p (vAdd y x) : Int) := by
    have mem : ker A (vAdd y x) ↔ ker A y :=
      ⟨fun h => by simpa using ker_add h hx, fun h => ker_add h hx⟩
    by_cases hy : ker A y <;> cases e : dotF2 a y <;> simp [p, mem, hy, dotF2_add_right, ha, e]
  apply Int.ofNat_inj.mp
  simp only [kerCard, Int.natCast_mul, Int.cast_ofNat_Int, ← sumI_indicator]
  rw [congrArg sumI (funext eqn), sumI_add, sumI_translate x (fun y => (p y : Int))]
  change sumI (fun y => (p y : Int)) + _ = 2 * sumI (fun y => (p y : Int))
  omega

theorem independent_kernel_card {A : List (Cube m)} (ha : Independent A) :
    2^A.length * kerCard A = 2^m := by
  classical
  induction A with
  | nil =>
    have all (x : Cube m) : ker [] x := by simp [ker]
    have he := sumI_indicator (m := m) (fun x => decide (ker [] x))
    simp [all, sumI_const] at he
    simp [kerCard, all]
    apply Int.ofNat_inj.mp
    simpa using he.symm
  | cons a A ih =>
    obtain ⟨⟨x,hx,hit⟩,ht⟩ := ha
    specialize ih ht
    rw [split_kernel x hx hit] at ih
    simpa [Nat.pow_succ, Nat.mul_assoc] using ih

theorem kernel_basis (A : List (Cube m)) :
    ∃ B, Independent B ∧ B.length ≤ A.length ∧ ker B = ker A := by
  classical
  induction A with
  | nil => exact ⟨[], trivial, by simp, rfl⟩
  | cons a A ih =>
    obtain ⟨B,hb,sz,eqn⟩ := ih
    by_cases cuts : ∃ x, ker B x ∧ dotF2 a x = true
    · exact ⟨a::B, ⟨cuts,hb⟩, by simpa using sz, by funext x; simp [eqn]⟩
    · refine ⟨B,hb,by simp; omega, ?_⟩
      funext x
      simp only [ker_cons, eqn]
      apply propext
      exact ⟨fun h => ⟨by cases e : dotF2 a x <;> simp_all, h⟩, And.right⟩

theorem independent_dimension {A : List (Cube m)} (ha : Independent A) : dim A = A.length := by
  have e := independent_kernel_card ha
  have pos : 0 < kerCard A := by
    have := Nat.two_pow_pos m
    cases h : kerCard A <;> simp_all
  have le : A.length ≤ m := Nat.le_of_not_gt fun h => by
    have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    have hh := Nat.mul_le_mul_left (2^A.length) pos
    omega
  have eqn : kerCard A = 2^(m-A.length) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos A.length)
    rw [e, ← Nat.pow_add, Nat.add_sub_of_le le]
  change m - (kerCard A).log2 = _
  rw [eqn, Nat.log2_two_pow]
  omega

theorem kernel_dimension_eq {A B : List (Cube m)} (h : ker A = ker B) : dim A = dim B := by
  classical
  exact congrArg (fun (p : Cube m → Prop) => m - (countOnes fun x => decide (p x)).log2) h

theorem dimension_le_length (A : List (Cube m)) : dim A ≤ A.length := by
  obtain ⟨B,hi,sz,eqn⟩ := kernel_basis A
  rwa [← kernel_dimension_eq eqn, independent_dimension hi]

def linSum : {t : Nat} → (Fin t → Cube m) → Cube t → Cube m
  | 0, _, _ => vZero
  | _+1, a, x => vAdd (if x 0 then a 0 else vZero) (linSum (fun i => a i.succ) (tail x))

theorem linSum_apply (l : BoolOp m) (add : ∀ u v, l (vAdd u v) = (l u ^^ l v))
    (a : Fin t → Cube m) (x : Cube t) : l (linSum a x) = dotF2 (fun i => l (a i)) x := by
  rw [dotF2_eq_dotRec]
  have hz : l vZero = false := by simpa using add vZero vZero
  induction t with
  | zero => exact hz
  | succ t ih =>
    simp only [linSum, add, dotRec]
    cases x 0 <;> simp [hz, ih] <;> rfl

@[simp] theorem linSum_zero (a : Fin t → Cube m) : linSum a vZero = vZero := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change vAdd vZero (linSum (fun i => a i.succ) vZero) = _
    simp [ih]

theorem linSum_add (a : Fin t → Cube m) (x y : Cube t) :
    linSum a (vAdd x y) = vAdd (linSum a x) (linSum a y) := by
  funext j
  have he (s : Cube t) := linSum_apply (fun z : Cube m => z j) (fun _ _ => rfl) a s
  change linSum a (vAdd x y) j = (linSum a x j ^^ linSum a y j)
  rw [he, he, he, dotF2_add_right]

theorem cubeList_nodup (m : Nat) : (cubeList m).Nodup := by
  induction m with
  | zero => simp [cubeList]
  | succ m ih =>
    simp only [cubeList, List.nodup_append, List.mem_map]
    have inj (b : Bool) (x y : Cube m) (h : cons b x = cons b y) : x = y := by
      simpa using congrArg tail h
    refine ⟨List.pairwise_map.mpr (ih.imp (fun h e => h (inj _ _ _ e))),
      List.pairwise_map.mpr (ih.imp (fun h e => h (inj _ _ _ e))), ?_⟩
    rintro x ⟨u,_,rfl⟩ y ⟨v,_,rfl⟩ e
    exact Bool.noConfusion (congrFun e 0)

theorem cube_injection_dim (J : Cube m → Cube n) (inj : ∀ x y, J x = J y → x = y) : m ≤ n := by
  have no : ((cubeList m).map J).Nodup := List.pairwise_map.mpr ((cubeList_nodup m).imp
    (fun ne e => ne (inj _ _ e)))
  have len := no.length_le_of_subset (l₂ := cubeList n) (fun _ _ => mem_cubeList _)
  have sz (t : Nat) : (cubeList t).length = 2^t := by
    induction t with
    | zero => simp [cubeList]
    | succ t ih => simp [cubeList, Nat.pow_succ, ih]; omega
  simp [sz] at len
  exact Nat.le_of_not_gt fun h => Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) h) len

def syndrome (A : List (Cube m)) (x : Cube m) : Cube A.length :=
  fun i => dotF2 A[i.val] x

theorem syndrome_add (A : List (Cube m)) (x y : Cube m) :
    syndrome A (vAdd x y) = vAdd (syndrome A x) (syndrome A y) := by funext i; exact dotF2_add_right _ _ _

theorem syndrome_zero_iff (A : List (Cube m)) (x : Cube m) : syndrome A x = vZero ↔ ker A x := by
  constructor
  · intro h a ha
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
    exact congrFun h ⟨i,hi⟩
  · intro h
    funext i; exact h _ (List.getElem_mem ..)

theorem isLinearMap_zero {J : Cube m → Cube n} (h : IsLinearMap J) : J vZero = vZero := by
  simpa using h vZero vZero

private theorem rec_degree_linear_bit {l : BoolOp m} (h : ∀ u v, l (vAdd u v) = (l u ^^ l v)) :
    RecDegree 1 l := by
  apply rec_degree_of_deriv
  intro u
  have e : rawDiff u l = fun _ => l u := by funext x; simp [rawDiff, h, Bool.xor_left_comm]
  rw [e]; exact rec_degree_const _

theorem independent_surjective {A : List (Cube m)} (hi : Independent A) :
    ∀ s, ∃ x, syndrome A x = s := by
  induction A with
  | nil => intro s; exact ⟨vZero, cube_zero_unique _ _⟩
  | cons a A ih =>
    obtain ⟨⟨u,hu,hit⟩,ht⟩ := hi
    intro s
    obtain ⟨x,hx⟩ := ih ht (tail s)
    have zero := (syndrome_zero_iff ..).mpr hu
    let y := if dotF2 a x = s 0 then x else vAdd x u
    refine ⟨y,?_⟩
    funext i
    induction i using Fin.cases with
    | zero =>
      change dotF2 a y = s 0
      simp only [y]; split
      · assumption
      · next he => cases e : dotF2 a x <;> cases e' : s 0 <;> simp_all [dotF2_add_right]
    | succ i =>
      change syndrome A y i = s i.succ
      simp only [y]; split
      · exact congrFun hx i
      · rw [syndrome_add,zero,vAdd_zero]; exact congrFun hx i

open Classical in
noncomputable def sectionMap (A : List (Cube m)) (hi : Independent A) : Cube A.length → Cube m :=
  linSum (fun i => (independent_surjective hi (stdBasis i)).choose)

theorem section_linear (A : List (Cube m)) (hi : Independent A) :
    IsLinearMap (sectionMap A hi) := linSum_add _

theorem section_right (A : List (Cube m)) (hi : Independent A) (x : Cube A.length) :
    syndrome A (sectionMap A hi x) = x := by
  funext j
  let e (i : Fin A.length) := (independent_surjective hi (stdBasis i)).choose
  have he (i : Fin A.length) : dotF2 A[j.val] (e i) = decide (i = j) := by
    have H := congrFun (independent_surjective hi (stdBasis i)).choose_spec j
    simpa only [syndrome,stdBasis,eq_comm] using H
  calc
    dotF2 A[j.val] (linSum e x) = _ := linSum_apply _ (dotF2_add_right _) e x
    _ = x j := by simp only [he]; exact dotF2_stdBasis_left j x

/-- The span in the dual, described by the annihilator of the common kernel. -/
def InSpan (A : List (Cube m)) (v : Cube m) := ∀ x, ker A x → dotF2 v x = false

theorem dotF2_linSum (a : Fin t → Cube m) (s : Cube t) (x : Cube m) :
    dotF2 (linSum a s) x = dotF2 (fun i => dotF2 (a i) x) s :=
  linSum_apply (fun t => dotF2 t x) (fun u v => by simp only [dotF2_comm _ x, dotF2_add_right]) a s

theorem inSpan_of_sum (A : List (Cube m)) (s : Cube A.length) :
    InSpan A (linSum A.get s) := by
  intro x hx
  have eqn : (fun i => dotF2 (A.get i) x) = vZero := funext fun i => hx _ (List.getElem_mem ..)
  rw [dotF2_linSum,eqn,dotF2_comm,dotF2_zero_right]

theorem span_representation {A : List (Cube m)} (hi : Independent A) {v : Cube m}
    (hv : InSpan A v) : ∃ s, v = linSum A.get s := by
  let a := dualMap (sectionMap A hi) v
  refine ⟨a,?_⟩
  have form (x : Cube m) : dotF2 v x = dotF2 (linSum A.get a) x := by
    have h : ker A (vAdd x (sectionMap A hi (syndrome A x))) :=
      (syndrome_zero_iff ..).mp (by rw [syndrome_add, section_right, vAdd_self])
    have eqn := hv _ h
    rw [dotF2_add_right] at eqn
    rw [dotF2_linSum, dotF2_comm _ a]
    change dotF2 v x = dotF2 a (syndrome A x)
    rw [dotF2_dualMap _ (section_linear A hi)]
    simpa using eqn
  funext i
  simpa only [dotF2_comm _ (stdBasis i),dotF2_stdBasis_left] using form (stdBasis i)

theorem independent_of_surjective {A : List (Cube m)} (onto : ∀ s, ∃ x, syndrome A x = s) :
    Independent A := by
  induction A with
  | nil => trivial
  | cons a A ih =>
    obtain ⟨x,he⟩ := onto (cons true vZero)
    have tailEq (x : Cube m) : tail (syndrome (a::A) x) = syndrome A x := by
      funext i; simp [tail,syndrome]
    refine ⟨⟨x,(syndrome_zero_iff ..).mp (by simpa only [tailEq,tail_cons] using congrArg tail he),
      congrFun he 0⟩, ih ?_⟩
    intro s
    obtain ⟨y,hy⟩ := onto (cons false s)
    exact ⟨y,by simpa only [tailEq,tail_cons] using congrArg tail hy⟩

theorem independent_of_dim_length {A : List (Cube m)} (e : dim A = A.length) : Independent A := by
  induction A with
  | nil => trivial
  | cons a A ih =>
    by_cases cuts : ∃ x, ker A x ∧ dotF2 a x = true
    · obtain ⟨B,hB,sz,he⟩ := kernel_basis A
      have cuts' : ∃ x, ker B x ∧ dotF2 a x = true := he ▸ cuts
      have ind' : Independent (a::B) := ⟨cuts',hB⟩
      have eqn : ker (a::B) = ker (a::A) := by funext x; simp [he]
      have d' := kernel_dimension_eq eqn
      rw [independent_dimension ind', e] at d'
      have db := kernel_dimension_eq he
      rw [independent_dimension hB] at db
      exact ⟨cuts,ih (by simp at d'; omega)⟩
    · have eqn : ker (a::A) = ker A := by
        funext x; simp only [ker_cons]; apply propext
        exact ⟨And.right, fun h => ⟨by cases h' : dotF2 a x <;> simp_all, h⟩⟩
      have hh := kernel_dimension_eq eqn
      have le := dimension_le_length A
      simp [e] at hh; omega

/-! ## Extending dual bases and separating subspaces -/

theorem ker_append (A B : List (Cube m)) (x : Cube m) :
    ker (A++B) x ↔ ker A x ∧ ker B x := by
  simp [ker]; grind

theorem extend_basis (A U : List (Cube m)) (hi : Independent U) :
    ∃ E, (∀ e ∈ E, e ∈ A) ∧ Independent (E++U) ∧ ker (E++U) = ker (A++U) := by
  induction A with
  | nil => exact ⟨[],by simp,hi,rfl⟩
  | cons a A ih =>
    obtain ⟨E,sub,ind,eqn⟩ := ih
    by_cases cuts : ∃ x, ker (E++U) x ∧ dotF2 a x = true
    · refine ⟨a::E,?_,⟨cuts,ind⟩,?_⟩
      · intro e he; rcases List.mem_cons.mp he with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub _ h)
      · funext x; simp [eqn]
    · refine ⟨E,fun e h => List.mem_cons_of_mem _ (sub e h),ind,?_⟩
      funext x
      simp only [List.cons_append, ker_cons, eqn]
      apply propext
      exact ⟨fun h => ⟨by cases e : dotF2 a x <;> simp_all,h⟩,And.right⟩

theorem linSum_mem {K : Cube m → Prop} (zero : K vZero)
    (add : ∀ x y, K x → K y → K (vAdd x y)) (a : Fin t → Cube m)
    (mem : ∀ i, K (a i)) (s : Cube t) : K (linSum a s) := by
  induction t with
  | zero => exact zero
  | succ t ih =>
    apply add
    · split <;> first | exact mem _ | exact zero
    · exact ih _ (fun i => mem i.succ) _

/-- A point outside a linear subspace is detected by one homogeneous equation. -/
theorem separating_form (K : Cube m → Prop) (zero : K vZero)
    (add : ∀ x y, K x → K y → K (vAdd x y)) {x : Cube m} (out : ¬ K x) :
    ∃ a, dotF2 a x = true ∧ ∀ z, K z → dotF2 a z = false := by
  classical
  let rows := (cubeList m).filter fun y => decide (K y)
  obtain ⟨B,sub,hi,eqn⟩ := extend_basis rows [] trivial
  simp only [List.append_nil] at hi eqn
  have ne : ¬ InSpan B x := by
    intro h
    obtain ⟨s,rfl⟩ := span_representation hi h
    exact out (linSum_mem zero add B.get (fun i => of_decide_eq_true
      (List.mem_filter.mp (sub _ (List.getElem_mem ..))).2) s)
  apply Classical.byContradiction
  intro no
  apply ne
  intro a ha
  cases e : dotF2 x a
  · rfl
  · apply False.elim
    apply no
    refine ⟨a, (dotF2_comm ..).trans e, ?_⟩
    intro z hz
    rw [dotF2_comm]
    exact (eqn ▸ ha : ker rows a) z (List.mem_filter.mpr ⟨mem_cubeList _, decide_eq_true hz⟩)

theorem ker_dualMap (J : Cube n → Cube m) (lin : IsLinearMap J) (A : List (Cube m)) :
    ker (A.map (dualMap J)) = fun x => ker A (J x) := by
  funext x; simp [ker, dotF2_dualMap _ lin]

theorem dualMap_add (J : Cube n → Cube m) (x y : Cube m) :
    dualMap J (vAdd x y) = vAdd (dualMap J x) (dualMap J y) := by
  funext i
  exact dotF2_add_left x y (J (stdBasis i))

/-- A projection onto the common kernel, with biorthogonal witnesses for
the independent equations defining its complementary space. -/
theorem ker_projection {n : ℕ} (A : List (Cube n)) :
    ∃ (B : List (Cube n)) (s : Fin B.length → Cube n) (P : Cube n → Cube n),
      Independent B ∧ B.length ≤ A.length ∧ ker B = ker A ∧ IsLinearMap P ∧
      (∀ x, ker A (P x)) ∧ (∀ x, ker A x → P x = x) ∧
      (∀ x, vAdd x (P x) = linSum s (syndrome B x)) ∧
      (∀ i j : Fin B.length, dotF2 B[i.val] (s j) = decide (i = j)) := by
  obtain ⟨B, hi, hlen, hker⟩ := kernel_basis A
  let s (i : Fin B.length) := (independent_surjective hi (stdBasis i)).choose
  let Q (x : Cube n) := sectionMap B hi (syndrome B x)
  let P (x : Cube n) := vAdd x (Q x)
  have hQ (x y : Cube n) : Q (vAdd x y) = vAdd (Q x) (Q y) :=
    (congrArg (sectionMap B hi) (syndrome_add B x y)).trans (section_linear B hi _ _)
  refine ⟨B, s, P, hi, hlen, hker, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    change vAdd (vAdd x y) (Q (vAdd x y)) = vAdd (vAdd x (Q x)) (vAdd y (Q y))
    rw [hQ]
    funext i
    simp only [vAdd]
    cases x i <;> cases y i <;> cases Q x i <;> cases Q y i <;> rfl
  · intro x
    rw [← hker, ← syndrome_zero_iff]
    simp only [P, Q, syndrome_add, section_right, vAdd_self]
  · intro x hx
    have hz : syndrome B x = vZero := (syndrome_zero_iff ..).mpr (hker ▸ hx)
    simp only [P, Q, hz, isLinearMap_zero (section_linear B hi), vAdd_zero]
  · intro x
    exact vAdd_cancel_left x (Q x)
  · intro i j
    exact congrFun (independent_surjective hi (stdBasis j)).choose_spec i

theorem kerCard_ge_two_pow {n : ℕ} (A : List (Cube n)) :
    2 ^ n ≤ 2 ^ A.length * kerCard A := by
  obtain ⟨B, hi, hlen, hker⟩ := kernel_basis A
  have hc : kerCard B = kerCard A := by unfold kerCard; rw [hker]
  calc
    2 ^ n = 2 ^ B.length * kerCard B := (independent_kernel_card hi).symm
    _ ≤ 2 ^ A.length * kerCard A := by
      rw [hc]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hlen)

@[simp] theorem ind_support (x : Cube m) : ind (supportList x) = x := by
  funext i; simp [ind]

/-- A squarefree monomial evaluates to one precisely on the supermasks of its support. -/
def monomial (s x : Cube m) := (supportList s).all x

theorem monomial_true (s x : Cube m) : monomial s x = true ↔
    ∀ i, s i = true → x i = true := by simp [monomial]

theorem monomial_cons (a b : Bool) (s x : Cube m) :
    monomial (cons a s) (cons b x) = ((!a || b) && monomial s x) := by
  cases a <;> cases b <;> simp [monomial,supportList, List.all_map, Function.comp_def, cons]

/-- Unnormalised parity sum. Its two summands enumerate the two disjoint head-bit choices. -/
def paritySum : {m : Nat} → BoolOp m → Bool
  | 0, f => f vZero
  | _+1, f => paritySum (sect false f) ^^ paritySum (sect true f)

theorem paritySum_add (f g : BoolOp m) : paritySum (addF f g) = (paritySum f ^^ paritySum g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have e (b) : sect b (addF f g) = addF (sect b f) (sect b g) := rfl
    simp only [paritySum,e,ih]
    cases paritySum (sect false f) <;> cases paritySum (sect true f) <;>
      cases paritySum (sect false g) <;> cases paritySum (sect true g) <;> rfl

@[simp] theorem paritySum_false : paritySum (m := m) (fun _ => false) = false := by
  have e := paritySum_add (m := m) (fun _ => false) (fun _ => false)
  change paritySum (fun _ : Cube m => false) = _ at e
  simpa only [Bool.xor_self] using e

def evalMultilinear (a : BoolOp m) (x : Cube m) := paritySum (fun s => a s && monomial s x)

theorem evalMultilinear_add (a b : BoolOp m) (x : Cube m) :
    evalMultilinear (addF a b) x = (evalMultilinear a x ^^ evalMultilinear b x) := by
  have e (s) : (addF a b s && monomial s x) =
      ((a s && monomial s x) ^^ (b s && monomial s x)) := by
    cases monomial s x <;> simp [addF]
  exact (congrArg paritySum (funext e)).trans
    (paritySum_add (fun s => a s && monomial s x) (fun s => b s && monomial s x))

/-- The Möbius coefficient at x is the parity of the truth table on the submasks of x. -/
theorem anfRec_submasks (f : BoolOp m) (x : Cube m) : anfRec f x = evalMultilinear f x := by
  induction m with
  | zero =>
    change f x = (f vZero && true)
    rw [cube_zero_unique x vZero,Bool.and_true]
  | succ m ih =>
    have e (a b : Bool) (t : Cube m) :
        sect a (fun s => f s && monomial s (cons b (tail x))) t =
          (sect a f t && ((!a || b) && monomial t (tail x))) := by
      simp only [sect,monomial_cons]
    rw [← cons_tail x]
    cases x 0
    · rw [anf_cons_false,ih]
      symm
      change (_ ^^ _) = evalMultilinear (sect false f) (tail x)
      have hz : sect true (fun s => f s && monomial s (cons false (tail x))) = fun _ => false :=
        funext fun t => by simp [e]
      have hb : sect false (fun s => f s && monomial s (cons false (tail x))) =
          fun t => sect false f t && monomial t (tail x) := funext fun t => by simp [e]
      rw [hz,hb,paritySum_false,Bool.xor_false]; rfl
    · rw [anf_cons_true,ih,diff,evalMultilinear_add]
      have hb (a : Bool) : sect a (fun s => f s && monomial s (cons true (tail x))) =
          fun t => sect a f t && monomial t (tail x) := funext fun t => by simp [e]
      change _ = (paritySum (sect false _) ^^ paritySum (sect true _))
      rw [hb,hb]; rfl

theorem anf_representation (f : BoolOp m) : evalMultilinear (anfRec f) = f :=
  (funext (anfRec_submasks (anfRec f))).symm.trans (anfRec_involution f)

theorem anf_unique {a f : BoolOp m} (h : evalMultilinear a = f) : a = anfRec f :=
  (anfRec_involution a).symm.trans (congrArg anfRec ((funext (anfRec_submasks a)).trans h))

/-! ## Identifying the recursive Möbius transform with the powerset transform -/

private theorem paritySum_eq_count (f : BoolOp m) :
    paritySum f = decide (countOnes f % 2 = 1) := by
  induction m with
  | zero => change f vZero = decide ((f vZero).toNat % 2 = 1); cases f vZero <;> rfl
  | succ m ih => rw [paritySum, countOnes, ih, ih, ← parity_add]

theorem anfCoeff_eq_anfRec {n : ℕ} (f : BoolOp n) (S : Finset (Fin n)) :
    anfCoeff f S = anfRec f (indSet S) := by
  classical
  rw [anfRec_submasks, evalMultilinear, paritySum_eq_count, countOnes_eq_filter_card]
  unfold anfCoeff finsetXor
  apply congrArg (fun k : ℕ => decide (k % 2 = 1))
  apply Finset.card_bij (fun T _ => indSet T)
  · intro T hT
    obtain ⟨ht, hf⟩ := Finset.mem_filter.mp hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true_iff.mpr ⟨hf, ?_⟩⟩
    apply (monomial_true _ _).mpr
    intro i hi
    exact decide_eq_true ((Finset.mem_powerset.mp ht) (of_decide_eq_true hi))
  · intro A _ B _ eqn
    simpa only [filter_indSet] using congrArg
      (fun x : Cube n => Finset.univ.filter (fun i => x i = true)) eqn
  · intro x hx
    obtain ⟨hf, hm⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hx).2
    refine ⟨Finset.univ.filter (fun i => x i = true), Finset.mem_filter.mpr ⟨?_, ?_⟩, indSet_filter x⟩
    · apply Finset.mem_powerset.mpr
      intro i hi
      exact of_decide_eq_true ((monomial_true _ _).mp hm i (Finset.mem_filter.mp hi).2)
    · simpa only [indSet_filter] using hf

theorem hasDegLe_iff_anfRec {n d : ℕ} (f : BoolOp n) :
    HasDegLe d f ↔ ∀ s : Cube n, anfRec f s = true → wt s ≤ d := by
  constructor
  · intro h s hs
    exact h (Finset.univ.filter (fun i => s i = true))
      (by simpa only [anfCoeff_eq_anfRec, indSet_filter] using hs)
  · intro h S hS
    simpa only [wt_indSet] using h (indSet S) ((anfCoeff_eq_anfRec f S) ▸ hS)

private theorem degree_rec_iff (f : BoolOp m) : HasDegLe d f ↔ RecDegree d f := by
  simp only [hasDegLe_iff_anfRec, wt_eq_wtRec, RecDegree]

theorem anf_involution {n : ℕ} (f : BoolOp n) (x : Cube n) :
    finsetXor (Finset.univ.filter (fun i => x i = true)).powerset (fun S => anfCoeff f S) = f x := by
  simp_rw [anfCoeff_eq_anfRec]
  change anfCoeff (anfRec f) _ = f x
  rw [anfCoeff_eq_anfRec, indSet_filter, anfRec_involution]

theorem anf_add {n : ℕ} (f g : BoolOp n) (S : Finset (Fin n)) :
    anfCoeff (fun x => xor (f x) (g x)) S = xor (anfCoeff f S) (anfCoeff g S) :=
  finsetXor_xor S.powerset _ _

theorem anf_eq_of_coeff {n : ℕ} {f g : BoolOp n} (h : ∀ S, anfCoeff f S = anfCoeff g S) :
    f = g := by
  funext x
  rw [← anf_involution f x, ← anf_involution g x]
  exact finsetXor_congr rfl (fun S _ => h S)

/-! ## The degree filtration -/

theorem degree_mono {f : BoolOp m} (hf : HasDegLe d f) (h : d ≤ e) : HasDegLe e f :=
  fun S hs => (hf S hs).trans h

theorem degree_const (b : Bool) : HasDegLe d (fun _ : Cube m => b) :=
  (degree_rec_iff _).mpr (rec_degree_const b)

theorem degree_zero_constant {f : BoolOp m} (hf : HasDegLe 0 f) (x y : Cube m) : f x = f y :=
  rec_degree_zero_constant ((degree_rec_iff _).mp hf) x y

theorem degree_coord (i : Fin m) : HasDegLe 1 (fun x : Cube m => x i) :=
  (degree_rec_iff _).mpr (rec_degree_coord i)

theorem degree_add {f g : BoolOp m} (hf : HasDegLe d f) (hg : HasDegLe d g) :
    HasDegLe d (addF f g) :=
  (degree_rec_iff _).mpr (rec_degree_add ((degree_rec_iff _).mp hf) ((degree_rec_iff _).mp hg))

theorem degree_mul {f g : BoolOp m} (hf : HasDegLe d f) (hg : HasDegLe e g) :
    HasDegLe (d + e) (mulF f g) :=
  (degree_rec_iff _).mpr (rec_degree_mul ((degree_rec_iff _).mp hf) ((degree_rec_iff _).mp hg))

theorem degree_finsetXor (s : Finset α) (f : α → BoolOp m)
    (h : ∀ i ∈ s, HasDegLe d (f i)) :
    HasDegLe d (fun x => finsetXor s (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [finsetXor_empty] using (degree_const (m := m) (d := d) false)
  | insert a s ha ih =>
    simp only [finsetXor_insert ha]
    exact degree_add (h a (Finset.mem_insert_self ..))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The Boolean product is true precisely when each factor is true. -/
def finsetProd (s : Finset α) (f : α → Bool) : Bool :=
  decide (∀ i ∈ s, f i = true)

theorem degree_finsetProd (s : Finset α) (f : α → BoolOp m) (bounds : α → ℕ)
    (h : ∀ i ∈ s, HasDegLe (bounds i) (f i)) :
    HasDegLe (∑ i ∈ s, bounds i) (fun x => finsetProd s (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [finsetProd] using (degree_const (m := m) (d := 0) true)
  | insert a s ha ih =>
    have prod (x : Cube m) : finsetProd (insert a s) (fun i => f i x) =
        (f a x && finsetProd s (fun i => f i x)) := by
      apply Bool.eq_iff_iff.mpr
      simp [finsetProd]
    simp only [Finset.sum_insert ha, prod]
    exact degree_mul (h a (Finset.mem_insert_self ..))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem degree_linear_bit {l : BoolOp m} (h : ∀ u v, l (vAdd u v) = xor (l u) (l v)) :
    HasDegLe 1 l := (degree_rec_iff _).mpr (rec_degree_linear_bit h)

theorem degree_affine_comp {f : BoolOp m} (hf : HasDegLe d f) (A : Cube n → Cube m)
    (hA : ∀ i, HasDegLe 1 (fun x => A x i)) : HasDegLe d (fun x => f (A x)) :=
  (degree_rec_iff _).mpr (rec_degree_affine_comp ((degree_rec_iff _).mp hf) A
    (fun i => (degree_rec_iff _).mp (hA i)))

theorem degree_linear_comp {f : BoolOp m} (hf : HasDegLe d f) (A : Cube n → Cube m)
    (hA : IsLinearMap A) : HasDegLe d (fun x => f (A x)) :=
  degree_affine_comp hf A (fun i => degree_linear_bit (fun x y => congrFun (hA x y) i))

theorem degree_minor {f : BoolOp m} (hf : HasDegLe d f) (π : Fin m → Fin n) :
    HasDegLe d (minor f π) := degree_affine_comp hf _ (fun i => degree_coord (π i))

theorem degree_rawDiff {f : BoolOp m} (hf : HasDegLe d f) (u : Cube m) :
    HasDegLe (d - 1) (rawDiff u f) :=
  (degree_rec_iff _).mpr (hasRecDegree_deriv ((degree_rec_iff _).mp hf) u)

theorem degree_translate {f : BoolOp m} (hf : HasDegLe d f) (u : Cube m) :
    HasDegLe d (fun x => f (vAdd x u)) :=
  (degree_rec_iff _).mpr (rec_degree_translate ((degree_rec_iff _).mp hf) u)

theorem degree_normCompDeriv {f : BoolOp m} (hf : HasDegLe d f) :
    HasDegLe (d - 1) (normCompDeriv f) := by
  have he : normCompDeriv f = addF (rawDiff vOne f) (fun _ => f vOne) := by
    funext x
    simp only [normCompDeriv, addF, rawDiff, vAdd_comm vOne x]
  rw [he]
  exact degree_add (degree_rawDiff hf vOne) (degree_const _)

theorem degree_of_rawDiff {f : BoolOp m} (h : ∀ u, HasDegLe d (rawDiff u f)) :
    HasDegLe (d + 1) f :=
  (degree_rec_iff _).mpr (rec_degree_of_deriv (fun u => (degree_rec_iff _).mp (h u)))

theorem degree_two_of_third_zero {f : BoolOp m}
    (h : ∀ u v w x, rawDiff u (rawDiff v (rawDiff w f)) x = false) : HasDegLe 2 f :=
  (degree_rec_iff _).mpr (rec_degree_two_of_third_zero h)

theorem sparse_shift_cover {f : BoolOp m} (hf : HasDegLe d f) (hn : ∃ x, f x = true) :
    ∃ a : List (Cube m), a.length ≤ 2^d ∧ (∀ u ∈ a, wt u ≤ d) ∧
      ∀ x, ∃ u ∈ a, f (vAdd x u) = true := by
  simpa only [wt_eq_wtRec] using rec_sparse_shift_cover ((degree_rec_iff _).mp hf) hn

theorem anf_sparse_nonvanishing {n d : ℕ} {f : BoolOp n} (hf : HasDegLe d f)
    (hn : ∃ x, f x = true) : ∃ x, f x = true ∧ wt x ≤ d := by
  simpa only [wt_eq_wtRec] using nonzero_has_sparse_one ((degree_rec_iff _).mp hf) hn

theorem anf_density_lower_bound {n d : ℕ} {f : BoolOp n} (hf : HasDegLe d f)
    (hn : ∃ x, f x = true) :
    2 ^ n ≤ 2 ^ d * (Finset.univ.filter (fun x : Cube n => f x = true)).card := by
  simpa only [countOnes_eq_filter_card] using nonzero_density_lower_bound ((degree_rec_iff _).mp hf) hn

theorem quadratic_bias_sq_le_rad_card {q : BoolOp m} (hq : HasDegLe 2 q) :
    biasSum q ^ 2 ≤ 2 ^ m * (radCard q : ℤ) :=
  rec_quadratic_bias_sq_le_rad_card ((degree_rec_iff _).mp hq)

/-! ## From cubic bias to a subspace with quadratic cosets -/

private theorem sum_nonzero {g : Cube m → Int} (h : sumI g ≠ 0) : ∃ x, g x ≠ 0 := by
  apply Classical.byContradiction
  intro nh
  have e : g = fun _ => 0 := funext fun x => Classical.byContradiction fun hx => nh ⟨x,hx⟩
  simp [e, sumI_const] at h

private theorem conv_witness {g h : Cube m → Int} {x : Cube m} (hn : convolution g h x ≠ 0) :
    ∃ y z, x = vAdd y z ∧ g y ≠ 0 ∧ h z ≠ 0 := by
  obtain ⟨u,hu⟩ := sum_nonzero hn
  change g u * h (vAdd x u) ≠ 0 at hu
  exact ⟨u,vAdd x u, by rw [vAdd_comm u, vAdd_cancel_right], fun e => hu (by simp [e]),
    fun e => hu (by simp [e])⟩

private theorem origin_sum_le {g : Cube m → Int} (hn : ∀ x, 0 ≤ g x) :
    g vZero ≤ sumI g := by
  induction m with
  | zero => exact Int.le_refl _
  | succ m ih =>
    have h₀ := ih (g := fun x => g (cons false x)) (fun x => hn _)
    have h₁ := ih (g := fun x => g (cons true x)) (fun x => hn _)
    have zero : cons false (vZero : Cube m) = vZero := cons_tail (vZero : Cube (m+1))
    rw [zero] at h₀
    have := hn (cons true vZero)
    simp only [sumI]; omega

/-- An integer form of the fourfold sumset lemma. The threshold is scaled by
a power of the reciprocal density so that both estimates use integer squares. -/
theorem fourfold_sumset_kernel (D : BoolOp m) (a : Nat) (mass : 2^m ≤ a * countOnes D) :
    ∃ A : List (Cube m), A.length ≤ 2*a^4 ∧ ∀ h, ker A h →
      ∃ u v w z, h = vAdd (vAdd u v) (vAdd w z) ∧
        D u = true ∧ D v = true ∧ D w = true ∧ D z = true := by
  let n := (2 : Int)^m
  let B := (2*a^4 : Int)
  let g (x : Cube m) : Int := (D x).toNat
  let F := fourierSum g
  let large (χ : Cube m) := decide (n^2 ≤ B * F χ ^ 2)
  let A := (cubeList m).filter large
  have npos : 0 < n := Int.pow_pos (by decide)
  have n2pos : 0 < n^2 := Int.pow_pos npos
  have Bpos : 0 < B := by
    have hp := Nat.two_pow_pos m
    have ha : 0 < a := by cases a <;> simp_all
    exact Int.mul_pos (by decide) (Int.pow_pos (by omega))
  have squares : sumI (fun x => (F x)^2) ≤ n^2 := by
    rw [show (fun x => F x ^ 2) = (fun x => fourierSum g x ^ 2) from rfl, parseval_int]
    have le := sumI_mono (g := fun x => g x ^ 2) (h := fun _ => 1) (by
      intro x; cases e : D x <;> simp [g,e])
    simp [sumI_const] at le
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt npos)) (by change n*n ≤ n^2; grind)
  have sqpos (x : Cube m) : 0 ≤ F x^2 := Int.sq_nonneg _
  have heavy (x : Cube m) : ((large x).toNat : Int) * n^2 ≤ B * F x^2 := by
    by_cases e : n^2 ≤ B * F x^2
    · simp [large,e]
    · simpa [large,e] using Int.mul_nonneg (Int.le_of_lt Bpos) (sqpos x)
  have size := sumI_mono heavy
  simp only [Int.mul_comm _ (n^2), sumI_mul, sumI_indicator] at size
  have sb := Int.mul_le_mul_of_nonneg_left squares (Int.le_of_lt Bpos)
  have lenI : (countOnes large : Int) ≤ B := by
    apply Int.le_of_mul_le_mul_left (a := n^2) _ n2pos
    rw [Int.mul_comm (n^2) B]
    omega
  refine ⟨A, ?_, ?_⟩
  · rw [show A.length = countOnes large from length_filter_cube _]
    apply Int.ofNat_le.mp
    simpa [B] using lenI
  · intro h hker
    have Dz : F vZero = (countOnes D : Int) := by
      simp [F, fourierSum, g, boolSign, sumI_indicator]
    have fourth : n^4 ≤ (a : Int)^4 * F vZero ^ 4 := by
      have hh := Int.ofNat_le.mpr (Nat.pow_le_pow_left mass 4)
      simpa [n, Dz, Int.mul_pow] using hh
    have bigSign (x : Cube m) (hx : large x = true) : dotF2 h x = false :=
      (dotF2_comm h x).trans (hker x (List.mem_filter.mpr ⟨mem_cubeList x, hx⟩))
    let kept (x : Cube m) := if dotF2 h x then 0 else B * F x^4
    have hn (x : Cube m) : 0 ≤ kept x := by
      unfold kept; split
      · omega
      · exact Int.mul_nonneg (Int.le_of_lt Bpos) (Int.pow_nonneg_of_even (by decide))
    have ec (x : Cube m) :
        kept x ≤ B * (F x^4 * boolSign (dotF2 h x)) + n^2 * F x^2 := by
      cases e : dotF2 h x
      · have := Int.mul_nonneg (Int.le_of_lt n2pos) (sqpos x)
        simp [kept, e, boolSign]; omega
      · have sm : B * F x^2 ≤ n^2 := by
          apply Int.le_of_not_gt; intro he
          have := bigSign x (decide_eq_true (Int.le_of_lt he))
          simp [e] at this
        have hh := Int.mul_le_mul_of_nonneg_right sm (sqpos x)
        simp [kept, e, boolSign]; grind
    have total := Int.le_trans (origin_sum_le hn) (sumI_mono ec)
    simp only [kept, dotF2_zero_right, Bool.false_eq_true, ↓reduceIte, sumI_add, sumI_mul] at total
    have err := Int.mul_le_mul_of_nonneg_left squares (Int.le_of_lt n2pos)
    have grow : n^4 < B * F vZero ^ 4 := by
      change n^4 < (2*(a : Int)^4) * _
      have : 0 < n^4 := Int.pow_pos npos
      grind
    have err' : n^2 * sumI (fun x => F x ^ 2) ≤ n^4 := by grind
    have live : sumI (fun x => F x^4 * boolSign (dotF2 h x)) ≠ 0 := by
      intro he
      rw [he] at total
      omega
    rw [← conv4_int g h] at live
    obtain ⟨p,q,hv,hp,hq⟩ := conv_witness (fun he => live (by rw [he, Int.mul_zero]))
    obtain ⟨u,v,rfl,hu,hv'⟩ := conv_witness hp
    obtain ⟨w,z,rfl,hw,hz⟩ := conv_witness hq
    refine ⟨u,v,w,z,hv, ?_⟩
    simpa [g] using And.intro hu (And.intro hv' (And.intro hw hz))

end PCSP45.F2Core
