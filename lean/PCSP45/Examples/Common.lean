module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Common Utilities for `PCSP45.Examples`

Self-contained algebraic helpers over `𝔽₂` and `ℤ`:
1. `finsetXor` algebra (empty, insert, union, XOR linearity, bijection, Fubini).
2. `anfCoeff` recursion and `HasDegLe` closure under XOR, multiplication, affine composition,
   and `elemSym` ANF coefficients + mod-8 binomial periodicity.
3. Explicit `Cube k ≃ Fin (2 ^ k)` encoding via `Nat.testBit`.
4. Coordinate transposition `swapCoord` and `Interchangeable` equivalence classes.
5. Unconditional Lovett inequality (`ar ≤ pr`) and diagonal-tensor essential-rank lower bounds.
-/

namespace PCSP45.Examples.Common

open PCSP45.SpecGate PCSP45.Contracts

/-! ## 1. `finsetXor` Algebra -/

theorem bool_xor_eq_true_iff (a b : Bool) : (xor a b = true) ↔ (a ≠ b) := by
  cases a <;> cases b <;> decide

theorem bool_xor_comm (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem bool_xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_xor_self (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem bool_xor_false (a : Bool) : xor a false = a := by
  cases a <;> rfl

theorem bool_false_xor (a : Bool) : xor false a = a := by
  cases a <;> rfl

theorem decide_mod2_add (a b : ℕ) :
    decide ((a + b) % 2 = 1) = xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [Nat.add_mod, ha, hb]

theorem finsetXor_empty {α : Type*} (f : α → Bool) :
    finsetXor (∅ : Finset α) f = false := by
  simp [finsetXor]

theorem finsetXor_congr {α : Type*} {s t : Finset α} {f g : α → Bool}
    (hs : s = t) (hfg : ∀ a ∈ t, f a = g a) :
    finsetXor s f = finsetXor t g := by
  subst hs
  unfold finsetXor
  apply congrArg (fun k => decide (k % 2 = 1))
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨ha, hf⟩ => ⟨ha, (hfg a ha) ▸ hf⟩, fun ⟨ha, hg⟩ => ⟨ha, (hfg a ha).symm ▸ hg⟩⟩

theorem finsetXor_const_false {α : Type*} (s : Finset α) :
    finsetXor s (fun _ => false) = false := by
  simp [finsetXor]

theorem finsetXor_union {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) (f : α → Bool) :
    finsetXor (s ∪ t) f = xor (finsetXor s f) (finsetXor t f) := by
  unfold finsetXor
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]
  exact decide_mod2_add _ _

theorem finsetXor_insert {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∉ s) (f : α → Bool) :
    finsetXor (insert a s) f = xor (f a) (finsetXor s f) := by
  unfold finsetXor
  rw [Finset.filter_insert]
  split_ifs with hfa
  · rw [Finset.card_insert_of_notMem (by simp [ha])]
    rw [Nat.add_comm]
    rw [decide_mod2_add]
    simp [hfa]
  · have hfb : f a = false := by cases h : f a <;> simp_all
    simp [hfb]

theorem finsetXor_singleton {α : Type*} (a : α) (f : α → Bool) :
    finsetXor ({a} : Finset α) f = f a := by
  classical
  change finsetXor (insert a ∅) f = f a
  rw [finsetXor_insert (by simp), finsetXor_empty, bool_xor_false]

theorem finsetXor_xor {α : Type*} (s : Finset α) (f g : α → Bool) :
    finsetXor s (fun a => xor (f a) (g a)) = xor (finsetXor s f) (finsetXor s g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetXor_empty]
  | insert a s ha ih =>
    rw [finsetXor_insert ha, finsetXor_insert ha, finsetXor_insert ha, ih]
    cases f a <;> cases g a <;> cases finsetXor s f <;> cases finsetXor s g <;> rfl

theorem finsetXor_const_and {α : Type*} (s : Finset α) (c : Bool) (f : α → Bool) :
    finsetXor s (fun a => c && f a) = (c && finsetXor s f) := by
  cases c
  · simp [finsetXor_const_false]
  · simp

theorem finsetXor_eq_sum_zmod2 {α : Type*} (s : Finset α) (f : α → Bool) :
    finsetXor s f = decide ((∑ a ∈ s, (f a).toNat) % 2 = 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetXor_empty]
  | insert a s ha ih =>
    rw [finsetXor_insert ha, Finset.sum_insert ha, decide_mod2_add, ih]
    cases f a <;> rfl

theorem finsetXor_bij {α β : Type*} {s : Finset α} {t : Finset β}
    {f : α → Bool} {g : β → Bool}
    (i : (a : α) → a ∈ s → β)
    (hi : ∀ a ha, i a ha ∈ t)
    (inj : ∀ a₁ ha₁ a₂ ha₂, i a₁ ha₁ = i a₂ ha₂ → a₁ = a₂)
    (surj : ∀ b ∈ t, ∃ a ha, i a ha = b)
    (h : ∀ a ha, f a = g (i a ha)) :
    finsetXor s f = finsetXor t g := by
  rw [finsetXor_eq_sum_zmod2, finsetXor_eq_sum_zmod2]
  apply congrArg (fun k => decide (k % 2 = 1))
  refine Finset.sum_bij (f := fun a => (f a).toNat) (g := fun b => (g b).toNat)
    i hi inj surj (fun a ha => congrArg Bool.toNat (h a ha))

theorem finsetXor_image {α β : Type*} [DecidableEq β] {s : Finset α}
    (e : α → β) (he : Set.InjOn e (s : Set α)) (f : β → Bool) :
    finsetXor (s.image e) f = finsetXor s (fun a => f (e a)) := by
  symm
  refine finsetXor_bij (fun a _ => e a) (fun a ha => Finset.mem_image_of_mem e ha)
    (fun a₁ ha₁ a₂ ha₂ h => he ha₁ ha₂ h) ?_ (fun _ _ => rfl)
  intro b hb
  rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
  exact ⟨a, ha, rfl⟩

theorem finsetXor_prod {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → Bool) :
    finsetXor (s ×ˢ t) (fun p => f p.1 p.2) = finsetXor s (fun a => finsetXor t (fun b => f a b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetXor_empty]
  | insert a s ha ih =>
    have hdisj : Disjoint ({a} ×ˢ t) (s ×ˢ t) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_product, Finset.mem_singleton] at hp1 hp2
      exact ha (hp1.1 ▸ hp2.1)
    have hunion : insert a s ×ˢ t = ({a} ×ˢ t) ∪ (s ×ˢ t) := by
      ext ⟨x, y⟩; simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton]; tauto
    rw [hunion, finsetXor_union hdisj, finsetXor_insert ha, ← ih]
    congr 1
    symm
    refine finsetXor_bij (fun b _ => (a, b)) (fun b hb => by simp [hb])
      (fun _ _ _ _ h => congrArg Prod.snd h) ?_ (fun _ _ => rfl)
    intro p hp
    simp only [Finset.mem_product, Finset.mem_singleton] at hp
    exact ⟨p.2, hp.2, Prod.ext hp.1.symm rfl⟩

theorem finsetXor_comm {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → Bool) :
    finsetXor s (fun a => finsetXor t (fun b => f a b)) =
    finsetXor t (fun b => finsetXor s (fun a => f a b)) := by
  rw [← finsetXor_prod, ← finsetXor_prod]
  refine finsetXor_bij (fun p _ => (p.2, p.1))
    (fun p hp => by simp only [Finset.mem_product] at hp ⊢; exact ⟨hp.2, hp.1⟩)
    (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq => ⟨(q.2, q.1), by simp only [Finset.mem_product] at hq ⊢; exact ⟨hq.2, hq.1⟩, rfl⟩)
    (fun _ _ => rfl)

theorem finsetXor_subset_of_zero {α : Type*} {s t : Finset α} (hst : s ⊆ t)
    {f : α → Bool} (h0 : ∀ a ∈ t, a ∉ s → f a = false) :
    finsetXor t f = finsetXor s f := by
  classical
  have hsplit : t = s ∪ (t \ s) := (Finset.union_sdiff_of_subset hst).symm
  rw [hsplit, finsetXor_union Finset.disjoint_sdiff]
  have hzero : finsetXor (t \ s) f = false := by
    rw [finsetXor_congr rfl (fun a ha => h0 a (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp ha).2)]
    exact finsetXor_const_false _
  rw [hzero, bool_xor_false]

/-! ## 2. ANF Recursion, `HasDegLe` Algebra, and `elemSym` -/

def consCube {n : ℕ} (b : Bool) (x : Cube n) : Cube (n + 1) := Fin.cases b x
def tailCube {n : ℕ} (x : Cube (n + 1)) : Cube n := fun i => x i.succ
def sectOp {n : ℕ} (b : Bool) (f : BoolOp (n + 1)) : BoolOp n := fun x => f (consCube b x)
def diffOp {n : ℕ} (f : BoolOp (n + 1)) : BoolOp n := fun x => xor (sectOp false f x) (sectOp true f x)

@[simp] theorem consCube_zero {n : ℕ} (b : Bool) (x : Cube n) : consCube b x 0 = b := rfl
@[simp] theorem consCube_succ {n : ℕ} (b : Bool) (x : Cube n) (i : Fin n) :
    consCube b x i.succ = x i := rfl

theorem indSet_map_succ {n : ℕ} (T : Finset (Fin n)) :
    indSet (T.map ⟨Fin.succ, Fin.succ_injective n⟩) = consCube false (indSet T) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [indSet, consCube]
  · intro j; simp [indSet, consCube]

theorem indSet_insert_zero_map_succ {n : ℕ} (T : Finset (Fin n)) :
    indSet (insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩)) = consCube true (indSet T) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [indSet, consCube]
  · intro j; simp [indSet, consCube]

def tailSet {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.succ ∈ S)

@[simp] theorem mem_tailSet {n : ℕ} (S : Finset (Fin (n + 1))) (i : Fin n) :
    i ∈ tailSet S ↔ i.succ ∈ S := by
  simp [tailSet]

theorem eq_map_succ_tailSet {n : ℕ} {S : Finset (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∉ S) :
    S = (tailSet S).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [h0]
  · intro j; simp [tailSet]

theorem eq_insert_zero_map_succ_tailSet {n : ℕ} {S : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ S) :
    S = insert 0 ((tailSet S).map ⟨Fin.succ, Fin.succ_injective n⟩) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [h0]
  · intro j; simp [tailSet]

theorem card_tailSet_of_notMem {n : ℕ} {S : Finset (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∉ S) :
    (tailSet S).card = S.card := by
  conv_rhs => rw [eq_map_succ_tailSet h0]
  simp

theorem card_tailSet_of_mem {n : ℕ} {S : Finset (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∈ S) :
    (tailSet S).card + 1 = S.card := by
  conv_rhs => rw [eq_insert_zero_map_succ_tailSet h0]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]

theorem anfCoeff_notMem_zero {n : ℕ} (f : BoolOp (n + 1)) {S : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ S) :
    anfCoeff f S = anfCoeff (sectOp false f) (tailSet S) := by
  unfold anfCoeff
  symm
  refine finsetXor_bij (fun T _ => T.map ⟨Fin.succ, Fin.succ_injective n⟩) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    rw [eq_map_succ_tailSet h0]
    exact Finset.map_subset_map.mpr hT
  · intro T₁ _ T₂ _ h
    ext i
    have h' : i.succ ∈ T₁.map ⟨Fin.succ, Fin.succ_injective n⟩ ↔
              i.succ ∈ T₂.map ⟨Fin.succ, Fin.succ_injective n⟩ := by rw [h]
    simpa using h'
  · intro U hU
    rw [Finset.mem_powerset] at hU
    have hU0 : (0 : Fin (n + 1)) ∉ U := fun h => h0 (hU h)
    refine ⟨tailSet U, ?_, (eq_map_succ_tailSet hU0).symm⟩
    rw [Finset.mem_powerset]
    intro i hi
    exact (mem_tailSet S i).mpr (hU ((mem_tailSet U i).mp hi))
  · intro T _
    simp [sectOp, indSet_map_succ]

theorem anfCoeff_mem_zero {n : ℕ} (f : BoolOp (n + 1)) {S : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ S) :
    anfCoeff f S = anfCoeff (diffOp f) (tailSet S) := by
  classical
  unfold anfCoeff
  rw [eq_insert_zero_map_succ_tailSet h0]
  set M := (tailSet S).map ⟨Fin.succ, Fin.succ_injective n⟩
  have hM0 : (0 : Fin (n + 1)) ∉ M := by simp [M]
  have hpow : (insert (0 : Fin (n + 1)) M).powerset =
      M.powerset ∪ M.powerset.image (insert (0 : Fin (n + 1))) :=
    Finset.powerset_insert M 0
  have hdisj : Disjoint M.powerset (M.powerset.image (insert (0 : Fin (n + 1)))) := by
    rw [Finset.disjoint_left]
    intro U hU1 hU2
    rcases Finset.mem_image.mp hU2 with ⟨V, _, rfl⟩
    exact hM0 (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self 0 V))
  rw [hpow, finsetXor_union hdisj]
  have hinj : Set.InjOn (insert (0 : Fin (n + 1))) (M.powerset : Set (Finset (Fin (n + 1)))) := by
    intro U hU V hV hUV
    have hU0 : (0 : Fin (n + 1)) ∉ U := fun h => hM0 (Finset.mem_powerset.mp hU h)
    have hV0 : (0 : Fin (n + 1)) ∉ V := fun h => hM0 (Finset.mem_powerset.mp hV h)
    ext x
    by_cases hx : x = 0
    · subst hx; simp [hU0, hV0]
    · have : x ∈ insert (0 : Fin (n + 1)) U ↔ x ∈ insert (0 : Fin (n + 1)) V := by rw [hUV]
      simpa [hx] using this
  rw [finsetXor_image _ hinj, ← finsetXor_xor]
  symm
  refine finsetXor_bij (fun T _ => T.map ⟨Fin.succ, Fin.succ_injective n⟩) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    change T.map ⟨Fin.succ, Fin.succ_injective n⟩ ⊆ (tailSet S).map ⟨Fin.succ, Fin.succ_injective n⟩
    have hT' : T ⊆ tailSet S := by
      intro i hi
      have hm := hT hi
      rw [mem_tailSet] at hm ⊢
      simpa [M] using hm
    exact Finset.map_subset_map.mpr hT'
  · intro T₁ _ T₂ _ h
    ext i
    have h' : i.succ ∈ T₁.map ⟨Fin.succ, Fin.succ_injective n⟩ ↔
              i.succ ∈ T₂.map ⟨Fin.succ, Fin.succ_injective n⟩ := by rw [h]
    simpa using h'
  · intro U hU
    rw [Finset.mem_powerset] at hU
    have hU0 : (0 : Fin (n + 1)) ∉ U := fun h => hM0 (hU h)
    refine ⟨tailSet U, ?_, (eq_map_succ_tailSet hU0).symm⟩
    rw [Finset.mem_powerset]
    intro i hi
    have hmem := hU ((mem_tailSet U i).mp hi)
    simpa [M] using hmem
  · intro T _
    simp [diffOp, sectOp, indSet_map_succ, indSet_insert_zero_map_succ]

theorem anfCoeff_xor {n : ℕ} (f g : BoolOp n) (S : Finset (Fin n)) :
    anfCoeff (fun x => xor (f x) (g x)) S = xor (anfCoeff f S) (anfCoeff g S) := by
  unfold anfCoeff
  exact finsetXor_xor S.powerset _ _

theorem hasDegLe_mono {d e n : ℕ} {f : BoolOp n} (hf : HasDegLe d f) (hde : d ≤ e) :
    HasDegLe e f := fun S hS => Nat.le_trans (hf S hS) hde

theorem hasDegLe_xor {d n : ℕ} {f g : BoolOp n} (hf : HasDegLe d f) (hg : HasDegLe d g) :
    HasDegLe d (fun x => xor (f x) (g x)) := by
  intro S hS
  rw [anfCoeff_xor] at hS
  cases h1 : anfCoeff f S <;> cases h2 : anfCoeff g S <;> simp_all
  · exact hg S h2
  · exact hf S h1

theorem hasDegLe_finsetXor {α : Type*} {d n : ℕ} (s : Finset α) (F : α → BoolOp n)
    (hF : ∀ a ∈ s, HasDegLe d (F a)) :
    HasDegLe d (fun x => finsetXor s (fun a => F a x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro S hS
    simp only [anfCoeff, finsetXor_empty, finsetXor_const_false] at hS
    exact Bool.noConfusion hS
  | insert a s ha ih =>
    have hEq : (fun x => finsetXor (insert a s) (fun b => F b x)) =
        (fun x => xor (F a x) (finsetXor s (fun b => F b x))) := by
      funext x; exact finsetXor_insert ha _
    rw [hEq]
    exact hasDegLe_xor (hF a (Finset.mem_insert_self a s))
      (ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)))

theorem hasDegLe_const {d n : ℕ} (c : Bool) : HasDegLe d (fun _ : Cube n => c) := by
  intro S hS
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    have h0 : anfCoeff (fun _ : Cube n => c) S = false := by
      unfold anfCoeff
      classical
      have hsub : S = insert a (S.erase a) := (Finset.insert_erase ha).symm
      rw [hsub]
      set R := S.erase a
      have haR : a ∉ R := Finset.notMem_erase a S
      rw [Finset.powerset_insert R a]
      have hdisj : Disjoint R.powerset (R.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro U hU1 hU2
        rcases Finset.mem_image.mp hU2 with ⟨V, _, rfl⟩
        exact haR (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a V))
      rw [finsetXor_union hdisj]
      have hinj : Set.InjOn (insert a) (R.powerset : Set (Finset (Fin n))) := by
        intro U hU V hV hUV
        have hUa : a ∉ U := fun h => haR (Finset.mem_powerset.mp hU h)
        have hVa : a ∉ V := fun h => haR (Finset.mem_powerset.mp hV h)
        ext x
        by_cases hx : x = a
        · subst hx; simp [hUa, hVa]
        · have : x ∈ insert a U ↔ x ∈ insert a V := by rw [hUV]
          simpa [hx] using this
      rw [finsetXor_image _ hinj, bool_xor_self]
    rw [h0] at hS
    exact Bool.noConfusion hS
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem hasDegLe_coord {n : ℕ} (i : Fin n) : HasDegLe 1 (fun x : Cube n => x i) := by
  intro S hS
  by_contra hgt
  have h2 : 2 ≤ S.card := by omega
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ S, a ≠ i := by
    by_contra hall
    push Not at hall
    have hsub : S ⊆ {i} := fun a ha => Finset.mem_singleton.mpr (hall a ha)
    have := Finset.card_le_card hsub
    simp at this
    omega
  have h0 : anfCoeff (fun x : Cube n => x i) S = false := by
    unfold anfCoeff
    classical
    have hsub : S = insert a (S.erase a) := (Finset.insert_erase ha).symm
    rw [hsub]
    set R := S.erase a
    have haR : a ∉ R := Finset.notMem_erase a S
    rw [Finset.powerset_insert R a]
    have hdisj : Disjoint R.powerset (R.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro U hU1 hU2
      rcases Finset.mem_image.mp hU2 with ⟨V, _, rfl⟩
      exact haR (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a V))
    rw [finsetXor_union hdisj]
    have hinj : Set.InjOn (insert a) (R.powerset : Set (Finset (Fin n))) := by
      intro U hU V hV hUV
      have hUa : a ∉ U := fun h => haR (Finset.mem_powerset.mp hU h)
      have hVa : a ∉ V := fun h => haR (Finset.mem_powerset.mp hV h)
      ext x
      by_cases hx : x = a
      · subst hx; simp [hUa, hVa]
      · have : x ∈ insert a U ↔ x ∈ insert a V := by rw [hUV]
        simpa [hx] using this
    rw [finsetXor_image _ hinj]
    have heq : finsetXor R.powerset (fun T => indSet (insert a T) i) =
        finsetXor R.powerset (fun T => indSet T i) :=
      finsetXor_congr rfl (fun T _ => by simp [indSet, hne.symm])
    rw [heq, bool_xor_self]
  rw [h0] at hS
  exact Bool.noConfusion hS

private def DegreeAt (d w : ℕ) {n : ℕ} (f : BoolOp n) : Prop :=
  ∀ S : Finset (Fin n), anfCoeff f S = true → S.card + w ≤ d

private theorem degreeAt_split {d w n : ℕ} {f : BoolOp (n + 1)} :
    DegreeAt d w f ↔ DegreeAt d w (sectOp false f) ∧ DegreeAt d (w + 1) (diffOp f) := by
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · intro T hT
      let S := T.map ⟨Fin.succ, Fin.succ_injective n⟩
      have h0 : (0 : Fin (n + 1)) ∉ S := by simp [S]
      have htail : tailSet S = T := by ext i; simp [S, tailSet]
      have hS : anfCoeff f S = true := by rw [anfCoeff_notMem_zero f h0, htail]; exact hT
      simpa [S] using hf S hS
    · intro T hT
      let S := insert (0 : Fin (n + 1)) (T.map ⟨Fin.succ, Fin.succ_injective n⟩)
      have h0 : (0 : Fin (n + 1)) ∈ S := Finset.mem_insert_self 0 _
      have htail : tailSet S = T := by ext i; simp [S, tailSet]
      have hS : anfCoeff f S = true := by rw [anfCoeff_mem_zero f h0, htail]; exact hT
      have hcard : S.card = T.card + 1 := by
        simp [S, Finset.card_insert_of_notMem]
      have := hf S hS
      omega
  · rintro ⟨h0, h1⟩ S hS
    by_cases hz : (0 : Fin (n + 1)) ∈ S
    · rw [anfCoeff_mem_zero f hz] at hS
      have := h1 (tailSet S) hS
      have hc := card_tailSet_of_mem hz
      omega
    · rw [anfCoeff_notMem_zero f hz] at hS
      have := h0 (tailSet S) hS
      have hc := card_tailSet_of_notMem hz
      omega

private theorem degreeAt_xor {d w n : ℕ} {f g : BoolOp n}
    (hf : DegreeAt d w f) (hg : DegreeAt d w g) :
    DegreeAt d w (fun x => xor (f x) (g x)) := by
  intro S hS
  rw [anfCoeff_xor] at hS
  cases h1 : anfCoeff f S <;> cases h2 : anfCoeff g S <;> simp_all
  · exact hg S h2
  · exact hf S h1

private theorem degreeAt_sect {d w n : ℕ} {f : BoolOp (n + 1)} (hf : DegreeAt d w f) (b : Bool) :
    DegreeAt d w (sectOp b f) := by
  obtain ⟨h0, hd⟩ := degreeAt_split.mp hf
  cases b
  · exact h0
  · have hEq : sectOp true f = fun x => xor (sectOp false f x) (diffOp f x) := by
      funext x; simp [diffOp, sectOp]
    rw [hEq]
    exact degreeAt_xor h0 (fun S hS => by have := hd S hS; omega)

private theorem degreeAt_mul {d e u v n : ℕ} {f g : BoolOp n}
    (hf : DegreeAt d u f) (hg : DegreeAt e v g) :
    DegreeAt (d + e) (u + v) (fun x => f x && g x) := by
  induction n generalizing u v with
  | zero =>
    intro S hS
    have hS0 : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS0
    have hval : anfCoeff (fun x : Cube 0 => f x && g x) ∅ = (f (indSet ∅) && g (indSet ∅)) := by
      unfold anfCoeff
      simp [finsetXor_singleton]
    rw [hval, Bool.and_eq_true] at hS
    have hf0 : anfCoeff f ∅ = true := by unfold anfCoeff; simp [finsetXor_singleton, hS.1]
    have hg0 : anfCoeff g ∅ = true := by unfold anfCoeff; simp [finsetXor_singleton, hS.2]
    have h1 := hf ∅ hf0
    have h2 := hg ∅ hg0
    omega
  | succ n ih =>
    apply degreeAt_split.mpr
    constructor
    · exact ih (degreeAt_sect hf false) (degreeAt_sect hg false)
    · have hEq : diffOp (fun x => f x && g x) =
          fun x => xor (sectOp false f x && diffOp g x) (diffOp f x && sectOp true g x) := by
        funext x
        simp only [diffOp, sectOp]
        cases f (consCube false x) <;> cases f (consCube true x) <;>
          cases g (consCube false x) <;> cases g (consCube true x) <;> rfl
      rw [hEq]
      apply degreeAt_xor
      · simpa [Nat.add_assoc] using ih (degreeAt_sect hf false) (degreeAt_split.mp hg).2
      · have hcomm : u + 1 + v = u + v + 1 := by omega
        rw [← hcomm]
        exact ih (degreeAt_split.mp hf).2 (degreeAt_sect hg true)

theorem hasDegLe_mul {d e n : ℕ} {f g : BoolOp n} (hf : HasDegLe d f) (hg : HasDegLe e g) :
    HasDegLe (d + e) (fun x => f x && g x) :=
  degreeAt_mul (u := 0) (v := 0) hf hg

theorem hasDegLe_not {d n : ℕ} {f : BoolOp n} (hf : HasDegLe d f) :
    HasDegLe d (fun x => !(f x)) := by
  have hEq : (fun x => !(f x)) = (fun x => xor (f x) true) := by
    funext x; cases f x <;> rfl
  rw [hEq]
  exact hasDegLe_xor hf (hasDegLe_const true)

theorem parity_sum_eq_anfCoeff_univ {n : ℕ} (f : BoolOp n) :
    finsetXor Finset.univ f = anfCoeff f Finset.univ := by
  unfold anfCoeff
  refine finsetXor_bij (fun x _ => Finset.univ.filter (fun i => x i = true))
    (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
  · intro x₁ _ x₂ _ h
    funext i
    have hi : i ∈ Finset.univ.filter (fun j => x₁ j = true) ↔
              i ∈ Finset.univ.filter (fun j => x₂ j = true) := by rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
  · intro T _
    refine ⟨indSet T, Finset.mem_univ _, ?_⟩
    ext i; simp [indSet]
  · intro x _
    congr 1
    funext i
    simp only [indSet, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> rfl

theorem parity_sum_zero_of_deg_lt {d n : ℕ} {f : BoolOp n} (hf : HasDegLe d f) (h : d < n) :
    finsetXor Finset.univ f = false := by
  rw [parity_sum_eq_anfCoeff_univ]
  cases hc : anfCoeff f Finset.univ
  · rfl
  · have hle := hf Finset.univ hc
    simp at hle
    omega

/-- ANF expansion of `f` over `S.powerset` (Möbius inversion). -/
theorem anf_eval {n : ℕ} (f : BoolOp n) (x : Cube n) :
    f x = finsetXor Finset.univ (fun S : Finset (Fin n) =>
      anfCoeff f S && decide (∀ i ∈ S, x i = true)) := by
  classical
  set X : Finset (Fin n) := Finset.univ.filter (fun i => x i = true)
  have hx : x = indSet X := by
    funext i
    simp only [indSet, X, Finset.mem_filter, Finset.mem_univ, true_and]
    cases x i <;> rfl
  have hsub : finsetXor Finset.univ (fun S : Finset (Fin n) =>
      anfCoeff f S && decide (∀ i ∈ S, x i = true)) =
      finsetXor X.powerset (fun S => anfCoeff f S) := by
    rw [finsetXor_subset_of_zero (Finset.subset_univ X.powerset)]
    · refine finsetXor_congr rfl (fun S hS => ?_)
      have hcond : ∀ i ∈ S, x i = true := fun i hi =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hi)).2
      simp only [decide_eq_true hcond, Bool.and_true]
    · intro S _ hS
      have hnot : ¬ ∀ i ∈ S, x i = true := by
        intro hall
        apply hS
        rw [Finset.mem_powerset]
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩
      simp only [decide_eq_false hnot, Bool.and_false]
  rw [hsub]
  unfold anfCoeff
  rw [show finsetXor X.powerset (fun S => finsetXor S.powerset (fun T => f (indSet T))) =
      finsetXor X.powerset (fun S => finsetXor X.powerset (fun T =>
        if T ⊆ S then f (indSet T) else false)) from by
    refine finsetXor_congr rfl (fun S hS => ?_)
    symm
    rw [finsetXor_subset_of_zero (Finset.powerset_mono.mpr (Finset.mem_powerset.mp hS))]
    · refine finsetXor_congr rfl (fun T hT => by simp [Finset.mem_powerset.mp hT])
    · intro T _ hT
      have hnot : ¬ T ⊆ S := fun h => hT (Finset.mem_powerset.mpr h)
      simp [hnot]]
  rw [finsetXor_comm]
  rw [finsetXor_subset_of_zero (Finset.singleton_subset_iff.mpr (Finset.mem_powerset_self X))]
  · rw [finsetXor_singleton]
    have honly : finsetXor X.powerset (fun S => if X ⊆ S then f (indSet X) else false) =
        f (indSet X) := by
      rw [finsetXor_subset_of_zero (Finset.singleton_subset_iff.mpr (Finset.mem_powerset_self X))]
      · simp [finsetXor_singleton]
      · intro S hS hSX
        have hne : ¬ X ⊆ S := fun hsub =>
          hSX (Finset.mem_singleton.mpr (Finset.Subset.antisymm (Finset.mem_powerset.mp hS) hsub))
        simp [hne]
    rw [honly, ← hx]
  · intro T hT hTX
    have hTsub : T ⊆ X := Finset.mem_powerset.mp hT
    have hne : T ≠ X := Finset.notMem_singleton.mp hTX
    have hdiff : (X \ T).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hXT
      exact hne (Finset.Subset.antisymm hTsub hXT)
    obtain ⟨a, ha⟩ := hdiff
    have haX : a ∈ X := (Finset.mem_sdiff.mp ha).1
    have haT : a ∉ T := (Finset.mem_sdiff.mp ha).2
    let I : Finset (Finset (Fin n)) := X.powerset.filter (fun S => T ⊆ S)
    have h1 : finsetXor X.powerset (fun S => if T ⊆ S then f (indSet T) else false) =
        finsetXor I (fun _ => f (indSet T)) := by
      rw [finsetXor_subset_of_zero (Finset.filter_subset (fun S => T ⊆ S) X.powerset)]
      · refine finsetXor_congr rfl (fun S hS => by simp [(Finset.mem_filter.mp hS).2])
      · intro S hS hSI
        have hnot : ¬ T ⊆ S := fun h => hSI (Finset.mem_filter.mpr ⟨hS, h⟩)
        simp [hnot]
    rw [h1]
    let I0 := I.filter (fun S => a ∉ S)
    let I1 := I.filter (fun S => a ∈ S)
    have hpart : I = I0 ∪ I1 := by
      ext S; simp only [I0, I1, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint I0 I1 := by
      rw [Finset.disjoint_left]; intro S h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hpart, finsetXor_union hdisj]
    have hbij : finsetXor I0 (fun _ => f (indSet T)) = finsetXor I1 (fun _ => f (indSet T)) := by
      refine finsetXor_bij (fun S _ => insert a S) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro S hS
        have hSI := (Finset.mem_filter.mp hS).1
        have hSX := Finset.mem_powerset.mp (Finset.mem_filter.mp hSI).1
        have hTS := (Finset.mem_filter.mp hSI).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
          Finset.mem_insert_self a S⟩
        · exact Finset.insert_subset haX hSX
        · exact Finset.Subset.trans hTS (Finset.subset_insert a S)
      · intro S₁ hS₁ S₂ hS₂ hEq
        have h1a := (Finset.mem_filter.mp hS₁).2
        have h2a := (Finset.mem_filter.mp hS₂).2
        ext y
        by_cases hy : y = a
        · subst hy; simp [h1a, h2a]
        · have : y ∈ insert a S₁ ↔ y ∈ insert a S₂ := by rw [hEq]
          simpa [hy] using this
      · intro S hS
        have hSI := (Finset.mem_filter.mp hS).1
        have haS := (Finset.mem_filter.mp hS).2
        have hSX := Finset.mem_powerset.mp (Finset.mem_filter.mp hSI).1
        have hTS := (Finset.mem_filter.mp hSI).2
        refine ⟨S.erase a, ?_, Finset.insert_erase haS⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
          Finset.notMem_erase a S⟩
        · exact Finset.Subset.trans (Finset.erase_subset a S) hSX
        · intro y hy
          exact Finset.mem_erase.mpr ⟨fun hya => haT (hya ▸ hy), hTS hy⟩
    rw [hbij, bool_xor_self]

/-- Product of `|S|` functions of degree `≤ 1` has degree `≤ |S|`. -/
theorem hasDegLe_prod_lin {α : Type*} {p : ℕ} (S : Finset α) (L : α → BoolOp p)
    (hL : ∀ a ∈ S, HasDegLe 1 (L a)) :
    HasDegLe S.card (fun y => decide (∀ a ∈ S, L a y = true)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasDegLe_const (d := 0) (n := p) true
  | insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.add_comm]
    have hEq : (fun y => decide (∀ b ∈ insert a S, L b y = true)) =
        (fun y => L a y && decide (∀ b ∈ S, L b y = true)) := by
      funext y
      by_cases h1 : L a y = true <;> by_cases h2 : ∀ b ∈ S, L b y = true <;> simp [h1, h2]
    rw [hEq]
    exact hasDegLe_mul (hL a (Finset.mem_insert_self a S))
      (ih (fun b hb => hL b (Finset.mem_insert_of_mem hb)))

/-- Composing a degree-`≤ d` Boolean operation with degree-`≤ 1` (affine) coordinates
preserves `HasDegLe d`. -/
theorem hasDegLe_affine_comp {d n p : ℕ} {f : BoolOp n} (hf : HasDegLe d f)
    (A : Fin n → BoolOp p) (hA : ∀ i, HasDegLe 1 (A i)) :
    HasDegLe d (fun y => f (fun i => A i y)) := by
  have hEq : (fun y => f (fun i => A i y)) =
      (fun y => finsetXor Finset.univ (fun S : Finset (Fin n) =>
        anfCoeff f S && decide (∀ i ∈ S, A i y = true))) := by
    funext y; exact anf_eval f (fun i => A i y)
  rw [hEq]
  apply hasDegLe_finsetXor
  intro S _
  cases hS : anfCoeff f S
  · simpa using hasDegLe_const (d := d) (n := p) false
  · simp only [Bool.true_and]
    convert hasDegLe_mono (hasDegLe_prod_lin S A (fun i _ => hA i)) (hf S hS)

theorem hasDegLe_minor {d n p : ℕ} {f : BoolOp n} (hf : HasDegLe d f) (π : Fin n → Fin p) :
    HasDegLe d (minor f π) :=
  hasDegLe_affine_comp hf (fun i y => y (π i)) (fun i => hasDegLe_coord (π i))

/-- Sum of `C(|T|, j)` over all `T ⊆ S` equals `C(|S|, j) * 2^(|S| - j)`. -/
theorem sum_powerset_choose {α : Type*} (S : Finset α) (j : ℕ) :
    ∑ T ∈ S.powerset, Nat.choose T.card j = Nat.choose S.card j * 2 ^ (S.card - j) := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    cases j <;> simp
  | insert a S ha ih =>
    rw [Finset.powerset_insert S a]
    have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro U hU1 hU2
      rcases Finset.mem_image.mp hU2 with ⟨V, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a V))
    rw [Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset α)) := by
      intro U hU V hV hUV
      have hUa : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      have hVa : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
      ext x
      by_cases hx : x = a
      · subst hx; simp [hUa, hVa]
      · have : x ∈ insert a U ↔ x ∈ insert a V := by rw [hUV]
        simpa [hx] using this
    rw [Finset.sum_image hinj]
    have hcard_ins : ∀ T ∈ S.powerset, (insert a T).card = T.card + 1 := fun T hT =>
      Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp hT h))
    have hsum2 : ∑ T ∈ S.powerset, Nat.choose (insert a T).card j =
        ∑ T ∈ S.powerset, Nat.choose (T.card + 1) j :=
      Finset.sum_congr rfl (fun T hT => by rw [hcard_ins T hT])
    rw [hsum2, Finset.card_insert_of_notMem ha]
    cases j with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.sub_zero, Finset.sum_const, Finset.card_powerset,
        smul_eq_mul, mul_one]
      ring
    | succ j =>
      simp only [Nat.choose_succ_succ]
      rw [Finset.sum_add_distrib, ih (j + 1), ih j]
      by_cases hlt : S.card < j + 1
      · have h1 : Nat.choose S.card (j + 1) = 0 := Nat.choose_eq_zero_of_lt hlt
        by_cases heq : S.card = j
        · rw [heq]; simp
        · have hlt2 : S.card < j := by omega
          have h2 : Nat.choose S.card j = 0 := Nat.choose_eq_zero_of_lt hlt2
          simp [h1, h2]
      · have hge : j + 1 ≤ S.card := by omega
        have hsub1 : S.card + 1 - (j + 1) = (S.card - (j + 1)) + 1 := by omega
        have hsub2 : S.card - j = (S.card - (j + 1)) + 1 := by omega
        rw [hsub1, hsub2, pow_succ]
        ring

theorem wt_indSet {n : ℕ} (T : Finset (Fin n)) : wt (indSet T) = T.card := by
  unfold wt indSet
  have hEq : Finset.univ.filter (fun i : Fin n => decide (i ∈ T) = true) = T := by
    ext i; simp
  rw [hEq]

/-- Exact ANF coefficients of the elementary symmetric Boolean polynomial `elemSym j`. -/
theorem anfCoeff_elemSym {n : ℕ} (j : ℕ) (S : Finset (Fin n)) :
    anfCoeff (elemSym j) S = decide (S.card = j) := by
  unfold anfCoeff
  rw [finsetXor_eq_sum_zmod2]
  have hsum : (∑ T ∈ S.powerset, (elemSym j (indSet T)).toNat) % 2 =
      (∑ T ∈ S.powerset, Nat.choose T.card j) % 2 := by
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl (fun T _ => ?_)
    unfold elemSym
    rw [wt_indSet]
    have h2 : Nat.choose T.card j % 2 = 0 ∨ Nat.choose T.card j % 2 = 1 := by omega
    rcases h2 with h2 | h2 <;> rw [h2] <;> decide
  rw [hsum, sum_powerset_choose]
  by_cases hlt : S.card < j
  · have hne : S.card ≠ j := by omega
    simp [Nat.choose_eq_zero_of_lt hlt, hne]
  · by_cases heq : S.card = j
    · subst heq; simp
    · have hgt : j < S.card := by omega
      have hsub : S.card - j = (S.card - j - 1) + 1 := by omega
      rw [hsub, pow_succ]
      have hmod : (Nat.choose S.card j * (2 ^ (S.card - j - 1) * 2)) % 2 = 0 := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_mod_left _ 2
      simp [hmod, heq]

theorem hasDegLe_elemSym {n : ℕ} (j : ℕ) : HasDegLe j (elemSym j (n := n)) := by
  intro S hS
  rw [anfCoeff_elemSym] at hS
  have heq : S.card = j := of_decide_eq_true hS
  omega

/-- Periodicity modulo 2 of binomial coefficients: `C(w + 2^s, j) ≡ C(w, j) (mod 2)` for `j < 2^s`. -/
private def fwdDiff : ℕ → (ℕ → Bool) → ℕ → Bool
  | 0, u => u
  | k + 1, u => fun t => xor (fwdDiff k u t) (fwdDiff k u (t + 1))

private theorem fwdDiff_add (a b : ℕ) (u : ℕ → Bool) :
    fwdDiff (a + b) u = fwdDiff a (fwdDiff b u) := by
  induction a with
  | zero => simp [fwdDiff]
  | succ a ih => simp only [Nat.succ_add, fwdDiff, ih]

private theorem fwdDiff_two_pow (s : ℕ) (u : ℕ → Bool) (t : ℕ) :
    fwdDiff (2 ^ s) u t = xor (u t) (u (t + 2 ^ s)) := by
  induction s generalizing u t with
  | zero => rfl
  | succ s ih =>
    rw [Nat.pow_succ, Nat.mul_two, fwdDiff_add, ih, ih, ih, Nat.add_assoc]
    cases u t <;> cases u (t + 2 ^ s) <;> cases u (t + (2 ^ s + 2 ^ s)) <;> rfl

private theorem fwdDiff_choose (j : ℕ) :
    fwdDiff (j + 1) (fun w => decide (Nat.choose w j % 2 = 1)) = fun _ => false := by
  induction j with
  | zero =>
    funext t; simp [fwdDiff]
  | succ j ih =>
    have hcomm : fwdDiff (j + 2) (fun w => decide (Nat.choose w (j + 1) % 2 = 1)) =
        fwdDiff (j + 1) (fwdDiff 1 (fun w => decide (Nat.choose w (j + 1) % 2 = 1))) := by
      rw [← fwdDiff_add]
    rw [hcomm]
    have hstep : fwdDiff 1 (fun w => decide (Nat.choose w (j + 1) % 2 = 1)) =
        fun w => decide (Nat.choose w j % 2 = 1) := by
      funext t
      simp only [fwdDiff]
      rw [Nat.choose_succ_succ, decide_mod2_add]
      cases decide (Nat.choose t (j + 1) % 2 = 1) <;> cases decide (Nat.choose t j % 2 = 1) <;> rfl
    rw [hstep, ih]

theorem choose_mod2_add_two_pow (s j w : ℕ) (hj : j < 2 ^ s) :
    Nat.choose (w + 2 ^ s) j % 2 = Nat.choose w j % 2 := by
  have hzero (k : ℕ) : fwdDiff k (fun _ => false) = fun _ => false := by
    induction k with
    | zero => rfl
    | succ k ih => funext t; simp [fwdDiff, ih]
  have hvan : fwdDiff (2 ^ s) (fun t => decide (Nat.choose t j % 2 = 1)) w = false := by
    have hsplit : 2 ^ s = (2 ^ s - (j + 1)) + (j + 1) := by omega
    rw [hsplit, fwdDiff_add, fwdDiff_choose, hzero]
  rw [fwdDiff_two_pow] at hvan
  have h1 : Nat.choose w j % 2 = 0 ∨ Nat.choose w j % 2 = 1 := by omega
  have h2 : Nat.choose (w + 2 ^ s) j % 2 = 0 ∨ Nat.choose (w + 2 ^ s) j % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all

theorem choose_mod2_mod_two_pow (s j w : ℕ) (hj : j < 2 ^ s) :
    Nat.choose w j % 2 = Nat.choose (w % 2 ^ s) j % 2 := by
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases hlt : w < 2 ^ s
    · rw [Nat.mod_eq_of_lt hlt]
    · have hsub : w = (w - 2 ^ s) + 2 ^ s := by omega
      conv_lhs => rw [hsub]
      rw [choose_mod2_add_two_pow s j (w - 2 ^ s) hj, ih (w - 2 ^ s) (by omega)]
      congr 2
      have hmod : (w - 2 ^ s) % 2 ^ s = w % 2 ^ s := by
        conv_rhs => rw [hsub]
        exact (Nat.add_mod_right (w - 2 ^ s) (2 ^ s)).symm
      rw [hmod]

theorem choose_mod2_mod8 {j : ℕ} (hj : j < 8) (w : ℕ) :
    Nat.choose w j % 2 = Nat.choose (w % 8) j % 2 :=
  choose_mod2_mod_two_pow 3 j w hj

theorem choose_mod2_mod4 {j : ℕ} (hj : j < 4) (w : ℕ) :
    Nat.choose w j % 2 = Nat.choose (w % 4) j % 2 :=
  choose_mod2_mod_two_pow 2 j w hj

/-! ## 3. Symbolic Bijection `Cube k ≃ Fin (2 ^ k)` -/

def decodeCube (k : ℕ) (idx : Fin (2 ^ k)) : Cube k :=
  fun i => Nat.testBit idx.val i.val

def encodeCubeVal : {k : ℕ} → Cube k → ℕ
  | 0, _ => 0
  | _ + 1, x => (x 0).toNat + 2 * encodeCubeVal (tailCube x)

theorem encodeCubeVal_lt {k : ℕ} (x : Cube k) : encodeCubeVal x < 2 ^ k := by
  induction k with
  | zero => simp [encodeCubeVal]
  | succ _ ih =>
    have hlt := ih (tailCube x)
    have h0 : (x 0).toNat ≤ 1 := by cases x 0 <;> decide
    simp only [encodeCubeVal, Nat.pow_succ]
    omega

def encodeCube {k : ℕ} (x : Cube k) : Fin (2 ^ k) :=
  ⟨encodeCubeVal x, encodeCubeVal_lt x⟩

theorem decodeCube_encodeCube {k : ℕ} (x : Cube k) :
    decodeCube k (encodeCube x) = x := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [decodeCube, encodeCube, encodeCubeVal, Fin.val_zero, Nat.testBit_zero]
      cases x 0 <;> simp
    · intro j
      simp only [decodeCube, encodeCube, encodeCubeVal, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((x 0).toNat + 2 * encodeCubeVal (tailCube x)) / 2 =
          encodeCubeVal (tailCube x) := by
        cases x 0
        · simp
        · simp; omega
      rw [hdiv]
      exact congrFun (ih (tailCube x)) j

theorem encodeCube_decodeCube {k : ℕ} (idx : Fin (2 ^ k)) :
    encodeCube (decodeCube k idx) = idx := by
  apply Fin.ext
  change encodeCubeVal (decodeCube k idx) = idx.val
  induction k with
  | zero =>
    have h : idx.val < 1 := idx.isLt
    simp only [encodeCubeVal]
    omega
  | succ k ih =>
    have hdiv_lt : idx.val / 2 < 2 ^ k := by
      have h : idx.val < 2 ^ k * 2 := by simpa [Nat.pow_succ] using idx.isLt
      omega
    have htail : tailCube (decodeCube (k + 1) idx) = decodeCube k ⟨idx.val / 2, hdiv_lt⟩ := by
      funext j
      simp [tailCube, decodeCube, Nat.testBit_succ]
    simp only [encodeCubeVal, htail, ih ⟨idx.val / 2, hdiv_lt⟩]
    simp only [decodeCube, Fin.val_zero, Nat.testBit_zero]
    have hmod : idx.val % 2 = 0 ∨ idx.val % 2 = 1 := by omega
    rcases hmod with hmod | hmod <;> simp [hmod] <;> omega

/-! ## 4. Transpositions and Interchangeability Equivalence Classes -/

def swapIdx {n : ℕ} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

def swapCoord {n : ℕ} (a b : Fin n) (x : Cube n) : Cube n :=
  fun i => x (swapIdx a b i)

theorem swapIdx_self {n : ℕ} (a i : Fin n) : swapIdx a a i = i := by
  unfold swapIdx; split_ifs with h <;> simp_all

theorem swapIdx_comm {n : ℕ} (a b i : Fin n) : swapIdx a b i = swapIdx b a i := by
  unfold swapIdx; split_ifs <;> simp_all

theorem swapIdx_invol {n : ℕ} (a b i : Fin n) : swapIdx a b (swapIdx a b i) = i := by
  unfold swapIdx; split_ifs <;> simp_all

theorem swapCoord_self {n : ℕ} (a : Fin n) (x : Cube n) : swapCoord a a x = x := by
  funext i; exact congrArg x (swapIdx_self a i)

theorem swapCoord_comm {n : ℕ} (a b : Fin n) (x : Cube n) : swapCoord a b x = swapCoord b a x := by
  funext i; exact congrArg x (swapIdx_comm a b i)

theorem swapCoord_invol {n : ℕ} (a b : Fin n) (x : Cube n) :
    swapCoord a b (swapCoord a b x) = x := by
  funext i; exact congrArg x (swapIdx_invol a b i)

/-- Two coordinates `a, b` are interchangeable in `f` if swapping them preserves `f`. -/
def Interchangeable {n : ℕ} (f : BoolOp n) (a b : Fin n) : Prop :=
  ∀ x : Cube n, f (swapCoord a b x) = f x

theorem interchangeable_refl {n : ℕ} (f : BoolOp n) (a : Fin n) : Interchangeable f a a :=
  fun x => by rw [swapCoord_self]

theorem interchangeable_symm {n : ℕ} {f : BoolOp n} {a b : Fin n} (h : Interchangeable f a b) :
    Interchangeable f b a :=
  fun x => by rw [swapCoord_comm]; exact h x

theorem interchangeable_trans {n : ℕ} {f : BoolOp n} {a b c : Fin n}
    (hab : Interchangeable f a b) (hbc : Interchangeable f b c) :
    Interchangeable f a c := by
  by_cases h1 : a = b
  · subst h1; exact hbc
  · by_cases h2 : b = c
    · subst h2; exact hab
    · by_cases h3 : a = c
      · subst h3; exact interchangeable_refl f a
      · intro x
        have hcomp : swapCoord a c x = swapCoord a b (swapCoord b c (swapCoord a b x)) := by
          funext i
          simp only [swapCoord, swapIdx]
          split_ifs <;> simp_all
        rw [hcomp, hab, hbc, hab]

theorem wt_swapCoord {n : ℕ} (a b : Fin n) (x : Cube n) : wt (swapCoord a b x) = wt x := by
  unfold wt
  refine Finset.card_bij (fun i _ => swapIdx a b i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    have := congrArg (swapIdx a b) h
    simpa [swapIdx_invol] using this
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨swapIdx a b j, ?_, swapIdx_invol a b j⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [swapCoord, swapIdx_invol]; exact hj⟩

/-! ## 5. Unconditional Lovett Inequality (`ar ≤ pr`) & Diagonal Essential Rank Lower Bounds -/

theorem boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> rfl

theorem linear_bias_sum_eq {d : ℕ} (L : Cube d → Bool)
    (hL : ∀ u v, L (vAdd u v) = xor (L u) (L v)) :
    (∑ u : Cube d, boolSign (L u)) = if (∀ u, L u = false) then (2 : ℤ) ^ d else 0 := by
  split_ifs with hall
  · have hconst : ∀ u : Cube d, boolSign (L u) = 1 := fun u => by simp [hall u, boolSign]
    rw [Finset.sum_congr rfl (fun u _ => hconst u), Finset.sum_const, Finset.card_univ]
    simp [Fintype.card_pi]
  · push Not at hall
    obtain ⟨v, hv⟩ := hall
    have hLv : L v = true := by cases h : L v <;> simp_all
    have hshift : (∑ u : Cube d, boolSign (L u)) = ∑ u : Cube d, boolSign (L (vAdd u v)) := by
      symm
      refine Fintype.sum_equiv (Equiv.mk (fun u => vAdd u v) (fun u => vAdd u v)
        (fun u => vAdd_cancel_right u v) (fun u => vAdd_cancel_right u v))
        (fun u => boolSign (L (vAdd u v))) (fun u => boolSign (L u)) (fun _ => rfl)
    have hneg : (∑ u : Cube d, boolSign (L (vAdd u v))) = -(∑ u : Cube d, boolSign (L u)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [hL u v, hLv, boolSign_xor]
      simp [boolSign]
    omega

theorem linear_bias_sum_nonneg {d : ℕ} (L : Cube d → Bool)
    (hL : ∀ u v, L (vAdd u v) = xor (L u) (L v)) :
    0 ≤ ∑ u : Cube d, boolSign (L u) := by
  rw [linear_bias_sum_eq L hL]
  split_ifs
  · positivity
  · omega

/-- Common kernel of `k` homogeneous linear functionals on `Cube d` has size at least `2^d / 2^k`. -/
theorem common_kernel_linear_card_ge {d k : ℕ} (L : Fin k → Cube d → Bool)
    (hL : ∀ j u v, L j (vAdd u v) = xor (L j u) (L j v)) :
    (2 : ℤ) ^ d ≤
      (2 : ℤ) ^ k * ((Finset.univ.filter (fun u : Cube d => ∀ j : Fin k, L j u = false)).card : ℤ) := by
  classical
  have hchar : ∀ u : Cube d,
      (∑ c : Cube k, boolSign (finsetXor Finset.univ (fun j => c j && L j u))) =
        if (∀ j : Fin k, L j u = false) then (2 : ℤ) ^ k else 0 := by
    intro u
    have hlin : ∀ c₁ c₂ : Cube k,
        finsetXor Finset.univ (fun j => vAdd c₁ c₂ j && L j u) =
        xor (finsetXor Finset.univ (fun j => c₁ j && L j u))
            (finsetXor Finset.univ (fun j => c₂ j && L j u)) := by
      intro c₁ c₂
      rw [← finsetXor_xor]
      refine finsetXor_congr rfl (fun j _ => ?_)
      simp only [vAdd]
      cases c₁ j <;> cases c₂ j <;> cases L j u <;> rfl
    rw [linear_bias_sum_eq _ hlin]
    congr 1
    refine propext ⟨fun h j => ?_, fun h c => ?_⟩
    · have h1 := h (stdBasis j)
      have hstd : finsetXor Finset.univ (fun i : Fin k => stdBasis j i && L i u) = L j u := by
        rw [finsetXor_subset_of_zero (Finset.singleton_subset_iff.mpr (Finset.mem_univ j))]
        · simp [finsetXor_singleton, stdBasis]
        · intro i _ hi
          have hne : i ≠ j := Finset.notMem_singleton.mp hi
          simp [stdBasis, hne]
      rwa [hstd] at h1
    · rw [finsetXor_congr rfl (g := fun _ => false) (fun j _ => by simp [h j])]
      exact finsetXor_const_false _
  have hsum : (∑ u : Cube d, ∑ c : Cube k,
        boolSign (finsetXor Finset.univ (fun j => c j && L j u))) =
      (2 : ℤ) ^ k * ((Finset.univ.filter (fun u : Cube d => ∀ j : Fin k, L j u = false)).card : ℤ) := by
    rw [Finset.sum_congr rfl (fun u _ => hchar u), Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hsum, Finset.sum_comm]
  have hzero_term : (∑ u : Cube d, boolSign (finsetXor Finset.univ (fun j : Fin k => vZero j && L j u))) =
      (2 : ℤ) ^ d := by
    have hconst : ∀ u : Cube d,
        boolSign (finsetXor Finset.univ (fun j : Fin k => vZero j && L j u)) = 1 := fun u => by
      simp [vZero, finsetXor_const_false, boolSign]
    rw [Finset.sum_congr rfl (fun u _ => hconst u), Finset.sum_const, Finset.card_univ]
    simp [Fintype.card_pi]
  rw [← hzero_term]
  refine Finset.single_le_sum (f := fun c : Cube k =>
    ∑ u : Cube d, boolSign (finsetXor Finset.univ (fun j => c j && L j u))) ?_ (Finset.mem_univ vZero)
  intro c _
  refine linear_bias_sum_nonneg _ (fun u v => ?_)
  rw [← finsetXor_xor]
  refine finsetXor_congr rfl (fun j _ => ?_)
  rw [hL j u v]
  cases c j <;> cases L j u <;> cases L j v <;> rfl

/-- Core induction for Lovett's inequality: any `r` multilinear forms supported on nonempty
subsets of `t` modes simultaneously vanish with density at least `2^(-r)`. -/
theorem multilinear_common_zero_density :
    ∀ (t : ℕ) (dims : Fin t → ℕ) (r : ℕ)
      (J : Fin r → Finset (Fin t))
      (C : Fin r → ((ν : Fin t) → Cube (dims ν)) → Bool),
      (∀ j, (J j).Nonempty) →
      (∀ j, IsMultilinearOn (J j) (C j)) →
      (2 : ℤ) ^ (∑ ν : Fin t, dims ν) ≤
        (2 : ℤ) ^ r *
          ((Finset.univ.filter (fun x : (ν : Fin t) → Cube (dims ν) =>
            ∀ j : Fin r, C j x = false)).card : ℤ)
  | 0, dims, r, J, _, hne, _ => by
    have hr0 : r = 0 := by
      by_contra hr
      have hpos : 0 < r := Nat.pos_of_ne_zero hr
      obtain ⟨ν, _⟩ := hne ⟨0, hpos⟩
      exact Fin.elim0 ν
    subst hr0
    simp
  | t + 1, dims, r, J, C, hne, hml => by
    classical
    let dims' : Fin t → ℕ := fun ν => dims ν.castSucc
    let S0 : Finset (Fin r) := Finset.univ.filter (fun j => Fin.last t ∉ J j)
    let S1 : Finset (Fin r) := Finset.univ.filter (fun j => Fin.last t ∈ J j)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro j h0 h1
      exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext j; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hcard_r : S0.card + S1.card = r := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    let e0 : Fin S0.card ≃ S0 := (Fintype.equivFinOfCardEq (Fintype.card_coe S0)).symm
    let e1 : Fin S1.card ≃ S1 := (Fintype.equivFinOfCardEq (Fintype.card_coe S1)).symm
    let snoc (x : (ν : Fin t) → Cube (dims' ν)) (u : Cube (dims (Fin.last t))) :
        (ν : Fin (t + 1)) → Cube (dims ν) :=
      Fin.lastCases u x
    have hsnoc_cast (x : (ν : Fin t) → Cube (dims' ν)) (u : Cube (dims (Fin.last t))) (ν : Fin t) :
        snoc x u ν.castSucc = x ν := by simp [snoc]
    let J0 (a : Fin S0.card) : Finset (Fin t) :=
      Finset.univ.filter (fun ν : Fin t => ν.castSucc ∈ J (e0 a).1)
    let C0 (a : Fin S0.card) (x : (ν : Fin t) → Cube (dims' ν)) : Bool :=
      C (e0 a).1 (snoc x vZero)
    have hJ0_ne : ∀ a, (J0 a).Nonempty := by
      intro a
      obtain ⟨ν, hν⟩ := hne (e0 a).1
      have hnotlast : ν ≠ Fin.last t := fun heq => (Finset.mem_filter.mp (e0 a).2).2 (heq ▸ hν)
      obtain ⟨μ, rfl⟩ := Fin.exists_castSucc_eq.mpr hnotlast
      exact ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν⟩⟩
    have hC0_ml : ∀ a, IsMultilinearOn (J0 a) (C0 a) := by
      intro a
      have hml_a := hml (e0 a).1
      have hnotlast : Fin.last t ∉ J (e0 a).1 := (Finset.mem_filter.mp (e0 a).2).2
      refine ⟨?_, ?_⟩
      · intro x y hxy
        apply hml_a.1
        intro ν hν
        have hne_last : ν ≠ Fin.last t := fun heq => hnotlast (heq ▸ hν)
        obtain ⟨μ, rfl⟩ := Fin.exists_castSucc_eq.mpr hne_last
        rw [hsnoc_cast, hsnoc_cast]
        exact hxy μ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν⟩)
      · intro ν hν x u v
        have hν' : ν.castSucc ∈ J (e0 a).1 := (Finset.mem_filter.mp hν).2
        have hupd : ∀ w : Cube (dims' ν),
            snoc (Function.update x ν w) vZero =
            Function.update (snoc x vZero) ν.castSucc w := by
          intro w
          funext μ
          refine Fin.lastCases ?_ ?_ μ
          · simp [snoc, (Fin.castSucc_ne_last ν).symm]
          · intro μ'
            by_cases hμ : μ' = ν
            · subst hμ; simp [snoc]
            · have hne' : μ'.castSucc ≠ ν.castSucc := fun h => hμ (Fin.castSucc_injective t h)
              simp [snoc, hμ, hne']
        simp only [C0, hupd]
        exact hml_a.2 ν.castSucc hν' (snoc x vZero) u v
    have hIH := multilinear_common_zero_density t dims' S0.card J0 C0 hJ0_ne hC0_ml
    let good0 : Finset ((ν : Fin t) → Cube (dims' ν)) :=
      Finset.univ.filter (fun x => ∀ a : Fin S0.card, C0 a x = false)
    let goodAll : Finset ((ν : Fin (t + 1)) → Cube (dims ν)) :=
      Finset.univ.filter (fun z => ∀ j : Fin r, C j z = false)
    have hfiber : ∀ x ∈ good0,
        (2 : ℤ) ^ (dims (Fin.last t)) ≤
          (2 : ℤ) ^ S1.card *
            ((Finset.univ.filter (fun u : Cube (dims (Fin.last t)) =>
              ∀ b : Fin S1.card, C (e1 b).1 (snoc x u) = false)).card : ℤ) := by
      intro x _
      refine common_kernel_linear_card_ge (fun b u => C (e1 b).1 (snoc x u)) ?_
      intro b u v
      have hlast_mem : Fin.last t ∈ J (e1 b).1 := (Finset.mem_filter.mp (e1 b).2).2
      have hupd : ∀ w : Cube (dims (Fin.last t)),
          snoc x w = Function.update (snoc x vZero) (Fin.last t) w := by
        intro w
        funext μ
        refine Fin.lastCases ?_ ?_ μ
        · simp [snoc]
        · intro μ'; simp [snoc, Fin.castSucc_ne_last]
      rw [hupd (vAdd u v), hupd u, hupd v]
      exact (hml (e1 b).1).2 (Fin.last t) hlast_mem (snoc x vZero) u v
    have hC0_indep : ∀ (a : Fin S0.card) (x : (ν : Fin t) → Cube (dims' ν))
        (u : Cube (dims (Fin.last t))),
        C (e0 a).1 (snoc x u) = C0 a x := by
      intro a x u
      apply (hml (e0 a).1).1
      intro ν hν
      have hne_last : ν ≠ Fin.last t := fun heq => (Finset.mem_filter.mp (e0 a).2).2 (heq ▸ hν)
      obtain ⟨μ, rfl⟩ := Fin.exists_castSucc_eq.mpr hne_last
      simp [snoc]
    have hcard_eq : goodAll.card =
        ∑ x ∈ good0, (Finset.univ.filter (fun u : Cube (dims (Fin.last t)) =>
          ∀ b : Fin S1.card, C (e1 b).1 (snoc x u) = false)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun z _ => ⟨fun ν => z ν.castSucc, z (Fin.last t)⟩) ?_ ?_ ?_
      · intro z hz
        have hzs : ∀ j : Fin r, C j z = false := (Finset.mem_filter.mp hz).2
        have hz_eq : snoc (fun ν => z ν.castSucc) (z (Fin.last t)) = z := by
          funext μ; refine Fin.lastCases ?_ ?_ μ <;> simp [snoc]
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b => ?_⟩⟩
        · rw [← hC0_indep a _ (z (Fin.last t)), hz_eq]; exact hzs (e0 a).1
        · rw [hz_eq]; exact hzs (e1 b).1
      · intro z₁ _ z₂ _ hEq
        have h1 : (fun ν : Fin t => z₁ ν.castSucc) = (fun ν : Fin t => z₂ ν.castSucc) :=
          congrArg Sigma.fst hEq
        have h2 : z₁ (Fin.last t) = z₂ (Fin.last t) := by
          have := congrArg Sigma.snd hEq
          simpa using this
        funext μ
        refine Fin.lastCases h2 (fun ν => congrFun h1 ν) μ
      · intro p hp
        rw [Finset.mem_sigma] at hp
        have hx0 := (Finset.mem_filter.mp hp.1).2
        have hu1 := (Finset.mem_filter.mp hp.2).2
        refine ⟨snoc p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, ?_⟩
        · by_cases hj : Fin.last t ∈ J j
          · have hj1 : j ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
            have := hu1 (e1.symm ⟨j, hj1⟩)
            simpa using this
          · have hj0 : j ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
            have := hx0 (e0.symm ⟨j, hj0⟩)
            rw [← hC0_indep (e0.symm ⟨j, hj0⟩) p.1 p.2] at this
            simpa using this
        · refine Sigma.ext (by funext ν; simp [snoc]) (by simp [snoc])
    have hsum_step : (good0.card : ℤ) * (2 : ℤ) ^ (dims (Fin.last t)) ≤
        (2 : ℤ) ^ S1.card * (goodAll.card : ℤ) := by
      rw [hcard_eq, Nat.cast_sum, Finset.mul_sum]
      calc (good0.card : ℤ) * (2 : ℤ) ^ (dims (Fin.last t))
          = ∑ _x ∈ good0, (2 : ℤ) ^ (dims (Fin.last t)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ good0, (2 : ℤ) ^ S1.card *
              ((Finset.univ.filter (fun u : Cube (dims (Fin.last t)) =>
                ∀ b : Fin S1.card, C (e1 b).1 (snoc x u) = false)).card : ℤ) :=
              Finset.sum_le_sum (fun x hx => hfiber x hx)
    have hdims_sum : (∑ ν : Fin (t + 1), dims ν) = (∑ ν : Fin t, dims' ν) + dims (Fin.last t) :=
      Fin.sum_univ_castSucc dims
    have hpow_r : (2 : ℤ) ^ r = (2 : ℤ) ^ S0.card * (2 : ℤ) ^ S1.card := by
      rw [← pow_add, hcard_r]
    rw [hdims_sum, pow_add, hpow_r]
    calc (2 : ℤ) ^ (∑ ν : Fin t, dims' ν) * (2 : ℤ) ^ (dims (Fin.last t))
        ≤ ((2 : ℤ) ^ S0.card * (good0.card : ℤ)) * (2 : ℤ) ^ (dims (Fin.last t)) :=
          mul_le_mul_of_nonneg_right hIH (by positivity)
      _ = (2 : ℤ) ^ S0.card * ((good0.card : ℤ) * (2 : ℤ) ^ (dims (Fin.last t))) := by ring
      _ ≤ (2 : ℤ) ^ S0.card * ((2 : ℤ) ^ S1.card * (goodAll.card : ℤ)) :=
          mul_le_mul_of_nonneg_left hsum_step (by positivity)
      _ = (2 : ℤ) ^ S0.card * (2 : ℤ) ^ S1.card * (goodAll.card : ℤ) := by ring

/-- **Lovett's inequality (`ar ≤ pr`)**: proved unconditionally for all orders `s ≥ 2`. -/
theorem lovett_ar_le_pr : LovettARLePRStmt := by
  intro s hs dims r T hT hpr hgt
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rcases hpr with ⟨P, hPone, hTeq⟩
  choose I hIne hIuniv A B hA hB hPeq using hPone
  -- For each j, select whichever of (I j, A j) or (univ \ I j, B j) does NOT contain 0.
  let J' (j : Fin r) : Finset (Fin (t + 1)) :=
    if (0 : Fin (t + 1)) ∈ I j then Finset.univ \ I j else I j
  let C' (j : Fin r) : ((ν : Fin (t + 1)) → Cube (dims ν)) → Bool :=
    if (0 : Fin (t + 1)) ∈ I j then B j else A j
  have hJ'_not0 : ∀ j, (0 : Fin (t + 1)) ∉ J' j := by
    intro j; dsimp [J']; split_ifs with h0
    · simp [h0]
    · exact h0
  have hJ'_ne : ∀ j, (J' j).Nonempty := by
    intro j; dsimp [J']; split_ifs with h0
    · rw [Finset.sdiff_nonempty]
      intro hsub
      exact hIuniv j (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
    · exact hIne j
  have hC'_ml : ∀ j, IsMultilinearOn (J' j) (C' j) := by
    intro j; dsimp [J', C']; split_ifs with h0
    · exact hB j
    · exact hA j
  have hP_zero : ∀ j x, C' j x = false → P j x = false := by
    intro j x hC
    rw [hPeq j x]
    dsimp [C'] at hC
    split_ifs at hC with h0
    · simp [hC]
    · simp [hC]
  -- Drop mode 0 to work on `Fin t` with `dims' ν = dims ν.succ`.
  let dims' : Fin t → ℕ := fun ν => dims ν.succ
  let consM (u : Cube (dims 0)) (x' : (ν : Fin t) → Cube (dims' ν)) :
      (ν : Fin (t + 1)) → Cube (dims ν) := Fin.cases u x'
  let J0 (j : Fin r) : Finset (Fin t) :=
    Finset.univ.filter (fun ν : Fin t => ν.succ ∈ J' j)
  let C0 (j : Fin r) (x' : (ν : Fin t) → Cube (dims' ν)) : Bool :=
    C' j (consM vZero x')
  have hJ0_ne : ∀ j, (J0 j).Nonempty := by
    intro j
    obtain ⟨ν, hν⟩ := hJ'_ne j
    have hne0 : ν ≠ 0 := fun h => hJ'_not0 j (h ▸ hν)
    obtain ⟨μ, rfl⟩ := Fin.exists_succ_eq.mpr hne0
    exact ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν⟩⟩
  have hC0_ml : ∀ j, IsMultilinearOn (J0 j) (C0 j) := by
    intro j
    have hml := hC'_ml j
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply hml.1
      intro ν hν
      have hne0 : ν ≠ 0 := fun h => hJ'_not0 j (h ▸ hν)
      obtain ⟨μ, rfl⟩ := Fin.exists_succ_eq.mpr hne0
      simpa [consM] using hxy μ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν⟩)
    · intro ν hν x u v
      have hν' : ν.succ ∈ J' j := (Finset.mem_filter.mp hν).2
      have hupd : ∀ w : Cube (dims' ν),
          consM vZero (Function.update x ν w) =
          Function.update (consM vZero x) ν.succ w := by
        intro w
        funext μ
        refine Fin.cases ?_ ?_ μ
        · simp [consM, (Fin.succ_ne_zero ν).symm]
        · intro μ'
          by_cases hμ : μ' = ν
          · subst hμ; simp [consM]
          · have hne' : μ'.succ ≠ ν.succ := fun h => hμ (Fin.succ_injective t h)
            simp [consM, hμ, hne']
      simp only [C0, hupd]
      exact hml.2 ν.succ hν' (consM vZero x) u v
  have hC0_indep : ∀ j u x', C' j (consM u x') = C0 j x' := by
    intro j u x'
    apply (hC'_ml j).1
    intro ν hν
    have hne0 : ν ≠ 0 := fun h => hJ'_not0 j (h ▸ hν)
    obtain ⟨μ, rfl⟩ := Fin.exists_succ_eq.mpr hne0
    simp [consM]
  have hdens := multilinear_common_zero_density t dims' r J0 C0 hJ0_ne hC0_ml
  -- Express `tensorBiasSum T` by factoring out mode 0.
  let eSplit : ((ν : Fin (t + 1)) → Cube (dims ν)) ≃
      Cube (dims 0) × ((ν : Fin t) → Cube (dims' ν)) :=
    { toFun := fun z => (z 0, fun ν => z ν.succ)
      invFun := fun p => consM p.1 p.2
      left_inv := fun z => by funext ν; refine Fin.cases rfl (fun _ => rfl) ν
      right_inv := fun p => by cases p; rfl }
  have hbias_split : tensorBiasSum T =
      ∑ x' : (ν : Fin t) → Cube (dims' ν), ∑ u : Cube (dims 0), boolSign (T (consM u x')) := by
    unfold tensorBiasSum
    rw [Fintype.sum_equiv eSplit _ (fun p => boolSign (T (consM p.1 p.2))) (fun z => by
      congr 1; exact (congrArg T (eSplit.left_inv z)).symm)]
    rw [Fintype.sum_prod_type_right]
  have hlin0 : ∀ x' u v, T (consM (vAdd u v) x') = xor (T (consM u x')) (T (consM v x')) := by
    intro x' u v
    have hupd : ∀ w : Cube (dims 0), consM w x' = Function.update (consM vZero x') 0 w := by
      intro w; funext ν; refine Fin.cases (by simp [consM]) (fun μ => by simp [consM]) ν
    rw [hupd (vAdd u v), hupd u, hupd v]
    exact hT 0 (consM vZero x') u v
  let good : Finset ((ν : Fin t) → Cube (dims' ν)) :=
    Finset.univ.filter (fun x' => ∀ j : Fin r, C0 j x' = false)
  have hbias_ge : (2 : ℤ) ^ dims 0 * (good.card : ℤ) ≤ tensorBiasSum T := by
    rw [hbias_split]
    calc (2 : ℤ) ^ dims 0 * (good.card : ℤ)
        = ∑ _x' ∈ good, (2 : ℤ) ^ dims 0 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ x' ∈ good, ∑ u : Cube (dims 0), boolSign (T (consM u x')) := by
          refine Finset.sum_congr rfl (fun x' hx' => ?_)
          rw [linear_bias_sum_eq _ (hlin0 x')]
          have hall : ∀ u, T (consM u x') = false := fun u => by
            rw [hTeq (consM u x')]
            rw [finsetXor_congr rfl (fun j _ => hP_zero j (consM u x')
              (by rw [hC0_indep]; exact (Finset.mem_filter.mp hx').2 j))]
            exact finsetXor_const_false _
          simp [hall]
      _ ≤ ∑ x' : (ν : Fin t) → Cube (dims' ν), ∑ u : Cube (dims 0), boolSign (T (consM u x')) :=
          Finset.sum_le_univ_sum_of_nonneg (fun x' => linear_bias_sum_nonneg _ (hlin0 x'))
  have hdims_sum : (∑ ν : Fin (t + 1), dims ν) = dims 0 + ∑ ν : Fin t, dims' ν :=
    Fin.sum_univ_succ dims
  unfold HasAnalyticRankGt at hgt
  rw [hdims_sum, pow_add] at hgt
  have hle : (2 : ℤ) ^ dims 0 * (2 : ℤ) ^ (∑ ν : Fin t, dims' ν) ≤
      (2 : ℤ) ^ r * tensorBiasSum T := by
    calc (2 : ℤ) ^ dims 0 * (2 : ℤ) ^ (∑ ν : Fin t, dims' ν)
        ≤ (2 : ℤ) ^ dims 0 * ((2 : ℤ) ^ r * (good.card : ℤ)) :=
          mul_le_mul_of_nonneg_left hdens (by positivity)
      _ = (2 : ℤ) ^ r * ((2 : ℤ) ^ dims 0 * (good.card : ℤ)) := by ring
      _ ≤ (2 : ℤ) ^ r * tensorBiasSum T :=
          mul_le_mul_of_nonneg_left hbias_ge (by positivity)
  omega

/-- Embedding coordinate vectors along `emb : Fin d → Fin n` is linear. -/
def embedVec {d n : ℕ} (emb : Fin d → Fin n) (x : Cube d) : Cube n :=
  fun i => finsetXor Finset.univ (fun j : Fin d => if emb j = i then x j else false)

theorem embedVec_vAdd {d n : ℕ} (emb : Fin d → Fin n) (u v : Cube d) :
    embedVec emb (vAdd u v) = vAdd (embedVec emb u) (embedVec emb v) := by
  funext i
  simp only [embedVec, vAdd, ← finsetXor_xor]
  refine finsetXor_congr rfl (fun j _ => ?_)
  split_ifs <;> rfl

theorem embedVec_stdBasis {d n : ℕ} (emb : Fin d → Fin n) (j : Fin d) :
    embedVec emb (stdBasis j) = stdBasis (emb j) := by
  funext i
  simp only [embedVec, stdBasis]
  rw [finsetXor_subset_of_zero (Finset.singleton_subset_iff.mpr (Finset.mem_univ j))]
  · rw [finsetXor_singleton]
    by_cases h : emb j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro k _ hk
    have hne : k ≠ j := Finset.notMem_singleton.mp hk
    simp [hne]

theorem restrictTensor_hasPartitionRankLe {s n r : ℕ}
    {T : (Fin s → Cube n) → Bool} {sz : Fin s → ℕ}
    (emb : (ν : Fin s) → Fin (sz ν) → Fin n)
    (hpr : HasPartitionRankLe r T) :
    HasPartitionRankLe r (restrictTensor T emb) := by
  rcases hpr with ⟨P, hPone, hTeq⟩
  refine ⟨fun j x => P j (fun ν => embedVec (emb ν) (x ν)), ?_, ?_⟩
  · intro j
    rcases hPone j with ⟨I, hIne, hIuniv, A, B, hA, hB, hPeq⟩
    refine ⟨I, hIne, hIuniv,
      fun x => A (fun ν => embedVec (emb ν) (x ν)),
      fun x => B (fun ν => embedVec (emb ν) (x ν)), ?_, ?_, fun x => hPeq _⟩
    · refine ⟨fun x y hxy => hA.1 _ _ (fun ν hν => by rw [hxy ν hν]), ?_⟩
      intro ν hν x u v
      dsimp only
      have hupd : ∀ w : Cube (sz ν),
          (fun μ => embedVec (emb μ) (Function.update x ν w μ)) =
          Function.update (fun μ => embedVec (emb μ) (x μ)) ν (embedVec (emb ν) w) := by
        intro w; funext μ
        by_cases hμ : μ = ν
        · subst hμ; simp
        · simp [hμ]
      rw [hupd (vAdd u v), embedVec_vAdd, hA.2 ν hν, ← hupd u, ← hupd v]
    · refine ⟨fun x y hxy => hB.1 _ _ (fun ν hν => by rw [hxy ν hν]), ?_⟩
      intro ν hν x u v
      dsimp only
      have hupd : ∀ w : Cube (sz ν),
          (fun μ => embedVec (emb μ) (Function.update x ν w μ)) =
          Function.update (fun μ => embedVec (emb μ) (x μ)) ν (embedVec (emb ν) w) := by
        intro w; funext μ
        by_cases hμ : μ = ν
        · subst hμ; simp
        · simp [hμ]
      rw [hupd (vAdd u v), embedVec_vAdd, hB.2 ν hν, ← hupd u, ← hupd v]
  · intro x
    exact hTeq (fun ν => embedVec (emb ν) (x ν))

/-- Two multilinear forms agreeing on all tuples of standard basis vectors are equal. -/
theorem multilinear_eq_of_stdBasis {s : ℕ} {dims : Fin s → ℕ}
    {T₁ T₂ : ((ν : Fin s) → Cube (dims ν)) → Bool}
    (h1 : IsMultilinearForm T₁) (h2 : IsMultilinearForm T₂)
    (heq : ∀ idx : (ν : Fin s) → Fin (dims ν),
      T₁ (fun ν => stdBasis (idx ν)) = T₂ (fun ν => stdBasis (idx ν))) :
    ∀ x, T₁ x = T₂ x := by
  have hzero : ∀ {T : ((ν : Fin s) → Cube (dims ν)) → Bool}, IsMultilinearForm T →
      ∀ (ν : Fin s) (x : (μ : Fin s) → Cube (dims μ)), T (Function.update x ν vZero) = false := by
    intro T hT ν x
    have h := hT ν x vZero vZero
    rw [vAdd_zero] at h
    cases ht : T (Function.update x ν vZero) <;> simp_all
  have hsum : ∀ {T : ((ν : Fin s) → Cube (dims ν)) → Bool}, IsMultilinearForm T →
      ∀ (ν : Fin s) (x : (μ : Fin s) → Cube (dims μ)) (S : Finset (Fin (dims ν))),
        T (Function.update x ν (indSet S)) =
        finsetXor S (fun i => T (Function.update x ν (stdBasis i))) := by
    intro T hT ν x S
    classical
    induction S using Finset.induction_on with
    | empty =>
      have h0 : indSet (∅ : Finset (Fin (dims ν))) = vZero := by funext i; simp [indSet, vZero]
      rw [h0, hzero hT, finsetXor_empty]
    | insert a S ha ih =>
      have hins : indSet (insert a S) = vAdd (stdBasis a) (indSet S) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [indSet, vAdd, stdBasis, ha]
        · simp [indSet, vAdd, stdBasis, hi]
      rw [hins, hT ν x, ih, finsetXor_insert ha]
  have hstep : ∀ (k : ℕ) (hk : k ≤ s) (x : (ν : Fin s) → Cube (dims ν)),
      (∀ ν : Fin s, k ≤ ν.val → ∃ i : Fin (dims ν), x ν = stdBasis i) →
      T₁ x = T₂ x := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      choose idx hidx using fun ν : Fin s => hx ν (Nat.zero_le _)
      have hx_eq : x = fun ν => stdBasis (idx ν) := funext hidx
      rw [hx_eq]
      exact heq idx
    | succ k ih =>
      intro hk x hx
      let ν₀ : Fin s := ⟨k, hk⟩
      let S : Finset (Fin (dims ν₀)) := Finset.univ.filter (fun i => x ν₀ i = true)
      have hx_eq : x = Function.update x ν₀ (indSet S) := by
        funext ν
        by_cases hν : ν = ν₀
        · subst hν
          funext i
          simp only [Function.update_self, indSet, S, Finset.mem_filter, Finset.mem_univ, true_and]
          cases x ν₀ i <;> rfl
        · simp [hν]
      rw [hx_eq, hsum h1 ν₀ x S, hsum h2 ν₀ x S]
      refine finsetXor_congr rfl (fun i _ => ?_)
      apply ih (Nat.le_of_succ_le hk)
      intro ν hν
      by_cases heq' : ν.val = k
      · have hν0 : ν = ν₀ := Fin.ext heq'
        subst hν0
        exact ⟨i, by simp⟩
      · have hgt : k + 1 ≤ ν.val := by omega
        have hne : ν ≠ ν₀ := fun h => heq' (congrArg Fin.val h)
        simpa [hne] using hx ν hgt
  intro x
  exact hstep s (Nat.le_refl s) x (fun ν hν => absurd hν (Nat.not_le_of_lt ν.isLt))

theorem restrictTensor_isMultilinear {s n : ℕ} {T : (Fin s → Cube n) → Bool}
    (hT : IsMultilinearForm T) {sz : Fin s → ℕ}
    (emb : (ν : Fin s) → Fin (sz ν) → Fin n) :
    IsMultilinearForm (restrictTensor T emb) := by
  intro ν x u v
  change T (fun μ => embedVec (emb μ) (Function.update x ν (vAdd u v) μ)) =
    xor (T (fun μ => embedVec (emb μ) (Function.update x ν u μ)))
        (T (fun μ => embedVec (emb μ) (Function.update x ν v μ)))
  have hupd : ∀ w : Cube (sz ν),
      (fun μ => embedVec (emb μ) (Function.update x ν w μ)) =
      Function.update (fun μ => embedVec (emb μ) (x μ)) ν (embedVec (emb ν) w) := by
    intro w; funext μ
    by_cases hμ : μ = ν
    · subst hμ; simp
    · simp [hμ]
  rw [hupd (vAdd u v), embedVec_vAdd, hT ν, ← hupd u, ← hupd v]

/-- Restricting to pairwise disjoint coordinate sides transfers `HasEssentialPRLe` to `HasPartitionRankLe`. -/
theorem hasPartitionRankLe_restrictTensor_of_essential {s n r : ℕ}
    {T : (Fin s → Cube n) → Bool} (hT : IsMultilinearForm T)
    {sz : Fin s → ℕ} (emb : (ν : Fin s) → Fin (sz ν) → Fin n)
    (hdisj : ∀ ν₁ ν₂, ν₁ ≠ ν₂ → ∀ j₁ j₂, emb ν₁ j₁ ≠ emb ν₂ j₂)
    (hepr : HasEssentialPRLe r T) :
    HasPartitionRankLe r (restrictTensor T emb) := by
  rcases hepr with ⟨R, hRml, hRpr, hRagree⟩
  have hEq : restrictTensor T emb = restrictTensor R emb := by
    funext x
    refine multilinear_eq_of_stdBasis (restrictTensor_isMultilinear hT emb)
      (restrictTensor_isMultilinear hRml emb) ?_ x
    intro idx
    change T (fun ν => embedVec (emb ν) (stdBasis (idx ν))) =
      R (fun ν => embedVec (emb ν) (stdBasis (idx ν)))
    simp only [embedVec_stdBasis]
    have hinj : Function.Injective (fun ν => emb ν (idx ν)) := by
      intro ν₁ ν₂ h
      by_contra hne
      exact hdisj ν₁ ν₂ hne (idx ν₁) (idx ν₂) h
    exact (hRagree (fun ν => emb ν (idx ν)) hinj).symm
  rw [hEq]
  exact restrictTensor_hasPartitionRankLe emb hRpr

/-- Order-`s` diagonal tensor `D_{s, m}(x^0, ..., x^{s-1}) = ⨁_{i=0}^{m-1} ∏_{ν=0}^{s-1} x^ν_i`. -/
def diagTensor (s m : ℕ) : (Fin s → Cube m) → Bool :=
  fun x => finsetXor Finset.univ (fun i : Fin m => decide (∀ ν : Fin s, x ν i = true))

theorem diagTensor_isMultilinear (s m : ℕ) : IsMultilinearForm (diagTensor s m) := by
  intro ν x u v
  unfold diagTensor
  rw [← finsetXor_xor]
  refine finsetXor_congr rfl (fun i _ => ?_)
  by_cases hother : ∀ μ : Fin s, μ ≠ ν → x μ i = true
  · have hval : ∀ w : Cube m,
        decide (∀ μ : Fin s, Function.update x ν w μ i = true) = w i := by
      intro w
      by_cases hw : w i = true
      · simp only [hw, decide_eq_true_eq]
        intro μ
        by_cases hμ : μ = ν
        · subst hμ; simp [hw]
        · simp [hμ, hother μ hμ]
      · have hwf : w i = false := by cases h : w i <;> simp_all
        simp only [hwf, decide_eq_false_iff_not]
        intro hall
        have := hall ν
        simp [hwf] at this
    rw [hval (vAdd u v), hval u, hval v]
    rfl
  · push Not at hother
    obtain ⟨μ, hμne, hμf⟩ := hother
    have hfalse : ∀ w : Cube m,
        decide (∀ κ : Fin s, Function.update x ν w κ i = true) = false := by
      intro w
      rw [decide_eq_false_iff_not]
      intro hall
      have := hall μ
      simp [hμne] at this
      exact hμf this
    rw [hfalse (vAdd u v), hfalse u, hfalse v]
    rfl

/-- Exact unnormalized bias sum of `diagTensor s m`: `(2^s - 2)^m`. -/
theorem tensorBiasSum_diagTensor (s m : ℕ) :
    tensorBiasSum (diagTensor s m) = ((2 : ℤ) ^ s - 2) ^ m := by
  unfold tensorBiasSum diagTensor
  let e : (Fin s → Cube m) ≃ (Fin m → (Fin s → Bool)) := Equiv.piComm (fun _ _ => Bool)
  rw [Fintype.sum_equiv e
      (fun x => boolSign (finsetXor Finset.univ (fun i : Fin m => decide (∀ ν : Fin s, x ν i = true))))
      (fun y => boolSign (finsetXor Finset.univ (fun i : Fin m => decide (∀ ν : Fin s, y i ν = true))))
      (fun _ => rfl)]
  have hprod : ∀ y : Fin m → (Fin s → Bool),
      boolSign (finsetXor Finset.univ (fun i : Fin m => decide (∀ ν : Fin s, y i ν = true))) =
      ∏ i : Fin m, boolSign (decide (∀ ν : Fin s, y i ν = true)) := by
    intro y
    let g : Fin m → Bool := fun i => decide (∀ ν : Fin s, y i ν = true)
    have hgen : ∀ S : Finset (Fin m),
        boolSign (finsetXor S g) = ∏ i ∈ S, boolSign (g i) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp [finsetXor_empty, boolSign]
      | insert a S ha ih =>
        rw [finsetXor_insert ha, boolSign_xor, Finset.prod_insert ha, ih]
    exact hgen Finset.univ
  rw [Finset.sum_congr rfl (fun y _ => hprod y)]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (v : Fin s → Bool) => boolSign (decide (∀ ν, v ν = true)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  -- Compute `∑ v : Fin s → Bool, boolSign (decide (∀ ν, v ν = true)) = 2^s - 2`.
  have hsplit : (∑ v : Fin s → Bool, boolSign (decide (∀ ν, v ν = true))) =
      (∑ _v : Fin s → Bool, (1 : ℤ)) - 2 := by
    have hdiff : ∀ v : Fin s → Bool,
        boolSign (decide (∀ ν, v ν = true)) =
        (1 : ℤ) - (if v = (fun _ => true) then 2 else 0) := by
      intro v
      by_cases hv : v = (fun _ => true)
      · subst hv; simp [boolSign]
      · have hnot : ¬ ∀ ν, v ν = true := fun hall => hv (funext hall)
        simp [hv, hnot, boolSign]
    rw [Finset.sum_congr rfl (fun v _ => hdiff v), Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq']
  rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
  simp

/-- Partition-rank lower bound on `diagTensor s m` directly from Lovett's inequality. -/
theorem diagTensor_not_hasPartitionRankLe {s m r : ℕ} (hs : 2 ≤ s)
    (hlt : (2 : ℤ) ^ r * ((2 : ℤ) ^ s - 2) ^ m < (2 : ℤ) ^ (s * m)) :
    ¬ HasPartitionRankLe r (diagTensor s m) := by
  intro hpr
  apply lovett_ar_le_pr s hs (fun _ => m) r (diagTensor s m) (diagTensor_isMultilinear s m) hpr
  unfold HasAnalyticRankGt
  rw [tensorBiasSum_diagTensor]
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hlt

end PCSP45.Examples.Common

