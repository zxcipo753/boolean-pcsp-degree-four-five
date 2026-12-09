module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.Examples.Common

@[expose] public section

/-!
# Bounded-Group Subgroup-Halving Descent (`PCSP45.Examples.GroupDescent`)

Self-contained finite abelian group representation engine adapted directly to `PCSP45.SpecGate`.
Proves both:
1. `group_rep_bounded_adjacent_overlap`: If every operation in `ℱ` is pinned, misses width `k`,
   and has a group presentation of order `≤ D` with `D < 2 ^ (L + 1)`, then `ℱ` has bounded
   coordinate lists with adjacent overlap on every chain of `L` arrows.
2. `group_rep_inAvoidLevel`: Under the same hypotheses on the minor closure of `f`, `f` lies in
   the avoiding-minor hierarchy `InAvoidLevel B L f`.
-/

namespace PCSP45.Examples.GroupDescent

open PCSP45.SpecGate PCSP45.Contracts PCSP45.Examples.Common

structure FinAbGroup where
  order : ℕ
  pos : 0 < order
  zero : Fin order
  add : Fin order → Fin order → Fin order
  neg : Fin order → Fin order
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add : ∀ a, add (neg a) a = zero

namespace FinAbGroup

abbrev E (G : FinAbGroup) : Type := Fin G.order

@[simp] theorem add_zero (G : FinAbGroup) (a : G.E) : G.add a G.zero = a :=
  (G.comm ..).trans (G.zero_add _)

@[simp] theorem add_neg (G : FinAbGroup) (a : G.E) : G.add a (G.neg a) = G.zero :=
  (G.comm ..).trans (G.neg_add _)

@[simp] theorem zero_add_simp (G : FinAbGroup) (a : G.E) : G.add G.zero a = a :=
  G.zero_add a

@[simp] theorem neg_add_simp (G : FinAbGroup) (a : G.E) : G.add (G.neg a) a = G.zero :=
  G.neg_add a

theorem cancel (G : FinAbGroup) (a b c : G.E) (h : G.add a b = G.add a c) : b = c := by
  simpa only [← G.assoc, G.neg_add, G.zero_add] using congrArg (G.add (G.neg a)) h

def sum (G : FinAbGroup) {α : Type*} (l : List α) (w : α → G.E) : G.E :=
  l.foldr (fun i s => G.add (w i) s) G.zero

@[simp] theorem sum_nil (G : FinAbGroup) {α : Type*} (w : α → G.E) : G.sum [] w = G.zero := rfl

@[simp] theorem sum_cons (G : FinAbGroup) {α : Type*} (a : α) (l : List α) (w : α → G.E) :
    G.sum (a :: l) w = G.add (w a) (G.sum l w) := rfl

theorem sum_congr (G : FinAbGroup) {α : Type*} {l : List α} {u v : α → G.E}
    (h : ∀ i ∈ l, u i = v i) : G.sum l u = G.sum l v := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem sum_perm (G : FinAbGroup) {α : Type*} {l r : List α} (h : l.Perm r) (w : α → G.E) :
    G.sum l w = G.sum r w := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [sum_cons, ← G.assoc]; rw [G.comm (w _) (w _)]
  | trans _ _ ih jh => exact ih.trans jh

theorem sum_map (G : FinAbGroup) {α β : Type*} (l : List α) (p : α → β) (w : β → G.E) :
    G.sum (l.map p) w = G.sum l (fun i => w (p i)) := by
  induction l <;> simp_all

@[simp] theorem sum_zero (G : FinAbGroup) {α : Type*} (l : List α) :
    G.sum l (fun _ => G.zero) = G.zero := by
  induction l <;> simp_all

theorem add_four (G : FinAbGroup) (a b c d : G.E) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.assoc, ← G.assoc b, G.comm b c, G.assoc, ← G.assoc]

theorem sum_add (G : FinAbGroup) {α : Type*} (l : List α) (u v : α → G.E) :
    G.sum l (fun i => G.add (u i) (v i)) = G.add (G.sum l u) (G.sum l v) := by
  induction l <;> simp_all [G.add_four]

theorem sum_append (G : FinAbGroup) {α : Type*} (A T : List α) (w : α → G.E) :
    G.sum (A ++ T) w = G.add (G.sum A w) (G.sum T w) := by
  induction A <;> simp_all [G.assoc]

theorem sum_filter (G : FinAbGroup) {α : Type*} (l : List α) (p : α → Bool) (w : α → G.E) :
    G.sum (l.filter p) w = G.sum l (fun i => if p i then w i else G.zero) := by
  induction l with
  | nil => rfl
  | cons i l ih => cases e : p i <;> simp [e, ih]

theorem sum_commute (G : FinAbGroup) {α β : Type*} (A : List α) (T : List β) (w : α → β → G.E) :
    G.sum A (fun i => G.sum T (w i)) = G.sum T (fun j => G.sum A (fun i => w i j)) := by
  induction A with
  | nil => simp
  | cons i A ih => simp only [G.sum_cons, ih, ← G.sum_add]

def times (G : FinAbGroup) (n : ℕ) (a : G.E) : G.E :=
  Nat.rec G.zero (fun _ s => G.add a s) n

@[simp] theorem times_zero (G : FinAbGroup) (a : G.E) : G.times 0 a = G.zero := rfl

@[simp] theorem times_succ (G : FinAbGroup) (n : ℕ) (a : G.E) :
    G.times (n + 1) a = G.add a (G.times n a) := rfl

theorem times_add (G : FinAbGroup) (u v : ℕ) (a : G.E) :
    G.times (u + v) a = G.add (G.times u a) (G.times v a) := by
  induction u <;> simp_all [Nat.succ_add, G.assoc]

theorem sum_const (G : FinAbGroup) {α : Type*} (l : List α) (a : G.E) :
    G.sum l (fun _ => a) = G.times l.length a := by
  induction l <;> simp_all

theorem sum_indicator (G : FinAbGroup) {α : Type*} (l : List α) (p : α → Bool) (a : G.E) :
    G.sum l (fun i => if p i then a else G.zero) = G.times (l.countP p) a := by
  induction l with
  | nil => rfl
  | cons i l ih => cases e : p i <;> simp [e, ih]

private theorem enum_perm {n : ℕ} (p : Fin n → Fin n)
    (inj : ∀ i j, p i = p j → i = j) (onto : ∀ j, ∃ i, p i = j) :
    ((List.finRange n).map p).Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup _ (List.nodup_finRange n)).2
  · simp [onto]
  · apply List.Pairwise.map _ _ (List.nodup_finRange n)
    exact fun _ _ h e => h (inj _ _ e)

theorem order_times (G : FinAbGroup) (a : G.E) : G.times G.order a = G.zero := by
  let l := List.finRange G.order
  have perm := enum_perm (G.add a) (G.cancel a) (fun j =>
    ⟨G.add (G.neg a) j, by simp [← G.assoc]⟩)
  have h := G.sum_perm perm id
  rw [G.sum_map] at h
  change G.sum l (fun i => G.add a i) = G.sum l id at h
  rw [G.sum_add l (fun _ => a) (fun i => i), G.sum_const] at h
  rw [show l.length = G.order from List.length_finRange] at h
  rw [G.comm] at h
  exact G.cancel _ _ _ (h.trans (G.add_zero _).symm)

theorem times_mod_of_period (G : FinAbGroup) {p : ℕ} (hp : 0 < p) {a : G.E}
    (h : G.times p a = G.zero) (n : ℕ) : G.times (n % p) a = G.times n a := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < p
    · rw [Nat.mod_eq_of_lt hn]
    · rw [Nat.mod_eq_sub_mod (by omega), ih (n - p) (by omega)]
      conv => rhs; rw [show n = p + (n - p) by omega, G.times_add, h, G.zero_add]

theorem least_witness {P : ℕ → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ j, P j → n ≤ j := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hp⟩ := e; exact ih j hj hp
    · exact ⟨n, hn, fun j hp => Nat.le_of_not_gt (fun hj => e ⟨j, hj, hp⟩)⟩

structure Subgroup (G : FinAbGroup) where
  mem : G.E → Prop
  zero_mem : mem G.zero
  add_mem : ∀ {a b}, mem a → mem b → mem (G.add a b)
  neg_mem : ∀ {a}, mem a → mem (G.neg a)

noncomputable def Subgroup.elements {G : FinAbGroup} (K : G.Subgroup) : List G.E := by
  classical exact (List.finRange G.order).filter fun a => decide (K.mem a)

@[simp] theorem Subgroup.mem_elements {G : FinAbGroup} (K : G.Subgroup) (a : G.E) :
    a ∈ K.elements ↔ K.mem a := by
  classical simp [Subgroup.elements]

theorem Subgroup.nodup_elements {G : FinAbGroup} (K : G.Subgroup) : K.elements.Nodup := by
  classical exact (List.nodup_finRange _).filter _

noncomputable abbrev Subgroup.card {G : FinAbGroup} (K : G.Subgroup) : ℕ := K.elements.length

theorem Subgroup.card_double_le {G : FinAbGroup} (K : G.Subgroup) (proper : ∃ s, ¬ K.mem s) :
    2 * K.card ≤ G.order := by
  obtain ⟨s, hs⟩ := proper
  let l := K.elements
  have nd : (l ++ l.map (G.add s)).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨K.nodup_elements,
      List.Pairwise.map _ (fun _ _ h e => h (G.cancel s _ _ e)) K.nodup_elements, ?_⟩
    intro x hx y hy e
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    have hx' := (Subgroup.mem_elements K _).mp hx
    have ha' := (Subgroup.mem_elements K _).mp ha
    rw [e] at hx'
    have h := K.add_mem hx' (K.neg_mem ha')
    exact hs (by simpa [G.assoc] using h)
  have h := nd.length_le_of_subset (l₂ := List.finRange G.order) (fun _ _ => List.mem_finRange _)
  simpa [l, Nat.two_mul] using h

def Generated (G : FinAbGroup) : List G.E → G.E → Prop
  | [], x => x = G.zero
  | a :: S, x => ∃ (n : Fin G.order) (b : G.E), Generated G S b ∧ x = G.add (G.times n.val a) b

theorem generated_zero (G : FinAbGroup) (S : List G.E) : G.Generated S G.zero := by
  induction S with
  | nil => rfl
  | cons _ S ih => exact ⟨⟨0, G.pos⟩, _, ih, by simp⟩

theorem generated_add (G : FinAbGroup) (S : List G.E) {x y}
    (hx : G.Generated S x) (hy : G.Generated S y) : G.Generated S (G.add x y) := by
  induction S generalizing x y with
  | nil => change x = G.zero at hx; change y = G.zero at hy; simp [Generated, hx, hy]
  | cons a S ih =>
    obtain ⟨i, b, hb, rfl⟩ := hx
    obtain ⟨j, c, hc, rfl⟩ := hy
    exact ⟨⟨(i.val + j.val) % G.order, Nat.mod_lt _ G.pos⟩, _, ih hb hc, by
      rw [G.times_mod_of_period G.pos (G.order_times _), G.times_add, G.add_four]⟩

theorem generated_times (G : FinAbGroup) (S : List G.E) {a} (h : G.Generated S a) (n : ℕ) :
    G.Generated S (G.times n a) := by
  induction n with
  | zero => exact G.generated_zero S
  | succ _ ih => exact G.generated_add S h ih

theorem times_pred (G : FinAbGroup) (a : G.E) : G.times (G.order - 1) a = G.neg a := by
  apply G.cancel a
  rw [G.add_neg, ← G.times_succ, Nat.sub_add_cancel G.pos, G.order_times]

def generatedSubgroup (G : FinAbGroup) (S : List G.E) : G.Subgroup where
  mem := G.Generated S
  zero_mem := G.generated_zero S
  add_mem := G.generated_add S
  neg_mem := fun {a} h => G.times_pred a ▸ G.generated_times S h (G.order - 1)

theorem generator_mem (G : FinAbGroup) {S : List G.E} {a} (h : a ∈ S) : G.Generated S a := by
  induction S with
  | nil => simp at h
  | cons b S ih =>
    rcases List.mem_cons.mp h with rfl | ha
    · exact ⟨⟨1 % G.order, Nat.mod_lt _ G.pos⟩, _, G.generated_zero S, by
        rw [G.times_mod_of_period G.pos (G.order_times _), G.times_succ]; simp⟩
    · exact ⟨⟨0, G.pos⟩, _, ih ha, by simp⟩

theorem Subgroup.sum_mem {G : FinAbGroup} (K : G.Subgroup) {α : Type*} (l : List α)
    (w : α → G.E) (h : ∀ i ∈ l, K.mem (w i)) : K.mem (G.sum l w) := by
  induction l with
  | nil => exact K.zero_mem
  | cons i l ih =>
    exact K.add_mem (h _ List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem draw (G : FinAbGroup) {α : Type*} [DecidableEq α] (w : α → G.E)
    (pool : List α) (nd : pool.Nodup) (S : List G.E) (ns : S.Nodup)
    (stock : ∀ a ∈ S, G.order ≤ (pool.filter fun i => decide (w i = a)).length)
    {z} (hz : G.Generated S z) :
    ∃ A : List α, A.Nodup ∧ A ⊆ pool ∧ G.sum A w = z ∧
      (∀ i ∈ A, w i ∈ S) ∧ ∀ a, (A.filter fun i => decide (w i = a)).length ≤ G.order := by
  induction S generalizing z with
  | nil => exact ⟨[], by simp, by simp, hz.symm, by simp, by simp⟩
  | cons a S ih =>
    obtain ⟨n, b, hb, rfl⟩ := hz
    have ⟨fresh, ns'⟩ := List.nodup_cons.mp ns
    obtain ⟨T, nt, ts, st, memT, boundT⟩ :=
      ih ns' (fun g hg => stock g (List.mem_cons_of_mem _ hg)) hb
    let R := (pool.filter fun i => decide (w i = a)).take n.val
    have info {i} (hi : i ∈ R) := List.mem_filter.mp ((List.take_subset ..) hi)
    have nr : R.Nodup := (nd.filter _).sublist (List.take_sublist ..)
    have len : R.length = n.val := by
      simp [R, Nat.min_eq_left (Nat.le_trans (Nat.le_of_lt n.isLt) (stock _ List.mem_cons_self))]
    have ra (i) (hi : i ∈ R) : w i = a := of_decide_eq_true (info hi).2
    have neq (i) (hi : i ∈ T) : w i ≠ a := fun e => fresh (e ▸ memT i hi)
    refine ⟨R ++ T, List.pairwise_append.mpr ⟨nr, nt, ?_⟩,
      List.append_subset.mpr ⟨fun _ h => (info h).1, ts⟩, ?_, ?_, ?_⟩
    · intro i hi j hj e; exact neq j hj (e ▸ ra i hi)
    · rw [G.sum_append, G.sum_congr ra, G.sum_const, len, st]
    · intro i hi; rcases List.mem_append.mp hi with hr | ht
      · simp [ra i hr]
      · exact List.mem_cons_of_mem _ (memT i ht)
    · intro g; rw [List.filter_append, List.length_append]
      by_cases e : g = a
      · subst g
        have ht : (T.filter fun i => decide (w i = a)) = [] :=
          List.filter_eq_nil_iff.mpr (by simpa using neq)
        rw [ht, List.length_nil, Nat.add_zero]
        exact Nat.le_trans (List.length_filter_le ..) (len ▸ Nat.le_of_lt n.isLt)
      · have hr : (R.filter fun i => decide (w i = g)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro i hi; simp [ra i hi, Ne.symm e]
        simpa [hr] using boundT g

private theorem pack (G : FinAbGroup) {α β : Type*} [DecidableEq α] (w : α → G.E)
    (S : List G.E) (ns : S.Nodup) (targets : List (β × G.E)) (last : β)
    (pool : List α) (nd : pool.Nodup)
    (stock : ∀ a ∈ S, targets.length * G.order ≤ (pool.filter fun i => decide (w i = a)).length)
    (inside : ∀ p ∈ targets, G.Generated S p.2) :
    ∃ (pi : α → β) (b : G.E), ∀ x : β → Bool,
      G.sum pool (fun i => if x (pi i) then w i else G.zero) =
      G.add (G.sum targets (fun p => if x p.1 then p.2 else G.zero)) (if x last then b else G.zero) := by
  induction targets generalizing pool with
  | nil => exact ⟨fun _ => last, G.sum pool w, fun x => by cases e : x last <;> simp [e]⟩
  | cons p T ih =>
    have supply (a) (ha : a ∈ S) := stock a ha
    simp only [List.length_cons, Nat.succ_mul] at supply
    obtain ⟨A, na, ap, sa, _, quota⟩ := G.draw w pool nd S ns
      (fun a ha => by have := supply a ha; omega) (inside _ List.mem_cons_self)
    let rest := pool.filter fun i => decide (i ∉ A)
    have dis (i) (hi : i ∈ rest) : i ∉ A := of_decide_eq_true (List.mem_filter.mp hi).2
    have perm : pool.Perm (A ++ rest) := by
      apply (List.perm_ext_iff_of_nodup nd (List.pairwise_append.mpr
        ⟨na, nd.filter _, fun _ ha j hj e => dis j hj (e ▸ ha)⟩)).mpr
      intro i
      by_cases hi : i ∈ A
      · simp [hi, ap hi]
      · simp [hi]
    have stock' (a) (ha : a ∈ S) := (perm.filter (fun i => decide (w i = a))).length_eq
    obtain ⟨pi, b, read⟩ := ih rest (nd.filter _) (fun a ha => by
      have eqn := stock' a ha; simp only [List.filter_append, List.length_append] at eqn
      have := supply a ha; have := quota a; omega)
      (fun u hu => inside u (List.mem_cons_of_mem _ hu))
    refine ⟨fun i => if i ∈ A then p.1 else pi i, b, fun x => ?_⟩
    rw [G.sum_perm perm, G.sum_append]
    have head : G.sum A (fun i => if x (if i ∈ A then p.1 else pi i) then w i else G.zero) =
        (if x p.1 then p.2 else G.zero) := by
      cases h : x p.1
      · exact (G.sum_congr (fun i hi => by simp [hi, h])).trans (G.sum_zero A)
      · exact (G.sum_congr (fun i hi => by simp [hi, h])).trans sa
    rw [head, G.sum_congr (l := rest) (v := fun i => if x (pi i) then w i else G.zero)
      (fun i hi => by simp [dis i hi]), read, G.sum_cons, G.assoc]

end FinAbGroup

def sumWeights {m : ℕ} (G : FinAbGroup) (w : Fin m → G.E) (x : Cube m) : G.E :=
  G.sum (List.finRange m) fun i => if x i then w i else G.zero

structure GroupRep {m : ℕ} (f : BoolOp m) where
  G : FinAbGroup
  w : Fin m → G.E
  decode : G.E → Bool
  represents : ∀ x, f x = decode (sumWeights G w x)

def HasGroupRepLe (D : ℕ) {m : ℕ} (f : BoolOp m) : Prop :=
  ∃ r : GroupRep f, r.G.order ≤ D

noncomputable def interchangeClass {m : ℕ} (f : BoolOp m) (i : Fin m) : List (Fin m) := by
  classical exact (List.finRange m).filter fun j => decide (Interchangeable f i j)

@[simp] theorem mem_interchangeClass {m : ℕ} {f : BoolOp m} {i j : Fin m} :
    j ∈ interchangeClass f i ↔ Interchangeable f i j := by
  classical simp [interchangeClass]

def classCap (D k : ℕ) : ℕ := D * (2 * k * D) + D ^ 2

noncomputable def smallClassList (D k : ℕ) {m : ℕ} (f : BoolOp m) : List (Fin m) := by
  classical exact (List.finRange m).filter fun i => decide ((interchangeClass f i).length ≤ classCap D k)

@[simp] theorem mem_smallClassList {D k m : ℕ} {f : BoolOp m} {i : Fin m} :
    i ∈ smallClassList D k f ↔ (interchangeClass f i).length ≤ classCap D k := by
  classical simp [smallClassList]

theorem equal_weights_interchangeable {m : ℕ} {f : BoolOp m} (r : GroupRep f) {i j : Fin m}
    (h : r.w i = r.w j) : Interchangeable f i j := by
  intro x
  rw [r.represents, r.represents x]
  congr 1
  let p := swapIdx i j
  have inv := swapIdx_invol i j
  have perm := FinAbGroup.enum_perm p (fun a b e => (inv a).symm.trans ((congrArg p e).trans (inv b)))
    (fun a => ⟨p a, inv a⟩)
  have e := r.G.sum_perm perm (fun s => if x s then r.w s else r.G.zero)
  rw [r.G.sum_map] at e
  apply Eq.trans _ e
  apply r.G.sum_congr
  intro s _
  have hw : r.w s = r.w (p s) := by
    simp only [p, swapIdx]
    split_ifs with h1 h2
    · subst h1; exact h
    · subst h2; exact h.symm
    · rfl
  simp only [swapCoord, p, hw]

private theorem fiber_bound {α : Type*} {n : ℕ} (l : List α) (nd : l.Nodup) (u : α → Fin n)
    (b : ℕ) (h : ∀ a, (l.filter (fun i => decide (u i = a))).length ≤ b) : l.length ≤ n * b := by
  let fiber (a : Fin n) := l.filter fun i => decide (u i = a)
  have count (s : List (Fin n)) : ((s.flatMap fiber).length) ≤ s.length * b := by
    induction s with
    | nil => simp
    | cons a s ih => simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (h a) ih
  apply Nat.le_trans (nd.length_le_of_subset (l₂ := (List.finRange n).flatMap fiber) ?_)
    (by simpa using count (List.finRange n))
  intro i hi
  exact List.mem_flatMap.mpr ⟨u i, List.mem_finRange _, List.mem_filter.mpr ⟨hi, by simp⟩⟩

theorem smallClassList_length_le {D k m : ℕ} {f : BoolOp m} (hr : HasGroupRepLe D f) :
    (smallClassList D k f).length ≤ D * classCap D k := by
  classical
  obtain ⟨r, hr⟩ := hr
  apply Nat.le_trans (fiber_bound _ ((List.nodup_finRange m).filter _) r.w _ ?_)
    (Nat.mul_le_mul_right _ hr)
  intro a
  let l := (smallClassList D k f).filter fun i => decide (r.w i = a)
  change l.length ≤ _
  cases he : l with
  | nil => simp
  | cons i s =>
    have hi : i ∈ l := he ▸ List.mem_cons_self
    have info (j) (hj : j ∈ l) := List.mem_filter.mp hj
    have size := mem_smallClassList.mp (info _ hi).1
    rw [← he]
    apply Nat.le_trans _ size
    apply List.Nodup.length_le_of_subset
    · exact ((List.nodup_finRange m).filter _).filter _
    · intro j hj
      apply mem_interchangeClass.mpr
      exact equal_weights_interchangeable r
        ((of_decide_eq_true (info _ hi).2).trans (of_decide_eq_true (info _ hj).2).symm)

private theorem swap_count {m : ℕ} (l : List (Fin m)) (nd : l.Nodup) {i j : Fin m}
    (hi : i ∈ l) (hj : j ∈ l) (x : Cube m) : l.countP (swapCoord i j x) = l.countP x := by
  let p := swapIdx i j
  have inv := swapIdx_invol i j
  have inside (s) (hs : s ∈ l) : p s ∈ l := by
    simp only [p, swapIdx]; split_ifs <;> simp_all
  have perm : (l.map p).Perm l := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.map p (fun _ _ h e =>
      h ((inv _).symm.trans ((congrArg p e).trans (inv _)))) nd) nd).mpr
    intro s
    constructor
    · intro he; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he; exact inside a ha
    · exact fun hs => List.mem_map.mpr ⟨p s, inside s hs, inv s⟩
  change l.countP (x ∘ p) = l.countP x
  rw [← List.countP_map]; exact perm.countP_eq x

private theorem interchangeable_read {m : ℕ} {f : BoolOp m} (C : List (Fin m)) (nd : C.Nodup)
    (sym : ∀ i ∈ C, ∀ j ∈ C, Interchangeable f i j)
    (x y : Cube m) (out : ∀ i, i ∉ C → x i = y i) (eqn : C.countP x = C.countP y) :
    f x = f y := by
  induction C generalizing x y with
  | nil => exact congrArg f (funext (fun i => out i (by simp)))
  | cons i C ih =>
    have ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    have tailSym := fun a (ha : a ∈ C) b (hb : b ∈ C) =>
      sym a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have finish (z : Cube m) (hz : z i = y i)
        (hout : ∀ a, a ∉ i :: C → z a = y a) (count : (i :: C).countP z = (i :: C).countP y) :
        f z = f y := by
      apply ih nd' tailSym z y
      · intro a ha; by_cases e : a = i
        · simpa [e] using hz
        · exact hout a (by simp [ha, e])
      · simpa [List.countP_cons, hz] using count
    by_cases same : x i = y i
    · exact finish x same out eqn
    have witness : ∃ j ∈ C, x j = y i := by
      apply Classical.byContradiction; intro no
      have all (j) (hj : j ∈ C) : x j ≠ y i := fun e => no ⟨j, hj, e⟩
      cases e : y i
      · have hxC : ∀ j ∈ C, x j = true := fun j hj => by
          have := all j hj; rw [e] at this; cases hxj : x j <;> simp_all
        have h := (List.countP_eq_length (p := x) (l := C)).mpr hxC
        have le := List.countP_le_length (p := y) (l := C)
        have hxi : x i = true := by cases hxi' : x i <;> simp_all
        simp [e, hxi, h] at eqn
        omega
      · have hxC : ∀ j ∈ C, x j = false := fun j hj => by
          have := all j hj; rw [e] at this; cases hxj : x j <;> simp_all
        have h := (List.countP_eq_zero (p := x) (l := C)).mpr (fun j hj => by simp [hxC j hj])
        have hxi : x i = false := by cases hxi' : x i <;> simp_all
        simp [e, hxi, h] at eqn
    obtain ⟨j, hj, ej⟩ := witness
    rw [← sym i List.mem_cons_self j (List.mem_cons_of_mem _ hj) x]
    apply finish
    · simp [swapCoord, swapIdx, ej]
    · intro a ha
      have ha' := List.mem_cons.not.mp ha
      have ai : a ≠ i := fun h => ha' (Or.inl h)
      have aj : a ≠ j := fun h => ha' (Or.inr (h ▸ hj))
      simpa [swapCoord, swapIdx, ai, aj] using out a ha
    · exact (swap_count _ nd List.mem_cons_self (List.mem_cons_of_mem _ hj) x).trans eqn

private def paint {m : ℕ} (C A : List (Fin m)) (x : Cube m) : Cube m :=
  fun i => if i ∈ C then decide (i ∈ A) else x i

private theorem count_paint {m : ℕ} {C A : List (Fin m)} (nd : C.Nodup) (na : A.Nodup)
    (sub : A ⊆ C) (x : Cube m) : C.countP (paint C A x) = A.length := by
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (nd.filter _) na).mpr
  intro i
  by_cases hi : i ∈ A
  · simp [paint, hi, sub hi]
  · by_cases hiC : i ∈ C <;> simp [paint, hi, hiC]

private def classRead {m : ℕ} (f : BoolOp m) (C : List (Fin m)) (x : Cube m) (t : ℕ) : Bool :=
  f (paint C (C.take t) x)

private theorem read_at {m : ℕ} {f : BoolOp m} {C : List (Fin m)} (nd : C.Nodup)
    (sym : ∀ i ∈ C, ∀ j ∈ C, Interchangeable f i j) (x z : Cube m)
    (hout : ∀ i, i ∉ C → z i = x i) :
    f z = classRead f C x (C.countP z) := by
  apply interchangeable_read C nd sym
  · intro i hi; simp [paint, hi, hout i hi]
  · rw [count_paint nd (nd.sublist (List.take_sublist ..)) (List.take_subset ..),
      List.length_take, Nat.min_eq_left (List.countP_le_length ..)]

private theorem sum_partition {m : ℕ} (G : FinAbGroup) (C : List (Fin m)) (nd : C.Nodup)
    (w : Fin m → G.E) :
    G.sum (List.finRange m) w =
      G.add (G.sum C w) (G.sum ((List.finRange m).filter (fun i => decide (i ∉ C))) w) := by
  let other := (List.finRange m).filter (fun i => decide (i ∉ C))
  have perm : (List.finRange m).Perm (C ++ other) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange m)
      (List.pairwise_append.mpr ⟨nd, (List.nodup_finRange m).filter _, ?_⟩)).mpr
    · intro i
      by_cases hi : i ∈ C <;> simp [hi]
    · intro i hi j hj e
      exact (of_decide_eq_true (List.mem_filter.mp hj).2) (e ▸ hi)
  rw [G.sum_perm perm]
  exact G.sum_append ..

private theorem subclass_perm {α : Type*} [DecidableEq α] {C A : List α} (nd : C.Nodup)
    (na : A.Nodup) (sub : A ⊆ C) : (C.filter fun i => decide (i ∈ A)).Perm A := by
  apply (List.perm_ext_iff_of_nodup (nd.filter _) na).mpr
  intro i
  by_cases hi : i ∈ A <;> simp [hi, fun h => sub h]

private theorem read_subset {m : ℕ} {f : BoolOp m} {C : List (Fin m)} (nd : C.Nodup)
    (sym : ∀ i ∈ C, ∀ j ∈ C, Interchangeable f i j) (x : Cube m) {A : List (Fin m)}
    (na : A.Nodup) (sub : A ⊆ C) : f (paint C A x) = classRead f C x A.length := by
  simpa only [count_paint nd na sub] using
    read_at nd sym x (paint C A x) (fun _ hi => by simp [paint, hi])

theorem replace_weights_in_class {m : ℕ} {f : BoolOp m} (r : GroupRep f) (C : List (Fin m))
    (nd : C.Nodup) (sym : ∀ i ∈ C, ∀ j ∈ C, Interchangeable f i j) (a : r.G.E)
    (freq : r.G.order ≤ (C.filter fun i => decide (r.w i = a)).length) (x : Cube m) :
    f x = r.decode (sumWeights r.G (fun i => if i ∈ C then a else r.w i) x) := by
  let p := r.G.order
  have period : r.G.times p a = r.G.zero := r.G.order_times a
  have pos : 0 < p := r.G.pos
  let R := (C.filter fun i => decide (r.w i = a)).take p
  have nr : R.Nodup := (nd.filter _).sublist (List.take_sublist ..)
  have len : R.length = p := by
    change ((C.filter fun i => decide (r.w i = a)).take p).length = p
    rw [List.length_take, Nat.min_eq_left freq]
  have prop {i} (hi : i ∈ R) := List.mem_filter.mp ((List.take_subset ..) hi)
  have rc : R ⊆ C := fun _ hi => (prop hi).1
  let outside := (List.finRange m).filter fun i => decide (i ∉ C)
  let b := r.G.sum outside (fun i => if x i then r.w i else r.G.zero)
  have read {A : List (Fin m)} (na : A.Nodup) (ac : A ⊆ C) :
      classRead f C x A.length = r.decode (r.G.add (r.G.sum A r.w) b) := by
    rw [← read_subset nd sym x na ac, r.represents, sumWeights, sum_partition r.G C nd]
    congr 2
    · calc
        _ = r.G.sum C (fun i => if i ∈ A then r.w i else r.G.zero) :=
          r.G.sum_congr (fun i hi => by simp [paint, hi])
        _ = _ := by
          simpa only [decide_eq_true_eq] using
            (r.G.sum_filter C (fun i => decide (i ∈ A)) r.w).symm.trans
              (r.G.sum_perm (subclass_perm nd na ac) _)
    · exact r.G.sum_congr (fun i hi => by simp [paint, of_decide_eq_true (List.mem_filter.mp hi).2])
  have constR {A : List (Fin m)} (ar : A ⊆ R) :
      r.G.sum A r.w = r.G.times A.length a :=
    (r.G.sum_congr (fun _ hi => of_decide_eq_true (prop (ar hi)).2)).trans (r.G.sum_const A a)
  have formula (t : ℕ) (ht : t ≤ C.length) :
      classRead f C x t = r.decode (r.G.add (r.G.times t a) b) := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases small : t ≤ R.length
      · have ar : R.take t ⊆ R := List.take_subset ..
        simpa only [constR ar, List.length_take, Nat.min_eq_left small] using
          read (nr.sublist (List.take_sublist ..)) (List.Subset.trans ar rc)
      · let rest := C.filter fun i => decide (i ∉ R)
        let T := rest.take (t - R.length)
        have both : (R ++ rest).Nodup := List.pairwise_append.mpr
          ⟨nr, nd.filter _, fun _ hi _ hj e => (of_decide_eq_true (List.mem_filter.mp hj).2) (e ▸ hi)⟩
        have perm : (R ++ rest).Perm C := by
          apply (List.perm_ext_iff_of_nodup both nd).mpr
          intro i
          by_cases hi : i ∈ R
          · simp [rest, hi, rc hi]
          · simp [rest, hi]
        have enough : t - R.length ≤ rest.length := by
          have h := perm.length_eq; simp only [List.length_append] at h; omega
        have lt' : T.length = t - R.length := by simp [T, Nat.min_eq_left enough]
        have tc : T ⊆ C := fun _ h => (List.mem_filter.mp ((List.take_subset ..) h)).1
        have nt : (R ++ T).Nodup := both.sublist ((List.take_sublist ..).append_left _)
        have leq : (R ++ T).length = t := by simp [lt']; omega
        rw [← leq, read nt (List.append_subset.mpr ⟨rc, tc⟩), r.G.sum_append,
          constR (List.Subset.refl R), len, period, r.G.zero_add,
          ← read (List.pairwise_append.mp nt).2.1 tc, lt', leq]
        rw [ih _ (by omega) (by omega)]
        congr 2
        conv => rhs; rw [show t = p + (t - R.length) by omega, r.G.times_add, period, r.G.zero_add]
  rw [read_at nd sym x x (by simp), formula _ (List.countP_le_length ..), sumWeights,
    sum_partition r.G C nd]
  congr 2
  · exact (r.G.sum_indicator C x a).symm.trans (r.G.sum_congr (fun i hi => by simp [hi]))
  · exact r.G.sum_congr (fun i hi => by simp [of_decide_eq_true (List.mem_filter.mp hi).2])

private theorem countP_finRange_eq_wt {m : ℕ} (x : Cube m) :
    (List.finRange m).countP x = wt x := by
  rw [List.countP_eq_length_filter]
  unfold wt
  have h1 : ((List.finRange m).filter x).length = ((List.finRange m).filter x).toFinset.card := by
    rw [List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  rw [h1]
  congr 1
  ext i
  simp

private def frequent {m : ℕ} {f : BoolOp m} (r : GroupRep f) (j : ℕ) : List r.G.E :=
  (List.finRange r.G.order).filter fun a =>
    decide (j ≤ ((List.finRange m).filter fun i => decide (r.w i = a)).length)

private theorem block_minor_of_generated {m : ℕ} {f : BoolOp m} (r : GroupRep f) (k D : ℕ)
    (leD : r.G.order ≤ D)
    (h : r.G.Generated (frequent r (2 * k * D)) (r.G.sum (List.finRange m) r.w)) :
    ∃ π : Fin m → Fin (2 * k + 1), IsBlockSym k (minor f π) := by
  let G := r.G
  let σ := G.sum (List.finRange m) r.w
  let S := frequent r (2 * k * D)
  let first (i : Fin k) : Fin (2 * k + 1) := ⟨i.val, by omega⟩
  let second (i : Fin (k + 1)) : Fin (2 * k + 1) := ⟨k + i.val, by omega⟩
  let A := (List.finRange k).map fun i => (first i, G.neg σ)
  let T := (List.finRange k).map fun i => (second i.succ, σ)
  have neg : G.Generated S (G.neg σ) := (G.generatedSubgroup S).neg_mem h
  obtain ⟨π, b, read⟩ := G.pack r.w S ((List.nodup_finRange _).filter _) (A ++ T) (second 0)
    (List.finRange m) (List.nodup_finRange _) (fun a ha => by
      have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
      simp only [A, T, List.length_append, List.length_map, List.length_finRange]
      exact Nat.le_trans (Nat.mul_le_mul_left (k + k) leD) (by simpa [Nat.two_mul] using ha'))
    (by intro p hp; rcases List.mem_append.mp hp with ha | ht
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact neg
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; exact h)
  have formula (x : Cube (2 * k + 1)) := read x
  simp only [G.sum_append, A, T, G.sum_map] at formula
  have totals := formula (fun _ => true)
  simp only [ite_true, G.sum_const, List.length_finRange] at totals
  have bal (u : ℕ) : G.add (G.times u (G.neg σ)) (G.times u σ) = G.zero := by
    induction u with
    | zero => simp
    | succ u ih => simp only [G.times_succ, G.add_four, G.neg_add, ih, G.zero_add]
  rw [bal, G.zero_add] at totals
  have hb : b = σ := totals.symm
  have hwtL : ∀ x : Cube (2 * k + 1), wt (fun i : Fin k => x (first i)) = widthLeftWt k x := by
    intro x; unfold wt widthLeftWt
    refine Finset.card_bij (fun i _ => first i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨i.isLt, hi⟩
    · intro a _ b _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, Fin.ext rfl⟩
  have hwtR : ∀ x : Cube (2 * k + 1), wt (fun i : Fin (k + 1) => x (second i)) = widthRightWt k x := by
    intro x; unfold wt widthRightWt
    refine Finset.card_bij (fun i _ => second i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨Nat.le_add_right k i.val, hi⟩
    · intro a _ b _ heq
      have hv := congrArg Fin.val heq; dsimp [second] at hv; exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj' : j.val - k < k + 1 := by omega
      have hsec : second ⟨j.val - k, hj'⟩ = j := Fin.ext (by dsimp [second]; omega)
      exact ⟨⟨j.val - k, hj'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [hsec]; exact hj.2⟩, hsec⟩
  have profile (x : Cube (2 * k + 1)) : minor f π x = r.decode (G.add
      (G.times (widthLeftWt k x) (G.neg σ)) (G.times (widthRightWt k x) σ)) := by
    rw [show minor f π x = r.decode _ from r.represents _]
    apply congrArg r.decode
    apply (formula x).trans
    rw [hb, G.assoc, ← hwtL x, ← hwtR x]
    congr 1
    · rw [G.sum_indicator, countP_finRange_eq_wt]
    · rw [← countP_finRange_eq_wt, ← G.sum_indicator, List.finRange_succ, G.sum_cons, G.sum_map, G.comm]
  exact ⟨π, fun x y eq₁ eq₂ => by rw [profile x, profile y, eq₁, eq₂]⟩

def preimageList {α β : Type*} [DecidableEq β] (π : α → β) (l : List α) (j : β) : List α :=
  l.filter fun i => decide (π i = j)

private theorem sum_point (G : FinAbGroup) {n : ℕ} (i : Fin n) (a : G.E) :
    G.sum (List.finRange n) (fun j => if i = j then a else G.zero) = a := by
  have h := G.sum_indicator (List.finRange n) (fun j => decide (i = j)) a
  have perm := subclass_perm (C := List.finRange n) (A := [i]) (List.nodup_finRange n)
    (by simp) (by simp)
  have e : (List.finRange n).countP (fun j => decide (i = j)) = 1 := by
    rw [List.countP_eq_length_filter]
    simpa [eq_comm] using perm.length_eq
  simpa [e] using h

def pushWeights {m n : ℕ} (G : FinAbGroup) (w : Fin m → G.E) (π : Fin m → Fin n) (j : Fin n) : G.E :=
  G.sum (preimageList π (List.finRange m) j) w

theorem sumWeights_minor {m n : ℕ} (G : FinAbGroup) (w : Fin m → G.E) (π : Fin m → Fin n) (x : Cube n) :
    sumWeights G (pushWeights G w π) x = sumWeights G w (fun i => x (π i)) := by
  unfold sumWeights
  calc
    _ = G.sum (List.finRange n) (fun j => G.sum (List.finRange m)
        (fun i => if π i = j then (if x (π i) then w i else G.zero) else G.zero)) := by
      apply G.sum_congr
      intro j _
      simp only [pushWeights, preimageList, G.sum_filter, decide_eq_true_eq]
      cases e : x j
      · simp only [Bool.false_eq_true, ite_false]
        symm
        apply Eq.trans _ (G.sum_zero (List.finRange m))
        apply G.sum_congr
        intro i _
        by_cases hij : π i = j
        · rw [hij, e]; simp
        · simp [hij]
      · simp only [ite_true]
        apply G.sum_congr
        intro i _
        by_cases hij : π i = j
        · rw [hij, e]; simp
        · simp [hij]
    _ = _ := (G.sum_commute ..).trans (G.sum_congr (fun _ _ => sum_point G ..))

private theorem large_class_weight {m D : ℕ} (G : FinAbGroup) (K : G.Subgroup) (w : Fin m → G.E)
    (E C : List (Fin m)) (nd : C.Nodup) (bad : ∀ i, ¬ K.mem (w i) → i ∈ E)
    (leD : G.order ≤ D) (size : E.length + D ^ 2 < C.length) :
    ∃ a, K.mem a ∧ G.order ≤ (C.filter fun i => decide (w i = a)).length := by
  classical
  apply Classical.byContradiction; intro no
  let good := C.filter fun i => decide (K.mem (w i))
  let exc := C.filter fun i => decide (¬ K.mem (w i))
  have hg : good.length ≤ G.order * D := by
    apply fiber_bound good (nd.filter _) w D
    intro a
    by_cases ha : K.mem a
    · have less : ¬ G.order ≤ (C.filter (fun i => decide (w i = a))).length := fun h => no ⟨a, ha, h⟩
      apply Nat.le_trans
        (List.Nodup.length_le_of_subset ((nd.filter _).filter _)
          (l₂ := C.filter (fun i => decide (w i = a))) ?_)
        (by omega)
      intro i hi
      obtain ⟨hi, he⟩ := List.mem_filter.mp hi
      exact List.mem_filter.mpr ⟨(List.mem_filter.mp hi).1, he⟩
    · have emp : (good.filter fun i => decide (w i = a)) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro i hi
        have him := of_decide_eq_true (List.mem_filter.mp hi).2
        simp only [decide_eq_true_eq]
        intro hwa
        exact ha (hwa ▸ him)
      simp [emp]
  have he : exc.length ≤ E.length := List.Nodup.length_le_of_subset (nd.filter _) (fun _ hi =>
    bad _ (of_decide_eq_true (List.mem_filter.mp hi).2))
  have cover : C.length ≤ (good ++ exc).length := nd.length_le_of_subset (by
    intro i hi; simp [good, exc, hi]; exact Classical.em _)
  simp only [List.length_append] at cover
  have bound := Nat.mul_le_mul_right D leD
  rw [Nat.pow_two] at size
  omega

private theorem normalize_weights {m : ℕ} {f : BoolOp m} (G : FinAbGroup) (K : G.Subgroup)
    (w : Fin m → G.E) (H : G.E → Bool) (rep : ∀ x, f x = H (sumWeights G w x))
    (D k : ℕ) (leD : G.order ≤ D) (E : List (Fin m)) (size : E.length ≤ D * (2 * k * D))
    (bad : ∀ i, ¬ K.mem (w i) → i ∈ E) :
    ∃ v : Fin m → G.E, (∀ x, f x = H (sumWeights G v x)) ∧
      ∀ i, ¬ K.mem (v i) → i ∈ E ∧ i ∈ smallClassList D k f := by
  classical
  have clean (l : List (Fin m)) : ∃ v : Fin m → G.E, (∀ x, f x = H (sumWeights G v x)) ∧
      ∀ i, ¬ K.mem (v i) → i ∈ E ∧ (i ∈ l → i ∈ smallClassList D k f) := by
    induction l with
    | nil => exact ⟨w, rep, fun i h => ⟨bad i h, by simp⟩⟩
    | cons j l ih =>
      obtain ⟨v, repr, prop⟩ := ih
      by_cases hj : j ∈ smallClassList D k f
      · exact ⟨v, repr, fun i h => ⟨(prop i h).1, by
          intro hi; rcases List.mem_cons.mp hi with rfl | h'
          · exact hj
          · exact (prop i h).2 h'⟩⟩
      · let C := interchangeClass f j
        have nd : C.Nodup := (List.nodup_finRange m).filter _
        have big : classCap D k < C.length := Nat.lt_of_not_ge (fun h => hj (mem_smallClassList.mpr h))
        obtain ⟨a, ha, freq⟩ := large_class_weight G K v E C nd (fun i h => (prop i h).1) leD
          (by unfold classCap at big; omega)
        have sym (i) (hi : i ∈ C) (u) (hu : u ∈ C) :=
          interchangeable_trans (interchangeable_symm (mem_interchangeClass.mp hi))
            (mem_interchangeClass.mp hu)
        refine ⟨fun i => if i ∈ C then a else v i,
          replace_weights_in_class (⟨G, v, H, repr⟩ : GroupRep f) C nd sym a freq, ?_⟩
        intro i h
        by_cases hi : i ∈ C
        · simp [hi, ha] at h
        · simp only [hi, ite_false] at h
          have ne : i ≠ j := fun e => hi (e ▸ mem_interchangeClass.mpr (interchangeable_refl f j))
          exact ⟨(prop i h).1, fun mem => (prop i h).2 ((List.mem_cons.mp mem).resolve_left ne)⟩
  obtain ⟨v, repr, prop⟩ := clean (List.finRange m)
  exact ⟨v, repr, fun i h => ⟨(prop i h).1, (prop i h).2 (List.mem_finRange _)⟩⟩

namespace FinAbGroup.Subgroup

noncomputable def index {G : FinAbGroup} (K : G.Subgroup) (a : G.E) (h : K.mem a) :
    Fin K.card :=
  ⟨K.elements.idxOf a, List.idxOf_lt_length_of_mem ((mem_elements K _).mpr h)⟩

noncomputable def value {G : FinAbGroup} (K : G.Subgroup) (i : Fin K.card) : G.E :=
  K.elements.get i

theorem value_mem {G : FinAbGroup} (K : G.Subgroup) (i : Fin K.card) :
    K.mem (K.value i) :=
  (mem_elements K _).mp (List.getElem_mem ..)

theorem value_index {G : FinAbGroup} (K : G.Subgroup) (a : G.E) (h : K.mem a) :
    K.value (K.index a h) = a :=
  List.getElem_idxOf ..

theorem value_inj {G : FinAbGroup} (K : G.Subgroup) {i j : Fin K.card}
    (h : K.value i = K.value j) : i = j :=
  Fin.ext ((nodup_elements K).eq_of_getElem_eq i.isLt j.isLt h)

noncomputable def asGroup {G : FinAbGroup} (K : G.Subgroup) : FinAbGroup where
  order := K.card
  pos := List.length_pos_of_mem ((mem_elements K _).mpr K.zero_mem)
  zero := K.index G.zero K.zero_mem
  add i j := K.index (G.add (K.value i) (K.value j)) (K.add_mem (K.value_mem i) (K.value_mem j))
  neg i := K.index (G.neg (K.value i)) (K.neg_mem (K.value_mem i))
  assoc _ _ _ := K.value_inj (by simp only [value_index, G.assoc])
  comm _ _ := K.value_inj (by simp only [value_index, G.comm])
  zero_add _ := K.value_inj (by simp only [value_index, G.zero_add])
  neg_add _ := K.value_inj (by simp only [value_index, G.neg_add])

theorem represents_of_mem {m : ℕ} {f : BoolOp m} (r : GroupRep f) (K : r.G.Subgroup)
    (mem : ∀ i, K.mem (r.w i)) : HasGroupRepLe K.card f := by
  let v := fun i => K.index (r.w i) (mem i)
  refine ⟨⟨K.asGroup, v, fun a => r.decode (K.value a), fun x => ?_⟩, Nat.le_refl _⟩
  rw [r.represents]; congr 1; symm
  unfold sumWeights
  generalize List.finRange m = l
  induction l with
  | nil => exact K.value_index _ K.zero_mem
  | cons i l ih =>
    simp only [FinAbGroup.sum_cons]
    change K.value (K.index _ (K.add_mem (K.value_mem _) (K.value_mem _))) = _
    rw [K.value_index, ih]
    congr 1
    cases x i with
    | false => exact K.value_index _ K.zero_mem
    | true => exact K.value_index _ (mem i)

end FinAbGroup.Subgroup

def OrderOccurs {m : ℕ} (f : BoolOp m) (n : ℕ) : Prop :=
  ∃ r : GroupRep f, r.G.order = n

noncomputable def minGroupOrder {m : ℕ} (f : BoolOp m) : ℕ := by
  classical exact if h : ∃ n, OrderOccurs f n then (FinAbGroup.least_witness h).choose else 0

private theorem minimum_spec {m : ℕ} {f : BoolOp m} (ex : ∃ n, OrderOccurs f n) :
    OrderOccurs f (minGroupOrder f) ∧ ∀ n, OrderOccurs f n → minGroupOrder f ≤ n := by
  classical simpa only [minGroupOrder, dite_eq_left ex] using (FinAbGroup.least_witness ex).choose_spec

theorem minGroupOrder_le {m : ℕ} {f : BoolOp m} (r : GroupRep f) :
    minGroupOrder f ≤ r.G.order :=
  (minimum_spec ⟨_, r, rfl⟩).2 _ ⟨r, rfl⟩

private theorem minimum_rep {m D : ℕ} {f : BoolOp m} (h : HasGroupRepLe D f) :
    ∃ r : GroupRep f, r.G.order = minGroupOrder f := by
  obtain ⟨r, _⟩ := h
  exact (minimum_spec ⟨_, r, rfl⟩).1

/-- A pinned operation cannot be represented by a trivial group of order 1, so `2 ≤ minGroupOrder f`. -/
theorem minGroupOrder_ge_two_of_pinned {m D : ℕ} {f : BoolOp m}
    (hpin : IsPinned f) (hb : HasGroupRepLe D f) : 2 ≤ minGroupOrder f := by
  obtain ⟨r, hr⟩ := minimum_rep hb
  have hpos : 0 < r.G.order := r.G.pos
  by_contra hlt
  have h1 : r.G.order = 1 := by omega
  have huniq : ∀ a b : r.G.E, a = b := fun a b => Fin.ext (by omega)
  have h0 := r.represents vZero
  have h1' := r.represents vOne
  rw [hpin.1] at h0
  rw [hpin.2] at h1'
  rw [huniq (sumWeights r.G r.w vZero) (sumWeights r.G r.w vOne)] at h0
  exact Bool.noConfusion (h0.trans h1'.symm)

/-- Core subgroup-halving descent for BOTH non-overlapping minor arrows and avoiding minors! -/
theorem minimum_descent {m : ℕ} {f : BoolOp m} (k D : ℕ)
    (missing : ∀ π : Fin m → Fin (2 * k + 1), ¬ IsBlockSym k (minor f π))
    (bounded : HasGroupRepLe D f) :
    (∀ {p : ℕ} (π : Fin m → Fin p),
      (∀ i ∈ smallClassList D k f, π i ∉ smallClassList D k (minor f π)) →
      2 * minGroupOrder (minor f π) ≤ minGroupOrder f) ∧
    (∀ {p : ℕ} (h : BoolOp p),
      IsSAvoidingMinor f (smallClassList D k f).toFinset h →
      HasGroupRepLe (minGroupOrder f / 2) h ∧ 2 * minGroupOrder h ≤ minGroupOrder f) := by
  classical
  obtain ⟨r, minimal⟩ := minimum_rep bounded
  have leD : r.G.order ≤ D := by
    obtain ⟨s, hs⟩ := bounded
    exact minimal ▸ Nat.le_trans (minGroupOrder_le s) hs
  let J := 2 * k * D
  let K := r.G.generatedSubgroup (frequent r J)
  have proper : ¬ K.mem (r.G.sum (List.finRange m) r.w) := fun h => by
    obtain ⟨π, hπ⟩ := block_minor_of_generated r k D leD h
    exact missing π hπ
  have half := FinAbGroup.Subgroup.card_double_le K ⟨_, proper⟩
  let E := (List.finRange m).filter fun i => decide (¬ K.mem (r.w i))
  have en (i) (hi : ¬ K.mem (r.w i)) : i ∈ E := List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hi⟩
  have size : E.length ≤ D * J := by
    apply Nat.le_trans (fiber_bound E ((List.nodup_finRange _).filter _) r.w J ?_)
      (Nat.mul_le_mul_right _ leD)
    intro a
    by_cases ha : a ∈ frequent r J
    · have ha' : K.mem a := r.G.generator_mem ha
      have emp : (E.filter fun i => decide (r.w i = a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        have hnot := of_decide_eq_true (List.mem_filter.mp hi).2
        simp only [decide_eq_true_eq]
        intro hwa; exact hnot (hwa ▸ ha')
      simp [emp]
    · have rare : ¬ J ≤ ((List.finRange m).filter fun i => decide (r.w i = a)).length := fun h =>
        ha (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true h⟩)
      exact Nat.le_trans (List.Nodup.length_le_of_subset (((List.nodup_finRange m).filter _).filter _)
        (fun i hi => List.mem_filter.mpr ⟨List.mem_finRange _, (List.mem_filter.mp hi).2⟩)) (by omega)
  obtain ⟨v, hv, out⟩ := normalize_weights r.G K r.w r.decode r.represents D k leD E size en
  constructor
  · intro p π misses
    let u := pushWeights r.G v π
    have repr (x) : minor f π x = r.decode (sumWeights r.G u x) :=
      (hv _).trans (congrArg r.decode (sumWeights_minor r.G v π x).symm)
    let source := E.filter fun i => decide (i ∈ smallClassList D k f)
    let target := source.map π
    have bad (j) (hj : ¬ K.mem (u j)) : j ∈ target := by
      apply Classical.byContradiction; intro no
      apply hj
      apply FinAbGroup.Subgroup.sum_mem
      intro i hi
      have eqn := of_decide_eq_true (List.mem_filter.mp hi).2
      apply Classical.byContradiction; intro ex
      have prop := out i ex
      exact no (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨prop.1, decide_eq_true prop.2⟩, eqn⟩)
    have sz : target.length ≤ D * J := by
      change (source.map π).length ≤ _
      rw [List.length_map]; exact Nat.le_trans (List.length_filter_le ..) size
    obtain ⟨u', h', out'⟩ := normalize_weights r.G K u r.decode repr D k leD target sz bad
    have mem (j) : K.mem (u' j) := by
      apply Classical.byContradiction; intro hj
      obtain ⟨ht, hs⟩ := out' j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      exact misses i (of_decide_eq_true (List.mem_filter.mp hi).2) hs
    obtain ⟨s, hs⟩ := FinAbGroup.Subgroup.represents_of_mem
      (⟨r.G, u', r.decode, h'⟩ : GroupRep (minor f π)) K mem
    change s.G.order ≤ K.card at hs
    have := minGroupOrder_le s
    omega
  · intro p h havoid
    rcases havoid with ⟨_, π, hSnone, heval⟩
    -- Evaluate with default bit `t = false`: every `none` coordinate contributes 0,
    -- and every `some j` coordinate lies outside `smallClassList`, so its weight lies in `K`!
    let u : Fin p → r.G.E := fun j =>
      r.G.sum ((List.finRange m).filter (fun i => decide (π i = some j))) v
    have hu_mem : ∀ j : Fin p, K.mem (u j) := by
      intro j
      apply FinAbGroup.Subgroup.sum_mem
      intro i hi
      have hpi : π i = some j := of_decide_eq_true (List.mem_filter.mp hi).2
      by_contra hnotK
      have hiS : i ∈ smallClassList D k f := (out i hnotK).2
      have hnone := hSnone i (List.mem_toFinset.mpr hiS)
      rw [hnone] at hpi
      cases hpi
    have hrepr : ∀ y : Cube p, h y = r.decode (sumWeights r.G u y) := by
      intro y
      rw [← heval y false, hv]
      congr 1
      unfold sumWeights
      have hcalc : r.G.sum (List.finRange p) (fun j => if y j then u j else r.G.zero) =
          r.G.sum (List.finRange p) (fun j => r.G.sum (List.finRange m)
            (fun i => if π i = some j then (if y j then v i else r.G.zero) else r.G.zero)) := by
        apply r.G.sum_congr
        intro j _
        simp only [u, r.G.sum_filter, decide_eq_true_eq]
        cases hy : y j
        · simp only [Bool.false_eq_true, ite_false]
          symm
          apply Eq.trans _ (r.G.sum_zero (List.finRange m))
          apply r.G.sum_congr
          intro i _; split_ifs <;> rfl
        · simp only [ite_true]
      rw [hcalc, r.G.sum_commute]
      apply r.G.sum_congr
      intro i _
      cases hpi : π i with
      | none =>
        simp only [hpi, Bool.false_eq_true, ite_false]
        symm
        apply Eq.trans _ (r.G.sum_zero (List.finRange p))
        apply r.G.sum_congr
        intro j _
        simp
      | some j0 =>
        simp only [hpi]
        have hpt := sum_point r.G j0 (if y j0 then v i else r.G.zero)
        rw [← hpt]
        apply r.G.sum_congr
        intro j _
        by_cases hj : j0 = j
        · subst hj; simp
        · simp [hj]
    obtain ⟨s, hs⟩ := FinAbGroup.Subgroup.represents_of_mem
      (⟨r.G, u, r.decode, hrepr⟩ : GroupRep h) K hu_mem
    change s.G.order ≤ K.card at hs
    have hle_min := minGroupOrder_le s
    exact ⟨⟨s, by omega⟩, by omega⟩

/-- **Bounded-group adjacent overlap**: for pinned operations missing width `k` with
`HasGroupRepLe D` and `D < 2 ^ (L + 1)`, bounded lists of size `≤ D * classCap D k`
give adjacent overlap on every chain of `L` arrows. -/
theorem group_rep_bounded_adjacent_overlap (ℱ : OpFamily) (D k L : ℕ)
    (hD : D < 2 ^ (L + 1))
    (hpin : ∀ n f, ℱ n f → IsPinned f)
    (hmiss : ∀ n f, ℱ n f → ∀ π : Fin n → Fin (2 * k + 1), ¬ IsBlockSym k (minor f π))
    (hrep : ∀ n f, ℱ n f → HasGroupRepLe D f) :
    HasBoundedAdjacentOverlap ℱ (D * classCap D k) L := by
  classical
  refine ⟨fun _ f => (smallClassList D k f).toFinset, ?_, ?_⟩
  · intro n f hf
    exact le_trans (List.toFinset_card_le _) (smallClassList_length_le (hrep n f hf))
  · intro ch
    by_contra hno
    let rank (t : Fin (L + 1)) : ℕ := minGroupOrder (ch.op t)
    have drop (t : Fin L) : 2 * rank t.succ ≤ rank t.castSucc := by
      unfold rank
      rw [← ch.minor_eq t]
      apply (minimum_descent k D (hmiss _ _ (ch.mem t.castSucc)) (hrep _ _ (ch.mem t.castSucc))).1
      intro i hi hj
      apply hno
      exact ⟨t, i, List.mem_toFinset.mpr hi, List.mem_toFinset.mpr (ch.minor_eq t ▸ hj)⟩
    have bound (t : ℕ) (ht : t ≤ L) : 2 ^ t * rank ⟨t, by omega⟩ ≤ rank 0 := by
      induction t with
      | zero => simp
      | succ t ih =>
        have h := Nat.mul_le_mul_left (2 ^ t) (drop ⟨t, by omega⟩)
        rw [Nat.pow_succ, Nat.mul_assoc]
        exact Nat.le_trans h (ih (Nat.le_of_succ_le ht))
    have hge2 : 2 ≤ rank (Fin.last L) :=
      minGroupOrder_ge_two_of_pinned (hpin _ _ (ch.mem (Fin.last L))) (hrep _ _ (ch.mem (Fin.last L)))
    obtain ⟨s, hs⟩ := hrep _ _ (ch.mem 0)
    have hstart : rank 0 ≤ D := Nat.le_trans (minGroupOrder_le s) hs
    have hend : 2 ^ L * 2 ≤ rank 0 :=
      Nat.le_trans (Nat.mul_le_mul_left (2 ^ L) hge2) (bound L (Nat.le_refl L))
    have hpow : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
    omega

/-- Every `S`-avoiding minor `h` of `f` is a literal minor `minor f σ` of `f`. -/
theorem isSAvoidingMinor_isMinor {n p : ℕ} {f : BoolOp n} {S : Finset (Fin n)} {h : BoolOp p}
    (hav : IsSAvoidingMinor f S h) : ∃ σ : Fin n → Fin p, minor f σ = h := by
  rcases hav with ⟨hp, π, _, heval⟩
  let d0 : Fin p := ⟨0, by omega⟩
  let σ : Fin n → Fin p := fun i => match π i with | some j => j | none => d0
  refine ⟨σ, ?_⟩
  funext y
  change f (fun i => y (σ i)) = h y
  have harg : (fun i => y (σ i)) = (fun i => match π i with | some j => y j | none => y d0) := by
    funext i; dsimp [σ]; cases π i <;> rfl
  rw [harg]
  exact heval y (y d0)

/-- **Bounded-group avoiding-minor hierarchy**: if every minor of `f` is pinned and misses
width `k`, and `minGroupOrder f < 2 ^ (L + 1)` with `HasGroupRepLe D f`, then
`InAvoidLevel (D * classCap D k) L f`. -/
theorem group_rep_inAvoidLevel (D k : ℕ) :
    ∀ (L : ℕ), 1 ≤ L →
      ∀ {n : ℕ} (f : BoolOp n),
        HasGroupRepLe D f →
        minGroupOrder f < 2 ^ (L + 1) →
        (∀ (p : ℕ) (σ : Fin n → Fin p), 1 ≤ p →
          IsPinned (minor f σ) ∧ ∀ τ : Fin p → Fin (2 * k + 1), ¬ IsBlockSym k (minor (minor f σ) τ)) →
        InAvoidLevel (D * classCap D k) L f
  | 0, hL, _, _, _, _, _ => by omega
  | 1, _, n, f, hrep, hord, hall => by
    refine ⟨(smallClassList D k f).toFinset,
      le_trans (List.toFinset_card_le _) (smallClassList_length_le hrep), ?_⟩
    intro p h hav
    have hf_miss : ∀ τ : Fin n → Fin (2 * k + 1), ¬ IsBlockSym k (minor f τ) := by
      intro τ hsym
      by_cases hn : 1 ≤ n
      · exact (hall n id hn).2 τ hsym
      · have hn0 : n = 0 := by omega
        subst hn0
        obtain ⟨σ', rfl⟩ := isSAvoidingMinor_isMinor hav
        have hconst : minor f σ' vZero = minor f σ' vOne := by
          change f (fun i => vZero (σ' i)) = f (fun i => vOne (σ' i))
          congr 1; funext i; exact Fin.elim0 i
        have hpin_h : IsPinned (minor f σ') := (hall p σ' hav.1).1
        rw [hpin_h.1, hpin_h.2] at hconst
        exact Bool.noConfusion hconst
    obtain ⟨hhrep, hdrop⟩ := (minimum_descent k D hf_miss hrep).2 h hav
    obtain ⟨σ, rfl⟩ := isSAvoidingMinor_isMinor hav
    have hpin_h : IsPinned (minor f σ) := (hall p σ hav.1).1
    have hge2 : 2 ≤ minGroupOrder (minor f σ) := minGroupOrder_ge_two_of_pinned hpin_h hhrep
    omega
  | L + 2, _, n, f, hrep, hord, hall => by
    refine ⟨(smallClassList D k f).toFinset,
      le_trans (List.toFinset_card_le _) (smallClassList_length_le hrep), ?_⟩
    intro p h hav
    have hf_miss : ∀ τ : Fin n → Fin (2 * k + 1), ¬ IsBlockSym k (minor f τ) := by
      by_cases hn : 1 ≤ n
      · exact (hall n id hn).2
      · intro τ _
        have hn0 : n = 0 := by omega
        subst hn0
        obtain ⟨σ', rfl⟩ := isSAvoidingMinor_isMinor hav
        have hconst : minor f σ' vZero = minor f σ' vOne := by
          change f (fun i => vZero (σ' i)) = f (fun i => vOne (σ' i))
          congr 1; funext i; exact Fin.elim0 i
        have hpin_h := (hall p σ' hav.1).1
        rw [hpin_h.1, hpin_h.2] at hconst
        exact Bool.noConfusion hconst
    obtain ⟨hhrep_half, hdrop⟩ := (minimum_descent k D hf_miss hrep).2 h hav
    obtain ⟨r0, hr0⟩ := hrep
    have hmin_le_D : minGroupOrder f ≤ D := le_trans (minGroupOrder_le r0) hr0
    have hhrep_D : HasGroupRepLe D h := by
      obtain ⟨s, hs⟩ := hhrep_half
      exact ⟨s, by omega⟩
    have hh_ord : minGroupOrder h < 2 ^ (L + 2) := by
      have hpow : 2 ^ (L + 3) = 2 * 2 ^ (L + 2) := by rw [Nat.pow_succ]; ring
      omega
    obtain ⟨σ, rfl⟩ := isSAvoidingMinor_isMinor hav
    refine group_rep_inAvoidLevel D k (L + 1) (by omega) (minor f σ) hhrep_D hh_ord ?_
    intro q ρ hq
    rw [minor_comp]
    exact hall q (ρ ∘ σ) hq

end PCSP45.Examples.GroupDescent

