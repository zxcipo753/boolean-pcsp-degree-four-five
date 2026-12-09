module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

open scoped BigOperators

namespace PCSP45.Quartic

noncomputable section

abbrev SubsetOfCard (m t : ℕ) : Type := {I : Finset (Fin m) // I.card = t}

def transversalSet {m t : ℕ} (π : Fin t × Bool → Fin m) (ε : Fin t → Bool) :
    Finset (Fin m) :=
  Finset.univ.image fun r => π (r, ε r)

private theorem choice_injective {m t : ℕ} {π : Fin t × Bool → Fin m}
    (hπ : Function.Injective π) (ε : Fin t → Bool) :
    Function.Injective (fun r => π (r, ε r)) :=
  fun _ _ h => congrArg Prod.fst (hπ h)

theorem card_transversalSet {m t : ℕ} (π : Fin t × Bool → Fin m)
    (hπ : Function.Injective π) (ε : Fin t → Bool) :
    (transversalSet π ε).card = t := by
  rw [transversalSet, Finset.card_image_of_injective _ (choice_injective hπ ε)]
  simp

def transversal {m t : ℕ} (π : Fin t × Bool → Fin m) (hπ : Function.Injective π)
    (ε : Fin t → Bool) : SubsetOfCard m t :=
  ⟨transversalSet π ε, card_transversalSet π hπ ε⟩

def AnnihilatesTransversals {m t : ℕ} (f : SubsetOfCard m t → ZMod 2) : Prop :=
  ∀ (π : Fin t × Bool → Fin m) (hπ : Function.Injective π),
    (∑ ε : Fin t → Bool, f (transversal π hπ ε)) = 0

def incInd {m t : ℕ} (J : Finset (Fin m)) (I : SubsetOfCard m t) : ZMod 2 :=
  if J ⊆ I.val then 1 else 0

def lowIncSubmodule (m t : ℕ) : Submodule (ZMod 2) (SubsetOfCard m t → ZMod 2) :=
  Submodule.span (ZMod 2) {v | ∃ J : Finset (Fin m), J.card < t ∧ v = incInd J}

def transversalVec {m t : ℕ} (π : Fin t × Bool → Fin m) (hπ : Function.Injective π)
    (I : SubsetOfCard m t) : ZMod 2 :=
  ∑ ε : Fin t → Bool, if transversal π hπ ε = I then 1 else 0

def transversalSubmodule (m t : ℕ) : Submodule (ZMod 2) (SubsetOfCard m t → ZMod 2) :=
  Submodule.span (ZMod 2) {v | ∃ (π : Fin t × Bool → Fin m) (hπ : Function.Injective π),
    v = transversalVec π hπ}

theorem sum_mul_transversalVec {m t : ℕ} (f : SubsetOfCard m t → ZMod 2)
    (π : Fin t × Bool → Fin m) (hπ : Function.Injective π) :
    ∑ I, f I * transversalVec π hπ I = ∑ ε, f (transversal π hπ ε) := by
  classical
  simp only [transversalVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

/-! ### First crossings of the prefix counts -/

def prefixOnes {m : ℕ} (J : Finset (Fin m)) (k : ℕ) : ℕ :=
  (J.filter fun x => x.val < k).card

def prefixZeros {m : ℕ} (J : Finset (Fin m)) (k : ℕ) : ℕ := k - prefixOnes J k

def IsStandard {m : ℕ} (J : Finset (Fin m)) : Prop :=
  ∀ k : ℕ, k ≤ m → 2 * prefixOnes J k ≤ k

instance {m : ℕ} : DecidablePred (@IsStandard m) := fun J =>
  decidable_of_iff (∀ i : Fin (m + 1), 2 * prefixOnes J i.val ≤ i.val)
    ⟨fun h k hk => h ⟨k, by omega⟩, fun h i => h i.val (by omega)⟩

private theorem prefix_step {m k : ℕ} (J : Finset (Fin m)) (hk : k < m) :
    prefixOnes J (k + 1) =
      prefixOnes J k + if (⟨k, hk⟩ : Fin m) ∈ J then 1 else 0 := by
  let a : Fin m := ⟨k, hk⟩
  by_cases ha : a ∈ J
  · have he : (J.filter fun x => x.val < k + 1) =
        insert a (J.filter fun x => x.val < k) := by
      ext x
      by_cases hx : x = a
      · subst x
        simp [ha, a]
      · have hv : x.val ≠ k := fun h => hx (Fin.ext h)
        simp only [Finset.mem_filter, Finset.mem_insert, hx, false_or]
        exact and_congr_right fun _ => by omega
    have hn : a ∉ J.filter (fun x => x.val < k) := by simp [a]
    have ha' : (⟨k, hk⟩ : Fin m) ∈ J := ha
    simp only [prefixOnes, he, Finset.card_insert_of_notMem hn, ha', ↓reduceIte]
  · have he : (J.filter fun x => x.val < k + 1) = J.filter (fun x => x.val < k) := by
      ext x
      simp only [Finset.mem_filter]
      by_cases hx : x = a
      · subst x
        simp [ha]
      · have hv : x.val ≠ k := fun h => hx (Fin.ext h)
        exact and_congr_right fun _ => by omega
    have ha' : (⟨k, hk⟩ : Fin m) ∉ J := ha
    simp only [prefixOnes, he, ha', ↓reduceIte, Nat.add_zero]

private theorem prefix_full {m : ℕ} (J : Finset (Fin m)) : prefixOnes J m = J.card := by
  unfold prefixOnes
  rw [Finset.filter_true_of_mem (fun (x : Fin m) _ => x.isLt)]

private theorem prefix_partition {m k : ℕ} (J : Finset (Fin m)) (hk : k ≤ m) :
    prefixOnes J k + prefixOnes Jᶜ k = k := by
  induction k with
  | zero => simp [prefixOnes]
  | succ k ih =>
    have hkm : k < m := by omega
    have h := ih hkm.le
    rw [prefix_step J hkm, prefix_step Jᶜ hkm]
    by_cases ha : (⟨k, hkm⟩ : Fin m) ∈ J <;> simp [ha] <;> omega

theorem prefixZeros_eq_compl {m k : ℕ} (J : Finset (Fin m)) (hk : k ≤ m) :
    prefixZeros J k = prefixOnes Jᶜ k := by
  have := prefix_partition J hk
  unfold prefixZeros
  omega

theorem not_isStandard_iff {m : ℕ} (J : Finset (Fin m)) :
    ¬ IsStandard J ↔ ∃ k ≤ m, prefixZeros J k < prefixOnes J k := by
  simp only [IsStandard, not_forall, not_le, exists_prop]
  apply exists_congr
  intro k
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, by unfold prefixZeros; omega⟩
  · rintro ⟨hk, h⟩
    unfold prefixZeros at h
    exact ⟨hk, by omega⟩

def flipPrefix {m : ℕ} (k : ℕ) (J : Finset (Fin m)) : Finset (Fin m) :=
  (J.filter fun x => k ≤ x.val) ∪ (Jᶜ.filter fun x => x.val < k)

private theorem mem_flip {m k : ℕ} (J : Finset (Fin m)) (x : Fin m) :
    x ∈ flipPrefix k J ↔ (if x.val < k then x ∉ J else x ∈ J) := by
  by_cases h : x.val < k
  · simp [flipPrefix, h, not_le_of_gt h]
  · simp [flipPrefix, h, le_of_not_gt h]

private theorem flip_twice {m : ℕ} (k : ℕ) (J : Finset (Fin m)) :
    flipPrefix k (flipPrefix k J) = J := by
  ext x
  by_cases h : x.val < k <;> simp [mem_flip, h]

private theorem prefix_flip {m k l : ℕ} (J : Finset (Fin m)) (hl : l ≤ k) :
    prefixOnes (flipPrefix k J) l = prefixOnes Jᶜ l := by
  unfold prefixOnes
  apply congrArg Finset.card
  ext x
  by_cases h : x.val < l
  · simp [h, mem_flip, lt_of_lt_of_le h hl]
  · simp [h]

private theorem prefix_compl_flip {m k l : ℕ} (J : Finset (Fin m)) (hl : l ≤ k) :
    prefixOnes (flipPrefix k J)ᶜ l = prefixOnes J l := by
  unfold prefixOnes
  apply congrArg Finset.card
  ext x
  by_cases h : x.val < l
  · simp [h, mem_flip, lt_of_lt_of_le h hl]
  · simp [h]

private theorem flip_balance {m : ℕ} (k : ℕ) (J : Finset (Fin m)) :
    (flipPrefix k J).card + prefixOnes J k = J.card + prefixOnes Jᶜ k := by
  have hd : Disjoint (J.filter fun x => k ≤ x.val) (Jᶜ.filter fun x => x.val < k) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact (Finset.mem_filter.mp hy).2.not_ge (Finset.mem_filter.mp hx).2
  have h := Finset.card_filter_add_card_filter_not (s := J) (fun x => x.val < k)
  simp only [not_lt] at h
  rw [flipPrefix, Finset.card_union_of_disjoint hd]
  unfold prefixOnes
  omega

private def Critical {m : ℕ} (J : Finset (Fin m)) (k : ℕ) : Prop :=
  k ≤ m ∧ k < 2 * prefixOnes J k ∧ ∀ l < k, 2 * prefixOnes J l ≤ l

private noncomputable def crossing {m : ℕ} (J : Finset (Fin m)) : ℕ := by
  classical
  exact if h : ∃ k, k ≤ m ∧ k < 2 * prefixOnes J k then Nat.find h else 0

private theorem crossing_spec {m : ℕ} {J : Finset (Fin m)} (h : ¬ IsStandard J) :
    Critical J (crossing J) := by
  classical
  have hex : ∃ k, k ≤ m ∧ k < 2 * prefixOnes J k := by
    simpa only [IsStandard, not_forall, exists_prop, not_le] using h
  rw [crossing, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hm, hu⟩ := Nat.find_spec hex
  refine ⟨hm, hu, fun l hl => le_of_not_gt fun hh => ?_⟩
  exact Nat.find_min hex hl ⟨hl.le.trans hm, hh⟩

private theorem Critical.nonstandard {m k : ℕ} {J : Finset (Fin m)} (h : Critical J k) :
    ¬ IsStandard J := fun hs => h.2.1.not_ge (hs k h.1)

private theorem Critical.index_eq {m k : ℕ} {J : Finset (Fin m)} (h : Critical J k) :
    crossing J = k := by
  have h' := crossing_spec h.nonstandard
  rcases lt_trichotomy (crossing J) k with hl | he | hg
  · exact False.elim (h'.2.1.not_ge (h.2.2 _ hl))
  · exact he
  · exact False.elim (h.2.1.not_ge (h'.2.2 _ hg))

private theorem Critical.step {m k : ℕ} {J : Finset (Fin m)} (h : Critical J (k + 1)) :
    prefixOnes J k = prefixZeros J k ∧ (⟨k, h.1⟩ : Fin m) ∈ J ∧
      2 * prefixOnes J (k + 1) = (k + 1) + 1 := by
  have hb := h.2.2 k (Nat.lt_succ_self k)
  have hu := h.2.1
  have hs := prefix_step J h.1
  by_cases ha : (⟨k, h.1⟩ : Fin m) ∈ J
  · simp only [ha, ↓reduceIte] at hs
    exact ⟨by unfold prefixZeros; omega, ha, by omega⟩
  · simp only [ha, ↓reduceIte] at hs
    omega

private theorem Critical.unit_step {m k : ℕ} {J : Finset (Fin m)} (h : Critical J k) :
    2 * prefixOnes J k = k + 1 := by
  cases k with
  | zero =>
    have hu := h.2.1
    simp [prefixOnes] at hu
  | succ k => exact h.step.2.2

private theorem Critical.flip_card {m k : ℕ} {J : Finset (Fin m)} (h : Critical J k) :
    (flipPrefix k J).card + 1 = J.card := by
  have := h.unit_step
  have := prefix_partition J h.1
  have := flip_balance k J
  omega

private theorem Critical.flip_compl {m k : ℕ} {J : Finset (Fin m)} (h : Critical J k) :
    Critical (flipPrefix k J)ᶜ k := by
  refine ⟨h.1, ?_, fun l hl => ?_⟩
  · rw [prefix_compl_flip J le_rfl]
    exact h.2.1
  · rw [prefix_compl_flip J hl.le]
    exact h.2.2 l hl

private theorem critical_flip_of_compl {m k : ℕ} {J : Finset (Fin m)}
    (h : Critical Jᶜ k) : Critical (flipPrefix k J) k := by
  refine ⟨h.1, ?_, fun l hl => ?_⟩
  · rw [prefix_flip J le_rfl]
    exact h.2.1
  · rw [prefix_flip J hl.le]
    exact h.2.2 l hl

private theorem compl_nonstandard {m p : ℕ} (hm : 2 * (p + 1) ≤ m)
    (J : SubsetOfCard m p) : ¬ IsStandard J.valᶜ := by
  intro hs
  have h := hs m le_rfl
  rw [prefix_full, Finset.card_compl, Fintype.card_fin, J.property] at h
  omega

private noncomputable def reflectionEquiv {m p : ℕ} (hm : 2 * (p + 1) ≤ m) :
    {J : Finset (Fin m) // J.card = p + 1 ∧ ¬ IsStandard J} ≃ SubsetOfCard m p where
  toFun J := ⟨flipPrefix (crossing J.val) J.val, by
    have h := (crossing_spec J.property.2).flip_card
    rw [J.property.1] at h
    omega⟩
  invFun J := ⟨flipPrefix (crossing J.valᶜ) J.val, by
    have h := critical_flip_of_compl (crossing_spec (compl_nonstandard hm J))
    have hc := h.flip_card
    rw [flip_twice, J.property] at hc
    exact ⟨hc.symm, h.nonstandard⟩⟩
  left_inv J := by
    apply Subtype.ext
    change flipPrefix (crossing (flipPrefix (crossing J.val) J.val)ᶜ)
      (flipPrefix (crossing J.val) J.val) = J.val
    rw [(crossing_spec J.property.2).flip_compl.index_eq, flip_twice]
  right_inv J := by
    apply Subtype.ext
    change flipPrefix (crossing (flipPrefix (crossing J.valᶜ) J.val))
      (flipPrefix (crossing J.valᶜ) J.val) = J.val
    rw [(critical_flip_of_compl (crossing_spec (compl_nonstandard hm J))).index_eq, flip_twice]

private def layer (m p : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun J => J.card = p

private theorem layer_card (m p : ℕ) : (layer m p).card = m.choose p := by
  have h := Fintype.card_of_subtype (p := fun J : Finset (Fin m) => J.card = p)
    (layer m p) (by simp [layer])
  simpa using h.symm

private theorem standard_layer_split {m p : ℕ} (hm : 2 * (p + 1) ≤ m) :
    ((layer m (p + 1)).filter IsStandard).card + m.choose p = m.choose (p + 1) := by
  classical
  have hb := Fintype.card_of_subtype
    (p := fun J : Finset (Fin m) => J.card = p + 1 ∧ ¬ IsStandard J)
    ((layer m (p + 1)).filter fun J => ¬ IsStandard J) (by simp [layer])
  have he := Fintype.card_congr (reflectionEquiv hm)
  rw [hb] at he
  change _ = Fintype.card {J : Finset (Fin m) // J.card = p} at he
  rw [Fintype.card_finset_len, Fintype.card_fin] at he
  rw [← he, Finset.card_filter_add_card_filter_not, layer_card]

theorem card_standard_succ {m p : ℕ} (hm : 2 * (p + 1) ≤ m) :
    (Finset.univ.filter (fun J : Finset (Fin m) => J.card = p + 1 ∧ IsStandard J)).card =
      m.choose (p + 1) - m.choose p := by
  have h := standard_layer_split hm
  simp only [layer, Finset.filter_filter] at h
  omega

private def standardUpTo (m t : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun J => J.card ≤ t ∧ IsStandard J

theorem card_standardUpTo {m t : ℕ} (hm : 2 * t ≤ m) :
    (Finset.univ.filter (fun J : Finset (Fin m) => J.card ≤ t ∧ IsStandard J)).card =
      m.choose t := by
  change (standardUpTo m t).card = _
  induction t with
  | zero =>
    have he : standardUpTo m 0 = {∅} := by
      ext J
      simp only [standardUpTo, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.le_zero, Finset.card_eq_zero, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro rfl
        exact ⟨rfl, by simp [IsStandard, prefixOnes]⟩
    simp [he]
  | succ p ih =>
    have he : standardUpTo m (p + 1) =
        standardUpTo m p ∪ (layer m (p + 1)).filter IsStandard := by
      ext J
      simp only [standardUpTo, layer, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases hs : IsStandard J
      · simp [hs]; omega
      · simp [hs]
    have hd : Disjoint (standardUpTo m p) ((layer m (p + 1)).filter IsStandard) := by
      refine Finset.disjoint_left.mpr fun J h₁ h₂ => ?_
      have ha : J.card ≤ p := (Finset.mem_filter.mp h₁).2.1
      have hb : J.card = p + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
      omega
    rw [he, Finset.card_union_of_disjoint hd, ih (by omega), Nat.add_comm]
    exact standard_layer_split hm

/-! ### Cubes with fixed coordinates on a uniform layer -/

private structure Cube (m p t : ℕ) where
  pair : Fin p × Bool → Fin m
  inj : Function.Injective pair
  fixed : Finset (Fin m)
  avoids : ∀ r b, pair (r, b) ∉ fixed
  size : p + fixed.card = t

namespace Cube

private def point {m p t : ℕ} (D : Cube m p t) (ε : Fin p → Bool) : SubsetOfCard m t :=
  ⟨transversalSet D.pair ε ∪ D.fixed, by
    have hd : Disjoint (transversalSet D.pair ε) D.fixed := by
      refine Finset.disjoint_left.mpr fun x hx => ?_
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact D.avoids r (ε r)
    rw [Finset.card_union_of_disjoint hd, card_transversalSet D.pair D.inj, D.size]⟩

private def test {m p t : ℕ} (D : Cube m p t) :
    (SubsetOfCard m t → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun f := ∑ ε, f (D.point ε)
  map_add' f g := by
    change (∑ ε, (f (D.point ε) + g (D.point ε))) =
      (∑ ε, f (D.point ε)) + ∑ ε, g (D.point ε)
    exact Finset.sum_add_distrib
  map_smul' a f := by
    change (∑ ε, a * f (D.point ε)) = a * ∑ ε, f (D.point ε)
    rw [Finset.mul_sum]

private theorem mem_pair_point {m p t : ℕ} (D : Cube m p t) (r : Fin p)
    (b : Bool) (ε : Fin p → Bool) : D.pair (r, b) ∈ (D.point ε).val ↔ b = ε r := by
  change D.pair (r, b) ∈ transversalSet D.pair ε ∪ D.fixed ↔ _
  rw [Finset.mem_union, or_iff_left (D.avoids r b)]
  constructor
  · intro h
    obtain ⟨s, _, he⟩ := Finset.mem_image.mp h
    have hsr : s = r := congrArg Prod.fst (D.inj he)
    subst s
    exact (congrArg Prod.snd (D.inj he)).symm
  · rintro rfl
    exact Finset.mem_image_of_mem _ (Finset.mem_univ r)

private theorem test_transversal {m p t : ℕ} (D : Cube m p t) (δ : Fin p → Bool) :
    D.test (incInd (transversalSet D.pair δ)) = 1 := by
  have he (ε : Fin p → Bool) :
      transversalSet D.pair δ ⊆ (D.point ε).val ↔ δ = ε := by
    constructor
    · intro h
      exact funext fun r => (D.mem_pair_point r (δ r) ε).mp
        (h (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
    · rintro rfl
      exact Finset.subset_union_left
  change (∑ ε, if transversalSet D.pair δ ⊆ (D.point ε).val then (1 : ZMod 2) else 0) = 1
  simp [he]

private theorem test_missing {m p t : ℕ} (D : Cube m p t) (K : Finset (Fin m))
    (r : Fin p) (hr : ∀ b, D.pair (r, b) ∉ K) : D.test (incInd K) = 0 := by
  let flip (ε : Fin p → Bool) := Function.update ε r (!(ε r))
  have invol (ε : Fin p → Bool) : flip (flip ε) = ε := by
    funext i
    by_cases h : i = r
    · subst i
      simp [flip]
    · simp [flip, Function.update_of_ne h]
  have transport (ε : Fin p → Bool) (h : K ⊆ (D.point ε).val) :
      K ⊆ (D.point (flip ε)).val := by
    intro x hx
    rcases Finset.mem_union.mp (h hx) with hpair | hfixed
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hpair
      have hs : s ≠ r := by
        intro he
        subst s
        exact hr _ hx
      apply (D.mem_pair_point s (ε s) _).2
      simp [flip, Function.update_of_ne hs]
    · exact Finset.mem_union_right _ hfixed
  have hi (ε : Fin p → Bool) : K ⊆ (D.point ε).val ↔ K ⊆ (D.point (flip ε)).val :=
    ⟨transport ε, fun h => invol ε ▸ transport (flip ε) h⟩
  change (∑ ε, incInd K (D.point ε)) = 0
  apply Finset.sum_ninvolution flip
  · intro ε
    have he : incInd K (D.point (flip ε)) = incInd K (D.point ε) := by
      simp only [incInd, ← hi ε]
    rw [he]
    exact ZModModule.add_self _
  · intro ε _ h
    have he := congrFun h r
    change Function.update ε r (!(ε r)) r = ε r at he
    rw [Function.update_self] at he
    have hbad (b : Bool) : (!b) ≠ b := by cases b <;> decide
    exact hbad _ he
  · exact fun _ => Finset.mem_univ _
  · exact invol

private theorem transversal_of_test_ne {m p t : ℕ} (D : Cube m p t)
    (K : Finset (Fin m)) (hk : K.card ≤ p) (hn : D.test (incInd K) ≠ 0) :
    ∃ ε, K = transversalSet D.pair ε := by
  classical
  have hh (r : Fin p) : ∃ b, D.pair (r, b) ∈ K := by
    by_contra! hm
    exact hn (D.test_missing K r hm)
  choose ε hε using hh
  refine ⟨ε, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    exact hε r
  · rwa [card_transversalSet D.pair D.inj]

private theorem test_full {m p t : ℕ} (D : Cube m p t) (hp : p = t)
    {f : SubsetOfCard m t → ZMod 2} (hf : AnnihilatesTransversals f) :
    D.test f = 0 := by
  subst p
  have hsize := D.size
  have he : D.fixed = ∅ := Finset.card_eq_zero.mp (by omega)
  have hpoint (ε : Fin t → Bool) : D.point ε = transversal D.pair D.inj ε := by
    apply Subtype.ext
    change transversalSet D.pair ε ∪ D.fixed = transversalSet D.pair ε
    rw [he, Finset.union_empty]
  change (∑ ε, f (D.point ε)) = 0
  simpa only [hpoint] using hf D.pair D.inj

private def full {m t : ℕ} (π : Fin t × Bool → Fin m) (hπ : Function.Injective π) :
    Cube m t t := ⟨π, hπ, ∅, by simp, by simp⟩

private theorem full_point {m t : ℕ} (π : Fin t × Bool → Fin m)
    (hπ : Function.Injective π) (ε : Fin t → Bool) :
    (full π hπ).point ε = transversal π hπ ε := by
  apply Subtype.ext
  exact Finset.union_empty _

end Cube

/-! ### Matching the sorted elements to smaller elements of the complement -/

private theorem prefix_at_rank {m n : ℕ} (J : Finset (Fin m)) (hn : J.card = n)
    (r : Fin n) : prefixOnes J (J.orderEmbOfFin hn r).val = r.val := by
  let e := J.orderEmbOfFin hn
  have he : (J.filter fun x => x.val < (e r).val) = (Finset.Iio r).image e := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxJ, hxr⟩ := Finset.mem_filter.mp hx
      let s := (J.orderIsoOfFin hn).symm ⟨x, hxJ⟩
      have hs : e s = x :=
        congrArg Subtype.val ((J.orderIsoOfFin hn).apply_symm_apply ⟨x, hxJ⟩)
      refine Finset.mem_image.mpr ⟨s, Finset.mem_Iio.mpr (e.lt_iff_lt.mp ?_), hs⟩
      rw [hs]
      exact hxr
    · intro hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨J.orderEmbOfFin_mem hn s,
        e.strictMono (Finset.mem_Iio.mp hs)⟩
  change (J.filter fun x => x.val < (e r).val).card = r.val
  rw [he, Finset.card_image_of_injective _ e.injective, Fin.card_Iio]

private theorem matched_lt {m : ℕ} (J : Finset (Fin m)) (hJ : IsStandard J)
    (r : Fin J.card) (s : Fin Jᶜ.card) (hs : s.val = r.val) :
    Jᶜ.orderEmbOfFin rfl s < J.orderEmbOfFin rfl r := by
  let a := J.orderEmbOfFin rfl r
  let b := Jᶜ.orderEmbOfFin rfl s
  have ha : a ∈ J := J.orderEmbOfFin_mem rfl r
  have hb : b ∉ J := Finset.mem_compl.mp (Jᶜ.orderEmbOfFin_mem rfl s)
  change b < a
  by_contra! h
  have hab : a < b := lt_of_le_of_ne h (fun he => hb (he ▸ ha))
  have hmon : prefixOnes Jᶜ (a.val + 1) ≤ prefixOnes Jᶜ b.val := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxJ, hxa⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxJ, lt_of_lt_of_le hxa (show a.val + 1 ≤ b.val from hab)⟩
  have hia : prefixOnes J a.val = r.val := prefix_at_rank J rfl r
  have hib : prefixOnes Jᶜ b.val = s.val := prefix_at_rank Jᶜ rfl s
  have hstep := prefix_step J a.isLt
  simp only [ha, ↓reduceIte, hia] at hstep
  have hpart := prefix_partition J (show a.val + 1 ≤ m from a.isLt)
  have hstd := hJ (a.val + 1) a.isLt
  omega

private theorem standard_cube {m t : ℕ} (J : Finset (Fin m)) (hJ : IsStandard J)
    (hp : J.card ≤ t) (hm : 2 * t ≤ m) :
    ∃ D : Cube m J.card t, transversalSet D.pair (fun _ => true) = J ∧
      ∀ r, D.pair (r, false) < D.pair (r, true) := by
  have hlen : Jᶜ.card = m - J.card := by simp [Finset.card_compl]
  let lo (r : Fin J.card) : Fin Jᶜ.card := ⟨r.val, by have := r.isLt; omega⟩
  let rest (q : Fin (t - J.card)) : Fin Jᶜ.card := ⟨J.card + q.val, by have := q.isLt; omega⟩
  let a := J.orderEmbOfFin rfl
  let b := Jᶜ.orderEmbOfFin rfl
  let π : Fin J.card × Bool → Fin m := fun z => if z.2 then a z.1 else b (lo z.1)
  have ha (r : Fin J.card) : a r ∈ J := J.orderEmbOfFin_mem rfl r
  have hb (s : Fin Jᶜ.card) : b s ∉ J := Finset.mem_compl.mp (Jᶜ.orderEmbOfFin_mem rfl s)
  have hlo : Function.Injective lo := fun _ _ h => Fin.ext (by simpa [lo] using congrArg Fin.val h)
  have hinj : Function.Injective π := by
    rintro ⟨r, d⟩ ⟨s, e⟩ h
    cases d <;> cases e
    · exact congrArg (fun i => (i, false)) (hlo (b.injective h))
    · change b (lo r) = a s at h
      exact False.elim (hb _ (h.symm ▸ ha s))
    · change a r = b (lo s) at h
      exact False.elim (hb _ (h ▸ ha r))
    · exact congrArg (fun i => (i, true)) (a.injective h)
  let F := Finset.univ.image fun q => b (rest q)
  have hrest : Function.Injective (fun q => b (rest q)) := by
    intro q q' h
    have hv : J.card + q.val = J.card + q'.val := congrArg Fin.val (b.injective h)
    exact Fin.ext (by omega)
  have hF : F.card = t - J.card := by
    rw [Finset.card_image_of_injective _ hrest]
    simp
  have avoid (r : Fin J.card) (d : Bool) : π (r, d) ∉ F := by
    intro h
    obtain ⟨q, _, he⟩ := Finset.mem_image.mp h
    cases d with
    | false =>
      have hv : J.card + q.val = r.val := congrArg Fin.val (b.injective he)
      have := r.isLt
      omega
    | true =>
      change b (rest q) = a r at he
      exact hb _ (he.symm ▸ ha r)
  let D : Cube m J.card t := ⟨π, hinj, F, avoid, by omega⟩
  refine ⟨D, ?_, fun r => matched_lt J hJ r (lo r) rfl⟩
  change Finset.univ.image (fun r => a r) = J
  exact J.image_orderEmbOfFin_univ rfl

private def sumVal {m : ℕ} (K : Finset (Fin m)) := ∑ x ∈ K, x.val

private theorem sumVal_transversal {m p : ℕ} {π : Fin p × Bool → Fin m}
    (hπ : Function.Injective π) (ε : Fin p → Bool) :
    sumVal (transversalSet π ε) = ∑ r, (π (r, ε r)).val := by
  unfold sumVal transversalSet
  exact Finset.sum_image (choice_injective hπ ε).injOn

private theorem sumVal_lt {m p : ℕ} {π : Fin p × Bool → Fin m} (hπ : Function.Injective π)
    (hl : ∀ r, π (r, false) < π (r, true)) {ε : Fin p → Bool}
    (he : ε ≠ fun _ => true) :
    sumVal (transversalSet π ε) < sumVal (transversalSet π (fun _ => true)) := by
  simp only [sumVal_transversal hπ]
  apply Finset.sum_lt_sum
  · intro r _
    cases ε r with
    | false => exact (hl r).le
    | true => exact le_rfl
  · have hex : ∃ r, ε r = false := by
      by_contra h
      apply he
      funext r
      cases hb : ε r
      · exact False.elim (h ⟨r, hb⟩)
      · rfl
    obtain ⟨r, hr⟩ := hex
    refine ⟨r, Finset.mem_univ _, ?_⟩
    rw [hr]
    exact hl r

/-! ### Extracting the coefficient of an extremal standard set -/

abbrev StandardIndex (m t : ℕ) :=
  {J : Finset (Fin m) // J.card ≤ t ∧ IsStandard J}

private theorem extremal_test {m t : ℕ} (hm : 2 * t ≤ m)
    (c : StandardIndex m t → ZMod 2) (hc : ∃ i, c i ≠ 0) :
    ∃ j : StandardIndex m t, c j ≠ 0 ∧
      (∀ i, c i ≠ 0 → i.val.card ≤ j.val.card) ∧
      ∃ D : Cube m j.val.card t, D.test (∑ i, c i • incInd i.val) = c j := by
  classical
  let S := Finset.univ.filter fun i => c i ≠ 0
  have hS (i : StandardIndex m t) : i ∈ S ↔ c i ≠ 0 := by simp [S]
  obtain ⟨i₀, hi₀⟩ := hc
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun i => i.val.card) ⟨i₀, (hS i₀).2 hi₀⟩
  let T := S.filter fun j => j.val.card = i.val.card
  obtain ⟨j, hj, hmin⟩ := T.exists_min_image (fun j => sumVal j.val)
    ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  obtain ⟨hjS, hji⟩ := Finset.mem_filter.mp hj
  have hmax' (k : StandardIndex m t) (hk : c k ≠ 0) : k.val.card ≤ j.val.card :=
    (hmax k ((hS k).2 hk)).trans_eq hji.symm
  obtain ⟨D, htop, hlt⟩ := standard_cube j.val j.property.2 j.property.1 hm
  refine ⟨j, (hS j).1 hjS, hmax', D, ?_⟩
  have hjtest := D.test_transversal (fun _ => true)
  rw [htop] at hjtest
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hkj => ?_), hjtest, mul_one]
  by_cases hcₖ : c k = 0
  · rw [hcₖ, zero_mul]
  · have hz : D.test (incInd k.val) = 0 := by
      by_contra hn
      obtain ⟨ε, hε⟩ := D.transversal_of_test_ne k.val (hmax' k hcₖ) hn
      have he : ε ≠ fun _ => true := by
        rintro rfl
        exact hkj (Subtype.ext (hε.trans htop))
      have hcard : k.val.card = j.val.card := by rw [hε, card_transversalSet D.pair D.inj]
      have hkT : k ∈ T := Finset.mem_filter.mpr ⟨(hS k).2 hcₖ, hcard.trans hji⟩
      have hweight := sumVal_lt D.inj hlt he
      rw [← hε, htop] at hweight
      exact hweight.not_ge (hmin k hkT)
    rw [hz, mul_zero]

theorem standardInc_linearIndependent {m t : ℕ} (hm : 2 * t ≤ m) :
    LinearIndependent (ZMod 2) (fun i : StandardIndex m t => incInd (t := t) i.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  obtain ⟨j, hj, _, D, hD⟩ := extremal_test hm c ⟨i, hi⟩
  rw [hc, map_zero] at hD
  exact hj hD.symm

theorem standardInc_span {m t : ℕ} (hm : 2 * t ≤ m) :
    Submodule.span (ZMod 2) (Set.range (fun i : StandardIndex m t => incInd (t := t) i.val)) =
      ⊤ := by
  apply (standardInc_linearIndependent hm).span_eq_top_of_card_eq_finrank'
  rw [Module.finrank_fintype_fun_eq_card]
  change Fintype.card {J : Finset (Fin m) // J.card ≤ t ∧ IsStandard J} =
    Fintype.card {J : Finset (Fin m) // J.card = t}
  rw [Fintype.card_subtype, card_standardUpTo hm, Fintype.card_finset_len, Fintype.card_fin]

private theorem annihilates_low {m t : ℕ} (f : SubsetOfCard m t → ZMod 2)
    (hf : f ∈ lowIncSubmodule m t) : AnnihilatesTransversals f := by
  classical
  intro π hπ
  let D := Cube.full π hπ
  have hle : lowIncSubmodule m t ≤ LinearMap.ker D.test := by
    apply Submodule.span_le.mpr
    rintro _ ⟨K, hk, rfl⟩
    change D.test (incInd K) = 0
    by_contra hn
    obtain ⟨ε, he⟩ := D.transversal_of_test_ne K hk.le hn
    rw [he, card_transversalSet D.pair D.inj] at hk
    exact (lt_irrefl _ hk)
  have h := hle hf
  change (∑ ε, f ((Cube.full π hπ).point ε)) = 0 at h
  simpa only [Cube.full_point] using h

theorem annihilatesTransversals_iff_mem_lowInc {m t : ℕ} (hm : 2 * t ≤ m)
    (f : SubsetOfCard m t → ZMod 2) :
    AnnihilatesTransversals f ↔ f ∈ lowIncSubmodule m t := by
  classical
  refine ⟨fun hf => ?_, annihilates_low f⟩
  have hmem : f ∈ Submodule.span (ZMod 2)
      (Set.range (fun i : StandardIndex m t => incInd (t := t) i.val)) := by
    simp [standardInc_span hm]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hmem
  have hdegree (i : StandardIndex m t) (hi : c i ≠ 0) : i.val.card < t := by
    by_contra! h
    obtain ⟨j, hj, hmax, D, hD⟩ := extremal_test hm c ⟨i, hi⟩
    have he := le_antisymm j.property.1 (h.trans (hmax i hi))
    rw [hc, D.test_full he hf] at hD
    exact hj hD.symm
  rw [← hc]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : c i = 0
  · rw [hi, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val, hdegree i hi, rfl⟩)

theorem exists_lowInc_coeffs {m t : ℕ} (hm : 2 * t ≤ m)
    (f : SubsetOfCard m t → ZMod 2) (hf : AnnihilatesTransversals f) :
    ∃ b : Finset (Fin m) → ZMod 2, (∀ J, t ≤ J.card → b J = 0) ∧
      ∀ I : SubsetOfCard m t, f I = ∑ J ∈ I.val.powerset, b J := by
  classical
  have hmem := (annihilatesTransversals_iff_mem_lowInc hm f).mp hf
  change f ∈ Submodule.span (ZMod 2) _ at hmem
  clear hf
  induction hmem using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨K, hk, rfl⟩ := hv
    refine ⟨fun J => if J = K then 1 else 0, ?_, ?_⟩
    · intro J hJ
      have hne : J ≠ K := fun he => hk.not_ge (he ▸ hJ)
      simp [hne]
    · intro I
      change (if K ⊆ I.val then (1 : ZMod 2) else 0) =
        ∑ J ∈ I.val.powerset, if J = K then 1 else 0
      simp [Finset.sum_ite_eq', Finset.mem_powerset]
  | zero =>
    exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hax⟩ := hx
    obtain ⟨b, hb, hby⟩ := hy
    refine ⟨a + b, fun J hJ => ?_, fun I => ?_⟩
    · simp [ha J hJ, hb J hJ]
    · rw [Pi.add_apply, hax, hby]
      exact Finset.sum_add_distrib.symm
  | smul d x _ hx =>
    obtain ⟨a, ha, hax⟩ := hx
    refine ⟨d • a, fun J hJ => ?_, fun I => ?_⟩
    · simp [ha J hJ]
    · rw [Pi.smul_apply, hax]
      exact Finset.smul_sum

/-! ### Dot products and products of subspaces -/

private def dotWith {α : Type*} [Fintype α] (v : α → ZMod 2) :
    (α → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun f := ∑ x, f x * v x
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a f := by
    change (∑ x, (a * f x) * v x) = a * ∑ x, f x * v x
    rw [Finset.mul_sum]
    simp only [mul_assoc]

def dotAnn {α : Type*} [Fintype α] (S : Submodule (ZMod 2) (α → ZMod 2)) :
    Submodule (ZMod 2) (α → ZMod 2) where
  carrier := {f | ∀ v ∈ S, (∑ x : α, f x * v x) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg v hv
    change dotWith v (f + g) = 0
    rw [map_add, show dotWith v f = 0 from hf v hv, show dotWith v g = 0 from hg v hv,
      add_zero]
  smul_mem' := by
    intro a f hf v hv
    change dotWith v (a • f) = 0
    rw [map_smul, show dotWith v f = 0 from hf v hv, smul_zero]

/-- Project the columns onto the annihilator and a complementary space. For a vector in
the second testing space, its weighted sum of columns lies in the first annihilator.
The complementary projection therefore kills that sum. -/
theorem two_factor_annihilator {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (A : Submodule (ZMod 2) (X → ZMod 2))
    (B : Submodule (ZMod 2) (Y → ZMod 2)) (f : X × Y → ZMod 2)
    (hf : ∀ u ∈ A, ∀ v ∈ B, (∑ x : X, ∑ y : Y, f (x, y) * u x * v y) = 0) :
    ∃ f₁ f₂ : X × Y → ZMod 2,
      (∀ x y, f (x, y) = f₁ (x, y) + f₂ (x, y)) ∧
      (∀ y, (fun x => f₁ (x, y)) ∈ dotAnn A) ∧
      ∀ x, (fun y => f₂ (x, y)) ∈ dotAnn B := by
  classical
  let U := dotAnn A
  obtain ⟨C, hC⟩ := U.exists_isCompl
  let col (y : Y) (x : X) := f (x, y)
  let P := U.projection C hC
  let Q := C.projection U hC.symm
  refine ⟨fun z => P (col z.2) z.1, fun z => Q (col z.2) z.1, ?_, ?_, ?_⟩
  · intro x y
    exact congrFun (Submodule.projection_add_projection_eq_self hC (col y)).symm x
  · intro y
    exact Submodule.projection_apply_mem hC (col y)
  · intro x v hv
    have hw : (∑ y, v y • col y) ∈ U := by
      intro u hu
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Eq.trans ?_ (hf u hu v hv)
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change v j * f (i, j) * u i = f (i, j) * u i * v j
      ac_rfl
    have hz : Q (∑ y, v y • col y) = 0 := Submodule.projection_apply_of_mem_right hC.symm hw
    have hx := congrFun hz x
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      mul_comm] using hx

alias bilin_annihilator_decomp := two_factor_annihilator

theorem pi_factor_annihilator {k : ℕ} (X : Fin k → Type*) [∀ r, Fintype (X r)]
    [∀ r, DecidableEq (X r)] (A : (r : Fin k) → Submodule (ZMod 2) (X r → ZMod 2))
    (f : ((r : Fin k) → X r) → ZMod 2)
    (hf : ∀ u : (r : Fin k) → X r → ZMod 2, (∀ r, u r ∈ A r) →
      (∑ x : (r : Fin k) → X r, f x * ∏ r : Fin k, u r (x r)) = 0) :
    ∃ g : Fin k → ((r : Fin k) → X r) → ZMod 2,
      (∀ x, f x = ∑ r : Fin k, g r x) ∧
      ∀ (r : Fin k) (x : (i : Fin k) → X i),
        (fun a : X r => g r (Function.update x r a)) ∈ dotAnn (A r) := by
  induction k with
  | zero =>
    refine ⟨fun r => r.elim0, ?_, fun r => r.elim0⟩
    intro x
    have h := hf (fun r => r.elim0) (fun r => r.elim0)
    have he : (Finset.univ : Finset ((r : Fin 0) → X r)) = {x} := by
      ext y
      exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (funext fun i => i.elim0))
    rw [he, Finset.sum_singleton] at h
    simpa using h
  | succ k ih =>
    classical
    let Y := (i : Fin k) → X i.succ
    let F (z : X 0 × Y) := f (Fin.cons z.1 z.2)
    let pure (w : (i : Fin k) → A i.succ) (y : Y) : ZMod 2 :=
      ∏ i, (w i).val (y i)
    let B := Submodule.span (ZMod 2) (Set.range pure)
    have hpure (a : X 0 → ZMod 2) (ha : a ∈ A 0) (w : (i : Fin k) → A i.succ) :
        (∑ x, ∑ y : Y, F (x, y) * a x * pure w y) = 0 := by
      let u : (r : Fin (k + 1)) → X r → ZMod 2 :=
        Fin.cons (α := fun r => X r → ZMod 2) a (fun i => (w i).val)
      have hu : ∀ r, u r ∈ A r := by
        intro r
        cases r using Fin.cases with
        | zero => exact ha
        | succ i => exact (w i).property
      have hh := hf u hu
      rw [← (Fin.consEquiv X).sum_comp, Fintype.sum_prod_type] at hh
      change (∑ x, ∑ y : Y, f (Fin.cons x y) * ∏ r, u r (Fin.cons x y r)) = 0 at hh
      simpa only [Fin.prod_univ_succ, u, Fin.cons_zero, Fin.cons_succ, F, pure, mul_assoc] using hh
    have hbil (a : X 0 → ZMod 2) (ha : a ∈ A 0) (v : Y → ZMod 2) (hv : v ∈ B) :
        (∑ x, ∑ y : Y, F (x, y) * a x * v y) = 0 := by
      let w (y : Y) := ∑ x, F (x, y) * a x
      have he (b : Y → ZMod 2) :
          (∑ x, ∑ y : Y, F (x, y) * a x * b y) = dotWith w b := by
        rw [Finset.sum_comm]
        change (∑ y : Y, ∑ x, F (x, y) * a x * b y) = ∑ y : Y, b y * ∑ x, F (x, y) * a x
        apply Finset.sum_congr rfl
        intro y _
        rw [mul_comm (b y), Finset.sum_mul]
      have hle : B ≤ LinearMap.ker (dotWith w) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨b, rfl⟩
        exact (he (pure b)).symm.trans (hpure a ha b)
      exact (he v).trans (hle hv)
    obtain ⟨f₁, f₂, hsum, h₁, h₂⟩ := two_factor_annihilator (A 0) B F hbil
    have splitTail (a : X 0) :
        ∃ g : Fin k → Y → ZMod 2, (∀ y, f₂ (a, y) = ∑ i, g i y) ∧
          ∀ (i : Fin k) (y : Y),
            (fun z => g i (Function.update y i z)) ∈ dotAnn (A i.succ) := by
      apply ih (fun i => X i.succ) (fun i => A i.succ) (fun y => f₂ (a, y))
      intro u hu
      let w (i : Fin k) : A i.succ := ⟨u i, hu i⟩
      exact h₂ a (pure w) (Submodule.subset_span (Set.mem_range_self w))
    choose g hg hslice using splitTail
    let G : Fin (k + 1) → ((r : Fin (k + 1)) → X r) → ZMod 2 :=
      Fin.cons (fun x => f₁ (x 0, Fin.tail x)) (fun i x => g (x 0) i (Fin.tail x))
    refine ⟨G, ?_, ?_⟩
    · intro x
      rw [Fin.sum_univ_succ]
      change f x = f₁ (x 0, Fin.tail x) + ∑ i, g (x 0) i (Fin.tail x)
      rw [← hg]
      simpa only [F, Fin.cons_self_tail] using hsum (x 0) (Fin.tail x)
    · intro r x
      cases r using Fin.cases with
      | zero =>
        simpa only [G, Fin.cons_zero, Function.update_self, Fin.tail_update_zero] using
          h₁ (Fin.tail x)
      | succ i =>
        simpa only [G, Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
          Fin.tail_update_succ] using hslice (x 0) i (Fin.tail x)

end

end PCSP45.Quartic
