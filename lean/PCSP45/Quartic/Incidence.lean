module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.Quartic.F2Tools
public import PCSP45.Quartic.IncidenceCore

@[expose] public section

namespace PCSP45.Quartic

open PCSP45.SpecGate PCSP45.Contracts
open scoped BigOperators

noncomputable section

private abbrev Four (n : ℕ) := SubsetOfCard n 4
private abbrev Array4 (n : ℕ) := Four n → ZMod 2

variable {n : ℕ} {κ : Type}

private def fiber [DecidableEq κ] (χ : Fin n → κ) (c : κ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => χ i = c)

private theorem mem_fiber [DecidableEq κ] (χ : Fin n → κ) (c : κ) (i : Fin n) :
    i ∈ fiber χ c ↔ χ i = c := by simp [fiber]

/-- The coefficient of a fixed monomial times an elementary symmetric function. -/
private def inc (C J : Finset (Fin n)) : Array4 n := fun I =>
  if J ⊆ I.val ∧ I.val ⊆ C ∪ J then 1 else 0

private def incSpace [DecidableEq κ] (χ : Fin n → κ) : Submodule (ZMod 2) (Array4 n) :=
  Submodule.span (ZMod 2) {v | ∃ (c : κ) (J : Finset (Fin n)), J.card < 4 ∧ v = inc (fiber χ c) J}

private theorem inc_mem [DecidableEq κ] (χ : Fin n → κ) (c : κ) (J : Finset (Fin n)) (h : J.card < 4) :
    inc (fiber χ c) J ∈ incSpace χ :=
  Submodule.subset_span ⟨c, J, h, rfl⟩

private def passes (χ : Fin n → κ) (f : Array4 n) : Prop :=
  ∀ (π : Fin 4 × Bool → Fin n) (hπ : Function.Injective π),
    (∀ r, χ (π (r, false)) = χ (π (r, true))) →
    (∑ ε, f (transversal π hπ ε)) = 0

private theorem transversal_mem_iff (π : Fin 4 × Bool → Fin n) (hπ : Function.Injective π)
    (ε : Fin 4 → Bool) (r : Fin 4) (b : Bool) :
    π (r, b) ∈ transversalSet π ε ↔ b = ε r := by
  constructor
  · intro h
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h
    have he := hπ hs
    have hr := congrArg Prod.fst he
    change s = r at hr
    subst s
    exact (congrArg Prod.snd he).symm
  · rintro rfl
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private theorem inc_passes [DecidableEq κ] (χ : Fin n → κ) (c : κ) (J : Finset (Fin n))
    (hJ : J.card < 4) : passes χ (inc (fiber χ c) J) := by
  classical
  intro π hπ hc
  have free : ∃ r, ∀ b, π (r, b) ∉ J := by
    by_contra! h
    choose e he using h
    have hsub : transversalSet π e ⊆ J := by
      intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact he r
    have hle := Finset.card_le_card hsub
    rw [card_transversalSet π hπ] at hle
    omega
  obtain ⟨r, hr⟩ := free
  let flip (ε : Fin 4 → Bool) := Function.update ε r (!(ε r))
  have inv (ε) : flip (flip ε) = ε := by
    funext s
    by_cases h : s = r
    · subst s
      simp [flip]
    · simp [flip, Function.update_of_ne h]
  have transport (ε : Fin 4 → Bool)
      (h : J ⊆ transversalSet π ε ∧ transversalSet π ε ⊆ fiber χ c ∪ J) :
      J ⊆ transversalSet π (flip ε) ∧ transversalSet π (flip ε) ⊆ fiber χ c ∪ J := by
    constructor
    · intro x hx
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (h.1 hx)
      have hn : s ≠ r := by
        rintro rfl
        exact hr _ (hs.symm ▸ hx)
      rw [← hs, transversal_mem_iff π hπ]
      simp [flip, Function.update_of_ne hn]
    · intro x hx
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
      have hold := h.2 (Finset.mem_image_of_mem (fun i => π (i, ε i)) (Finset.mem_univ s))
      by_cases hs : s = r
      · subst s
        have hcol := (mem_fiber χ c _).mp ((Finset.mem_union.mp hold).resolve_right (hr _))
        apply Finset.mem_union_left
        apply (mem_fiber χ c _).mpr
        have he (b : Bool) : χ (π (r, b)) = χ (π (r, false)) := by
          cases b
          · rfl
          · exact (hc r).symm
        exact (he _).trans ((he _).symm.trans hcol)
      · simpa only [flip, Function.update_of_ne hs] using hold
  apply Finset.sum_ninvolution flip
  · intro ε
    have e : inc (fiber χ c) J (transversal π hπ (flip ε)) =
        inc (fiber χ c) J (transversal π hπ ε) := by
      unfold inc transversal
      have iff' := Iff.intro (transport ε) (fun h => inv ε ▸ transport (flip ε) h)
      simp only [iff']
    rw [e]
    exact ZModModule.add_self _
  · intro ε _ h
    have he := congrFun h r
    change Function.update ε r (!(ε r)) r = ε r at he
    rw [Function.update_self] at he
    cases hb : ε r <;> simp [hb] at he
  · exact fun _ => Finset.mem_univ _
  · exact inv

private theorem space_passes [DecidableEq κ] (χ : Fin n → κ) (f : Array4 n)
    (hf : f ∈ incSpace χ) : passes χ f := by
  change f ∈ Submodule.span (ZMod 2) _ at hf
  induction hf using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨c, J, hJ, rfl⟩ := hv
    exact inc_passes χ c J hJ
  | zero => intro π hπ _; simp
  | add u v _ _ hu hv =>
    intro π hπ hc
    simp only [Pi.add_apply, Finset.sum_add_distrib, hu π hπ hc, hv π hπ hc, add_zero]
  | smul a v _ hv =>
    intro π hπ hc
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv π hπ hc, mul_zero]

/-- Excluding one free coordinate adds the incidence column in which it is prescribed. -/
private theorem exclude_mem [DecidableEq κ] (χ : Fin n → κ) (c : κ) (E : Finset (Fin n)) :
    ∀ J : Finset (Fin n), E ⊆ fiber χ c → Disjoint E J → E.card + J.card < 4 →
      inc (fiber χ c \ E) J ∈ incSpace χ := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    intro J _ _ hs
    simpa using inc_mem χ c J (by simpa using hs)
  | @insert a E ha ih =>
    intro J hE hd hs
    have hac : a ∈ fiber χ c := hE (Finset.mem_insert_self ..)
    have hEc : E ⊆ fiber χ c := fun _ hx => hE (Finset.mem_insert_of_mem hx)
    have haJ : a ∉ J := Finset.disjoint_left.mp hd (Finset.mem_insert_self ..)
    have hd' : Disjoint E J := hd.mono_left (Finset.subset_insert ..)
    have hs' : E.card + 1 + J.card < 4 := by simpa [ha] using hs
    have h₁ := ih J hEc hd' (by omega)
    have hd'' : Disjoint E (insert a J) := by
      apply Finset.disjoint_left.mpr
      intro x hx hh
      rcases Finset.mem_insert.mp hh with rfl | h
      · exact ha hx
      · exact Finset.disjoint_left.mp hd' hx h
    have h₂ := ih (insert a J) hEc hd'' (by rw [Finset.card_insert_of_notMem haJ]; omega)
    have he : inc (fiber χ c \ insert a E) J =
        inc (fiber χ c \ E) J + inc (fiber χ c \ E) (insert a J) := by
      funext I
      have hu : (fiber χ c \ E) ∪ insert a J = (fiber χ c \ E) ∪ J := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
        grind
      have hh : I.val ⊆ (fiber χ c \ insert a E) ∪ J ↔
          I.val ⊆ (fiber χ c \ E) ∪ J ∧ a ∉ I.val := by
        simp only [Finset.subset_iff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
        grind
      simp only [inc, Pi.add_apply, hu, hh, Finset.insert_subset_iff]
      split_ifs <;> first | rfl | tauto
    rw [he]
    exact (incSpace χ).add_mem h₁ h₂

private def weight (I : Four n) : ℕ := ∑ i ∈ I.val, i.val

private theorem weight_lt_of_cut (I K : Four n) (a : Fin n) (hne : K ≠ I)
    (hlo : ∀ i ∈ I.val \ K.val, i ≤ a) (hhi : ∀ i ∈ K.val \ I.val, a < i) :
    weight I < weight K := by
  classical
  have hcard : (I.val \ K.val).card = (K.val \ I.val).card := by
    have h₁ := Finset.card_sdiff_add_card_inter I.val K.val
    have h₂ := Finset.card_sdiff_add_card_inter K.val I.val
    rw [Finset.inter_comm K.val I.val, K.property] at h₂
    rw [I.property] at h₁
    omega
  have hn : (K.val \ I.val).Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
    hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.property, K.property])))
  have l : (∑ i ∈ I.val \ K.val, i.val) ≤ ∑ _i ∈ I.val \ K.val, a.val :=
    Finset.sum_le_sum fun i hi => hlo i hi
  have r : (∑ _i ∈ K.val \ I.val, a.val) < ∑ i ∈ K.val \ I.val, i.val :=
    Finset.sum_lt_sum_of_nonempty hn fun i hi => hhi i hi
  simp at l r
  rw [hcard] at l
  unfold weight
  rw [← Finset.sum_inter_add_sum_sdiff I.val K.val Fin.val,
    ← Finset.sum_inter_add_sum_sdiff K.val I.val Fin.val]
  rw [Finset.inter_comm K.val I.val]
  omega

private def colorPrefix [DecidableEq κ] (χ : Fin n → κ) (a : Fin n) : Finset (Fin n) :=
  (fiber χ (χ a)).filter (fun i => i ≤ a)

/-- Greedy matching in increasing order, independently within each fiber. -/
private theorem match_prefix [DecidableEq κ] (χ : Fin n → κ) (I : Four n)
    (h : ∀ a ∈ I.val, (colorPrefix χ a ∩ I.val).card ≤ (colorPrefix χ a \ I.val).card) :
    ∃ f : Fin n → Fin n, Set.InjOn f I.val ∧
      ∀ i ∈ I.val, f i ∉ I.val ∧ χ (f i) = χ i ∧ f i < i := by
  classical
  suffices aux : ∀ s : Finset (Fin n), s ⊆ I.val →
      ∃ f : Fin n → Fin n, Set.InjOn f s ∧
        ∀ i ∈ s, f i ∉ I.val ∧ χ (f i) = χ i ∧ f i < i from aux _ Finset.Subset.rfl
  intro s
  induction s using Finset.induction_on_max with
  | empty => exact fun _ => ⟨id, by simp, by simp⟩
  | insert a s hlt ih =>
    intro hsub
    have ha := hsub (Finset.mem_insert_self a s)
    have hs : s ⊆ I.val := (Finset.subset_insert ..).trans hsub
    obtain ⟨f, hf, hf'⟩ := ih hs
    let old := s.filter (fun j => χ j = χ a)
    have has : a ∉ s := fun hm => (hlt a hm).false
    have hao : a ∉ old := fun hm => has (Finset.mem_filter.mp hm).1
    have hsize : (insert a old) ⊆ colorPrefix χ a ∩ I.val := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_fiber ..).mpr rfl, le_rfl⟩, ha⟩
      · obtain ⟨hjs, he⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_fiber ..).mpr he,
          (hlt j hjs).le⟩, hs hjs⟩
    have hle := (Finset.card_le_card hsize).trans (h a ha)
    rw [Finset.card_insert_of_notMem hao] at hle
    obtain ⟨b, hb, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (old.image f).card < (colorPrefix χ a \ I.val).card from
        lt_of_le_of_lt Finset.card_image_le (by omega))
    obtain ⟨hbp, hbI⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨hbc, hba⟩ := Finset.mem_filter.mp hbp
    have he : χ b = χ a := (mem_fiber χ (χ a) b).mp hbc
    have hnew (j) (hj : j ∈ s) : f j ≠ b := by
      rintro eq
      have hc : χ j = χ a := (hf' j hj).2.1.symm.trans ((congrArg χ eq).trans he)
      exact hb' (eq ▸ Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hj, hc⟩ : j ∈ old))
    refine ⟨Function.update f a b, ?_, ?_⟩
    · intro i hi j hj eq
      change i ∈ insert a s at hi
      change j ∈ insert a s at hj
      rcases Finset.mem_insert.mp hi with hi_eq | hi <;> rcases Finset.mem_insert.mp hj with hj_eq | hj
      · exact hi_eq.trans hj_eq.symm
      · rw [hi_eq] at eq
        have hn : j ≠ a := (hlt j hj).ne
        simp only [Function.update_self, Function.update_of_ne hn] at eq
        exact False.elim (hnew j hj eq.symm)
      · rw [hj_eq] at eq
        have hn : i ≠ a := (hlt i hi).ne
        simp only [Function.update_self, Function.update_of_ne hn] at eq
        exact False.elim (hnew i hi eq)
      · rw [Function.update_of_ne (hlt i hi).ne, Function.update_of_ne (hlt j hj).ne] at eq
        exact hf hi hj eq
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [Function.update_self]
        exact ⟨hbI, he, lt_of_le_of_ne hba (fun eq => hbI (eq.symm ▸ ha))⟩
      · rw [Function.update_of_ne (hlt i hi).ne]
        exact hf' i hi

private theorem paired_zero [DecidableEq κ] (χ : Fin n → κ) (I : Four n) (f : Array4 n)
    (hp : passes χ f) (hz : ∀ K, weight K < weight I → f K = 0)
    (h : ∀ a ∈ I.val, (colorPrefix χ a ∩ I.val).card ≤ (colorPrefix χ a \ I.val).card) :
    f I = 0 := by
  classical
  obtain ⟨g, hg, hg'⟩ := match_prefix χ I h
  let e := I.val.orderEmbOfFin I.property
  have hm (r : Fin 4) : e r ∈ I.val := I.val.orderEmbOfFin_mem I.property r
  let π (p : Fin 4 × Bool) := if p.2 then e p.1 else g (e p.1)
  have hi : Function.Injective π := by
    rintro ⟨r, b⟩ ⟨s, d⟩ he
    cases b <;> cases d
    · exact congrArg (fun t => (t, false)) (e.injective (hg (hm r) (hm s) he))
    · change g (e r) = e s at he
      exact False.elim ((hg' _ (hm r)).1 (he.symm ▸ hm s))
    · change e r = g (e s) at he
      exact False.elim ((hg' _ (hm s)).1 (he ▸ hm r))
    · exact congrArg (fun t => (t, true)) (e.injective he)
  have top : transversal π hi (fun _ => true) = I :=
    Subtype.ext (I.val.image_orderEmbOfFin_univ I.property)
  have hw (ε : Fin 4 → Bool) :
      weight (transversal π hi ε) = ∑ r, (π (r, ε r)).val := by
    unfold weight transversal transversalSet
    exact Finset.sum_image (fun _ _ _ _ eq => congrArg Prod.fst (hi eq))
  have lt' (ε : Fin 4 → Bool) (hn : ε ≠ fun _ => true) :
      weight (transversal π hi ε) < weight I := by
    rw [← top, hw, hw]
    apply Finset.sum_lt_sum
    · intro r _
      cases ε r
      · exact (hg' _ (hm r)).2.2.le
      · exact le_rfl
    · have hex : ∃ r, ε r = false := by
        by_contra hh
        apply hn
        funext r
        cases hr : ε r with
        | false => exact False.elim (hh ⟨r, hr⟩)
        | true => rfl
      obtain ⟨r, hr⟩ := hex
      exact ⟨r, Finset.mem_univ _, by rw [hr]; exact (hg' _ (hm r)).2.2⟩
  have ht := hp π hi (fun r => (hg' _ (hm r)).2.1)
  rw [Finset.sum_eq_single (fun _ => true) (fun ε _ hn => hz _ (lt' ε hn))
    (fun hh => (hh (Finset.mem_univ _)).elim), top] at ht
  exact ht

/-- A deficient prefix gives a column which first takes the value one at this four-set. -/
private theorem pivot_column [DecidableEq κ] (χ : Fin n → κ) (I : Four n) (a : Fin n)
    (h : (colorPrefix χ a \ I.val).card < (colorPrefix χ a ∩ I.val).card) :
    ∃ v ∈ incSpace χ, v I = 1 ∧ ∀ K, K ≠ I → weight K ≤ weight I → v K = 0 := by
  classical
  let C := fiber χ (χ a)
  let U := colorPrefix χ a
  let E := U \ I.val
  let J := I.val \ U
  have hUC : U ⊆ C := Finset.filter_subset ..
  have hE : E ⊆ C := Finset.sdiff_subset.trans hUC
  have hd : Disjoint E J := Finset.disjoint_left.mpr fun _ he hj =>
    (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp hj).1
  have hcard : E.card + J.card < 4 := by
    have eq := Finset.card_sdiff_add_card_inter I.val U
    rw [I.property, Finset.inter_comm] at eq
    change (U \ I.val).card + (I.val \ U).card < 4
    change (U \ I.val).card < (U ∩ I.val).card at h
    omega
  refine ⟨inc (C \ E) J, exclude_mem χ _ E J hE hd hcard, ?_, ?_⟩
  · have hs : I.val ⊆ (C \ E) ∪ J := by
      intro i hi
      by_cases hu : i ∈ U
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hUC hu,
          fun he => (Finset.mem_sdiff.mp he).2 hi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hu⟩)
    exact ite_eq_left (And.intro (show J ⊆ I.val from Finset.sdiff_subset) hs)
  · intro K hne hw
    have hn : ¬ (J ⊆ K.val ∧ K.val ⊆ (C \ E) ∪ J) := by
      rintro ⟨hj, hk⟩
      apply hw.not_gt
      apply weight_lt_of_cut I K a hne
      · intro i hi
        obtain ⟨hiI, hiK⟩ := Finset.mem_sdiff.mp hi
        have hu : i ∈ U := by
          by_contra nn
          exact hiK (hj (Finset.mem_sdiff.mpr ⟨hiI, nn⟩))
        exact (Finset.mem_filter.mp hu).2
      · intro i hi
        obtain ⟨hiK, hiI⟩ := Finset.mem_sdiff.mp hi
        have hm := (Finset.mem_union.mp (hk hiK)).resolve_right
          (fun hJ => hiI (Finset.mem_sdiff.mp hJ).1)
        obtain ⟨hc, he⟩ := Finset.mem_sdiff.mp hm
        apply lt_of_not_ge
        intro hia
        exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hc, hia⟩, hiI⟩)
    exact ite_eq_right hn

private theorem incidence_complete [DecidableEq κ] (χ : Fin n → κ) (f : Array4 n) (hf : passes χ f) :
    f ∈ incSpace χ := by
  classical
  have fit (s : Finset (Four n)) : (∀ I ∈ s, ∀ K, weight K < weight I → K ∈ s) →
      ∃ v ∈ incSpace χ, ∀ I ∈ s, v I = f I := by
    induction s using Finset.induction_on_max_value weight with
    | empty => exact fun _ => ⟨0, (incSpace χ).zero_mem, by simp⟩
    | insert I s hI hm ih =>
      intro down
      have incl (K) (hK : weight K < weight I) : K ∈ s :=
        (Finset.mem_insert.mp (down I (Finset.mem_insert_self ..) K hK)).resolve_left
          (fun eq => hK.ne (congrArg weight eq))
      have old := ih (fun L hL K hk => incl K (hk.trans_le (hm L hL)))
      obtain ⟨v, hv, he⟩ := old
      by_cases eq : v I = f I
      · exact ⟨v, hv, fun K hK => (Finset.mem_insert.mp hK).elim (fun e => e.symm ▸ eq) (he K)⟩
      · by_cases hall : ∀ a ∈ I.val, (colorPrefix χ a ∩ I.val).card ≤ (colorPrefix χ a \ I.val).card
        · have hr : passes χ (f - v) := by
            intro π hi hc
            simp only [Pi.sub_apply, Finset.sum_sub_distrib, hf π hi hc, space_passes χ v hv π hi hc,
              sub_self]
          have zero := paired_zero χ I (f - v) hr (fun K hk => by
            change f K - v K = 0
            rw [he K (incl K hk), sub_self]) hall
          exact False.elim (eq (sub_eq_zero.mp zero).symm)
        · push Not at hall
          obtain ⟨a, _, ha⟩ := hall
          obtain ⟨w, hw, h₁, h₀⟩ := pivot_column χ I a ha
          refine ⟨v + (f I - v I) • w, (incSpace χ).add_mem hv ((incSpace χ).smul_mem _ hw), ?_⟩
          intro K hK
          rcases Finset.mem_insert.mp hK with rfl | hK
          · change v _ + (f _ - v _) * w _ = f _
            rw [h₁, mul_one]
            abel
          · have hn : K ≠ I := fun e => hI (e ▸ hK)
            change v K + (f I - v I) * w K = f K
            rw [h₀ K hn (hm K hK), mul_zero, add_zero, he K hK]
  obtain ⟨v, hv, he⟩ := fit Finset.univ (by simp)
  exact (funext fun I => he I (Finset.mem_univ I)) ▸ hv

private def symOn (k : ℕ) (C : Finset (Fin n)) : BoolOp n :=
  fun x => elemSym k (fun i => if i ∈ C then x i else false)

private theorem symOn_sum (k : ℕ) (C : Finset (Fin n)) (x : Cube n) :
    symOn k C x = finsetXor (C.powersetCard k) (fun A => monoEval A x) := by
  classical
  rw [symOn, elemSym_eq_finsetXor]
  have test (i : Fin n) : (if i ∈ C then x i else false) = true ↔ i ∈ C ∧ x i = true := by
    by_cases hi : i ∈ C <;> simp [hi]
  unfold finsetXor
  have eq : ((Finset.univ.powersetCard k).filter fun A =>
      monoEval A (fun i => if i ∈ C then x i else false) = true) =
      ((C.powersetCard k).filter fun A => monoEval A x = true) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard,
      monoEval, decide_eq_true_eq, test, Finset.subset_iff]
    grind
  rw [eq]

private theorem degree_symOn (k : ℕ) (C : Finset (Fin n)) : HasDegLe k (symOn k C) := by
  rw [funext (symOn_sum k C)]
  exact degree_finsetXor _ _ fun A hA =>
    degree_mono (Finset.mem_powersetCard.mp hA).2.le (degree_monoEval A)

private theorem top_inc (C J : Finset (Fin n)) (I : Four n) :
    b2z (anfCoeff (fun x => symOn (4 - J.card) C x && monoEval J x) I.val) = inc C J I := by
  classical
  let k := 4 - J.card
  have he : (fun x => symOn k C x && monoEval J x) =
      fun x => finsetXor (C.powersetCard k) (fun A => monoEval (A ∪ J) x) := by
    funext x
    rw [symOn_sum, ← finsetXor_and_right]
    exact finsetXor_congr fun A _ => (monoEval_union A J x).symm
  change b2z (anfCoeff (fun x => symOn k C x && monoEval J x) I.val) = _
  rw [he, anfCoeff_finsetXor]
  simp only [anfCoeff_monoEval]
  by_cases hj : J ⊆ I.val
  · have hc : (I.val \ J).card = k := by rw [Finset.card_sdiff_of_subset hj, I.property]
    have hh (A) (ha : A ∈ C.powersetCard k) :
        I.val = A ∪ J ↔ A = I.val \ J := by
      constructor
      · intro hu
        have hsub : I.val \ J ⊆ A := by
          rw [hu]
          intro i hi
          exact (Finset.mem_union.mp (Finset.mem_sdiff.mp hi).1).resolve_right (Finset.mem_sdiff.mp hi).2
        exact (Finset.eq_of_subset_of_card_le hsub (by
          rw [hc, (Finset.mem_powersetCard.mp ha).2])).symm
      · rintro rfl
        exact (Finset.sdiff_union_of_subset hj).symm
    have hh' : I.val \ J ⊆ C ↔ I.val ⊆ C ∪ J := by
      simp only [Finset.subset_iff, Finset.mem_sdiff, Finset.mem_union]
      grind
    have eq := finsetXor_congr (s := C.powersetCard k) (f := fun A => decide (I.val = A ∪ J))
      (g := fun A => if A = I.val \ J then true else false) (fun A ha => by simp [hh A ha])
    rw [eq, finsetXor_ite_eq]
    by_cases hu : I.val ⊆ C ∪ J <;> simp [Finset.mem_powersetCard, hc, hh', hu, inc, hj]
  · have hn (A : Finset (Fin n)) : I.val ≠ A ∪ J := fun e => hj (e.symm ▸ Finset.subset_union_right)
    simp [hn, inc, hj]

private abbrev Slots (κ : Type) := κ × Fin 4

private def productAt [DecidableEq κ] (χ : Fin n → κ) (p : Slots κ → BoolOp n) (l : Slots κ) : BoolOp n :=
  fun x => symOn (4 - l.2.val) (fiber χ l.1) x && p l x

private theorem collect_terms [DecidableEq κ] [Fintype κ] (χ : Fin n → κ) (f : Array4 n) (hf : f ∈ incSpace χ) :
    ∃ p : Slots κ → BoolOp n, (∀ l : Slots κ, HasDegLe l.2.val (p l)) ∧
      ∀ I, f I = ∑ l, b2z (anfCoeff (productAt χ p l) I.val) := by
  classical
  have anf_false (S : Finset (Fin n)) : anfCoeff (fun _ : Cube n => false) S = false := by
    simp [anfCoeff, finsetXor]
  have zeroRep : ∃ p : Slots κ → BoolOp n, (∀ l : Slots κ, HasDegLe l.2.val (p l)) ∧
      ∀ I : Four n, (0 : Array4 n) I = ∑ l, b2z (anfCoeff (productAt χ p l) I.val) := by
    refine ⟨fun _ _ => false, fun _ => degree_false, fun I => ?_⟩
    have h0 (l : Slots κ) : productAt χ (fun _ _ => false) l = fun _ => false := by
      funext x; simp [productAt]
    simp [h0, anf_false]
  change f ∈ Submodule.span (ZMod 2) _ at hf
  induction hf using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨c, J, hj, rfl⟩ := hv
    let l₀ : Slots κ := (c, ⟨J.card, hj⟩)
    let p (l : Slots κ) : BoolOp n := if l = l₀ then monoEval J else fun _ => false
    refine ⟨p, ?_, ?_⟩
    · intro l
      by_cases h : l = l₀
      · subst l
        simpa [p, l₀] using degree_monoEval J
      · simpa [p, h] using (degree_false (n := n) (d := l.2.val))
    · intro I
      rw [Finset.sum_eq_single l₀]
      · have hp0 : productAt χ p l₀ = fun x => symOn (4 - J.card) (fiber χ c) x && monoEval J x := by
          funext x; simp [productAt, p, l₀]
        rw [hp0]
        exact (top_inc (fiber χ c) J I).symm
      · intro l _ hn
        have hpl : productAt χ p l = fun _ => false := by
          funext x; simp [productAt, p, hn]
        simp [hpl, anf_false]
      · simp
  | zero => exact zeroRep
  | add u v _ _ hu hv =>
    obtain ⟨p, hp, hpu⟩ := hu
    obtain ⟨q, hq, hqv⟩ := hv
    let w (l : Slots κ) (x : Cube n) := xor (p l x) (q l x)
    have he (l : Slots κ) : productAt χ w l = fun x => xor (productAt χ p l x) (productAt χ q l x) :=
      funext fun _ => Bool.and_xor_distrib_left ..
    refine ⟨w, fun l => degree_xor (hp l) (hq l), ?_⟩
    intro I
    simp only [Pi.add_apply, he, anfCoeff_xor, b2z_xor, Finset.sum_add_distrib, hpu, hqv]
  | smul a v _ hv =>
    have bits : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases bits a with rfl | rfl
    · simpa only [zero_smul] using zeroRep
    · simpa only [one_smul] using hv

private def formCoeff (T : (Fin 4 → Cube n) → Bool) (I : Four n) : ZMod 2 :=
  b2z (T (fun r => stdBasis (I.val.orderEmbOfFin I.property r)))

private theorem formCoeff_index (T : (Fin 4 → Cube n) → Bool) (hs : IsSymmetricForm T)
    (idx : Fin 4 → Fin n) (hi : Function.Injective idx) (I : Four n)
    (he : Finset.univ.image idx = I.val) :
    formCoeff T I = b2z (T (fun r => stdBasis (idx r))) := by
  classical
  let g (r : Fin 4) : ↥I.val := ⟨idx r, he ▸ Finset.mem_image_of_mem idx (Finset.mem_univ r)⟩
  have bij : Function.Bijective g := by
    refine ⟨fun _ _ eq => hi (congrArg Subtype.val eq), ?_⟩
    intro i
    have hm : (i : Fin n) ∈ Finset.univ.image idx := he.symm ▸ i.property
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hm
    exact ⟨r, Subtype.ext hr⟩
  let e := I.val.orderIsoOfFin I.property
  let σ := (Equiv.ofBijective g bij).trans e.toEquiv.symm
  have hσ (r : Fin 4) : I.val.orderEmbOfFin I.property (σ r) = idx r :=
    congrArg Subtype.val (e.apply_symm_apply (g r))
  exact congrArg b2z (by simpa only [hσ] using
    (hs σ (fun r => stdBasis (I.val.orderEmbOfFin I.property r))).symm)

private theorem expand_pairs {s : ℕ} :
    ∀ (T : (Fin s → Cube n) → Bool), IsMultilinearForm T → ∀ (u : Fin s → Bool → Cube n),
    b2z (T (fun i => vAdd (u i false) (u i true))) =
      ∑ ε : Fin s → Bool, b2z (T (fun i => u i (ε i))) := by
  classical
  induction s with
  | zero =>
    intro T _ u
    rw [Fintype.sum_unique]
    exact congrArg (fun z => b2z (T z)) (Subsingleton.elim _ _)
  | succ s ih =>
    intro T ht u
    let tail (i : Fin s) := u i.succ
    let ys (i : Fin s) := vAdd (tail i false) (tail i true)
    have cons' (b : Bool) : IsMultilinearForm (fun z : Fin s → Cube n => T (Fin.cons (u 0 b) z)) := by
      intro i z a b'
      simpa only [Fin.cons_update] using ht i.succ (Fin.cons (u 0 b) z) a b'
    have step := ht 0 (Fin.cons (u 0 false) ys) (u 0 false) (u 0 true)
    simp only [Fin.update_cons_zero] at step
    have hys : (fun i => vAdd (u i false) (u i true)) = Fin.cons (vAdd (u 0 false) (u 0 true)) ys :=
      (Fin.cons_self_tail _).symm
    rw [hys, step, b2z_xor, ← (Fin.consEquiv (fun _ : Fin (s + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool]
    have expand (b : Bool) : b2z (T (Fin.cons (u 0 b) ys)) =
        ∑ ε : Fin s → Bool, b2z (T (fun i => u i (Fin.cons (α := fun _ => Bool) b ε i))) := by
      refine (ih (fun z => T (Fin.cons (u 0 b) z)) (cons' b) tail).trans (Finset.sum_congr rfl fun ε _ => ?_)
      have eq : Fin.cons (u 0 b) (fun i => tail i (ε i)) =
          fun i => u i (Fin.cons (α := fun _ => Bool) b ε i) := by
        funext i
        cases i using Fin.cases <;> rfl
      exact congrArg (fun z => b2z (T z)) eq
    change b2z (T (Fin.cons (u 0 false) ys)) + b2z (T (Fin.cons (u 0 true) ys)) = _
    rw [expand false, expand true]
    exact add_comm _ _

private theorem form_passes (χ : Fin n → κ) (T : (Fin 4 → Cube n) → Bool)
    (hm : IsMultilinearForm T) (hs : IsSymmetricForm T)
    (zero : ∀ (π : Fin 4 × Bool → Fin n), Function.Injective π →
      (∀ r, χ (π (r, false)) = χ (π (r, true))) →
      T (fun r => vAdd (stdBasis (π (r, false))) (stdBasis (π (r, true)))) = false) :
    passes χ (formCoeff T) := by
  intro π hi hc
  have eq (ε : Fin 4 → Bool) := formCoeff_index T hs (fun r => π (r, ε r))
    (fun _ _ h => congrArg Prod.fst (hi h)) (transversal π hi ε) rfl
  simp only [eq]
  rw [← expand_pairs T hm (fun r b => stdBasis (π (r, b))), zero π hi hc, b2z_false]

/-- On a four-set the transversal equations leave three positive-degree product
slots and one elementary symmetric term per coordinate color. -/
theorem decompose_residual_four_form (Dbound : ℕ) :
  ∃ (bRes cRes : ℕ), ∀ (n : ℕ) (T : (Fin 4 → Cube n) → Bool)
    (d : ℕ) (D : Fin d → Cube n),
    d ≤ Dbound →
    IsMultilinearForm T → IsSymmetricForm T → IsAlternatingForm T →
    (∀ xs : Fin 4 → Cube n,
      (∀ ν₁ ν₂ : Fin 4, ν₁ ≠ ν₂ → ∀ i : Fin n, ¬ (xs ν₁ i = true ∧ xs ν₂ i = true)) →
      (∀ ν j, dotF2 (D j) (xs ν) = false) →
      T xs = false) →
    ∃ (G P : Fin bRes → BoolOp n) (dG dP : Fin bRes → ℕ)
      (col : Fin cRes → Finset (Fin n)),
      (∀ ν, 1 ≤ dG ν ∧ 1 ≤ dP ν ∧ dG ν + dP ν ≤ 4 ∧
        HasDegLe (dG ν) (G ν) ∧ HasDegLe (dP ν) (P ν)) ∧
      ∀ xs : Fin 4 → Cube n,
        T xs = xor
          (finsetXor Finset.univ (fun ν => polar 4 (fun x => G ν x && P ν x) xs))
          (finsetXor Finset.univ (fun γ => polar 4 (fun x => elemSym 4 (fun i => if i ∈ col γ then x i else false)) xs)) := by
  classical
  let Color := Cube Dbound
  let L := Color × Fin 3
  refine ⟨Fintype.card L, Fintype.card Color, ?_⟩
  intro n T d D hd hm hs ha hzero
  let χ (i : Fin n) : Color := fun j => if h : j.val < d then D ⟨j.val, h⟩ i else false
  have hp : passes χ (formCoeff T) := by
    apply form_passes χ T hm hs
    intro π hi hc
    apply hzero
    · intro r s hrs i h
      have supp (t : Fin 4)
          (hx : vAdd (stdBasis (π (t, false))) (stdBasis (π (t, true))) i = true) :
          ∃ b, i = π (t, b) := by
        by_cases hh : i = π (t, false)
        · exact ⟨false, hh⟩
        · exact ⟨true, by simpa [vAdd, stdBasis, hh] using hx⟩
      obtain ⟨b, hb⟩ := supp _ h.1
      obtain ⟨b', hb'⟩ := supp _ h.2
      exact hrs (congrArg Prod.fst (hi (hb.symm.trans hb')))
    · intro r j
      have eq := congrFun (hc r) (⟨j.val, j.isLt.trans_le hd⟩ : Fin Dbound)
      have e : D j (π (r, false)) = D j (π (r, true)) := by simpa [χ, j.isLt] using eq
      simp [dotF2_vAdd_right, e]
  obtain ⟨p, hdeg, hcoeff⟩ := collect_terms χ (formCoeff T) (incidence_complete χ _ hp)
  let F : BoolOp n := fun x => finsetXor Finset.univ (fun l => productAt χ p l x)
  have hF : HasDegLe 4 F := by
    apply degree_finsetXor
    intro l _
    change HasDegLe 4 (fun x => symOn (4 - l.2.val) (fiber χ l.1) x && p l x)
    exact degree_mono (by have h := l.2.isLt; omega)
      (degree_mul (degree_symOn (4 - l.2.val) (fiber χ l.1)) (hdeg l))
  have eqT : T = polar 4 F := by
    apply alternating_ext_stdBasis hm (polar_isMultilinear hF) ha (polar_isAlternating F (by decide))
    intro idx hi
    let I : Four n := ⟨Finset.univ.image idx, by rw [Finset.card_image_of_injective _ hi]; simp⟩
    rw [polar_stdBasis_eq_anfCoeff hF idx hi]
    apply b2z_inj
    rw [← formCoeff_index T hs idx hi I rfl, hcoeff I]
    change _ = b2z (anfCoeff (fun x => finsetXor Finset.univ (fun l => productAt χ p l x)) I.val)
    rw [anfCoeff_finsetXor, b2z_finsetXor]
  let e := (Fintype.equivFin L).symm
  let ec := (Fintype.equivFin Color).symm
  let mask (c : Color) : Finset (Fin n) := if p (c, 0) vZero then fiber χ c else ∅
  have base (c : Color) : productAt χ p (c, 0) = symOn 4 (mask c) := by
    have hc : HasDegLe 0 (p (c, 0)) := hdeg (c, 0)
    have hconst (x : Cube n) : p (c, 0) x = p (c, 0) vZero := by
      have h := congrFun (rawDiff_deg_zero x hc) vZero
      have hz : xor (p (c, 0) x) (p (c, 0) vZero) = false := by
        simpa only [rawDiff, zero_vAdd] using h
      exact (by decide : ∀ a b : Bool, xor a b = false → a = b) _ _ hz
    funext x
    change (symOn 4 (fiber χ c) x && p (c, 0) x) = _
    rw [hconst]
    cases h : p (c, 0) vZero
    · have emptyLayer : (∅ : Finset (Fin n)).powersetCard 4 = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [mask, h, symOn_sum, emptyLayer]
    · simp [mask, h]
  let G (l : L) := symOn (4 - l.2.succ.val) (fiber χ l.1)
  let P (l : L) := p (l.1, l.2.succ)
  refine ⟨fun ν => G (e ν), fun ν => P (e ν), fun ν => 4 - (e ν).2.succ.val,
    fun ν => (e ν).2.succ.val, fun γ => mask (ec γ), ?_, ?_⟩
  · intro ν
    have h := (e ν).2.isLt
    refine ⟨?_, ?_, ?_, degree_symOn _ _, hdeg _⟩ <;> simp only [Fin.val_succ] <;> omega
  · intro xs
    rw [eqT]
    change polar 4 (fun x => finsetXor Finset.univ (fun l => productAt χ p l x)) xs = _
    rw [polar_finsetXor]
    apply b2z_inj
    simp only [b2z_xor, b2z_finsetXor]
    let v (l : Slots Color) := b2z (polar 4 (productAt χ p l) xs)
    change (∑ l : Slots Color, v l) =
      (∑ i, v ((e i).1, (e i).2.succ)) +
        ∑ i, b2z (polar 4 (symOn 4 (mask (ec i))) xs)
    rw [e.sum_comp (fun l : L => v (l.1, l.2.succ)),
      ec.sum_comp (fun c => b2z (polar 4 (symOn 4 (mask c)) xs))]
    have splitColor (c : Color) := Fin.sum_univ_succ (fun j : Fin 4 => v (c, j))
    simp only [Fintype.sum_prod_type, splitColor]
    rw [Finset.sum_add_distrib, add_comm]
    refine congrArg₂ (· + ·) (Fintype.sum_prod_type (fun l : L => v (l.1, l.2.succ))).symm ?_
    exact Finset.sum_congr rfl fun c _ => congrArg (fun op => b2z (polar 4 op xs)) (base c)

end

end PCSP45.Quartic
