module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.Examples.Common

@[expose] public section

/-!
# Proposition 7.1 (`prop:q`): The Quintic `Q_N = z + e_3 + e_5`

Proves `PropQuinticQStmt` unconditionally:
- For `N ≡ 4 mod 8`: `Q_N` is pinned, has exact degree 5 for `N ≥ 12`, has width 2 (via binary OR),
  and misses width 3 (because the gate's interchangeability class has size ≤ 2 in every minor).
- `QuinticQFamily` satisfies ordinary one-arrow choice with list bound `18` (at most 9
  interchangeability classes, marking all classes of size ≤ 2).
-/

namespace PCSP45.Examples.QuinticQ

open PCSP45.SpecGate PCSP45.Contracts PCSP45.Examples.Common

/-- Indicator `ψ(s) = e_3(s) + e_5(s) mod 2` on `ZMod 8` (supported on `3, 5`). -/
def psiZ8 (s : ZMod 8) : Bool :=
  decide (s = 3 ∨ s = 5)

/-- Complement-pair signature `v(s) = 2 ψ(s) + ψ(4 - s) ∈ Fin 4`. -/
def sigQ (s : ZMod 8) : Nat :=
  2 * (psiZ8 s).toNat + (psiZ8 (4 - s)).toNat

theorem elemSym35_eq_psiZ8 {n : ℕ} (x : Cube n) :
    xor (elemSym 3 x) (elemSym 5 x) = psiZ8 ((wt x : ℕ) : ZMod 8) := by
  unfold elemSym
  rw [choose_mod2_mod8 (by omega : 3 < 8) (wt x), choose_mod2_mod8 (by omega : 5 < 8) (wt x)]
  have hcast : ((wt x : ℕ) : ZMod 8) = ((wt x % 8 : ℕ) : ZMod 8) := by
    rw [ZMod.natCast_mod]
  rw [hcast]
  have hlt : wt x % 8 < 8 := Nat.mod_lt _ (by omega)
  generalize wt x % 8 = r at hlt
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Bucket residue representation of a minor of `quinticQ N`. -/
def bucketRes {N p : ℕ} (π : Fin (N + 1) → Fin p) (j : Fin p) : ZMod 8 :=
  ((Finset.univ.filter (fun i : Fin N => π i.succ = j)).card : ZMod 8)

theorem sum_bucketRes {N p : ℕ} (π : Fin (N + 1) → Fin p) :
    (∑ j : Fin p, bucketRes π j) = (N : ZMod 8) := by
  unfold bucketRes
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

theorem minor_quinticQ_eval {N p : ℕ} (π : Fin (N + 1) → Fin p) (y : Cube p) :
    minor (quinticQ N) π y =
      xor (y (π 0)) (psiZ8 (∑ j : Fin p, if y j then bucketRes π j else 0)) := by
  unfold minor quinticQ
  rw [elemSym35_eq_psiZ8]
  congr 2
  unfold wt bucketRes
  have hcard : (Finset.univ.filter (fun i : Fin N => y (π i.succ) = true)).card =
      ∑ j : Fin p, if y j = true then (Finset.univ.filter (fun i : Fin N => π i.succ = j)).card else 0 := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext i
    simp
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  cases y j <;> simp

/-- Pure-kernel check: no 3 residues `(h, a, b)` in `ZMod 8` allow the gate and two companions
to be pairwise interchangeable. -/
private theorem sigQ_no_triple :
    ∀ h a b : ZMod 8,
      ¬ (sigQ a = sigQ h ^^^ 3 ∧ sigQ b = sigQ h ^^^ 3 ∧ sigQ (a + b) = sigQ (h + a) ^^^ 3) := by
  decide

private theorem minor_quinticQ_eval_indSet {N p : ℕ} (π : Fin (N + 1) → Fin p) (S : Finset (Fin p)) :
    minor (quinticQ N) π (indSet S) =
      xor (decide (π 0 ∈ S)) (psiZ8 (∑ j ∈ S, bucketRes π j)) := by
  rw [minor_quinticQ_eval]
  congr 2
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp [indSet]

private theorem minor_quinticQ_eval_compl {N p : ℕ} (hN : N % 8 = 4)
    (π : Fin (N + 1) → Fin p) (S : Finset (Fin p)) :
    minor (quinticQ N) π (vAdd (indSet S) vOne) =
      xor (!(decide (π 0 ∈ S))) (psiZ8 (4 - ∑ j ∈ S, bucketRes π j)) := by
  rw [minor_quinticQ_eval]
  have hgate : vAdd (indSet S) vOne (π 0) = !(decide (π 0 ∈ S)) := by
    simp [vAdd, vOne, indSet]
  rw [hgate]
  congr 2
  have hsum : (∑ j : Fin p, if vAdd (indSet S) vOne j = true then bucketRes π j else 0) +
      (∑ j ∈ S, bucketRes π j) = 4 := by
    have h1 : (∑ j : Fin p, if vAdd (indSet S) vOne j = true then bucketRes π j else 0) =
        ∑ j ∈ Finset.univ \ S, bucketRes π j := by
      rw [← Finset.sum_filter]
      congr 1
      ext j; simp [vAdd, vOne, indSet]
    rw [h1, Finset.sum_sdiff (Finset.subset_univ S), sum_bucketRes]
    rw [← ZMod.natCast_mod, hN]
    rfl
  exact eq_sub_of_add_eq hsum

private theorem sigQ_eq_of_interchange {N p : ℕ} (hN : N % 8 = 4)
    (π : Fin (N + 1) → Fin p) (S₁ S₂ : Finset (Fin p))
    (h1 : minor (quinticQ N) π (indSet S₁) = minor (quinticQ N) π (indSet S₂))
    (h2 : minor (quinticQ N) π (vAdd (indSet S₁) vOne) = minor (quinticQ N) π (vAdd (indSet S₂) vOne))
    (hg1 : π 0 ∈ S₁) (hg2 : π 0 ∉ S₂) :
    sigQ (∑ j ∈ S₂, bucketRes π j) = sigQ (∑ j ∈ S₁, bucketRes π j) ^^^ 3 := by
  rw [minor_quinticQ_eval_indSet, minor_quinticQ_eval_indSet] at h1
  rw [minor_quinticQ_eval_compl hN, minor_quinticQ_eval_compl hN] at h2
  simp only [hg1, hg2, decide_true, decide_false, Bool.not_true, Bool.not_false] at h1 h2
  unfold sigQ
  generalize psiZ8 (∑ j ∈ S₁, bucketRes π j) = p1 at h1 ⊢
  generalize psiZ8 (∑ j ∈ S₂, bucketRes π j) = p2 at h1 ⊢
  generalize psiZ8 (4 - ∑ j ∈ S₁, bucketRes π j) = q1 at h2 ⊢
  generalize psiZ8 (4 - ∑ j ∈ S₂, bucketRes π j) = q2 at h2 ⊢
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp_all

/-- In EVERY minor of `quinticQ N` (`N % 8 = 4`), the interchangeability class of `π 0`
has cardinality at most 2. -/
theorem gate_class_card_le_two {N p : ℕ} (hN : N % 8 = 4) (π : Fin (N + 1) → Fin p)
    [DecidablePred (fun j : Fin p => Interchangeable (minor (quinticQ N) π) (π 0) j)] :
    (Finset.univ.filter (fun j : Fin p => Interchangeable (minor (quinticQ N) π) (π 0) j)).card ≤ 2 := by
  set C := Finset.univ.filter (fun j : Fin p => Interchangeable (minor (quinticQ N) π) (π 0) j)
  by_contra hgt
  have h3 : 3 ≤ C.card := by omega
  have hgC : π 0 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, interchangeable_refl _ _⟩
  have h2 : 2 ≤ (C.erase (π 0)).card := by
    rw [Finset.card_erase_of_mem hgC]; omega
  obtain ⟨c1, hc1, c2, hc2, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < (C.erase (π 0)).card)
  have hc1_ne : c1 ≠ π 0 := (Finset.mem_erase.mp hc1).1
  have hc2_ne : c2 ≠ π 0 := (Finset.mem_erase.mp hc2).1
  have hint1 : Interchangeable (minor (quinticQ N) π) (π 0) c1 :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp hc1).2).2
  have hint2 : Interchangeable (minor (quinticQ N) π) (π 0) c2 :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp hc2).2).2
  have hswap_sing : ∀ c : Fin p, swapCoord (π 0) c (indSet {π 0}) = indSet {c} := fun c => by
    funext i
    simp only [swapCoord, swapIdx, indSet, Finset.mem_singleton]
    by_cases h1 : i = π 0
    · subst h1; by_cases h2 : π 0 = c <;> simp [h2, Ne.symm]
    · by_cases h2 : i = c <;> simp [h1, h2]
  have hswap_compl : ∀ (a b : Fin p) (S : Finset (Fin p)),
      swapCoord a b (vAdd (indSet S) vOne) = vAdd (swapCoord a b (indSet S)) vOne := fun a b S => by
    funext i; simp [swapCoord, vAdd, vOne]
  have hs1 : sigQ (bucketRes π c1) = sigQ (bucketRes π (π 0)) ^^^ 3 := by
    have h := sigQ_eq_of_interchange hN π {π 0} {c1}
      (by rw [← hswap_sing c1, hint1])
      (by rw [← hswap_sing c1, ← hswap_compl, hint1])
      (Finset.mem_singleton_self _) (by simp [hc1_ne.symm])
    simpa using h
  have hs2 : sigQ (bucketRes π c2) = sigQ (bucketRes π (π 0)) ^^^ 3 := by
    have h := sigQ_eq_of_interchange hN π {π 0} {c2}
      (by rw [← hswap_sing c2, hint2])
      (by rw [← hswap_sing c2, ← hswap_compl, hint2])
      (Finset.mem_singleton_self _) (by simp [hc2_ne.symm])
    simpa using h
  have hswap_pair : swapCoord (π 0) c2 (indSet {π 0, c1}) = indSet {c1, c2} := by
    funext i
    simp only [swapCoord, swapIdx, indSet, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : i = π 0
    · rw [h1]; simp [hc1_ne.symm, hc2_ne, hc2_ne.symm, hc12.symm]
    · by_cases h2 : i = c2
      · rw [h2]; simp
      · simp [h1, h2]
  have hs12 : sigQ (bucketRes π c1 + bucketRes π c2) =
      sigQ (bucketRes π (π 0) + bucketRes π c1) ^^^ 3 := by
    have h := sigQ_eq_of_interchange hN π {π 0, c1} {c1, c2}
      (by rw [← hswap_pair, hint2])
      (by rw [← hswap_pair, ← hswap_compl, hint2])
      (Finset.mem_insert_self _ _) (by simp [hc1_ne.symm, hc2_ne.symm])
    rw [Finset.sum_pair hc1_ne.symm, Finset.sum_pair hc12] at h
    exact h
  exact sigQ_no_triple (bucketRes π (π 0)) (bucketRes π c1) (bucketRes π c2) ⟨hs1, hs2, hs12⟩

theorem quinticQ_isPinned {N : ℕ} (hN : N % 8 = 4) : IsPinned (quinticQ N) := by
  refine ⟨?_, ?_⟩
  · unfold quinticQ elemSym
    have h0 : wt (fun _ : Fin N => false) = 0 := by simp [wt]
    simp [vZero, h0]
  · unfold quinticQ vOne
    rw [elemSym35_eq_psiZ8]
    have hNwt : wt (fun _ : Fin N => true) = N := by simp [wt]
    rw [hNwt, ← ZMod.natCast_mod, hN]
    decide

theorem quinticQ_hasExactDeg5 {N : ℕ} (hN : 12 ≤ N) : HasExactDeg 5 (quinticQ N) := by
  have hdeg_le : HasDegLe 5 (quinticQ N) := by
    unfold quinticQ
    apply hasDegLe_xor
    · exact hasDegLe_mono (hasDegLe_coord (0 : Fin (N + 1))) (by omega)
    · apply hasDegLe_xor
      · exact hasDegLe_mono (hasDegLe_minor (hasDegLe_elemSym 3) Fin.succ) (by omega)
      · exact hasDegLe_minor (hasDegLe_elemSym 5) Fin.succ
  refine ⟨hdeg_le, ?_⟩
  let S : Finset (Fin (N + 1)) :=
    (Finset.univ.filter (fun i : Fin N => i.val < 5)).map ⟨Fin.succ, Fin.succ_injective N⟩
  have hScard : S.card = 5 := by
    rw [Finset.card_map]
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin 5)))
      (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
        Fin.ext rfl⟩)).trans (by simp)
  have h0S : (0 : Fin (N + 1)) ∉ S := by simp [S]
  have htail : tailSet S = Finset.univ.filter (fun i : Fin N => i.val < 5) := by
    ext i; simp [S, tailSet]
  refine ⟨S, hScard, ?_⟩
  rw [anfCoeff_notMem_zero (quinticQ N) h0S]
  have hsect : sectOp false (quinticQ N) = fun x : Cube N => xor (elemSym 3 x) (elemSym 5 x) := by
    funext x; simp [sectOp, quinticQ, consCube]
  rw [hsect, anfCoeff_xor, anfCoeff_elemSym, anfCoeff_elemSym, htail]
  have htc : (Finset.univ.filter (fun i : Fin N => i.val < 5)).card = 5 := by
    rw [← htail, card_tailSet_of_notMem h0S, hScard]
  simp [htc]

theorem quinticQ_hasWidth2 {N : ℕ} (hN : N % 8 = 4) :
    ∃ π : Fin (N + 1) → Fin 5, IsBlockSym 2 (minor (quinticQ N) π) := by
  let π : Fin (N + 1) → Fin 5 := fun i =>
    if i.val = 0 then 0
    else if i.val = 1 then 0
    else if i.val ≤ 4 then 1
    else 0
  refine ⟨π, ?_⟩
  have h3card : (Finset.univ.filter (fun i : Fin N => 1 ≤ i.val ∧ i.val ≤ 3)).card = 3 := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin 3)))
      (fun i hi => ⟨i.val - 1, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have := (Finset.mem_filter.mp ha).2
        have := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j _ => ⟨⟨j.val + 1, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.isLt; dsimp; omega⟩,
        Fin.ext (by dsimp)⟩)).trans (by simp)
  have hres0 : bucketRes π 0 = 1 := by
    unfold bucketRes
    have hcard : (Finset.univ.filter (fun i : Fin N => π i.succ = 0)).card = N - 3 := by
      have hcomp : Finset.univ.filter (fun i : Fin N => π i.succ = 0) =
          Finset.univ \ Finset.univ.filter (fun i : Fin N => 1 ≤ i.val ∧ i.val ≤ 3) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, π, Fin.val_succ]
        by_cases h1 : i.val = 0
        · simp [h1]
        · by_cases h2 : i.val ≤ 3
          · have h2' : i.val + 1 ≤ 4 := by omega
            simp [h1, h2']
            omega
          · have h2' : ¬ i.val + 1 ≤ 4 := by omega
            simp [h1, h2']
            omega
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, h3card]
    rw [hcard, ← ZMod.natCast_mod]
    have hmod : (N - 3) % 8 = 1 := by omega
    rw [hmod]; rfl
  have hres1 : bucketRes π 1 = 3 := by
    unfold bucketRes
    have hcard : (Finset.univ.filter (fun i : Fin N => π i.succ = 1)).card = 3 := by
      have hEq : Finset.univ.filter (fun i : Fin N => π i.succ = 1) =
          Finset.univ.filter (fun i : Fin N => 1 ≤ i.val ∧ i.val ≤ 3) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, Fin.val_succ]
        by_cases h1 : i.val = 0
        · simp [h1]
        · by_cases h2 : i.val ≤ 3
          · have h2' : i.val + 1 ≤ 4 := by omega
            simp [h1, h2']
            omega
          · have h2' : ¬ i.val + 1 ≤ 4 := by omega
            simp [h1, h2']
            omega
      rw [hEq, h3card]
    rw [hcard]; rfl
  have hres_other : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → bucketRes π j = 0 := by
    intro j hj0 hj1
    unfold bucketRes
    have hemp : Finset.univ.filter (fun i : Fin N => π i.succ = j) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, π]
      split_ifs <;> intro heq <;> subst heq <;> simp_all
    rw [hemp]; rfl
  have heval : ∀ y : Cube 5, minor (quinticQ N) π y = (y 0 || y 1) := by
    intro y
    rw [minor_quinticQ_eval]
    have hgate : π 0 = 0 := by simp [π]
    have hsum : (∑ j : Fin 5, if y j = true then bucketRes π j else 0) =
        (if y 0 then (1 : ZMod 8) else 0) + (if y 1 then (3 : ZMod 8) else 0) := by
      rw [Fin.sum_univ_five]
      rw [hres0, hres1, hres_other 2 (by decide) (by decide),
          hres_other 3 (by decide) (by decide), hres_other 4 (by decide) (by decide)]
      simp
    rw [hgate, hsum]
    cases y 0 <;> cases y 1 <;> decide
  intro x y hL _
  rw [heval x, heval y]
  have hwt : ∀ z : Cube 5, widthLeftWt 2 z = (z 0).toNat + (z 1).toNat := by
    intro z
    unfold widthLeftWt
    have hEq : Finset.univ.filter (fun i : Fin 5 => i.val < 2 ∧ z i = true) =
        ({0, 1} : Finset (Fin 5)).filter (fun i => z i = true) := by
      ext i; fin_cases i <;> simp
    rw [hEq]
    cases h0 : z 0 <;> cases h1 : z 1 <;> simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]
  rw [hwt x, hwt y] at hL
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp_all

theorem quinticQ_noWidth3 {N : ℕ} (hN : N % 8 = 4) (π : Fin (N + 1) → Fin 7) :
    ¬ IsBlockSym 3 (minor (quinticQ N) π) := by
  classical
  intro hsym
  have hcard := gate_class_card_le_two hN π
  have hblock_inter : ∀ a b : Fin 7, ((a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val)) →
      Interchangeable (minor (quinticQ N) π) a b := by
    intro a b hab x
    apply hsym
    · unfold widthLeftWt
      refine Finset.card_bij (fun i _ => swapIdx a b i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨?_, hi.2⟩
        unfold swapIdx; split_ifs <;> rcases hab with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · intro i₁ _ i₂ _ h
        have := congrArg (swapIdx a b) h; simpa [swapIdx_invol] using this
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨swapIdx a b j, ?_, swapIdx_invol a b j⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, by rw [swapCoord, swapIdx_invol]; exact hj.2⟩
        unfold swapIdx; split_ifs <;> rcases hab with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · unfold widthRightWt
      refine Finset.card_bij (fun i _ => swapIdx a b i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨?_, hi.2⟩
        unfold swapIdx; split_ifs <;> rcases hab with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · intro i₁ _ i₂ _ h
        have := congrArg (swapIdx a b) h; simpa [swapIdx_invol] using this
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨swapIdx a b j, ?_, swapIdx_invol a b j⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, by rw [swapCoord, swapIdx_invol]; exact hj.2⟩
        unfold swapIdx; split_ifs <;> rcases hab with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  by_cases hg : (π 0).val < 3
  · have hsub : ({0, 1, 2} : Finset (Fin 7)) ⊆
        Finset.univ.filter (fun j : Fin 7 => Interchangeable (minor (quinticQ N) π) (π 0) j) := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hblock_inter (π 0) j (Or.inl ⟨hg, ?_⟩)⟩
      fin_cases j <;> simp at hj ⊢
    have h3 : 3 ≤ (Finset.univ.filter (fun j : Fin 7 => Interchangeable (minor (quinticQ N) π) (π 0) j)).card :=
      le_trans (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 7)).card) (Finset.card_le_card hsub)
    omega
  · have hsub : ({3, 4, 5, 6} : Finset (Fin 7)) ⊆
        Finset.univ.filter (fun j : Fin 7 => Interchangeable (minor (quinticQ N) π) (π 0) j) := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hblock_inter (π 0) j (Or.inr ⟨by omega, ?_⟩)⟩
      fin_cases j <;> simp at hj ⊢
    have h4 : 4 ≤ (Finset.univ.filter (fun j : Fin 7 => Interchangeable (minor (quinticQ N) π) (π 0) j)).card :=
      le_trans (by decide : 4 ≤ ({3, 4, 5, 6} : Finset (Fin 7)).card) (Finset.card_le_card hsub)
    omega

theorem quinticQ_oneArrowChoice : HasOrdinaryOneArrowChoice QuinticQFamily 18 := by
  classical
  let I : CoordLists := fun n f =>
    Finset.univ.filter (fun a : Fin n =>
      (Finset.univ.filter (fun b : Fin n => Interchangeable f a b)).card ≤ 2)
  refine ⟨I, ?_, ?_⟩
  · intro p g ⟨_, N, _, π, hπ⟩
    subst hπ
    -- Color each slot by `none` (gate) or `some (bucketRes π j)` (9 colors total).
    let color : Fin p → Option (ZMod 8) := fun j =>
      if j = π 0 then none else some (bucketRes π j)
    have hcolor_inter : ∀ a b : Fin p, color a = color b →
        Interchangeable (minor (quinticQ N) π) a b := by
      intro a b hab x
      by_cases ha : a = π 0
      · subst ha
        have hb : b = π 0 := by
          by_contra hne; simp [color, hne] at hab
        subst hb; rw [swapCoord_self]
      · have hb : b ≠ π 0 := by
          intro h; simp [color, ha, h] at hab
        have hres : bucketRes π a = bucketRes π b := by
          simpa [color, ha, hb] using hab
        rw [minor_quinticQ_eval, minor_quinticQ_eval]
        have hgate : swapCoord a b x (π 0) = x (π 0) := by
          simp [swapCoord, swapIdx, Ne.symm ha, Ne.symm hb]
        rw [hgate]
        congr 2
        refine Fintype.sum_equiv
          (Equiv.mk (swapIdx a b) (swapIdx a b) (swapIdx_invol a b) (swapIdx_invol a b)) _ _ ?_
        intro j
        by_cases hja : j = a
        · subst hja; simp [swapCoord, swapIdx, hres]
        · by_cases hjb : j = b
          · subst hjb; simp [swapCoord, swapIdx, hja, hres]
          · simp [swapCoord, swapIdx, hja, hjb]
    -- Every fiber of `color` hitting `I p _` has size ≤ 2.
    have hfiber_le : ∀ c : Option (ZMod 8),
        ((I p (minor (quinticQ N) π)).filter (fun j => color j = c)).card ≤ 2 := by
      intro c
      by_cases hemp : ((I p (minor (quinticQ N) π)).filter (fun j => color j = c)).Nonempty
      · obtain ⟨a, ha⟩ := hemp
        have haI := (Finset.mem_filter.mp ha).1
        have haC := (Finset.mem_filter.mp ha).2
        have haCard : (Finset.univ.filter (fun b : Fin p => Interchangeable (minor (quinticQ N) π) a b)).card ≤ 2 :=
          (Finset.mem_filter.mp haI).2
        have hsub : (I p (minor (quinticQ N) π)).filter (fun j => color j = c) ⊆
            Finset.univ.filter (fun b : Fin p => Interchangeable (minor (quinticQ N) π) a b) := by
          intro j hj
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hcolor_inter a j (haC.trans (Finset.mem_filter.mp hj).2.symm)⟩
        exact le_trans (Finset.card_le_card hsub) haCard
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
    have htotal : (I p (minor (quinticQ N) π)).card =
        ∑ c : Option (ZMod 8), ((I p (minor (quinticQ N) π)).filter (fun j => color j = c)).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
    rw [htotal]
    calc ∑ c : Option (ZMod 8), ((I p (minor (quinticQ N) π)).filter (fun j => color j = c)).card
        ≤ ∑ _c : Option (ZMod 8), 2 := Finset.sum_le_sum (fun c _ => hfiber_le c)
      _ = 18 := by simp [Fintype.card_option]
  · intro n p f g σ hf _ hfg
    rcases hf with ⟨_, _, hN, π, rfl⟩
    refine ⟨π 0, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, gate_class_card_le_two hN π⟩
    · rw [← hfg, minor_comp]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, gate_class_card_le_two hN (σ ∘ π)⟩

/-- **Proposition 7.1 (`prop:q`)**: Complete unconditional proof of `PropQuinticQStmt`. -/
theorem prop_quintic_q : PropQuinticQStmt :=
  ⟨fun _ hN =>
    ⟨quinticQ_isPinned hN,
     quinticQ_hasExactDeg5,
     quinticQ_hasWidth2 hN,
     quinticQ_noWidth3 hN⟩,
   quinticQ_oneArrowChoice⟩

end PCSP45.Examples.QuinticQ
