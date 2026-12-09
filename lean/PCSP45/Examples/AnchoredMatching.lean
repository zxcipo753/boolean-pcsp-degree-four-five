module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.Examples.Common

@[expose] public section

/-!
# Theorem 8.1 (`th:wall`): The Anchored Matching Obstruction

Proves `ThAnchoredMatchingStmt` unconditionally:
1. Essential partition rank of `anchoredMatchingBinForm m` is at least `m` (from the disjoint
   `I_m` restriction and Lovett's inequality `ar ≤ pr` in `PCSP45.Examples.Common`).
2. No symmetric complement-respecting Boolean anchor `t` makes `anchoredMatching m (t y) (y ∘ π)`
   symmetric modulo 4 on an odd number `r ≥ 5` of slots.
3. No two-block-symmetric complement-respecting Boolean anchor `t` makes the table two-block
   symmetric on `(m', n')` with `m' ≥ 4, n' ≥ 2` when `π 0` lies in the `m'`-block.
-/

namespace PCSP45.Examples.AnchoredMatching

open PCSP45.SpecGate PCSP45.Contracts PCSP45.Examples.Common

/-! ## Part 1: Essential Partition Rank ≥ m -/

theorem anchoredMatchingBinForm_isMultilinear (m : ℕ) :
    IsMultilinearForm (anchoredMatchingBinForm m) := by
  intro ν x u v
  unfold anchoredMatchingBinForm
  rw [← finsetXor_xor]
  refine finsetXor_congr rfl (fun i _ => ?_)
  let p1 : Fin (1 + 2 * m) := ⟨1 + 2 * i.val, by omega⟩
  let p2 : Fin (1 + 2 * m) := ⟨2 + 2 * i.val, by omega⟩
  fin_cases ν
  · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    change xor ((u p1 ^^ v p1) && x 1 p2) ((u p2 ^^ v p2) && x 1 p1) =
      xor (xor (u p1 && x 1 p2) (u p2 && x 1 p1)) (xor (v p1 && x 1 p2) (v p2 && x 1 p1))
    cases u p1 <;> cases v p1 <;> cases u p2 <;> cases v p2 <;> cases x 1 p1 <;> cases x 1 p2 <;> rfl
  · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    change xor (x 0 p1 && (u p2 ^^ v p2)) (x 0 p2 && (u p1 ^^ v p1)) =
      xor (xor (x 0 p1 && u p2) (x 0 p2 && u p1)) (xor (x 0 p1 && v p2) (x 0 p2 && v p1))
    cases x 0 p1 <;> cases x 0 p2 <;> cases u p1 <;> cases v p1 <;> cases u p2 <;> cases v p2 <;> rfl

theorem anchoredMatching_essentialPR_ge (m r : ℕ) (hr : r < m) :
    ¬ HasEssentialPRLe r (anchoredMatchingBinForm m) := by
  intro hepr
  let emb : (ν : Fin 2) → Fin m → Fin (1 + 2 * m) := fun ν i =>
    if ν = 0 then ⟨1 + 2 * i.val, by omega⟩ else ⟨2 + 2 * i.val, by omega⟩
  have hdisj : ∀ ν₁ ν₂ : Fin 2, ν₁ ≠ ν₂ → ∀ j₁ j₂ : Fin m, emb ν₁ j₁ ≠ emb ν₂ j₂ := by
    intro ν₁ ν₂ hne j₁ j₂ hEq
    have hv := congrArg Fin.val hEq
    fin_cases ν₁ <;> fin_cases ν₂
    · exact hne rfl
    · change 1 + 2 * j₁.val = 2 + 2 * j₂.val at hv; omega
    · change 2 + 2 * j₁.val = 1 + 2 * j₂.val at hv; omega
    · exact hne rfl
  have hpr := hasPartitionRankLe_restrictTensor_of_essential
    (anchoredMatchingBinForm_isMultilinear m) emb hdisj hepr
  have hEq : restrictTensor (anchoredMatchingBinForm m) emb = diagTensor 2 m := by
    funext x
    unfold restrictTensor anchoredMatchingBinForm diagTensor
    refine finsetXor_congr rfl (fun i _ => ?_)
    let p1 : Fin (1 + 2 * m) := ⟨1 + 2 * i.val, by omega⟩
    let p2 : Fin (1 + 2 * m) := ⟨2 + 2 * i.val, by omega⟩
    have h01 : finsetXor Finset.univ (fun j : Fin m => if emb 0 j = p1 then x 0 j else false) = x 0 i := by
      rw [finsetXor_subset_of_zero (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))]
      · rw [finsetXor_singleton]; simp [emb, p1]
      · intro j _ hj
        have hne : j ≠ i := Finset.notMem_singleton.mp hj
        have hne' : emb 0 j ≠ p1 := fun heq => hne (Fin.ext (by
          have hv := congrArg Fin.val heq; change 1 + 2 * j.val = 1 + 2 * i.val at hv; omega))
        simp [hne']
    have h12 : finsetXor Finset.univ (fun j : Fin m => if emb 1 j = p2 then x 1 j else false) = x 1 i := by
      rw [finsetXor_subset_of_zero (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))]
      · rw [finsetXor_singleton]; simp [emb, p2]
      · intro j _ hj
        have hne : j ≠ i := Finset.notMem_singleton.mp hj
        have hne' : emb 1 j ≠ p2 := fun heq => hne (Fin.ext (by
          have hv := congrArg Fin.val heq; change 2 + 2 * j.val = 2 + 2 * i.val at hv; omega))
        simp [hne']
    have h02 : finsetXor Finset.univ (fun j : Fin m => if emb 0 j = p2 then x 0 j else false) = false := by
      rw [finsetXor_congr rfl (g := fun _ => false) (fun j _ => by
        have hne' : emb 0 j ≠ p2 := fun heq => by
          have hv := congrArg Fin.val heq; change 1 + 2 * j.val = 2 + 2 * i.val at hv; omega
        simp [hne'])]
      exact finsetXor_const_false _
    have h11 : finsetXor Finset.univ (fun j : Fin m => if emb 1 j = p1 then x 1 j else false) = false := by
      rw [finsetXor_congr rfl (g := fun _ => false) (fun j _ => by
        have hne' : emb 1 j ≠ p1 := fun heq => by
          have hv := congrArg Fin.val heq; change 2 + 2 * j.val = 1 + 2 * i.val at hv; omega
        simp [hne'])]
      exact finsetXor_const_false _
    change xor
      (finsetXor Finset.univ (fun j : Fin m => if emb 0 j = p1 then x 0 j else false) &&
       finsetXor Finset.univ (fun j : Fin m => if emb 1 j = p2 then x 1 j else false))
      (finsetXor Finset.univ (fun j : Fin m => if emb 0 j = p2 then x 0 j else false) &&
       finsetXor Finset.univ (fun j : Fin m => if emb 1 j = p1 then x 1 j else false)) =
      decide (∀ ν : Fin 2, x ν i = true)
    rw [h01, h12, h02, h11]
    simp only [Bool.false_and, bool_xor_false]
    cases hx0 : x 0 i <;> cases hx1 : x 1 i <;> simp only [Bool.false_and, Bool.true_and]
    · symm; rw [decide_eq_false_iff_not]; intro h; have := h 0; simp [hx0] at this
    · symm; rw [decide_eq_false_iff_not]; intro h; have := h 0; simp [hx0] at this
    · symm; rw [decide_eq_false_iff_not]; intro h; have := h 1; simp [hx1] at this
    · symm; rw [decide_eq_true_iff]; intro ν; fin_cases ν <;> simp [hx0, hx1]
  rw [hEq] at hpr
  apply diagTensor_not_hasPartitionRankLe (s := 2) (m := m) (r := r) (by omega) _ hpr
  have hbase : ((2 : ℤ) ^ 2 - 2) = 2 := by norm_num
  rw [hbase, ← pow_add]
  have hlt : r + m < 2 * m := by omega
  exact pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) hlt

/-! ## Parts 2 & 3: Mod-4 Affine Difference & Three-Term AP Obstruction -/

/-- An arithmetic progression of length 3 in `ZMod 4` contained in `{0, 1}` must be constant. -/
private theorem zmod4_ap3_const (c d : ZMod 4)
    (h0 : c = 0 ∨ c = 1)
    (h1 : c + d = 0 ∨ c + d = 1)
    (h2 : c + 2 * d = 0 ∨ c + 2 * d = 1) : d = 0 := by
  revert c d h0 h1 h2
  decide

private def boolZ4 (b : Bool) : ZMod 4 := if b then 1 else 0

private theorem boolZ4_mem (b : Bool) : boolZ4 b = 0 ∨ boolZ4 b = 1 := by
  cases b <;> simp [boolZ4]

private theorem boolZ4_not_ne (b : Bool) : boolZ4 (!b) ≠ boolZ4 b := by
  cases b <;> decide

/-- Edge contribution difference between `update w g true` and `update w h true`
when `w g = false ∧ w h = false` and `g ≠ h`. -/
private def edgeDiffConst {p : ℕ} (g h a b : Fin p) : ZMod 4 :=
  (if a = h ∧ b = h then 1 else 0) - (if a = g ∧ b = g then 1 else 0)

private def edgeDiffLin {p : ℕ} (g h a b k : Fin p) : ZMod 4 :=
  (if (a = h ∧ b = k) ∨ (b = h ∧ a = k) then 1 else 0) -
  (if (a = g ∧ b = k) ∨ (b = g ∧ a = k) then 1 else 0)

private theorem edge_diff_eq {p : ℕ} (g h a b : Fin p) (hgh : g ≠ h)
    (w : Cube p) (hwg : w g = false) (hwh : w h = false) :
    (if Function.update w h true a = true ∧ Function.update w h true b = true then (1 : ZMod 4) else 0) -
    (if Function.update w g true a = true ∧ Function.update w g true b = true then (1 : ZMod 4) else 0) =
    edgeDiffConst g h a b +
      ∑ k : Fin p, if k ≠ g ∧ k ≠ h ∧ w k = true then edgeDiffLin g h a b k else 0 := by
  have hsingle : ∀ (u : Fin p),
      (∑ k : Fin p, if k ≠ g ∧ k ≠ h ∧ w k = true then
        (if (a = u ∧ b = k) ∨ (b = u ∧ a = k) then (1 : ZMod 4) else 0) else 0) =
      (if a = u ∧ b ≠ g ∧ b ≠ h ∧ w b = true then (1 : ZMod 4) else 0) +
      (if b = u ∧ a ≠ g ∧ a ≠ h ∧ w a = true ∧ a ≠ b then (1 : ZMod 4) else 0) := by
    intro u
    by_cases hab : a = b
    · subst hab
      have h1 : (∑ k : Fin p, if k ≠ g ∧ k ≠ h ∧ w k = true then
          (if (a = u ∧ a = k) ∨ (a = u ∧ a = k) then (1 : ZMod 4) else 0) else 0) =
          if a = u ∧ a ≠ g ∧ a ≠ h ∧ w a = true then (1 : ZMod 4) else 0 := by
        rw [Finset.sum_eq_single a]
        · by_cases hcond : a ≠ g ∧ a ≠ h ∧ w a = true <;> by_cases hau : a = u <;> simp [hcond, hau]
        · intro k _ hka
          by_cases hcond : k ≠ g ∧ k ≠ h ∧ w k = true <;> simp [hcond, Ne.symm hka]
        · intro ha'; exact absurd (Finset.mem_univ a) ha'
      simpa using h1
    · have hpair : ∀ k : Fin p,
          (if k ≠ g ∧ k ≠ h ∧ w k = true then
            (if (a = u ∧ b = k) ∨ (b = u ∧ a = k) then (1 : ZMod 4) else 0) else 0) =
          (if k = b ∧ a = u ∧ b ≠ g ∧ b ≠ h ∧ w b = true then (1 : ZMod 4) else 0) +
          (if k = a ∧ b = u ∧ a ≠ g ∧ a ≠ h ∧ w a = true then (1 : ZMod 4) else 0) := by
        intro k
        by_cases hkb : k = b
        · rw [hkb]
          split_ifs <;> simp_all
        · by_cases hka : k = a
          · rw [hka]
            split_ifs <;> simp_all
          · by_cases hcond : k ≠ g ∧ k ≠ h ∧ w k = true <;>
              simp [hcond, Ne.symm hka, Ne.symm hkb, hka, hkb]
      rw [Finset.sum_congr rfl (fun k _ => hpair k), Finset.sum_add_distrib]
      have hs1 : (∑ k : Fin p, if k = b ∧ a = u ∧ b ≠ g ∧ b ≠ h ∧ w b = true then (1 : ZMod 4) else 0) =
          if a = u ∧ b ≠ g ∧ b ≠ h ∧ w b = true then (1 : ZMod 4) else 0 := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hkb; simp [hkb]
        · intro hb'; exact absurd (Finset.mem_univ b) hb'
      have hs2 : (∑ k : Fin p, if k = a ∧ b = u ∧ a ≠ g ∧ a ≠ h ∧ w a = true then (1 : ZMod 4) else 0) =
          if b = u ∧ a ≠ g ∧ a ≠ h ∧ w a = true then (1 : ZMod 4) else 0 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hka; simp [hka]
        · intro ha'; exact absurd (Finset.mem_univ a) ha'
      rw [hs1, hs2]
      simp [hab]
  have hsum_split :
      (∑ k : Fin p, if k ≠ g ∧ k ≠ h ∧ w k = true then edgeDiffLin g h a b k else 0) =
      (∑ k : Fin p, if k ≠ g ∧ k ≠ h ∧ w k = true then
        (if (a = h ∧ b = k) ∨ (b = h ∧ a = k) then (1 : ZMod 4) else 0) else 0) -
      (∑ k : Fin p, if k ≠ g ∧ k ≠ h ∧ w k = true then
        (if (a = g ∧ b = k) ∨ (b = g ∧ a = k) then (1 : ZMod 4) else 0) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold edgeDiffLin; split_ifs <;> ring
  rw [hsum_split, hsingle h, hsingle g]
  unfold edgeDiffConst
  by_cases hag : a = g
  · rw [hag]
    by_cases hbg : b = g
    · rw [hbg]; simp [hgh, hwg]
    · by_cases hbh : b = h
      · rw [hbh]; simp [hgh, hgh.symm, hwg, hwh]
      · cases hwb : w b <;> simp [hgh, hbg, hbh, hwb, hwg]
  · by_cases hah : a = h
    · rw [hah]
      by_cases hbg : b = g
      · rw [hbg]; simp [hgh, hgh.symm, hwg, hwh]
      · by_cases hbh : b = h
        · rw [hbh]; simp [hgh.symm, hwh]
        · cases hwb : w b <;> simp [hgh.symm, hbg, hbh, hwb, hwh]
    · by_cases hbg : b = g
      · rw [hbg]
        cases hwa : w a <;> simp [hgh, hag, hah, hwa, hwg]
      · by_cases hbh : b = h
        · rw [hbh]
          cases hwa : w a <;> simp [hgh.symm, hag, hah, hwa, hwh]
        · simp [hag, hah, hbg, hbh]

/-- Core affine identity from swapping `g = π 0` with another slot `h ≠ g`. -/
private theorem anchor_swap_affine {m p : ℕ} (π : Fin (1 + 2 * m) → Fin p) (t : BoolOp p)
    (h : Fin p) (hgh : π ⟨0, by omega⟩ ≠ h)
    (hsym_swap : ∀ w : Cube p, w (π ⟨0, by omega⟩) = false → w h = false →
      anchoredMatching m (t (Function.update w (π ⟨0, by omega⟩) true))
        (fun i => Function.update w (π ⟨0, by omega⟩) true (π i)) =
      anchoredMatching m (t (Function.update w h true))
        (fun i => Function.update w h true (π i))) :
    ∃ (c : ZMod 4) (d : Fin p → ZMod 4), ∀ w : Cube p,
      w (π ⟨0, by omega⟩) = false → w h = false →
      boolZ4 (t (Function.update w (π ⟨0, by omega⟩) true)) =
        c + ∑ k : Fin p, if k ≠ π ⟨0, by omega⟩ ∧ k ≠ h ∧ w k = true then d k else 0 := by
  let g := π ⟨0, by omega⟩
  let c : ZMod 4 := ∑ i : Fin m, edgeDiffConst g h (π ⟨1 + 2 * i.val, by omega⟩) (π ⟨2 + 2 * i.val, by omega⟩)
  let d (k : Fin p) : ZMod 4 := ∑ i : Fin m, edgeDiffLin g h (π ⟨1 + 2 * i.val, by omega⟩) (π ⟨2 + 2 * i.val, by omega⟩) k
  refine ⟨c, d, fun w hwg hwh => ?_⟩
  have heq := hsym_swap w hwg hwh
  unfold anchoredMatching at heq
  have hg1 : Function.update w g true g = true := by simp
  have hg2 : Function.update w h true g = false := by rw [Function.update_of_ne hgh, hwg]
  change (if t (Function.update w g true) = true ∧ Function.update w g true g = true then (1 : ZMod 4) else 0) +
      (∑ i : Fin m, if Function.update w g true (π ⟨1 + 2 * i.val, by omega⟩) = true ∧
                       Function.update w g true (π ⟨2 + 2 * i.val, by omega⟩) = true then (1 : ZMod 4) else 0) =
      (if t (Function.update w h true) = true ∧ Function.update w h true g = true then (1 : ZMod 4) else 0) +
      (∑ i : Fin m, if Function.update w h true (π ⟨1 + 2 * i.val, by omega⟩) = true ∧
                       Function.update w h true (π ⟨2 + 2 * i.val, by omega⟩) = true then (1 : ZMod 4) else 0) at heq
  rw [hg1, hg2] at heq
  have heq' : boolZ4 (t (Function.update w g true)) +
      (∑ i : Fin m, if Function.update w g true (π ⟨1 + 2 * i.val, by omega⟩) = true ∧
                       Function.update w g true (π ⟨2 + 2 * i.val, by omega⟩) = true then (1 : ZMod 4) else 0) =
      (∑ i : Fin m, if Function.update w h true (π ⟨1 + 2 * i.val, by omega⟩) = true ∧
                       Function.update w h true (π ⟨2 + 2 * i.val, by omega⟩) = true then (1 : ZMod 4) else 0) := by
    simpa [boolZ4] using heq
  have hsub : boolZ4 (t (Function.update w g true)) =
      (∑ i : Fin m, if Function.update w h true (π ⟨1 + 2 * i.val, by omega⟩) = true ∧
                       Function.update w h true (π ⟨2 + 2 * i.val, by omega⟩) = true then (1 : ZMod 4) else 0) -
      (∑ i : Fin m, if Function.update w g true (π ⟨1 + 2 * i.val, by omega⟩) = true ∧
                       Function.update w g true (π ⟨2 + 2 * i.val, by omega⟩) = true then (1 : ZMod 4) else 0) :=
    eq_sub_of_add_eq heq'
  rw [hsub, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin m,
      ((if Function.update w h true (π ⟨1 + 2 * i.val, by omega⟩) = true ∧
           Function.update w h true (π ⟨2 + 2 * i.val, by omega⟩) = true then (1 : ZMod 4) else 0) -
       (if Function.update w g true (π ⟨1 + 2 * i.val, by omega⟩) = true ∧
           Function.update w g true (π ⟨2 + 2 * i.val, by omega⟩) = true then (1 : ZMod 4) else 0)) =
      edgeDiffConst g h (π ⟨1 + 2 * i.val, by omega⟩) (π ⟨2 + 2 * i.val, by omega⟩) +
      ∑ k : Fin p, if k ≠ g ∧ k ≠ h ∧ w k = true
        then edgeDiffLin g h (π ⟨1 + 2 * i.val, by omega⟩) (π ⟨2 + 2 * i.val, by omega⟩) k else 0 :=
    fun i => edge_diff_eq g h _ _ hgh w hwg hwh
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hk : k ≠ g ∧ k ≠ h ∧ w k = true
  · change (∑ i : Fin m, if k ≠ g ∧ k ≠ h ∧ w k = true then edgeDiffLin g h (π ⟨1 + 2 * i.val, by omega⟩) (π ⟨2 + 2 * i.val, by omega⟩) k else 0) =
      if k ≠ g ∧ k ≠ h ∧ w k = true then d k else 0
    simp [hk, d]
  · change (∑ i : Fin m, if k ≠ g ∧ k ≠ h ∧ w k = true then edgeDiffLin g h (π ⟨1 + 2 * i.val, by omega⟩) (π ⟨2 + 2 * i.val, by omega⟩) k else 0) =
      if k ≠ g ∧ k ≠ h ∧ w k = true then d k else 0
    simp [hk]

private theorem wt_update_of_false {p : ℕ} (w : Cube p) (i : Fin p) (hi : w i = false) :
    wt (Function.update w i true) = wt w + 1 := by
  unfold wt
  have hset : Finset.univ.filter (fun j : Fin p => Function.update w i true j = true) =
      insert i (Finset.univ.filter (fun j : Fin p => w j = true)) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hset, Finset.card_insert_of_notMem (by simp [hi])]

private theorem wt_vAdd_vOne {p : ℕ} (y : Cube p) : wt (vAdd y vOne) + wt y = p := by
  unfold wt
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin p => vAdd y vOne i = true))
      (Finset.univ.filter (fun i : Fin p => y i = true)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vAdd, vOne] at h1 h2
    simp [h2] at h1
  have hunion : Finset.univ.filter (fun i : Fin p => vAdd y vOne i = true) ∪
      Finset.univ.filter (fun i : Fin p => y i = true) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, vAdd, vOne]
    cases h : y i <;> simp [h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private theorem exists_subset_of_card {α : Type*} [DecidableEq α] (S : Finset α) (s : ℕ)
    (hs : s ≤ S.card) : ∃ T : Finset α, T ⊆ S ∧ T.card = s :=
  Finset.exists_subset_card_eq hs

theorem anchoredMatching_odd_sym_obstruction (m r : ℕ) (hr : 5 ≤ r) (_hodd : r % 2 = 1)
    (π : Fin (1 + 2 * m) → Fin r) (t : BoolOp r)
    (htsym : IsSymmetric t) (htcomp : ∀ y, t (vAdd y vOne) = !(t y)) :
    ¬ IsSymmetricZ4 (fun y => anchoredMatching m (t y) (fun i => y (π i))) := by
  intro hsym
  let g : Fin r := π ⟨0, by omega⟩
  obtain ⟨h, hgh⟩ : ∃ h : Fin r, g ≠ h := by
    by_cases hg0 : g = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [hg0]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, hg0⟩
  obtain ⟨c, d, haff⟩ := anchor_swap_affine π t h hgh (fun w hwg hwh => by
    apply hsym
    rw [wt_update_of_false w g hwg, wt_update_of_false w h hwh])
  -- Let `R = Finset.univ \ {g, h}` of size `r - 2 ≥ 3`.
  let R : Finset (Fin r) := (Finset.univ.erase g).erase h
  have hRcard : R.card = r - 2 := by
    have h1 : (Finset.univ.erase g).card = r - 1 := by simp [Finset.card_erase_of_mem]
    have hmem : h ∈ Finset.univ.erase g := Finset.mem_erase.mpr ⟨hgh.symm, Finset.mem_univ h⟩
    rw [Finset.card_erase_of_mem hmem, h1]
    omega
  -- All `d k` for `k ∈ R` are equal.
  obtain ⟨k0, hk0⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
  have hd_eq : ∀ k ∈ R, d k = d k0 := by
    intro k hk
    have hkeval : ∀ j ∈ R, boolZ4 (t (Function.update (stdBasis j) g true)) = c + d j := by
      intro j hj
      have hjg : j ≠ g := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hjh : j ≠ h := (Finset.mem_erase.mp hj).1
      have hwg : stdBasis j g = false := by simp [stdBasis, hjg.symm]
      have hwh : stdBasis j h = false := by simp [stdBasis, hjh.symm]
      rw [haff (stdBasis j) hwg hwh]
      congr 1
      rw [Finset.sum_eq_single j]
      · change (if j ≠ g ∧ j ≠ h ∧ stdBasis j j = true then d j else 0) = d j
        simp [stdBasis, hjg, hjh]
      · intro l _ hlj
        simp [stdBasis, hlj]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have hsym_jk : t (Function.update (stdBasis k) g true) =
        t (Function.update (stdBasis k0) g true) := by
      apply htsym
      have hkg : k ≠ g := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hk0g : k0 ≠ g := (Finset.mem_erase.mp (Finset.mem_erase.mp hk0).2).1
      rw [wt_update_of_false _ g (by simp [stdBasis, hkg.symm]),
          wt_update_of_false _ g (by simp [stdBasis, hk0g.symm])]
      have hwt_std : ∀ j : Fin r, wt (stdBasis j) = 1 := fun j => by
        have : stdBasis j = indSet {j} := by funext i; simp [stdBasis, indSet]
        rw [this, wt_indSet, Finset.card_singleton]
      rw [hwt_std, hwt_std]
    have h1 := hkeval k hk
    have h2 := hkeval k0 hk0
    rw [hsym_jk] at h1
    have hcd : c + d k = c + d k0 := h1.symm.trans h2
    exact add_left_cancel hcd
  -- For any `T ⊆ R`, `boolZ4 (t (update (indSet T) g true)) = c + T.card * d k0`.
  have hval_T : ∀ T : Finset (Fin r), T ⊆ R →
      boolZ4 (t (Function.update (indSet T) g true)) = c + (T.card : ZMod 4) * d k0 := by
    intro T hT
    have hgT : g ∉ T := fun hg => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT hg)).2).1 rfl
    have hhT : h ∉ T := fun hh => (Finset.mem_erase.mp (hT hh)).1 rfl
    have hgT' : π 0 ∉ T := hgT
    rw [haff (indSet T) (by simp [indSet, hgT']) (by simp [indSet, hhT])]
    congr 1
    have hsum : (∑ k : Fin r, if k ≠ π ⟨0, by omega⟩ ∧ k ≠ h ∧ indSet T k = true then d k else 0) =
        ∑ k ∈ T, d k0 := by
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun k : Fin r => k ≠ π ⟨0, by omega⟩ ∧ k ≠ h ∧ indSet T k = true) = T := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, indSet, decide_eq_true_eq]
        exact ⟨fun h => h.2.2, fun hk =>
          ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hT hk)).2).1,
           (Finset.mem_erase.mp (hT hk)).1, hk⟩⟩
      rw [hfilt]
      exact Finset.sum_congr rfl (fun k hk => hd_eq k (hT hk))
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
  -- Pick subsets of `R` of sizes 0, 1, 2 to show `d k0 = 0`.
  obtain ⟨T1, hT1, hc1⟩ := exists_subset_of_card R 1 (by omega)
  obtain ⟨T2, hT2, hc2⟩ := exists_subset_of_card R 2 (by omega)
  have h0 : c = 0 ∨ c = 1 := by
    have := hval_T ∅ (Finset.empty_subset R)
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] at this
    rw [← this]; exact boolZ4_mem _
  have h1 : c + d k0 = 0 ∨ c + d k0 = 1 := by
    have := hval_T T1 hT1
    simp only [hc1, Nat.cast_one, one_mul] at this
    rw [← this]; exact boolZ4_mem _
  have h2 : c + 2 * d k0 = 0 ∨ c + 2 * d k0 = 1 := by
    have := hval_T T2 hT2
    simp only [hc2, Nat.cast_ofNat] at this
    rw [← this]; exact boolZ4_mem _
  have hd0 : d k0 = 0 := zmod4_ap3_const c (d k0) h0 h1 h2
  -- Compare `y1` (weight 1) and `vAdd y1 vOne` (weight `r - 1`).
  let y1 : Cube r := Function.update (indSet ∅) g true
  let ycomp : Cube r := Function.update (indSet R) g true
  have hwt_y1 : wt y1 = 1 := by
    rw [wt_update_of_false _ g (by simp [indSet]), wt_indSet, Finset.card_empty]
  have hwt_comp : wt (vAdd y1 vOne) = wt ycomp := by
    have hc1 := wt_vAdd_vOne y1
    have hgR : g ∉ R := fun hg => (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).1 rfl
    have hc2 : wt ycomp = r - 1 := by
      rw [wt_update_of_false _ g (by simp [indSet, hgR]), wt_indSet, hRcard]; omega
    omega
  have ht_comp_eq : t (vAdd y1 vOne) = t ycomp := htsym _ _ hwt_comp
  have hb1 : boolZ4 (t y1) = c := by
    have := hval_T ∅ (Finset.empty_subset R)
    simpa [y1, hd0] using this
  have hb2 : boolZ4 (t ycomp) = c := by
    have := hval_T R (Finset.Subset.refl R)
    simpa [ycomp, hd0] using this
  have hcontra : boolZ4 (t (vAdd y1 vOne)) = boolZ4 (t y1) := by
    rw [ht_comp_eq, hb2, hb1]
  rw [htcomp y1] at hcontra
  exact boolZ4_not_ne (t y1) hcontra

private theorem leftBlockWt_update_of_false {m' n' : ℕ} (w : Cube (m' + n')) (i : Fin (m' + n'))
    (hi_lt : i.val < m') (hi : w i = false) :
    leftBlockWt m' n' (Function.update w i true) = leftBlockWt m' n' w + 1 := by
  unfold leftBlockWt
  have hset : Finset.univ.filter (fun j : Fin (m' + n') => j.val < m' ∧ Function.update w i true j = true) =
      insert i (Finset.univ.filter (fun j : Fin (m' + n') => j.val < m' ∧ w j = true)) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [hi_lt]
    · simp [hj]
  rw [hset, Finset.card_insert_of_notMem (by simp [hi])]

private theorem rightBlockWt_update_left {m' n' : ℕ} (w : Cube (m' + n')) (i : Fin (m' + n'))
    (hi_lt : i.val < m') :
    rightBlockWt m' n' (Function.update w i true) = rightBlockWt m' n' w := by
  unfold rightBlockWt
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · simp [hj]

private theorem leftBlockWt_indSet {m' n' : ℕ} (T : Finset (Fin (m' + n')))
    (hT : ∀ j ∈ T, j.val < m') : leftBlockWt m' n' (indSet T) = T.card := by
  unfold leftBlockWt indSet
  have hEq : Finset.univ.filter (fun j : Fin (m' + n') => j.val < m' ∧ decide (j ∈ T) = true) = T := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hj => ⟨hT j hj, hj⟩⟩
  rw [hEq]

private theorem rightBlockWt_indSet {m' n' : ℕ} (T : Finset (Fin (m' + n')))
    (hT : ∀ j ∈ T, m' ≤ j.val) : rightBlockWt m' n' (indSet T) = T.card := by
  unfold rightBlockWt indSet
  have hEq : Finset.univ.filter (fun j : Fin (m' + n') => m' ≤ j.val ∧ decide (j ∈ T) = true) = T := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hj => ⟨hT j hj, hj⟩⟩
  rw [hEq]

private theorem leftBlockWt_vAdd_vOne {m' n' : ℕ} (y : Cube (m' + n')) :
    leftBlockWt m' n' (vAdd y vOne) + leftBlockWt m' n' y = m' := by
  unfold leftBlockWt
  let L : Finset (Fin (m' + n')) := Finset.univ.filter (fun i => i.val < m')
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (m' + n') => i.val < m' ∧ vAdd y vOne i = true))
      (Finset.univ.filter (fun i : Fin (m' + n') => i.val < m' ∧ y i = true)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vAdd, vOne] at h1 h2
    simp [h2.2] at h1
  have hunion : Finset.univ.filter (fun i : Fin (m' + n') => i.val < m' ∧ vAdd y vOne i = true) ∪
      Finset.univ.filter (fun i : Fin (m' + n') => i.val < m' ∧ y i = true) = L := by
    ext i
    simp only [L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, vAdd, vOne]
    cases h : y i <;> simp [h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  refine Finset.card_bij (t := (Finset.univ : Finset (Fin m')))
    (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    |>.trans (by simp)

private theorem rightBlockWt_vAdd_vOne {m' n' : ℕ} (y : Cube (m' + n')) :
    rightBlockWt m' n' (vAdd y vOne) + rightBlockWt m' n' y = n' := by
  unfold rightBlockWt
  let R : Finset (Fin (m' + n')) := Finset.univ.filter (fun i => m' ≤ i.val)
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (m' + n') => m' ≤ i.val ∧ vAdd y vOne i = true))
      (Finset.univ.filter (fun i : Fin (m' + n') => m' ≤ i.val ∧ y i = true)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vAdd, vOne] at h1 h2
    simp [h2.2] at h1
  have hunion : Finset.univ.filter (fun i : Fin (m' + n') => m' ≤ i.val ∧ vAdd y vOne i = true) ∪
      Finset.univ.filter (fun i : Fin (m' + n') => m' ≤ i.val ∧ y i = true) = R := by
    ext i
    simp only [R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, vAdd, vOne]
    cases h : y i <;> simp [h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  refine Finset.card_bij (t := (Finset.univ : Finset (Fin n')))
    (fun i hi => ⟨i.val - m', by have := (Finset.mem_filter.mp hi).2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb h => by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val h
      dsimp at hv
      exact Fin.ext (by omega))
    (fun j _ => ⟨⟨m' + j.val, by have := j.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩)
    |>.trans (by simp)

theorem anchoredMatching_twoBlock_obstruction (m m' n' : ℕ) (hm' : 4 ≤ m') (hn' : 2 ≤ n')
    (π : Fin (1 + 2 * m) → Fin (m' + n')) (t : BoolOp (m' + n'))
    (hg_left : (π ⟨0, by omega⟩).val < m')
    (htsym : IsTwoBlockSym m' n' t) (htcomp : ∀ y, t (vAdd y vOne) = !(t y)) :
    ¬ IsTwoBlockSymZ4 m' n' (fun y => anchoredMatching m (t y) (fun i => y (π i))) := by
  intro hsym
  let g : Fin (m' + n') := π ⟨0, by omega⟩
  obtain ⟨h, hh_left, hgh⟩ : ∃ h : Fin (m' + n'), h.val < m' ∧ g ≠ h := by
    by_cases hg0 : g = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by dsimp; omega, by rw [hg0]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, by dsimp; omega, hg0⟩
  obtain ⟨c, d, haff⟩ := anchor_swap_affine π t h hgh (fun w hwg hwh => by
    apply hsym
    · rw [leftBlockWt_update_of_false w g hg_left hwg, leftBlockWt_update_of_false w h hh_left hwh]
    · rw [rightBlockWt_update_left w g hg_left, rightBlockWt_update_left w h hh_left])
  let Lrem : Finset (Fin (m' + n')) := (Finset.univ.filter (fun i => i.val < m')).erase g |>.erase h
  let Rblk : Finset (Fin (m' + n')) := Finset.univ.filter (fun i => m' ≤ i.val)
  have hLcard : Lrem.card = m' - 2 := by
    have hLfull : (Finset.univ.filter (fun i : Fin (m' + n') => i.val < m')).card = m' := by
      have := leftBlockWt_vAdd_vOne (m' := m') (n' := n') vZero
      simpa [leftBlockWt, vAdd, vOne, vZero] using this
    have hg_mem : g ∈ Finset.univ.filter (fun i : Fin (m' + n') => i.val < m') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_left⟩
    have hh_mem : h ∈ (Finset.univ.filter (fun i : Fin (m' + n') => i.val < m')).erase g :=
      Finset.mem_erase.mpr ⟨hgh.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh_left⟩⟩
    rw [Finset.card_erase_of_mem hh_mem, Finset.card_erase_of_mem hg_mem, hLfull]
    omega
  have hRcard : Rblk.card = n' := by
    have := rightBlockWt_vAdd_vOne (m' := m') (n' := n') vZero
    simpa [rightBlockWt, vAdd, vOne, vZero] using this
  have hLmem : ∀ k ∈ Lrem, k ≠ g ∧ k ≠ h ∧ k.val < m' := fun k hk =>
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
     (Finset.mem_erase.mp hk).1,
     (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2).2⟩
  have hRmem : ∀ k ∈ Rblk, k ≠ g ∧ k ≠ h ∧ m' ≤ k.val := fun k hk => by
    have hge := (Finset.mem_filter.mp hk).2
    exact ⟨fun heq => by omega, fun heq => by omega, hge⟩
  obtain ⟨kL, hkL⟩ : Lrem.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨kR, hkR⟩ : Rblk.Nonempty := Finset.card_pos.mp (by omega)
  have heval_std : ∀ j : Fin (m' + n'), j ≠ g → j ≠ h →
      boolZ4 (t (Function.update (stdBasis j) g true)) = c + d j := by
    intro j hjg hjh
    have hwg : stdBasis j (π ⟨0, by omega⟩) = false := by
      have hjg0 : j ≠ π 0 := hjg
      simp [stdBasis, hjg0.symm]
    have hwh : stdBasis j h = false := by simp [stdBasis, hjh.symm]
    rw [haff (stdBasis j) hwg hwh]
    congr 1
    rw [Finset.sum_eq_single j]
    · change (if j ≠ g ∧ j ≠ h ∧ stdBasis j j = true then d j else 0) = d j
      simp [stdBasis, hjg, hjh]
    · intro l _ hlj; simp [stdBasis, hlj]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  have hdL : ∀ k ∈ Lrem, d k = d kL := by
    intro k hk
    have h1 := heval_std k (hLmem k hk).1 (hLmem k hk).2.1
    have h2 := heval_std kL (hLmem kL hkL).1 (hLmem kL hkL).2.1
    have hts : t (Function.update (stdBasis k) g true) = t (Function.update (stdBasis kL) g true) := by
      apply htsym
      · rw [leftBlockWt_update_of_false _ g hg_left (by simp [stdBasis, (hLmem k hk).1.symm]),
            leftBlockWt_update_of_false _ g hg_left (by simp [stdBasis, (hLmem kL hkL).1.symm])]
        have hstdL : ∀ j : Fin (m' + n'), j.val < m' → leftBlockWt m' n' (stdBasis j) = 1 := fun j hj => by
          have : stdBasis j = indSet {j} := by funext i; simp [stdBasis, indSet]
          rw [this, leftBlockWt_indSet {j} (by intro a ha; rw [Finset.mem_singleton.mp ha]; exact hj)]
          simp
        rw [hstdL k (hLmem k hk).2.2, hstdL kL (hLmem kL hkL).2.2]
      · rw [rightBlockWt_update_left _ g hg_left, rightBlockWt_update_left _ g hg_left]
        have hstdR : ∀ j : Fin (m' + n'), j.val < m' → rightBlockWt m' n' (stdBasis j) = 0 := fun j hj => by
          unfold rightBlockWt stdBasis
          have h0 : Finset.univ.filter (fun i : Fin (m' + n') => m' ≤ i.val ∧ decide (i = j) = true) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
              Finset.notMem_empty, iff_false]; rintro ⟨h1, rfl⟩; omega
          rw [h0]; rfl
        rw [hstdR k (hLmem k hk).2.2, hstdR kL (hLmem kL hkL).2.2]
    rw [hts] at h1
    exact add_left_cancel (h1.symm.trans h2)
  have hdR : ∀ k ∈ Rblk, d k = d kR := by
    intro k hk
    have h1 := heval_std k (hRmem k hk).1 (hRmem k hk).2.1
    have h2 := heval_std kR (hRmem kR hkR).1 (hRmem kR hkR).2.1
    have hts : t (Function.update (stdBasis k) g true) = t (Function.update (stdBasis kR) g true) := by
      apply htsym
      · rw [leftBlockWt_update_of_false _ g hg_left (by simp [stdBasis, (hRmem k hk).1.symm]),
            leftBlockWt_update_of_false _ g hg_left (by simp [stdBasis, (hRmem kR hkR).1.symm])]
        have hstdL : ∀ j : Fin (m' + n'), m' ≤ j.val → leftBlockWt m' n' (stdBasis j) = 0 := fun j hj => by
          unfold leftBlockWt stdBasis
          have h0 : Finset.univ.filter (fun i : Fin (m' + n') => i.val < m' ∧ decide (i = j) = true) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
              Finset.notMem_empty, iff_false]; rintro ⟨h1, rfl⟩; omega
          rw [h0]; rfl
        rw [hstdL k (hRmem k hk).2.2, hstdL kR (hRmem kR hkR).2.2]
      · rw [rightBlockWt_update_left _ g hg_left, rightBlockWt_update_left _ g hg_left]
        have hstdR : ∀ j : Fin (m' + n'), m' ≤ j.val → rightBlockWt m' n' (stdBasis j) = 1 := fun j hj => by
          have : stdBasis j = indSet {j} := by funext i; simp [stdBasis, indSet]
          rw [this, rightBlockWt_indSet {j} (by intro a ha; rw [Finset.mem_singleton.mp ha]; exact hj)]
          simp
        rw [hstdR k (hRmem k hk).2.2, hstdR kR (hRmem kR hkR).2.2]
    rw [hts] at h1
    exact add_left_cancel (h1.symm.trans h2)
  have hval_LR : ∀ (SL SR : Finset (Fin (m' + n'))), SL ⊆ Lrem → SR ⊆ Rblk →
      boolZ4 (t (Function.update (indSet (SL ∪ SR)) g true)) =
        c + (SL.card : ZMod 4) * d kL + (SR.card : ZMod 4) * d kR := by
    intro SL SR hSL hSR
    have hdisj : Disjoint SL SR := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have := (hLmem k (hSL hk1)).2.2
      have := (hRmem k (hSR hk2)).2.2
      omega
    have hgU : g ∉ SL ∪ SR := by
      intro hg
      rcases Finset.mem_union.mp hg with h1 | h2
      · exact (hLmem g (hSL h1)).1 rfl
      · exact (hRmem g (hSR h2)).1 rfl
    have hhU : h ∉ SL ∪ SR := by
      intro hh
      rcases Finset.mem_union.mp hh with h1 | h2
      · exact (hLmem h (hSL h1)).2.1 rfl
      · exact (hRmem h (hSR h2)).2.1 rfl
    have hgU0 : π 0 ∉ SL ∪ SR := hgU
    rw [haff (indSet (SL ∪ SR)) (by simp [indSet, hgU0]) (by simp [indSet, hhU])]
    have hsum : (∑ k : Fin (m' + n'), if k ≠ π ⟨0, by omega⟩ ∧ k ≠ h ∧ indSet (SL ∪ SR) k = true then d k else 0) =
        (SL.card : ZMod 4) * d kL + (SR.card : ZMod 4) * d kR := by
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun k : Fin (m' + n') => k ≠ π ⟨0, by omega⟩ ∧ k ≠ h ∧ indSet (SL ∪ SR) k = true) =
          SL ∪ SR := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, indSet, decide_eq_true_eq]
        refine ⟨fun h => h.2.2, fun hk => ?_⟩
        rcases Finset.mem_union.mp hk with h1 | h2
        · exact ⟨(hLmem k (hSL h1)).1, (hLmem k (hSL h1)).2.1, hk⟩
        · exact ⟨(hRmem k (hSR h2)).1, (hRmem k (hSR h2)).2.1, hk⟩
      rw [hfilt, Finset.sum_union hdisj,
          Finset.sum_congr rfl (fun k hk => hdL k (hSL hk)),
          Finset.sum_congr rfl (fun k hk => hdR k (hSR hk)),
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    rw [hsum, add_assoc]
  -- Show `d kL = 0` using `SL` of sizes 0, 1, 2 (since `m' - 2 ≥ 2`) and `SR = ∅`.
  obtain ⟨SL1, hSL1, hcL1⟩ := exists_subset_of_card Lrem 1 (by omega)
  obtain ⟨SL2, hSL2, hcL2⟩ := exists_subset_of_card Lrem 2 (by omega)
  have hc0 : c = 0 ∨ c = 1 := by
    have := hval_LR ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _)
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] at this
    rw [← this]; exact boolZ4_mem _
  have hcL1' : c + d kL = 0 ∨ c + d kL = 1 := by
    have := hval_LR SL1 ∅ hSL1 (Finset.empty_subset _)
    simp only [hcL1, Finset.card_empty, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at this
    rw [← this]; exact boolZ4_mem _
  have hcL2' : c + 2 * d kL = 0 ∨ c + 2 * d kL = 1 := by
    have := hval_LR SL2 ∅ hSL2 (Finset.empty_subset _)
    simp only [hcL2, Finset.card_empty, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero] at this
    rw [← this]; exact boolZ4_mem _
  have hdL0 : d kL = 0 := zmod4_ap3_const c (d kL) hc0 hcL1' hcL2'
  -- Show `d kR = 0` using `SR` of sizes 0, 1, 2 (since `n' ≥ 2`) and `SL = ∅`.
  obtain ⟨SR1, hSR1, hcR1⟩ := exists_subset_of_card Rblk 1 (by omega)
  obtain ⟨SR2, hSR2, hcR2⟩ := exists_subset_of_card Rblk 2 (by omega)
  have hcR1' : c + d kR = 0 ∨ c + d kR = 1 := by
    have := hval_LR ∅ SR1 (Finset.empty_subset _) hSR1
    simp only [hcR1, Finset.card_empty, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero] at this
    rw [← this]; exact boolZ4_mem _
  have hcR2' : c + 2 * d kR = 0 ∨ c + 2 * d kR = 1 := by
    have := hval_LR ∅ SR2 (Finset.empty_subset _) hSR2
    simp only [hcR2, Finset.card_empty, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero] at this
    rw [← this]; exact boolZ4_mem _
  have hdR0 : d kR = 0 := zmod4_ap3_const c (d kR) hc0 hcR1' hcR2'
  -- Compare `y1 = update (indSet ∅) g true` (weights `(1, 0)`) and `ycomp = update (indSet (Lrem ∪ Rblk)) g true`
  -- (weights `(m' - 1, n')`), which matches `vAdd y1 vOne`.
  let y1 : Cube (m' + n') := Function.update (indSet (∅ ∪ ∅)) g true
  let ycomp : Cube (m' + n') := Function.update (indSet (Lrem ∪ Rblk)) g true
  have hL_y1 : leftBlockWt m' n' y1 = 1 := by
    rw [leftBlockWt_update_of_false _ g hg_left (by simp [indSet])]
    simp [leftBlockWt_indSet ∅]
  have hR_y1 : rightBlockWt m' n' y1 = 0 := by
    rw [rightBlockWt_update_left _ g hg_left]
    simp [rightBlockWt_indSet ∅]
  have hL_ycomp : leftBlockWt m' n' ycomp = m' - 1 := by
    have hgU : g ∉ Lrem ∪ Rblk := by
      intro hg; rcases Finset.mem_union.mp hg with h1 | h2
      · exact (hLmem g h1).1 rfl
      · exact (hRmem g h2).1 rfl
    rw [leftBlockWt_update_of_false _ g hg_left (by simp [indSet, hgU])]
    have hLfilt : leftBlockWt m' n' (indSet (Lrem ∪ Rblk)) = Lrem.card := by
      unfold leftBlockWt indSet
      have hEq : Finset.univ.filter (fun j : Fin (m' + n') => j.val < m' ∧ decide (j ∈ Lrem ∪ Rblk) = true) = Lrem := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_union]
        constructor
        · rintro ⟨hlt, h1 | h2⟩
          · exact h1
          · have := (hRmem j h2).2.2; omega
        · intro hj; exact ⟨(hLmem j hj).2.2, Or.inl hj⟩
      rw [hEq]
    rw [hLfilt, hLcard]; omega
  have hR_ycomp : rightBlockWt m' n' ycomp = n' := by
    rw [rightBlockWt_update_left _ g hg_left]
    unfold rightBlockWt indSet
    have hEq : Finset.univ.filter (fun j : Fin (m' + n') => m' ≤ j.val ∧ decide (j ∈ Lrem ∪ Rblk) = true) = Rblk := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_union]
      constructor
      · rintro ⟨hge, h1 | h2⟩
        · have := (hLmem j h1).2.2; omega
        · exact h2
      · intro hj; exact ⟨(hRmem j hj).2.2, Or.inr hj⟩
    rw [hEq, hRcard]
  have hts_comp : t (vAdd y1 vOne) = t ycomp := by
    apply htsym
    · have := leftBlockWt_vAdd_vOne y1; omega
    · have := rightBlockWt_vAdd_vOne y1; omega
  have hb1 : boolZ4 (t y1) = c := by
    have := hval_LR ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _)
    simpa [y1, hdL0, hdR0] using this
  have hb2 : boolZ4 (t ycomp) = c := by
    have := hval_LR Lrem Rblk (Finset.Subset.refl _) (Finset.Subset.refl _)
    simpa [ycomp, hdL0, hdR0] using this
  have hcontra : boolZ4 (t (vAdd y1 vOne)) = boolZ4 (t y1) := by
    rw [hts_comp, hb2, hb1]
  rw [htcomp y1] at hcontra
  exact boolZ4_not_ne (t y1) hcontra

/-- **Theorem 8.1 (`th:wall`)**: Complete unconditional proof of `ThAnchoredMatchingStmt`. -/
theorem th_anchored_matching : ThAnchoredMatchingStmt :=
  ⟨anchoredMatching_essentialPR_ge,
   anchoredMatching_odd_sym_obstruction,
   anchoredMatching_twoBlock_obstruction⟩

end PCSP45.Examples.AnchoredMatching
