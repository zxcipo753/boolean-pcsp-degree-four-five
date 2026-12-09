module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.Examples.Common
public import PCSP45.Examples.GroupDescent

@[expose] public section

/-!
# Proposition 7.2 (`prop:p`): The Quintic `P_N = z + e_2 + e_5`

Proves `PropQuinticPStmt` unconditionally, plus exports `quinticP_no_twoBlockSym` and
`quinticPFamily_inAvoidLevel` for `PCSP45.Examples.MixedTwenty`.
-/

namespace PCSP45.Examples.QuinticP

open PCSP45.SpecGate PCSP45.Contracts PCSP45.Examples.Common PCSP45.Examples.GroupDescent

/-! ## 1. Mod-8 Evaluation, Pins, and Exact Degree 5 -/

/-- Indicator `φ(s) = e_2(s) + e_5(s) mod 2` on `ZMod 8` (supported on `2, 3, 5, 6`). -/
def phiZ8 (s : ZMod 8) : Bool :=
  decide (s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 6)

/-- Complement-pair signature `v(s) = 2 φ(s) + φ(7 - s) ∈ {0, 1, 2, 3}`. -/
def sigP (s : ZMod 8) : ℕ :=
  2 * (phiZ8 s).toNat + (phiZ8 (7 - s)).toNat

theorem elemSym25_eq_phiZ8 {n : ℕ} (x : Cube n) :
    xor (elemSym 2 x) (elemSym 5 x) = phiZ8 ((wt x : ℕ) : ZMod 8) := by
  unfold elemSym
  rw [choose_mod2_mod8 (by omega : 2 < 8) (wt x), choose_mod2_mod8 (by omega : 5 < 8) (wt x)]
  have hcast : ((wt x : ℕ) : ZMod 8) = ((wt x % 8 : ℕ) : ZMod 8) := by
    rw [ZMod.natCast_mod]
  rw [hcast]
  have hlt : wt x % 8 < 8 := Nat.mod_lt _ (by omega)
  generalize wt x % 8 = r at hlt
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def bucketResP {N p : ℕ} (π : Fin (N + 1) → Fin p) (j : Fin p) : ZMod 8 :=
  ((Finset.univ.filter (fun i : Fin N => π i.succ = j)).card : ZMod 8)

theorem sum_bucketResP {N p : ℕ} (π : Fin (N + 1) → Fin p) :
    (∑ j : Fin p, bucketResP π j) = (N : ZMod 8) := by
  unfold bucketResP
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

theorem minor_quinticP_eval {N p : ℕ} (π : Fin (N + 1) → Fin p) (y : Cube p) :
    minor (quinticP N) π y =
      xor (y (π 0)) (phiZ8 (∑ j : Fin p, if y j then bucketResP π j else 0)) := by
  unfold minor quinticP
  rw [elemSym25_eq_phiZ8]
  congr 2
  unfold wt bucketResP
  have hcard : (Finset.univ.filter (fun i : Fin N => y (π i.succ) = true)).card =
      ∑ j : Fin p, if y j = true then (Finset.univ.filter (fun i : Fin N => π i.succ = j)).card else 0 := by
    rw [← Finset.sum_filter, Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext i; simp
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  cases y j <;> simp

theorem quinticP_isPinned {N : ℕ} (hN : N % 8 = 7) : IsPinned (quinticP N) := by
  refine ⟨?_, ?_⟩
  · unfold quinticP elemSym
    have h0 : wt (fun _ : Fin N => false) = 0 := by simp [wt]
    simp [vZero, h0]
  · unfold quinticP vOne
    rw [elemSym25_eq_phiZ8]
    have hNwt : wt (fun _ : Fin N => true) = N := by simp [wt]
    rw [hNwt, ← ZMod.natCast_mod, hN]
    decide

theorem quinticP_hasExactDeg5 {N : ℕ} (hN : N % 8 = 7) : HasExactDeg 5 (quinticP N) := by
  have hN5 : 5 ≤ N := by omega
  have hdeg_le : HasDegLe 5 (quinticP N) := by
    unfold quinticP
    apply hasDegLe_xor
    · exact hasDegLe_mono (hasDegLe_coord (0 : Fin (N + 1))) (by omega)
    · apply hasDegLe_xor
      · exact hasDegLe_mono (hasDegLe_minor (hasDegLe_elemSym 2) Fin.succ) (by omega)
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
  rw [anfCoeff_notMem_zero (quinticP N) h0S]
  have hsect : sectOp false (quinticP N) = fun x : Cube N => xor (elemSym 2 x) (elemSym 5 x) := by
    funext x; simp [sectOp, quinticP, consCube]
  rw [hsect, anfCoeff_xor, anfCoeff_elemSym, anfCoeff_elemSym, htail]
  have htc : (Finset.univ.filter (fun i : Fin N => i.val < 5)).card = 5 := by
    rw [← htail, card_tailSet_of_notMem h0S, hScard]
  simp [htc]

/-! ## 2. Exclusion of Two-Block Symmetry for `m', n' ≥ 5` -/

private def candA : ZMod 8 → ZMod 8
  | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 3 | 5 => 0 | 6 => 1 | 7 => 2

private def candB : ZMod 8 → ZMod 8
  | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 4 | 4 => 6 | 5 => 7 | 6 => 4 | 7 => 5

private theorem sigP_companion_choices :
    ∀ h r : ZMod 8, sigP r = sigP h ^^^ 3 → r = candA h ∨ r = candB h := by
  decide

private def pickCand (h : ZMod 8) (b : Bool) : ZMod 8 :=
  if b then candB h else candA h

private def tupleSig (h r1 r2 r3 r4 : ZMod 8) (e0 e1 e2 e3 e4 : Bool) : ℕ :=
  let s : ZMod 8 :=
    (if e0 then h else 0) + (if e1 then r1 else 0) +
    (if e2 then r2 else 0) + (if e3 then r3 else 0) + (if e4 then r4 else 0)
  sigP s ^^^ (if e0 then 3 else 0)

private def tupleWt (e0 e1 e2 e3 e4 : Bool) : ℕ :=
  e0.toNat + e1.toNat + e2.toNat + e3.toNat + e4.toNat

private def isFiveSym (h r1 r2 r3 r4 : ZMod 8) : Bool :=
  let ref (w : ℕ) : ℕ :=
    match w with
    | 0 => tupleSig h r1 r2 r3 r4 false false false false false
    | 1 => tupleSig h r1 r2 r3 r4 true false false false false
    | 2 => tupleSig h r1 r2 r3 r4 true true false false false
    | 3 => tupleSig h r1 r2 r3 r4 true true true false false
    | 4 => tupleSig h r1 r2 r3 r4 true true true true false
    | _ => tupleSig h r1 r2 r3 r4 true true true true true
  decide (∀ e0 e1 e2 e3 e4 : Bool,
    tupleSig h r1 r2 r3 r4 e0 e1 e2 e3 e4 = ref (tupleWt e0 e1 e2 e3 e4))

/-- Pure-kernel 128-case verification of the 5-slot companion table in Proposition 7.2. -/
private theorem five_slot_survivors :
    ∀ (h : ZMod 8) (b1 b2 b3 b4 : Bool),
      isFiveSym h (pickCand h b1) (pickCand h b2) (pickCand h b3) (pickCand h b4) = true →
      (h = 2 ∧ pickCand h b1 = 0) ∨
      (h = 5 ∧ pickCand h b1 = 0) ∨
      (h = 6 ∧ pickCand h b1 = 4) := by
  decide

private def outsideAllowed (h a0 s : ZMod 8) : Bool :=
  decide (∀ j : Fin 4, sigP (s + (j.val : ZMod 8) * a0 + h) ^^^ sigP (s + (j.val : ZMod 8) * a0 + a0) = 3)

private theorem outsideAllowed_20 :
    ∀ s : ZMod 8, outsideAllowed 2 0 s = true ↔ (s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) := by
  decide

private theorem outsideAllowed_64 :
    ∀ s : ZMod 8, outsideAllowed 6 4 s = true ↔ (s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5) := by
  decide

private theorem outsideAllowed_50 :
    ∀ s : ZMod 8, outsideAllowed 5 0 s = true ↔ (s = 0 ∨ s = 1 ∨ s = 2) := by
  decide

private theorem minor_quinticP_eval_indSet {N p : ℕ} (π : Fin (N + 1) → Fin p) (S : Finset (Fin p)) :
    minor (quinticP N) π (indSet S) =
      xor (decide (π 0 ∈ S)) (phiZ8 (∑ j ∈ S, bucketResP π j)) := by
  rw [minor_quinticP_eval]
  congr 2
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp [indSet]

private theorem minor_quinticP_eval_compl {N p : ℕ} (hN : N % 8 = 7)
    (π : Fin (N + 1) → Fin p) (S : Finset (Fin p)) :
    minor (quinticP N) π (vAdd (indSet S) vOne) =
      xor (!(decide (π 0 ∈ S))) (phiZ8 (7 - ∑ j ∈ S, bucketResP π j)) := by
  rw [minor_quinticP_eval]
  have hgate : vAdd (indSet S) vOne (π 0) = !(decide (π 0 ∈ S)) := by
    simp [vAdd, vOne, indSet]
  rw [hgate]
  congr 2
  have hsum : (∑ j : Fin p, if vAdd (indSet S) vOne j = true then bucketResP π j else 0) +
      (∑ j ∈ S, bucketResP π j) = 7 := by
    have h1 : (∑ j : Fin p, if vAdd (indSet S) vOne j = true then bucketResP π j else 0) =
        ∑ j ∈ Finset.univ \ S, bucketResP π j := by
      rw [← Finset.sum_filter]
      congr 1
      ext j; simp [vAdd, vOne, indSet]
    rw [h1, Finset.sum_sdiff (Finset.subset_univ S), sum_bucketResP]
    rw [← ZMod.natCast_mod, hN]
    rfl
  exact eq_sub_of_add_eq hsum

private theorem sigP_eq_of_values {N p : ℕ} (hN : N % 8 = 7)
    (π : Fin (N + 1) → Fin p) (S₁ S₂ : Finset (Fin p))
    (h1 : minor (quinticP N) π (indSet S₁) = minor (quinticP N) π (indSet S₂))
    (h2 : minor (quinticP N) π (vAdd (indSet S₁) vOne) = minor (quinticP N) π (vAdd (indSet S₂) vOne)) :
    (sigP (∑ j ∈ S₁, bucketResP π j) ^^^ (if π 0 ∈ S₁ then 3 else 0)) =
    (sigP (∑ j ∈ S₂, bucketResP π j) ^^^ (if π 0 ∈ S₂ then 3 else 0)) := by
  rw [minor_quinticP_eval_indSet, minor_quinticP_eval_indSet] at h1
  rw [minor_quinticP_eval_compl hN, minor_quinticP_eval_compl hN] at h2
  unfold sigP
  by_cases hg1 : π 0 ∈ S₁ <;> by_cases hg2 : π 0 ∈ S₂ <;>
    simp only [hg1, hg2, decide_true, decide_false, Bool.not_true, Bool.not_false,
      ite_true, ite_false] at h1 h2 ⊢
  all_goals
    generalize phiZ8 (∑ j ∈ S₁, bucketResP π j) = p1 at h1 ⊢
    generalize phiZ8 (∑ j ∈ S₂, bucketResP π j) = p2 at h1 ⊢
    generalize phiZ8 (7 - ∑ j ∈ S₁, bucketResP π j) = q1 at h2 ⊢
    generalize phiZ8 (7 - ∑ j ∈ S₂, bucketResP π j) = q2 at h2 ⊢
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp_all

private theorem sigP_xor3_of_swap {N p : ℕ} (hN : N % 8 = 7)
    (π : Fin (N + 1) → Fin p) (S₁ S₂ : Finset (Fin p))
    (h1 : minor (quinticP N) π (indSet S₁) = minor (quinticP N) π (indSet S₂))
    (h2 : minor (quinticP N) π (vAdd (indSet S₁) vOne) = minor (quinticP N) π (vAdd (indSet S₂) vOne))
    (hg1 : π 0 ∈ S₁) (hg2 : π 0 ∉ S₂) :
    sigP (∑ j ∈ S₁, bucketResP π j) ^^^ sigP (∑ j ∈ S₂, bucketResP π j) = 3 := by
  have heq := sigP_eq_of_values hN π S₁ S₂ h1 h2
  simp only [hg1, hg2, ite_true, ite_false] at heq
  have ha : sigP (∑ j ∈ S₁, bucketResP π j) < 4 := by
    unfold sigP; cases phiZ8 _ <;> cases phiZ8 _ <;> decide
  have hb : sigP (∑ j ∈ S₂, bucketResP π j) < 4 := by
    unfold sigP; cases phiZ8 _ <;> cases phiZ8 _ <;> decide
  generalize sigP (∑ j ∈ S₁, bucketResP π j) = a at heq ha ⊢
  generalize sigP (∑ j ∈ S₂, bucketResP π j) = b at heq hb ⊢
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
    simp_all

/-- General partition form of Proposition 7.2's exclusion: no minor of `quinticP N` (`N % 8 = 7`)
is symmetric on two complementary blocks `A, B` of sizes `≥ 5` each, with `π 0 ∈ A`. -/
private theorem quinticP_no_block_partition {N p : ℕ} (hN : N % 8 = 7)
    (π : Fin (N + 1) → Fin p) (A B : Finset (Fin p))
    (hdisj : Disjoint A B) (hcover : A ∪ B = Finset.univ)
    (hA5 : 5 ≤ A.card) (hB5 : 5 ≤ B.card) (hgA : π 0 ∈ A)
    (hsym : ∀ S₁ S₂ : Finset (Fin p),
      (S₁ ∩ A).card = (S₂ ∩ A).card → (S₁ ∩ B).card = (S₂ ∩ B).card →
      minor (quinticP N) π (indSet S₁) = minor (quinticP N) π (indSet S₂) ∧
      minor (quinticP N) π (vAdd (indSet S₁) vOne) = minor (quinticP N) π (vAdd (indSet S₂) vOne)) :
    False := by
  let g := π 0
  let h := bucketResP π g
  let A' := A.erase g
  have hA'card : 4 ≤ A'.card := by rw [Finset.card_erase_of_mem hgA]; omega
  -- Helper: any 4 distinct companions in A' force `(h, r1) ∈ {(2, 0), (5, 0), (6, 4)}`.
  have hcomp_tuple : ∀ c1 c2 c3 c4 : Fin p,
      c1 ∈ A' → c2 ∈ A' → c3 ∈ A' → c4 ∈ A' →
      c1 ≠ c2 → c1 ≠ c3 → c1 ≠ c4 → c2 ≠ c3 → c2 ≠ c4 → c3 ≠ c4 →
      (h = 2 ∧ bucketResP π c1 = 0) ∨
      (h = 5 ∧ bucketResP π c1 = 0) ∨
      (h = 6 ∧ bucketResP π c1 = 4) := by
    intro c1 c2 c3 c4 h1 h2 h3 h4 h12 h13 h14 h23 h24 h34
    have hc_ne_g : ∀ c ∈ A', c ≠ g := fun c hc => (Finset.mem_erase.mp hc).1
    have hc_in_A : ∀ c ∈ A', c ∈ A := fun c hc => (Finset.mem_erase.mp hc).2
    have hsing : ∀ c ∈ A', sigP (bucketResP π c) = sigP h ^^^ 3 := by
      intro c hc
      have hval := hsym {g} {c}
        (by rw [Finset.singleton_inter_of_mem hgA, Finset.singleton_inter_of_mem (hc_in_A c hc)]; simp)
        (by
          have hgB : g ∉ B := Finset.disjoint_left.mp hdisj hgA
          have hcB : c ∉ B := Finset.disjoint_left.mp hdisj (hc_in_A c hc)
          simp [hgB, hcB])
      have heq := sigP_eq_of_values hN π {g} {c} hval.1 hval.2
      have hne' : π 0 ≠ c := (hc_ne_g c hc).symm
      simpa [g, h, hne'] using heq.symm
    have hpick : ∀ c ∈ A', ∃ b : Bool, bucketResP π c = pickCand h b := by
      intro c hc
      rcases sigP_companion_choices h (bucketResP π c) (hsing c hc) with heq | heq
      · exact ⟨false, heq⟩
      · exact ⟨true, heq⟩
    obtain ⟨b1, hb1⟩ := hpick c1 h1
    obtain ⟨b2, hb2⟩ := hpick c2 h2
    obtain ⟨b3, hb3⟩ := hpick c3 h3
    obtain ⟨b4, hb4⟩ := hpick c4 h4
    rw [hb1]
    apply five_slot_survivors h b1 b2 b3 b4
    rw [← hb1, ← hb2, ← hb3, ← hb4]
    unfold isFiveSym
    rw [decide_eq_true_iff]
    intro e0 e1 e2 e3 e4
    -- Build the Finset corresponding to `(e0, e1, e2, e3, e4)` inside `{g, c1, c2, c3, c4} ⊆ A`.
    let mkSet (d0 d1 d2 d3 d4 : Bool) : Finset (Fin p) :=
      (if d0 then {g} else ∅) ∪ (if d1 then {c1} else ∅) ∪
      (if d2 then {c2} else ∅) ∪ (if d3 then {c3} else ∅) ∪ (if d4 then {c4} else ∅)
    have hmk_sub : ∀ d0 d1 d2 d3 d4, mkSet d0 d1 d2 d3 d4 ⊆ A := by
      intro d0 d1 d2 d3 d4 x hx
      simp only [mkSet, Finset.mem_union] at hx
      rcases hx with ((((hx | hx) | hx) | hx) | hx)
      · cases d0 <;> simp at hx; exact hx ▸ hgA
      · cases d1 <;> simp at hx; exact hx ▸ hc_in_A c1 h1
      · cases d2 <;> simp at hx; exact hx ▸ hc_in_A c2 h2
      · cases d3 <;> simp at hx; exact hx ▸ hc_in_A c3 h3
      · cases d4 <;> simp at hx; exact hx ▸ hc_in_A c4 h4
    have hmk_card : ∀ d0 d1 d2 d3 d4, (mkSet d0 d1 d2 d3 d4).card = tupleWt d0 d1 d2 d3 d4 := by
      intro d0 d1 d2 d3 d4
      have h01 := (hc_ne_g c1 h1).symm
      have h02 := (hc_ne_g c2 h2).symm
      have h03 := (hc_ne_g c3 h3).symm
      have h04 := (hc_ne_g c4 h4).symm
      unfold mkSet tupleWt
      cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> cases d4 <;>
        simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
    have hmk_sig : ∀ d0 d1 d2 d3 d4,
        (sigP (∑ j ∈ mkSet d0 d1 d2 d3 d4, bucketResP π j) ^^^ (if g ∈ mkSet d0 d1 d2 d3 d4 then 3 else 0)) =
        tupleSig h (bucketResP π c1) (bucketResP π c2) (bucketResP π c3) (bucketResP π c4) d0 d1 d2 d3 d4 := by
      intro d0 d1 d2 d3 d4
      have h01 := (hc_ne_g c1 h1).symm
      have h02 := (hc_ne_g c2 h2).symm
      have h03 := (hc_ne_g c3 h3).symm
      have h04 := (hc_ne_g c4 h4).symm
      have hsum_eq : (∑ j ∈ mkSet d0 d1 d2 d3 d4, bucketResP π j) =
          (if d0 then h else 0) + (if d1 then bucketResP π c1 else 0) +
          (if d2 then bucketResP π c2 else 0) + (if d3 then bucketResP π c3 else 0) +
          (if d4 then bucketResP π c4 else 0) := by
        unfold mkSet
        cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> cases d4 <;>
          simp [h, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, add_assoc]
      have hmem_g : (g ∈ mkSet d0 d1 d2 d3 d4) ↔ d0 = true := by
        unfold mkSet
        cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> cases d4 <;>
          simp [h01, h02, h03, h04]
      rw [hsum_eq]
      unfold tupleSig
      simp [hmem_g]
    have hpair_eq : ∀ d0 d1 d2 d3 d4 f0 f1 f2 f3 f4,
        tupleWt d0 d1 d2 d3 d4 = tupleWt f0 f1 f2 f3 f4 →
        tupleSig h (bucketResP π c1) (bucketResP π c2) (bucketResP π c3) (bucketResP π c4) d0 d1 d2 d3 d4 =
        tupleSig h (bucketResP π c1) (bucketResP π c2) (bucketResP π c3) (bucketResP π c4) f0 f1 f2 f3 f4 := by
      intro d0 d1 d2 d3 d4 f0 f1 f2 f3 f4 hwt
      rw [← hmk_sig, ← hmk_sig]
      have hval := hsym (mkSet d0 d1 d2 d3 d4) (mkSet f0 f1 f2 f3 f4)
        (by rw [Finset.inter_eq_left.mpr (hmk_sub ..), Finset.inter_eq_left.mpr (hmk_sub ..),
                hmk_card, hmk_card, hwt])
        (by
          have hdB : Disjoint (mkSet d0 d1 d2 d3 d4) B := Finset.disjoint_of_subset_left (hmk_sub ..) hdisj
          have hfB : Disjoint (mkSet f0 f1 f2 f3 f4) B := Finset.disjoint_of_subset_left (hmk_sub ..) hdisj
          rw [Finset.disjoint_iff_inter_eq_empty.mp hdB, Finset.disjoint_iff_inter_eq_empty.mp hfB])
      exact sigP_eq_of_values hN π _ _ hval.1 hval.2
    cases e0 <;> cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;>
      exact hpair_eq _ _ _ _ _ _ _ _ _ _ rfl
  -- Extract 4 fixed distinct companions `c1, c2, c3, c4 ∈ A'`.
  obtain ⟨T4, hT4sub, hT4card⟩ := Finset.exists_subset_card_eq hA'card
  obtain ⟨c1, hc1, hT3card⟩ : ∃ c1 ∈ T4, (T4.erase c1).card = 3 := by
    obtain ⟨c1, hc1⟩ := Finset.card_pos.mp (by omega : 0 < T4.card)
    exact ⟨c1, hc1, by rw [Finset.card_erase_of_mem hc1, hT4card]⟩
  obtain ⟨c2, hc2, hT2card⟩ : ∃ c2 ∈ T4.erase c1, ((T4.erase c1).erase c2).card = 2 := by
    obtain ⟨c2, hc2⟩ := Finset.card_pos.mp (by omega : 0 < (T4.erase c1).card)
    exact ⟨c2, hc2, by rw [Finset.card_erase_of_mem hc2, hT3card]⟩
  obtain ⟨c3, hc3, hT1card⟩ : ∃ c3 ∈ (T4.erase c1).erase c2, (((T4.erase c1).erase c2).erase c3).card = 1 := by
    obtain ⟨c3, hc3⟩ := Finset.card_pos.mp (by omega : 0 < ((T4.erase c1).erase c2).card)
    exact ⟨c3, hc3, by rw [Finset.card_erase_of_mem hc3, hT2card]⟩
  obtain ⟨c4, hc4⟩ := Finset.card_pos.mp (by omega : 0 < (((T4.erase c1).erase c2).erase c3).card)
  have hc1A : c1 ∈ A' := hT4sub hc1
  have hc2A : c2 ∈ A' := hT4sub (Finset.mem_erase.mp hc2).2
  have hc3A : c3 ∈ A' := hT4sub (Finset.mem_erase.mp (Finset.mem_erase.mp hc3).2).2
  have hc4A : c4 ∈ A' := hT4sub (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc4).2).2).2
  have h12 : c1 ≠ c2 := (Finset.mem_erase.mp hc2).1.symm
  have h13 : c1 ≠ c3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc3).2).1.symm
  have h14 : c1 ≠ c4 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc4).2).2).1.symm
  have h23 : c2 ≠ c3 := (Finset.mem_erase.mp hc3).1.symm
  have h24 : c2 ≠ c4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc4).2).1.symm
  have h34 : c3 ≠ c4 := (Finset.mem_erase.mp hc4).1.symm
  -- Determine `(h, a0)` from `(c1, c2, c3, c4)` and show EVERY `c ∈ A'` has `bucketResP π c = a0`.
  have hbase := hcomp_tuple c1 c2 c3 c4 hc1A hc2A hc3A hc4A h12 h13 h14 h23 h24 h34
  let a0 : ZMod 8 := if h = 6 then 4 else 0
  have ha0_cases : (h = 2 ∧ a0 = 0) ∨ (h = 5 ∧ a0 = 0) ∨ (h = 6 ∧ a0 = 4) := by
    have h26 : (2 : ZMod 8) ≠ 6 := by decide
    have h56 : (5 : ZMod 8) ≠ 6 := by decide
    rcases hbase with ⟨hh, _⟩ | ⟨hh, _⟩ | ⟨hh, _⟩
    · left; exact ⟨hh, by simp [a0, hh, h26]⟩
    · right; left; exact ⟨hh, by simp [a0, hh, h56]⟩
    · right; right; exact ⟨hh, by simp [a0, hh]⟩
  have hall_A' : ∀ c ∈ A', bucketResP π c = a0 := by
    intro c hc
    have hfrom_tuple : (h = 2 ∧ bucketResP π c = 0) ∨ (h = 5 ∧ bucketResP π c = 0) ∨
        (h = 6 ∧ bucketResP π c = 4) := by
      have h3 : 3 ≤ (A'.erase c).card := by rw [Finset.card_erase_of_mem hc]; omega
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h3
      obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu1, hUcard]; omega : 0 < (U.erase u1).card)
      obtain ⟨u3, hu3⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu2, Finset.card_erase_of_mem hu1, hUcard]; omega : 0 < ((U.erase u1).erase u2).card)
      have hu1' := hUsub hu1
      have hu2' := hUsub (Finset.mem_erase.mp hu2).2
      have hu3' := hUsub (Finset.mem_erase.mp (Finset.mem_erase.mp hu3).2).2
      exact hcomp_tuple c u1 u2 u3 hc
        (Finset.mem_erase.mp hu1').2 (Finset.mem_erase.mp hu2').2 (Finset.mem_erase.mp hu3').2
        (Finset.mem_erase.mp hu1').1.symm (Finset.mem_erase.mp hu2').1.symm (Finset.mem_erase.mp hu3').1.symm
        (Finset.mem_erase.mp hu2).1.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hu3).2).1.symm
        (Finset.mem_erase.mp hu3).1.symm
    rcases ha0_cases with ⟨hh, ha⟩ | ⟨hh, ha⟩ | ⟨hh, ha⟩ <;>
      rcases hfrom_tuple with ⟨hh', hr⟩ | ⟨hh', hr⟩ | ⟨hh', hr⟩ <;>
      rw [ha, hr]
    all_goals (rw [hh] at hh'; exact absurd hh' (by decide))
  -- Now every subset `S ⊆ B` has `outsideAllowed h a0 (∑ j ∈ S, bucketResP π j) = true`.
  have hB_allowed : ∀ S : Finset (Fin p), S ⊆ B →
      outsideAllowed h a0 (∑ j ∈ S, bucketResP π j) = true := by
    intro S hSB
    unfold outsideAllowed
    rw [decide_eq_true_iff]
    intro j
    let T (k : Fin 4) : Finset (Fin p) :=
      match k with
      | ⟨0, _⟩ => ∅
      | ⟨1, _⟩ => {c2}
      | ⟨2, _⟩ => {c2, c3}
      | ⟨3, _⟩ => {c2, c3, c4}
    have hT_sub_A' : ∀ k : Fin 4, T k ⊆ A' := fun k => by
      fin_cases k <;> simp [T, Finset.insert_subset_iff, hc2A, hc3A, hc4A]
    have hT_sub_A : ∀ k : Fin 4, T k ⊆ A := fun k x hx => (Finset.mem_erase.mp (hT_sub_A' k hx)).2
    have hT_not_g : ∀ k : Fin 4, g ∉ T k := fun k hg => (Finset.mem_erase.mp (hT_sub_A' k hg)).1 rfl
    have hT_not_c1 : ∀ k : Fin 4, c1 ∉ T k := fun k => by
      fin_cases k <;> simp [T, h12, h13, h14]
    have hT_sum : ∀ k : Fin 4, (∑ x ∈ T k, bucketResP π x) = (k.val : ZMod 8) * a0 := fun k => by
      fin_cases k
      · simp [T]
      · simp [T, hall_A' c2 hc2A]
      · simp [T, Finset.sum_pair h23, hall_A' c2 hc2A, hall_A' c3 hc3A]; ring
      · rw [show T 3 = insert c2 {c3, c4} from rfl,
            Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34,
            hall_A' c2 hc2A, hall_A' c3 hc3A, hall_A' c4 hc4A]
        change a0 + (a0 + a0) = (3 : ZMod 8) * a0; ring
    let S1 : Finset (Fin p) := insert g (T j ∪ S)
    let S2 : Finset (Fin p) := insert c1 (T j ∪ S)
    have hdisj_SA : Disjoint S A := Finset.disjoint_of_subset_left hSB hdisj.symm
    have hgS : g ∉ S := Finset.disjoint_right.mp hdisj_SA hgA
    have hc1S : c1 ∉ S := Finset.disjoint_right.mp hdisj_SA (Finset.mem_erase.mp hc1A).2
    have hdisj_TS : Disjoint (T j) S := Finset.disjoint_of_subset_left (hT_sub_A j) (Finset.disjoint_of_subset_right hSB hdisj)
    have hS1A : S1 ∩ A = insert g (T j) := by
      ext x
      simp only [S1, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hT | hS, hxA⟩
        · exact Or.inl rfl
        · exact Or.inr hT
        · exact absurd hxA (Finset.disjoint_left.mp hdisj_SA hS)
      · rintro (rfl | hT)
        · exact ⟨Or.inl rfl, hgA⟩
        · exact ⟨Or.inr (Or.inl hT), hT_sub_A j hT⟩
    have hS2A : S2 ∩ A = insert c1 (T j) := by
      ext x
      simp only [S2, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hT | hS, hxA⟩
        · exact Or.inl rfl
        · exact Or.inr hT
        · exact absurd hxA (Finset.disjoint_left.mp hdisj_SA hS)
      · rintro (rfl | hT)
        · exact ⟨Or.inl rfl, (Finset.mem_erase.mp hc1A).2⟩
        · exact ⟨Or.inr (Or.inl hT), hT_sub_A j hT⟩
    have hS1B : S1 ∩ B = S := by
      ext x
      simp only [S1, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hT | hS, hxB⟩
        · exact absurd hxB (Finset.disjoint_left.mp hdisj hgA)
        · exact absurd hxB (Finset.disjoint_left.mp hdisj (hT_sub_A j hT))
        · exact hS
      · intro hxS; exact ⟨Or.inr (Or.inr hxS), hSB hxS⟩
    have hS2B : S2 ∩ B = S := by
      ext x
      simp only [S2, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | hT | hS, hxB⟩
        · exact absurd hxB (Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hc1A).2)
        · exact absurd hxB (Finset.disjoint_left.mp hdisj (hT_sub_A j hT))
        · exact hS
      · intro hxS; exact ⟨Or.inr (Or.inr hxS), hSB hxS⟩
    have hval := hsym S1 S2
      (by rw [hS1A, hS2A, Finset.card_insert_of_notMem (hT_not_g j),
              Finset.card_insert_of_notMem (hT_not_c1 j)])
      (by rw [hS1B, hS2B])
    have hg1 : g ∈ S1 := Finset.mem_insert_self g _
    have hg2 : g ∉ S2 := by
      simp only [S2, Finset.mem_insert, Finset.mem_union, not_or]
      exact ⟨(Finset.mem_erase.mp hc1A).1.symm, hT_not_g j, hgS⟩
    have hxor := sigP_xor3_of_swap hN π S1 S2 hval.1 hval.2 hg1 hg2
    have hsum1 : (∑ x ∈ S1, bucketResP π x) = (∑ x ∈ S, bucketResP π x) + (j.val : ZMod 8) * a0 + h := by
      simp only [S1]
      rw [Finset.sum_insert (by simp [hT_not_g j, hgS]), Finset.sum_union hdisj_TS, hT_sum j]
      change h + ((j.val : ZMod 8) * a0 + ∑ x ∈ S, bucketResP π x) = _
      ring
    have hsum2 : (∑ x ∈ S2, bucketResP π x) = (∑ x ∈ S, bucketResP π x) + (j.val : ZMod 8) * a0 + a0 := by
      simp only [S2]
      rw [Finset.sum_insert (by simp [hT_not_c1 j, hc1S]), Finset.sum_union hdisj_TS, hT_sum j, hall_A' c1 hc1A]
      ring
    rw [hsum1, hsum2] at hxor
    exact hxor
  -- All singletons in B have the same `sigP`, and all pairs in B have the same `sigP`.
  have hB_sing_eq : ∀ x ∈ B, ∀ y ∈ B, sigP (bucketResP π x) = sigP (bucketResP π y) := by
    intro x hx y hy
    have hxA : x ∉ A := Finset.disjoint_right.mp hdisj hx
    have hyA : y ∉ A := Finset.disjoint_right.mp hdisj hy
    have hval := hsym {x} {y} (by simp [hxA, hyA]) (by simp [hx, hy])
    have heq := sigP_eq_of_values hN π {x} {y} hval.1 hval.2
    have hxg : g ∉ ({x} : Finset (Fin p)) := fun h => hxA (Finset.mem_singleton.mp h ▸ hgA)
    have hyg : g ∉ ({y} : Finset (Fin p)) := fun h => hyA (Finset.mem_singleton.mp h ▸ hgA)
    simpa [g, hxg, hyg] using heq
  have hB_pair_eq : ∀ x1 ∈ B, ∀ y1 ∈ B, x1 ≠ y1 → ∀ x2 ∈ B, ∀ y2 ∈ B, x2 ≠ y2 →
      sigP (bucketResP π x1 + bucketResP π y1) = sigP (bucketResP π x2 + bucketResP π y2) := by
    intro x1 hx1 y1 hy1 hne1 x2 hx2 y2 hy2 hne2
    have hsub1 : ({x1, y1} : Finset (Fin p)) ⊆ B := by simp [Finset.insert_subset_iff, hx1, hy1]
    have hsub2 : ({x2, y2} : Finset (Fin p)) ⊆ B := by simp [Finset.insert_subset_iff, hx2, hy2]
    have hval := hsym {x1, y1} {x2, y2}
      (by
        rw [Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hsub1 hdisj.symm),
            Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hsub2 hdisj.symm)])
      (by
        rw [Finset.inter_eq_left.mpr hsub1, Finset.inter_eq_left.mpr hsub2,
            Finset.card_pair hne1, Finset.card_pair hne2])
    have heq := sigP_eq_of_values hN π {x1, y1} {x2, y2} hval.1 hval.2
    have hg1 : g ∉ ({x1, y1} : Finset (Fin p)) := fun h => Finset.disjoint_left.mp hdisj hgA (hsub1 h)
    have hg2 : g ∉ ({x2, y2} : Finset (Fin p)) := fun h => Finset.disjoint_left.mp hdisj hgA (hsub2 h)
    simpa [g, hg1, hg2, Finset.sum_pair hne1, Finset.sum_pair hne2] using heq
  -- Total sum of residues is 7 (mod 8).
  have htotal7 : h + (A'.card : ZMod 8) * a0 + ∑ x ∈ B, bucketResP π x = 7 := by
    have h1 : (∑ x : Fin p, bucketResP π x) = 7 := by
      rw [sum_bucketResP, ← ZMod.natCast_mod, hN]; rfl
    rw [← hcover, Finset.sum_union hdisj] at h1
    have hA_split : (∑ x ∈ A, bucketResP π x) = h + (A'.card : ZMod 8) * a0 := by
      have : A = insert g A' := (Finset.insert_erase hgA).symm
      rw [this, Finset.sum_insert (Finset.notMem_erase g A),
          Finset.sum_congr rfl (fun c hc => hall_A' c hc), Finset.sum_const, nsmul_eq_mul]
    rw [hA_split] at h1
    exact h1
  -- Case split on `(h, a0) ∈ {(2, 0), (6, 4), (5, 0)}`.
  rcases ha0_cases with ⟨hh, ha⟩ | ⟨hh, ha⟩ | ⟨hh, ha⟩
  · -- Case `(2, 0)` and `(6, 4)` share the exact same outside set `{0, 1, 4, 5}`!
    have hallB_set : ∀ S : Finset (Fin p), S ⊆ B →
        let s := ∑ x ∈ S, bucketResP π x
        s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5 := fun S hSB => by
      have := hB_allowed S hSB
      rw [hh, ha] at this
      exact (outsideAllowed_20 _).mp this
    have hallB_even : ∀ x ∈ B, bucketResP π x = 0 ∨ bucketResP π x = 4 := by
      obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hb0_mem : bucketResP π b0 = 0 ∨ bucketResP π b0 = 1 ∨ bucketResP π b0 = 4 ∨ bucketResP π b0 = 5 := by
        simpa using hallB_set {b0} (Finset.singleton_subset_iff.mpr hb0)
      rcases hb0_mem with h0 | h1 | h4 | h5
      · intro x hx
        have hxm : bucketResP π x = 0 ∨ bucketResP π x = 1 ∨ bucketResP π x = 4 ∨ bucketResP π x = 5 := by
          simpa using hallB_set {x} (Finset.singleton_subset_iff.mpr hx)
        have hsig := hB_sing_eq x hx b0 hb0
        rw [h0] at hsig
        rcases hxm with hx0 | hx1 | hx4 | hx5
        · exact Or.inl hx0
        · rw [hx1] at hsig; exact absurd hsig (by decide)
        · rw [hx4] at hsig; exact absurd hsig (by decide)
        · rw [hx5] at hsig; exact absurd hsig (by decide)
      · -- `b0` has residue 1 -> contradiction!
        have hall14 : ∀ x ∈ B, bucketResP π x = 1 ∨ bucketResP π x = 4 := by
          intro x hx
          have hxm : bucketResP π x = 0 ∨ bucketResP π x = 1 ∨ bucketResP π x = 4 ∨ bucketResP π x = 5 := by
            simpa using hallB_set {x} (Finset.singleton_subset_iff.mpr hx)
          have hsig := hB_sing_eq x hx b0 hb0
          rw [h1] at hsig
          rcases hxm with hx0 | hx1 | hx4 | hx5
          · rw [hx0] at hsig; exact absurd hsig (by decide)
          · exact Or.inl hx1
          · exact Or.inr hx4
          · rw [hx5] at hsig; exact absurd hsig (by decide)
        -- Every `x ∈ B.erase b0` cannot have residue 1 (since `1 + 1 = 2`), so must have residue 4!
        have hrest4 : ∀ x ∈ B.erase b0, bucketResP π x = 4 := by
          intro x hx
          have hxB := (Finset.mem_erase.mp hx).2
          have hne := (Finset.mem_erase.mp hx).1
          rcases hall14 x hxB with hx1 | hx4
          · have hpair := hallB_set {b0, x} (by simp [Finset.insert_subset_iff, hb0, hxB])
            rw [Finset.sum_pair hne.symm, h1, hx1] at hpair
            exact absurd hpair (by decide)
          · exact hx4
        -- Since `|B.erase b0| ≥ 4 ≥ 2`, pick `b1 ≠ b2 ∈ B.erase b0`: pair `{b0, b1}` has sum 5, `{b1, b2}` has sum 0.
        obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by rw [Finset.card_erase_of_mem hb0]; omega : 1 < (B.erase b0).card)
        have hpeq := hB_pair_eq b0 hb0 b1 (Finset.mem_erase.mp hb1).2 (Finset.mem_erase.mp hb1).1.symm
          b1 (Finset.mem_erase.mp hb1).2 b2 (Finset.mem_erase.mp hb2).2 hb12
        rw [h1, hrest4 b1 hb1, hrest4 b2 hb2] at hpeq
        exact absurd hpeq (by decide)
      · -- `b0` has residue 4 -> no element of B can have residue 1 (same contradiction), so all are 4!
        intro x hx
        have hxm : bucketResP π x = 0 ∨ bucketResP π x = 1 ∨ bucketResP π x = 4 ∨ bucketResP π x = 5 := by
          simpa using hallB_set {x} (Finset.singleton_subset_iff.mpr hx)
        have hsig := hB_sing_eq x hx b0 hb0
        rw [h4] at hsig
        rcases hxm with hx0 | hx1 | hx4 | hx5
        · rw [hx0] at hsig; exact absurd hsig (by decide)
        · -- `x` has residue 1 -> exact same contradiction via `B.erase x`!
          have hall14 : ∀ y ∈ B, bucketResP π y = 1 ∨ bucketResP π y = 4 := by
            intro y hy
            have hym : bucketResP π y = 0 ∨ bucketResP π y = 1 ∨ bucketResP π y = 4 ∨ bucketResP π y = 5 := by
              simpa using hallB_set {y} (Finset.singleton_subset_iff.mpr hy)
            have hsig' := hB_sing_eq y hy b0 hb0
            rw [h4] at hsig'
            rcases hym with hy0 | hy1 | hy4 | hy5
            · rw [hy0] at hsig'; exact absurd hsig' (by decide)
            · exact Or.inl hy1
            · exact Or.inr hy4
            · rw [hy5] at hsig'; exact absurd hsig' (by decide)
          have hrest4 : ∀ y ∈ B.erase x, bucketResP π y = 4 := by
            intro y hy
            have hyB := (Finset.mem_erase.mp hy).2
            have hne := (Finset.mem_erase.mp hy).1
            rcases hall14 y hyB with hy1 | hy4
            · have hpair := hallB_set {x, y} (by simp [Finset.insert_subset_iff, hx, hyB])
              rw [Finset.sum_pair hne.symm, hx1, hy1] at hpair
              exact absurd hpair (by decide)
            · exact hy4
          obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by rw [Finset.card_erase_of_mem hx]; omega : 1 < (B.erase x).card)
          have hpeq := hB_pair_eq x hx b1 (Finset.mem_erase.mp hb1).2 (Finset.mem_erase.mp hb1).1.symm
            b1 (Finset.mem_erase.mp hb1).2 b2 (Finset.mem_erase.mp hb2).2 hb12
          rw [hx1, hrest4 b1 hb1, hrest4 b2 hb2] at hpeq
          exact absurd hpeq (by decide)
        · exact Or.inr hx4
        · rw [hx5] at hsig; exact absurd hsig (by decide)
      · -- `b0` has residue 5 -> all elements of B have residue 5 -> pair sum is `5 + 5 = 2`!
        obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb0]; omega : 0 < (B.erase b0).card)
        have hb1B := (Finset.mem_erase.mp hb1).2
        have hb1ne := (Finset.mem_erase.mp hb1).1
        have hxm : bucketResP π b1 = 0 ∨ bucketResP π b1 = 1 ∨ bucketResP π b1 = 4 ∨ bucketResP π b1 = 5 := by
          simpa using hallB_set {b1} (Finset.singleton_subset_iff.mpr hb1B)
        have hsig := hB_sing_eq b1 hb1B b0 hb0
        rw [h5] at hsig
        have hb1_5 : bucketResP π b1 = 5 := by
          rcases hxm with h' | h' | h' | h'
          · rw [h'] at hsig; exact absurd hsig (by decide)
          · rw [h'] at hsig; exact absurd hsig (by decide)
          · rw [h'] at hsig; exact absurd hsig (by decide)
          · exact h'
        have hpair := hallB_set {b0, b1} (by simp [Finset.insert_subset_iff, hb0, hb1B])
        rw [Finset.sum_pair hb1ne.symm, h5, hb1_5] at hpair
        exact absurd hpair (by decide)
    -- Every `x ∈ B` has even residue (`0` or `4`), and `h = 2, a0 = 0`, contradicting total `= 7`!
    have hB_even : (∑ x ∈ B, bucketResP π x).val % 2 = 0 := by
      have hsub_even : ∀ S : Finset (Fin p), (∀ x ∈ S, bucketResP π x = 0 ∨ bucketResP π x = 4) →
          (∑ x ∈ S, bucketResP π x).val % 2 = 0 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a S ha ih =>
          intro hS
          rw [Finset.sum_insert ha]
          have hae := hS a (Finset.mem_insert_self a S)
          have hSe := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
          have hval_add : ∀ u v : ZMod 8, u.val % 2 = 0 → v.val % 2 = 0 → (u + v).val % 2 = 0 := by decide
          refine hval_add _ _ ?_ hSe
          rcases hae with h' | h' <;> rw [h'] <;> decide
      exact hsub_even B hallB_even
    rw [hh, ha, mul_zero, add_zero] at htotal7
    have hcontra : (2 + ∑ x ∈ B, bucketResP π x).val % 2 = (7 : ZMod 8).val % 2 := by
      rw [htotal7]
    have hval_2 : ∀ v : ZMod 8, v.val % 2 = 0 → (2 + v).val % 2 = 0 := by decide
    have h0 := hval_2 _ hB_even
    rw [h0] at hcontra
    exact absurd hcontra (by decide)
  · -- Case `(5, 0)`: outside set is `{0, 1, 2}`, all distinct `sigP`!
    have hallB_set : ∀ S : Finset (Fin p), S ⊆ B →
        let s := ∑ x ∈ S, bucketResP π x
        s = 0 ∨ s = 1 ∨ s = 2 := fun S hSB => by
      have := hB_allowed S hSB
      rw [hh, ha] at this
      exact (outsideAllowed_50 _).mp this
    have hallB_zero : ∀ x ∈ B, bucketResP π x = 0 := by
      obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hb0_mem : bucketResP π b0 = 0 ∨ bucketResP π b0 = 1 ∨ bucketResP π b0 = 2 := by
        simpa using hallB_set {b0} (Finset.singleton_subset_iff.mpr hb0)
      have hall_eq : ∀ x ∈ B, bucketResP π x = bucketResP π b0 := by
        intro x hx
        have hxm : bucketResP π x = 0 ∨ bucketResP π x = 1 ∨ bucketResP π x = 2 := by
          simpa using hallB_set {x} (Finset.singleton_subset_iff.mpr hx)
        have hsig := hB_sing_eq x hx b0 hb0
        rcases hb0_mem with h' | h' | h' <;> rcases hxm with hx' | hx' | hx' <;>
          rw [h', hx'] at hsig ⊢
        all_goals exact absurd hsig (by decide)
      rcases hb0_mem with h0 | h1 | h2
      · intro x hx; rw [hall_eq x hx, h0]
      · -- Three elements of B give `1 + 1 + 1 = 3 ∉ {0, 1, 2}`!
        obtain ⟨U3, hU3sub, hU3card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ B.card)
        have hsum3 : (∑ x ∈ U3, bucketResP π x) = 3 := by
          rw [Finset.sum_congr rfl (fun x hx => (hall_eq x (hU3sub hx)).trans h1),
              Finset.sum_const, hU3card]; rfl
        have hmem3 := hallB_set U3 hU3sub
        rw [hsum3] at hmem3
        exact absurd hmem3 (by decide)
      · -- Two elements of B give `2 + 2 = 4 ∉ {0, 1, 2}`!
        obtain ⟨U2, hU2sub, hU2card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ B.card)
        have hsum2 : (∑ x ∈ U2, bucketResP π x) = 4 := by
          rw [Finset.sum_congr rfl (fun x hx => (hall_eq x (hU2sub hx)).trans h2),
              Finset.sum_const, hU2card]; rfl
        have hmem2 := hallB_set U2 hU2sub
        rw [hsum2] at hmem2
        exact absurd hmem2 (by decide)
    rw [hh, ha, mul_zero, add_zero, Finset.sum_eq_zero hallB_zero, add_zero] at htotal7
    exact absurd htotal7 (by decide)
  · -- Case `(6, 4)`: exact same outside set `{0, 1, 4, 5}`, and `6 + A'.card * 4 + even` is even ≠ 7!
    have hallB_set : ∀ S : Finset (Fin p), S ⊆ B →
        let s := ∑ x ∈ S, bucketResP π x
        s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 5 := fun S hSB => by
      have := hB_allowed S hSB
      rw [hh, ha] at this
      exact (outsideAllowed_64 _).mp this
    have hallB_even : ∀ x ∈ B, bucketResP π x = 0 ∨ bucketResP π x = 4 := by
      obtain ⟨b0, hb0⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hb0_mem : bucketResP π b0 = 0 ∨ bucketResP π b0 = 1 ∨ bucketResP π b0 = 4 ∨ bucketResP π b0 = 5 := by
        simpa using hallB_set {b0} (Finset.singleton_subset_iff.mpr hb0)
      rcases hb0_mem with h0 | h1 | h4 | h5
      · intro x hx
        have hxm : bucketResP π x = 0 ∨ bucketResP π x = 1 ∨ bucketResP π x = 4 ∨ bucketResP π x = 5 := by
          simpa using hallB_set {x} (Finset.singleton_subset_iff.mpr hx)
        have hsig := hB_sing_eq x hx b0 hb0
        rw [h0] at hsig
        rcases hxm with hx0 | hx1 | hx4 | hx5
        · exact Or.inl hx0
        · rw [hx1] at hsig; exact absurd hsig (by decide)
        · rw [hx4] at hsig; exact absurd hsig (by decide)
        · rw [hx5] at hsig; exact absurd hsig (by decide)
      · have hall14 : ∀ x ∈ B, bucketResP π x = 1 ∨ bucketResP π x = 4 := by
          intro x hx
          have hxm : bucketResP π x = 0 ∨ bucketResP π x = 1 ∨ bucketResP π x = 4 ∨ bucketResP π x = 5 := by
            simpa using hallB_set {x} (Finset.singleton_subset_iff.mpr hx)
          have hsig := hB_sing_eq x hx b0 hb0
          rw [h1] at hsig
          rcases hxm with hx0 | hx1 | hx4 | hx5
          · rw [hx0] at hsig; exact absurd hsig (by decide)
          · exact Or.inl hx1
          · exact Or.inr hx4
          · rw [hx5] at hsig; exact absurd hsig (by decide)
        have hrest4 : ∀ x ∈ B.erase b0, bucketResP π x = 4 := by
          intro x hx
          have hxB := (Finset.mem_erase.mp hx).2
          have hne := (Finset.mem_erase.mp hx).1
          rcases hall14 x hxB with hx1 | hx4
          · have hpair := hallB_set {b0, x} (by simp [Finset.insert_subset_iff, hb0, hxB])
            rw [Finset.sum_pair hne.symm, h1, hx1] at hpair
            exact absurd hpair (by decide)
          · exact hx4
        obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by rw [Finset.card_erase_of_mem hb0]; omega : 1 < (B.erase b0).card)
        have hpeq := hB_pair_eq b0 hb0 b1 (Finset.mem_erase.mp hb1).2 (Finset.mem_erase.mp hb1).1.symm
          b1 (Finset.mem_erase.mp hb1).2 b2 (Finset.mem_erase.mp hb2).2 hb12
        rw [h1, hrest4 b1 hb1, hrest4 b2 hb2] at hpeq
        exact absurd hpeq (by decide)
      · intro x hx
        have hxm : bucketResP π x = 0 ∨ bucketResP π x = 1 ∨ bucketResP π x = 4 ∨ bucketResP π x = 5 := by
          simpa using hallB_set {x} (Finset.singleton_subset_iff.mpr hx)
        have hsig := hB_sing_eq x hx b0 hb0
        rw [h4] at hsig
        rcases hxm with hx0 | hx1 | hx4 | hx5
        · rw [hx0] at hsig; exact absurd hsig (by decide)
        · have hall14 : ∀ y ∈ B, bucketResP π y = 1 ∨ bucketResP π y = 4 := by
            intro y hy
            have hym : bucketResP π y = 0 ∨ bucketResP π y = 1 ∨ bucketResP π y = 4 ∨ bucketResP π y = 5 := by
              simpa using hallB_set {y} (Finset.singleton_subset_iff.mpr hy)
            have hsig' := hB_sing_eq y hy b0 hb0
            rw [h4] at hsig'
            rcases hym with hy0 | hy1 | hy4 | hy5
            · rw [hy0] at hsig'; exact absurd hsig' (by decide)
            · exact Or.inl hy1
            · exact Or.inr hy4
            · rw [hy5] at hsig'; exact absurd hsig' (by decide)
          have hrest4 : ∀ y ∈ B.erase x, bucketResP π y = 4 := by
            intro y hy
            have hyB := (Finset.mem_erase.mp hy).2
            have hne := (Finset.mem_erase.mp hy).1
            rcases hall14 y hyB with hy1 | hy4
            · have hpair := hallB_set {x, y} (by simp [Finset.insert_subset_iff, hx, hyB])
              rw [Finset.sum_pair hne.symm, hx1, hy1] at hpair
              exact absurd hpair (by decide)
            · exact hy4
          obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by rw [Finset.card_erase_of_mem hx]; omega : 1 < (B.erase x).card)
          have hpeq := hB_pair_eq x hx b1 (Finset.mem_erase.mp hb1).2 (Finset.mem_erase.mp hb1).1.symm
            b1 (Finset.mem_erase.mp hb1).2 b2 (Finset.mem_erase.mp hb2).2 hb12
          rw [hx1, hrest4 b1 hb1, hrest4 b2 hb2] at hpeq
          exact absurd hpeq (by decide)
        · exact Or.inr hx4
        · rw [hx5] at hsig; exact absurd hsig (by decide)
      · obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb0]; omega : 0 < (B.erase b0).card)
        have hb1B := (Finset.mem_erase.mp hb1).2
        have hb1ne := (Finset.mem_erase.mp hb1).1
        have hxm : bucketResP π b1 = 0 ∨ bucketResP π b1 = 1 ∨ bucketResP π b1 = 4 ∨ bucketResP π b1 = 5 := by
          simpa using hallB_set {b1} (Finset.singleton_subset_iff.mpr hb1B)
        have hsig := hB_sing_eq b1 hb1B b0 hb0
        rw [h5] at hsig
        have hb1_5 : bucketResP π b1 = 5 := by
          rcases hxm with h' | h' | h' | h'
          · rw [h'] at hsig; exact absurd hsig (by decide)
          · rw [h'] at hsig; exact absurd hsig (by decide)
          · rw [h'] at hsig; exact absurd hsig (by decide)
          · exact h'
        have hpair := hallB_set {b0, b1} (by simp [Finset.insert_subset_iff, hb0, hb1B])
        rw [Finset.sum_pair hb1ne.symm, h5, hb1_5] at hpair
        exact absurd hpair (by decide)
    have hB_even : (∑ x ∈ B, bucketResP π x).val % 2 = 0 := by
      have hsub_even : ∀ S : Finset (Fin p), (∀ x ∈ S, bucketResP π x = 0 ∨ bucketResP π x = 4) →
          (∑ x ∈ S, bucketResP π x).val % 2 = 0 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a S ha ih =>
          intro hS
          rw [Finset.sum_insert ha]
          have hae := hS a (Finset.mem_insert_self a S)
          have hSe := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
          have hval_add : ∀ u v : ZMod 8, u.val % 2 = 0 → v.val % 2 = 0 → (u + v).val % 2 = 0 := by decide
          refine hval_add _ _ ?_ hSe
          rcases hae with h' | h' <;> rw [h'] <;> decide
      exact hsub_even B hallB_even
    rw [hh, ha] at htotal7
    have h4_even : ((A'.card : ZMod 8) * 4).val % 2 = 0 := by
      have : ∀ u : ZMod 8, (u * 4).val % 2 = 0 := by decide
      exact this _
    have hval_6 : ∀ u v : ZMod 8, u.val % 2 = 0 → v.val % 2 = 0 → (6 + u + v).val % 2 = 0 := by decide
    have hcontra : (6 + (A'.card : ZMod 8) * 4 + ∑ x ∈ B, bucketResP π x).val % 2 = (7 : ZMod 8).val % 2 := by
      rw [htotal7]
    rw [hval_6 _ _ h4_even hB_even] at hcontra
    exact absurd hcontra (by decide)

/-- Exported two-block symmetry exclusion for `quinticP N` (`N % 8 = 7`, `m', n' ≥ 5`). -/
theorem quinticP_no_twoBlockSym {N m' n' : ℕ} (hN : N % 8 = 7) (hm' : 5 ≤ m') (hn' : 5 ≤ n')
    (π : Fin (N + 1) → Fin (m' + n')) :
    ¬ IsTwoBlockSym m' n' (minor (quinticP N) π) := by
  intro hsym
  let L : Finset (Fin (m' + n')) := Finset.univ.filter (fun i => i.val < m')
  let R : Finset (Fin (m' + n')) := Finset.univ.filter (fun i => m' ≤ i.val)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hcover : L ∪ R = Finset.univ := by
    ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hLcard : L.card = m' := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin m')))
      (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
        Fin.ext rfl⟩)).trans (by simp)
  have hRcard : R.card = n' := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin n')))
      (fun i hi => ⟨i.val - m', by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun j _ => ⟨⟨m' + j.val, by have := j.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)).trans (by simp)
  have hLwt : ∀ S : Finset (Fin (m' + n')), leftBlockWt m' n' (indSet S) = (S ∩ L).card := fun S => by
    unfold leftBlockWt indSet; congr 1; ext i; simp [L, and_comm]
  have hRwt : ∀ S : Finset (Fin (m' + n')), rightBlockWt m' n' (indSet S) = (S ∩ R).card := fun S => by
    unfold rightBlockWt indSet; congr 1; ext i; simp [R, and_comm]
  have hLwtC : ∀ S : Finset (Fin (m' + n')), leftBlockWt m' n' (vAdd (indSet S) vOne) = m' - (S ∩ L).card := fun S => by
    have hcompl : Finset.univ.filter (fun i : Fin (m' + n') => i.val < m' ∧ vAdd (indSet S) vOne i = true) = L \ (S ∩ L) := by
      ext i
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_inter,
        vAdd, vOne, indSet]
      by_cases hi : i ∈ S <;> simp [hi]
    unfold leftBlockWt
    rw [hcompl, Finset.card_sdiff_of_subset Finset.inter_subset_right, hLcard]
  have hRwtC : ∀ S : Finset (Fin (m' + n')), rightBlockWt m' n' (vAdd (indSet S) vOne) = n' - (S ∩ R).card := fun S => by
    have hcompl : Finset.univ.filter (fun i : Fin (m' + n') => m' ≤ i.val ∧ vAdd (indSet S) vOne i = true) = R \ (S ∩ R) := by
      ext i
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_inter,
        vAdd, vOne, indSet]
      by_cases hi : i ∈ S <;> simp [hi]
    unfold rightBlockWt
    rw [hcompl, Finset.card_sdiff_of_subset Finset.inter_subset_right, hRcard]
  by_cases hg : (π 0).val < m'
  · exact quinticP_no_block_partition hN π L R hdisj hcover (by omega) (by omega)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
      (fun S₁ S₂ h1 h2 =>
        ⟨hsym _ _ (by rw [hLwt, hLwt, h1]) (by rw [hRwt, hRwt, h2]),
         hsym _ _ (by rw [hLwtC, hLwtC, h1]) (by rw [hRwtC, hRwtC, h2])⟩)
  · exact quinticP_no_block_partition hN π R L hdisj.symm (by rw [Finset.union_comm]; exact hcover)
      (by omega) (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      (fun S₁ S₂ h1 h2 =>
        ⟨hsym _ _ (by rw [hLwt, hLwt, h2]) (by rw [hRwt, hRwt, h1]),
         hsym _ _ (by rw [hLwtC, hLwtC, h2]) (by rw [hRwtC, hRwtC, h1])⟩)

theorem quinticP_noWidth5 {N : ℕ} (hN : N % 8 = 7) (π : Fin (N + 1) → Fin 11) :
    ¬ IsBlockSym 5 (minor (quinticP N) π) := by
  intro hsym
  apply quinticP_no_twoBlockSym hN (m' := 5) (n' := 6) (by omega) (by omega) π
  intro x y hL hR
  exact hsym x y hL hR

/-! ## 3. Positive Widths `1, 2, 3, 4` for `N ≥ 23, N % 8 = 7` -/

private theorem width2_layers :
    ∀ x y : Cube 2, (x 0).toNat + (x 1).toNat = (y 0).toNat + (y 1).toNat →
      xor (x 0) (phiZ8 ((if x 0 then (1 : ZMod 8) else 0) + (if x 1 then 6 else 0))) =
      xor (y 0) (phiZ8 ((if y 0 then (1 : ZMod 8) else 0) + (if y 1 then 6 else 0))) := by
  decide

private theorem width3_layers :
    ∀ x y : Cube 3, (x 0).toNat + (x 1).toNat + (x 2).toNat = (y 0).toNat + (y 1).toNat + (y 2).toNat →
      xor (x 0) (phiZ8 ((if x 1 then (2 : ZMod 8) else 0) + (if x 2 then 5 else 0))) =
      xor (y 0) (phiZ8 ((if y 1 then (2 : ZMod 8) else 0) + (if y 2 then 5 else 0))) := by
  decide

private theorem width4_layers :
    ∀ x y : Cube 4,
      (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat =
      (y 0).toNat + (y 1).toNat + (y 2).toNat + (y 3).toNat →
      xor (x 0) (phiZ8 ((if x 0 then (2 : ZMod 8) else 0) + (if x 1 then 7 else 0) +
                        (if x 2 then 7 else 0) + (if x 3 then 7 else 0))) =
      xor (y 0) (phiZ8 ((if y 0 then (2 : ZMod 8) else 0) + (if y 1 then 7 else 0) +
                        (if y 2 then 7 else 0) + (if y 3 then 7 else 0))) := by
  decide

private theorem card_interval_fin {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    (Finset.univ.filter (fun i : Fin N => a ≤ i.val ∧ i.val < b)).card = b - a := by
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (b - a))))
    (fun i hi => ⟨i.val - a, by have := (Finset.mem_filter.mp hi).2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun i hi j hj h => by
      have := (Finset.mem_filter.mp hi).2; have := (Finset.mem_filter.mp hj).2
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
    (fun j _ => ⟨⟨a + j.val, by have := j.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.isLt; dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩)).trans (by simp)

theorem quinticP_small_widths {N : ℕ} (hN : N % 8 = 7) (hN23 : 23 ≤ N)
    (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    ∃ π : Fin (N + 1) → Fin (2 * k + 1), IsBlockSym k (minor (quinticP N) π) := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · -- k = 1: projection onto slot 0
    refine ⟨fun _ => 0, fun x y hL _ => ?_⟩
    have hpin := quinticP_isPinned hN
    have hev : ∀ z : Cube 3, minor (quinticP N) (fun _ => 0) z = z 0 := fun z => by
      cases hz : z 0
      · change quinticP N (fun _ => z 0) = false
        have : (fun _ : Fin (N + 1) => z 0) = vZero := funext (fun _ => hz)
        rw [this, hpin.1]
      · change quinticP N (fun _ => z 0) = true
        have : (fun _ : Fin (N + 1) => z 0) = vOne := funext (fun _ => hz)
        rw [this, hpin.2]
    have hwt : ∀ z : Cube 3, widthLeftWt 1 z = (z 0).toNat := fun z => by
      unfold widthLeftWt
      have hEq : Finset.univ.filter (fun i : Fin 3 => i.val < 1 ∧ z i = true) =
          ({0} : Finset (Fin 3)).filter (fun i => z i = true) := by ext i; fin_cases i <;> simp
      rw [hEq]; cases h0 : z 0 <;> simp [Finset.filter_singleton, h0]
    rw [hev x, hev y]
    rw [hwt x, hwt y] at hL
    cases hx : x 0 <;> cases hy : y 0 <;> simp_all
  · -- k = 2: `(1, 6)` in slots `0, 1`, remainder `N - 7` (div by 8) in slot 0
    let π : Fin (N + 1) → Fin 5 := fun i =>
      if i.val = 0 then 0 else if 1 ≤ i.val ∧ i.val < 7 then 1 else 0
    refine ⟨π, ?_⟩
    have h1 : bucketResP π 1 = 6 := by
      unfold bucketResP
      have hEq : Finset.univ.filter (fun i : Fin N => π i.succ = 1) =
          Finset.univ.filter (fun i : Fin N => 0 ≤ i.val ∧ i.val < 6) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, Fin.val_succ]
        by_cases hlt : i.val < 6
        · have h1' : 1 ≤ i.val + 1 ∧ i.val + 1 < 7 := by omega
          simp [h1', hlt]
        · have h1' : ¬ (1 ≤ i.val + 1 ∧ i.val + 1 < 7) := by omega
          simp [hlt]
      rw [hEq, card_interval_fin (by omega) (by omega)]; rfl
    have hother : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → bucketResP π j = 0 := fun j h0 h1 => by
      unfold bucketResP
      have hemp : Finset.univ.filter (fun i : Fin N => π i.succ = j) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, π]
        split_ifs <;> intro h <;> subst h <;> simp_all
      rw [hemp]; rfl
    have h0 : bucketResP π 0 = 1 := by
      have hsum := sum_bucketResP π
      rw [Fin.sum_univ_five, h1, hother 2 (by decide) (by decide),
          hother 3 (by decide) (by decide), hother 4 (by decide) (by decide),
          ← ZMod.natCast_mod, hN] at hsum
      have h7 : ((7 : ℕ) : ZMod 8) = 7 := rfl
      rw [h7] at hsum
      simp only [add_zero] at hsum
      rw [eq_sub_of_add_eq hsum]; decide
    have hev : ∀ y : Cube 5, minor (quinticP N) π y =
        xor (y 0) (phiZ8 ((if y 0 then (1 : ZMod 8) else 0) + (if y 1 then 6 else 0))) := fun y => by
      rw [minor_quinticP_eval]
      have hg : π 0 = 0 := by simp [π]
      rw [hg, Fin.sum_univ_five, h0, h1, hother 2 (by decide) (by decide),
          hother 3 (by decide) (by decide), hother 4 (by decide) (by decide)]
      simp
    intro x y hL _
    rw [hev x, hev y]
    have hwt : ∀ z : Cube 5, widthLeftWt 2 z = (z 0).toNat + (z 1).toNat := fun z => by
      unfold widthLeftWt
      have hEq : Finset.univ.filter (fun i : Fin 5 => i.val < 2 ∧ z i = true) =
          ({0, 1} : Finset (Fin 5)).filter (fun i => z i = true) := by ext i; fin_cases i <;> simp
      rw [hEq]
      cases h0 : z 0 <;> cases h1 : z 1 <;> simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]
    rw [hwt x, hwt y] at hL
    exact width2_layers (fun i => x ⟨i.val, by omega⟩) (fun i => y ⟨i.val, by omega⟩) hL
  · -- k = 3: `(0, 2, 5)` in slots `0, 1, 2`, remainder `N - 7` in slot 0
    let π : Fin (N + 1) → Fin 7 := fun i =>
      if i.val = 0 then 0
      else if 1 ≤ i.val ∧ i.val < 3 then 1
      else if 3 ≤ i.val ∧ i.val < 8 then 2
      else 0
    refine ⟨π, ?_⟩
    have h1 : bucketResP π 1 = 2 := by
      unfold bucketResP
      have hEq : Finset.univ.filter (fun i : Fin N => π i.succ = 1) =
          Finset.univ.filter (fun i : Fin N => 0 ≤ i.val ∧ i.val < 2) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, Fin.val_succ]
        constructor <;> intro h <;> (split_ifs at * <;> omega)
      rw [hEq, card_interval_fin (by omega) (by omega)]; rfl
    have h2 : bucketResP π 2 = 5 := by
      unfold bucketResP
      have hEq : Finset.univ.filter (fun i : Fin N => π i.succ = 2) =
          Finset.univ.filter (fun i : Fin N => 2 ≤ i.val ∧ i.val < 7) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, Fin.val_succ]
        constructor <;> intro h <;> (split_ifs at * <;> omega)
      rw [hEq, card_interval_fin (by omega) (by omega)]; rfl
    have hother : ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → j ≠ 2 → bucketResP π j = 0 := fun j h0 h1 h2 => by
      unfold bucketResP
      have hemp : Finset.univ.filter (fun i : Fin N => π i.succ = j) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, π]
        split_ifs <;> intro h <;> subst h <;> simp_all
      rw [hemp]; rfl
    have h0 : bucketResP π 0 = 0 := by
      have hsum := sum_bucketResP π
      rw [Fin.sum_univ_seven, h1, h2, hother 3 (by decide) (by decide) (by decide),
          hother 4 (by decide) (by decide) (by decide), hother 5 (by decide) (by decide) (by decide),
          hother 6 (by decide) (by decide) (by decide), ← ZMod.natCast_mod, hN] at hsum
      have h7 : ((7 : ℕ) : ZMod 8) = 7 := rfl
      rw [h7] at hsum
      simp only [add_zero] at hsum
      rw [add_assoc] at hsum
      rw [eq_sub_of_add_eq hsum]; decide
    have hev : ∀ y : Cube 7, minor (quinticP N) π y =
        xor (y 0) (phiZ8 ((if y 1 then (2 : ZMod 8) else 0) + (if y 2 then 5 else 0))) := fun y => by
      rw [minor_quinticP_eval]
      have hg : π 0 = 0 := by simp [π]
      rw [hg, Fin.sum_univ_seven, h0, h1, h2, hother 3 (by decide) (by decide) (by decide),
          hother 4 (by decide) (by decide) (by decide), hother 5 (by decide) (by decide) (by decide),
          hother 6 (by decide) (by decide) (by decide)]
      simp
    intro x y hL _
    rw [hev x, hev y]
    have hwt : ∀ z : Cube 7, widthLeftWt 3 z = (z 0).toNat + (z 1).toNat + (z 2).toNat := fun z => by
      unfold widthLeftWt
      have hEq : Finset.univ.filter (fun i : Fin 7 => i.val < 3 ∧ z i = true) =
          ({0, 1, 2} : Finset (Fin 7)).filter (fun i => z i = true) := by ext i; fin_cases i <;> simp
      rw [hEq]
      cases h0 : z 0 <;> cases h1 : z 1 <;> cases h2 : z 2 <;>
        simp [Finset.filter_insert, Finset.filter_singleton, h0, h1, h2]
    rw [hwt x, hwt y] at hL
    exact width3_layers (fun i => x ⟨i.val, by omega⟩) (fun i => y ⟨i.val, by omega⟩) hL
  · -- k = 4: `(2, 7, 7, 7)` in slots `0, 1, 2, 3`, remainder `N - 23` in slot 0
    let π : Fin (N + 1) → Fin 9 := fun i =>
      if i.val = 0 then 0
      else if 1 ≤ i.val ∧ i.val < 8 then 1
      else if 8 ≤ i.val ∧ i.val < 15 then 2
      else if 15 ≤ i.val ∧ i.val < 22 then 3
      else 0
    refine ⟨π, ?_⟩
    have h1 : bucketResP π 1 = 7 := by
      unfold bucketResP
      have hEq : Finset.univ.filter (fun i : Fin N => π i.succ = 1) =
          Finset.univ.filter (fun i : Fin N => 0 ≤ i.val ∧ i.val < 7) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, Fin.val_succ]
        constructor <;> intro h <;> (split_ifs at * <;> omega)
      rw [hEq, card_interval_fin (by omega) (by omega)]; rfl
    have h2 : bucketResP π 2 = 7 := by
      unfold bucketResP
      have hEq : Finset.univ.filter (fun i : Fin N => π i.succ = 2) =
          Finset.univ.filter (fun i : Fin N => 7 ≤ i.val ∧ i.val < 14) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, Fin.val_succ]
        constructor <;> intro h <;> (split_ifs at * <;> omega)
      rw [hEq, card_interval_fin (by omega) (by omega)]; rfl
    have h3 : bucketResP π 3 = 7 := by
      unfold bucketResP
      have hEq : Finset.univ.filter (fun i : Fin N => π i.succ = 3) =
          Finset.univ.filter (fun i : Fin N => 14 ≤ i.val ∧ i.val < 21) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, π, Fin.val_succ]
        constructor <;> intro h <;> (split_ifs at * <;> omega)
      rw [hEq, card_interval_fin (by omega) (by omega)]; rfl
    have hother : ∀ j : Fin 9, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 3 → bucketResP π j = 0 := fun j h0 h1 h2 h3 => by
      unfold bucketResP
      have hemp : Finset.univ.filter (fun i : Fin N => π i.succ = j) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, π]
        split_ifs <;> intro h <;> subst h <;> simp_all
      rw [hemp]; rfl
    have hsum9 : ∀ f : Fin 9 → ZMod 8,
        (∑ j : Fin 9, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := fun f => by
      rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
      change f 0 + (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8) = _
      ring
    have h0 : bucketResP π 0 = 2 := by
      have hsum := sum_bucketResP π
      rw [hsum9, h1, h2, h3,
          hother 4 (by decide) (by decide) (by decide) (by decide),
          hother 5 (by decide) (by decide) (by decide) (by decide),
          hother 6 (by decide) (by decide) (by decide) (by decide),
          hother 7 (by decide) (by decide) (by decide) (by decide),
          hother 8 (by decide) (by decide) (by decide) (by decide),
          ← ZMod.natCast_mod, hN] at hsum
      have h7 : ((7 : ℕ) : ZMod 8) = 7 := rfl
      rw [h7] at hsum
      simp only [add_zero] at hsum
      rw [add_assoc, add_assoc] at hsum
      rw [eq_sub_of_add_eq hsum]; decide
    have hev : ∀ y : Cube 9, minor (quinticP N) π y =
        xor (y 0) (phiZ8 ((if y 0 then (2 : ZMod 8) else 0) + (if y 1 then 7 else 0) +
                          (if y 2 then 7 else 0) + (if y 3 then 7 else 0))) := fun y => by
      rw [minor_quinticP_eval]
      have hg : π 0 = 0 := by simp [π]
      rw [hg, hsum9, h0, h1, h2, h3,
          hother 4 (by decide) (by decide) (by decide) (by decide),
          hother 5 (by decide) (by decide) (by decide) (by decide),
          hother 6 (by decide) (by decide) (by decide) (by decide),
          hother 7 (by decide) (by decide) (by decide) (by decide),
          hother 8 (by decide) (by decide) (by decide) (by decide)]
      simp [add_assoc]
    intro x y hL _
    rw [hev x, hev y]
    have hwt : ∀ z : Cube 9, widthLeftWt 4 z = (z 0).toNat + (z 1).toNat + (z 2).toNat + (z 3).toNat := fun z => by
      unfold widthLeftWt
      have hEq : Finset.univ.filter (fun i : Fin 9 => i.val < 4 ∧ z i = true) =
          ({0, 1, 2, 3} : Finset (Fin 9)).filter (fun i => z i = true) := by ext i; fin_cases i <;> simp
      rw [hEq]
      cases h0 : z 0 <;> cases h1 : z 1 <;> cases h2 : z 2 <;> cases h3 : z 3 <;>
        simp [Finset.filter_insert, Finset.filter_singleton, h0, h1, h2, h3]
    rw [hwt x, hwt y] at hL
    exact width4_layers (fun i => x ⟨i.val, by omega⟩) (fun i => y ⟨i.val, by omega⟩) hL

/-! ## 4. Order-16 Group Representation (`ℤ/8 × 𝔽₂`), Adjacent Overlap in 4 Arrows, and `𝒟_4` -/

/-- Explicit finite abelian group `ℤ/8 × 𝔽₂` of order 16 (`a.val = (s mod 8) + 8 * b`). -/
def groupZ8Z2 : FinAbGroup where
  order := 16
  pos := by omega
  zero := ⟨0, by omega⟩
  add a b := ⟨(a.val % 8 + b.val % 8) % 8 + 8 * ((a.val / 8 + b.val / 8) % 2), by omega⟩
  neg a := ⟨(8 - a.val % 8) % 8 + 8 * (a.val / 8), by omega⟩
  assoc := by decide
  comm := by decide
  zero_add := by decide
  neg_add := by decide

private def packZ8Z2 (s : ZMod 8) (b : Bool) : groupZ8Z2.E :=
  ⟨s.val + 8 * b.toNat, by change s.val + 8 * b.toNat < 16; have hs : s.val < 8 := ZMod.val_lt s; cases b <;> simp <;> omega⟩

private def unpackZ8 (a : groupZ8Z2.E) : ZMod 8 := ((a.val % 8 : ℕ) : ZMod 8)
private def unpackZ2 (a : groupZ8Z2.E) : Bool := decide (a.val / 8 = 1)

private theorem unpackZ8_add (a b : groupZ8Z2.E) :
    unpackZ8 (groupZ8Z2.add a b) = unpackZ8 a + unpackZ8 b := by
  revert a b; decide

private theorem unpackZ2_add (a b : groupZ8Z2.E) :
    unpackZ2 (groupZ8Z2.add a b) = xor (unpackZ2 a) (unpackZ2 b) := by
  revert a b; decide

private theorem unpackZ8_pack (s : ZMod 8) (b : Bool) : unpackZ8 (packZ8Z2 s b) = s := by
  revert s b; decide

private theorem unpackZ2_pack (s : ZMod 8) (b : Bool) : unpackZ2 (packZ8Z2 s b) = b := by
  revert s b; decide

theorem quinticPFamily_hasGroupRep16 {p : ℕ} {g : BoolOp p} (hg : QuinticPFamily p g) :
    HasGroupRepLe 16 g := by
  rcases hg with ⟨_, N, _, π, rfl⟩
  let w : Fin p → groupZ8Z2.E := fun j => packZ8Z2 (bucketResP π j) (decide (j = π 0))
  let dec : groupZ8Z2.E → Bool := fun a => xor (unpackZ2 a) (phiZ8 (unpackZ8 a))
  refine ⟨⟨groupZ8Z2, w, dec, fun y => ?_⟩, Nat.le_refl 16⟩
  rw [minor_quinticP_eval]
  dsimp [dec]
  have hsum_unpack : ∀ (l : List (Fin p)), l.Nodup →
      unpackZ8 (groupZ8Z2.sum l (fun j => if y j then w j else groupZ8Z2.zero)) =
        ∑ j ∈ l.toFinset, (if y j then bucketResP π j else 0) ∧
      unpackZ2 (groupZ8Z2.sum l (fun j => if y j then w j else groupZ8Z2.zero)) =
        decide (π 0 ∈ l ∧ y (π 0) = true) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨by simp [groupZ8Z2, unpackZ8], by simp [groupZ8Z2, unpackZ2]⟩
    | cons a l ih =>
      intro nd
      have ⟨ha, nd'⟩ := List.nodup_cons.mp nd
      obtain ⟨ih8, ih2⟩ := ih nd'
      have ha' : a ∉ l.toFinset := by simpa using ha
      rw [groupZ8Z2.sum_cons, unpackZ8_add, unpackZ2_add, ih8, ih2, List.toFinset_cons,
          Finset.sum_insert ha']
      constructor
      · cases hy : y a
        · simp [groupZ8Z2, unpackZ8]
        · simp [w, unpackZ8_pack]
      · cases hy : y a
        · have hz2 : unpackZ2 groupZ8Z2.zero = false := by decide
          simp only [Bool.false_eq_true, ite_false, hz2, bool_false_xor]
          by_cases hpi : π 0 = a
          · subst hpi; simp [ha, hy]
          · simp [hpi]
        · simp only [ite_true, w, unpackZ2_pack]
          by_cases hpi : π 0 = a
          · subst hpi; simp [ha, hy]
          · have hpi' : a ≠ π 0 := Ne.symm hpi
            simp [hpi, hpi']
  obtain ⟨h8, h2⟩ := hsum_unpack (List.finRange p) (List.nodup_finRange p)
  have hfin : (List.finRange p).toFinset = Finset.univ := by ext j; simp
  rw [hfin] at h8
  unfold sumWeights
  rw [h8, h2]
  simp

theorem quinticPFamily_isPinned {p : ℕ} {g : BoolOp p} (hg : QuinticPFamily p g) : IsPinned g := by
  rcases hg with ⟨_, N, hN, π, rfl⟩
  exact ⟨(quinticP_isPinned hN).1, (quinticP_isPinned hN).2⟩

theorem quinticPFamily_noWidth5 {p : ℕ} {g : BoolOp p} (hg : QuinticPFamily p g) :
    ∀ τ : Fin p → Fin 11, ¬ IsBlockSym 5 (minor g τ) := by
  rcases hg with ⟨_, N, hN, π, rfl⟩
  intro τ
  rw [minor_comp]
  exact quinticP_noWidth5 hN (τ ∘ π)

theorem quinticP_adjacentOverlap4 :
    ∃ B : ℕ, HasBoundedAdjacentOverlap QuinticPFamily B 4 :=
  ⟨16 * classCap 16 5,
   group_rep_bounded_adjacent_overlap QuinticPFamily 16 5 4 (by omega)
     (fun _ _ hg => quinticPFamily_isPinned hg)
     (fun _ _ hg => quinticPFamily_noWidth5 hg)
     (fun _ _ hg => quinticPFamily_hasGroupRep16 hg)⟩

/-- Exported `𝒟_4` membership of `QuinticPFamily` (used by `PCSP45.Examples.MixedTwenty`). -/
theorem quinticPFamily_inAvoidLevel {p : ℕ} {g : BoolOp p} (hg : QuinticPFamily p g) :
    InAvoidLevel (16 * classCap 16 5) 4 g := by
  have hrep := quinticPFamily_hasGroupRep16 hg
  obtain ⟨r, hr⟩ := hrep
  have hord : minGroupOrder g < 2 ^ (4 + 1) := by
    have := minGroupOrder_le r; omega
  refine group_rep_inAvoidLevel 16 5 4 (by omega) g ⟨r, hr⟩ hord ?_
  intro q σ hq
  have hg' : QuinticPFamily q (minor g σ) := by
    rcases hg with ⟨_, N, hN, π, rfl⟩
    exact ⟨hq, N, hN, σ ∘ π, rfl⟩
  exact ⟨quinticPFamily_isPinned hg', quinticPFamily_noWidth5 hg'⟩

/-! ## 5. Failure of Injective One-Arrow Choice via `u ⊕ φ(2u + a + 4b) = ab` -/

theorem and_clock_identity (u a b : Bool) :
    xor u (phiZ8 ((if u then (2 : ZMod 8) else 0) + (if a then 1 else 0) + (if b then 4 else 0))) =
      (a && b) := by
  cases u <;> cases a <;> cases b <;> decide

theorem andOp_mem_quinticPFamily {p : ℕ} (hp : 3 ≤ p) :
    QuinticPFamily p (fun y : Cube p => y ⟨0, by omega⟩ && y ⟨1, by omega⟩) := by
  let π : Fin 8 → Fin p := fun i =>
    if i.val = 0 then ⟨2, by omega⟩
    else if i.val ≤ 2 then ⟨2, by omega⟩
    else if i.val = 3 then ⟨0, by omega⟩
    else ⟨1, by omega⟩
  refine ⟨by omega, 7, rfl, π, ?_⟩
  funext y
  rw [minor_quinticP_eval]
  have hg : π 0 = ⟨2, by omega⟩ := by simp [π]
  have hsum : (∑ j : Fin p, if y j = true then bucketResP π j else 0) =
      (if y ⟨2, by omega⟩ then (2 : ZMod 8) else 0) +
      (if y ⟨0, by omega⟩ then 1 else 0) +
      (if y ⟨1, by omega⟩ then 4 else 0) := by
    have hcalc : (∑ j : Fin p, if y j = true then bucketResP π j else 0) =
        ∑ i : Fin 7, if y (π i.succ) = true then (1 : ZMod 8) else 0 := by
      unfold bucketResP
      have hcard : ∀ j : Fin p,
          (if y j = true then ((Finset.univ.filter (fun i : Fin 7 => π i.succ = j)).card : ZMod 8) else 0) =
          ∑ i : Fin 7, if π i.succ = j ∧ y j = true then (1 : ZMod 8) else 0 := fun j => by
        cases hy : y j
        · simp
        · simp [Finset.sum_boole]
      rw [Finset.sum_congr rfl (fun j _ => hcard j), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single (π i.succ)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hcalc, Fin.sum_univ_seven]
    have hπ1 : π (Fin.succ 0) = ⟨2, by omega⟩ := by simp [π]
    have hπ2 : π (Fin.succ 1) = ⟨2, by omega⟩ := by simp [π]
    have hπ3 : π (Fin.succ 2) = ⟨0, by omega⟩ := by simp [π]
    have hπ4 : π (Fin.succ 3) = ⟨1, by omega⟩ := by simp [π]
    have hπ5 : π (Fin.succ 4) = ⟨1, by omega⟩ := by simp [π]
    have hπ6 : π (Fin.succ 5) = ⟨1, by omega⟩ := by simp [π]
    have hπ7 : π (Fin.succ 6) = ⟨1, by omega⟩ := by simp [π]
    rw [hπ1, hπ2, hπ3, hπ4, hπ5, hπ6, hπ7]
    cases y ⟨2, by omega⟩ <;> cases y ⟨0, by omega⟩ <;> cases y ⟨1, by omega⟩ <;> simp <;> ring
  rw [hg, hsum]
  exact and_clock_identity (y ⟨2, by omega⟩) (y ⟨0, by omega⟩) (y ⟨1, by omega⟩)

/-- Helper: given any subset `M ⊆ Fin N` of size `k ≤ B`, `N = 8 * B + 15`, target slots
`s0, s1, u0 ∈ Fin p`, and an injection `d : M → Fin p` with `d(M) ∩ {s0, s1, u0} = ∅`,
construct `π : Fin (N + 1) → Fin p` sending `0 ↦ u0`, each `i ∈ M` to `d i` (padded to 8
total ordinary inputs), 1 unmarked ordinary to `s0`, 4 to `s1`, and the rest to `u0`,
such that `minor (quinticP N) π y = y s0 && y s1`. -/
theorem build_padded_and_map {B p : ℕ} (M : Finset (Fin (8 * B + 15))) (hM : M.card ≤ B)
    (s0 s1 u0 : Fin p)
    (d : Fin (8 * B + 15) → Fin p) :
    ∃ π : Fin (8 * B + 15 + 1) → Fin p,
      π 0 = u0 ∧
      (∀ i ∈ M, π i.succ = d i) ∧
      minor (quinticP (8 * B + 15)) π = fun y : Cube p => y s0 && y s1 := by
  classical
  let N := 8 * B + 15
  let k := M.card
  let rest : Finset (Fin N) := Finset.univ \ M
  have hrest_card : rest.card = N - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin]
  -- Enumerate `M` as `eM : Fin k ≃ M` and `rest` as `eR : Fin (N - k) ≃ rest`.
  let eM : Fin k ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let eR : Fin (N - k) ≃ rest := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])).symm
  let rankR (i : Fin N) (hi : i ∈ rest) : ℕ := (eR.symm ⟨i, hi⟩).val
  -- Partition `rest` by `rankR`:
  -- `[0, 7*k)`: pad `eM ⟨r / 7, _⟩` with 7 copies each (`r < 7 * k`)
  -- `[7*k, 7*k + 1)`: send to `s0` (1 copy)
  -- `[7*k + 1, 7*k + 5)`: send to `s1` (4 copies)
  -- `[7*k + 5, N - k)`: send to `u0` (`N - k - (7*k + 5) = 8*(B - k + 1) + 2 ≡ 2 mod 8` copies!)
  let πOrd (i : Fin N) : Fin p :=
    if hi : i ∈ M then d i
    else
      let r := rankR i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
      if hr : r < 7 * k then d (eM ⟨r / 7, by omega⟩).1
      else if r = 7 * k then s0
      else if r < 7 * k + 5 then s1
      else u0
  let π : Fin (N + 1) → Fin p := Fin.cases u0 πOrd
  refine ⟨π, rfl, fun i hi => by simp [π, πOrd, hi], ?_⟩
  -- Compute `∑ i : Fin N, (if y (πOrd i) then (1 : ZMod 8) else 0)`.
  funext y
  rw [minor_quinticP_eval]
  have hg : π 0 = u0 := rfl
  have hsum_ord : (∑ j : Fin p, if y j = true then bucketResP π j else 0) =
      ∑ i : Fin N, if y (πOrd i) = true then (1 : ZMod 8) else 0 := by
    unfold bucketResP
    have hcard : ∀ j : Fin p,
        (if y j = true then ((Finset.univ.filter (fun i : Fin N => π i.succ = j)).card : ZMod 8) else 0) =
        ∑ i : Fin N, if πOrd i = j ∧ y j = true then (1 : ZMod 8) else 0 := fun j => by
      cases hy : y j
      · simp
      · simp only [ite_true, and_true, Finset.sum_boole]
        rfl
    rw [Finset.sum_congr rfl (fun j _ => hcard j), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single (πOrd i)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hg, hsum_ord]
  -- Split `∑ i : Fin N` into `M` and `rest`, then reindex `M` via `eM` and `rest` via `eR`.
  have hpart : (∑ i : Fin N, if y (πOrd i) = true then (1 : ZMod 8) else 0) =
      (∑ i ∈ M, if y (πOrd i) = true then (1 : ZMod 8) else 0) +
      (∑ i ∈ rest, if y (πOrd i) = true then (1 : ZMod 8) else 0) := by
    have hunion : M ∪ rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ M)
    rw [← hunion, Finset.sum_union Finset.disjoint_sdiff]
  rw [hpart]
  have hsumM : (∑ i ∈ M, if y (πOrd i) = true then (1 : ZMod 8) else 0) =
      ∑ t : Fin k, if y (d (eM t).1) = true then (1 : ZMod 8) else 0 := by
    rw [← Finset.sum_coe_sort M]
    refine Fintype.sum_equiv eM.symm _ _ (fun x => ?_)
    have h1 : πOrd x.1 = d x.1 := by simp [πOrd, x.2]
    simp [h1]
  have hsumR : (∑ i ∈ rest, if y (πOrd i) = true then (1 : ZMod 8) else 0) =
      ∑ r : Fin (N - k),
        if hr : r.val < 7 * k then (if y (d (eM ⟨r.val / 7, by omega⟩).1) = true then (1 : ZMod 8) else 0)
        else if r.val = 7 * k then (if y s0 = true then 1 else 0)
        else if r.val < 7 * k + 5 then (if y s1 = true then 1 else 0)
        else (if y u0 = true then 1 else 0) := by
    rw [← Finset.sum_coe_sort rest]
    refine Fintype.sum_equiv eR.symm _ _ (fun x => ?_)
    have hnotM : x.1 ∉ M := (Finset.mem_sdiff.mp x.2).2
    have hrank : rankR x.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, hnotM⟩) = (eR.symm x).val := rfl
    simp only [πOrd, dite_eq_right hnotM, hrank]
    split_ifs <;> rfl
  -- Split `Fin (N - k)` into the 4 intervals `[0, 7k)`, `{7k}`, `[7k+1, 7k+5)`, `[7k+5, N-k)`.
  let Ipad : Finset (Fin (N - k)) := Finset.univ.filter (fun r => r.val < 7 * k)
  let Is0 : Finset (Fin (N - k)) := Finset.univ.filter (fun r => r.val = 7 * k)
  let Is1 : Finset (Fin (N - k)) := Finset.univ.filter (fun r => 7 * k + 1 ≤ r.val ∧ r.val < 7 * k + 5)
  let Iu0 : Finset (Fin (N - k)) := Finset.univ.filter (fun r => 7 * k + 5 ≤ r.val)
  have hsumR_pad : (∑ r ∈ Ipad,
      if hr : r.val < 7 * k then (if y (d (eM ⟨r.val / 7, by omega⟩).1) = true then (1 : ZMod 8) else 0)
      else if r.val = 7 * k then (if y s0 = true then 1 else 0)
      else if r.val < 7 * k + 5 then (if y s1 = true then 1 else 0)
      else (if y u0 = true then 1 else 0)) =
      7 * ∑ t : Fin k, if y (d (eM t).1) = true then (1 : ZMod 8) else 0 := by
    have hEq : (∑ r ∈ Ipad,
        if hr : r.val < 7 * k then (if y (d (eM ⟨r.val / 7, by omega⟩).1) = true then (1 : ZMod 8) else 0)
        else if r.val = 7 * k then (if y s0 = true then 1 else 0)
        else if r.val < 7 * k + 5 then (if y s1 = true then 1 else 0)
        else (if y u0 = true then 1 else 0)) =
        ∑ p' : Fin k × Fin 7, if y (d (eM p'.1).1) = true then (1 : ZMod 8) else 0 := by
      refine Finset.sum_bij (fun r hr => (⟨r.val / 7, by have := (Finset.mem_filter.mp hr).2; omega⟩,
          ⟨r.val % 7, Nat.mod_lt _ (by omega)⟩)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hEq'
        have h1 := congrArg (fun x : Fin k × Fin 7 => x.1.val) hEq'
        have h2 := congrArg (fun x : Fin k × Fin 7 => x.2.val) hEq'
        dsimp at h1 h2
        exact Fin.ext (by omega)
      · intro q _
        have hlt : 7 * q.1.val + q.2.val < 7 * k := by have := q.1.isLt; have := q.2.isLt; omega
        refine ⟨⟨7 * q.1.val + q.2.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
        refine Prod.ext (Fin.ext (by have := q.2.isLt; dsimp; omega))
          (Fin.ext (by have := q.2.isLt; dsimp; omega))
      · intro r hr
        have hlt := (Finset.mem_filter.mp hr).2
        simp only [dite_eq_left hlt]
    rw [hEq, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    cases hyt : y (d (eM t).1) <;> simp [hyt]
  have hsumR_s0 : (∑ r ∈ Is0,
      if hr : r.val < 7 * k then (if y (d (eM ⟨r.val / 7, by omega⟩).1) = true then (1 : ZMod 8) else 0)
      else if r.val = 7 * k then (if y s0 = true then 1 else 0)
      else if r.val < 7 * k + 5 then (if y s1 = true then 1 else 0)
      else (if y u0 = true then 1 else 0)) =
      if y s0 = true then (1 : ZMod 8) else 0 := by
    have hEq : Is0 = {⟨7 * k, by omega⟩} := by
      ext r; simp only [Is0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    rw [hEq, Finset.sum_singleton]
    have hnot : ¬ (7 * k < 7 * k) := by omega
    simp only [dite_eq_right hnot, ite_true]
  have hsumR_s1 : (∑ r ∈ Is1,
      if hr : r.val < 7 * k then (if y (d (eM ⟨r.val / 7, by omega⟩).1) = true then (1 : ZMod 8) else 0)
      else if r.val = 7 * k then (if y s0 = true then 1 else 0)
      else if r.val < 7 * k + 5 then (if y s1 = true then 1 else 0)
      else (if y u0 = true then 1 else 0)) =
      if y s1 = true then (4 : ZMod 8) else 0 := by
    have hcongr : ∀ r ∈ Is1,
        (if hr : r.val < 7 * k then (if y (d (eM ⟨r.val / 7, by omega⟩).1) = true then (1 : ZMod 8) else 0)
         else if r.val = 7 * k then (if y s0 = true then 1 else 0)
         else if r.val < 7 * k + 5 then (if y s1 = true then 1 else 0)
         else (if y u0 = true then 1 else 0)) =
        if y s1 = true then (1 : ZMod 8) else 0 := by
      intro r hr
      have h := (Finset.mem_filter.mp hr).2
      have h1 : ¬ r.val < 7 * k := by omega
      have h2 : r.val ≠ 7 * k := by omega
      simp [h1, h2, h.2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_interval_fin (by omega) (by omega)]
    have h4 : (7 * k + 5) - (7 * k + 1) = 4 := by omega
    rw [h4]; cases y s1 <;> decide
  have hsumR_u0 : (∑ r ∈ Iu0,
      if hr : r.val < 7 * k then (if y (d (eM ⟨r.val / 7, by omega⟩).1) = true then (1 : ZMod 8) else 0)
      else if r.val = 7 * k then (if y s0 = true then 1 else 0)
      else if r.val < 7 * k + 5 then (if y s1 = true then 1 else 0)
      else (if y u0 = true then 1 else 0)) =
      if y u0 = true then (2 : ZMod 8) else 0 := by
    have hcongr : ∀ r ∈ Iu0,
        (if hr : r.val < 7 * k then (if y (d (eM ⟨r.val / 7, by omega⟩).1) = true then (1 : ZMod 8) else 0)
         else if r.val = 7 * k then (if y s0 = true then 1 else 0)
         else if r.val < 7 * k + 5 then (if y s1 = true then 1 else 0)
         else (if y u0 = true then 1 else 0)) =
        if y u0 = true then (1 : ZMod 8) else 0 := by
      intro r hr
      have h := (Finset.mem_filter.mp hr).2
      have h1 : ¬ r.val < 7 * k := by omega
      have h2 : r.val ≠ 7 * k := by omega
      have h3 : ¬ r.val < 7 * k + 5 := by omega
      simp [h1, h2, h3]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const]
    have hIu0_eq : Iu0 = Finset.univ.filter (fun r : Fin (N - k) => 7 * k + 5 ≤ r.val ∧ r.val < N - k) := by
      ext r; simp only [Iu0, Finset.mem_filter, Finset.mem_univ, true_and, iff_self_and]; intro _; exact r.isLt
    rw [hIu0_eq, card_interval_fin (by omega) (Nat.le_refl _), nsmul_eq_mul]
    have hmod2 : ((N - k - (7 * k + 5) : ℕ) : ZMod 8) = 2 := by
      rw [← ZMod.natCast_mod]
      have : (N - k - (7 * k + 5)) % 8 = 2 := by omega
      rw [this]; rfl
    rw [hmod2]; cases y u0 <;> simp
  -- Combine all 4 pieces of `Fin (N - k)`.
  have hU_all : ((Ipad ∪ Is0) ∪ Is1) ∪ Iu0 = Finset.univ := by
    ext r; simp only [Ipad, Is0, Is1, Iu0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hd1 : Disjoint Ipad Is0 := by
    rw [Finset.disjoint_left]; intro r h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd2 : Disjoint (Ipad ∪ Is0) Is1 := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Ipad, Is0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    have := (Finset.mem_filter.mp h2).2; omega
  have hd3 : Disjoint ((Ipad ∪ Is0) ∪ Is1) Iu0 := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Ipad, Is0, Is1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    have := (Finset.mem_filter.mp h2).2; omega
  rw [hsumM, hsumR, ← hU_all, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
      hsumR_pad, hsumR_s0, hsumR_s1, hsumR_u0]
  have hcancel : ∀ X : ZMod 8, X + (7 * X + (if y s0 = true then 1 else 0) + (if y s1 = true then 4 else 0) +
      (if y u0 = true then 2 else 0)) =
      (if y u0 = true then 2 else 0) + (if y s0 = true then 1 else 0) + (if y s1 = true then 4 else 0) := fun X => by
    have h8 : (1 + 7 : ZMod 8) = 0 := by decide
    calc X + (7 * X + (if y s0 = true then 1 else 0) + (if y s1 = true then 4 else 0) + (if y u0 = true then 2 else 0))
        = (1 + 7) * X + ((if y u0 = true then 2 else 0) + (if y s0 = true then 1 else 0) + (if y s1 = true then 4 else 0)) := by ring
      _ = _ := by rw [h8, zero_mul, zero_add]
  rw [hcancel]
  exact and_clock_identity (y u0) (y s0) (y s1)

theorem quinticP_no_injectiveOneArrow (B : ℕ) :
    ¬ HasInjectiveOneArrowChoice QuinticPFamily B := by
  classical
  rintro ⟨I, hcard, hov⟩
  let p := 2 * B + 5
  let N := 8 * B + 15
  let g : BoolOp p := fun y => y ⟨0, by omega⟩ && y ⟨1, by omega⟩
  have hg_mem : QuinticPFamily p g := andOp_mem_quinticPFamily (by omega)
  have hf_mem : QuinticPFamily (N + 1) (quinticP N) :=
    ⟨by omega, N, by omega, id, rfl⟩
  let S := I (N + 1) (quinticP N)
  let T := I p g
  have hScard : S.card ≤ B := hcard (N + 1) (quinticP N) hf_mem
  have hTcard : T.card ≤ B := hcard p g hg_mem
  let s0 : Fin p := ⟨0, by omega⟩
  let s1 : Fin p := ⟨1, by omega⟩
  let U : Finset (Fin p) := Finset.univ \ (T ∪ {s0, s1})
  have hUcard : B + 3 ≤ U.card := by
    have h1 : (T ∪ {s0, s1}).card ≤ B + 2 := by
      calc (T ∪ {s0, s1}).card ≤ T.card + ({s0, s1} : Finset (Fin p)).card := Finset.card_union_le _ _
        _ ≤ B + 2 := by have := Finset.card_le_two (a := s0) (b := s1); omega
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  let U' := U.erase u0
  have hU'card : B + 2 ≤ U'.card := by rw [Finset.card_erase_of_mem hu0]; omega
  let M : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.succ ∈ S)
  have hMcard : M.card ≤ B := by
    have hinj : M.card = (M.map ⟨Fin.succ, Fin.succ_injective N⟩).card := (Finset.card_map _).symm
    rw [hinj]
    refine le_trans (Finset.card_le_card ?_) hScard
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  -- Pick an injection `d : M → U'` via enumerating `M` and `U'`.
  let eM : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let eU' : Fin U'.card ≃ U' := (Fintype.equivFinOfCardEq (Fintype.card_coe U')).symm
  let d : Fin N → Fin p := fun i =>
    if hi : i ∈ M then (eU' ⟨(eM.symm ⟨i, hi⟩).val, by omega⟩).1 else u0
  have hd_mem : ∀ i ∈ M, d i ∈ U' := fun i hi => by
    simp only [d, dite_eq_left hi]; exact (eU' _).2
  have hd_inj : Set.InjOn d (M : Set (Fin N)) := by
    intro i hi j hj hEq
    have hi' : i ∈ M := hi
    have hj' : j ∈ M := hj
    simp only [d, dite_eq_left hi', dite_eq_left hj'] at hEq
    have hsub := eU'.injective (Subtype.ext hEq)
    have hval := congrArg Fin.val hsub
    have hsubM := eM.symm.injective (Fin.ext hval)
    exact congrArg Subtype.val hsubM
  have hu0_ne : u0 ∉ T ∧ u0 ≠ s0 ∧ u0 ≠ s1 := by
    have h := (Finset.mem_sdiff.mp hu0).2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hd_disj : ∀ i ∈ M, d i ≠ s0 ∧ d i ≠ s1 ∧ d i ≠ u0 := by
    intro i hi
    have hm := hd_mem i hi
    have hne_u0 := (Finset.mem_erase.mp hm).1
    have hU := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hU
    exact ⟨hU.2.1, hU.2.2, hne_u0⟩
  obtain ⟨π, hπ0, hπM, hminor⟩ := build_padded_and_map M hMcard s0 s1 u0 d
  have hInjOn : Set.InjOn π (S : Set (Fin (N + 1))) := by
    intro a ha b hb hEq
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ j =>
        have hjM : j ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
        rw [hπ0, hπM j hjM] at hEq
        exact absurd hEq.symm (hd_disj j hjM).2.2
    | succ i =>
      have hiM : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      induction b using Fin.cases with
      | zero =>
        rw [hπ0, hπM i hiM] at hEq
        exact absurd hEq (hd_disj i hiM).2.2
      | succ j =>
        have hjM : j ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
        rw [hπM i hiM, hπM j hjM] at hEq
        exact congrArg Fin.succ (hd_inj hiM hjM hEq)
  obtain ⟨a, haS, hπaT⟩ := hov (N + 1) p (quinticP N) g π hf_mem hg_mem hminor hInjOn
  induction a using Fin.cases with
  | zero =>
    rw [hπ0] at hπaT; exact hu0_ne.1 hπaT
  | succ i =>
    have hiM : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haS⟩
    rw [hπM i hiM] at hπaT
    have hnotT := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hd_mem i hiM)).2).2
    simp only [Finset.mem_union, not_or] at hnotT
    exact hnotT.1 hπaT

/-- **Proposition 7.2 (`prop:p`)**: Complete unconditional proof of `PropQuinticPStmt`. -/
theorem prop_quintic_p : PropQuinticPStmt :=
  ⟨fun _ hN =>
    ⟨quinticP_isPinned hN,
     quinticP_hasExactDeg5 hN,
     fun _ _ hm' hn' π => quinticP_no_twoBlockSym hN hm' hn' π,
     fun hN23 k hk1 hk4 => quinticP_small_widths hN hN23 k hk1 hk4⟩,
   quinticP_adjacentOverlap4,
   quinticP_no_injectiveOneArrow⟩

end PCSP45.Examples.QuinticP
