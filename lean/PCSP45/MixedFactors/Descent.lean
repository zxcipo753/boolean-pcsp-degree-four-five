module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.F2Core.DegreeReduction
public import PCSP45.MixedFactors.AvoidHierarchy
public import PCSP45.MixedFactors.Presentation
public import PCSP45.MixedFactors.Symmetrize
public import PCSP45.MixedFactors.Regularize

@[expose] public section

/-!
# Section 6.4: Lexicographic Subgroup Descent and Proof of Theorem 1.2 (`th:mixed`)

This module combines `AvoidHierarchy`, `Presentation`, `Symmetrize`, and `Regularize` to prove:
1. `descent_groupCubic`: uniform membership in `InAvoidLevel B L` for `aF = 0, aR = 0` at any odd `r ≥ 3`.
2. `descent_deg5`: uniform membership in `InAvoidLevel B L` for arbitrary `(aF, aC, aR, aQ)` at `r = 3`.
3. `th_mixed_group_cubic : ThMixedGroupCubicStmt` (Theorem 1.2(1)).
4. `th_mixed_deg5_small_width : ThMixedDeg5SmallWidthStmt` (Theorem 1.2(2)).
-/

namespace PCSP45.MixedFactors

open PCSP45.SpecGate PCSP45.Contracts PCSP45.F2Core
open scoped BigOperators

/-- Common avoiding-step lemma when `∑ P.w ∉ freqSubgroup r P.w`. -/
private theorem avoid_step_of_sum_not_mem {n Gord aF aC aR aQ r h B_av L_av : ℕ}
    (hr : 1 ≤ r) {f : BoolOp n} (P : MixedPres n Gord aF aC aR aQ f)
    (hle : P.ordSubgroupSize ≤ h + 1)
    (hnotmem : (∑ i : Fin n, P.w i) ∉ freqSubgroup r P.w)
    (hno : ∀ σ : Fin n → Fin r, ¬ IsSymmetric (minor f σ))
    (ih : ∀ (p : ℕ) (g : BoolOp p),
      (∀ σ : Fin p → Fin r, ¬ IsSymmetric (minor g σ)) →
      ∀ P' : MixedPres p Gord aF aC aR aQ g, P'.ordSubgroupSize ≤ h →
        InAvoidLevel B_av L_av g) :
    InAvoidLevel (max (r * Gord * Gord) B_av) (L_av + 1) f := by
  classical
  let K := freqSubgroup r P.w
  have hKle : K ≤ P.ordSubgroup := freqSubgroup_le_ordSubgroup hr P.w
  have hsum_mem : (∑ i : Fin n, P.w i) ∈ P.ordSubgroup :=
    P.ordSubgroup.sum_mem (fun i _ => AddSubgroup.subset_closure ⟨i, rfl⟩)
  have hKlt : subgroupSize K < P.ordSubgroupSize :=
    subgroupSize_lt_of_lt hKle ⟨∑ i : Fin n, P.w i, hsum_mem, hnotmem⟩
  have hKh : subgroupSize K ≤ h := by omega
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => P.w i ∉ K)
  have hScard : S.card ≤ r * Gord * Gord := by
    have h1 := card_outside_freqSubgroup_le r P.w
    have h2 : r * Fintype.card P.G ≤ r * Gord := Nat.mul_le_mul_left r P.card_le
    exact h1.trans (Nat.mul_le_mul h2 P.card_le)
  refine ⟨S, hScard.trans (le_max_left _ _), fun p g hg => ?_⟩
  have hg_no : ∀ σ : Fin p → Fin r, ¬ IsSymmetric (minor g σ) := by
    obtain ⟨τ, hτ⟩ := isSAvoidingMinor_isMinor hg
    intro σ hsym
    rw [← hτ, minor_comp] at hsym
    exact hno (σ ∘ τ) hsym
  obtain ⟨_, π, hSπ, hval⟩ := hg
  have havoid : ∀ i : Fin n, P.w i ∉ K → π i = none :=
    fun i hi => hSπ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  let P' := P.pullbackOpt π g hval
  have hP'le : P'.ordSubgroupSize ≤ h :=
    (P.pullbackOpt_ordSubgroupSize_le K π g hval havoid).trans hKh
  exact inAvoidLevel_mono_budget (le_max_right _ _) (ih p g hg_no P' hP'le)

/-- Three-level lexicographic descent `(aC, aQ, ordSubgroupSize)` for Theorem 1.2(1). -/
theorem descent_groupCubic (h3 : DisjointSubtensorARHyp 3) (r : ℕ) (hr : 3 ≤ r) (hodd : r % 2 = 1) :
    ∀ (aC aQ Gord hBound : ℕ),
      ∃ B L : ℕ, ∀ (n : ℕ) (f : BoolOp n),
        (∀ σ : Fin n → Fin r, ¬ IsSymmetric (minor f σ)) →
        ∀ P : MixedPres n Gord 0 aC 0 aQ f, P.ordSubgroupSize ≤ hBound →
          InAvoidLevel B L f := by
  intro aC
  induction aC using Nat.strong_induction_on with
  | h aC ihC =>
    intro aQ
    induction aQ using Nat.strong_induction_on with
    | h aQ ihQ =>
      intro Gord hBound
      induction hBound with
      | zero =>
        refine ⟨0, 0, fun _ _ _ P hle => ?_⟩
        have hpos := subgroupSize_pos P.ordSubgroup
        unfold MixedPres.ordSubgroupSize at hle
        omega
      | succ h ihH =>
        obtain ⟨R₂, R₃, hSym⟩ := symmetrize_groupCubic h3 r Gord aC aQ hr hodd
        have hBrC : ∃ BC LC : ℕ, ∀ (n : ℕ) (f : BoolOp n),
            (∀ σ : Fin n → Fin r, ¬ IsSymmetric (minor f σ)) →
            ∀ P : MixedPres n Gord 0 aC 0 aQ f,
              (∃ (lamC : Fin aC → Bool), (∃ c, lamC c = true) ∧
                ∃ rk < R₃, HasEssentialPRLe rk (fun xs =>
                  finsetXor Finset.univ (fun c => lamC c && polar 3 (ordSlice (P.C c)) xs))) →
              InAvoidLevel BC LC f := by
          cases aC with
          | zero => exact ⟨0, 0, fun _ _ _ _ ⟨_, ⟨c, _⟩, _⟩ => c.elim0⟩
          | succ aC' =>
            obtain ⟨Gord', aQ', hElim⟩ := eliminate_cubic Gord 0 aC' 0 aQ R₃
            obtain ⟨BC, LC, hBC⟩ := ihC aC' (Nat.lt_succ_self aC') aQ' Gord' Gord'
            refine ⟨BC, LC, fun n f hno P ⟨lamC, ⟨c₀, hc₀⟩, rk, hrk, hepr⟩ => ?_⟩
            obtain ⟨P'⟩ := hElim n f P lamC c₀ hc₀ rk hrk hepr
            exact hBC n f hno P' ((subgroupSize_le_card P'.ordSubgroup).trans P'.card_le)
        have hBrQ : ∃ BQ LQ : ℕ, ∀ (n : ℕ) (f : BoolOp n),
            (∀ σ : Fin n → Fin r, ¬ IsSymmetric (minor f σ)) →
            ∀ P : MixedPres n Gord 0 aC 0 aQ f,
              (∃ (lamQ : Fin aQ → Bool), (∃ l, lamQ l = true) ∧
                ∃ rk < R₂, HasEssentialPRLe rk (fun xs =>
                  finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs))) →
              InAvoidLevel BQ LQ f := by
          cases aQ with
          | zero => exact ⟨0, 0, fun _ _ _ _ ⟨_, ⟨l, _⟩, _⟩ => l.elim0⟩
          | succ aQ' =>
            obtain ⟨Gord', hElim⟩ := eliminate_binQuad Gord 0 aC 0 aQ' R₂
            obtain ⟨BQ, LQ, hBQ⟩ := ihQ aQ' (Nat.lt_succ_self aQ') Gord' Gord'
            refine ⟨BQ, LQ, fun n f hno P ⟨lamQ, ⟨l₀, hl₀⟩, rk, hrk, hepr⟩ => ?_⟩
            have hepr' : HasEssentialPRLe rk (fun xs =>
                xor (finsetXor (Finset.univ : Finset (Fin 0)) (fun i => Fin.elim0 i && (P.R i).ordBinForm xs))
                    (finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs))) := by
              simpa using hepr
            obtain ⟨P'⟩ := hElim n f P Fin.elim0 lamQ l₀ hl₀ rk hrk hepr'
            exact hBQ n f hno P' ((subgroupSize_le_card P'.ordSubgroup).trans P'.card_le)
        obtain ⟨BC, LC, hC⟩ := hBrC
        obtain ⟨BQ, LQ, hQ⟩ := hBrQ
        obtain ⟨Bav, Lav, hAv⟩ := ihH
        let B0 := max (r * Gord * Gord) Bav
        refine ⟨max BC (max BQ B0), max LC (max LQ (Lav + 1)), fun n f hno P hle => ?_⟩
        by_cases hfailC : ∃ (lamC : Fin aC → Bool), (∃ c, lamC c = true) ∧
            ∃ rk < R₃, HasEssentialPRLe rk (fun xs =>
              finsetXor Finset.univ (fun c => lamC c && polar 3 (ordSlice (P.C c)) xs))
        · exact inAvoidLevel_mono_level (le_max_left _ _)
            (inAvoidLevel_mono_budget (le_max_left _ _) (hC n f hno P hfailC))
        · by_cases hfailQ : ∃ (lamQ : Fin aQ → Bool), (∃ l, lamQ l = true) ∧
              ∃ rk < R₂, HasEssentialPRLe rk (fun xs =>
                finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs))
          · exact inAvoidLevel_mono_level ((le_max_left _ _).trans (le_max_right _ _))
              (inAvoidLevel_mono_budget ((le_max_left _ _).trans (le_max_right _ _)) (hQ n f hno P hfailQ))
          · push Not at hfailC hfailQ
            have hnotmem : (∑ i : Fin n, P.w i) ∉ freqSubgroup r P.w := by
              intro hmem
              obtain ⟨π, hsym⟩ := hSym n f P hfailQ hfailC hmem
              exact hno π hsym
            exact inAvoidLevel_mono_level ((le_max_right _ _).trans (le_max_right _ _))
              (inAvoidLevel_mono_budget ((le_max_right _ _).trans (le_max_right _ _))
                (avoid_step_of_sum_not_mem (by omega) P hle hnotmem hno hAv))

/-- Five-level lexicographic descent `(aF, aC, aR, aQ, ordSubgroupSize)` at `r = 3` for Theorem 1.2(2). -/
theorem descent_deg5 (h3 : DisjointSubtensorARHyp 3) (h4 : DisjointSubtensorARHyp 4) :
    ∀ (aF aC aR aQ Gord hBound : ℕ),
      ∃ B L : ℕ, ∀ (n : ℕ) (f : BoolOp n),
        (∀ σ : Fin n → Fin 3, ¬ IsSymmetric (minor f σ)) →
        ∀ P : MixedPres n Gord aF aC aR aQ f, P.ordSubgroupSize ≤ hBound →
          InAvoidLevel B L f := by
  intro aF
  induction aF using Nat.strong_induction_on with
  | h aF ihF =>
    intro aC
    induction aC using Nat.strong_induction_on with
    | h aC ihC =>
      intro aR
      induction aR using Nat.strong_induction_on with
      | h aR ihR =>
        intro aQ
        induction aQ using Nat.strong_induction_on with
        | h aQ ihQ =>
          intro Gord hBound
          induction hBound with
          | zero =>
            refine ⟨0, 0, fun _ _ _ P hle => ?_⟩
            have hpos := subgroupSize_pos P.ordSubgroup
            unfold MixedPres.ordSubgroupSize at hle
            omega
          | succ h ihH =>
            obtain ⟨R₂, R₃, R₄, hSym⟩ := symmetrize_deg5 h3 h4 Gord aF aC aR aQ
            have hBrF : ∃ BF LF : ℕ, ∀ (n : ℕ) (f : BoolOp n),
                (∀ σ : Fin n → Fin 3, ¬ IsSymmetric (minor f σ)) →
                ∀ P : MixedPres n Gord aF aC aR aQ f,
                  (∃ (lamF : Fin aF → Bool), (∃ q, lamF q = true) ∧
                    ∃ rk < R₄, HasEssentialPRLe rk (fun xs =>
                      finsetXor Finset.univ (fun q => lamF q && polar 4 (ordSlice (P.F q)) xs))) →
                  InAvoidLevel BF LF f := by
              cases aF with
              | zero => exact ⟨0, 0, fun _ _ _ _ ⟨_, ⟨q, _⟩, _⟩ => q.elim0⟩
              | succ aF' =>
                obtain ⟨Gord', aC', aR', aQ', hElim⟩ := eliminate_quartic Gord aF' aC aR aQ R₄
                obtain ⟨BF, LF, hBF⟩ := ihF aF' (Nat.lt_succ_self aF') aC' aR' aQ' Gord' Gord'
                refine ⟨BF, LF, fun n f hno P ⟨lamF, ⟨q₀, hq₀⟩, rk, hrk, hepr⟩ => ?_⟩
                obtain ⟨P'⟩ := hElim n f P lamF q₀ hq₀ rk hrk hepr
                exact hBF n f hno P' ((subgroupSize_le_card P'.ordSubgroup).trans P'.card_le)
            have hBrC : ∃ BC LC : ℕ, ∀ (n : ℕ) (f : BoolOp n),
                (∀ σ : Fin n → Fin 3, ¬ IsSymmetric (minor f σ)) →
                ∀ P : MixedPres n Gord aF aC aR aQ f,
                  (∃ (lamC : Fin aC → Bool), (∃ c, lamC c = true) ∧
                    ∃ rk < R₃, HasEssentialPRLe rk (fun xs =>
                      finsetXor Finset.univ (fun c => lamC c && polar 3 (ordSlice (P.C c)) xs))) →
                  InAvoidLevel BC LC f := by
              cases aC with
              | zero => exact ⟨0, 0, fun _ _ _ _ ⟨_, ⟨c, _⟩, _⟩ => c.elim0⟩
              | succ aC' =>
                obtain ⟨Gord', aQ', hElim⟩ := eliminate_cubic Gord aF aC' aR aQ R₃
                obtain ⟨BC, LC, hBC⟩ := ihC aC' (Nat.lt_succ_self aC') aR aQ' Gord' Gord'
                refine ⟨BC, LC, fun n f hno P ⟨lamC, ⟨c₀, hc₀⟩, rk, hrk, hepr⟩ => ?_⟩
                obtain ⟨P'⟩ := hElim n f P lamC c₀ hc₀ rk hrk hepr
                exact hBC n f hno P' ((subgroupSize_le_card P'.ordSubgroup).trans P'.card_le)
            have hBrQ : ∃ BQ LQ : ℕ, ∀ (n : ℕ) (f : BoolOp n),
                (∀ σ : Fin n → Fin 3, ¬ IsSymmetric (minor f σ)) →
                ∀ P : MixedPres n Gord aF aC aR aQ f,
                  (∃ (lamR : Fin aR → Bool) (lamQ : Fin aQ → Bool), (∃ l, lamQ l = true) ∧
                    ∃ rk < R₂, HasEssentialPRLe rk (fun xs =>
                      xor (finsetXor Finset.univ (fun i => lamR i && (P.R i).ordBinForm xs))
                          (finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs)))) →
                  InAvoidLevel BQ LQ f := by
              cases aQ with
              | zero => exact ⟨0, 0, fun _ _ _ _ ⟨_, _, ⟨l, _⟩, _⟩ => l.elim0⟩
              | succ aQ' =>
                obtain ⟨Gord', hElim⟩ := eliminate_binQuad Gord aF aC aR aQ' R₂
                obtain ⟨BQ, LQ, hBQ⟩ := ihQ aQ' (Nat.lt_succ_self aQ') Gord' Gord'
                refine ⟨BQ, LQ, fun n f hno P ⟨lamR, lamQ, ⟨l₀, hl₀⟩, rk, hrk, hepr⟩ => ?_⟩
                obtain ⟨P'⟩ := hElim n f P lamR lamQ l₀ hl₀ rk hrk hepr
                exact hBQ n f hno P' ((subgroupSize_le_card P'.ordSubgroup).trans P'.card_le)
            have hBrR : ∃ BR LR : ℕ, ∀ (n : ℕ) (f : BoolOp n),
                (∀ σ : Fin n → Fin 3, ¬ IsSymmetric (minor f σ)) →
                ∀ P : MixedPres n Gord aF aC aR aQ f,
                  (∃ (lamR : Fin aR → Bool), (∃ i, lamR i = true) ∧
                    ∃ rk < R₂, HasEssentialPRLe rk (fun xs =>
                      finsetXor Finset.univ (fun i => lamR i && (P.R i).ordBinForm xs))) →
                  InAvoidLevel BR LR f := by
              cases aR with
              | zero => exact ⟨0, 0, fun _ _ _ _ ⟨_, ⟨i, _⟩, _⟩ => i.elim0⟩
              | succ aR' =>
                obtain ⟨Gord', aQ', hElim⟩ := eliminate_mod4Quad Gord aF aC aR' aQ R₂
                obtain ⟨BR, LR, hBR⟩ := ihR aR' (Nat.lt_succ_self aR') aQ' Gord' Gord'
                refine ⟨BR, LR, fun n f hno P ⟨lamR, ⟨h₀, hh₀⟩, rk, hrk, hepr⟩ => ?_⟩
                obtain ⟨P'⟩ := hElim n f P lamR h₀ hh₀ rk hrk hepr
                exact hBR n f hno P' ((subgroupSize_le_card P'.ordSubgroup).trans P'.card_le)
            obtain ⟨BF, LF, hF⟩ := hBrF
            obtain ⟨BC, LC, hC⟩ := hBrC
            obtain ⟨BR, LR, hR⟩ := hBrR
            obtain ⟨BQ, LQ, hQ⟩ := hBrQ
            obtain ⟨Bav, Lav, hAv⟩ := ihH
            let B0 := max (3 * Gord * Gord) Bav
            let B := max BF (max BC (max BR (max BQ B0)))
            let L := max LF (max LC (max LR (max LQ (Lav + 1))))
            refine ⟨B, L, fun n f hno P hle => ?_⟩
            by_cases hfailF : ∃ (lamF : Fin aF → Bool), (∃ q, lamF q = true) ∧
                ∃ rk < R₄, HasEssentialPRLe rk (fun xs =>
                  finsetXor Finset.univ (fun q => lamF q && polar 4 (ordSlice (P.F q)) xs))
            · exact inAvoidLevel_mono_level (by omega) (inAvoidLevel_mono_budget (by omega) (hF n f hno P hfailF))
            · by_cases hfailC : ∃ (lamC : Fin aC → Bool), (∃ c, lamC c = true) ∧
                  ∃ rk < R₃, HasEssentialPRLe rk (fun xs =>
                    finsetXor Finset.univ (fun c => lamC c && polar 3 (ordSlice (P.C c)) xs))
              · exact inAvoidLevel_mono_level (by omega) (inAvoidLevel_mono_budget (by omega) (hC n f hno P hfailC))
              · by_cases hfailQ : ∃ (lamR : Fin aR → Bool) (lamQ : Fin aQ → Bool), (∃ l, lamQ l = true) ∧
                    ∃ rk < R₂, HasEssentialPRLe rk (fun xs =>
                      xor (finsetXor Finset.univ (fun i => lamR i && (P.R i).ordBinForm xs))
                          (finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs)))
                · exact inAvoidLevel_mono_level (by omega) (inAvoidLevel_mono_budget (by omega) (hQ n f hno P hfailQ))
                · by_cases hfailR : ∃ (lamR : Fin aR → Bool), (∃ i, lamR i = true) ∧
                      ∃ rk < R₂, HasEssentialPRLe rk (fun xs =>
                        finsetXor Finset.univ (fun i => lamR i && (P.R i).ordBinForm xs))
                  · exact inAvoidLevel_mono_level (by omega) (inAvoidLevel_mono_budget (by omega) (hR n f hno P hfailR))
                  · push Not at hfailF hfailC hfailQ hfailR
                    have hRk2 : ∀ (lamR : Fin aR → Bool) (lamQ : Fin aQ → Bool),
                        ((∃ i, lamR i = true) ∨ (∃ l, lamQ l = true)) →
                        ∀ rk < R₂, ¬ HasEssentialPRLe rk (fun xs =>
                          xor (finsetXor Finset.univ (fun i => lamR i && (P.R i).ordBinForm xs))
                              (finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs))) := by
                      intro lamR lamQ hne rk hrk
                      by_cases hq : ∃ l, lamQ l = true
                      · exact hfailQ lamR lamQ hq rk hrk
                      · have hq0 : ∀ l, lamQ l = false := by
                          intro l; cases hl : lamQ l
                          · rfl
                          · exact absurd ⟨l, hl⟩ hq
                        have hr : ∃ i, lamR i = true := hne.resolve_right hq
                        have heq : (fun xs =>
                            xor (finsetXor Finset.univ (fun i => lamR i && (P.R i).ordBinForm xs))
                                (finsetXor Finset.univ (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs))) =
                            (fun xs => finsetXor Finset.univ (fun i => lamR i && (P.R i).ordBinForm xs)) := by
                          funext xs
                          have hfalse : (fun l => lamQ l && polar 2 (ordSlice (P.Q l)) xs) = fun _ => false := by
                            funext l; simp [hq0 l]
                          rw [hfalse, finsetXor_false, Bool.xor_false]
                        rw [heq]
                        exact hfailR lamR hr rk hrk
                    have hnotmem : (∑ i : Fin n, P.w i) ∉ freqSubgroup 3 P.w := by
                      intro hmem
                      obtain ⟨π, hsym⟩ := hSym n f P hRk2 hfailC hfailF hmem
                      exact hno π hsym
                    exact inAvoidLevel_mono_level (by omega) (inAvoidLevel_mono_budget (by omega)
                      (avoid_step_of_sum_not_mem (by decide) P hle hnotmem hno hAv))

/-- **Theorem 1.2(1)** (`th:mixed`, Mixed `2`-group and cubic factors). -/
theorem th_mixed_group_cubic : ThMixedGroupCubicStmt := by
  intro h3 Gord m k hk
  let r := oddWidthArity k
  have hr : 3 ≤ r := oddWidthArity_ge_three hk
  have hodd : r % 2 = 1 := oddWidthArity_odd k
  let Gord0 := Gord * 2 ^ m
  obtain ⟨B, L, hDesc⟩ := descent_groupCubic h3 r hr hodd m m Gord0 Gord0
  let d := Gord * Gord + 3 * m
  obtain ⟨B', hAvoid⟩ := lem_avoid_hierarchy d B L
  refine ⟨B', L, fun ℱ hmin hmiss hpres => ?_⟩
  apply hasBoundedAdjacentOverlap_of_diagNormalize
  refine hAvoid (diagNormalizeFamily ℱ) (diagNormalizeFamily_isMinion hmin) (fun n g hg => ?_)
  have hmiss' := diagNormalizeFamily_missesWidth hmiss
  have hpin : IsPinned g := diagNormalizeFamily_pinned hmiss hg
  obtain ⟨f, hf, rfl⟩ := hg
  have hgpres : HasMixedGroupCubicPresentation Gord m (diagNormalize f) :=
    diagNormalize_hasMixedGroupCubic (hpres n f hf)
  have hdeg : HasDegLe d (diagNormalize f) := hasDegLe_of_hasMixedGroupCubic hgpres
  obtain ⟨P⟩ := initMixedPres_of_groupCubic hgpres
  have hno : ∀ σ : Fin n → Fin r, ¬ IsSymmetric (minor (diagNormalize f) σ) :=
    no_sym_oddWidthArity_of_no_width (fun π hsym => hmiss' ⟨n, diagNormalize f, ⟨f, hf, rfl⟩, π, hsym⟩)
  exact ⟨hpin, hdeg, hDesc n (diagNormalize f) hno P ((subgroupSize_le_card P.ordSubgroup).trans P.card_le)⟩

/-- **Theorem 1.2(2)** (`th:mixed`, Degree at most five at missing width two or three). -/
theorem th_mixed_deg5_small_width : ThMixedDeg5SmallWidthStmt := by
  intro h3 h4 k hk
  have hr3 : oddWidthArity k = 3 := by rcases hk with rfl | rfl <;> decide
  obtain ⟨M, hRed⟩ := missing_parity_functional_rank 5 3 (by decide) (by decide) (by decide)
  obtain ⟨B, L, hDesc⟩ := descent_deg5 h3 h4 M M 0 M (2 ^ M) (2 ^ M)
  obtain ⟨B', hAvoid⟩ := lem_avoid_hierarchy 5 B L
  refine ⟨B', L, fun ℱ hmin hmiss hdeg5 => ?_⟩
  apply hasBoundedAdjacentOverlap_of_diagNormalize
  refine hAvoid (diagNormalizeFamily ℱ) (diagNormalizeFamily_isMinion hmin) (fun n g hg => ?_)
  have hmiss' := diagNormalizeFamily_missesWidth hmiss
  have hpin : IsPinned g := diagNormalizeFamily_pinned hmiss hg
  obtain ⟨f, hf, rfl⟩ := hg
  have hdeg : HasDegLe 5 (diagNormalize f) := degree_add (hdeg5 n f hf) (degree_const _)
  have hno_w : ∀ π : Fin n → Fin (2 * k + 1), ¬ IsBlockSym k (minor (diagNormalize f) π) :=
    fun π hsym => hmiss' ⟨n, diagNormalize f, ⟨f, hf, rfl⟩, π, hsym⟩
  have hno_par : ¬ HasOddParityMinor 3 (diagNormalize f) := hr3 ▸ no_oddParityMinor_of_no_width hno_w
  have hfac4 : HasBoundedDegFactors 4 M (diagNormalize f) := hRed n (diagNormalize f) hpin hdeg hno_par
  obtain ⟨P⟩ := initMixedPres_of_deg4Factors hfac4
  have hno_sym : ∀ σ : Fin n → Fin 3, ¬ IsSymmetric (minor (diagNormalize f) σ) :=
    hr3 ▸ no_sym_oddWidthArity_of_no_width hno_w
  exact ⟨hpin, hdeg, hDesc n (diagNormalize f) hno_sym P ((subgroupSize_le_card P.ordSubgroup).trans P.card_le)⟩

end PCSP45.MixedFactors
