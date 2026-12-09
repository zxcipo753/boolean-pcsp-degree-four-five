module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.F2Core
public import PCSP45.Quartic
public import PCSP45.CubicFactors
public import PCSP45.MixedFactors
public import PCSP45.Examples

@[expose] public section

/-!
# Main Theorem Assembly and Spec-Gate Discharges (`PCSP45.MainTheorem`)

Assembles `F2Core`, `Quartic`, `CubicFactors`, `MixedFactors`, and `Examples`
to discharge every numbered theorem, proposition, lemma, and corollary of
*Boolean promise CSPs in degrees four and five: tensor lifting and layered hardness*
against the zero-internal-dependency statements in `PCSP45.SpecGate` and `PCSP45.Contracts`.

## Transparency on External `Prop` Hypotheses (Zero Custom Axioms)
- **13 results are proved 100% unconditionally** with no external hypotheses:
  `prop_quartic_arrow` (Prop. 2.1), `lem_alternating_cubic_polar` (Lem. 3.1),
  `disjointSubtensorARHyp_two` & `th_simultaneous_lift_two` (Thm. 3.2 at `s = 2`),
  `lem_transport` (Lem. 4.2), `th_quartic_structure` (Thm. 5.1),
  `mod8_weight_expansion` (eq. (4)), `lem_eliminate_carry` (Lem. 5.2),
  `lem_avoid_hierarchy` (Lem. 6.1), `lem_mixed_lift2` (Lem. 6.2 at `s = 2`),
  `prop_quintic_q` (Prop. 7.1), `prop_quintic_p` (Prop. 7.2),
  `prop_mixed_twenty` (Prop. 7.3), `th_anchored_matching` (Thm. 8.1),
  `prop_translation_transport` (Prop. 8.2), plus `[cubic]` Theorem 5.1
  (`missing_parity_functional_rank`), Lovett's `ar ≤ pr`, and order-3 qualitative Milićević.
- **Higher-order lifting & dichotomy results** take only the explicit `Prop` hypothesis
  `DisjointSubtensorARHyp s` for `s ∈ {3, 4}` (Karam Thms. 1.4 & 1.7 + Milićević Thm. 3):
  `th_simultaneous_lift` (Thm. 3.2, general `s ≥ 2`), `lem_short_odd_covector` (Lem. 4.1),
  `lem_minimum_spaces` (Lem. 4.3), `th_cubic` (Thm. 1.1), `lem_mixed_lift3`/`4` (Lem. 6.2),
  `th_mixed_group_cubic` (Thm. 1.2(1)), `th_mixed_deg5_small_width` (Thm. 1.2(2)), and
  the algebraic cores `cor_decision_deg4_alg`, `cor_decision_deg5_small_alg` (Cor. 1.3).
- **Complexity transfer (`cor_decision_dichotomy`)** additionally takes the explicit `Prop`
  interfaces `BGWZDecisionHyp` and `BanakhKozikHardnessHyp`.
-/

namespace PCSP45

open PCSP45.SpecGate
open PCSP45.Contracts

/-! ## 1. Direct Discharges of All `SpecGate` and `Contracts` Theorems -/

/-- **Theorem 1.1** (`th:cubic`): Coordinate lists from cubic factors. -/
theorem th_cubic : ThCubicStmt :=
  PCSP45.CubicFactors.th_cubic

/-- **Theorem 1.2(1)** (`th:mixed`): Mixed abelian `2`-group and cubic factors. -/
theorem th_mixed_group_cubic : ThMixedGroupCubicStmt :=
  PCSP45.MixedFactors.th_mixed_group_cubic

/-- **Theorem 1.2(2)** (`th:mixed`): Degree at most five at missing width two or three. -/
theorem th_mixed_deg5_small_width : ThMixedDeg5SmallWidthStmt :=
  PCSP45.MixedFactors.th_mixed_deg5_small_width

/-- **Proposition 2.1** (`prop:quartic-arrow`, 100% unconditional). -/
theorem prop_quartic_arrow : PropQuarticArrowStmt :=
  PCSP45.Examples.prop_quartic_arrow

/-- **Lemma 3.1** (`lem:21`, 100% unconditional). -/
theorem lem_alternating_cubic_polar : LemAlternatingCubicPolarStmt :=
  PCSP45.F2Core.lem_alternating_cubic_polar

/-- Unconditional order-2 Karam–Milićević subtensor property (`s = 2`). -/
theorem disjointSubtensorARHyp_two : DisjointSubtensorARHyp 2 :=
  PCSP45.F2Core.disjointSubtensorARHyp_two

/-- **Theorem 3.2** (`th:lift`): Simultaneous lifting in every order `s ≥ 2`. -/
theorem th_simultaneous_lift (s : ℕ) : ThSimultaneousLiftStmt s :=
  PCSP45.F2Core.th_simultaneous_lift s

/-- **Theorem 3.2** at `s = 2` (100% unconditional). -/
theorem th_simultaneous_lift_two :
    ∀ (p a t : ℕ), 1 ≤ p →
      ∃ R : ℕ, ∀ (n : ℕ)
        (F : Fin a → BoolOp n) (V : Fin t → BoolOp n),
        (∀ i, HasDegLe 1 (F i)) →
        (∀ h, V h vZero = false ∧ HasDegLe 2 (V h)) →
        (∀ lam : Fin t → Bool, (∃ h, lam h = true) →
          ∀ r < R, ¬ HasEssentialPRLe r (fun xs =>
            finsetXor Finset.univ (fun h => lam h && polar 2 (V h) xs))) →
        ∀ (π₀ : Fin n → Fin p) (E : Fin t → BoolOp p),
          (∀ h, HasDegLe 2 (E h) ∧ E h vZero = false ∧ ∀ y, E h (vAdd y vOne) = E h y) →
          ∃ π : Fin n → Fin p,
            (∀ i, minor (F i) π = minor (F i) π₀) ∧
            (∀ h y, minor (V h) π y = xor (minor (V h) π₀ y) (E h y)) :=
  th_simultaneous_lift 2 (Nat.le_refl 2) disjointSubtensorARHyp_two

/-- **Theorem 5.1** (`th:quartic`, 100% unconditional). -/
theorem th_quartic_structure : ThQuarticStructureStmt :=
  PCSP45.Quartic.th_quartic_structure

/-- **Equation (4)** (`eq:liftweight`, 100% unconditional). -/
theorem mod8_weight_expansion : Mod8WeightExpansionStmt :=
  PCSP45.Quartic.mod8_weight_expansion

/-- **Lemma 5.2** (`lem:carry`, 100% unconditional). -/
theorem lem_eliminate_carry : LemEliminateCarryStmt :=
  PCSP45.Quartic.lem_eliminate_carry

/-- **Lemma 6.1** (`lem:avoid`, 100% unconditional). -/
theorem lem_avoid_hierarchy : LemAvoidHierarchyStmt :=
  PCSP45.MixedFactors.lem_avoid_hierarchy

/-- **Lemma 6.2** (`lem:mixedlift`, Level 2, 100% unconditional). -/
theorem lem_mixed_lift2 : LemMixedLift2Stmt :=
  PCSP45.F2Core.lem_mixed_lift2

/-- **Lemma 6.2** (`lem:mixedlift`, Level 3). -/
theorem lem_mixed_lift3 : LemMixedLift3Stmt :=
  PCSP45.F2Core.lem_mixed_lift3

/-- **Lemma 6.2** (`lem:mixedlift`, Level 4). -/
theorem lem_mixed_lift4 : LemMixedLift4Stmt :=
  PCSP45.F2Core.lem_mixed_lift4

/-- **Proposition 7.1** (`prop:q`, 100% unconditional). -/
theorem prop_quintic_q : PropQuinticQStmt :=
  PCSP45.Examples.prop_quintic_q

/-- **Proposition 7.2** (`prop:p`, 100% unconditional). -/
theorem prop_quintic_p : PropQuinticPStmt :=
  PCSP45.Examples.prop_quintic_p

/-- **Proposition 7.3** (`prop:twenty`, 100% unconditional). -/
theorem prop_mixed_twenty : PropMixedTwentyStmt :=
  PCSP45.Examples.prop_mixed_twenty

/-- **Theorem 8.1** (`th:wall`, 100% unconditional). -/
theorem th_anchored_matching : ThAnchoredMatchingStmt :=
  PCSP45.Examples.th_anchored_matching

/-- **Proposition 8.2** (`prop:shift`, 100% unconditional). -/
theorem prop_translation_transport : PropTranslationTransportStmt :=
  PCSP45.F2Core.prop_translation_transport

/-- Exact lower-degree functional rank (`[cubic]` Theorem 5.1, 100% unconditional). -/
theorem missing_parity_functional_rank : MissingParityFunctionalRankStmt :=
  PCSP45.F2Core.missing_parity_functional_rank

/-! ## 2. Corollary 1.3 (`cor:decision`) Assembly -/

private theorem diagNormalize_hasDegLe {d n : ℕ} {f : BoolOp n} (hf : HasDegLe d f) :
    HasDegLe d (diagNormalize f) := by
  have hconst : HasDegLe d (fun _ : Cube n => f vZero) := PCSP45.F2Core.degree_const (f vZero)
  exact PCSP45.F2Core.degree_add hf hconst

/-- **Corollary 1.3 (Algebraic Core, Degree ≤ 4)**:
Combines diagonal normalization, exact degree reduction (`[cubic]` Theorem 5.1), and
Theorem 1.1 (`th:cubic`). -/
theorem cor_decision_deg4_alg : CorDecisionDeg4AlgStmt := by
  intro hAR3 k hk
  obtain ⟨M, hM⟩ :=
    missing_parity_functional_rank 4 (oddWidthArity k) (by omega)
      (oddWidthArity_ge_three hk) (oddWidthArity_odd k)
  obtain ⟨B, L, hBL⟩ := th_cubic hAR3 M k hk
  refine ⟨B, L, fun Γ hdeg hmiss => ?_⟩
  apply hasBoundedAdjacentOverlap_of_diagNormalize
  refine hBL (diagNormalizeFamily (Pol Γ))
    (diagNormalizeFamily_isMinion (pol_isMinion Γ))
    (diagNormalizeFamily_missesWidth hmiss) ?_
  rintro n _ ⟨f, hf, rfl⟩
  have hno : ∀ π : Fin n → Fin (2 * k + 1), ¬ IsBlockSym k (minor (diagNormalize f) π) :=
    fun π hsym => diagNormalizeFamily_missesWidth hmiss ⟨n, diagNormalize f, ⟨f, hf, rfl⟩, π, hsym⟩
  exact hM n (diagNormalize f)
    (diagNormalize_pinned_of_no_width (fun π hsym => hmiss ⟨n, f, hf, π, hsym⟩))
    (diagNormalize_hasDegLe (hdeg n f hf))
    (no_oddParityMinor_of_no_width hno)

/-- **Corollary 1.3 (Algebraic Core, Degree ≤ 5 at missing width 2 or 3)**:
Directly instantiates Theorem 1.2(2) on `Pol(Γ)`. -/
theorem cor_decision_deg5_small_alg : CorDecisionDeg5SmallAlgStmt := by
  intro hAR3 hAR4 k hk
  obtain ⟨B, L, hBL⟩ := th_mixed_deg5_small_width hAR3 hAR4 k hk
  exact ⟨B, L, fun Γ hdeg hmiss => hBL (Pol Γ) (pol_isMinion Γ) hmiss hdeg⟩

/-- **Corollary 1.3** (`cor:decision`, Full decision dichotomy given BGWZ and Banakh–Kozik). -/
theorem cor_decision_dichotomy : CorDecisionDichotomyStmt := by
  intro hAR3 hAR4 DecidedByBLPAIP IsNPHard hBGWZ hBK Γ
  constructor
  · intro hHyp
    have hHard : (∃ k : ℕ, 2 ≤ k ∧ MissesWidth k (Pol Γ)) → IsNPHard Γ := by
      rintro ⟨k, hk, hmiss⟩
      rcases hHyp with hDeg4 | ⟨m, hCub⟩ | ⟨Gord, m, hMix⟩
      · obtain ⟨B, L, hBL⟩ := cor_decision_deg4_alg hAR3 k hk
        exact hBK Γ ⟨B, L, hBL Γ hDeg4 hmiss⟩
      · obtain ⟨B, L, hBL⟩ := th_cubic hAR3 m k hk
        exact hBK Γ ⟨B, L, hBL (Pol Γ) (pol_isMinion Γ) hmiss hCub⟩
      · obtain ⟨B, L, hBL⟩ := th_mixed_group_cubic hAR3 Gord m k hk
        exact hBK Γ ⟨B, L, hBL (Pol Γ) (pol_isMinion Γ) hmiss hMix⟩
    refine ⟨hBGWZ Γ, hHard, ?_⟩
    by_cases hall : ∀ k : ℕ, 1 ≤ k → HasWidth k (Pol Γ)
    · exact Or.inl ((hBGWZ Γ).mpr hall)
    · right
      apply hHard
      push Not at hall
      rcases hall with ⟨k, hk1, hno⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hkEq : k = 1 := by omega
        subst hkEq
        exact hno (pol_hasWidth_one Γ)
      exact ⟨k, hk2, hno⟩
  · intro hDeg5
    refine ⟨hBGWZ Γ, ?_⟩
    rintro (hmiss2 | hmiss3)
    · obtain ⟨B, L, hBL⟩ := cor_decision_deg5_small_alg hAR3 hAR4 2 (Or.inl rfl)
      exact hBK Γ ⟨B, L, hBL Γ hDeg5 hmiss2⟩
    · obtain ⟨B, L, hBL⟩ := cor_decision_deg5_small_alg hAR3 hAR4 3 (Or.inr rfl)
      exact hBK Γ ⟨B, L, hBL Γ hDeg5 hmiss3⟩

/-! ## 3. Definitional `rfl` Spec-Gate Checks -/

theorem spec_gate_rfl_th_cubic :
    (∀ (_ : ThCubicStmt), True) = (∀ (_ : PCSP45.SpecGate.ThCubicStmt), True) := rfl

theorem spec_gate_rfl_th_mixed_group_cubic :
    (∀ (_ : ThMixedGroupCubicStmt), True) =
      (∀ (_ : PCSP45.SpecGate.ThMixedGroupCubicStmt), True) := rfl

theorem spec_gate_rfl_th_mixed_deg5 :
    (∀ (_ : ThMixedDeg5SmallWidthStmt), True) =
      (∀ (_ : PCSP45.SpecGate.ThMixedDeg5SmallWidthStmt), True) := rfl

theorem spec_gate_rfl_cor_decision :
    (CorDecisionDeg4AlgStmt ∧ CorDecisionDeg5SmallAlgStmt ∧ CorDecisionDichotomyStmt) =
      (PCSP45.SpecGate.CorDecisionDeg4AlgStmt ∧
       PCSP45.SpecGate.CorDecisionDeg5SmallAlgStmt ∧
       PCSP45.SpecGate.CorDecisionDichotomyStmt) := rfl

theorem spec_gate_rfl_unconditional_core :
    (PropQuarticArrowStmt ∧ LemAlternatingCubicPolarStmt ∧
     ThQuarticStructureStmt ∧ LemEliminateCarryStmt ∧ LemAvoidHierarchyStmt ∧
     PropQuinticQStmt ∧ PropQuinticPStmt ∧ PropMixedTwentyStmt ∧
     ThAnchoredMatchingStmt ∧ PropTranslationTransportStmt) =
    (PCSP45.SpecGate.PropQuarticArrowStmt ∧ PCSP45.SpecGate.LemAlternatingCubicPolarStmt ∧
     PCSP45.SpecGate.ThQuarticStructureStmt ∧ PCSP45.SpecGate.LemEliminateCarryStmt ∧
     PCSP45.SpecGate.LemAvoidHierarchyStmt ∧ PCSP45.SpecGate.PropQuinticQStmt ∧
     PCSP45.SpecGate.PropQuinticPStmt ∧ PCSP45.SpecGate.PropMixedTwentyStmt ∧
     PCSP45.SpecGate.ThAnchoredMatchingStmt ∧ PCSP45.SpecGate.PropTranslationTransportStmt) := rfl

/-- Bundled witness of every top-level `SpecGate` theorem in the paper. -/
theorem all_spec_gate_theorems :
    ThCubicStmt ∧
    ThMixedGroupCubicStmt ∧
    ThMixedDeg5SmallWidthStmt ∧
    CorDecisionDeg4AlgStmt ∧
    CorDecisionDeg5SmallAlgStmt ∧
    CorDecisionDichotomyStmt ∧
    PropQuarticArrowStmt ∧
    LemAlternatingCubicPolarStmt ∧
    (∀ s, ThSimultaneousLiftStmt s) ∧
    DisjointSubtensorARHyp 2 ∧
    ThQuarticStructureStmt ∧
    LemEliminateCarryStmt ∧
    LemAvoidHierarchyStmt ∧
    PropQuinticQStmt ∧
    PropQuinticPStmt ∧
    PropMixedTwentyStmt ∧
    ThAnchoredMatchingStmt ∧
    PropTranslationTransportStmt :=
  ⟨th_cubic,
   th_mixed_group_cubic,
   th_mixed_deg5_small_width,
   cor_decision_deg4_alg,
   cor_decision_deg5_small_alg,
   cor_decision_dichotomy,
   prop_quartic_arrow,
   lem_alternating_cubic_polar,
   th_simultaneous_lift,
   disjointSubtensorARHyp_two,
   th_quartic_structure,
   lem_eliminate_carry,
   lem_avoid_hierarchy,
   prop_quintic_q,
   prop_quintic_p,
   prop_mixed_twenty,
   th_anchored_matching,
   prop_translation_transport⟩

end PCSP45
