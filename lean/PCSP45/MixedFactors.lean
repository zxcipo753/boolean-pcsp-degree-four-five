module

public import PCSP45.MixedFactors.AvoidHierarchy
public import PCSP45.MixedFactors.Presentation
public import PCSP45.MixedFactors.Symmetrize
public import PCSP45.MixedFactors.Regularize
public import PCSP45.MixedFactors.Descent

@[expose] public section

/-!
# Section 6: Avoiding-Minor Hierarchy and Mixed-Factor Coordinate Lists (`PCSP45.MixedFactors`)

Aggregates and publicly exports the Section 6 results:
- `PCSP45.MixedFactors.AvoidHierarchy`: Lemma 6.1 (`lem_avoid_hierarchy`, 100% unconditional).
- `PCSP45.MixedFactors.Presentation`: anchored mixed presentations `MixedPres`, avoiding-minor
  pullbacks, complement identity `eq:compR`, frequent-weight subgroup & bucket filling,
  uniform degree bound, and initial presentation constructors.
- `PCSP45.MixedFactors.Symmetrize`: classical symmetrization change, ternary cyclic averaging
  `eq:average`, and full symmetrization contradiction lemmas.
- `PCSP45.MixedFactors.Regularize`: modular `MixedPres` combinators and the four pivot
  elimination theorems (quartic, cubic, binary quadratic, mod-4 quadratic).
- `PCSP45.MixedFactors.Descent`: lexicographic subgroup descent, Theorem 1.2(1)
  (`th_mixed_group_cubic`), and Theorem 1.2(2) (`th_mixed_deg5_small_width`).
-/

namespace PCSP45.MixedFactors

-- Contract verification aliases (all `rfl`-checked against `SpecGate`).
example : PCSP45.SpecGate.LemAvoidHierarchyStmt := lem_avoid_hierarchy
example : PCSP45.SpecGate.ThMixedGroupCubicStmt := th_mixed_group_cubic
example : PCSP45.SpecGate.ThMixedDeg5SmallWidthStmt := th_mixed_deg5_small_width

end PCSP45.MixedFactors
