module

public import PCSP45.SpecGate
public import PCSP45.Examples.QuarticArrow
public import PCSP45.Examples.QuinticQ
public import PCSP45.Examples.QuinticP
public import PCSP45.Examples.MixedTwenty
public import PCSP45.Examples.AnchoredMatching

@[expose] public section

/-!
# `PCSP45.Examples`: Concrete Quartic, Quintic, Mixed, and Anchored Examples

Unconditionally proves and exports all five concrete theorem statements from
`PCSP45.SpecGate` (Sections 2, 7, and 8 of *Boolean promise CSPs in degrees four and five*):
1. `prop_quartic_arrow : PropQuarticArrowStmt` (Proposition 2.1, `prop:quartic-arrow`)
2. `prop_quintic_q : PropQuinticQStmt` (Proposition 7.1, `prop:q`)
3. `prop_quintic_p : PropQuinticPStmt` (Proposition 7.2, `prop:p`)
4. `prop_mixed_twenty : PropMixedTwentyStmt` (Proposition 7.3, `prop:twenty`)
5. `th_anchored_matching : ThAnchoredMatchingStmt` (Theorem 8.1, `th:wall`)
-/

namespace PCSP45.Examples

open PCSP45.SpecGate

/-- **Proposition 2.1** (`prop:quartic-arrow`). -/
theorem prop_quartic_arrow : PropQuarticArrowStmt :=
  QuarticArrow.prop_quartic_arrow

/-- **Proposition 7.1** (`prop:q`). -/
theorem prop_quintic_q : PropQuinticQStmt :=
  QuinticQ.prop_quintic_q

/-- **Proposition 7.2** (`prop:p`). -/
theorem prop_quintic_p : PropQuinticPStmt :=
  QuinticP.prop_quintic_p

/-- **Proposition 7.3** (`prop:twenty`). -/
theorem prop_mixed_twenty : PropMixedTwentyStmt :=
  MixedTwenty.prop_mixed_twenty

/-- **Theorem 8.1** (`th:wall`). -/
theorem th_anchored_matching : ThAnchoredMatchingStmt :=
  AnchoredMatching.th_anchored_matching

end PCSP45.Examples
