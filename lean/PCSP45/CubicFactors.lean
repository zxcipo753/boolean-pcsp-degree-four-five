module

public import PCSP45.SpecGate
public import PCSP45.Contracts
public import PCSP45.F2Core
public import PCSP45.CubicFactors.ShortOdd
public import PCSP45.CubicFactors.Transport
public import PCSP45.CubicFactors.MinimumSpaces
public import PCSP45.CubicFactors.Main

@[expose] public section

/-!
# Section 4: Cubic Factors and the Degree-Four Dichotomy (`PCSP45.CubicFactors`)

Aggregates and publicly exports the Section 4 results:
1. `lem_short_odd_covector` (Lemma 4.1, `lem:odd`)
2. `lem_transport` (Lemma 4.2, `lem:transport`, 100% unconditional)
3. `lem_minimum_spaces` (Lemma 4.3, `lem:minimum`)
4. `th_cubic : ThCubicStmt` (Theorem 1.1, `th:cubic`)
-/

namespace PCSP45.CubicFactors

example : PCSP45.SpecGate.ThCubicStmt := th_cubic

end PCSP45.CubicFactors
