module

public import PCSP45.F2Core.Poly
public import PCSP45.F2Core.DegreeReduction
public import PCSP45.F2Core.Ranks
public import PCSP45.F2Core.Order3
public import PCSP45.F2Core.SimultaneousLift
public import PCSP45.F2Core.MixedLift

@[expose] public section

/-!
# Core `𝔽₂`-Polynomial, Tensor-Rank, and Simultaneous-Lifting Engine (`PCSP45.F2Core`)

Aggregates and publicly exports the core polynomial, tensor-rank, and lifting results:
- `PCSP45.F2Core.Poly`: ANF/Möbius involution, degree calculus, sparse nonvanishing and density,
  finite Fourier analysis, fourfold sumset Bogolyubov lemma, multicolor graph Ramsey, and `𝔽₂`
  linear algebra (`kernel_basis`, `sectionMap`, `ker_projection`, `extend_basis`, `separating_form`).
- `PCSP45.F2Core.DegreeReduction`: `[cubic]` Theorem 5.1 (`missing_parity_functional_rank`) and
  Proposition 8.2 (`prop_translation_transport`).
- `PCSP45.F2Core.Ranks`: multilinear polars, quadratic bias and elimination, cubic slice
  elimination (`eq:cubeliminate`), short pin witness, subspace and coordinate rank-drop bounds,
  Lemma 3.1 (`lem_alternating_cubic_polar`), Lovett's inequality (`lovett_ar_le_pr`), and
  order-2 Schur complement (`exists_disjoint_invertible_submatrix`, `disjointSubtensorARHyp_two`).
- `PCSP45.F2Core.Order3`: unconditional order-3 qualitative Milićević (`qualitative_milicevic_order3`)
  and random-subspace analytic-rank witness (`exists_bounded_subspace_ar`).
- `PCSP45.F2Core.SimultaneousLift`: Theorem 3.2 (`th_simultaneous_lift`) in every order `s ≥ 2`.
- `PCSP45.F2Core.MixedLift`: Lemma 6.2 (`lem_mixed_lift2`, `lem_mixed_lift3`, `lem_mixed_lift4`).
-/

namespace PCSP45.F2Core

-- Contract verification aliases (all `rfl`-checked against `SpecGate` and `Contracts`).
example : PCSP45.Contracts.MissingParityFunctionalRankStmt := missing_parity_functional_rank
example : PCSP45.SpecGate.LemAlternatingCubicPolarStmt := lem_alternating_cubic_polar
example : PCSP45.Contracts.LovettARLePRStmt := lovett_ar_le_pr
example : PCSP45.SpecGate.DisjointSubtensorARHyp 2 := disjointSubtensorARHyp_two
example : PCSP45.Contracts.QualitativeMilicevic3Stmt := qualitative_milicevic_order3
example : PCSP45.Contracts.RandomSubspaceWitness3Stmt := exists_bounded_subspace_ar
example (s : ℕ) : PCSP45.SpecGate.ThSimultaneousLiftStmt s := th_simultaneous_lift s
example : PCSP45.Contracts.LemMixedLift2Stmt := lem_mixed_lift2
example : PCSP45.Contracts.LemMixedLift3Stmt := lem_mixed_lift3
example : PCSP45.Contracts.LemMixedLift4Stmt := lem_mixed_lift4
example : PCSP45.SpecGate.PropTranslationTransportStmt := prop_translation_transport

end PCSP45.F2Core
