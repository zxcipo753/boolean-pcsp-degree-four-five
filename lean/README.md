# Lean 4 Formalization (`PCSP45`)

Formal verification of *Boolean promise CSPs in degrees four and five: tensor lifting and layered hardness* (Qian Peng and Peiwei Wu).

- **Toolchain**: `leanprover/lean4:v4.35.0` with `mathlib` (`56a005855ea17e0b0958f73ec801ae140b0a1679`).
- **Size**: 37 Lean files, 34,546 lines.
- **Kernel hygiene**: zero proof gaps, zero custom axioms, zero native-evaluation escapes (`#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`).
- **Double-kernel replay**: verified by `lake --wfail build PCSP45 PCSP45.MainTheorem`, `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `leanchecker --fresh PCSP45.MainTheorem`, and the independent Rust kernel `nanoda_bin` (41,863 declarations checked with zero errors; 39,933 exported declarations, NDJSON SHA-256 `d5a11f3e8c2a13ae646db6a3ebbf7f0a417dfeaf3323004ce2094ca41a64bea5`).

## Module Map

| Module | Scope |
|---|---|
| `PCSP45/SpecGate.lean` | Zero-internal-dependency statements of all theorems, propositions, lemmas, and corollaries. |
| `PCSP45/Contracts.lean` | Basic Boolean cube/minor algebra, diagonal normalization, missing-width reductions, and shared interfaces. |
| `PCSP45/F2Core.lean` (+ 6 submodules) | ANF/Möbius involution, Fourier analysis, Ramsey, `[cubic]` Theorem 5.1 (`missing_parity_functional_rank`), Lemma 3.1 (`lem_alternating_cubic_polar`), Lovett `ar ≤ pr`, unconditional order-2 Schur complement (`disjointSubtensorARHyp_two`), unconditional order-3 qualitative Milićević and random-subspace witness, Theorem 3.2 (`th_simultaneous_lift`), Lemma 6.2 (`lem_mixed_lift2`/`3`/`4`), and Proposition 8.2 (`prop_translation_transport`). |
| `PCSP45/Quartic.lean` (+ 6 submodules) | Theorem 5.1 (`th_quartic_structure`), mod-8 weight expansion (`mod8_weight_expansion`), and Lemma 5.2 (`lem_eliminate_carry`), all unconditional. |
| `PCSP45/CubicFactors.lean` (+ 4 submodules) | Lemma 4.1 (`lem_short_odd_covector`), Lemma 4.2 (`lem_transport`, unconditional), Lemma 4.3 (`lem_minimum_spaces`), and Theorem 1.1 (`th_cubic`). |
| `PCSP45/MixedFactors.lean` (+ 5 submodules) | Lemma 6.1 (`lem_avoid_hierarchy`, unconditional), ternary cyclic averaging, frequent-weight subgroup descent, and Theorem 1.2(1)–(2) (`th_mixed_group_cubic`, `th_mixed_deg5_small_width`). |
| `PCSP45/Examples.lean` (+ 7 submodules) | Propositions 2.1, 7.1, 7.2, 7.3 (`prop_quartic_arrow`, `prop_quintic_q`, `prop_quintic_p`, `prop_mixed_twenty`) and Theorem 8.1 (`th_anchored_matching`), all unconditional. |
| `PCSP45/MainTheorem.lean` | Assembly of all `SpecGate` discharges, Corollary 1.3 (`cor_decision_deg4_alg`, `cor_decision_deg5_small_alg`, `cor_decision_dichotomy`), and definitional `rfl` spec-gate witnesses. |

## Explicit External `Prop` Interfaces (Zero Custom Axioms)

1. **Unconditional theorems (13 results)**: Propositions 2.1, 7.1, 7.2, 7.3, 8.2; Lemmas 3.1, 4.2, 5.2, 6.1; Theorem 5.1; Theorem 8.1; Theorem 3.2 at order $s = 2$; Lemma 6.2 at order $s = 2$ (plus `[cubic]` Theorem 5.1, Lovett's `ar ≤ pr`, order-2 Karam–Milićević, order-3 qualitative Milićević, and the order-3 random-subspace witness).
2. **Higher-order tensor-subtensor input (`DisjointSubtensorARHyp s`, $s \in \{3, 4\}$)**: encapsulates the qualitative combination of Karam (*Adv. Combin.* 2026:10, Theorems 1.4 & 1.7) and Milićević (*GAFA* 2019, Theorem 3) over $\mathbb{F}_2$ as an explicit `Prop` hypothesis for Theorem 3.2 ($s \ge 3$), Lemma 4.1, Lemma 4.3, Theorem 1.1, Lemma 6.2 ($s = 3, 4$), Theorem 1.2, and Corollary 1.3.
3. **Complexity-theory transfers (`BGWZDecisionHyp`, `BanakhKozikHardnessHyp`)**: explicit `Prop` interfaces used only in `cor_decision_dichotomy` for the $\mathrm{BLP}+\mathrm{AIP}$ characterization of Brakensiek–Guruswami–Wrochna–Živný (*SICOMP* 2020) and the layered NP-hardness criterion of Banakh–Kozik (*LICS* 2024). The algebraic cores `cor_decision_deg4_alg` and `cor_decision_deg5_small_alg` do not take these hypotheses.

## Running the Verifier

```sh
cd lean
lake --wfail build PCSP45 PCSP45.MainTheorem
python3 check_lean.py --fresh
```

To skip `nanoda_bin` on hosts without the Rust checker installed, pass `--allow-missing-nanoda`.
