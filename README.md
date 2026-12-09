# Boolean promise CSPs in degrees four and five

*Tensor lifting and layered hardness*  
Qian Peng and Peiwei Wu · 9 December 2026 · v1.0.0

For finite Boolean promise templates whose polymorphisms have algebraic degree at most four, the combined basic linear and affine integer relaxations decide the problem exactly when every two-block width occurs. One missing width gives decision NP-hardness. The proof assigns bounded coordinate lists with an overlapping adjacent pair on every sufficiently long ordinary minor chain. A degree-four example rules out a universal overlap guarantee on individual arrows.

| Hypothesis | Conclusion |
| --- | --- |
| Boundedly many classical cubic readings, optionally together with weights in a bounded abelian 2-group | The decision dichotomy holds at every width, without a separate degree assumption on the decoder. |
| Degree at most five and missing width two or three | Decision NP-hardness. At width three the result includes non-folded operations. |
| Quartic with bounded essential partition rank of its fourth polar | An exact decomposition into a cubic, one term of the form `e₄(Ax)`, and boundedly many products. |
| The two explicit quintic families | One has one-arrow choice at first missing width three. The other has first missing width five and four-arrow choice while failing even injective one-arrow choice. |
| The anchored mod-four matching | A complement-respecting symmetric anchor cannot symmetrize the reading on either placement in the two blocks at a width of at least four. |

The paper also gives simultaneous lifting at high essential rank in every tensor order, states the hypotheses for translation-commuting transport, and constructs a mixed quintic with unbounded essential ranks that misses width 20. General degree five at larger missing widths, fixed degrees six and above, and unrestricted finite Boolean templates remain open.

## Manuscript and computations

The manuscript is **boolean_pcsp_degree_four_five.pdf**, with source **boolean_pcsp_degree_four_five.tex**. Both are in `paper/` in the source tree. The program and its deterministic JSON report are in `scripts/`. In the loose release assets these four files are side by side. The tar and ZIP distributions preserve the source tree.

From the source root, run the finite checks with Python 3.8 or later. The program uses the standard library.

```sh
python3 scripts/verify_degree_four_five.py
```

The default output is `verification_summary.json` beside the program. Use `--json-out PATH` to choose another destination. For loose assets use `python3 verify_degree_four_five.py`. The report records a count for each named predicate, finite enumeration results, pass flags, and SHA-256 digests of the verifier and its canonical results. The finite checks cover explicit tables and algebraic identities. The statements uniform in arity and the complexity consequences are proved in the manuscript.

Build the PDF from the source root with Tectonic. The figure and bibliography are included in the TeX file.

```sh
tectonic paper/boolean_pcsp_degree_four_five.tex
```

To check the distributed files, run `shasum -a 256 -c SHA256SUMS.txt` in the directory containing the manifest. The release manifest includes the archive files. The manifest inside each archive covers its source tree.

## Related manuscripts

The reduction from a missing odd parity minor to boundedly many lower-degree readings and the bounded-group chain-length bound are Theorems 5.1 and 7.3 of *Basic SDP and the cubic dichotomy for Boolean promise CSPs*. [Version 1.0.0](https://github.com/zxcipo753/boolean-pcsp-sdp-cubic/releases/tag/v1.0.0)

For the separate classification by relation arity, see *Quaternary Boolean promise constraints and outer-layer extensions of NAE*. [Version 1.0.1](https://github.com/zxcipo753/quaternary-boolean-pcsp-dichotomy/releases/tag/v1.0.1) · [Version DOI](https://doi.org/10.5281/zenodo.24966614)

## Citation and license

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu. *Boolean promise CSPs in degrees four and five: tensor lifting and layered hardness*. 9 December 2026. Mathematics Subject Classification (2020) 68Q17, 15A69. [Qian Peng’s ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu’s ORCID](https://orcid.org/0009-0008-3096-1669)

The manuscript, figure, documentation and verification summary use CC BY 4.0. The Python verifier uses the MIT License. [Citation metadata](CITATION.cff) · [License](LICENSE)
