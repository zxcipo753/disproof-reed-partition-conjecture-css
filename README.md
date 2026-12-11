# Counterexamples to Reed's partition conjecture for 3-free digraphs

Qian Peng and Peiwei Wu · December 11, 2026 · Version 1.2.0

Correspondence to Qian Peng at qianpeng@student.unimelb.edu.au. [Qian Peng's ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu's ORCID](https://orcid.org/0009-0008-3096-1669)

[Read the preprint](disproof_reed_partition_conjecture_css.pdf) · [LaTeX source](disproof_reed_partition_conjecture_css.tex)

Every proper cut of the 24-vertex example has more arcs in each direction than half the number of crossing nonadjacent pairs. The 28-vertex example has the same property and is covered by two transitive tournaments. These answer Reed's partition question (Conjecture 1.4) in the negative. The general feedback inequality in Conjecture 1.2 remains open. [Chudnovsky, Seymour and Sullivan, revised text](https://web.math.princeton.edu/~pds/papers/triangles/paper.pdf#page=4)

| Vertices | Arcs | Missing pairs | Minimum feedback set | Best cut ratio | Unordered minimum-score cuts |
| ---: | ---: | ---: | ---: | :---: | ---: |
| 24 | 195 | 81 | 30 | 36/71 | 8 |
| 28 | 285 | 93 | 38 | 42/83 | 4 |

The universal first-cut coefficient is at least `sqrt((3+sqrt(3))/18)` and at most `20000/23213`. The lower endpoint is the exact supremum in the five-clique family. The upper bound uses Theorem 2.4 of Chen, Karson, Liu and Shen. The paper also proves a class-respecting cut theorem for undirected triangle-free templates and an exact Laplacian and bisection theorem for Eulerian complete joins. [Chen, Karson, Liu and Shen](https://doi.org/10.13001/1081-3810.1947)

## Reproduce the certificates

From the project root, use Python 3.10 or later with the standard library.

```sh
python3 -B -W error scripts/verify_all.py --seed 17
```

The program writes [verification_summary.json](verification_summary.json). Its `certificates` object contains the exhaustive counts, cut and feedback optima, exact spectral comparisons, and rational bounds. The `sampling` object contains the seed and results of the weighted pivot and larger cyclic experiments. The default seed is 17. To reproduce a second sample, substitute `--seed 913` in the command.

At orders 24 and 28, the program checks every class-count profile, counts labelled bipartitions using binomial multiplicities, and identifies complementary minimum suffixes. It cross-checks the reduction against every actual cut on smaller substitutions. Add `--direct-cuts` for an independent Gray-code count of all 142,606,334 unordered proper bipartitions of the two main examples. It also generates the 6,583 order-six isomorphism types and all 932,570 cyclic step sets through order 35. Exact cut witnesses cover all 10,516 dense cyclic supports. The algebraic bound uses rational arithmetic, and the Laplacian tests use integer elimination.

## Lean 4 formalization

The directory [lean/](lean/) contains a pure-kernel Lean 4 formalization (`leanprover/lean4:v4.35.0`, Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, 12 modules, 4,515 lines; 16,703 declarations checked with zero errors by `nanoda_bin`) of all nine numbered results (Lemmas 2.1–2.2, Theorems 1.1–1.5, and Propositions 5.1 and 7.1, including the two-sided asymptotic limit in Proposition 7.1) together with the feedback-arc-set equivalence `beta D = minFeedbackArcSet D`. All statements are locked by definitional `rfl` equality in [Audit.lean](lean/ReedPartition/Audit.lean) against the standalone Mathlib-only specification [SpecGate.lean](lean/ReedPartition/SpecGate.lean). The sharper upper bound `c_cut <= 20000/23213` in Theorem 1.3 takes the locked-pivot bound of Chen, Karson, Liu and Shen as an explicit hypothesis; the unconditional bound `c_cut <= 1`, the lower bound `sqrt((3+sqrt(3))/18) <= c_cut`, the five-clique supremum, and all other results are proved unconditionally with zero `sorry`, zero custom axioms, and zero `native_decide`.

To reproduce the full build, `#print axioms` check, and multi-kernel export replay (`leanchecker`, `leanchecker-paranoid`, `leanchecker --fresh`, and `nanoda_bin`):

```sh
python3 lean/check_lean.py --fresh --json-out lean/audit_report.json
```

## Build and verify the release

The LaTeX file contains both TikZ figures and the bibliography. A reproducible Tectonic build uses

```sh
SOURCE_DATE_EPOCH=1796947200 tectonic -X compile --keep-logs disproof_reed_partition_conjecture_css.tex
```

From the release directory's parent, check the distributed files with `shasum -a 256 -c release/SHA256SUMS.txt`. An extracted archive also contains its own `SHA256SUMS.txt` for the enclosed files. The distributed verification summary uses seed 17.

The manuscript and accompanying files are licensed under Creative Commons Attribution 4.0 International. [License](LICENSE)
