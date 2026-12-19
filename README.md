# Constant-Factor Extension-Complexity Savings in Cartesian Squares of Polytopes

[![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/liu-2611-33631-i889fee1d/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/liu-2611-33631-i889fee1d/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25033799](https://doi.org/10.5281/zenodo.25033799)  
**Source Problem:** [arXiv:2611.33631](https://arxiv.org/abs/2611.33631)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/liu-2611-33631-i889fee1d/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/liu-2611-33631-i889fee1d/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25033799)

We answer affirmatively the open question in Section 7.3 of Minhao Liu's *Unbounded savings in the extension complexity of Cartesian products* ([arXiv:2611.33631](https://arxiv.org/abs/2611.33631)). Comparator checks the affirmative answer (`Liu2611.answer = true`) and the existence theorem `Liu2611.main_target`: there exists a sequence of polytopes $R_i \subseteq \mathbb{R}^{d_i}$ with $\operatorname{xc}(R_i) \to \infty$ and a uniform positive lower bound $c > 0$ on the relative saving $\delta(R_i, R_i) / (2\operatorname{xc}(R_i))$. As supporting results proved in Lean (`exists_Rn_of_pos` in [`Solution.lean`](Solution.lean), not part of the compared `Challenge.lean` statement), the formalization establishes for every integer $n \ge 1$ a polytope $R_n$ with $322n \le \operatorname{xc}(R_n) \le (323 + 2^{3211})n$ and $\delta(R_n, R_n) \ge n/300$, yielding $c = 1/(600(323 + 2^{3211}))$. The accompanying manuscript [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) additionally establishes that the constructed polytopes $R_n$ are rational and gives the sharper deficit bound $\delta(R_n, R_n) \ge (5/1401)n$; neither rationality nor the $5/1401$ constant is formalized in Lean. The proof adapts Liu's choice-lifted bipartite incidence construction, star-locking framework, splitting lemma, and facet-wedge transfer to a fixed-size block with distinct rational slice moduli $\theta_i = i/(n+1)$, combined with a new two-block rigidity and balanced-measure multigraph charging lower bound.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 8 Lean modules (7,863 lines total), including the 99-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (99 lines, SHA-256 `3c780b67667c349d…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `Liu2611.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `Liu2611.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Scope:** Comparator checks two declarations against `Challenge.lean`: `Liu2611.answer` (defined as `true` in `Solution.lean`) and `Liu2611.main_target`, which proves the existence statement `LiuOpenQuestion` (a sequence of real polytopes `R_i` with `xc(R_i) -> infinity`, `xc(R_i) > 0`, and a uniform constant `c > 0` such that `delta(R_i, R_i)/(2 xc(R_i)) >= c` for all `i`). As supporting internal results proved in Lean (`exists_Rn_of_pos` in `Solution.lean` and its imported proof modules, not stated in `Challenge.lean` or compared by Comparator), the formalization proves for every `n >= 1` the existence of a real polytope `R_n` with `322n <= xc(R_n) <= (323 + 2^3211)n` and `delta(R_n, R_n) >= n/300`, yielding `c = 1/(600(323 + 2^3211))`. The accompanying manuscript `RESEARCH_NOTE.pdf` additionally claims and proves by hand that `R_n` is rational and satisfies the sharper deficit estimate `delta(R_n, R_n) >= (5/1401)n`; neither rationality nor the `5/1401` constant is formalized in Lean.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=8 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `3c780b67667c349d…`, `Defs.lean` `7b257bb1dce75fdc…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install sympy`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Install required packages: `pip install sympy`.

```bash
git clone https://github.com/linh-math-proofs/liu-2611-33631-i889fee1d
cd liu-2611-33631-i889fee1d
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms Liu2611.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 -m pip install sympy
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`BlockConstruction.lean`](BlockConstruction.lean), [`CoarseGraph.lean`](CoarseGraph.lean), [`LowerBound.lean`](LowerBound.lean), [`PolytopeTransfer.lean`](PolytopeTransfer.lean), [`StarLocking.lean`](StarLocking.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** Consistent with `RESEARCH_NOTE.pdf`, GPT-6 Luna did the bulk of the work on developing the mathematical proof and drafting the manuscript prose, alongside AI-assisted computational verification and Lean 4 formalization. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_liu_2611_33631_i889fee1d,
  author       = {Linh V. H. Le},
  title        = {Constant-Factor Extension-Complexity Savings in Cartesian Squares of Polytopes},
  year         = {2026},
  doi          = {10.5281/zenodo.25033799},
  url          = {https://doi.org/10.5281/zenodo.25033799}
}
```
