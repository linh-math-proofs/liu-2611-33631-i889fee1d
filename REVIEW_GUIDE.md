# Review guide: Constant-Factor Extension-Complexity Savings in Cartesian Squares of Polytopes

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25040939](https://doi.org/10.5281/zenodo.25040939)
- **Source problem:** [arXiv:2611.33631](https://arxiv.org/abs/2611.33631)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 99 | `3c780b67667c349da2313e20f3f90ea102d7509a573c49806e03b1b26c3f1b0c` |
| [`Defs.lean`](Defs.lean) | 63 | `7b257bb1dce75fdcb16615082fb517de09efa72c07c9a02c54f2d77bf5b44715` |
| [`comparator.json`](comparator.json) | 15 | `937bd9097219c4e823083f19b92687670900b09674788c79b020d8c2296be12a` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `Liu2611.main_target`
- **Exported answer/definition(s):** `Liu2611.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Lattice
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace Liu2611

/-- A nonempty polytope in `ℝ^d` is the convex hull of a nonempty finite set of points
(`arXiv:2611.33631`, Section 1). -/
def IsPolytope {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  ∃ S : Finset (Fin d → ℝ), S.Nonempty ∧ P = convexHull ℝ (S : Set (Fin d → ℝ))

/-- The Cartesian product `U × V` of sets `U ⊆ ℝ^{d₁}` and `V ⊆ ℝ^{d₂}`, embedded in
`ℝ^{d₁ + d₂}` via block coordinates (`arXiv:2611.33631`, Section 1). -/
def prodSet {d₁ d₂ : ℕ} (U : Set (Fin d₁ → ℝ)) (V : Set (Fin d₂ → ℝ)) :
    Set (Fin (d₁ + d₂) → ℝ) :=
  { w | (fun i => w (Fin.castAdd d₂ i)) ∈ U ∧ (fun j => w (Fin.natAdd d₁ j)) ∈ V }

/-- A set `P ⊆ ℝ^d` admits a linear extended formulation of size `r` (number of inequalities,
with linear equations counted for free) if there exists a polyhedron
`{ y ∈ ℝ^e | E y = b ∧ A y ≤ c }` with `r` inequalities and a linear map `π : ℝ^e →ₗ[ℝ] ℝ^d`
mapping that polyhedron onto `P` (`arXiv:2611.33631`, Section 1). -/
def HasExtendedFormulation {d : ℕ} (P : Set (Fin d → ℝ)) (r : ℕ) : Prop :=
  ∃ (e k : ℕ)
    (E : Matrix (Fin k) (Fin e) ℝ) (b : Fin k → ℝ)
    (A : Matrix (Fin r) (Fin e) ℝ) (c : Fin r → ℝ)
    (π : (Fin e → ℝ) →ₗ[ℝ] (Fin d → ℝ)),
    P = π '' { y : Fin e → ℝ | E.mulVec y = b ∧ ∀ i : Fin r, (A.mulVec y) i ≤ c i }

/-- The linear extension complexity `xc(P)` of `P ⊆ ℝ^d`: the minimum number of inequalities
in a linear description of a polyhedron that projects linearly onto `P`, with equations counted
for free (`arXiv:2611.33631`, Section 1). -/
noncomputable def xc {d : ℕ} (P : Set (Fin d → ℝ)) : ℕ :=
  sInf { r : ℕ | HasExtendedFormulation P r }

/-- The extension-complexity deficit `δ(U, V) = xc(U) + xc(V) - xc(U × V)`
(`arXiv:2611.33631`, Section 1). -/
noncomputable def deficit {d₁ d₂ : ℕ} (U : Set (Fin d₁ → ℝ)) (V : Set (Fin d₂ → ℝ)) : ℝ :=
  (xc U : ℝ) + (xc V : ℝ) - (xc (prodSet U V) : ℝ)

/-- The unit interval `[0, 1] ⊆ ℝ¹`, used for sanity checks. -/
def unitSegment : Set (Fin 1 → ℝ) :=
  { x | 0 ≤ x 0 ∧ x 0 ≤ 1 }

/-- **Open Question** of Minhao Liu, *Unbounded savings in the extension complexity of Cartesian
products* (`arXiv:2611.33631`, Section 7.3):

> Is there a sequence of polytopes `R_i` with `xc(R_i) → ∞` for which the ratios
> `δ(R_i, R_i) / (2 xc(R_i))` are bounded below by a positive constant? -/
def LiuOpenQuestion : Prop :=
  ∃ (d : ℕ → ℕ) (R : ∀ i : ℕ, Set (Fin (d i) → ℝ)) (c : ℝ),
    0 < c ∧
    (∀ i, IsPolytope (R i)) ∧
    (∀ M : ℕ, ∃ N : ℕ, ∀ i ≥ N, M ≤ xc (R i)) ∧
    (∀ i, 0 < xc (R i) ∧ c ≤ deficit (R i) (R i) / (2 * (xc (R i) : ℝ)))

/-- Sanity anchor 1: a single point `{0} ⊆ ℝ¹` is a polytope with `xc({0}) = 0`. -/
theorem sanity_point_xc_zero :
    IsPolytope ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) ∧
    xc ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) = 0 := by
  sorry

/-- Sanity anchor 2: the unit interval `[0, 1] ⊆ ℝ¹` is a polytope with `xc([0, 1]) = 2`. -/
theorem sanity_segment_xc_two :
    IsPolytope unitSegment ∧ xc unitSegment = 2 := by
  sorry

/-- Sanity anchor 3 (`arXiv:2611.33631`, Section 1): for all polytopes `U` and `V`, their
Cartesian product `U × V` is a polytope and `xc(U × V) ≤ xc(U) + xc(V)` (so `δ(U, V) ≥ 0`). -/
theorem sanity_subadditivity :
    ∀ {d₁ d₂ : ℕ} (U : Set (Fin d₁ → ℝ)) (V : Set (Fin d₂ → ℝ)),
      IsPolytope U → IsPolytope V →
      IsPolytope (prodSet U V) ∧ xc (prodSet U V) ≤ xc U + xc V ∧ 0 ≤ deficit U V := by
  sorry

/-- Sanity anchor 4 (`arXiv:2611.33631`, Section 1 / Grande–Padrol–Sanyal Corollary 2.4):
the unit square `[0, 1] × [0, 1]` has `xc([0, 1]²) = 4` and deficit `δ([0, 1], [0, 1]) = 0`. -/
theorem sanity_square_xc_four :
    xc (prodSet unitSegment unitSegment) = 4 ∧ deficit unitSegment unitSegment = 0 := by
  sorry

/-- Open truth value of Liu's open question (`arXiv:2611.33631`, Section 7.3): `true` if there
exists a sequence of polytopes `R_i` with `xc(R_i) → ∞` and `δ(R_i, R_i) / (2 xc(R_i)) ≥ c > 0`,
`false` otherwise. -/
def answer : Bool := sorry

/-- Main target: settle Liu's open question (`arXiv:2611.33631`, Section 7.3) affirmatively or
negatively, according to `answer`. -/
theorem main_target :
    if answer then LiuOpenQuestion else ¬ LiuOpenQuestion := by
  sorry

end Liu2611

end
```

## 2. Dictionary to the paper and mechanization boundary

- **Formalized scope:** Comparator checks two declarations against `Challenge.lean`: `Liu2611.answer` (defined as `true` in `Solution.lean`) and `Liu2611.main_target`, which proves the existence statement `LiuOpenQuestion` (a sequence of real polytopes `R_i` with `xc(R_i) -> infinity`, `xc(R_i) > 0`, and a uniform constant `c > 0` such that `delta(R_i, R_i)/(2 xc(R_i)) >= c` for all `i`). As supporting internal results proved in Lean (`exists_Rn_of_pos` in `Solution.lean` and its imported proof modules, not stated in `Challenge.lean` or compared by Comparator), the formalization proves for every `n >= 1` the existence of a real polytope `R_n` with `322n <= xc(R_n) <= (323 + 2^3211)n` and `delta(R_n, R_n) >= n/300`, yielding `c = 1/(600(323 + 2^3211))`. The accompanying manuscript `RESEARCH_NOTE.pdf` additionally claims and proves by hand that `R_n` is rational and satisfies the sharper deficit estimate `delta(R_n, R_n) >= (5/1401)n`; neither rationality nor the `5/1401` constant is formalized in Lean.
- **Statement divergences from source paper:** Comparator checks only `Liu2611.answer = true` and the existence theorem `Liu2611.main_target` (`LiuOpenQuestion`) in `Challenge.lean`. The explicit bounds `322n <= xc(R_n) <= (323 + 2^3211)n` and `delta(R_n, R_n) >= n/300` (yielding `c = 1/(600(323 + 2^3211))`) are proved in Lean as internal supporting results (`exists_Rn_of_pos` in `Solution.lean`) rather than stated in `Challenge.lean`. The accompanying manuscript `RESEARCH_NOTE.pdf` additionally proves that the constructed polytopes `R_n` are rational and satisfy the sharper deficit estimate `delta(R_n, R_n) >= (5/1401)n`; neither rationality nor the `5/1401` constant is formalized in Lean. The exact-arithmetic Python script (`scripts/verify_alt.py`) checks finite structural data and selected parameter values, not the universal quantifier.

## 3. Proof architecture and module map

Total Lean source: **8 modules** (**7,863 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`BlockConstruction.lean`](BlockConstruction.lean) | 1148 | Continuous-Modulus `Δ₄` Block `W(θ, Λ)`, Proposition 3, and Lemma 7 — `NCopies` (L21), `BlockRow` (L24), `Star` (L27), `card_star` (L29), `starVec` (L34), `starVec_nonneg` (L39), +28 more |
| [`Challenge.lean`](Challenge.lean) | 99 | `IsPolytope` (L14), `prodSet` (L19), `HasExtendedFormulation` (L27), `xc` (L37), `deficit` (L42), `unitSegment` (L46), +7 more |
| [`CoarseGraph.lean`](CoarseGraph.lean) | 829 | Coarse Bipartite Graph `Γ`, Balanced Measure `μ`, and `Δ₄` Combinatorics — `B` (L20), `BTriple` (L23), `card_B` (L25), `B_inter_nonempty` (L27), `B_meets_012` (L29), `B_meets_34` (L31), +32 more |
| [`Defs.lean`](Defs.lean) | 63 | `IsPolytope` (L14), `prodSet` (L19), `HasExtendedFormulation` (L27), `xc` (L37), `deficit` (L42), `unitSegment` (L46), +1 more |
| [`LowerBound.lean`](LowerBound.lean) | 1971 | Finite Weighted Expectation over `S → BTriple` under Product Measure `μ^S` — `wExp` (L26), `wExp_weight_nonneg` (L29), `wExp_one` (L33), `wExp_const` (L40), `wExp_sum` (L52), `wExp_mono` (L59), +19 more |
| [`PolytopeTransfer.lean`](PolytopeTransfer.lean) | 2046 | 1. Nonnegative Rank and the Splitting Lemma — `HasNonnegFactorization` (L26), `nonnegRank` (L33), `oneProd` (L37), `hasNonnegFactorization_self` (L42), `nonnegRank_le_of_hasNonnegFactorization` (L51), `le_nonnegRank_of_forall` (L55), +17 more |
| [`Solution.lean`](Solution.lean) | 503 | Final Assembly: Settling Minhao Liu's Open Question (`arXiv:2611.33631`, Section 7.3) — `answer` (L452), `main_target` (L455) |
| [`StarLocking.lean`](StarLocking.lean) | 1204 | Section 4.1: Normalization, Parameters, Star-Probe Locking, Claim 4.1 & Claim 4.2 — `tauVal` (L21), `betaVal` (L24), `epsVal` (L27), `deltaVal` (L30), `tauVal_pos` (L33), `betaVal_pos` (L38), +15 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=8 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (requires `pip install sympy`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms Liu2611.main_target'
```
