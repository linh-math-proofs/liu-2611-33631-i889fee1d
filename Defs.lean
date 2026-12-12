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

end Liu2611

end
