module

public import Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Liu2611

/-!
## Coarse Bipartite Graph `Γ`, Balanced Measure `μ`, and `Δ₄` Combinatorics
-/

/-- The 9-set intersecting family `B = C([5], 3) \ {{0, 1, 2}}`. -/
def B : Finset (Finset (Fin 5)) :=
  (Finset.univ.powersetCard 3).filter fun T => T ≠ ({0, 1, 2} : Finset (Fin 5))

abbrev BTriple := { T : Finset (Fin 5) // T ∈ B }

lemma card_B : B.card = 9 := by decide

lemma B_inter_nonempty : ∀ T₁ T₂ : BTriple, (T₁.1 ∩ T₂.1).Nonempty := by decide

lemma B_meets_012 : ∀ T : BTriple, ∃ a ∈ T.1, a = 0 ∨ a = 1 ∨ a = 2 := by decide

lemma B_meets_34 : ∀ T : BTriple, ∃ b ∈ T.1, b = 3 ∨ b = 4 := by decide

lemma B_card_three : ∀ T : BTriple, T.1.card = 3 := by decide

/-- The fixed triple `T₀ = {0, 1, 3} ∈ B` used for star probes. -/
def T0 : BTriple := ⟨{0, 1, 3}, by decide⟩

/-- The 11 right nodes of `Γ`: the 9 triples of `B`, plus `P₁ = {0, 1, 2}` and `P₂ = {3, 4}`. -/
inductive RightNode : Type
  | triple (T : BTriple)
  | p1
  | p2
  deriving DecidableEq

instance : Fintype RightNode :=
  Fintype.ofEquiv (BTriple ⊕ Bool)
    { toFun := fun x => match x with
        | Sum.inl T => RightNode.triple T
        | Sum.inr false => RightNode.p1
        | Sum.inr true => RightNode.p2
      invFun := fun r => match r with
        | RightNode.triple T => Sum.inl T
        | RightNode.p1 => Sum.inr false
        | RightNode.p2 => Sum.inr true
      left_inv := fun x => by rcases x with T | b; rfl; cases b <;> rfl
      right_inv := fun r => by cases r <;> rfl }

/-- The subset of `[5]` attached to each right node. -/
def RightNode.elems : RightNode → Finset (Fin 5)
  | RightNode.triple T => T.1
  | RightNode.p1 => {0, 1, 2}
  | RightNode.p2 => {3, 4}

/-- The 16 coarse nodes of `Γ`: 5 left nodes `0..4` and 11 right nodes. -/
inductive CoarseNode : Type
  | left (s : Fin 5)
  | right (r : RightNode)
  deriving DecidableEq

instance : Fintype CoarseNode :=
  Fintype.ofEquiv (Fin 5 ⊕ RightNode)
    { toFun := fun x => match x with
        | Sum.inl s => CoarseNode.left s
        | Sum.inr r => CoarseNode.right r
      invFun := fun f => match f with
        | CoarseNode.left s => Sum.inl s
        | CoarseNode.right r => Sum.inr r
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun f => by cases f <;> rfl }

/-- The 32 coarse edges of `Γ`: pairs `(s, R)` with `s ∈ R.elems`. -/
abbrev CoarseEdge := { e : Fin 5 × RightNode // e.1 ∈ e.2.elems }

/-- Incidence relation between coarse nodes and coarse edges. -/
def CoarseEdge.incident (f : CoarseNode) (e : CoarseEdge) : Prop :=
  match f with
  | CoarseNode.left s => e.1.1 = s
  | CoarseNode.right r => e.1.2 = r

instance (f : CoarseNode) (e : CoarseEdge) : Decidable (CoarseEdge.incident f e) := by
  cases f <;> dsimp [CoarseEdge.incident] <;> infer_instance

/-- Coarse edges incident to a given coarse node `f`. -/
abbrev IncidentEdge (f : CoarseNode) := { e : CoarseEdge // e.incident f }

lemma card_coarseEdge : Fintype.card CoarseEdge = 32 := by decide

lemma deg_ge_two : ∀ f : CoarseNode, 2 ≤ Fintype.card (IncidentEdge f) := by decide

lemma deg_le_seven : ∀ f : CoarseNode, Fintype.card (IncidentEdge f) ≤ 7 := by decide

/-- Distinct coarse nodes have an edge incident to the first and not the second. -/
lemma exists_edge_incident_not_incident :
    ∀ f₁ f₂ : CoarseNode, f₁ ≠ f₂ → ∃ e : CoarseEdge, e.incident f₁ ∧ ¬ e.incident f₂ := by
  decide

/-- Coarse incidence operator `E c (f) = ∑_{e ∈ I(f)} c(e)`. -/
def coarseEval (c : CoarseEdge → ℝ) (f : CoarseNode) : ℝ :=
  ∑ e : CoarseEdge, if e.incident f then c e else 0

lemma coarseEval_add (c₁ c₂ : CoarseEdge → ℝ) (f : CoarseNode) :
    coarseEval (c₁ + c₂) f = coarseEval c₁ f + coarseEval c₂ f := by
  unfold coarseEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

lemma coarseEval_sub (c₁ c₂ : CoarseEdge → ℝ) (f : CoarseNode) :
    coarseEval (c₁ - c₂) f = coarseEval c₁ f - coarseEval c₂ f := by
  unfold coarseEval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

lemma coarseEval_smul (a : ℝ) (c : CoarseEdge → ℝ) (f : CoarseNode) :
    coarseEval (a • c) f = a * coarseEval c f := by
  unfold coarseEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

lemma coarseEval_single (e₀ : CoarseEdge) (f : CoarseNode) :
    coarseEval (fun e => if e = e₀ then (1 : ℝ) else 0) f =
      if e₀.incident f then 1 else 0 := by
  unfold coarseEval
  have : ∀ e : CoarseEdge,
      (if e.incident f then (if e = e₀ then (1 : ℝ) else 0) else 0) =
      if e = e₀ then (if e₀.incident f then (1 : ℝ) else 0) else 0 := by
    intro e; by_cases h : e = e₀
    · subst h; simp
    · simp [h]
  simp_rw [this]
  simp

/-- Helper: every pair of distinct left nodes shares a right neighbor distinct from any given `R`. -/
private lemma exists_common_right_ne :
    ∀ (s₁ s₂ : Fin 5) (R : RightNode), s₁ ≠ s₂ →
      ∃ R' : RightNode, R' ≠ R ∧ s₁ ∈ R'.elems ∧ s₂ ∈ R'.elems := by
  decide

private lemma exists_other_left :
    ∀ (s : Fin 5) (R : RightNode), s ∈ R.elems → ∃ a : Fin 5, a ≠ s ∧ a ∈ R.elems := by
  decide

private lemma exists_right_avoiding :
    ∀ (s a₁ a₂ : Fin 5), a₁ ≠ s → a₂ ≠ s →
      ∃ R' : RightNode, s ∉ R'.elems ∧ a₁ ∈ R'.elems ∧ a₂ ∈ R'.elems := by
  decide

/-- Helper: for any left node `s` and two distinct right neighbors `R₁, R₂`, there exist
`a₁ ∈ R₁ \ {s}`, `a₂ ∈ R₂ \ {s}`, and `R' ∈ RightNode` with `s ∉ R'`, `a₁ ∈ R'`, `a₂ ∈ R'`. -/
private lemma exists_bypass_left (s : Fin 5) (R₁ R₂ : RightNode)
    (hs1 : s ∈ R₁.elems) (hs2 : s ∈ R₂.elems) :
    ∃ (a₁ a₂ : Fin 5) (R' : RightNode),
      a₁ ≠ s ∧ a₂ ≠ s ∧ a₁ ∈ R₁.elems ∧ a₂ ∈ R₂.elems ∧
      s ∉ R'.elems ∧ a₁ ∈ R'.elems ∧ a₂ ∈ R'.elems := by
  obtain ⟨a₁, ha₁s, ha₁R1⟩ := exists_other_left s R₁ hs1
  obtain ⟨a₂, ha₂s, ha₂R2⟩ := exists_other_left s R₂ hs2
  obtain ⟨R', hsR', ha₁R', ha₂R'⟩ := exists_right_avoiding s a₁ a₂ ha₁s ha₂s
  exact ⟨a₁, a₂, R', ha₁s, ha₂s, ha₁R1, ha₂R2, hsR', ha₁R', ha₂R'⟩

/-- **Alternating-Cycle Kernel Lemma:**
For every coarse node `f` and any two distinct incident edges `e₁ ≠ e₂` of `f`, there exists
`z ∈ ker(E)` such that `z e₁ = 1`, `z e₂ = -1`, and `z e = 0` for all other edges `e` incident to `f`. -/
lemma exists_coarse_cycle_kernel (f : CoarseNode) (e₁ e₂ : IncidentEdge f) (hne : e₁ ≠ e₂) :
    ∃ z : CoarseEdge → ℝ,
      (∀ v : CoarseNode, coarseEval z v = 0) ∧
      z e₁.1 = 1 ∧ z e₂.1 = -1 ∧
      (∀ e : IncidentEdge f, e ≠ e₁ → e ≠ e₂ → z e.1 = 0) := by
  let ind : CoarseEdge → CoarseEdge → ℝ := fun e₀ e => if e = e₀ then 1 else 0
  have hind_eval : ∀ (e₀ : CoarseEdge) (v : CoarseNode),
      coarseEval (ind e₀) v =
        (if v = CoarseNode.left e₀.1.1 then 1 else 0) +
        (if v = CoarseNode.right e₀.1.2 then 1 else 0) := by
    intro e₀ v
    rw [coarseEval_single]
    cases v with
    | left s =>
      simp only [CoarseEdge.incident, CoarseNode.left.injEq, reduceCtorEq, ↓reduceIte, add_zero]
      by_cases h : e₀.1.1 = s
      · subst h; simp
      · have h' : s ≠ e₀.1.1 := Ne.symm h
        simp [h, h']
    | right r =>
      simp only [CoarseEdge.incident, reduceCtorEq, CoarseNode.right.injEq, ↓reduceIte, zero_add]
      by_cases h : e₀.1.2 = r
      · subst h; simp
      · have h' : r ≠ e₀.1.2 := Ne.symm h
        simp [h, h']
  cases f with
  | right R =>
    have hR₁ : e₁.1.1.2 = R := e₁.2
    have hR₂ : e₂.1.1.2 = R := e₂.2
    let s₁ := e₁.1.1.1
    let s₂ := e₂.1.1.1
    have hs_ne : s₁ ≠ s₂ := by
      intro h
      apply hne
      apply Subtype.ext; apply Subtype.ext
      exact Prod.ext h (by rw [hR₁, hR₂])
    obtain ⟨R', hR'ne, hs₁R', hs₂R'⟩ := exists_common_right_ne s₁ s₂ R hs_ne
    let e3 : CoarseEdge := ⟨(s₁, R'), hs₁R'⟩
    let e4 : CoarseEdge := ⟨(s₂, R'), hs₂R'⟩
    let z : CoarseEdge → ℝ := ind e₁.1 - ind e3 + ind e4 - ind e₂.1
    refine ⟨z, ?_, ?_, ?_, ?_⟩
    · intro v
      simp only [z, coarseEval_sub, coarseEval_add, hind_eval, hR₁, hR₂]
      ring
    · have h13 : e₁.1 ≠ e3 := fun h => hR'ne (by rw [← hR₁, congrArg (fun x => x.1.2) h])
      have h14 : e₁.1 ≠ e4 := fun h => hR'ne (by rw [← hR₁, congrArg (fun x => x.1.2) h])
      have h12 : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
      simp [z, ind, h13, h14, h12]
    · have h21 : e₂.1 ≠ e₁.1 := fun h => hne (Subtype.ext h.symm)
      have h23 : e₂.1 ≠ e3 := fun h => hR'ne (by rw [← hR₂, congrArg (fun x => x.1.2) h])
      have h24 : e₂.1 ≠ e4 := fun h => hR'ne (by rw [← hR₂, congrArg (fun x => x.1.2) h])
      simp [z, ind, h21, h23, h24]
    · intro e he1 he2
      have hne1 : e.1 ≠ e₁.1 := fun h => he1 (Subtype.ext h)
      have hne2 : e.1 ≠ e₂.1 := fun h => he2 (Subtype.ext h)
      have hne3 : e.1 ≠ e3 := fun h => hR'ne (by rw [← e.2, congrArg (fun x => x.1.2) h])
      have hne4 : e.1 ≠ e4 := fun h => hR'ne (by rw [← e.2, congrArg (fun x => x.1.2) h])
      simp [z, ind, hne1, hne2, hne3, hne4]
  | left s =>
    have hs₁ : e₁.1.1.1 = s := e₁.2
    have hs₂ : e₂.1.1.1 = s := e₂.2
    let R₁ := e₁.1.1.2
    let R₂ := e₂.1.1.2
    have hR_ne : R₁ ≠ R₂ := by
      intro h
      apply hne
      apply Subtype.ext; apply Subtype.ext
      exact Prod.ext (by rw [hs₁, hs₂]) h
    have hs_in_R1 : s ∈ R₁.elems := by rw [← hs₁]; exact e₁.1.2
    have hs_in_R2 : s ∈ R₂.elems := by rw [← hs₂]; exact e₂.1.2
    obtain ⟨a₁, a₂, R', ha₁s, ha₂s, ha₁R1, ha₂R2, hsR', ha₁R', ha₂R'⟩ :=
      exists_bypass_left s R₁ R₂ hs_in_R1 hs_in_R2
    let e3 : CoarseEdge := ⟨(a₁, R₁), ha₁R1⟩
    let e4 : CoarseEdge := ⟨(a₁, R'), ha₁R'⟩
    let e5 : CoarseEdge := ⟨(a₂, R'), ha₂R'⟩
    let e6 : CoarseEdge := ⟨(a₂, R₂), ha₂R2⟩
    let z : CoarseEdge → ℝ := ind e₁.1 - ind e3 + ind e4 - ind e5 + ind e6 - ind e₂.1
    refine ⟨z, ?_, ?_, ?_, ?_⟩
    · intro v
      simp only [z, coarseEval_sub, coarseEval_add, hind_eval, hs₁, hs₂]
      ring
    · have h13 : e₁.1 ≠ e3 := fun h => ha₁s (by have := congrArg (fun x => x.1.1) h; exact this.symm.trans hs₁)
      have h14 : e₁.1 ≠ e4 := fun h => ha₁s (by have := congrArg (fun x => x.1.1) h; exact this.symm.trans hs₁)
      have h15 : e₁.1 ≠ e5 := fun h => ha₂s (by have := congrArg (fun x => x.1.1) h; exact this.symm.trans hs₁)
      have h16 : e₁.1 ≠ e6 := fun h => ha₂s (by have := congrArg (fun x => x.1.1) h; exact this.symm.trans hs₁)
      have h12 : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
      simp [z, ind, h13, h14, h15, h16, h12]
    · have h21 : e₂.1 ≠ e₁.1 := fun h => hne (Subtype.ext h.symm)
      have h23 : e₂.1 ≠ e3 := fun h => ha₁s (by have := congrArg (fun x => x.1.1) h; exact this.symm.trans hs₂)
      have h24 : e₂.1 ≠ e4 := fun h => ha₁s (by have := congrArg (fun x => x.1.1) h; exact this.symm.trans hs₂)
      have h25 : e₂.1 ≠ e5 := fun h => ha₂s (by have := congrArg (fun x => x.1.1) h; exact this.symm.trans hs₂)
      have h26 : e₂.1 ≠ e6 := fun h => ha₂s (by have := congrArg (fun x => x.1.1) h; exact this.symm.trans hs₂)
      simp [z, ind, h21, h23, h24, h25, h26]
    · intro e he1 he2
      have hne1 : e.1 ≠ e₁.1 := fun h => he1 (Subtype.ext h)
      have hne2 : e.1 ≠ e₂.1 := fun h => he2 (Subtype.ext h)
      have hne3 : e.1 ≠ e3 := fun h => ha₁s (by have := congrArg (fun x => x.1.1) h; exact this.symm.trans e.2)
      have hne4 : e.1 ≠ e4 := fun h => ha₁s (by have := congrArg (fun x => x.1.1) h; exact this.symm.trans e.2)
      have hne5 : e.1 ≠ e5 := fun h => ha₂s (by have := congrArg (fun x => x.1.1) h; exact this.symm.trans e.2)
      have hne6 : e.1 ≠ e6 := fun h => ha₂s (by have := congrArg (fun x => x.1.1) h; exact this.symm.trans e.2)
      simp [z, ind, hne1, hne2, hne3, hne4, hne5, hne6]

/-- Helper: every left node `s` shares a right neighbor with `0`. -/
private lemma exists_right_with_zero :
    ∀ s : Fin 5, ∃ R : RightNode, (0 : Fin 5) ∈ R.elems ∧ s ∈ R.elems := by
  decide

/-- Helper: every right node `R` has a left neighbor. -/
private lemma exists_left_of_right :
    ∀ R : RightNode, ∃ s : Fin 5, s ∈ R.elems := by
  decide

/-- **Image of `E`:** Every balanced vector `y : CoarseNode → ℝ` (left sum = right sum) lies in
the image of `coarseEval`. -/
lemma exists_coarse_preimage (y : CoarseNode → ℝ)
    (hbal : ∑ s : Fin 5, y (CoarseNode.left s) = ∑ r : RightNode, y (CoarseNode.right r)) :
    ∃ c : CoarseEdge → ℝ, ∀ f : CoarseNode, coarseEval c f = y f := by
  let ind : CoarseEdge → CoarseEdge → ℝ := fun e₀ e => if e = e₀ then 1 else 0
  have hind_eval : ∀ (e₀ : CoarseEdge) (v : CoarseNode),
      coarseEval (ind e₀) v =
        (if v = CoarseNode.left e₀.1.1 then 1 else 0) +
        (if v = CoarseNode.right e₀.1.2 then 1 else 0) := by
    intro e₀ v
    rw [coarseEval_single]
    cases v with
    | left s =>
      simp only [CoarseEdge.incident, CoarseNode.left.injEq, reduceCtorEq, ↓reduceIte, add_zero]
      by_cases h : e₀.1.1 = s
      · subst h; simp
      · have h' : s ≠ e₀.1.1 := Ne.symm h
        simp [h, h']
    | right r =>
      simp only [CoarseEdge.incident, reduceCtorEq, CoarseNode.right.injEq, ↓reduceIte, zero_add]
      by_cases h : e₀.1.2 = r
      · subst h; simp
      · have h' : r ≠ e₀.1.2 := Ne.symm h
        simp [h, h']
  -- For each `s : Fin 5`, build `cL s` with `coarseEval (cL s) = e_{left s} - e_{left 0}`
  have hcL_ex : ∀ s : Fin 5, ∃ c : CoarseEdge → ℝ, ∀ v : CoarseNode,
      coarseEval c v = (if v = CoarseNode.left s then 1 else 0) -
                       (if v = CoarseNode.left 0 then 1 else 0) := by
    intro s
    obtain ⟨R, h0R, hsR⟩ := exists_right_with_zero s
    let e1 : CoarseEdge := ⟨(s, R), hsR⟩
    let e0 : CoarseEdge := ⟨(0, R), h0R⟩
    refine ⟨ind e1 - ind e0, fun v => ?_⟩
    simp only [coarseEval_sub, hind_eval]
    ring
  choose cL hcL using hcL_ex
  -- For each `r : RightNode`, build `cR r` with `coarseEval (cR r) = e_{right r} + e_{left 0}`
  have hcR_ex : ∀ r : RightNode, ∃ c : CoarseEdge → ℝ, ∀ v : CoarseNode,
      coarseEval c v = (if v = CoarseNode.right r then 1 else 0) +
                       (if v = CoarseNode.left 0 then 1 else 0) := by
    intro r
    obtain ⟨s, hsR⟩ := exists_left_of_right r
    let e1 : CoarseEdge := ⟨(s, r), hsR⟩
    refine ⟨ind e1 - cL s, fun v => ?_⟩
    simp only [coarseEval_sub, hind_eval, hcL]
    ring
  choose cR hcR using hcR_ex
  let c : CoarseEdge → ℝ := fun e =>
    (∑ s : Fin 5, y (CoarseNode.left s) * cL s e) +
    (∑ r : RightNode, y (CoarseNode.right r) * cR r e)
  have hsum_eval : ∀ {ι : Type} (S : Finset ι) (a : ι → ℝ) (g : ι → CoarseEdge → ℝ)
      (v : CoarseNode),
      coarseEval (fun e => ∑ i ∈ S, a i * g i e) v = ∑ i ∈ S, a i * coarseEval (g i) v := by
    intro ι S a g v
    unfold coarseEval
    calc
      ∑ e : CoarseEdge, (if e.incident v then ∑ i ∈ S, a i * g i e else 0)
          = ∑ e : CoarseEdge, ∑ i ∈ S, if e.incident v then a i * g i e else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp
      _ = ∑ i ∈ S, ∑ e : CoarseEdge, if e.incident v then a i * g i e else 0 := Finset.sum_comm
      _ = ∑ i ∈ S, a i * ∑ e : CoarseEdge, if e.incident v then g i e else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> ring
  refine ⟨c, fun v => ?_⟩
  have hadd : coarseEval c v =
      coarseEval (fun e => ∑ s : Fin 5, y (CoarseNode.left s) * cL s e) v +
      coarseEval (fun e => ∑ r : RightNode, y (CoarseNode.right r) * cR r e) v :=
    coarseEval_add _ _ v
  have hL := hsum_eval Finset.univ (fun s => y (CoarseNode.left s)) cL v
  have hR := hsum_eval Finset.univ (fun r => y (CoarseNode.right r)) cR v
  rw [hadd, hL, hR]
  simp_rw [hcL, hcR]
  cases v with
  | left s₀ =>
    simp only [CoarseNode.left.injEq, reduceCtorEq, ↓reduceIte, zero_add, mul_sub, mul_ite, mul_one,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ]
    by_cases hs0 : s₀ = 0
    · subst hs0; simp [hbal]
    · simp [hs0]
  | right r₀ =>
    simp only [reduceCtorEq, ↓reduceIte, sub_zero, add_zero, mul_zero, Finset.sum_const_zero,
      zero_add, CoarseNode.right.injEq, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ]

/-!
## Balanced Measure `μ` on `B`
-/

/-- The balanced probability measure `μ` on `B` (`2/15` on type-(2,1) triples, `1/15` on type-(1,2)). -/
noncomputable def mu (T : BTriple) : ℝ :=
  if (T.1 ∩ ({0, 1, 2} : Finset (Fin 5))).card = 2 then (2 : ℝ) / 15 else 1 / 15

lemma mu_nonneg (T : BTriple) : 0 ≤ mu T := by
  unfold mu; split_ifs <;> norm_num

lemma mu_le_two_fifteenths (T : BTriple) : mu T ≤ 2 / 15 := by
  unfold mu; split_ifs <;> norm_num

lemma sum_mu : ∑ T : BTriple, mu T = 1 := by
  have hcount :
      (Finset.univ.filter fun T : BTriple => (T.1 ∩ ({0, 1, 2} : Finset (Fin 5))).card = 2).card = 6 ∧
      (Finset.univ.filter fun T : BTriple => (T.1 ∩ ({0, 1, 2} : Finset (Fin 5))).card ≠ 2).card = 3 := by
    decide
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun T : BTriple => (T.1 ∩ ({0, 1, 2} : Finset (Fin 5))).card = 2)]
  have h1 : ∑ T ∈ Finset.univ.filter (fun T : BTriple => (T.1 ∩ ({0, 1, 2} : Finset (Fin 5))).card = 2),
      mu T = 6 * ((2 : ℝ) / 15) := by
    trans ∑ _T ∈ Finset.univ.filter (fun T : BTriple => (T.1 ∩ ({0, 1, 2} : Finset (Fin 5))).card = 2),
      ((2 : ℝ) / 15)
    · refine Finset.sum_congr rfl fun T hT => ?_
      simp [mu, (Finset.mem_filter.mp hT).2]
    · simp only [Finset.sum_const, nsmul_eq_mul]; rw [hcount.1]; norm_num
  have h2 : ∑ T ∈ Finset.univ.filter (fun T : BTriple => ¬ (T.1 ∩ ({0, 1, 2} : Finset (Fin 5))).card = 2),
      mu T = 3 * ((1 : ℝ) / 15) := by
    trans ∑ _T ∈ Finset.univ.filter (fun T : BTriple => ¬ (T.1 ∩ ({0, 1, 2} : Finset (Fin 5))).card = 2),
      ((1 : ℝ) / 15)
    · refine Finset.sum_congr rfl fun T hT => ?_
      simp [mu, (Finset.mem_filter.mp hT).2]
    · simp only [Finset.sum_const, nsmul_eq_mul]; rw [hcount.2]; norm_num
  rw [h1, h2]; norm_num

lemma sum_mu_mem (s : Fin 5) :
    ∑ T : BTriple, (if s ∈ T.1 then mu T else 0) = 3 / 5 := by
  have hcounts : ∀ s' : Fin 5,
      (Finset.univ.filter fun T : BTriple =>
        s' ∈ T.1 ∧ (T.1 ∩ ({0, 1, 2} : Finset (Fin 5))).card = 2).card * 2 +
      (Finset.univ.filter fun T : BTriple =>
        s' ∈ T.1 ∧ (T.1 ∩ ({0, 1, 2} : Finset (Fin 5))).card ≠ 2).card = 9 := by
    decide
  let A := Finset.univ.filter fun T : BTriple =>
    s ∈ T.1 ∧ (T.1 ∩ ({0, 1, 2} : Finset (Fin 5))).card = 2
  let C := Finset.univ.filter fun T : BTriple =>
    s ∈ T.1 ∧ (T.1 ∩ ({0, 1, 2} : Finset (Fin 5))).card ≠ 2
  have hsum : ∑ T : BTriple, (if s ∈ T.1 then mu T else 0) =
      (∑ _T ∈ A, ((2 : ℝ) / 15)) + (∑ _T ∈ C, ((1 : ℝ) / 15)) := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun T : BTriple => (T.1 ∩ ({0, 1, 2} : Finset (Fin 5))).card = 2)]
    congr 1
    · refine Finset.sum_congr (by ext T; simp [A]) fun T hT => ?_
      simp [mu, (Finset.mem_filter.mp hT).2]
    · refine Finset.sum_congr (by ext T; simp [C]) fun T hT => ?_
      simp [mu, (Finset.mem_filter.mp hT).2]
  rw [hsum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hc : (A.card : ℝ) * 2 + (C.card : ℝ) = 9 := by
    exact_mod_cast hcounts s
  linarith

/-!
## Target Incidence Combinatorics (for Lemma 4 and Lemma 5)
-/

/-- The 10 target types: the 9 triples of `B` (`some T`) and the modulus target `P(θ)` (`none`). -/
abbrev Target := Option BTriple

/-- Whether a coarse node `f` is positive in target `u`. -/
def targetPos (f : CoarseNode) (u : Target) : Bool :=
  match f, u with
  | CoarseNode.left s, some T => decide (s ∈ T.1)
  | CoarseNode.left _, none => true
  | CoarseNode.right (RightNode.triple T'), some T => decide (T' = T)
  | CoarseNode.right (RightNode.triple _), none => false
  | CoarseNode.right RightNode.p1, none => true
  | CoarseNode.right RightNode.p2, none => true
  | CoarseNode.right RightNode.p1, some _ => false
  | CoarseNode.right RightNode.p2, some _ => false

/-- For every coarse node `f`, there exist a target where `f` vanishes and a target where `f` is positive. -/
lemma exists_target_zero_and_pos :
    ∀ f : CoarseNode, (∃ u : Target, targetPos f u = false) ∧ (∃ u : Target, targetPos f u = true) := by
  decide

/-- Explicit singleton-intersection pairs `(T_i, T'_j)` in `B` with `T_i ∩ T'_j = {k}` for each `k ∈ Fin 5`. -/
def singletonPair : Fin 5 → BTriple × BTriple
  | ⟨0, _⟩ => (⟨{0, 1, 3}, by decide⟩, ⟨{0, 2, 4}, by decide⟩)
  | ⟨1, _⟩ => (⟨{0, 1, 3}, by decide⟩, ⟨{1, 2, 4}, by decide⟩)
  | ⟨2, _⟩ => (⟨{0, 2, 3}, by decide⟩, ⟨{1, 2, 4}, by decide⟩)
  | ⟨3, _⟩ => (⟨{0, 1, 3}, by decide⟩, ⟨{2, 3, 4}, by decide⟩)
  | ⟨4, _⟩ => (⟨{0, 1, 4}, by decide⟩, ⟨{2, 3, 4}, by decide⟩)

lemma singletonPair_inter (k : Fin 5) :
    (singletonPair k).1.1 ∩ (singletonPair k).2.1 = {k} := by
  fin_cases k <;> decide

/-- **Lemma 4 Combinatorial Core (`r_min = 3`):**
If `S₁, S₂ ⊆ CoarseNode` are nonempty support sets such that every `T ∈ B` is covered by at least
one of `S₁, S₂` (i.e. all nodes in `S_a` are `targetPos _ (some T) = true`), then BOTH `S₁` and `S₂`
are subsets of `{left 3, left 4}`! -/
lemma two_supports_cover_B_subset_34
    (S₁ S₂ : Finset CoarseNode) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hcov : ∀ T : BTriple,
      (∀ f ∈ S₁, targetPos f (some T) = true) ∨ (∀ f ∈ S₂, targetPos f (some T) = true)) :
    (∀ f ∈ S₁, f = CoarseNode.left 3 ∨ f = CoarseNode.left 4) ∧
    (∀ f ∈ S₂, f = CoarseNode.left 3 ∨ f = CoarseNode.left 4) := by
  -- First, any node outside `{left s}` is forbidden on ≥ 8 triples of `B`, while any single
  -- nonempty support is forbidden on ≥ 3 triples of `B`.
  have hsingle_miss : ∀ f : CoarseNode,
      3 ≤ (Finset.univ.filter fun T : BTriple => targetPos f (some T) = false).card := by
    decide
  have hmiss_pair : ∀ f₁ f₂ : CoarseNode,
      (∀ T : BTriple, targetPos f₁ (some T) = true ∨ targetPos f₂ (some T) = true) →
      (f₁ = CoarseNode.left 3 ∨ f₁ = CoarseNode.left 4) ∧
      (f₂ = CoarseNode.left 3 ∨ f₂ = CoarseNode.left 4) := by
    decide
  constructor
  · intro f₁ hf₁
    rcases h₂ with ⟨f₂, hf₂⟩
    exact (hmiss_pair f₁ f₂ fun T => by
      rcases hcov T with h | h
      · exact Or.inl (h f₁ hf₁)
      · exact Or.inr (h f₂ hf₂)).1
  · intro f₂ hf₂
    rcases h₁ with ⟨f₁, hf₁⟩
    exact (hmiss_pair f₁ f₂ fun T => by
      rcases hcov T with h | h
      · exact Or.inl (h f₁ hf₁)
      · exact Or.inr (h f₂ hf₂)).2

/-- No single nonempty support covers all 9 triples of `B`. -/
lemma single_support_not_cover_B (S : Finset CoarseNode) (hS : S.Nonempty) :
    ∃ T : BTriple, ∃ f ∈ S, targetPos f (some T) = false := by
  rcases hS with ⟨f, hf⟩
  have hmiss : ∀ f' : CoarseNode, ∃ T : BTriple, targetPos f' (some T) = false := by decide
  rcases hmiss f with ⟨T, hT⟩
  exact ⟨T, f, hf, hT⟩

/-- **Lemma 5 Step 1 Combinatorial Core (Unique 5-Singleton Support):**
Given 5 nonempty supports `S : Fin 5 → Finset CoarseNode` such that:
1. For every `T : BTriple`, at least 3 of the 5 indices `k : Fin 5` satisfy
   `∀ f ∈ S k, targetPos f (some T) = true`, and
2. Not all 5 supports are contained in `{left 3, left 4, right p2}` (specifically, some `k` contains
   a node in `{left 0, left 1, left 2, right p1}`),
then there exists a bijection `π : Fin 5 ≃ Fin 5` such that `S k = {CoarseNode.left (π k)}` for all `k`! -/
lemma five_supports_unique_singletons
    (S : Fin 5 → Finset CoarseNode)
    (hne : ∀ k, (S k).Nonempty)
    (h3 : ∀ T : BTriple,
      3 ≤ (Finset.univ.filter fun k : Fin 5 => ∀ f ∈ S k, targetPos f (some T) = true).card)
    (hnot34 : ∃ k : Fin 5, ∃ f ∈ S k,
      f = CoarseNode.left 0 ∨ f = CoarseNode.left 1 ∨ f = CoarseNode.left 2 ∨
      f = CoarseNode.right RightNode.p1) :
    ∃ π : Fin 5 ≃ Fin 5, ∀ k : Fin 5, S k = {CoarseNode.left (π k)} := by
  -- Helper: number of triples of `B` forbidding a single node `f`
  let forbNode : CoarseNode → Finset BTriple :=
    fun f => Finset.univ.filter fun T : BTriple => targetPos f (some T) = false
  let forbSupp : Fin 5 → Finset BTriple :=
    fun k => Finset.univ.filter fun T : BTriple => ∃ f ∈ S k, targetPos f (some T) = false
  have hforb_sub : ∀ k, ∀ f ∈ S k, forbNode f ⊆ forbSupp k := by
    intro k f hf T hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ T, f, hf, (Finset.mem_filter.mp hT).2⟩
  -- Every `T` forbids at most 2 of the 5 indices `k`
  have hT_le2 : ∀ T : BTriple,
      (Finset.univ.filter fun k : Fin 5 => T ∈ forbSupp k).card ≤ 2 := by
    intro T
    have hcomp := h3 T
    have hpart :
        (Finset.univ.filter fun k : Fin 5 => ∀ f ∈ S k, targetPos f (some T) = true).card +
        (Finset.univ.filter fun k : Fin 5 => ¬ (∀ f ∈ S k, targetPos f (some T) = true)).card = 5 := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5))
        (fun k : Fin 5 => ∀ f ∈ S k, targetPos f (some T) = true) (fun _ => (1 : ℕ))
      simpa using h
    have hEq : (Finset.univ.filter fun k : Fin 5 => T ∈ forbSupp k) =
        Finset.univ.filter fun k : Fin 5 => ¬ (∀ f ∈ S k, targetPos f (some T) = true) := by
      ext k; simp [forbSupp]
    rw [hEq]
    omega
  -- Total forbidden incidences ≤ 9 * 2 = 18
  have hsum_le18 : ∑ k : Fin 5, (forbSupp k).card ≤ 18 := by
    have hdouble : ∑ k : Fin 5, (forbSupp k).card =
        ∑ T : BTriple, (Finset.univ.filter fun k : Fin 5 => T ∈ forbSupp k).card := by
      simp_rw [Finset.card_eq_sum_ones]
      calc
        ∑ k : Fin 5, ∑ _T ∈ forbSupp k, 1
            = ∑ k : Fin 5, ∑ T : BTriple, if T ∈ forbSupp k then 1 else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ T : BTriple, ∑ k : Fin 5, if T ∈ forbSupp k then 1 else 0 := Finset.sum_comm
        _ = ∑ T : BTriple, ∑ _k ∈ Finset.univ.filter (fun k : Fin 5 => T ∈ forbSupp k), 1 := by
              refine Finset.sum_congr rfl fun T _ => by simp
    rw [hdouble]
    calc
      ∑ T : BTriple, (Finset.univ.filter fun k : Fin 5 => T ∈ forbSupp k).card
          ≤ ∑ _T : BTriple, 2 := Finset.sum_le_sum fun T _ => hT_le2 T
      _ = 18 := by simp [card_B]
  -- Every node misses ≥ 3 triples of `B`
  have hnode_ge3 : ∀ f : CoarseNode, 3 ≤ (forbNode f).card := by decide
  have hsupp_ge3 : ∀ k : Fin 5, 3 ≤ (forbSupp k).card := by
    intro k; rcases hne k with ⟨f, hf⟩
    exact le_trans (hnode_ge3 f) (Finset.card_le_card (hforb_sub k f hf))
  -- Therefore EVERY `k` has `(forbSupp k).card ≤ 18 - 4 * 3 = 6`!
  have hsupp_le6 : ∀ k : Fin 5, (forbSupp k).card ≤ 6 := by
    intro k
    have hsplit : ∑ j : Fin 5, (forbSupp j).card =
        (forbSupp k).card + ∑ j ∈ Finset.univ.erase k, (forbSupp j).card := by
      rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    have hrest : 12 ≤ ∑ j ∈ Finset.univ.erase k, (forbSupp j).card := by
      calc
        12 = ∑ _j ∈ Finset.univ.erase k, 3 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
        _ ≤ ∑ j ∈ Finset.univ.erase k, (forbSupp j).card :=
          Finset.sum_le_sum fun j _ => hsupp_ge3 j
    omega
  -- Every right node misses ≥ 8 triples of `B`, impossible since `(forbSupp k).card ≤ 6`!
  have hright_ge8 : ∀ r : RightNode, 8 ≤ (forbNode (CoarseNode.right r)).card := by decide
  have hall_left : ∀ k : Fin 5, ∀ f ∈ S k, ∃ s : Fin 5, f = CoarseNode.left s := by
    intro k f hf
    cases f with
    | left s => exact ⟨s, rfl⟩
    | right r =>
      have h1 := hright_ge8 r
      have h2 := Finset.card_le_card (hforb_sub k _ hf)
      have h3' := hsupp_le6 k
      omega
  -- Now project each `S k` to a nonempty subset `L k ⊆ Fin 5`
  let L : Fin 5 → Finset (Fin 5) := fun k => Finset.univ.filter fun s => CoarseNode.left s ∈ S k
  have hL_iff : ∀ k s, s ∈ L k ↔ CoarseNode.left s ∈ S k := by intro k s; simp [L]
  have hS_eq : ∀ k, S k = (L k).image CoarseNode.left := by
    intro k; ext f; simp only [Finset.mem_image, hL_iff]
    constructor
    · intro hf; rcases hall_left k f hf with ⟨s, rfl⟩; exact ⟨s, hf, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact hs
  -- Check that for any two distinct `a ≠ b ∈ L k`, `forbSupp k` has card ≥ 6, forcing `= 6`,
  -- and forcing all other 4 supports to have card 3 (hence `{3}` or `{4}`)!
  have hpair_ge6 : ∀ a b : Fin 5, a ≠ b →
      6 ≤ (forbNode (CoarseNode.left a) ∪ forbNode (CoarseNode.left b)).card := by decide
  have h3_only_34 : ∀ s : Fin 5, (forbNode (CoarseNode.left s)).card = 3 → s = 3 ∨ s = 4 := by
    decide
  have hsingle_card : ∀ k : Fin 5, (L k).card = 1 := by
    intro k
    have hLne : (L k).Nonempty := by
      rcases hne k with ⟨f, hf⟩; rcases hall_left k f hf with ⟨s, rfl⟩
      exact ⟨s, (hL_iff k s).mpr hf⟩
    by_contra hne1
    have hge2 : 2 ≤ (L k).card := by
      have hpos := Finset.card_pos.mpr hLne; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (L k).card)
    have hsub_union : forbNode (CoarseNode.left a) ∪ forbNode (CoarseNode.left b) ⊆ forbSupp k :=
      Finset.union_subset (hforb_sub k _ ((hL_iff k a).mp ha)) (hforb_sub k _ ((hL_iff k b).mp hb))
    have hcard_k : (forbSupp k).card = 6 := by
      have h1 := hpair_ge6 a b hab
      have h2 := Finset.card_le_card hsub_union
      have h3' := hsupp_le6 k
      omega
    -- Every other `j ≠ k` must have `(forbSupp j).card = 3`!
    have hother_eq3 : ∀ j : Fin 5, j ≠ k → (forbSupp j).card = 3 := by
      intro j hjk
      have hsplit : ∑ i : Fin 5, (forbSupp i).card =
          (forbSupp k).card + (forbSupp j).card +
            ∑ i ∈ (Finset.univ.erase k).erase j, (forbSupp i).card := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
        have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
        rw [← Finset.sum_erase_add _ _ hjmem]
        ring
      have hrest : 9 ≤ ∑ i ∈ (Finset.univ.erase k).erase j, (forbSupp i).card := by
        calc
          9 = ∑ _i ∈ (Finset.univ.erase k).erase j, 3 := by
            have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
            simp [Finset.card_erase_of_mem hjmem, Finset.card_erase_of_mem (Finset.mem_univ k)]
          _ ≤ ∑ i ∈ (Finset.univ.erase k).erase j, (forbSupp i).card :=
            Finset.sum_le_sum fun i _ => hsupp_ge3 i
      have hj3 := hsupp_ge3 j
      omega
    -- Hence every `j ≠ k` has `L j ⊆ {3, 4}` (and in fact `L j = {3}` or `L j = {4}`!)
    have hother_34 : ∀ j : Fin 5, j ≠ k → ∃ s : Fin 5, (s = 3 ∨ s = 4) ∧ L j = {s} := by
      intro j hjk
      have hjne : (L j).Nonempty := by
        rcases hne j with ⟨f, hf⟩; rcases hall_left j f hf with ⟨s, rfl⟩
        exact ⟨s, (hL_iff j s).mpr hf⟩
      rcases hjne with ⟨s, hs⟩
      have hcard_s : (forbNode (CoarseNode.left s)).card = 3 := by
        have h1 := hnode_ge3 (CoarseNode.left s)
        have h2 := Finset.card_le_card (hforb_sub j _ ((hL_iff j s).mp hs))
        have h3' := hother_eq3 j hjk
        omega
      refine ⟨s, h3_only_34 s hcard_s, ?_⟩
      ext t; simp only [Finset.mem_singleton]
      constructor
      · intro ht; by_contra hts
        have h1 := hpair_ge6 t s hts
        have h2 := Finset.card_le_card (Finset.union_subset
          (hforb_sub j _ ((hL_iff j t).mp ht)) (hforb_sub j _ ((hL_iff j s).mp hs)))
        have h3' := hother_eq3 j hjk
        omega
      · rintro rfl; exact hs
    -- Split: either `L k ⊆ {3, 4}` (contradicting `hnot34`), or `L k` contains some `x ∈ {0, 1, 2}`
    by_cases hk34 : ∀ s ∈ L k, s = 3 ∨ s = 4
    · rcases hnot34 with ⟨j, f, hf, hf012⟩
      rcases hall_left j f hf with ⟨s, rfl⟩
      have hs012 : s = 0 ∨ s = 1 ∨ s = 2 := by
        rcases hf012 with h | h | h | h
        · exact Or.inl (CoarseNode.left.inj h)
        · exact Or.inr (Or.inl (CoarseNode.left.inj h))
        · exact Or.inr (Or.inr (CoarseNode.left.inj h))
        · cases h
      by_cases hjk : j = k
      · subst hjk
        have := hk34 s ((hL_iff j s).mpr hf)
        rcases hs012 with rfl | rfl | rfl <;> rcases this with h | h <;> cases h
      · obtain ⟨t, ht34, hLj⟩ := hother_34 j hjk
        have hsj : s ∈ L j := (hL_iff j s).mpr hf
        rw [hLj, Finset.mem_singleton] at hsj
        subst hsj
        rcases hs012 with rfl | rfl | rfl <;> rcases ht34 with h | h <;> cases h
    · push Not at hk34
      rcases hk34 with ⟨x, hxLk, hxne3, hxne4⟩
      -- By pigeonhole on the 4 indices `j ≠ k` mapping into `{3, 4}`, some `y ∈ {3, 4}` appears ≥ 2 times!
      let others := Finset.univ.erase k
      let c3 := others.filter fun j => L j = {3}
      let c4 := others.filter fun j => L j = {4}
      have hpart : others = c3 ∪ c4 := by
        ext j; simp only [c3, c4, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hj
          obtain ⟨s, hs34, hLj⟩ := hother_34 j (Finset.mem_erase.mp hj).1
          rcases hs34 with rfl | rfl
          · exact Or.inl ⟨hj, hLj⟩
          · exact Or.inr ⟨hj, hLj⟩
        · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      have h4sum : c3.card + c4.card ≥ 4 := by
        have h1 : others.card = 4 := by simp [others, Finset.card_erase_of_mem (Finset.mem_univ k)]
        have h2 := Finset.card_union_le c3 c4
        rw [← hpart, h1] at h2; omega
      -- Pick `y ∈ {3, 4}` with ≥ 2 indices in `others`, and a triple `T ∈ B` avoiding BOTH `x` and `y`!
      have hex_triple : ∀ x' y' : Fin 5, x' ≠ 3 → x' ≠ 4 → (y' = 3 ∨ y' = 4) →
          ∃ T : BTriple, x' ∉ T.1 ∧ y' ∉ T.1 := by decide
      have hcontra : ∀ (y : Fin 5), (y = 3 ∨ y = 4) →
          2 ≤ (others.filter fun j => L j = {y}).card → False := by
        intro y hy34 hge2y
        obtain ⟨T, hxT, hyT⟩ := hex_triple x y hxne3 hxne4 hy34
        obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < (others.filter fun j => L j = {y}).card)
        have hj₁_ne : j₁ ≠ k := (Finset.mem_erase.mp (Finset.mem_filter.mp hj₁).1).1
        have hj₂_ne : j₂ ≠ k := (Finset.mem_erase.mp (Finset.mem_filter.mp hj₂).1).1
        have hLj₁ : L j₁ = {y} := (Finset.mem_filter.mp hj₁).2
        have hLj₂ : L j₂ = {y} := (Finset.mem_filter.mp hj₂).2
        have hsub3 : ({k, j₁, j₂} : Finset (Fin 5)) ⊆ Finset.univ.filter fun j => T ∈ forbSupp j := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ T, ?_⟩⟩
          rcases hj with hj | hj | hj
          · rw [hj]; exact ⟨CoarseNode.left x, (hL_iff k x).mp hxLk, by simp [targetPos, hxT]⟩
          · rw [hj]; exact ⟨CoarseNode.left y, (hL_iff j₁ y).mp (by rw [hLj₁]; simp), by simp [targetPos, hyT]⟩
          · rw [hj]; exact ⟨CoarseNode.left y, (hL_iff j₂ y).mp (by rw [hLj₂]; simp), by simp [targetPos, hyT]⟩
        have hcard3 : ({k, j₁, j₂} : Finset (Fin 5)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hj12]
          simp [hj₁_ne.symm, hj₂_ne.symm]
        have hle2 := hT_le2 T
        have hle := Finset.card_le_card hsub3
        omega
      by_cases hc3 : 2 ≤ c3.card
      · exact hcontra 3 (Or.inl rfl) hc3
      · have hc4 : 2 ≤ c4.card := by omega
        exact hcontra 4 (Or.inr rfl) hc4
  -- Now every `L k` is a singleton `{f k}`!
  have hex_f : ∀ k : Fin 5, ∃ s : Fin 5, L k = {s} := fun k => Finset.card_eq_one.mp (hsingle_card k)
  choose f hf using hex_f
  -- Show `f : Fin 5 → Fin 5` is injective (hence a bijection!)
  have hcount_pair : ∀ a b : Fin 5, a ≠ b → ¬ (a = 3 ∧ b = 4) → ¬ (a = 4 ∧ b = 3) →
      (Finset.univ.filter fun k : Fin 5 => f k = a).card +
      (Finset.univ.filter fun k : Fin 5 => f k = b).card ≤ 2 := by
    intro a b hab h34 h43
    have hex_T : ∀ a' b' : Fin 5, a' ≠ b' → ¬ (a' = 3 ∧ b' = 4) → ¬ (a' = 4 ∧ b' = 3) →
        ∃ T : BTriple, a' ∉ T.1 ∧ b' ∉ T.1 := by decide
    obtain ⟨T, haT, hbT⟩ := hex_T a b hab h34 h43
    let Fa := Finset.univ.filter fun k : Fin 5 => f k = a
    let Fb := Finset.univ.filter fun k : Fin 5 => f k = b
    have hdisj : Disjoint Fa Fb := by
      rw [Finset.disjoint_left]
      intro k hka hkb
      have h1 := (Finset.mem_filter.mp hka).2
      have h2 := (Finset.mem_filter.mp hkb).2
      exact hab (h1.symm.trans h2)
    have hsub : Fa ∪ Fb ⊆ Finset.univ.filter fun k : Fin 5 => T ∈ forbSupp k := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ T, ?_⟩⟩
      rcases Finset.mem_union.mp hk with hka | hkb
      · have hfk := (Finset.mem_filter.mp hka).2
        exact ⟨CoarseNode.left a, (hL_iff k a).mp (by simp [hf k, hfk]), by simp [targetPos, haT]⟩
      · have hfk := (Finset.mem_filter.mp hkb).2
        exact ⟨CoarseNode.left b, (hL_iff k b).mp (by simp [hf k, hfk]), by simp [targetPos, hbT]⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    exact le_trans hle (hT_le2 T)
  let c : Fin 5 → ℕ := fun s => (Finset.univ.filter fun k : Fin 5 => f k = s).card
  have hsum5 : c 0 + c 1 + c 2 + c 3 + c 4 = 5 := by
    have h1 : ∑ s : Fin 5, c s = 5 := by
      simp only [c]
      rw [← Finset.card_biUnion]
      · have huniv : Finset.univ.biUnion (fun s : Fin 5 => Finset.univ.filter fun k : Fin 5 => f k = s) =
            Finset.univ := by
          ext k; simp
        rw [huniv]; simp
      · intro s₁ _ s₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro k h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    simpa [Fin.sum_univ_five] using h1
  have hc01 : c 0 + c 1 ≤ 2 := hcount_pair 0 1 (by decide) (by decide) (by decide)
  have hc02 : c 0 + c 2 ≤ 2 := hcount_pair 0 2 (by decide) (by decide) (by decide)
  have hc12 : c 1 + c 2 ≤ 2 := hcount_pair 1 2 (by decide) (by decide) (by decide)
  have hc03 : c 0 + c 3 ≤ 2 := hcount_pair 0 3 (by decide) (by decide) (by decide)
  have hc04 : c 0 + c 4 ≤ 2 := hcount_pair 0 4 (by decide) (by decide) (by decide)
  have hc13 : c 1 + c 3 ≤ 2 := hcount_pair 1 3 (by decide) (by decide) (by decide)
  have hc14 : c 1 + c 4 ≤ 2 := hcount_pair 1 4 (by decide) (by decide) (by decide)
  have hc23 : c 2 + c 3 ≤ 2 := hcount_pair 2 3 (by decide) (by decide) (by decide)
  have hc24 : c 2 + c 4 ≤ 2 := hcount_pair 2 4 (by decide) (by decide) (by decide)
  have h012_pos : 1 ≤ c 0 + c 1 + c 2 := by
    rcases hnot34 with ⟨k, node, hnode, h012⟩
    rcases hall_left k node hnode with ⟨s, rfl⟩
    have hfk : f k = s := by
      have : s ∈ L k := (hL_iff k s).mpr hnode
      rw [hf k, Finset.mem_singleton] at this; exact this.symm
    have hcs : 1 ≤ c s := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hfk⟩⟩
    rcases h012 with h | h | h | h
    · have : s = 0 := CoarseNode.left.inj h; subst this; omega
    · have : s = 1 := CoarseNode.left.inj h; subst this; omega
    · have : s = 2 := CoarseNode.left.inj h; subst this; omega
    · cases h
  have hall_one : c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 1 ∧ c 3 = 1 ∧ c 4 = 1 := by omega
  have hcs1 : ∀ s : Fin 5, c s = 1 := by
    intro s
    rcases hall_one with ⟨h0, h1, h2, h3, h4⟩
    fin_cases s
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hsurj : Function.Surjective f := by
    intro s
    have hpos : 0 < c s := by rw [hcs1 s]; omega
    rcases Finset.card_pos.mp hpos with ⟨k, hk⟩
    exact ⟨k, (Finset.mem_filter.mp hk).2⟩
  have hbij : Function.Bijective f := Finite.injective_iff_surjective.mpr hsurj |> fun hi => ⟨hi, hsurj⟩
  refine ⟨Equiv.ofBijective f hbij, fun k => ?_⟩
  rw [hS_eq k, hf k, Finset.image_singleton]
  rfl

end Liu2611

end
