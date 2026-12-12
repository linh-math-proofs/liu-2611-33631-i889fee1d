module

public import Defs
public import PolytopeTransfer
public import CoarseGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Liu2611

/-!
## Continuous-Modulus `Δ₄` Block `W(θ, Λ)`, Proposition 3, and Lemma 7
-/

/-- Number of copies per coarse edge: `N = 10`. -/
abbrev NCopies : ℕ := 10

/-- Row index of one block: a coarse node `f` together with a choice function `σ : I(f) → Fin 10`. -/
abbrev BlockRow : Type := (f : CoarseNode) × (IncidentEdge f → Fin NCopies)

/-- A lifted star index `(e, c)` (`32 * 10 = 320` stars per block). -/
abbrev Star : Type := CoarseEdge × Fin NCopies

lemma card_star : Fintype.card Star = 320 := by
  rw [Fintype.card_prod, card_coarseEdge, Fintype.card_fin]
  rfl

/-- Zero-one star vector `g_{e, c}` on `BlockRow`. -/
def starVec (st : Star) (r : BlockRow) : ℝ :=
  if h : st.1.incident r.1 then
    if r.2 ⟨st.1, h⟩ = st.2 then 1 else 0
  else 0

lemma starVec_nonneg (st : Star) (r : BlockRow) : 0 ≤ starVec st r := by
  unfold starVec; split_ifs <;> norm_num

lemma starVec_le_one (st : Star) (r : BlockRow) : starVec st r ≤ 1 := by
  unfold starVec; split_ifs <;> norm_num

/-- Summing all `N = 10` copies of a coarse edge `e` gives the lifted indicator of its two endpoints. -/
lemma sum_starVec_copies (e : CoarseEdge) (r : BlockRow) :
    ∑ c : Fin NCopies, starVec (e, c) r = if e.incident r.1 then 1 else 0 := by
  unfold starVec
  by_cases h : e.incident r.1
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_ite_eq Finset.univ (r.2 ⟨e, h⟩) (fun _ => (1 : ℝ))]
    simp
  · simp [h]

/-- Lifted indicator vector `b_s` of left node `s ∈ [5]`. -/
def leftInd (s : Fin 5) (r : BlockRow) : ℝ :=
  if r.1 = CoarseNode.left s then 1 else 0

lemma leftInd_nonneg (s : Fin 5) (r : BlockRow) : 0 ≤ leftInd s r := by
  unfold leftInd; split_ifs <;> norm_num

/-- Coarse target vector `v_u` for `u ∈ B ∪ {P(θ)}`. -/
def coarseTarget (θ : ℝ) : Target → CoarseNode → ℝ
  | some T, CoarseNode.left s => if s ∈ T.1 then 1 else 0
  | some T, CoarseNode.right (RightNode.triple T') => if T' = T then 2 else 0
  | some _, CoarseNode.right RightNode.p1 => 0
  | some _, CoarseNode.right RightNode.p2 => 0
  | none, CoarseNode.left _ => 1
  | none, CoarseNode.right (RightNode.triple _) => 0
  | none, CoarseNode.right RightNode.p1 => 3 - θ
  | none, CoarseNode.right RightNode.p2 => 1 + θ

/-- Lifted target vector `v_u` on `BlockRow`. -/
def targetVec (θ : ℝ) (u : Target) (r : BlockRow) : ℝ :=
  coarseTarget θ u r.1

lemma coarseTarget_nonneg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (u : Target) (f : CoarseNode) :
    0 ≤ coarseTarget θ u f := by
  cases u with
  | some T =>
    cases f with
    | left s => simp only [coarseTarget]; split_ifs <;> norm_num
    | right rn =>
      cases rn with
      | triple _ => simp only [coarseTarget]; split_ifs <;> norm_num
      | p1 => simp [coarseTarget]
      | p2 => simp [coarseTarget]
  | none =>
    cases f with
    | left s => simp [coarseTarget]
    | right rn => cases rn <;> simp only [coarseTarget] <;> linarith

lemma coarseTarget_pos_iff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (u : Target) (f : CoarseNode) :
    0 < coarseTarget θ u f ↔ targetPos f u = true := by
  cases u with
  | some T =>
    cases f with
    | left s =>
      simp only [coarseTarget, targetPos, decide_eq_true_eq]
      by_cases h : s ∈ T.1 <;> simp [h]
    | right rn =>
      cases rn with
      | triple T' =>
        simp only [coarseTarget, targetPos, decide_eq_true_eq]
        by_cases h : T' = T <;> simp [h]
      | p1 => simp [coarseTarget, targetPos]
      | p2 => simp [coarseTarget, targetPos]
  | none =>
    cases f with
    | left s => simp [coarseTarget, targetPos]
    | right rn =>
      cases rn with
      | triple T' => simp [coarseTarget, targetPos]
      | p1 => simp only [coarseTarget, targetPos, iff_true]; linarith
      | p2 => simp only [coarseTarget, targetPos, iff_true]; linarith

lemma coarseTarget_eq_zero_iff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (u : Target) (f : CoarseNode) :
    coarseTarget θ u f = 0 ↔ targetPos f u = false := by
  have hnn := coarseTarget_nonneg hθ0 hθ1 u f
  have hpos := coarseTarget_pos_iff hθ0 hθ1 u f
  constructor
  · intro h0
    cases htp : targetPos f u
    · rfl
    · have := hpos.mpr htp; linarith
  · intro hf
    by_contra hne
    have hgt : 0 < coarseTarget θ u f := lt_of_le_of_ne hnn (Ne.symm hne)
    have ht := hpos.mp hgt
    rw [hf] at ht; cases ht

lemma targetVec_nonneg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (u : Target) (r : BlockRow) :
    0 ≤ targetVec θ u r :=
  coarseTarget_nonneg hθ0 hθ1 u r.1

lemma targetVec_lt_three {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (u : Target) (r : BlockRow) :
    targetVec θ u r < 3 := by
  unfold targetVec
  cases u with
  | some T =>
    cases r.1 with
    | left s => simp only [coarseTarget]; split_ifs <;> norm_num
    | right rn =>
      cases rn with
      | triple _ => simp only [coarseTarget]; split_ifs <;> norm_num
      | p1 => simp [coarseTarget]
      | p2 => simp [coarseTarget]
  | none =>
    cases r.1 with
    | left s => simp only [coarseTarget]; norm_num
    | right rn => cases rn <;> simp only [coarseTarget] <;> linarith

/-- Column index of one block: `(u, none)` is `v_u`, `(u, some st)` is `v_u + Λ g_{st}`. -/
abbrev BlockCol : Type := Target × Option Star

lemma card_blockCol : Fintype.card BlockCol = 3210 := by
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_option, Fintype.card_coe,
    card_B, card_star]

/-- The block matrix `W(θ, Λ)`. -/
def blockMat (θ Λ : ℝ) (r : BlockRow) (col : BlockCol) : ℝ :=
  match col.2 with
  | none => targetVec θ col.1 r
  | some st => targetVec θ col.1 r + Λ * starVec st r

lemma blockMat_nonneg {θ Λ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hΛ : 0 ≤ Λ)
    (r : BlockRow) (col : BlockCol) : 0 ≤ blockMat θ Λ r col := by
  unfold blockMat
  cases col.2 with
  | none => exact targetVec_nonneg hθ0 hθ1 col.1 r
  | some st =>
      exact add_nonneg (targetVec_nonneg hθ0 hθ1 col.1 r)
        (mul_nonneg hΛ (starVec_nonneg st r))

/-- Parameters for the `n`-block construction (`n ≥ 1`). -/
noncomputable def thetaVal (n : ℕ) (i : Fin n) : ℝ :=
  ((i.1 : ℝ) + 1) / ((n : ℝ) + 1)

def HVal (n : ℕ) : ℕ := 323 * n

noncomputable def LambdaVal (n : ℕ) : ℝ :=
  (1000 * (HVal n : ℝ) ^ 2 * ((n : ℝ) + 1)) ^ 2

lemma thetaVal_pos {n : ℕ} (i : Fin n) : 0 < thetaVal n i := by
  unfold thetaVal; positivity

lemma thetaVal_lt_one {n : ℕ} (i : Fin n) : thetaVal n i < 1 := by
  unfold thetaVal
  have hi : (i.1 : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact (div_lt_one hden).mpr hi

lemma LambdaVal_pos {n : ℕ} (hn : 1 ≤ n) : 0 < LambdaVal n := by
  unfold LambdaVal HVal
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

/-- The `n`-block 1-product matrix `M_n = W(θ_1, Λ) ⊗₁ ... ⊗₁ W(θ_n, Λ)`. -/
noncomputable def MnMat (n : ℕ) : (Fin n × BlockRow) → (Fin n → BlockCol) → ℝ :=
  fun r cols => blockMat (thetaVal n r.1) (LambdaVal n) r.2 (cols r.1)

lemma MnMat_nonneg {n : ℕ} (hn : 1 ≤ n) (r : Fin n × BlockRow) (cols : Fin n → BlockCol) :
    0 ≤ MnMat n r cols :=
  blockMat_nonneg (thetaVal_pos r.1) (thetaVal_lt_one r.1) (le_of_lt (LambdaVal_pos hn)) r.2 (cols r.1)

/-!
## Proposition 3: Exact Representations and Upper Bounds
-/

/-- Proposition 3(1): representation of `v_T` for any probability vector `x ∈ Δ₄` supported in `T`. -/
lemma prop3_rep_T (θ : ℝ) (T : BTriple) (x : Fin 5 → ℝ)
    (hx_sum : ∑ s : Fin 5, x s = 1)
    (hx_supp : ∀ s : Fin 5, s ∉ T.1 → x s = 0) (r : BlockRow) :
    targetVec θ (some T) r =
      (∑ s : Fin 5, x s * leftInd s r) +
      ∑ st : Star,
        (if st.1.1.2 = RightNode.triple T then 1 - x st.1.1.1 else 0) * starVec st r := by
  have hstar_sum :
      ∑ st : Star, (if st.1.1.2 = RightNode.triple T then 1 - x st.1.1.1 else 0) * starVec st r =
      ∑ e : CoarseEdge,
        (if e.1.2 = RightNode.triple T then 1 - x e.1.1 else 0) * (if e.incident r.1 then 1 else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← sum_starVec_copies e r, Finset.mul_sum]
  rw [hstar_sum]
  have hsumT : ∑ s ∈ T.1, x s = 1 := by
    rw [← hx_sum]
    apply Finset.sum_subset (Finset.subset_univ T.1)
    intro s _ hs; exact hx_supp s hs
  cases hf : r.1 with
  | left s₀ =>
    have hL : ∑ s : Fin 5, x s * leftInd s r = x s₀ := by
      simp [leftInd, hf]
    rw [hL]
    unfold targetVec
    simp only [hf, coarseTarget]
    by_cases hs₀ : s₀ ∈ T.1
    · simp only [hs₀, ↓reduceIte]
      let e₀ : CoarseEdge := ⟨(s₀, RightNode.triple T), hs₀⟩
      have hsingle : ∀ e : CoarseEdge,
          (if e.1.2 = RightNode.triple T then 1 - x e.1.1 else 0) *
            (if e.incident (CoarseNode.left s₀) then 1 else 0) =
          if e = e₀ then 1 - x s₀ else 0 := by
        intro e
        by_cases he : e = e₀
        · subst he; simp [e₀, CoarseEdge.incident]
        · have hnot : ¬ (e.1.2 = RightNode.triple T ∧ e.1.1 = s₀) := by
            rintro ⟨h2, h1⟩
            exact he (Subtype.ext (Prod.ext h1 h2))
          simp only [CoarseEdge.incident, he, ↓reduceIte]
          by_cases h1 : e.1.2 = RightNode.triple T <;> by_cases h2 : e.1.1 = s₀
          · exact (hnot ⟨h1, h2⟩).elim
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
      simp_rw [hsingle]
      simp
    · simp only [hs₀, ↓reduceIte, hx_supp s₀ hs₀, zero_add]
      symm
      apply Finset.sum_eq_zero
      intro e _
      by_cases h2 : e.1.2 = RightNode.triple T
      · by_cases h1 : e.1.1 = s₀
        · exfalso; apply hs₀; have := e.2; rw [h1, h2] at this; exact this
        · simp [CoarseEdge.incident, h1]
      · simp [h2]
  | right rn =>
    have hL : ∑ s : Fin 5, x s * leftInd s r = 0 := by
      simp [leftInd, hf]
    rw [hL, zero_add]
    unfold targetVec
    simp only [hf, coarseTarget]
    cases rn with
    | triple T' =>
      by_cases hT : T' = T
      · subst hT
        simp only [↓reduceIte]
        have hsumE :
            ∑ e : CoarseEdge,
              (if e.1.2 = RightNode.triple T' then 1 - x e.1.1 else 0) *
              (if e.incident (CoarseNode.right (RightNode.triple T')) then 1 else 0) =
            ∑ s ∈ T'.1, (1 - x s) := by
          have hrew : ∀ e : CoarseEdge,
              (if e.1.2 = RightNode.triple T' then 1 - x e.1.1 else 0) *
              (if e.incident (CoarseNode.right (RightNode.triple T')) then 1 else 0) =
              if e.1.2 = RightNode.triple T' then 1 - x e.1.1 else 0 := by
            intro e; simp only [CoarseEdge.incident]; split_ifs <;> ring
          simp_rw [hrew]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun e _ => e.1.1) ?_ ?_ ?_ ?_
          · intro e he
            have hinc : e.1.2 = RightNode.triple T' := (Finset.mem_filter.mp he).2
            have := e.2; rw [hinc] at this; exact this
          · intro e₁ he₁ e₂ he₂ heq
            have h1 : e₁.1.2 = RightNode.triple T' := (Finset.mem_filter.mp he₁).2
            have h2 : e₂.1.2 = RightNode.triple T' := (Finset.mem_filter.mp he₂).2
            exact Subtype.ext (Prod.ext heq (h1.trans h2.symm))
          · intro s hs
            exact ⟨⟨(s, RightNode.triple T'), hs⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          · intro e _
            rfl
        rw [hsumE, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, B_card_three T', hsumT]
        norm_num
      · simp only [hT, ↓reduceIte]
        symm; apply Finset.sum_eq_zero; intro e _
        by_cases h1 : e.1.2 = RightNode.triple T
        · have h2 : ¬ e.incident (CoarseNode.right (RightNode.triple T')) := by
            simp [CoarseEdge.incident, h1, Ne.symm hT]
          simp [h2]
        · simp [h1]
    | p1 =>
      symm; apply Finset.sum_eq_zero; intro e _
      by_cases h1 : e.1.2 = RightNode.triple T
      · simp [CoarseEdge.incident, h1]
      · simp [h1]
    | p2 =>
      symm; apply Finset.sum_eq_zero; intro e _
      by_cases h1 : e.1.2 = RightNode.triple T
      · simp [CoarseEdge.incident, h1]
      · simp [h1]

/-- Proposition 3(2): representation of `v_{P(θ)}` for any `x ∈ Δ₄` with `x 0 + x 1 + x 2 = θ`. -/
lemma prop3_rep_P (θ : ℝ) (x : Fin 5 → ℝ)
    (hx_sum : ∑ s : Fin 5, x s = 1)
    (hx_theta : x 0 + x 1 + x 2 = θ) (r : BlockRow) :
    targetVec θ none r =
      (∑ s : Fin 5, x s * leftInd s r) +
      ∑ st : Star,
        (if st.1.1.2 = RightNode.p1 ∨ st.1.1.2 = RightNode.p2 then 1 - x st.1.1.1 else 0) *
          starVec st r := by
  have hstar_sum :
      ∑ st : Star,
        (if st.1.1.2 = RightNode.p1 ∨ st.1.1.2 = RightNode.p2 then 1 - x st.1.1.1 else 0) *
          starVec st r =
      ∑ e : CoarseEdge,
        (if e.1.2 = RightNode.p1 ∨ e.1.2 = RightNode.p2 then 1 - x e.1.1 else 0) *
          (if e.incident r.1 then 1 else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← sum_starVec_copies e r, Finset.mul_sum]
  rw [hstar_sum]
  have hx34 : x 3 + x 4 = 1 - θ := by
    rw [Fin.sum_univ_five] at hx_sum; linarith
  cases hf : r.1 with
  | left s₀ =>
    have hL : ∑ s : Fin 5, x s * leftInd s r = x s₀ := by simp [leftInd, hf]
    rw [hL]
    unfold targetVec; simp only [hf, coarseTarget]
    -- Each `s₀ : Fin 5` belongs to a unique `R₀ ∈ {p1, p2}`!
    let R₀ : RightNode := if s₀ ∈ ({0, 1, 2} : Finset (Fin 5)) then RightNode.p1 else RightNode.p2
    have hs₀R₀ : s₀ ∈ R₀.elems := by
      fin_cases s₀ <;> decide
    let e₀ : CoarseEdge := ⟨(s₀, R₀), hs₀R₀⟩
    have hsingle : ∀ e : CoarseEdge,
        (if e.1.2 = RightNode.p1 ∨ e.1.2 = RightNode.p2 then 1 - x e.1.1 else 0) *
          (if e.incident (CoarseNode.left s₀) then 1 else 0) =
        if e = e₀ then 1 - x s₀ else 0 := by
      intro e
      by_cases he : e = e₀
      · subst he
        have hR : R₀ = RightNode.p1 ∨ R₀ = RightNode.p2 := by
          dsimp [R₀]; split_ifs <;> simp
        simp [e₀, CoarseEdge.incident, hR]
      · simp only [he, ↓reduceIte, CoarseEdge.incident]
        by_cases h1 : e.1.1 = s₀
        · by_cases h2 : e.1.2 = RightNode.p1 ∨ e.1.2 = RightNode.p2
          · exfalso; apply he
            have hR_eq : e.1.2 = R₀ := by
              have hmem := e.2; rw [h1] at hmem
              rcases h2 with h2 | h2 <;> rw [h2] at hmem
              · simp only [RightNode.elems] at hmem
                simp [R₀, h2, hmem]
              · simp only [RightNode.elems] at hmem
                have hnot : s₀ ∉ ({0, 1, 2} : Finset (Fin 5)) := by
                  revert hmem; fin_cases s₀ <;> decide
                simp [R₀, h2, hnot]
            exact Subtype.ext (Prod.ext h1 hR_eq)
          · simp [h2]
        · simp [h1]
    simp_rw [hsingle]
    simp
  | right rn =>
    have hL : ∑ s : Fin 5, x s * leftInd s r = 0 := by simp [leftInd, hf]
    rw [hL, zero_add]
    unfold targetVec; simp only [hf, coarseTarget]
    cases rn with
    | triple T' =>
      symm; apply Finset.sum_eq_zero; intro e _
      by_cases h1 : e.1.2 = RightNode.p1 ∨ e.1.2 = RightNode.p2
      · rcases h1 with h1 | h1 <;> simp [CoarseEdge.incident, h1]
      · simp [h1]
    | p1 =>
      have hsumE :
          ∑ e : CoarseEdge,
            (if e.1.2 = RightNode.p1 ∨ e.1.2 = RightNode.p2 then 1 - x e.1.1 else 0) *
            (if e.incident (CoarseNode.right RightNode.p1) then 1 else 0) =
          ∑ s ∈ ({0, 1, 2} : Finset (Fin 5)), (1 - x s) := by
        have hrew : ∀ e : CoarseEdge,
            (if e.1.2 = RightNode.p1 ∨ e.1.2 = RightNode.p2 then 1 - x e.1.1 else 0) *
            (if e.incident (CoarseNode.right RightNode.p1) then 1 else 0) =
            if e.1.2 = RightNode.p1 then 1 - x e.1.1 else 0 := by
          intro e; simp only [CoarseEdge.incident]
          by_cases h : e.1.2 = RightNode.p1 <;> simp [h]
        simp_rw [hrew]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun e _ => e.1.1) ?_ ?_ ?_ ?_
        · intro e he
          have hinc : e.1.2 = RightNode.p1 := (Finset.mem_filter.mp he).2
          have := e.2; rw [hinc] at this; exact this
        · intro e₁ he₁ e₂ he₂ heq
          have h1 : e₁.1.2 = RightNode.p1 := (Finset.mem_filter.mp he₁).2
          have h2 : e₂.1.2 = RightNode.p1 := (Finset.mem_filter.mp he₂).2
          exact Subtype.ext (Prod.ext heq (h1.trans h2.symm))
        · intro s hs
          exact ⟨⟨(s, RightNode.p1), hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro e _; rfl
      rw [hsumE]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.reduceEq, or_self, not_false_eq_true]
      linarith
    | p2 =>
      have hsumE :
          ∑ e : CoarseEdge,
            (if e.1.2 = RightNode.p1 ∨ e.1.2 = RightNode.p2 then 1 - x e.1.1 else 0) *
            (if e.incident (CoarseNode.right RightNode.p2) then 1 else 0) =
          ∑ s ∈ ({3, 4} : Finset (Fin 5)), (1 - x s) := by
        have hrew : ∀ e : CoarseEdge,
            (if e.1.2 = RightNode.p1 ∨ e.1.2 = RightNode.p2 then 1 - x e.1.1 else 0) *
            (if e.incident (CoarseNode.right RightNode.p2) then 1 else 0) =
            if e.1.2 = RightNode.p2 then 1 - x e.1.1 else 0 := by
          intro e; simp only [CoarseEdge.incident]
          by_cases h : e.1.2 = RightNode.p2 <;> simp [h]
        simp_rw [hrew]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun e _ => e.1.1) ?_ ?_ ?_ ?_
        · intro e he
          have hinc : e.1.2 = RightNode.p2 := (Finset.mem_filter.mp he).2
          have := e.2; rw [hinc] at this; exact this
        · intro e₁ he₁ e₂ he₂ heq
          have h1 : e₁.1.2 = RightNode.p2 := (Finset.mem_filter.mp he₁).2
          have h2 : e₂.1.2 = RightNode.p2 := (Finset.mem_filter.mp he₂).2
          exact Subtype.ext (Prod.ext heq (h1.trans h2.symm))
        · intro s hs
          exact ⟨⟨(s, RightNode.p2), hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro e _; rfl
      rw [hsumE]
      simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, Fin.reduceEq,
        not_false_eq_true]
      linarith

/-- **Proposition 3 (Single-Copy Upper Bound):** `rank_+(M_n) ≤ 323 * n`. -/
lemma prop3_single_upper {n : ℕ} (hn : 1 ≤ n) :
    HasNonnegFactorization (MnMat n) (323 * n) := by
  -- Use index type `Fin n × (Star ⊕ Fin 3)` of cardinality `n * (320 + 3) = 323 * n`
  let Idx := Fin n × (Star ⊕ Fin 3)
  have hcard : Fintype.card Idx = 323 * n := by
    rw [Fintype.card_prod, Fintype.card_sum, card_star, Fintype.card_fin, Fintype.card_fin]
    ring
  let eqv' : Fin (323 * n) ≃ Idx := (finCongr hcard).symm.trans (Fintype.equivFin Idx).symm
  let gen : Idx → (Fin n × BlockRow) → ℝ := fun ⟨i, kind⟩ ⟨j, r⟩ =>
    if j = i then
      match kind with
      | Sum.inl st => starVec st r
      | Sum.inr ⟨0, _⟩ => leftInd 3 r
      | Sum.inr ⟨1, _⟩ => leftInd 4 r
      | Sum.inr ⟨2, _⟩ => thetaVal n i * leftInd 0 r + (1 - thetaVal n i) * leftInd 3 r
    else 0
  let wt : (Fin n → BlockCol) → Idx → ℝ := fun cols ⟨i, kind⟩ =>
    let col := cols i
    let shift : Star → ℝ := fun st => if col.2 = some st then LambdaVal n else 0
    match col.1 with
    | some T =>
      let use3 : Bool := decide ((3 : Fin 5) ∈ T.1)
      let sPick : Fin 5 := if use3 then 3 else 4
      match kind with
      | Sum.inl st =>
        (if st.1.1.2 = RightNode.triple T then (if st.1.1.1 = sPick then 0 else 1) else 0) + shift st
      | Sum.inr ⟨0, _⟩ => if use3 then 1 else 0
      | Sum.inr ⟨1, _⟩ => if use3 then 0 else 1
      | Sum.inr ⟨2, _⟩ => 0
    | none =>
      let θ := thetaVal n i
      let x : Fin 5 → ℝ := fun s => if s = 0 then θ else if s = 3 then 1 - θ else 0
      match kind with
      | Sum.inl st =>
        (if st.1.1.2 = RightNode.p1 ∨ st.1.1.2 = RightNode.p2 then 1 - x st.1.1.1 else 0) + shift st
      | Sum.inr ⟨0, _⟩ => 0
      | Sum.inr ⟨1, _⟩ => 0
      | Sum.inr ⟨2, _⟩ => 1
  refine ⟨fun k row => gen (eqv' k) row, fun cols k => wt cols (eqv' k), ?_, ?_, ?_⟩
  · intro k ⟨j, r⟩
    rcases heqv : eqv' k with ⟨i, kind⟩
    dsimp only [gen]
    rw [heqv]
    dsimp only
    split_ifs
    · rcases kind with st | t
      · exact starVec_nonneg st r
      · fin_cases t
        · exact leftInd_nonneg 3 r
        · exact leftInd_nonneg 4 r
        · exact add_nonneg (mul_nonneg (le_of_lt (thetaVal_pos i)) (leftInd_nonneg 0 r))
            (mul_nonneg (by linarith [thetaVal_lt_one i]) (leftInd_nonneg 3 r))
    · exact le_rfl
  · intro cols k
    rcases heqv : eqv' k with ⟨i, kind⟩
    dsimp only [wt]
    rw [heqv]
    dsimp only
    have hΛ := le_of_lt (LambdaVal_pos hn)
    cases hcol : (cols i).1 with
    | some T =>
      rcases kind with st | t
      · dsimp only; apply add_nonneg <;> split_ifs <;> linarith
      · fin_cases t <;> simp <;> try split_ifs <;> norm_num
    | none =>
      rcases kind with st | t
      · dsimp only
        have hθ0 := thetaVal_pos i
        have hθ1 := thetaVal_lt_one i
        apply add_nonneg
        · split_ifs <;> linarith
        · split_ifs <;> linarith
      · fin_cases t <;> dsimp only <;> norm_num
  · intro cols ⟨j, r⟩
    -- Reindex sum from `Fin (323 * n)` to `Idx`
    rw [Equiv.sum_comp eqv' (fun idx => wt cols idx * gen idx (j, r))]
    rw [Fintype.sum_prod_type]
    have hother : ∀ i : Fin n, i ≠ j →
        ∑ kind : Star ⊕ Fin 3, wt cols (i, kind) * gen (i, kind) (j, r) = 0 := by
      intro i hij
      apply Finset.sum_eq_zero; intro kind _
      simp [gen, hij.symm]
    rw [Finset.sum_eq_single j (fun i _ hij => hother i hij) (fun h => (h (Finset.mem_univ j)).elim)]
    rw [Fintype.sum_sum_type]
    -- Now expand `MnMat n (j, r) cols = blockMat (thetaVal n j) (LambdaVal n) r (cols j)`
    unfold MnMat blockMat
    -- Split the `Star` sum into base part + shift part
    have hshift_sum :
        ∑ st : Star, (if (cols j).2 = some st then LambdaVal n else 0) * starVec st r =
        match (cols j).2 with | none => 0 | some st => LambdaVal n * starVec st r := by
      cases h2 : (cols j).2 with
      | none => simp
      | some st₀ => simp [Finset.sum_ite_eq']
    cases h1 : (cols j).1 with
    | some T =>
      let use3 : Bool := decide ((3 : Fin 5) ∈ T.1)
      let sPick : Fin 5 := if use3 then 3 else 4
      have hsPick_mem : sPick ∈ T.1 := by
        dsimp [sPick, use3]
        by_cases h3 : (3 : Fin 5) ∈ T.1
        · simp [h3]
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
          rcases B_meets_34 T with ⟨b, hbT, hb34⟩
          rcases hb34 with rfl | rfl
          · exact (h3 hbT).elim
          · exact hbT
      let x : Fin 5 → ℝ := fun s => if s = sPick then 1 else 0
      have hx_sum : ∑ s : Fin 5, x s = 1 := by simp [x]
      have hx_supp : ∀ s : Fin 5, s ∉ T.1 → x s = 0 := by
        intro s hs; simp only [x]; split_ifs with h
        · subst h; exact (hs hsPick_mem).elim
        · rfl
      have hrepT := prop3_rep_T (thetaVal n j) T x hx_sum hx_supp r
      have hleft_eq :
          ∑ t : Fin 3, wt cols (j, Sum.inr t) * gen (j, Sum.inr t) (j, r) =
          ∑ s : Fin 5, x s * leftInd s r := by
        rw [Fin.sum_univ_three]
        simp only [wt, gen, h1, ↓reduceIte, zero_mul, add_zero, x, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ]
        by_cases h3 : (3 : Fin 5) ∈ T.1 <;> simp [sPick, use3, h3]
      have hstar_eq :
          ∑ st : Star, wt cols (j, Sum.inl st) * gen (j, Sum.inl st) (j, r) =
          (∑ st : Star, (if st.1.1.2 = RightNode.triple T then 1 - x st.1.1.1 else 0) * starVec st r) +
          (match (cols j).2 with | none => 0 | some st => LambdaVal n * starVec st r) := by
        rw [← hshift_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun st _ => ?_
        simp only [wt, gen, h1, ↓reduceIte, add_mul]
        congr 1
        dsimp [x, sPick, use3]
        split_ifs <;> ring
      rw [hstar_eq, hleft_eq]
      cases (cols j).2 <;> linarith
    | none =>
      let θ := thetaVal n j
      let x : Fin 5 → ℝ := fun s => if s = 0 then θ else if s = 3 then 1 - θ else 0
      have hx_sum : ∑ s : Fin 5, x s = 1 := by
        rw [Fin.sum_univ_five]; simp [x]
      have hx_theta : x 0 + x 1 + x 2 = θ := by simp [x]
      have hrepP := prop3_rep_P θ x hx_sum hx_theta r
      have hleft_eq :
          ∑ t : Fin 3, wt cols (j, Sum.inr t) * gen (j, Sum.inr t) (j, r) =
          ∑ s : Fin 5, x s * leftInd s r := by
        rw [Fin.sum_univ_three, Fin.sum_univ_five]
        simp [wt, gen, h1, x, θ]
      have hstar_eq :
          ∑ st : Star, wt cols (j, Sum.inl st) * gen (j, Sum.inl st) (j, r) =
          (∑ st : Star,
            (if st.1.1.2 = RightNode.p1 ∨ st.1.1.2 = RightNode.p2 then 1 - x st.1.1.1 else 0) *
              starVec st r) +
          (match (cols j).2 with | none => 0 | some st => LambdaVal n * starVec st r) := by
        rw [← hshift_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun st _ => ?_
        simp [wt, gen, h1, add_mul, x, θ]
      rw [hstar_eq, hleft_eq]
      cases (cols j).2 <;> linarith

/-- **Proposition 3 (Square Upper Bound):** `rank_+(M_n ⊗₁ M_n) ≤ 645 * n`. -/
lemma prop3_square_upper {n : ℕ} (hn : 1 ≤ n) :
    HasNonnegFactorization (oneProd (MnMat n) (MnMat n)) (645 * n) := by
  -- Use index type `Fin n × ((Star ⊕ Star) ⊕ Fin 5)` of cardinality `n * (640 + 5) = 645 * n`
  let Idx := Fin n × ((Star ⊕ Star) ⊕ Fin 5)
  have hcard : Fintype.card Idx = 645 * n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_sum, card_star, Fintype.card_fin,
      Fintype.card_fin]
    ring
  let eqv : Fin (645 * n) ≃ Idx := (finCongr hcard).symm.trans (Fintype.equivFin Idx).symm
  let gen : Idx → ((Fin n × BlockRow) ⊕ (Fin n × BlockRow)) → ℝ := fun ⟨i, kind⟩ row =>
    match kind, row with
    | Sum.inl (Sum.inl st), Sum.inl ⟨j, r⟩ => if j = i then starVec st r else 0
    | Sum.inl (Sum.inl _), Sum.inr _ => 0
    | Sum.inl (Sum.inr _), Sum.inl _ => 0
    | Sum.inl (Sum.inr st), Sum.inr ⟨j, r⟩ => if j = i then starVec st r else 0
    | Sum.inr s, Sum.inl ⟨j, r⟩ => if j = i then leftInd s r else 0
    | Sum.inr s, Sum.inr ⟨j, r⟩ => if j = i then leftInd s r else 0
  -- Choose common probability vector `x ∈ Δ₄` for any pair of targets `(u₁, u₂)` at modulus `θ`
  let pairX : ℝ → Target → Target → Fin 5 → ℝ := fun θ u₁ u₂ =>
    match u₁, u₂ with
    | some T₁, some T₂ =>
      let s₀ := Classical.choose (B_inter_nonempty T₁ T₂)
      fun s => if s = s₀ then 1 else 0
    | some T, none =>
      let a := Classical.choose (B_meets_012 T)
      let b := Classical.choose (B_meets_34 T)
      fun s => if s = a then θ else if s = b then 1 - θ else 0
    | none, some T =>
      let a := Classical.choose (B_meets_012 T)
      let b := Classical.choose (B_meets_34 T)
      fun s => if s = a then θ else if s = b then 1 - θ else 0
    | none, none =>
      fun s => if s = 0 then θ else if s = 3 then 1 - θ else 0
  have hpairX_props : ∀ (θ : ℝ) (_ : 0 < θ) (_ : θ < 1) (u₁ u₂ : Target),
      let x := pairX θ u₁ u₂
      (∀ s, 0 ≤ x s ∧ x s ≤ 1) ∧
      (∑ s : Fin 5, x s = 1) ∧
      (∀ T, u₁ = some T → ∀ s, s ∉ T.1 → x s = 0) ∧
      (u₁ = none → x 0 + x 1 + x 2 = θ) ∧
      (∀ T, u₂ = some T → ∀ s, s ∉ T.1 → x s = 0) ∧
      (u₂ = none → x 0 + x 1 + x 2 = θ) := by
    intro θ hθ0 hθ1 u₁ u₂
    cases u₁ with
    | some T₁ =>
      cases u₂ with
      | some T₂ =>
        let s₀ := Classical.choose (B_inter_nonempty T₁ T₂)
        have hs₀ : s₀ ∈ T₁.1 ∩ T₂.1 := Classical.choose_spec (B_inter_nonempty T₁ T₂)
        have hs1 : s₀ ∈ T₁.1 := (Finset.mem_inter.mp hs₀).1
        have hs2 : s₀ ∈ T₂.1 := (Finset.mem_inter.mp hs₀).2
        refine ⟨fun s => by dsimp [pairX]; split_ifs <;> norm_num,
          by simp [pairX],
          (fun T hT s hs => by
            cases hT; dsimp [pairX]; split_ifs with h
            · subst h; exact (hs hs1).elim
            · rfl),
          (fun h => by cases h),
          (fun T hT s hs => by
            cases hT; dsimp [pairX]; split_ifs with h
            · subst h; exact (hs hs2).elim
            · rfl),
          (fun h => by cases h)⟩
      | none =>
        let a := Classical.choose (B_meets_012 T₁)
        have ha := Classical.choose_spec (B_meets_012 T₁)
        let b := Classical.choose (B_meets_34 T₁)
        have hb := Classical.choose_spec (B_meets_34 T₁)
        refine ⟨fun s => by dsimp [pairX]; split_ifs <;> constructor <;> linarith,
          ?_,
          (fun T hT s hs => by
            cases hT; dsimp [pairX]; split_ifs with h1 h2
            · subst h1; exact (hs ha.1).elim
            · subst h2; exact (hs hb.1).elim
            · rfl),
          (fun h => by cases h),
          (fun _ h => by cases h),
          (fun _ => ?_)⟩
        · dsimp [pairX]
          rw [Fin.sum_univ_five]
          rcases ha.2 with h1 | h1 | h1 <;> rcases hb.2 with h2 | h2 <;>
            simp [h1, h2]
        · dsimp [pairX]
          rcases ha.2 with h1 | h1 | h1 <;> rcases hb.2 with h2 | h2 <;>
            simp [h1, h2]
    | none =>
      cases u₂ with
      | some T₂ =>
        let a := Classical.choose (B_meets_012 T₂)
        have ha := Classical.choose_spec (B_meets_012 T₂)
        let b := Classical.choose (B_meets_34 T₂)
        have hb := Classical.choose_spec (B_meets_34 T₂)
        refine ⟨fun s => by dsimp [pairX]; split_ifs <;> constructor <;> linarith,
          ?_,
          (fun _ h => by cases h),
          (fun _ => ?_),
          (fun T hT s hs => by
            cases hT; dsimp [pairX]; split_ifs with h1 h2
            · subst h1; exact (hs ha.1).elim
            · subst h2; exact (hs hb.1).elim
            · rfl),
          (fun h => by cases h)⟩
        · dsimp [pairX]
          rw [Fin.sum_univ_five]
          rcases ha.2 with h1 | h1 | h1 <;> rcases hb.2 with h2 | h2 <;>
            simp [h1, h2]
        · dsimp [pairX]
          rcases ha.2 with h1 | h1 | h1 <;> rcases hb.2 with h2 | h2 <;>
            simp [h1, h2]
      | none =>
        refine ⟨fun s => by dsimp [pairX]; split_ifs <;> constructor <;> linarith,
          (by rw [Fin.sum_univ_five]; simp [pairX]),
          (fun _ h => by cases h),
          (by intro _; simp [pairX]),
          (fun _ h => by cases h),
          (by intro _; simp [pairX])⟩
  let starCoeff : Target → (Fin 5 → ℝ) → Option Star → Star → ℝ := fun u x sh st =>
    (match u with
     | some T => if st.1.1.2 = RightNode.triple T then 1 - x st.1.1.1 else 0
     | none => if st.1.1.2 = RightNode.p1 ∨ st.1.1.2 = RightNode.p2 then 1 - x st.1.1.1 else 0) +
    (if sh = some st then LambdaVal n else 0)
  let wt : ((Fin n → BlockCol) × (Fin n → BlockCol)) → Idx → ℝ := fun ⟨c₁, c₂⟩ ⟨i, kind⟩ =>
    let x := pairX (thetaVal n i) (c₁ i).1 (c₂ i).1
    match kind with
    | Sum.inl (Sum.inl st) => starCoeff (c₁ i).1 x (c₁ i).2 st
    | Sum.inl (Sum.inr st) => starCoeff (c₂ i).1 x (c₂ i).2 st
    | Sum.inr s => x s
  refine ⟨fun k row => gen (eqv k) row, fun cols k => wt cols (eqv k), ?_, ?_, ?_⟩
  · intro k row
    rcases heqv : eqv k with ⟨i, kind⟩
    dsimp only
    rw [heqv]
    rcases kind with (st | st) | s <;> rcases row with ⟨j, r⟩ | ⟨j, r⟩ <;> dsimp only [gen]
    all_goals try split_ifs
    all_goals first | exact le_rfl | exact starVec_nonneg _ _ | exact leftInd_nonneg _ _
  · intro ⟨c₁, c₂⟩ k
    rcases heqv : eqv k with ⟨i, (st | st) | s⟩ <;>
      (dsimp only [wt]; rw [heqv]; dsimp only)
    · have hp := hpairX_props (thetaVal n i) (thetaVal_pos i) (thetaVal_lt_one i) (c₁ i).1 (c₂ i).1
      have hΛ := le_of_lt (LambdaVal_pos hn)
      have hx1 : pairX (thetaVal n i) (c₁ i).1 (c₂ i).1 st.1.1.1 ≤ 1 := (hp.1 st.1.1.1).2
      dsimp only [starCoeff]
      cases h1 : (c₁ i).1 <;> (rw [h1] at hx1; dsimp only; apply add_nonneg <;> split_ifs <;> linarith)
    · have hp := hpairX_props (thetaVal n i) (thetaVal_pos i) (thetaVal_lt_one i) (c₁ i).1 (c₂ i).1
      have hΛ := le_of_lt (LambdaVal_pos hn)
      have hx1 : pairX (thetaVal n i) (c₁ i).1 (c₂ i).1 st.1.1.1 ≤ 1 := (hp.1 st.1.1.1).2
      dsimp only [starCoeff]
      cases h2 : (c₂ i).1 <;> (rw [h2] at hx1; dsimp only; apply add_nonneg <;> split_ifs <;> linarith)
    · have hp := hpairX_props (thetaVal n i) (thetaVal_pos i) (thetaVal_lt_one i) (c₁ i).1 (c₂ i).1
      exact (hp.1 s).1
  · intro ⟨c₁, c₂⟩ row
    rw [Equiv.sum_comp eqv (fun idx => wt (c₁, c₂) idx * gen idx row)]
    rw [Fintype.sum_prod_type]
    rcases row with ⟨j, r⟩ | ⟨j, r⟩
    · have hother : ∀ i : Fin n, i ≠ j →
          ∑ kind : (Star ⊕ Star) ⊕ Fin 5, wt (c₁, c₂) (i, kind) * gen (i, kind) (Sum.inl (j, r)) = 0 := by
        intro i hij
        apply Finset.sum_eq_zero; rintro ((st | st) | s) _ <;> simp [gen, hij.symm]
      rw [Finset.sum_eq_single j (fun i _ hij => hother i hij) (fun h => (h (Finset.mem_univ j)).elim)]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hright0 : ∑ st : Star, wt (c₁, c₂) (j, Sum.inl (Sum.inr st)) *
          gen (j, Sum.inl (Sum.inr st)) (Sum.inl (j, r)) = 0 := by simp [gen]
      rw [hright0, add_zero]
      have hp := hpairX_props (thetaVal n j) (thetaVal_pos j) (thetaVal_lt_one j) (c₁ j).1 (c₂ j).1
      let x := pairX (thetaVal n j) (c₁ j).1 (c₂ j).1
      have hshift_sum :
          ∑ st : Star, (if (c₁ j).2 = some st then LambdaVal n else 0) * starVec st r =
          match (c₁ j).2 with | none => 0 | some st => LambdaVal n * starVec st r := by
        cases h2 : (c₁ j).2 with
        | none => simp
        | some st₀ => simp [Finset.sum_ite_eq']
      simp only [oneProd, MnMat, blockMat, wt, gen, starCoeff, ↓reduceIte, add_mul]
      rw [Finset.sum_add_distrib, hshift_sum]
      cases h1 : (c₁ j).1 with
      | some T =>
        have hrep := prop3_rep_T (thetaVal n j) T x hp.2.1 (hp.2.2.1 T h1) r
        simp only [x, h1] at hrep
        cases (c₁ j).2 <;> linarith
      | none =>
        have hrep := prop3_rep_P (thetaVal n j) x hp.2.1 (hp.2.2.2.1 h1) r
        simp only [x, h1] at hrep
        cases (c₁ j).2 <;> linarith
    · have hother : ∀ i : Fin n, i ≠ j →
          ∑ kind : (Star ⊕ Star) ⊕ Fin 5, wt (c₁, c₂) (i, kind) * gen (i, kind) (Sum.inr (j, r)) = 0 := by
        intro i hij
        apply Finset.sum_eq_zero; rintro ((st | st) | s) _ <;> simp [gen, hij.symm]
      rw [Finset.sum_eq_single j (fun i _ hij => hother i hij) (fun h => (h (Finset.mem_univ j)).elim)]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hleft0 : ∑ st : Star, wt (c₁, c₂) (j, Sum.inl (Sum.inl st)) *
          gen (j, Sum.inl (Sum.inl st)) (Sum.inr (j, r)) = 0 := by simp [gen]
      rw [hleft0, zero_add]
      have hp := hpairX_props (thetaVal n j) (thetaVal_pos j) (thetaVal_lt_one j) (c₁ j).1 (c₂ j).1
      let x := pairX (thetaVal n j) (c₁ j).1 (c₂ j).1
      have hshift_sum :
          ∑ st : Star, (if (c₂ j).2 = some st then LambdaVal n else 0) * starVec st r =
          match (c₂ j).2 with | none => 0 | some st => LambdaVal n * starVec st r := by
        cases h2 : (c₂ j).2 with
        | none => simp
        | some st₀ => simp [Finset.sum_ite_eq']
      simp only [oneProd, MnMat, blockMat, wt, gen, starCoeff, ↓reduceIte, add_mul]
      rw [Finset.sum_add_distrib, hshift_sum]
      cases h2 : (c₂ j).1 with
      | some T =>
        have hrep := prop3_rep_T (thetaVal n j) T x hp.2.1 (hp.2.2.2.2.1 T h2) r
        simp only [x, h2] at hrep
        cases (c₂ j).2 <;> linarith
      | none =>
        have hrep := prop3_rep_P (thetaVal n j) x hp.2.1 (hp.2.2.2.2.2 h2) r
        simp only [x, h2] at hrep
        cases (c₂ j).2 <;> linarith

/-!
## Lemma 7: Coordinate Facets of `C(θ, Λ)`
-/

/-- **Lemma 7:** For any `θ ∈ (0, 1)` and `Λ > 0`, let `V` be the finite set of columns of
`W(θ, Λ)` (reindexed to `Fin m`), `x₀ = v_{T₀}`, and `L = span(stars)`. Then:
1. `x₀ ∈ V`,
2. `∀ v ∈ V, v - x₀ ∈ L`,
3. `L = span(V - x₀)`,
4. Every coordinate `F : Fin m` is a facet functional of `(V, x₀, L)`. -/
lemma lemma7_block_coord_facets {θ Λ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hΛ : 0 < Λ) :
    let m := Fintype.card BlockRow
    let eR : BlockRow ≃ Fin m := Fintype.equivFin BlockRow
    let colVec : BlockCol → (Fin m → ℝ) := fun col F => blockMat θ Λ (eR.symm F) col
    let V : Finset (Fin m → ℝ) := Finset.univ.image colVec
    let x₀ : Fin m → ℝ := colVec (some T0, none)
    let starF : Star → (Fin m → ℝ) := fun st F => starVec st (eR.symm F)
    let L : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range starF)
    x₀ ∈ V ∧
    (∀ v ∈ V, v - x₀ ∈ L) ∧
    (∀ w ∈ L, w ∈ Submodule.span ℝ { u : Fin m → ℝ | ∃ v ∈ V, u = v - x₀ }) ∧
    (∀ F : Fin m, IsFacetFunctional V x₀ L (LinearMap.proj F) (x₀ F)) := by
  classical
  intro m eR colVec V x₀ starF L
  -- Helper: any lifted coarse vector `f ↦ y f` with `y ∈ im(E)` lies in `L`!
  have hlift_in_L : ∀ y : CoarseNode → ℝ,
      (∑ s : Fin 5, y (CoarseNode.left s) = ∑ r : RightNode, y (CoarseNode.right r)) →
      (fun F : Fin m => y (eR.symm F).1) ∈ L := by
    intro y hbal
    obtain ⟨c, hc⟩ := exists_coarse_preimage y hbal
    have hEq : (fun F : Fin m => y (eR.symm F).1) =
        ∑ st : Star, c st.1 • starF st := by
      ext F
      rw [← hc (eR.symm F).1]
      simp only [coarseEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, starF]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hrew : (if e.incident (eR.symm F).1 then c e else 0) =
          c e * (if e.incident (eR.symm F).1 then 1 else 0) := by split_ifs <;> ring
      rw [hrew, ← sum_starVec_copies e (eR.symm F), Finset.mul_sum]
    rw [hEq]
    exact L.sum_mem fun st _ => L.smul_mem _ (Submodule.subset_span ⟨st, rfl⟩)
  -- Helper: every target `u` has left sum minus right sum = 1
  have hbal_target : ∀ u : Target,
      (∑ s : Fin 5, coarseTarget θ u (CoarseNode.left s)) -
      (∑ rn : RightNode, coarseTarget θ u (CoarseNode.right rn)) = 1 := by
    intro u
    cases u with
    | some T =>
      have hL : ∑ s : Fin 5, coarseTarget θ (some T) (CoarseNode.left s) = 3 := by
        simp only [coarseTarget, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact_mod_cast B_card_three T
      have hR : ∑ rn : RightNode, coarseTarget θ (some T) (CoarseNode.right rn) = 2 := by
        have hsum : ∑ rn : RightNode, coarseTarget θ (some T) (CoarseNode.right rn) =
            ∑ T' : BTriple, (if T' = T then (2 : ℝ) else 0) := by
          let eqvR : RightNode ≃ BTriple ⊕ Bool :=
            { toFun := fun rn => match rn with
                | RightNode.triple T' => Sum.inl T'
                | RightNode.p1 => Sum.inr false
                | RightNode.p2 => Sum.inr true
              invFun := fun x => match x with
                | Sum.inl T' => RightNode.triple T'
                | Sum.inr false => RightNode.p1
                | Sum.inr true => RightNode.p2
              left_inv := fun rn => by cases rn <;> rfl
              right_inv := fun x => by rcases x with T' | b; rfl; cases b <;> rfl }
          rw [← Equiv.sum_comp eqvR.symm]
          rw [Fintype.sum_sum_type, Fintype.sum_bool]
          simp [eqvR, coarseTarget]
        rw [hsum]; simp
      linarith
    | none =>
      have hL : ∑ s : Fin 5, coarseTarget θ none (CoarseNode.left s) = 5 := by
        simp [coarseTarget]
      have hR : ∑ rn : RightNode, coarseTarget θ none (CoarseNode.right rn) = 4 := by
        let eqvR : RightNode ≃ BTriple ⊕ Bool :=
          { toFun := fun rn => match rn with
              | RightNode.triple T' => Sum.inl T'
              | RightNode.p1 => Sum.inr false
              | RightNode.p2 => Sum.inr true
            invFun := fun x => match x with
              | Sum.inl T' => RightNode.triple T'
              | Sum.inr false => RightNode.p1
              | Sum.inr true => RightNode.p2
            left_inv := fun rn => by cases rn <;> rfl
            right_inv := fun x => by rcases x with T' | b; rfl; cases b <;> rfl }
        rw [← Equiv.sum_comp eqvR.symm]
        rw [Fintype.sum_sum_type, Fintype.sum_bool]
        simp [eqvR, coarseTarget]; ring
      linarith
  -- 1. `x₀ ∈ V`
  have hx₀V : x₀ ∈ V := Finset.mem_image.mpr ⟨(some T0, none), Finset.mem_univ _, rfl⟩
  -- 2. `∀ v ∈ V, v - x₀ ∈ L`
  have hV_in : ∀ v ∈ V, v - x₀ ∈ L := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨u, opt⟩, _, rfl⟩
    have hdiff_target : colVec (u, none) - x₀ ∈ L := by
      have hEq : colVec (u, none) - x₀ =
          fun F : Fin m =>
            (coarseTarget θ u (eR.symm F).1 - coarseTarget θ (some T0) (eR.symm F).1) := by
        ext F; simp [colVec, x₀, blockMat, targetVec]
      rw [hEq]
      apply hlift_in_L (fun f => coarseTarget θ u f - coarseTarget θ (some T0) f)
      simp only [Finset.sum_sub_distrib]
      linarith [hbal_target u, hbal_target (some T0)]
    cases opt with
    | none => exact hdiff_target
    | some st =>
      have hEq : colVec (u, some st) - x₀ = (colVec (u, none) - x₀) + Λ • starF st := by
        ext F; simp [colVec, blockMat, starF]; ring
      rw [hEq]
      exact L.add_mem hdiff_target (L.smul_mem Λ (Submodule.subset_span ⟨st, rfl⟩))
  -- 3. `∀ w ∈ L, w ∈ span (V - x₀)`
  have hV_span : ∀ w ∈ L, w ∈ Submodule.span ℝ { u : Fin m → ℝ | ∃ v ∈ V, u = v - x₀ } := by
    intro w hw
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun r a _ ha => Submodule.smul_mem _ r ha) hw
    rintro _ ⟨st, rfl⟩
    have hEq : starF st = Λ⁻¹ • (colVec (some T0, some st) - x₀) := by
      ext F
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, colVec, x₀, blockMat, starF]
      have hne : Λ ≠ 0 := ne_of_gt hΛ
      field_simp [hne]; ring
    rw [hEq]
    exact Submodule.smul_mem _ Λ⁻¹ (Submodule.subset_span
      ⟨colVec (some T0, some st), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, rfl⟩)
  -- 4. Every coordinate `F : Fin m` is a facet functional of `(V, x₀, L)`!
  have hcoord : ∀ F : Fin m, IsFacetFunctional V x₀ L (LinearMap.proj F) (x₀ F) := by
    intro F
    let rF : BlockRow := eR.symm F
    let fF : CoarseNode := rF.1
    let σF : IncidentEdge fF → Fin NCopies := rF.2
    have hproj_eval : ∀ v : Fin m → ℝ, (LinearMap.proj F : (Fin m → ℝ) →ₗ[ℝ] ℝ) (v - x₀) + x₀ F = v F := by
      intro v; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      rw [hproj_eval]
      rcases Finset.mem_image.mp hv with ⟨col, _, rfl⟩
      exact blockMat_nonneg hθ0 hθ1 (le_of_lt hΛ) rF col
    · obtain ⟨_, ⟨u_pos, hu_pos⟩⟩ := exists_target_zero_and_pos fF
      refine ⟨colVec (u_pos, none), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [hproj_eval]
      simpa [colVec, blockMat, targetVec, rF, fF] using (coarseTarget_pos_iff hθ0 hθ1 u_pos fF).mpr hu_pos
    · obtain ⟨⟨u_zero, hu_zero⟩, _⟩ := exists_target_zero_and_pos fF
      refine ⟨colVec (u_zero, none), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [hproj_eval]
      simpa [colVec, blockMat, targetVec, rF, fF] using (coarseTarget_eq_zero_iff hθ0 hθ1 u_zero fF).mpr hu_zero
    · -- Show `∀ w ∈ L, w F = 0 → w ∈ span { v - p₀ | v ∈ V ∧ v F = 0 }`!
      intro p₀ hp₀V hp₀0 w hwL hwF0
      rw [hproj_eval] at hp₀0
      -- First, pick a target `u_zero` vanishing at `rF`, so `q₀ = colVec (u_zero, none)` has `q₀ F = 0`.
      -- Notice every star `st` vanishing at `rF` satisfies `starF st = Λ⁻¹ • ((colVec (u_zero, some st) - p₀) - (q₀ - p₀))`!
      obtain ⟨⟨u_zero, hu_zero⟩, _⟩ := exists_target_zero_and_pos fF
      let q₀ := colVec (u_zero, none)
      have hq₀V : q₀ ∈ V := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      have hq₀F : q₀ F = 0 := by
        simpa [q₀, colVec, blockMat, targetVec, rF, fF] using
          (coarseTarget_eq_zero_iff hθ0 hθ1 u_zero fF).mpr hu_zero
      let U : Submodule ℝ (Fin m → ℝ) :=
        Submodule.span ℝ { u : Fin m → ℝ | ∃ v ∈ V, (LinearMap.proj F : (Fin m → ℝ) →ₗ[ℝ] ℝ) (v - x₀) + x₀ F = 0 ∧ u = v - p₀ }
      have hstar_in_U : ∀ st : Star, starF st F = 0 → starF st ∈ U := by
        intro st hst0
        let q₁ := colVec (u_zero, some st)
        have hq₁V : q₁ ∈ V := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        have hq₁F : q₁ F = 0 := by
          have h1 : targetVec θ u_zero (eR.symm F) = 0 := hq₀F
          have h2 : starVec st (eR.symm F) = 0 := hst0
          change targetVec θ u_zero (eR.symm F) + Λ * starVec st (eR.symm F) = 0
          rw [h1, h2]; ring
        have hEq : starF st = Λ⁻¹ • ((q₁ - p₀) - (q₀ - p₀)) := by
          ext G
          simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, q₁, q₀, colVec, blockMat, starF]
          have hne : Λ ≠ 0 := ne_of_gt hΛ
          field_simp [hne]; ring
        rw [hEq]
        refine U.smul_mem Λ⁻¹ (U.sub_mem ?_ ?_)
        · exact Submodule.subset_span ⟨q₁, hq₁V, by rwa [hproj_eval], rfl⟩
        · exact Submodule.subset_span ⟨q₀, hq₀V, by rwa [hproj_eval], rfl⟩
      -- Write `w = ∑ st : Star, y st • starF st` (since `w ∈ L = span (range starF)`)
      have hw_rep : ∃ y : Star → ℝ, w = ∑ st : Star, y st • starF st := by
        refine Submodule.span_induction ?_ ⟨0, by simp⟩
          (fun a b _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩ => ⟨ya + yb, by
            rw [hya, hyb, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun st _ => by simp [add_smul]⟩)
          (fun r a _ ⟨ya, hya⟩ => ⟨r • ya, by
            rw [hya, Finset.smul_sum]
            refine Finset.sum_congr rfl fun st _ => by simp [mul_smul]⟩) hwL
        rintro _ ⟨st, rfl⟩
        exact ⟨fun st' => if st' = st then 1 else 0, by simp [Finset.sum_ite_eq']⟩
      rcases hw_rep with ⟨y, rfl⟩
      -- Pick a reference incident edge `e₀ : IncidentEdge fF` (exists since `deg ≥ 2`)
      have hdeg2 : 2 ≤ Fintype.card (IncidentEdge fF) := deg_ge_two fF
      have hne_inc : Nonempty (IncidentEdge fF) := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨e₀⟩ := hne_inc
      -- For each `e : IncidentEdge fF` with `e ≠ e₀`, get `z e ∈ ker(E)` with `z e e = 1`, `z e e₀ = -1`
      have hker_ex : ∀ e : IncidentEdge fF, e ≠ e₀ →
          ∃ z : CoarseEdge → ℝ,
            (∀ v : CoarseNode, coarseEval z v = 0) ∧
            z e.1 = 1 ∧ z e₀.1 = -1 ∧
            (∀ e' : IncidentEdge fF, e' ≠ e → e' ≠ e₀ → z e'.1 = 0) :=
        fun e he => exists_coarse_cycle_kernel fF e e₀ he
      -- Build the lifted kernel vector `y_ker : Star → ℝ`
      let zOf : IncidentEdge fF → CoarseEdge → ℝ := fun e =>
        if h : e = e₀ then 0 else Classical.choose (hker_ex e h)
      have hz_sum0 : ∀ (e : IncidentEdge fF), ∑ st : Star, zOf e st.1 • starF st = 0 := by
        intro e
        by_cases he : e = e₀
        · simp [zOf, he]
        · ext G
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, starF]
          rw [Fintype.sum_prod_type]
          have hstep : ∑ ce : CoarseEdge, ∑ c : Fin NCopies, zOf e ce * starVec (ce, c) (eR.symm G) =
              coarseEval (zOf e) (eR.symm G).1 := by
            unfold coarseEval
            refine Finset.sum_congr rfl fun ce _ => ?_
            have hrew : (if ce.incident (eR.symm G).1 then zOf e ce else 0) =
                zOf e ce * (if ce.incident (eR.symm G).1 then 1 else 0) := by split_ifs <;> ring
            rw [hrew, ← sum_starVec_copies ce (eR.symm G), Finset.mul_sum]
          rw [hstep]
          have hspec := Classical.choose_spec (hker_ex e he)
          simpa [zOf, he] using hspec.1 (eR.symm G).1
      -- Subtract `∑ e : IncidentEdge fF, y (e.1, σF e) • zOf e` from `y`!
      let y' : Star → ℝ := fun st =>
        y st - ∑ e : IncidentEdge fF, y (e.1, σF e) * zOf e st.1
      have hsum_eq : ∑ st : Star, y st • starF st = ∑ st : Star, y' st • starF st := by
        have hsub : ∑ st : Star, y' st • starF st =
            (∑ st : Star, y st • starF st) -
            ∑ e : IncidentEdge fF, y (e.1, σF e) • (∑ st : Star, zOf e st.1 • starF st) := by
          ext G
          simp only [y', Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        rw [hsub]
        simp [hz_sum0]
      -- Compute `w F = ∑ e : IncidentEdge fF, y (e.1, σF e) = 0`
      have hsum_F0 : ∑ e : IncidentEdge fF, y (e.1, σF e) = 0 := by
        have h1 : (∑ st : Star, y st • starF st) F = 0 := hwF0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, starF] at h1
        rw [← h1]
        -- Reindex the nonzero terms of `starVec st rF`
        have hterm : ∀ st : Star, y st * starVec st (eR.symm F) =
            if h : st.1.incident fF then (if σF ⟨st.1, h⟩ = st.2 then y st else 0) else 0 := by
          intro st; unfold starVec; dsimp [fF, σF, rF]; split_ifs <;> ring
        simp_rw [hterm]
        rw [Fintype.sum_prod_type]
        calc
          ∑ e : IncidentEdge fF, y (e.1, σF e)
              = ∑ ce : CoarseEdge, if h : ce.incident fF then y (ce, σF ⟨ce, h⟩) else 0 := by
                symm
                rw [Finset.sum_dite]
                simp only [Finset.sum_const_zero, add_zero]
                refine Finset.sum_bij (fun x _ => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun x₁ _ x₂ _ h => Subtype.ext (congrArg (fun a : IncidentEdge fF => a.1) h))
                  (fun e _ => ⟨⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩,
                    Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)
          _ = ∑ ce : CoarseEdge, ∑ c : Fin NCopies,
                if h : ce.incident fF then (if σF ⟨ce, h⟩ = c then y (ce, c) else 0) else 0 := by
                refine Finset.sum_congr rfl fun ce _ => ?_
                by_cases h : ce.incident fF <;> simp [h]
      -- Check that `y' st = 0` whenever `starF st F ≠ 0`!
      have hy'_zero_on_pos : ∀ st : Star, starF st F ≠ 0 → y' st = 0 := by
        intro st hpos
        have hinc : st.1.incident fF := by
          by_contra hnot
          apply hpos
          simp [starF, starVec, rF, fF, hnot]
        let e_st : IncidentEdge fF := ⟨st.1, hinc⟩
        have hc_eq : σF e_st = st.2 := by
          by_contra hne
          apply hpos
          simp [starF, starVec, rF, fF, σF, e_st, hinc, hne]
        have hst_eq : st = (e_st.1, σF e_st) := Prod.ext rfl hc_eq.symm
        by_cases he : e_st = e₀
        · -- `e_st = e₀`: every `e ≠ e₀` has `zOf e e₀.1 = -1`!
          have hz_eval : ∀ e : IncidentEdge fF, zOf e st.1 = if e = e₀ then 0 else -1 := by
            intro e
            by_cases h0 : e = e₀
            · simp [zOf, h0]
            · have hspec := Classical.choose_spec (hker_ex e h0)
              have hst1 : st.1 = e₀.1 := congrArg Subtype.val he
              simp only [zOf, h0, ↓reduceDIte, ↓reduceIte, hst1]
              exact hspec.2.2.1
          simp only [y', hz_eval]
          have hsum_neg : ∑ e : IncidentEdge fF, y (e.1, σF e) * (if e = e₀ then (0 : ℝ) else -1) =
              -(∑ e : IncidentEdge fF, y (e.1, σF e)) + y (e₀.1, σF e₀) := by
            have h1 : ∀ e : IncidentEdge fF,
                y (e.1, σF e) * (if e = e₀ then (0 : ℝ) else -1) =
                -y (e.1, σF e) + (if e = e₀ then y (e₀.1, σF e₀) else 0) := by
              intro e; by_cases h0 : e = e₀
              · subst h0; simp
              · simp [h0]
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq']
            simp
          rw [hsum_neg, hsum_F0, neg_zero, zero_add, hst_eq, he]
          ring
        · -- `e_st ≠ e₀`: ONLY `e = e_st` has `zOf e e_st.1 = 1`; all other `e` have `zOf e e_st.1 = 0`!
          have hz_eval : ∀ e : IncidentEdge fF, zOf e st.1 = if e = e_st then 1 else 0 := by
            intro e
            by_cases h0 : e = e₀
            · subst h0
              simp [zOf, Ne.symm he]
            · have hspec := Classical.choose_spec (hker_ex e h0)
              by_cases h1 : e = e_st
              · subst h1
                simp only [zOf, h0, ↓reduceDIte, ↓reduceIte]
                exact hspec.2.1
              · have hne_e : e_st ≠ e := Ne.symm h1
                simp only [zOf, h0, ↓reduceDIte, h1, ↓reduceIte]
                exact hspec.2.2.2 e_st hne_e he
          dsimp only [y']
          simp_rw [hz_eval]
          simp [hst_eq]
      -- Conclude `∑ st, y st • starF st = ∑ st, y' st • starF st ∈ U`!
      rw [hsum_eq]
      refine U.sum_mem fun st _ => ?_
      by_cases hst0 : starF st F = 0
      · exact U.smul_mem _ (hstar_in_U st hst0)
      · rw [hy'_zero_on_pos st hst0, zero_smul]
        exact U.zero_mem
  exact ⟨hx₀V, hV_in, hV_span, hcoord⟩

end Liu2611

end
