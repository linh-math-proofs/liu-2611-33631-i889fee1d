module

public import Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Liu2611

/-!
## 1. Nonnegative Rank and the Splitting Lemma
-/

/-- A matrix `M : R → C → ℝ` has a nonnegative factorization of size `r` if there exist `r`
nonnegative generator vectors `g : Fin r → R → ℝ` and nonnegative weights `lam : C → Fin r → ℝ`
representing every column of `M`. -/
def HasNonnegFactorization {R C : Type*} (M : R → C → ℝ) (r : ℕ) : Prop :=
  ∃ (g : Fin r → R → ℝ) (lam : C → Fin r → ℝ),
    (∀ k row, 0 ≤ g k row) ∧
    (∀ col k, 0 ≤ lam col k) ∧
    (∀ col row, M row col = ∑ k : Fin r, lam col k * g k row)

/-- Nonnegative rank `rank_+(M)`. -/
noncomputable def nonnegRank {R C : Type*} (M : R → C → ℝ) : ℕ :=
  sInf { r : ℕ | HasNonnegFactorization M r }

/-- The 1-product `M ⊗₁ N` of two matrices `M : R₁ → C₁ → ℝ` and `N : R₂ → C₂ → ℝ`. -/
def oneProd {R₁ C₁ R₂ C₂ : Type*} (M : R₁ → C₁ → ℝ) (N : R₂ → C₂ → ℝ) :
    (R₁ ⊕ R₂) → (C₁ × C₂) → ℝ
  | Sum.inl r₁, (c₁, _) => M r₁ c₁
  | Sum.inr r₂, (_, c₂) => N r₂ c₂

lemma hasNonnegFactorization_self {R C : Type*} [Fintype C] [DecidableEq C]
    {M : R → C → ℝ} (hM : ∀ row col, 0 ≤ M row col) :
    HasNonnegFactorization M (Fintype.card C) := by
  let e := Fintype.equivFin C
  refine ⟨fun k row => M row (e.symm k), fun col k => if e col = k then 1 else 0,
    fun k row => hM row (e.symm k),
    fun col k => by dsimp; split_ifs <;> norm_num,
    fun col row => by simp [Finset.sum_ite_eq]⟩

lemma nonnegRank_le_of_hasNonnegFactorization {R C : Type*} {M : R → C → ℝ} {r : ℕ}
    (h : HasNonnegFactorization M r) : nonnegRank M ≤ r :=
  Nat.sInf_le h

lemma le_nonnegRank_of_forall {R C : Type*} [Fintype C] [DecidableEq C]
    {M : R → C → ℝ} (hM : ∀ row col, 0 ≤ M row col) {n : ℕ}
    (h : ∀ r, HasNonnegFactorization M r → n ≤ r) : n ≤ nonnegRank M :=
  le_csInf ⟨Fintype.card C, hasNonnegFactorization_self hM⟩ h

lemma hasNonnegFactorization_mono_cols {R C C' : Type*} {M : R → C → ℝ} {r : ℕ}
    (f : C' → C) (h : HasNonnegFactorization M r) :
    HasNonnegFactorization (fun row col => M row (f col)) r := by
  rcases h with ⟨g, lam, hg, hlam, hrep⟩
  exact ⟨g, fun col => lam (f col), hg, fun col => hlam (f col), fun col => hrep (f col)⟩

lemma hasNonnegFactorization_relabel {R₁ R₂ C₁ C₂ : Type*}
    (eR : R₁ ≃ R₂) (eC : C₁ ≃ C₂) {M : R₂ → C₂ → ℝ} {r : ℕ}
    (h : HasNonnegFactorization M r) :
    HasNonnegFactorization (fun r₁ c₁ => M (eR r₁) (eC c₁)) r := by
  rcases h with ⟨g, lam, hg, hlam, hrep⟩
  exact ⟨fun k r₁ => g k (eR r₁), fun c₁ => lam (eC c₁),
    fun k r₁ => hg k (eR r₁), fun c₁ => hlam (eC c₁), fun c₁ r₁ => hrep (eC c₁) (eR r₁)⟩

/-- Split matrix `M^σ` formed by appending two wedge rows `(σ_i, 0)` and `(0, σ_i)` to `M`. -/
def splitMatrix {R C : Type*} (M : R → C → ℝ) (σ : C → ℝ) :
    (R ⊕ Fin 2) → (C × Fin 2) → ℝ
  | Sum.inl row, (c, _) => M row c
  | Sum.inr t, (c, t') => if t = t' then σ c else 0

/-- **Lemma 1 (Splitting Lemma; Liu Lemma 5 / Shitov Lemma 6):**
If `M` and `σ` are nonnegative, `σ` has a positive entry, and every nonzero row of `M` vanishes
on some column where `σ > 0`, then `rank_+(M^σ) ≥ rank_+(M) + 2`. -/
lemma splitting_lemma_ge {R C : Type*} [Fintype C] [DecidableEq C]
    {M : R → C → ℝ} {σ : C → ℝ}
    (hM : ∀ row col, 0 ≤ M row col)
    (hσ_nn : ∀ col, 0 ≤ σ col)
    (hσ_pos : ∃ col, 0 < σ col)
    (hzero : ∀ row, (∃ col, 0 < M row col) → ∃ col, M row col = 0 ∧ 0 < σ col)
    {r : ℕ} (hfac : HasNonnegFactorization (splitMatrix M σ) r) :
    nonnegRank M + 2 ≤ r := by
  classical
  by_contra hlt
  push Not at hlt
  rcases hfac with ⟨g, lam, hg, hlam, hrep⟩
  -- Used generators
  let used : Finset (Fin r) := Finset.univ.filter (fun k => ∃ c : C × Fin 2, 0 < lam c k)
  let G0 : Finset (Fin r) := used.filter (fun k => 0 < g k (Sum.inr 0))
  let G1 : Finset (Fin r) := used.filter (fun k => 0 < g k (Sum.inr 1))
  have hexists_pos : ∀ {ι : Type} {s : Finset ι} {f : ι → ℝ},
      0 < ∑ i ∈ s, f i → ∃ i ∈ s, 0 < f i := by
    intro ι s f hpos
    by_contra h
    push Not at h
    have hle := Finset.sum_nonpos h
    linarith
  -- G0 and G1 are nonempty
  rcases hσ_pos with ⟨c₀, hc₀⟩
  have hG0_ne : G0.Nonempty := by
    have h0 := hrep (c₀, 0) (Sum.inr 0)
    simp only [splitMatrix, ↓reduceIte] at h0
    have hpos : 0 < ∑ k : Fin r, lam (c₀, 0) k * g k (Sum.inr 0) := by linarith
    obtain ⟨k, _, hk⟩ := hexists_pos hpos
    have hlk : 0 < lam (c₀, 0) k := by
      by_contra hle; push Not at hle
      have : lam (c₀, 0) k = 0 := le_antisymm hle (hlam _ _)
      rw [this, zero_mul] at hk; exact lt_irrefl 0 hk
    have hgk : 0 < g k (Sum.inr 0) := by
      by_contra hle; push Not at hle
      have : g k (Sum.inr 0) = 0 := le_antisymm hle (hg _ _)
      rw [this, mul_zero] at hk; exact lt_irrefl 0 hk
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨(c₀, 0), hlk⟩⟩, hgk⟩⟩
  have hG1_ne : G1.Nonempty := by
    have h1 := hrep (c₀, 1) (Sum.inr 1)
    simp only [splitMatrix, ↓reduceIte] at h1
    have hpos : 0 < ∑ k : Fin r, lam (c₀, 1) k * g k (Sum.inr 1) := by linarith
    obtain ⟨k, _, hk⟩ := hexists_pos hpos
    have hlk : 0 < lam (c₀, 1) k := by
      by_contra hle; push Not at hle
      have : lam (c₀, 1) k = 0 := le_antisymm hle (hlam _ _)
      rw [this, zero_mul] at hk; exact lt_irrefl 0 hk
    have hgk : 0 < g k (Sum.inr 1) := by
      by_contra hle; push Not at hle
      have : g k (Sum.inr 1) = 0 := le_antisymm hle (hg _ _)
      rw [this, mul_zero] at hk; exact lt_irrefl 0 hk
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨(c₀, 1), hlk⟩⟩, hgk⟩⟩
  -- Helper: if lam (c, t) k > 0 then g k vanishes where splitMatrix vanishes
  have hvanish : ∀ (c : C × Fin 2) (k : Fin r) (row : R ⊕ Fin 2),
      0 < lam c k → splitMatrix M σ row c = 0 → g k row = 0 := by
    intro c k row hlk h0
    have hrep0 := hrep c row
    rw [h0] at hrep0
    have hsum0 : ∑ j : Fin r, lam c j * g j row = 0 := hrep0.symm
    have hterm : lam c k * g k row = 0 := by
      have hle : lam c k * g k row ≤ ∑ j : Fin r, lam c j * g j row :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hlam c j) (hg j row)) (Finset.mem_univ k)
      have hnn : 0 ≤ lam c k * g k row := mul_nonneg (hlam c k) (hg k row)
      linarith
    rcases mul_eq_zero.mp hterm with h | h
    · linarith
    · exact h
  -- G0 and G1 are disjoint
  have hdisj : Disjoint G0 G1 := by
    rw [Finset.disjoint_left]
    intro k hk0 hk1
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hk0).1).2 with ⟨⟨c, t⟩, hltc⟩
    have hg0 : 0 < g k (Sum.inr 0) := (Finset.mem_filter.mp hk0).2
    have hg1 : 0 < g k (Sum.inr 1) := (Finset.mem_filter.mp hk1).2
    fin_cases t
    · have := hvanish (c, 0) k (Sum.inr 1) hltc (by simp [splitMatrix])
      linarith
    · have := hvanish (c, 1) k (Sum.inr 0) hltc (by simp [splitMatrix])
      linarith
  -- Generators outside G1 generate M (using columns (c, 0))
  have hgen_compl : ∀ (S : Finset (Fin r)),
      (∀ col : C, ∃ t : Fin 2, ∀ k ∈ S, lam (col, t) k = 0) →
      nonnegRank M ≤ r - S.card := by
    intro S hS
    let T := Finset.univ \ S
    have hTcard : T.card = r - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hfacM : HasNonnegFactorization M T.card := by
      let eqv := T.equivFin.symm
      choose t ht using hS
      refine ⟨fun j row => g (eqv j).1 (Sum.inl row),
        fun col j => lam (col, t col) (eqv j).1,
        fun j row => hg _ _, fun col j => hlam _ _, fun col row => ?_⟩
      have hrep' := hrep (col, t col) (Sum.inl row)
      simp only [splitMatrix] at hrep'
      rw [hrep']
      have hsumT : ∑ k : Fin r, lam (col, t col) k * g k (Sum.inl row) =
          ∑ k ∈ T, lam (col, t col) k * g k (Sum.inl row) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ T)
        intro k _ hkT
        have hkS : k ∈ S := by
          simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hkT
          exact hkT
        rw [ht col k hkS, zero_mul]
      rw [hsumT]
      symm
      refine Finset.sum_bij (fun j _ => (eqv j).1) (fun j _ => (eqv j).2)
        (fun j₁ _ j₂ _ h => eqv.injective (Subtype.ext h))
        (fun k hk => ⟨eqv.symm ⟨k, hk⟩, Finset.mem_univ _, by simp⟩)
        (fun j _ => rfl)
    have := nonnegRank_le_of_hasNonnegFactorization hfacM
    omega
  -- Apply to G1 (using t = 0) and G0 (using t = 1)
  have hle_G1 : nonnegRank M ≤ r - G1.card := by
    apply hgen_compl G1
    intro col
    refine ⟨0, fun k hk => ?_⟩
    have hg1 : 0 < g k (Sum.inr 1) := (Finset.mem_filter.mp hk).2
    by_contra hne
    have hpos : 0 < lam (col, 0) k := lt_of_le_of_ne (hlam _ _) (Ne.symm hne)
    have := hvanish (col, 0) k (Sum.inr 1) hpos (by simp [splitMatrix])
    linarith
  have hle_G0 : nonnegRank M ≤ r - G0.card := by
    apply hgen_compl G0
    intro col
    refine ⟨1, fun k hk => ?_⟩
    have hg0 : 0 < g k (Sum.inr 0) := (Finset.mem_filter.mp hk).2
    by_contra hne
    have hpos : 0 < lam (col, 1) k := lt_of_le_of_ne (hlam _ _) (Ne.symm hne)
    have := hvanish (col, 1) k (Sum.inr 0) hpos (by simp [splitMatrix])
    linarith
  have hG0_le : G0.card ≤ r := by simpa using Finset.card_le_univ G0
  have hG1_le : G1.card ≤ r := by simpa using Finset.card_le_univ G1
  have hcardG0 : G0.card = 1 := by
    have hpos := Finset.card_pos.mpr hG0_ne; omega
  have hcardG1 : G1.card = 1 := by
    have hpos := Finset.card_pos.mpr hG1_ne; omega
  rcases Finset.card_eq_one.mp hcardG0 with ⟨k0, hk0⟩
  rcases Finset.card_eq_one.mp hcardG1 with ⟨k1, hk1⟩
  have hk0_ne_k1 : k0 ≠ k1 := by
    intro heq
    have hmem0 : k0 ∈ G0 := by rw [hk0]; exact Finset.mem_singleton_self k0
    have hmem1 : k0 ∈ G1 := by rw [heq, hk1]; exact Finset.mem_singleton_self k1
    exact Finset.disjoint_left.mp hdisj hmem0 hmem1
  -- Show k0 and k1 vanish on ALL top rows Sum.inl row
  have hk0_top : ∀ row : R, g k0 (Sum.inl row) = 0 := by
    intro row
    by_cases hrow : ∃ col, 0 < M row col
    · rcases hzero row hrow with ⟨col, hM0, hσp⟩
      -- On column (col, 0), bottom row 0 has value σ col > 0, and k0 is the ONLY generator in G0
      have hrep0 := hrep (col, 0) (Sum.inr 0)
      simp only [splitMatrix, ↓reduceIte] at hrep0
      have hpos : 0 < ∑ k : Fin r, lam (col, 0) k * g k (Sum.inr 0) := by linarith
      obtain ⟨k, _, hk⟩ := hexists_pos hpos
      have hlk : 0 < lam (col, 0) k := by
        by_contra hle; push Not at hle
        have : lam (col, 0) k = 0 := le_antisymm hle (hlam _ _)
        rw [this, zero_mul] at hk; exact lt_irrefl 0 hk
      have hgk : 0 < g k (Sum.inr 0) := by
        by_contra hle; push Not at hle
        have : g k (Sum.inr 0) = 0 := le_antisymm hle (hg _ _)
        rw [this, mul_zero] at hk; exact lt_irrefl 0 hk
      have hkG0 : k ∈ G0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨(col, 0), hlk⟩⟩, hgk⟩
      rw [hk0, Finset.mem_singleton] at hkG0
      rw [← hkG0]
      exact hvanish (col, 0) k (Sum.inl row) hlk (by simp [splitMatrix, hM0])
    · push Not at hrow
      have hmem0 : k0 ∈ G0 := by rw [hk0]; exact Finset.mem_singleton_self k0
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hmem0).1).2 with ⟨⟨col, t⟩, hltc⟩
      have hM0 : M row col = 0 := le_antisymm (hrow col) (hM row col)
      exact hvanish (col, t) k0 (Sum.inl row) hltc (by simp [splitMatrix, hM0])
  have hk1_top : ∀ row : R, g k1 (Sum.inl row) = 0 := by
    intro row
    by_cases hrow : ∃ col, 0 < M row col
    · rcases hzero row hrow with ⟨col, hM0, hσp⟩
      have hrep1 := hrep (col, 1) (Sum.inr 1)
      simp only [splitMatrix, ↓reduceIte] at hrep1
      have hpos : 0 < ∑ k : Fin r, lam (col, 1) k * g k (Sum.inr 1) := by linarith
      obtain ⟨k, _, hk⟩ := hexists_pos hpos
      have hlk : 0 < lam (col, 1) k := by
        by_contra hle; push Not at hle
        have : lam (col, 1) k = 0 := le_antisymm hle (hlam _ _)
        rw [this, zero_mul] at hk; exact lt_irrefl 0 hk
      have hgk : 0 < g k (Sum.inr 1) := by
        by_contra hle; push Not at hle
        have : g k (Sum.inr 1) = 0 := le_antisymm hle (hg _ _)
        rw [this, mul_zero] at hk; exact lt_irrefl 0 hk
      have hkG1 : k ∈ G1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨(col, 1), hlk⟩⟩, hgk⟩
      rw [hk1, Finset.mem_singleton] at hkG1
      rw [← hkG1]
      exact hvanish (col, 1) k (Sum.inl row) hlk (by simp [splitMatrix, hM0])
    · push Not at hrow
      have hmem1 : k1 ∈ G1 := by rw [hk1]; exact Finset.mem_singleton_self k1
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hmem1).1).2 with ⟨⟨col, t⟩, hltc⟩
      have hM0 : M row col = 0 := le_antisymm (hrow col) (hM row col)
      exact hvanish (col, t) k1 (Sum.inl row) hltc (by simp [splitMatrix, hM0])
  -- Therefore the remaining r - 2 generators outside {k0, k1} generate M!
  let T := Finset.univ \ ({k0, k1} : Finset (Fin r))
  have hpair_card : ({k0, k1} : Finset (Fin r)).card = 2 := Finset.card_pair hk0_ne_k1
  have hTcard : T.card = r - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hpair_card]
  have hfacM : HasNonnegFactorization M T.card := by
    let eqv := T.equivFin.symm
    refine ⟨fun j row => g (eqv j).1 (Sum.inl row),
      fun col j => lam (col, 0) (eqv j).1,
      fun j row => hg _ _, fun col j => hlam _ _, fun col row => ?_⟩
    have hrep' := hrep (col, 0) (Sum.inl row)
    simp only [splitMatrix] at hrep'
    rw [hrep']
    have hsumT : ∑ k : Fin r, lam (col, 0) k * g k (Sum.inl row) =
        ∑ k ∈ T, lam (col, 0) k * g k (Sum.inl row) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ T)
      intro k _ hkT
      simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_insert,
        Finset.mem_singleton] at hkT
      rcases hkT with rfl | rfl
      · rw [hk0_top row, mul_zero]
      · rw [hk1_top row, mul_zero]
    rw [hsumT]
    symm
    refine Finset.sum_bij (fun j _ => (eqv j).1) (fun j _ => (eqv j).2)
      (fun j₁ _ j₂ _ h => eqv.injective (Subtype.ext h))
      (fun k hk => ⟨eqv.symm ⟨k, hk⟩, Finset.mem_univ _, by simp⟩)
      (fun j _ => rfl)
  have hle := nonnegRank_le_of_hasNonnegFactorization hfacM
  omega

/-!
## 2. Homogeneous Farkas's Lemma and Extended Formulation Lower Bound
-/

/-- Carathéodory reduction for finite cones: every nonnegative combination of vectors `v : Fin m → E`
can be written as a nonnegative combination supported on a linearly independent subset. -/
private lemma cone_mem_exists_linearIndependent {m e : ℕ} (v : Fin m → (Fin e → ℝ))
    {x : Fin e → ℝ}
    (hx : ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i) :
    ∃ (s : Finset (Fin m)) (c : Fin m → ℝ),
      LinearIndependent ℝ (fun i : s => v i.1) ∧
      (∀ i, 0 ≤ c i) ∧ (∀ i, i ∉ s → c i = 0) ∧ x = ∑ i ∈ s, c i • v i := by
  classical
  -- Induct on the support size `|{i | c i ≠ 0}|`
  have hgen : ∀ (n : ℕ) (c : Fin m → ℝ),
      (Finset.univ.filter fun i => c i ≠ 0).card ≤ n →
      (∀ i, 0 ≤ c i) → x = ∑ i, c i • v i →
      ∃ (s : Finset (Fin m)) (c' : Fin m → ℝ),
        LinearIndependent ℝ (fun i : s => v i.1) ∧
        (∀ i, 0 ≤ c' i) ∧ (∀ i, i ∉ s → c' i = 0) ∧ x = ∑ i ∈ s, c' i • v i := by
    intro n
    induction n with
    | zero =>
      intro c hcard hc0 hxEq
      have hempty : (Finset.univ.filter fun i => c i ≠ 0) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hc_zero : ∀ i, c i = 0 := by
        intro i; by_contra hne
        have : i ∈ (Finset.univ.filter fun j => c j ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hempty] at this; exact Finset.notMem_empty i this
      refine ⟨∅, 0, linearIndependent_empty_type, fun _ => le_rfl, fun _ _ => rfl, ?_⟩
      simp [hxEq, hc_zero]
    | succ n ih =>
      intro c hcard hc0 hxEq
      let s : Finset (Fin m) := Finset.univ.filter fun i => c i ≠ 0
      by_cases hli : LinearIndependent ℝ (fun i : s => v i.1)
      · refine ⟨s, c, hli, hc0, ?_, ?_⟩
        · intro i hi
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          exact hi
        · rw [hxEq]; symm
          apply Finset.sum_subset (Finset.subset_univ s)
          intro i _ hi
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          rw [hi, zero_smul]
      · -- Linearly dependent on `s`: extract a nontrivial linear relation `∑ i ∈ s, a i • v i = 0`
        rw [Fintype.not_linearIndependent_iff] at hli
        rcases hli with ⟨a, ha_sum, i₀, ha₀⟩
        -- Flip sign if needed so some `a i > 0`
        have hex_pos : ∃ (a' : s → ℝ), (∑ i : s, a' i • v i.1 = 0) ∧ ∃ i : s, 0 < a' i := by
          rcases lt_or_gt_of_ne ha₀ with hlt | hgt
          · refine ⟨fun i => -a i, ?_, i₀, by linarith⟩
            have : ∑ i : s, (-a i) • v i.1 = -(∑ i : s, a i • v i.1) := by
              simp [neg_smul, Finset.sum_neg_distrib]
            rw [this, ha_sum, neg_zero]
          · exact ⟨a, ha_sum, i₀, hgt⟩
        rcases hex_pos with ⟨a', ha'_sum, i_pos, hai_pos⟩
        let P : Finset s := Finset.univ.filter fun i : s => 0 < a' i
        have hPne : P.Nonempty := ⟨i_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai_pos⟩⟩
        -- Choose `i* ∈ P` minimizing `c i.1 / a' i`
        obtain ⟨i_star, hi_starP, hmin⟩ := Finset.exists_min_image P (fun i : s => c i.1 / a' i) hPne
        have ha_star_pos : 0 < a' i_star := (Finset.mem_filter.mp hi_starP).2
        let t : ℝ := c i_star.1 / a' i_star
        have ht_pos : 0 < t := by
          have hc_pos : 0 < c i_star.1 := by
            have hne : c i_star.1 ≠ 0 := (Finset.mem_filter.mp i_star.2).2
            exact lt_of_le_of_ne (hc0 i_star.1) (Ne.symm hne)
          exact div_pos hc_pos ha_star_pos
        let c' : Fin m → ℝ := fun i =>
          if h : i ∈ s then c i - t * a' ⟨i, h⟩ else 0
        have hc'_nn : ∀ i, 0 ≤ c' i := by
          intro i
          by_cases h : i ∈ s
          · simp only [c', h, ↓reduceDIte]
            by_cases ha : 0 < a' ⟨i, h⟩
            · have hle := hmin ⟨i, h⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
              have hmul : t * a' ⟨i, h⟩ ≤ c i := by
                have := (le_div_iff₀ ha).mp hle
                linarith
              linarith
            · push Not at ha
              have h1 : t * a' ⟨i, h⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) ha
              linarith [hc0 i]
          · simp only [c', h, ↓reduceDIte]; exact le_rfl
        have hxEq' : x = ∑ i, c' i • v i := by
          have h1 : ∑ i, c' i • v i = ∑ i ∈ s, c' i • v i := by
            symm; apply Finset.sum_subset (Finset.subset_univ s)
            intro i _ hi; simp [c', hi]
          have h2 : ∑ i ∈ s, c' i • v i = (∑ i ∈ s, c i • v i) - t • (∑ i : s, a' i • v i.1) := by
            rw [← Finset.sum_attach s (fun i => c' i • v i)]
            rw [← Finset.sum_attach s (fun i => c i • v i)]
            change ∑ i : s, c' i.1 • v i.1 = (∑ i : s, c i.1 • v i.1) - t • (∑ i : s, a' i • v i.1)
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [c', i.2, ↓reduceDIte, sub_smul, mul_smul]
          have h3 : ∑ i, c i • v i = ∑ i ∈ s, c i • v i := by
            symm; apply Finset.sum_subset (Finset.subset_univ s)
            intro i _ hi
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            rw [hi, zero_smul]
          rw [h1, h2, ha'_sum, smul_zero, sub_zero, ← h3, hxEq]
        have hsub : (Finset.univ.filter fun i => c' i ≠ 0) ⊂ s := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨i_star.1, i_star.2, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, c', i_star.2,
              ↓reduceDIte, t]
            rw [div_mul_cancel₀ _ (ne_of_gt ha_star_pos), sub_self]
          · intro i hi
            have hne := (Finset.mem_filter.mp hi).2
            by_contra his
            simp only [c', his, ↓reduceDIte] at hne
            exact hne rfl
        have hcard' : (Finset.univ.filter fun i => c' i ≠ 0).card ≤ n := by
          have hlt := Finset.card_lt_card hsub
          change s.card ≤ n + 1 at hcard
          omega
        exact ih c' hcard' hc'_nn hxEq'
  rcases hx with ⟨c, hc0, hxEq⟩
  exact hgen m c (by
    have := Finset.card_le_univ (Finset.univ.filter fun i : Fin m => c i ≠ 0)
    simpa using this) hc0 hxEq

/-- A finitely generated cone in `Fin e → ℝ` is closed. -/
private lemma isClosed_finset_cone {m e : ℕ} (v : Fin m → (Fin e → ℝ)) :
    IsClosed { x : Fin e → ℝ | ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i } := by
  classical
  let cone_s : Finset (Fin m) → Set (Fin e → ℝ) := fun s =>
    { x | ∃ c : s → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i : s, c i • v i.1 }
  have hEq :
      { x : Fin e → ℝ | ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i } =
      ⋃ s ∈ (Finset.univ.filter fun s : Finset (Fin m) =>
        LinearIndependent ℝ (fun i : s => v i.1)), cone_s s := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      rcases cone_mem_exists_linearIndependent v hx with ⟨s, c, hli, hc0, _, hxEq⟩
      refine ⟨s, hli, fun i => c i.1, fun i => hc0 i.1, ?_⟩
      rw [hxEq, ← Finset.sum_attach s (fun i => c i • v i)]
      rfl
    · rintro ⟨s, _, c, hc0, hxEq⟩
      refine ⟨fun i => if h : i ∈ s then c ⟨i, h⟩ else 0,
        fun i => by dsimp; split_ifs with h; exact hc0 ⟨i, h⟩; exact le_rfl, ?_⟩
      rw [hxEq]
      symm
      calc
        ∑ i : Fin m, (if h : i ∈ s then c ⟨i, h⟩ else 0) • v i
            = ∑ i ∈ s, (if h : i ∈ s then c ⟨i, h⟩ else 0) • v i := by
              symm; apply Finset.sum_subset (Finset.subset_univ s)
              intro i _ hi; simp [hi]
        _ = ∑ i : s, c i • v i.1 := by
              rw [← Finset.sum_attach s]
              refine Finset.sum_congr rfl fun i _ => by simp [i.2]
  rw [hEq]
  refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun s hs => ?_
  have hli : LinearIndependent ℝ (fun i : s => v i.1) := (Finset.mem_filter.mp hs).2
  -- The linear map `L : (s → ℝ) →ₗ[ℝ] (Fin e → ℝ)` is injective, hence a closed embedding onto its range
  let L : (s → ℝ) →ₗ[ℝ] (Fin e → ℝ) :=
    { toFun := fun c => ∑ i : s, c i • v i.1
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, mul_smul] }
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hsum : ∑ i : s, c i • v i.1 = 0 := hc
    ext i
    exact Fintype.linearIndependent_iff.mp hli c hsum i
  let eL : (s → ℝ) ≃L[ℝ] LinearMap.range L :=
    (LinearEquiv.ofInjective L hLinj).toContinuousLinearEquiv
  have hImg : cone_s s = (Subtype.val : LinearMap.range L → (Fin e → ℝ)) ''
      (eL '' { c : s → ℝ | ∀ i, 0 ≤ c i }) := by
    ext x
    simp only [cone_s, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨c, hc0, rfl⟩
      exact ⟨eL c, ⟨c, hc0, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨c, hc0, rfl⟩, rfl⟩
      exact ⟨c, hc0, rfl⟩
  rw [hImg]
  have horth_closed : IsClosed { c : s → ℝ | ∀ i, 0 ≤ c i } := by
    have : { c : s → ℝ | ∀ i, 0 ≤ c i } = ⋂ i : s, { c : s → ℝ | 0 ≤ c i } := by
      ext c; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h1 : IsClosed (eL '' { c : s → ℝ | ∀ i, 0 ≤ c i }) :=
    eL.toHomeomorph.isClosedEmbedding.isClosedMap _ horth_closed
  have hrange_closed : IsClosed (LinearMap.range L : Set (Fin e → ℝ)) :=
    Submodule.closed_of_finiteDimensional (LinearMap.range L)
  exact hrange_closed.isClosedEmbedding_subtypeVal.isClosedMap _ h1

/-- **Homogeneous Farkas's Lemma** in `Fin e → ℝ`: if `h · y ≥ 0` whenever `g_i · y ≥ 0` for all `i`,
then `h` is a nonnegative linear combination of `g_i`. -/
lemma farkas_lemma {m e : ℕ} (g : Fin m → (Fin e → ℝ)) (h : Fin e → ℝ)
    (himp : ∀ y : Fin e → ℝ, (∀ i : Fin m, 0 ≤ dotProduct (g i) y) → 0 ≤ dotProduct h y) :
    ∃ u : Fin m → ℝ, (∀ i, 0 ≤ u i) ∧ h = ∑ i : Fin m, u i • g i := by
  let K : Set (Fin e → ℝ) :=
    { x | ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • g i }
  by_contra hnot
  have hnotK : h ∉ K := hnot
  have hK_conv : Convex ℝ K := by
    rintro x ⟨c₁, hc₁, rfl⟩ y ⟨c₂, hc₂, rfl⟩ a b ha hb _
    refine ⟨fun i => a * c₁ i + b * c₂ i,
      fun i => add_nonneg (mul_nonneg ha (hc₁ i)) (mul_nonneg hb (hc₂ i)), ?_⟩
    simp [Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]
  have hK_closed : IsClosed K := isClosed_finset_cone g
  obtain ⟨φ, u, hφh, hφK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hnotK
  let y : Fin e → ℝ := fun j => φ (Pi.single j 1)
  have hφ_dot : ∀ x : Fin e → ℝ, φ x = dotProduct x y := by
    intro x
    have hx : x = ∑ j : Fin e, x j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, dotProduct, y]
  have h0K : (0 : Fin e → ℝ) ∈ K := ⟨0, fun _ => le_rfl, by simp⟩
  have hu_neg : u < 0 := by
    have := hφK 0 h0K
    simpa using this
  have hhy_neg : dotProduct h y < 0 := by
    rw [← hφ_dot h]; linarith
  have hgy_nn : ∀ i : Fin m, 0 ≤ dotProduct (g i) y := by
    intro i
    by_contra hlt
    push Not at hlt
    let t : ℝ := (-u + 1) / (-dotProduct (g i) y)
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have hmem : t • g i ∈ K := by
      refine ⟨fun j => if j = i then t else 0,
        fun j => by dsimp; split_ifs; exact le_of_lt ht_pos; exact le_rfl, ?_⟩
      simp [Finset.sum_ite_eq']
    have hgt := hφK (t • g i) hmem
    rw [map_smul, hφ_dot (g i), smul_eq_mul] at hgt
    have hcalc : t * dotProduct (g i) y = u - 1 := by
      have hne : -dotProduct (g i) y ≠ 0 := by linarith
      have : t * (-dotProduct (g i) y) = -u + 1 := div_mul_cancel₀ _ hne
      linarith
    linarith
  have := himp y hgy_nn
  linarith

/-- **Extended Formulation Slack Lower Bound:**
If `P ⊆ ℝ^d` admits an extended formulation of size `r`, `verts : C → ℝ^d` are points in `P`,
and each row `row : R` is a valid affine inequality `aff row x + off row ≥ 0` on `P` that vanishes
at some point of `P`, then the slack matrix `(aff row (verts col) + off row)` has a nonnegative
factorization of size `r`. -/
lemma hasNonnegFactorization_of_hasExtendedFormulation {d r : ℕ} {R C : Type*}
    {P : Set (Fin d → ℝ)} (hef : HasExtendedFormulation P r)
    (verts : C → (Fin d → ℝ)) (hverts : ∀ col, verts col ∈ P)
    (aff : R → (Fin d → ℝ) →ₗ[ℝ] ℝ) (off : R → ℝ)
    (hvalid : ∀ row, ∀ x ∈ P, 0 ≤ aff row x + off row)
    (htight : ∀ row, ∃ x ∈ P, aff row x + off row = 0) :
    HasNonnegFactorization (fun row col => aff row (verts col) + off row) r := by
  classical
  rcases hef with ⟨e, k, E, b, A, c, π, hEq⟩
  -- Lift every vertex `verts col` to a point `y_col` in the polyhedron
  have hlift : ∀ col : C, ∃ y : Fin e → ℝ,
      E.mulVec y = b ∧ (∀ j : Fin r, (A.mulVec y) j ≤ c j) ∧ π y = verts col := by
    intro col
    have hmem := hverts col
    rw [hEq] at hmem
    rcases hmem with ⟨y, hy, hπy⟩
    exact ⟨y, hy.1, hy.2, hπy⟩
  choose yV hEyV hAyV hπyV using hlift
  -- For each row, apply homogeneous Farkas in `Fin (e + 1) → ℝ` (homogenized coordinates `(y, t)`)
  have hrow_farkas : ∀ row : R, ∃ u : Fin r → ℝ,
      (∀ j, 0 ≤ u j) ∧
      ∀ y : Fin e → ℝ, E.mulVec y = b → (∀ j, (A.mulVec y) j ≤ c j) →
        aff row (π y) + off row = ∑ j : Fin r, u j * (c j - (A.mulVec y) j) := by
    intro row
    -- Pick a tight point `x* ∈ P` and its lift `y*`
    rcases htight row with ⟨x_star, hx_star, hzero_star⟩
    rw [hEq] at hx_star
    rcases hx_star with ⟨y_star, ⟨hEy_star, hAy_star⟩, hπy_star⟩
    -- Build the `2k + r + 1` homogenized cone generators in `Fin (e + 1) → ℝ`
    -- `z : Fin (e + 1) → ℝ` represents `(y, t)` with `y = z ∘ castSucc`, `t = z (last e)`
    let e_pos : Fin k → (Fin (e + 1) → ℝ) := fun j =>
      Fin.snoc (fun l => E j l) (-b j)
    let e_neg : Fin k → (Fin (e + 1) → ℝ) := fun j =>
      Fin.snoc (fun l => -E j l) (b j)
    let ineq_g : Fin r → (Fin (e + 1) → ℝ) := fun j =>
      Fin.snoc (fun l => -A j l) (c j)
    let t_g : Fin (e + 1) → ℝ := Fin.snoc 0 1
    let m := k + k + r + 1
    let g_all : Fin m → (Fin (e + 1) → ℝ) := fun idx =>
      Fin.addCases
        (fun i1 => Fin.addCases
          (fun i2 => Fin.addCases e_pos e_neg i2)
          ineq_g i1)
        (fun _ => t_g) idx
    let h_vec : Fin (e + 1) → ℝ :=
      Fin.snoc (fun l => aff row (π (Pi.single l 1))) (off row)
    have hdot_snoc : ∀ (v : Fin e → ℝ) (s : ℝ) (z : Fin (e + 1) → ℝ),
        dotProduct (Fin.snoc v s) z =
          dotProduct v (fun l => z (Fin.castSucc l)) + s * z (Fin.last e) := by
      intro v s z
      simp [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have haff_dot : ∀ y : Fin e → ℝ,
        aff row (π y) = dotProduct (fun l => aff row (π (Pi.single l 1))) y := by
      intro y
      have hy : y = ∑ l : Fin e, y l • Pi.single l (1 : ℝ) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      simp [map_sum, map_smul, dotProduct, mul_comm]
    -- Verify the Farkas implication on `Fin (e + 1) → ℝ`
    have himp : ∀ z : Fin (e + 1) → ℝ,
        (∀ idx : Fin m, 0 ≤ dotProduct (g_all idx) z) → 0 ≤ dotProduct h_vec z := by
      intro z hz
      let y : Fin e → ℝ := fun l => z (Fin.castSucc l)
      let t : ℝ := z (Fin.last e)
      have ht_nn : 0 ≤ t := by
        have := hz (Fin.natAdd (k + k + r) 0)
        simpa [g_all, t_g, hdot_snoc, y, t] using this
      have hEy_eq : E.mulVec y = t • b := by
        ext j
        have hp := hz (Fin.castAdd 1 (Fin.castAdd r (Fin.castAdd k j)))
        have hn := hz (Fin.castAdd 1 (Fin.castAdd r (Fin.natAdd k j)))
        simp only [g_all, e_pos, e_neg, Fin.addCases_left, Fin.addCases_right, hdot_snoc] at hp hn
        have hp' : 0 ≤ (E.mulVec y) j + (-b j) * t := hp
        have hn' : 0 ≤ -(E.mulVec y) j + b j * t := by
          simpa [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] using hn
        simp only [Pi.smul_apply, smul_eq_mul]
        linarith
      have hAy_le : ∀ j : Fin r, (A.mulVec y) j ≤ t * c j := by
        intro j
        have hi := hz (Fin.castAdd 1 (Fin.natAdd (k + k) j))
        simp only [g_all, ineq_g, Fin.addCases_left, Fin.addCases_right, hdot_snoc] at hi
        have hi' : 0 ≤ -(A.mulVec y) j + c j * t := by
          simpa [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] using hi
        linarith
      have hgoal : dotProduct h_vec z = aff row (π y) + off row * t := by
        rw [hdot_snoc, ← haff_dot y]
      rw [hgoal]
      by_cases ht0 : 0 < t
      · -- Scale by `t⁻¹` to land in the polyhedron
        let y' := t⁻¹ • y
        have hmem' : π y' ∈ P := by
          rw [hEq]
          refine ⟨y', ⟨?_, ?_⟩, rfl⟩
          · simp [y', Matrix.mulVec_smul, hEy_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt ht0)]
          · intro j
            simp only [y', Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            have h1 := mul_le_mul_of_nonneg_left (hAy_le j) (le_of_lt (inv_pos.mpr ht0))
            have h2 : t⁻¹ * (t * c j) = c j := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt ht0), one_mul]
            linarith
        have hval := hvalid row (π y') hmem'
        simp only [y', map_smul, smul_eq_mul] at hval
        have hmul := mul_le_mul_of_nonneg_left hval (le_of_lt ht0)
        have h2 : t * (t⁻¹ * aff row (π y) + off row) = aff row (π y) + off row * t := by
          field_simp [ne_of_gt ht0]
        linarith
      · -- `t = 0`: ray `y_star + y` stays in the polyhedron!
        have ht_eq : t = 0 := le_antisymm (le_of_not_gt ht0) ht_nn
        have hmem' : π (y_star + y) ∈ P := by
          rw [hEq]
          refine ⟨y_star + y, ⟨?_, ?_⟩, rfl⟩
          · simp [Matrix.mulVec_add, hEy_star, hEy_eq, ht_eq]
          · intro j
            simp only [Matrix.mulVec_add, Pi.add_apply]
            have h1 := hAy_le j
            rw [ht_eq, zero_mul] at h1
            linarith [hAy_star j]
        have hval := hvalid row (π (y_star + y)) hmem'
        rw [map_add, map_add, hπy_star] at hval
        rw [ht_eq, mul_zero, add_zero]
        linarith
    obtain ⟨u_all, hu_nn, hh_eq⟩ := farkas_lemma g_all h_vec himp
    let u : Fin r → ℝ := fun j => u_all (Fin.castAdd 1 (Fin.natAdd (k + k) j))
    let c0 : ℝ := u_all (Fin.natAdd (k + k + r) 0)
    have hEval : ∀ y : Fin e → ℝ, E.mulVec y = b →
        aff row (π y) + off row = c0 + ∑ j : Fin r, u j * (c j - (A.mulVec y) j) := by
      intro y hEy
      let z : Fin (e + 1) → ℝ := Fin.snoc y 1
      have hLHS : dotProduct h_vec z = aff row (π y) + off row := by
        rw [hdot_snoc, ← haff_dot]
        simp [z, Fin.snoc_castSucc, Fin.snoc_last]
      have hRHS : dotProduct h_vec z = ∑ idx : Fin m, u_all idx * dotProduct (g_all idx) z := by
        rw [hh_eq, sum_dotProduct]
        refine Finset.sum_congr rfl fun idx _ => by simp [smul_dotProduct]
      rw [← hLHS, hRHS]
      -- Expand the sum over `Fin (k + k + r + 1)`
      simp only [m, Fin.sum_univ_add, g_all, Fin.addCases_left, Fin.addCases_right]
      have hpos0 : ∀ j : Fin k, dotProduct (e_pos j) z = 0 := by
        intro j
        rw [hdot_snoc]
        have hj := congrFun hEy j
        simp only [z, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
        change (E.mulVec y) j + -b j = 0
        linarith
      have hneg0 : ∀ j : Fin k, dotProduct (e_neg j) z = 0 := by
        intro j
        rw [hdot_snoc]
        have hj := congrFun hEy j
        simp only [z, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
        have : dotProduct (fun l => -E j l) y = -(E.mulVec y) j := by
          simp [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
        linarith
      have hineq : ∀ j : Fin r, dotProduct (ineq_g j) z = c j - (A.mulVec y) j := by
        intro j
        rw [hdot_snoc]
        simp only [z, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
        have : dotProduct (fun l => -A j l) y = -(A.mulVec y) j := by
          simp [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
        linarith
      have ht1 : dotProduct t_g z = 1 := by
        rw [hdot_snoc]
        simp [z, Fin.snoc_castSucc, Fin.snoc_last]
      simp [hpos0, hneg0, hineq, ht1, Fin.sum_univ_one, c0, u, add_comm]
    -- Kill `c0 = 0` using `y_star`
    have hc0_zero : c0 = 0 := by
      have h1 := hEval y_star hEy_star
      rw [hπy_star, hzero_star] at h1
      have hsum_nn : 0 ≤ ∑ j : Fin r, u j * (c j - (A.mulVec y_star) j) :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (hu_nn _) (sub_nonneg.mpr (hAy_star j))
      have hc0_nn : 0 ≤ c0 := hu_nn _
      linarith
    refine ⟨u, fun j => hu_nn _, fun y hEy _ => ?_⟩
    rw [hEval y hEy, hc0_zero, zero_add]
  choose u hu_nn hu_eq using hrow_farkas
  refine ⟨fun j row => u row j, fun col j => c j - (A.mulVec (yV col)) j,
    fun j row => hu_nn row j,
    fun col j => sub_nonneg.mpr (hAyV col j),
    fun col row => ?_⟩
  dsimp
  rw [← hπyV col, hu_eq row (yV col) (hEyV col) (hAyV col)]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-!
## 3. Weyl's Facet-Hyperplane Theorem for Finite Convex Hulls
-/

/-- An affine functional `σ(x) = ℓ (x - x₀) + β` on an affine subspace `x₀ + L` is a
**facet functional** of a finite generating set `V` (spanning `x₀ + L`) if:
- `σ(v) ≥ 0` for all `v ∈ V`,
- `σ(v) > 0` for some `v ∈ V`,
- `Z = {v ∈ V | σ(v) = 0}` is nonempty and `{v - p₀ | v ∈ Z}` spans `ker ℓ` inside `L`
  (equivalently, `aff(Z) = (x₀ + L) ∩ {σ = 0}`). -/
structure IsFacetFunctional {m : ℕ} (V : Finset (Fin m → ℝ)) (x₀ : Fin m → ℝ)
    (L : Submodule ℝ (Fin m → ℝ)) (ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ) (β : ℝ) : Prop where
  nonneg_on : ∀ v ∈ V, 0 ≤ ℓ (v - x₀) + β
  pos_exists : ∃ v ∈ V, 0 < ℓ (v - x₀) + β
  zero_nonempty : ∃ p₀ ∈ V, ℓ (p₀ - x₀) + β = 0
  spans_ker : ∀ p₀ ∈ V, ℓ (p₀ - x₀) + β = 0 →
    ∀ w ∈ L, ℓ w = 0 →
      w ∈ Submodule.span ℝ { u : Fin m → ℝ | ∃ v ∈ V, ℓ (v - x₀) + β = 0 ∧ u = v - p₀ }

/-- Two facet functionals with the same zero set on `V` are positive scalar multiples on `x₀ + L`. -/
lemma facetFunctional_pos_multiple_of_same_zeros {m : ℕ} {V : Finset (Fin m → ℝ)}
    {x₀ : Fin m → ℝ} {L : Submodule ℝ (Fin m → ℝ)}
    (hV_in : ∀ v ∈ V, v - x₀ ∈ L)
    (hV_span : ∀ w ∈ L, w ∈ Submodule.span ℝ { u : Fin m → ℝ | ∃ v ∈ V, u = v - x₀ })
    {ℓ₁ ℓ₂ : (Fin m → ℝ) →ₗ[ℝ] ℝ} {β₁ β₂ : ℝ}
    (hf₁ : IsFacetFunctional V x₀ L ℓ₁ β₁)
    (hf₂ : IsFacetFunctional V x₀ L ℓ₂ β₂)
    (hsub : ∀ v ∈ V, ℓ₁ (v - x₀) + β₁ = 0 → ℓ₂ (v - x₀) + β₂ = 0) :
    ∃ α : ℝ, 0 < α ∧ ∀ x : Fin m → ℝ, x - x₀ ∈ L →
      ℓ₂ (x - x₀) + β₂ = α * (ℓ₁ (x - x₀) + β₁) := by
  rcases hf₁.zero_nonempty with ⟨p₀, hp₀V, hp₀_z1⟩
  have hp₀_z2 : ℓ₂ (p₀ - x₀) + β₂ = 0 := hsub p₀ hp₀V hp₀_z1
  rcases hf₁.pos_exists with ⟨v₁, hv₁V, hv₁_pos1⟩
  -- Express `ℓ₁(x - x₀) + β₁ = ℓ₁(x - p₀)` and `ℓ₂(x - x₀) + β₂ = ℓ₂(x - p₀)`
  have hshift₁ : ∀ x, ℓ₁ (x - x₀) + β₁ = ℓ₁ (x - p₀) := by
    intro x
    have : x - x₀ = (x - p₀) + (p₀ - x₀) := by abel
    rw [this, map_add]; linarith
  have hshift₂ : ∀ x, ℓ₂ (x - x₀) + β₂ = ℓ₂ (x - p₀) := by
    intro x
    have : x - x₀ = (x - p₀) + (p₀ - x₀) := by abel
    rw [this, map_add]; linarith
  -- Any `w ∈ L` with `ℓ₁ w = 0` satisfies `ℓ₂ w = 0`
  have hker : ∀ w ∈ L, ℓ₁ w = 0 → ℓ₂ w = 0 := by
    intro w hwL hw1
    have hmem := hf₁.spans_ker p₀ hp₀V hp₀_z1 w hwL hw1
    refine Submodule.span_induction (p := fun u _ => ℓ₂ u = 0) ?_ (map_zero ℓ₂)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha => by rw [map_smul, ha, smul_zero]) hmem
    rintro u ⟨v, hvV, hv1, rfl⟩
    rw [← hshift₂ v]
    exact hsub v hvV hv1
  -- Set `α = ℓ₂(v₁ - p₀) / ℓ₁(v₁ - p₀)`
  have hv₁_sub : v₁ - p₀ ∈ L := by
    have : v₁ - p₀ = (v₁ - x₀) - (p₀ - x₀) := by abel
    rw [this]; exact L.sub_mem (hV_in v₁ hv₁V) (hV_in p₀ hp₀V)
  have hℓ₁_v₁ : 0 < ℓ₁ (v₁ - p₀) := by rwa [← hshift₁ v₁]
  let α : ℝ := ℓ₂ (v₁ - p₀) / ℓ₁ (v₁ - p₀)
  have hrel : ∀ w ∈ L, ℓ₂ w = α * ℓ₁ w := by
    intro w hwL
    let u := w - (ℓ₁ w / ℓ₁ (v₁ - p₀)) • (v₁ - p₀)
    have huL : u ∈ L := L.sub_mem hwL (L.smul_mem _ hv₁_sub)
    have hu1 : ℓ₁ u = 0 := by
      dsimp only [u]
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hℓ₁_v₁), sub_self]
    have hu2 : ℓ₂ u = 0 := hker u huL hu1
    dsimp only [u] at hu2
    rw [map_sub, map_smul, smul_eq_mul] at hu2
    have hcalc : ℓ₂ w = (ℓ₁ w / ℓ₁ (v₁ - p₀)) * ℓ₂ (v₁ - p₀) := by linarith
    rw [hcalc]; simp only [α]; ring
  -- Show `α > 0`: `α ≥ 0` from `ℓ₂(v₁ - p₀) ≥ 0`, and `α = 0` would kill `ℓ₂` on all of `L`
  have hα_nn : 0 ≤ α := by
    have h2 : 0 ≤ ℓ₂ (v₁ - p₀) := by rw [← hshift₂ v₁]; exact hf₂.nonneg_on v₁ hv₁V
    exact div_nonneg h2 (le_of_lt hℓ₁_v₁)
  have hα_pos : 0 < α := by
    by_contra hle
    have hα0 : α = 0 := le_antisymm (le_of_not_gt hle) hα_nn
    rcases hf₂.pos_exists with ⟨v₂, hv₂V, hv₂_pos2⟩
    have hv₂_sub : v₂ - p₀ ∈ L := by
      have : v₂ - p₀ = (v₂ - x₀) - (p₀ - x₀) := by abel
      rw [this]; exact L.sub_mem (hV_in v₂ hv₂V) (hV_in p₀ hp₀V)
    have := hrel (v₂ - p₀) hv₂_sub
    rw [hα0, zero_mul, ← hshift₂ v₂] at this
    linarith
  refine ⟨α, hα_pos, fun x hxL => ?_⟩
  have hxp : x - p₀ ∈ L := by
    have : x - p₀ = (x - x₀) - (p₀ - x₀) := by abel
    rw [this]; exact L.sub_mem hxL (hV_in p₀ hp₀V)
  rw [hshift₂ x, hshift₁ x]
  exact hrel (x - p₀) hxp

/-- Separating any `x ∈ (x₀ + L) \ conv(V)` by a facet functional of `(V, x₀, L)`. -/
lemma exists_facetFunctional_separating {m : ℕ} {V : Finset (Fin m → ℝ)}
    {x₀ : Fin m → ℝ} {L : Submodule ℝ (Fin m → ℝ)}
    (hx₀V : x₀ ∈ V)
    (hV_in : ∀ v ∈ V, v - x₀ ∈ L)
    (hV_span : ∀ w ∈ L, w ∈ Submodule.span ℝ { u : Fin m → ℝ | ∃ v ∈ V, u = v - x₀ })
    {x : Fin m → ℝ} (hxL : x - x₀ ∈ L) (hxnot : x ∉ convexHull ℝ (V : Set (Fin m → ℝ))) :
    ∃ (ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ) (β : ℝ),
      IsFacetFunctional V x₀ L ℓ β ∧ ℓ (x - x₀) + β < 0 := by
  classical
  have hVne : V.Nonempty := ⟨x₀, hx₀V⟩
  -- Step 1: obtain an initial separating affine functional from Hahn-Banach
  have hconv : Convex ℝ (convexHull ℝ (V : Set (Fin m → ℝ))) := convex_convexHull ℝ _
  have hclosed : IsClosed (convexHull ℝ (V : Set (Fin m → ℝ))) :=
    (V.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨φ, u, hφx, hφC⟩ := geometric_hahn_banach_point_closed hconv hclosed hxnot
  let Valid : ((Fin m → ℝ) →ₗ[ℝ] ℝ) × ℝ → Prop := fun p =>
    (∀ v ∈ V, 0 ≤ p.1 (v - x₀) + p.2) ∧ p.1 (x - x₀) + p.2 < 0
  have hex_valid : ∃ p, Valid p := by
    refine ⟨(φ.toLinearMap, φ x₀ - u), fun v hv => ?_, ?_⟩
    · have h1 := hφC v (subset_convexHull ℝ (V : Set (Fin m → ℝ)) (Finset.mem_coe.mpr hv))
      have h2 : φ.toLinearMap (v - x₀) + (φ x₀ - u) = φ v - u := by simp [map_sub]
      linarith
    · have h2 : φ.toLinearMap (x - x₀) + (φ x₀ - u) = φ x - u := by simp [map_sub]
      linarith
  -- Step 2: choose a valid `(ℓ, β)` maximizing the number of zeros `|(V.filter ...)|`
  let zcard : ((Fin m → ℝ) →ₗ[ℝ] ℝ) × ℝ → ℕ :=
    fun p => (V.filter fun v => p.1 (v - x₀) + p.2 = 0).card
  let cards : Finset ℕ := (Finset.range (V.card + 1)).filter fun n => ∃ p, Valid p ∧ zcard p = n
  have hcards_ne : cards.Nonempty := by
    rcases hex_valid with ⟨p, hp⟩
    refine ⟨zcard p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, p, hp, rfl⟩⟩
    exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
  let n_max := cards.max' hcards_ne
  have hn_max_mem : n_max ∈ cards := Finset.max'_mem cards hcards_ne
  rcases (Finset.mem_filter.mp hn_max_mem).2 with ⟨⟨ℓ, β⟩, ⟨hℓ_nn, hℓ_neg⟩, hcard_eq⟩
  have hmax : ∀ p, Valid p → zcard p ≤ n_max := by
    intro p hp
    apply Finset.le_max'
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _)), p, hp, rfl⟩
  -- Step 3: show `Z = {v ∈ V | ℓ(v - x₀) + β = 0}` is nonempty
  let Z : Finset (Fin m → ℝ) := V.filter fun v => ℓ (v - x₀) + β = 0
  have hZne : Z.Nonempty := by
    by_contra hZe
    rw [Finset.not_nonempty_iff_eq_empty] at hZe
    obtain ⟨v_min, hv_minV, hv_min⟩ := Finset.exists_min_image V (fun v => ℓ (v - x₀) + β) hVne
    let c := ℓ (v_min - x₀) + β
    have hc_pos : 0 < c := by
      have hne : ℓ (v_min - x₀) + β ≠ 0 := by
        intro hz
        have : v_min ∈ Z := Finset.mem_filter.mpr ⟨hv_minV, hz⟩
        rw [hZe] at this; exact Finset.notMem_empty _ this
      exact lt_of_le_of_ne (hℓ_nn v_min hv_minV) (Ne.symm hne)
    have hval' : Valid (ℓ, β - c) := by
      refine ⟨fun v hv => ?_, by linarith⟩
      have := hv_min v hv; linarith
    have hge : 1 ≤ zcard (ℓ, β - c) := by
      apply Finset.card_pos.mpr
      refine ⟨v_min, Finset.mem_filter.mpr ⟨hv_minV, ?_⟩⟩
      simp [c]
    have h0 : n_max = 0 := by rw [← hcard_eq]; change Z.card = 0; rw [hZe]; rfl
    have := hmax (ℓ, β - c) hval'
    omega
  -- Step 4: show `∃ v ∈ V, ℓ(v - x₀) + β > 0`
  have hpos_ex : ∃ v ∈ V, 0 < ℓ (v - x₀) + β := by
    by_contra hall
    push Not at hall
    have hzero : ∀ v ∈ V, ℓ (v - x₀) + β = 0 :=
      fun v hv => le_antisymm (hall v hv) (hℓ_nn v hv)
    have hβ0 : β = 0 := by
      have := hzero x₀ hx₀V
      simpa using this
    have hℓ_van : ∀ w ∈ L, ℓ w = 0 := by
      intro w hwL
      have hmem := hV_span w hwL
      refine Submodule.span_induction (p := fun u _ => ℓ u = 0) ?_ (map_zero ℓ)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [map_smul, ha, smul_zero]) hmem
      rintro u ⟨v, hvV, rfl⟩
      have := hzero v hvV
      linarith
    have := hℓ_van (x - x₀) hxL
    linarith
  -- Step 5: show `spans_ker` via `LinearMap.exists_extend_of_notMem`
  have hspans : ∀ p₀ ∈ V, ℓ (p₀ - x₀) + β = 0 →
      ∀ w ∈ L, ℓ w = 0 →
        w ∈ Submodule.span ℝ { u : Fin m → ℝ | ∃ v ∈ V, ℓ (v - x₀) + β = 0 ∧ u = v - p₀ } := by
    intro p₀ hp₀V hp₀0 w₀ hw₀L hℓw₀
    by_contra hw₀_notU
    let U : Submodule ℝ (Fin m → ℝ) :=
      Submodule.span ℝ { u : Fin m → ℝ | ∃ v ∈ V, ℓ (v - x₀) + β = 0 ∧ u = v - p₀ }
    have hshift : ∀ y, ℓ (y - p₀) = ℓ (y - x₀) + β := by
      intro y
      have : y - x₀ = (y - p₀) + (p₀ - x₀) := by abel
      rw [this, map_add]; linarith
    have hℓU : ∀ u ∈ U, ℓ u = 0 := by
      intro u hu
      refine Submodule.span_induction (p := fun u _ => ℓ u = 0) ?_ (map_zero ℓ)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [map_smul, ha, smul_zero]) hu
      rintro u ⟨v, hvV, hv0, rfl⟩
      rw [hshift v, hv0]
    let Ux : Submodule ℝ (Fin m → ℝ) := U ⊔ (Submodule.span ℝ {x - p₀})
    have hw₀_notUx : w₀ ∉ Ux := by
      intro hmem
      rw [Submodule.mem_sup] at hmem
      rcases hmem with ⟨u, huU, z, hzS, hwEq⟩
      rw [Submodule.mem_span_singleton] at hzS
      rcases hzS with ⟨c, rfl⟩
      have h1 : ℓ w₀ = ℓ u + c * ℓ (x - p₀) := by
        rw [← hwEq, map_add, map_smul, smul_eq_mul]
      rw [hℓw₀, hℓU u huU, hshift x, zero_add] at h1
      have hc0 : c = 0 := by
        rcases mul_eq_zero.mp h1.symm with hc | hneg
        · exact hc
        · linarith
      rw [hc0, zero_smul, add_zero] at hwEq
      exact hw₀_notU (hwEq ▸ huU)
    obtain ⟨τ, hτUx, hτw₀⟩ := LinearMap.exists_extend_of_notMem (0 : Ux →ₗ[ℝ] ℝ) hw₀_notUx (1 : ℝ)
    have hτU : ∀ u ∈ U, τ u = 0 := by
      intro u hu
      have huUx : u ∈ Ux := Submodule.mem_sup_left hu
      have := LinearMap.congr_fun hτUx ⟨u, huUx⟩
      simpa using this
    have hτx : τ (x - p₀) = 0 := by
      have hxUx : x - p₀ ∈ Ux := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      have := LinearMap.congr_fun hτUx ⟨x - p₀, hxUx⟩
      simpa using this
    -- `τ` cannot vanish on all `{v - p₀ | v ∈ V}` because `{v - p₀ | v ∈ V}` spans `L` and `τ w₀ = 1`
    have hex_ne : ∃ v ∈ V, τ (v - p₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hτx₀ : τ (x₀ - p₀) = 0 := hall x₀ hx₀V
      have hτL : ∀ w ∈ L, τ w = 0 := by
        intro w hwL
        refine Submodule.span_induction (p := fun u _ => τ u = 0) ?_ (map_zero τ)
          (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
          (fun r a _ ha => by rw [map_smul, ha, smul_zero]) (hV_span w hwL)
        rintro u ⟨v, hvV, rfl⟩
        have : v - x₀ = (v - p₀) - (x₀ - p₀) := by abel
        rw [this, map_sub, hall v hvV, hτx₀, sub_zero]
      have := hτL w₀ hw₀L
      linarith
    -- Flip sign of `τ` if needed so `∃ v ∈ V, τ (v - p₀) < 0`
    have hex_neg : ∃ τ' : (Fin m → ℝ) →ₗ[ℝ] ℝ,
        (∀ u ∈ U, τ' u = 0) ∧ τ' (x - p₀) = 0 ∧ ∃ v ∈ V, τ' (v - p₀) < 0 := by
      rcases hex_ne with ⟨v, hvV, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨τ, hτU, hτx, v, hvV, hlt⟩
      · exact ⟨-τ, fun u hu => by simp [hτU u hu], by simp [hτx], v, hvV,
          by simp only [LinearMap.neg_apply]; linarith⟩
    rcases hex_neg with ⟨τ', hτ'U, hτ'x, v_neg, hv_negV, hv_neg_lt⟩
    let NegV : Finset (Fin m → ℝ) := V.filter fun v => τ' (v - p₀) < 0
    have hNegV_ne : NegV.Nonempty := ⟨v_neg, Finset.mem_filter.mpr ⟨hv_negV, hv_neg_lt⟩⟩
    obtain ⟨v_star, hv_star_mem, hv_star_min⟩ :=
      Finset.exists_min_image NegV (fun v => (ℓ (v - x₀) + β) / (-τ' (v - p₀))) hNegV_ne
    have hv_starV : v_star ∈ V := (Finset.mem_filter.mp hv_star_mem).1
    have hv_star_τ : τ' (v_star - p₀) < 0 := (Finset.mem_filter.mp hv_star_mem).2
    have hv_star_notZ : v_star ∉ Z := by
      intro hz
      have h0 : ℓ (v_star - x₀) + β = 0 := (Finset.mem_filter.mp hz).2
      have hu : v_star - p₀ ∈ U := Submodule.subset_span ⟨v_star, hv_starV, h0, rfl⟩
      have := hτ'U (v_star - p₀) hu
      linarith
    have hv_star_pos : 0 < ℓ (v_star - x₀) + β := by
      have hne : ℓ (v_star - x₀) + β ≠ 0 := by
        intro h0; exact hv_star_notZ (Finset.mem_filter.mpr ⟨hv_starV, h0⟩)
      exact lt_of_le_of_ne (hℓ_nn v_star hv_starV) (Ne.symm hne)
    let t_star : ℝ := (ℓ (v_star - x₀) + β) / (-τ' (v_star - p₀))
    have ht_star_pos : 0 < t_star := div_pos hv_star_pos (by linarith)
    let ℓ' : (Fin m → ℝ) →ₗ[ℝ] ℝ := ℓ + t_star • τ'
    let β' : ℝ := β - t_star * τ' (p₀ - x₀)
    have hEval' : ∀ y, ℓ' (y - x₀) + β' = (ℓ (y - x₀) + β) + t_star * τ' (y - p₀) := by
      intro y
      have h1 : y - x₀ = (y - p₀) + (p₀ - x₀) := by abel
      simp only [ℓ', β', LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [show τ' (y - x₀) = τ' (y - p₀) + τ' (p₀ - x₀) by rw [h1, map_add]]
      ring
    have hVal' : Valid (ℓ', β') := by
      refine ⟨fun v hvV => ?_, ?_⟩
      · rw [hEval' v]
        by_cases hneg : τ' (v - p₀) < 0
        · have hle := hv_star_min v (Finset.mem_filter.mpr ⟨hvV, hneg⟩)
          have hmul : t_star * (-τ' (v - p₀)) ≤ ℓ (v - x₀) + β := by
            have := (le_div_iff₀ (show 0 < -τ' (v - p₀) by linarith)).mp hle
            simpa [t_star] using this
          linarith
        · push Not at hneg
          have : 0 ≤ t_star * τ' (v - p₀) := mul_nonneg (le_of_lt ht_star_pos) hneg
          linarith [hℓ_nn v hvV]
      · rw [hEval' x, hτ'x, mul_zero, add_zero]
        exact hℓ_neg
    have hZ_ssub : Z ⊂ V.filter fun v => ℓ' (v - x₀) + β' = 0 := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨v_star, Finset.mem_filter.mpr ⟨hv_starV, ?_⟩, hv_star_notZ⟩
        rw [hEval' v_star]
        have hne : -τ' (v_star - p₀) ≠ 0 := by linarith
        have hmul : t_star * (-τ' (v_star - p₀)) = ℓ (v_star - x₀) + β :=
          div_mul_cancel₀ _ hne
        linarith
      · intro v hvZ
        have hvV := (Finset.mem_filter.mp hvZ).1
        have hv0 := (Finset.mem_filter.mp hvZ).2
        refine Finset.mem_filter.mpr ⟨hvV, ?_⟩
        rw [hEval' v, hv0, hτ'U (v - p₀) (Submodule.subset_span ⟨v, hvV, hv0, rfl⟩)]
        ring
    have hlt := Finset.card_lt_card hZ_ssub
    have hle := hmax (ℓ', β') hVal'
    change Z.card = n_max at hcard_eq
    change (V.filter fun v => ℓ' (v - x₀) + β' = 0).card ≤ n_max at hle
    omega
  refine ⟨ℓ, β, ⟨hℓ_nn, hpos_ex, ?_, hspans⟩, hℓ_neg⟩
  rcases hZne with ⟨p₀, hp₀Z⟩
  exact ⟨p₀, (Finset.mem_filter.mp hp₀Z).1, (Finset.mem_filter.mp hp₀Z).2⟩

/-- **Weyl's H-Description Splitting Coordinate Facets vs Omitted Facets:**
Given a finite generating set `V ⊆ ℝ^m` with `x₀ ∈ V`, direction space `L = span(V - x₀)`,
and the assumption that every coordinate `F : Fin m` is a facet functional of `(V, x₀, L)`,
there exist `k ≤ 2 ^ V.card` non-coordinate affine functionals `(ℓ_j, β_j)` such that:
1. `conv(V) = { x | x - x₀ ∈ L ∧ (∀ F, 0 ≤ x F) ∧ (∀ j, 0 ≤ ℓ_j (x - x₀) + β_j) }`,
2. For each `j`, `∃ v ∈ V, 0 < ℓ_j (v - x₀) + β_j`,
3. For each coordinate `F` and each `j`, `∃ v ∈ V, v F = 0 ∧ 0 < ℓ_j (v - x₀) + β_j`. -/
lemma exists_omitted_facets_of_coord_facets {m : ℕ} {V : Finset (Fin m → ℝ)}
    {x₀ : Fin m → ℝ} {L : Submodule ℝ (Fin m → ℝ)}
    (hx₀V : x₀ ∈ V)
    (hV_in : ∀ v ∈ V, v - x₀ ∈ L)
    (hV_span : ∀ w ∈ L, w ∈ Submodule.span ℝ { u : Fin m → ℝ | ∃ v ∈ V, u = v - x₀ })
    (hcoord_facet : ∀ F : Fin m,
      IsFacetFunctional V x₀ L (LinearMap.proj F) (x₀ F)) :
    ∃ (k : ℕ) (ℓ : Fin k → (Fin m → ℝ) →ₗ[ℝ] ℝ) (β : Fin k → ℝ),
      k ≤ 2 ^ V.card ∧
      (∀ x : Fin m → ℝ, x ∈ convexHull ℝ (V : Set (Fin m → ℝ)) ↔
        x - x₀ ∈ L ∧ (∀ F : Fin m, 0 ≤ x F) ∧ (∀ j : Fin k, 0 ≤ ℓ j (x - x₀) + β j)) ∧
      (∀ j : Fin k, ∃ v ∈ V, 0 < ℓ j (v - x₀) + β j) ∧
      (∀ F : Fin m, ∀ j : Fin k, ∃ v ∈ V, v F = 0 ∧ 0 < ℓ j (v - x₀) + β j) := by
  classical
  -- A subset `Z ⊆ V` is an omitted facet zero-set if it is the zero-set of some facet functional
  -- and does NOT contain any coordinate zero-set `{v ∈ V | v F = 0}`
  let coordZ : Fin m → Finset (Fin m → ℝ) := fun F => V.filter fun v => v F = 0
  let IsOmittedZ : Finset (Fin m → ℝ) → Prop := fun Z =>
    (∃ (ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ) (β : ℝ),
      IsFacetFunctional V x₀ L ℓ β ∧ Z = V.filter fun v => ℓ (v - x₀) + β = 0) ∧
    (∀ F : Fin m, ¬ coordZ F ⊆ Z)
  let omittedSet : Finset (Finset (Fin m → ℝ)) := V.powerset.filter IsOmittedZ
  have hcard_le : omittedSet.card ≤ 2 ^ V.card := by
    calc
      omittedSet.card ≤ V.powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ V.card := Finset.card_powerset V
  let k := omittedSet.card
  let eqv : Fin k ≃ { Z // Z ∈ omittedSet } := omittedSet.equivFin.symm
  have hpick : ∀ j : Fin k, ∃ p : ((Fin m → ℝ) →ₗ[ℝ] ℝ) × ℝ,
      IsFacetFunctional V x₀ L p.1 p.2 ∧
      (eqv j).1 = V.filter (fun v => p.1 (v - x₀) + p.2 = 0) := by
    intro j
    have hj := (Finset.mem_filter.mp (eqv j).2).2.1
    rcases hj with ⟨ℓ, β, hf, hZ⟩
    exact ⟨(ℓ, β), hf, hZ⟩
  choose f hf_facet hf_Z using hpick
  refine ⟨k, fun j => (f j).1, fun j => (f j).2, hcard_le, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      rw [convexHull_eq] at hx
      rcases hx with ⟨ι, t, w, z, hw0, hw1, hzV, rfl⟩
      have hcm : t.centerMass w z = ∑ a ∈ t, w a • z a := by
        simp [Finset.centerMass, hw1]
      refine ⟨?_, ?_, ?_⟩
      · rw [hcm]
        have hsub : (∑ a ∈ t, w a • z a) - x₀ = ∑ a ∈ t, w a • (z a - x₀) := by
          have : x₀ = ∑ a ∈ t, w a • x₀ := by rw [← Finset.sum_smul, hw1, one_smul]
          conv_lhs => rw [this]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by rw [smul_sub]
        rw [hsub]
        exact L.sum_mem fun a ha => L.smul_mem _ (hV_in (z a) (Finset.mem_coe.mp (hzV a ha)))
      · intro F
        rw [hcm, Finset.sum_apply]
        refine Finset.sum_nonneg fun a ha => ?_
        have hnn := (hcoord_facet F).nonneg_on (z a) (Finset.mem_coe.mp (hzV a ha))
        simp only [LinearMap.proj_apply, Pi.sub_apply, sub_add_cancel] at hnn
        exact mul_nonneg (hw0 a ha) hnn
      · intro j
        rw [hcm]
        have hsub : (∑ a ∈ t, w a • z a) - x₀ = ∑ a ∈ t, w a • (z a - x₀) := by
          have : x₀ = ∑ a ∈ t, w a • x₀ := by rw [← Finset.sum_smul, hw1, one_smul]
          conv_lhs => rw [this]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by rw [smul_sub]
        dsimp only
        rw [hsub, map_sum]
        have hβ : (f j).2 = ∑ a ∈ t, w a * (f j).2 := by rw [← Finset.sum_mul, hw1, one_mul]
        rw [hβ, ← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun a ha => ?_
        have hnn := (hf_facet j).nonneg_on (z a) (Finset.mem_coe.mp (hzV a ha))
        simp only [map_smul, smul_eq_mul]
        have : w a * (f j).1 (z a - x₀) + w a * (f j).2 = w a * ((f j).1 (z a - x₀) + (f j).2) := by
          ring
        rw [this]
        exact mul_nonneg (hw0 a ha) hnn
    · rintro ⟨hxL, hxcoord, hxomit⟩
      by_contra hxnot
      obtain ⟨ℓ, β, hf, hneg⟩ :=
        exists_facetFunctional_separating hx₀V hV_in hV_span hxL hxnot
      let Z := V.filter fun v => ℓ (v - x₀) + β = 0
      by_cases hcoord : ∃ F : Fin m, coordZ F ⊆ Z
      · rcases hcoord with ⟨F, hsub⟩
        have hsub' : ∀ v ∈ V, (LinearMap.proj F : (Fin m → ℝ) →ₗ[ℝ] ℝ) (v - x₀) + x₀ F = 0 →
            ℓ (v - x₀) + β = 0 := by
          intro v hvV hv0
          simp only [LinearMap.proj_apply, Pi.sub_apply, sub_add_cancel] at hv0
          have hvZ : v ∈ Z := hsub (Finset.mem_filter.mpr ⟨hvV, hv0⟩)
          exact (Finset.mem_filter.mp hvZ).2
        obtain ⟨α, hαpos, hmul⟩ :=
          facetFunctional_pos_multiple_of_same_zeros hV_in hV_span (hcoord_facet F) hf hsub'
        have hxEq := hmul x hxL
        simp only [LinearMap.proj_apply, Pi.sub_apply, sub_add_cancel] at hxEq
        have hnn : 0 ≤ α * x F := mul_nonneg (le_of_lt hαpos) (hxcoord F)
        linarith
      · push Not at hcoord
        have hZmem : Z ∈ omittedSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
            ⟨ℓ, β, hf, rfl⟩, hcoord⟩
        let j := eqv.symm ⟨Z, hZmem⟩
        have hZj : (eqv j).1 = Z := by simp [j]
        have hsub' : ∀ v ∈ V, (f j).1 (v - x₀) + (f j).2 = 0 → ℓ (v - x₀) + β = 0 := by
          intro v hvV hv0
          have : v ∈ (eqv j).1 := by rw [hf_Z j]; exact Finset.mem_filter.mpr ⟨hvV, hv0⟩
          rw [hZj] at this
          exact (Finset.mem_filter.mp this).2
        obtain ⟨α, hαpos, hmul⟩ :=
          facetFunctional_pos_multiple_of_same_zeros hV_in hV_span (hf_facet j) hf hsub'
        have hxEq := hmul x hxL
        have hnn : 0 ≤ α * ((f j).1 (x - x₀) + (f j).2) :=
          mul_nonneg (le_of_lt hαpos) (hxomit j)
        linarith
  · intro j
    exact (hf_facet j).pos_exists
  · intro F j
    have hnotSub : ¬ coordZ F ⊆ (eqv j).1 := (Finset.mem_filter.mp (eqv j).2).2.2 F
    rw [Finset.not_subset] at hnotSub
    rcases hnotSub with ⟨v, hvF, hvnot⟩
    have hvV : v ∈ V := (Finset.mem_filter.mp hvF).1
    have hvF0 : v F = 0 := (Finset.mem_filter.mp hvF).2
    have hvne0 : (f j).1 (v - x₀) + (f j).2 ≠ 0 := by
      intro h0
      apply hvnot
      rw [hf_Z j]
      exact Finset.mem_filter.mpr ⟨hvV, h0⟩
    exact ⟨v, hvV, hvF0, lt_of_le_of_ne ((hf_facet j).nonneg_on v hvV) (Ne.symm hvne0)⟩

/-!
## 4. Iterated Facet Wedge and Transfer Bounds
-/

/-- The `k`-fold facet wedge of `Q ⊆ ℝ^m` over `k` affine functionals `σ j x = ℓ j (x - x₀) + β j`:
`R = { (x, z) ∈ ℝ^{m + k} | x ∈ Q ∧ ∀ j, 0 ≤ z j ∧ z j ≤ σ j x }`. -/
def wedgeSet {m k : ℕ} (Q : Set (Fin m → ℝ)) (σ : Fin k → (Fin m → ℝ) → ℝ) :
    Set (Fin (m + k) → ℝ) :=
  { w | (fun i => w (Fin.castAdd k i)) ∈ Q ∧
        ∀ j : Fin k, 0 ≤ w (Fin.natAdd m j) ∧
                     w (Fin.natAdd m j) ≤ σ j (fun i => w (Fin.castAdd k i)) }

/-- The lifted vertices of the `k`-fold wedge from a generating set `V ⊆ ℝ^m`. -/
def wedgeLift {m k : ℕ} (σ : Fin k → (Fin m → ℝ) → ℝ) (v : Fin m → ℝ) (b : Fin k → Bool) :
    Fin (m + k) → ℝ :=
  Fin.append v (fun j => if b j then σ j v else 0)

/-- The `k`-fold wedge of a polytope `Q = conv(V)` over affine functionals nonnegative on `Q`
is again a polytope, equal to the convex hull of `{ wedgeLift σ v b | v ∈ V, b : Fin k → Bool }`. -/
lemma wedgeSet_eq_convexHull {m k : ℕ} {V : Finset (Fin m → ℝ)}
    {ℓ : Fin k → (Fin m → ℝ) →ₗ[ℝ] ℝ} {β : Fin k → ℝ}
    (hσ_nn : ∀ j, ∀ v ∈ V, 0 ≤ ℓ j v + β j) :
    let σ : Fin k → (Fin m → ℝ) → ℝ := fun j x => ℓ j x + β j
    wedgeSet (convexHull ℝ (V : Set (Fin m → ℝ))) σ =
      convexHull ℝ
        (((V ×ˢ (Finset.univ : Finset (Fin k → Bool))).image
          (fun p => wedgeLift σ p.1 p.2) : Finset (Fin (m + k) → ℝ)) :
          Set (Fin (m + k) → ℝ)) := by
  classical
  intro σ
  let S : Finset (Fin (m + k) → ℝ) :=
    (V ×ˢ (Finset.univ : Finset (Fin k → Bool))).image (fun p => wedgeLift σ p.1 p.2)
  have hσ_conv : ∀ j, ∀ x ∈ convexHull ℝ (V : Set (Fin m → ℝ)), 0 ≤ σ j x := by
    intro j x hx
    rw [convexHull_eq] at hx
    rcases hx with ⟨ι, t, w, z, hw0, hw1, hzV, rfl⟩
    simp only [σ, Finset.centerMass, hw1, inv_one, one_smul, map_sum, map_smul, smul_eq_mul]
    have hβ : β j = ∑ a ∈ t, w a * β j := by rw [← Finset.sum_mul, hw1, one_mul]
    rw [hβ, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun a ha => ?_
    have : w a * ℓ j (z a) + w a * β j = w a * (ℓ j (z a) + β j) := by ring
    rw [this]
    exact mul_nonneg (hw0 a ha) (hσ_nn j (z a) (Finset.mem_coe.mp (hzV a ha)))
  apply Set.Subset.antisymm
  · intro w hw
    let x : Fin m → ℝ := fun i => w (Fin.castAdd k i)
    let z : Fin k → ℝ := fun j => w (Fin.natAdd m j)
    have hxQ : x ∈ convexHull ℝ (V : Set (Fin m → ℝ)) := hw.1
    have hz : ∀ j, 0 ≤ z j ∧ z j ≤ σ j x := hw.2
    -- Define `α j ∈ [0, 1]` with `z j = α j * σ j x`
    let α : Fin k → ℝ := fun j => if σ j x = 0 then 0 else z j / σ j x
    have hα0 : ∀ j, 0 ≤ α j := by
      intro j; simp only [α]; split_ifs with h
      · exact le_rfl
      · exact div_nonneg (hz j).1 (hσ_conv j x hxQ)
    have hα1 : ∀ j, α j ≤ 1 := by
      intro j; simp only [α]; split_ifs with h
      · norm_num
      · have hpos : 0 < σ j x := lt_of_le_of_ne (hσ_conv j x hxQ) (Ne.symm h)
        exact (div_le_one hpos).mpr (hz j).2
    have hz_eq : ∀ j, z j = α j * σ j x := by
      intro j; simp only [α]; split_ifs with h
      · have h1 := (hz j).1; have h2 := (hz j).2; linarith
      · rw [div_mul_cancel₀ _ h]
    -- Product Bernoulli weights over `b : Fin k → Bool`
    let pb : (Fin k → Bool) → ℝ := fun b => ∏ j : Fin k, if b j then α j else 1 - α j
    have hpb_nn : ∀ b, 0 ≤ pb b := fun b =>
      Finset.prod_nonneg fun j _ => by split_ifs <;> linarith [hα0 j, hα1 j]
    have hpb_sum : ∑ b : Fin k → Bool, pb b = 1 := by
      have h := Fintype.prod_sum (fun (j : Fin k) (c : Bool) => if c then α j else 1 - α j)
      simpa [pb, Fintype.sum_bool] using h.symm
    have hpb_marg : ∀ j₀ : Fin k,
        ∑ b : Fin k → Bool, pb b * (if b j₀ then (1 : ℝ) else 0) = α j₀ := by
      intro j₀
      let F : Fin k → Bool → ℝ := fun j c =>
        if j = j₀ then (if c then α j else 0) else (if c then α j else 1 - α j)
      have hterm : ∀ b : Fin k → Bool,
          pb b * (if b j₀ then (1 : ℝ) else 0) = ∏ j : Fin k, F j (b j) := by
        intro b
        by_cases hbj : b j₀ = true
        · simp only [hbj, ↓reduceIte, mul_one, pb]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j = j₀
          · subst hj; simp [F, hbj]
          · simp [F, hj]
        · have hbf : b j₀ = false := Bool.eq_false_iff.mpr hbj
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, mul_zero]
          symm
          apply Finset.prod_eq_zero (Finset.mem_univ j₀)
          simp [F, hbf]
      simp_rw [hterm]
      rw [← Fintype.prod_sum]
      calc
        ∏ j : Fin k, ∑ c : Bool, F j c
            = ∏ j : Fin k, (if j = j₀ then α j₀ else 1) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              by_cases hj : j = j₀
              · subst hj; simp [F, Fintype.sum_bool]
              · simp [F, hj, Fintype.sum_bool]
        _ = α j₀ := by simp
    -- Write `x` as a convex combination of `V`
    rw [convexHull_eq] at hxQ ⊢
    rcases hxQ with ⟨ι, t, wt, pts, hwt0, hwt1, hptsV, hxEq⟩
    refine ⟨ι × (Fin k → Bool), t ×ˢ Finset.univ,
      fun p => wt p.1 * pb p.2,
      fun p => wedgeLift σ (pts p.1) p.2,
      ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact mul_nonneg (hwt0 p.1 (Finset.mem_product.mp hp).1) (hpb_nn p.2)
    · rw [Finset.sum_product, ← Finset.sum_mul_sum, hwt1, hpb_sum, mul_one]
    · intro p hp
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(pts p.1, p.2), ?_, rfl⟩)
      exact Finset.mem_product.mpr ⟨Finset.mem_coe.mp (hptsV p.1 (Finset.mem_product.mp hp).1),
        Finset.mem_univ _⟩
    · have hsum1 : ∑ p ∈ t ×ˢ (Finset.univ : Finset (Fin k → Bool)), wt p.1 * pb p.2 = 1 := by
        rw [Finset.sum_product, ← Finset.sum_mul_sum, hwt1, hpb_sum, mul_one]
      have hxcm : x = ∑ a ∈ t, wt a • pts a := by
        simpa [Finset.centerMass, hwt1] using hxEq.symm
      ext idx
      simp only [Finset.centerMass, hsum1, inv_one, one_smul, one_mul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_product]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp only [wedgeLift, Fin.append_left]
        calc
          ∑ a ∈ t, ∑ b : Fin k → Bool, wt a * pb b * pts a i
              = ∑ a ∈ t, (∑ b : Fin k → Bool, pb b) * (wt a * pts a i) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ a ∈ t, wt a * pts a i := by simp [hpb_sum]
          _ = w (Fin.castAdd k i) := by
                have := congrFun hxcm i
                simpa [x, Finset.sum_apply] using this.symm
      · simp only [wedgeLift, Fin.append_right]
        have hσx : σ j x = ∑ a ∈ t, wt a * σ j (pts a) := by
          rw [hxcm]
          dsimp only [σ]
          rw [map_sum]
          have hβ : β j = ∑ a ∈ t, wt a * β j := by rw [← Finset.sum_mul, hwt1, one_mul]
          conv_lhs => rw [hβ]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by simp [map_smul]; ring
        calc
          ∑ a ∈ t, ∑ b : Fin k → Bool, wt a * pb b * (if b j then σ j (pts a) else 0)
              = ∑ a ∈ t, (∑ b : Fin k → Bool, pb b * (if b j then (1 : ℝ) else 0)) *
                  (wt a * σ j (pts a)) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
          _ = ∑ a ∈ t, α j * (wt a * σ j (pts a)) := by
                refine Finset.sum_congr rfl fun a _ => by rw [hpb_marg j]
          _ = α j * ∑ a ∈ t, wt a * σ j (pts a) := by rw [← Finset.mul_sum]
          _ = α j * σ j x := by rw [hσx]
          _ = w (Fin.natAdd m j) := (hz_eq j).symm
  · apply convexHull_min
    · intro w hw
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨⟨v, b⟩, hvb, rfl⟩
      have hvV : v ∈ V := (Finset.mem_product.mp hvb).1
      refine ⟨?_, fun j => ?_⟩
      · convert subset_convexHull ℝ (V : Set _) (Finset.mem_coe.mpr hvV) using 1
        ext i; simp [wedgeLift, Fin.append_left]
      · have hleft : (fun i => wedgeLift σ v b (Fin.castAdd k i)) = v := by
          ext i; simp [wedgeLift, Fin.append_left]
        rw [hleft]
        simp only [wedgeLift, Fin.append_right]
        have hnn := hσ_nn j v hvV
        split_ifs <;> exact ⟨by linarith, by linarith⟩
    · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      have hconvQ : Convex ℝ (convexHull ℝ (V : Set (Fin m → ℝ))) := convex_convexHull ℝ _
      refine ⟨hconvQ hw₁.1 hw₂.1 ha hb hab, fun j => ?_⟩
      have h1 := hw₁.2 j; have h2 := hw₂.2 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have haff : σ j (fun i => a * w₁ (Fin.castAdd k i) + b * w₂ (Fin.castAdd k i)) =
          a * σ j (fun i => w₁ (Fin.castAdd k i)) + b * σ j (fun i => w₂ (Fin.castAdd k i)) := by
        have hlin : (fun i => a * w₁ (Fin.castAdd k i) + b * w₂ (Fin.castAdd k i)) =
            a • (fun i => w₁ (Fin.castAdd k i)) + b • (fun i => w₂ (Fin.castAdd k i)) := rfl
        rw [hlin]
        simp only [σ, map_add, map_smul, smul_eq_mul]
        calc
          a * ℓ j (fun i => w₁ (Fin.castAdd k i)) + b * ℓ j (fun i => w₂ (Fin.castAdd k i)) + β j
              = a * ℓ j (fun i => w₁ (Fin.castAdd k i)) + b * ℓ j (fun i => w₂ (Fin.castAdd k i)) +
                  (a + b) * β j := by rw [hab, one_mul]
          _ = a * (ℓ j (fun i => w₁ (Fin.castAdd k i)) + β j) +
                b * (ℓ j (fun i => w₂ (Fin.castAdd k i)) + β j) := by ring
      rw [haff]
      exact ⟨by nlinarith, by nlinarith⟩

/-- **Wedge Transfer Upper Bound (Extended Formulation Construction):**
If `Q = conv(V) = { x | x - x₀ ∈ L ∧ (∀ F, 0 ≤ x F) ∧ (∀ j, 0 ≤ σ j x) }` and the coordinate
matrix `M(F, v) = v F` has a nonnegative factorization of size `r`, then `wedgeSet Q σ` admits
an extended formulation of size `r + 2 * k`. -/
lemma hasExtendedFormulation_wedge {m k r : ℕ} {C : Type*} [Fintype C]
    {verts : C → (Fin m → ℝ)} {x₀ : Fin m → ℝ} {L : Submodule ℝ (Fin m → ℝ)}
    {ℓ : Fin k → (Fin m → ℝ) →ₗ[ℝ] ℝ} {β : Fin k → ℝ}
    {Q : Set (Fin m → ℝ)}
    (hQ_V : Q = convexHull ℝ (Set.range verts))
    (hQ_H : ∀ x : Fin m → ℝ, x ∈ Q ↔
      x - x₀ ∈ L ∧ (∀ F : Fin m, 0 ≤ x F) ∧ (∀ j : Fin k, 0 ≤ ℓ j x + β j))
    (hfac : HasNonnegFactorization (fun (F : Fin m) (c : C) => verts c F) r) :
    HasExtendedFormulation (wedgeSet Q (fun j x => ℓ j x + β j)) (r + 2 * k) := by
  classical
  let σ : Fin k → (Fin m → ℝ) → ℝ := fun j x => ℓ j x + β j
  rcases hfac with ⟨g, lam, hg, hlam, hrep⟩
  -- Represent `L` as the kernel of a finite linear system `E_L w = 0` (`E_L : Matrix (Fin q) (Fin m) ℝ`)
  -- Since `L ≤ Fin m → ℝ` has a complementary subspace or finite-dim quotient:
  let fQ : (Fin m → ℝ) →ₗ[ℝ] ((Fin m → ℝ) ⧸ L) := Submodule.mkQ L
  let q := Module.finrank ℝ ((Fin m → ℝ) ⧸ L)
  let eqvQ : ((Fin m → ℝ) ⧸ L) ≃ₗ[ℝ] (Fin q → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [q])
  let E_L : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ) := eqvQ.toLinearMap.comp fQ
  have hEL_ker : ∀ w : Fin m → ℝ, E_L w = 0 ↔ w ∈ L := by
    intro w
    constructor
    · intro h
      have h1 : fQ w = 0 := eqvQ.injective (by simpa [E_L] using h)
      exact (Submodule.Quotient.mk_eq_zero L).mp h1
    · intro hw
      have h1 : fQ w = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hw
      simp [E_L, h1]
  -- Variables: `y = (x, z, u) ∈ Fin (m + k + r) → ℝ`
  -- Equations (`q + m` total): `E_L (x - x₀) = 0` and `x F - ∑ s, u s * g s F = 0`
  -- Inequalities (`r + k + k = r + 2k` total): `-u s ≤ 0`, `-z j ≤ 0`, `z j - ℓ j x ≤ β j`
  let e := m + k + r
  let eqs := q + m
  let getX : (Fin e → ℝ) → (Fin m → ℝ) := fun y i => y (Fin.castAdd r (Fin.castAdd k i))
  let getZ : (Fin e → ℝ) → (Fin k → ℝ) := fun y j => y (Fin.castAdd r (Fin.natAdd m j))
  let getU : (Fin e → ℝ) → (Fin r → ℝ) := fun y s => y (Fin.natAdd (m + k) s)
  let E_mat : Matrix (Fin eqs) (Fin e) ℝ :=
    Matrix.of fun row col =>
      Fin.addCases
        (fun i => Fin.addCases
          (fun col1 => Fin.addCases (fun a => E_L (Pi.single a 1) i) (fun _ => 0) col1)
          (fun _ => 0) col)
        (fun F => Fin.addCases
          (fun col1 => Fin.addCases (fun a => if a = F then (1 : ℝ) else 0) (fun _ => 0) col1)
          (fun s => -g s F) col) row
  let b_vec : Fin eqs → ℝ := Fin.append (fun i => E_L x₀ i) (fun _ => 0)
  let A_mat : Matrix (Fin (r + (k + k))) (Fin e) ℝ :=
    Matrix.of fun row col =>
      Fin.addCases
        (fun s => Fin.addCases (fun _ => 0) (fun s' => if s' = s then (-1 : ℝ) else 0) col)
        (fun row2 => Fin.addCases
          (fun j => Fin.addCases
            (fun col1 => Fin.addCases (fun _ => 0) (fun j' => if j' = j then (-1 : ℝ) else 0) col1)
            (fun _ => 0) col)
          (fun j => Fin.addCases
            (fun col1 => Fin.addCases
              (fun a => -ℓ j (Pi.single a 1))
              (fun j' => if j' = j then (1 : ℝ) else 0) col1)
            (fun _ => 0) col) row2) row
  let c_vec : Fin (r + (k + k)) → ℝ :=
    Fin.append (fun _ => (0 : ℝ)) (Fin.append (fun _ => (0 : ℝ)) β)
  let π : (Fin e → ℝ) →ₗ[ℝ] (Fin (m + k) → ℝ) :=
    { toFun := fun y idx => y (Fin.castAdd r idx)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Helper evaluation identities
  have hEL_eval : ∀ x : Fin m → ℝ, ∀ i : Fin q,
      ∑ a : Fin m, E_L (Pi.single a 1) i * x a = E_L x i := by
    intro x i
    have hx : x = ∑ a : Fin m, x a • Pi.single a (1 : ℝ) := by
      ext F; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    simp [map_sum, map_smul, Finset.sum_apply, mul_comm]
  have hℓ_eval : ∀ (j : Fin k) (x : Fin m → ℝ),
      ∑ a : Fin m, (-ℓ j (Pi.single a 1)) * x a = -ℓ j x := by
    intro j x
    have hx : x = ∑ a : Fin m, x a • Pi.single a (1 : ℝ) := by
      ext F; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    simp [map_sum, map_smul, Finset.sum_neg_distrib, neg_mul, mul_comm]
  have hE_iff : ∀ y : Fin e → ℝ,
      E_mat.mulVec y = b_vec ↔
        getX y - x₀ ∈ L ∧ ∀ F : Fin m, getX y F = ∑ s : Fin r, getU y s * g s F := by
    intro y
    have hE_left : ∀ i : Fin q, (E_mat.mulVec y) (Fin.castAdd m i) = E_L (getX y) i := by
      intro i
      simp only [E_mat, Matrix.mulVec, dotProduct, Matrix.of_apply, e, Fin.sum_univ_add,
        Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero]
      exact hEL_eval (getX y) i
    have hE_right : ∀ F : Fin m,
        (E_mat.mulVec y) (Fin.natAdd q F) = getX y F - ∑ s : Fin r, getU y s * g s F := by
      intro F
      simp only [E_mat, Matrix.mulVec, dotProduct, Matrix.of_apply, e, Fin.sum_univ_add,
        Fin.addCases_left, Fin.addCases_right, ite_mul, one_mul, zero_mul, Finset.sum_const_zero,
        add_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
      have hcomm : ∑ s : Fin r, g s F * getU y s = ∑ s : Fin r, getU y s * g s F :=
        Finset.sum_congr rfl fun s _ => mul_comm _ _
      change getX y F + -∑ s : Fin r, g s F * getU y s = _
      linarith
    constructor
    · intro hE
      constructor
      · rw [← hEL_ker, map_sub]
        ext i
        have hi := congrFun hE (Fin.castAdd m i)
        rw [hE_left i] at hi
        simp only [b_vec, Fin.append_left] at hi
        simp [Pi.sub_apply, hi]
      · intro F
        have hF := congrFun hE (Fin.natAdd q F)
        rw [hE_right F] at hF
        simp only [b_vec, Fin.append_right] at hF
        linarith
    · rintro ⟨hL, hxEq⟩
      ext row
      refine Fin.addCases (fun i => ?_) (fun F => ?_) row
      · rw [hE_left i]
        simp only [b_vec, Fin.append_left]
        have h0 := congrFun ((hEL_ker _).mpr hL) i
        simp only [map_sub, Pi.sub_apply, Pi.zero_apply] at h0
        linarith
      · rw [hE_right F]
        simp only [b_vec, Fin.append_right]
        linarith [hxEq F]
  have hA_iff : ∀ y : Fin e → ℝ,
      (∀ idx : Fin (r + (k + k)), (A_mat.mulVec y) idx ≤ c_vec idx) ↔
        (∀ s : Fin r, 0 ≤ getU y s) ∧
        (∀ j : Fin k, 0 ≤ getZ y j ∧ getZ y j ≤ σ j (getX y)) := by
    intro y
    have hA1 : ∀ s : Fin r, (A_mat.mulVec y) (Fin.castAdd (k + k) s) = -getU y s := by
      intro s
      simp only [A_mat, Matrix.mulVec, dotProduct, Matrix.of_apply, e, Fin.sum_univ_add,
        Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add,
        ite_mul, neg_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    have hA2 : ∀ j : Fin k, (A_mat.mulVec y) (Fin.natAdd r (Fin.castAdd k j)) = -getZ y j := by
      intro j
      simp only [A_mat, Matrix.mulVec, dotProduct, Matrix.of_apply, e, Fin.sum_univ_add,
        Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
        ite_mul, neg_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    have hA3 : ∀ j : Fin k, (A_mat.mulVec y) (Fin.natAdd r (Fin.natAdd k j)) = -ℓ j (getX y) + getZ y j := by
      intro j
      simp only [A_mat, Matrix.mulVec, dotProduct, Matrix.of_apply, e, Fin.sum_univ_add,
        Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero,
        ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hℓ_eval j (getX y)]
    constructor
    · intro hA
      refine ⟨fun s => ?_, fun j => ⟨?_, ?_⟩⟩
      · have hs := hA (Fin.castAdd (k + k) s); rw [hA1 s] at hs
        simp only [c_vec, Fin.append_left] at hs; linarith
      · have hj := hA (Fin.natAdd r (Fin.castAdd k j)); rw [hA2 j] at hj
        simp only [c_vec, Fin.append_right, Fin.append_left] at hj; linarith
      · have hj := hA (Fin.natAdd r (Fin.natAdd k j)); rw [hA3 j] at hj
        simp only [c_vec, Fin.append_right] at hj; simp only [σ]; linarith
    · rintro ⟨hu, hz⟩ idx
      refine Fin.addCases (fun s => ?_) (fun row2 => Fin.addCases (fun j => ?_) (fun j => ?_) row2) idx
      · rw [hA1 s]; simp only [c_vec, Fin.append_left]; linarith [hu s]
      · rw [hA2 j]; simp only [c_vec, Fin.append_right, Fin.append_left]; linarith [(hz j).1]
      · rw [hA3 j]; simp only [c_vec, Fin.append_right]
        have := (hz j).2; simp only [σ] at this; linarith
  have h2k : r + 2 * k = r + (k + k) := by omega
  rw [h2k]
  refine ⟨e, eqs, E_mat, b_vec, A_mat, c_vec, π, ?_⟩
  ext w
  constructor
  · rintro ⟨hxQ, hz⟩
    let x : Fin m → ℝ := fun i => w (Fin.castAdd k i)
    let z : Fin k → ℝ := fun j => w (Fin.natAdd m j)
    -- Express `x ∈ conv(range verts)` to get `u ≥ 0` with `x F = ∑ s, u s * g s F`
    have hxH := (hQ_H x).mp hxQ
    rw [hQ_V, convexHull_eq] at hxQ
    rcases hxQ with ⟨ι, t, wt, pts, hwt0, hwt1, hpts, hxEq⟩
    have hne : t.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hwt1
    rcases hne with ⟨a0, ha0⟩
    have hchoose : ∀ a ∈ t, ∃ c : C, verts c = pts a := fun a ha => hpts a ha
    let colOf : ι → C := fun a =>
      if h : a ∈ t then Classical.choose (hchoose a h)
      else Classical.choose (hchoose a0 ha0)
    let u : Fin r → ℝ := fun s => ∑ a ∈ t, wt a * lam (colOf a) s
    let y : Fin e → ℝ := Fin.append w u
    have hyX : getX y = x := by ext i; simp [getX, y, x, Fin.append_left]
    have hyZ : getZ y = z := by ext j; simp [getZ, y, z, Fin.append_left]
    have hyU : getU y = u := by ext s; simp [getU, y, Fin.append_right]
    refine ⟨y, ⟨?_, ?_⟩, ?_⟩
    · rw [hE_iff, hyX, hyU]
      refine ⟨hxH.1, fun F => ?_⟩
      have hxF : x F = ∑ a ∈ t, wt a * pts a F := by
        have := congrFun hxEq F
        simpa [Finset.centerMass, hwt1, x] using this.symm
      rw [hxF]
      calc
        ∑ a ∈ t, wt a * pts a F
            = ∑ a ∈ t, wt a * (∑ s : Fin r, lam (colOf a) s * g s F) := by
              refine Finset.sum_congr rfl fun a ha => ?_
              have hcol : verts (colOf a) = pts a := by
                simp only [colOf, ha, ↓reduceDIte]
                exact Classical.choose_spec (hchoose a ha)
              have hrep' := hrep (colOf a) F
              dsimp only at hrep'
              rw [← hcol, hrep']
        _ = ∑ s : Fin r, (∑ a ∈ t, wt a * lam (colOf a) s) * g s F := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
    · rw [hA_iff, hyX, hyZ, hyU]
      exact ⟨fun s => Finset.sum_nonneg fun a ha => mul_nonneg (hwt0 a ha) (hlam _ _), hz⟩
    · ext idx; simp [π, y, Fin.append_left]
  · rintro ⟨y, ⟨hE, hA⟩, rfl⟩
    rw [hE_iff] at hE
    rw [hA_iff] at hA
    have hπX : (fun i => π y (Fin.castAdd k i)) = getX y := rfl
    have hπZ : (fun j => π y (Fin.natAdd m j)) = getZ y := rfl
    refine ⟨?_, ?_⟩
    · rw [hπX, hQ_H]
      refine ⟨hE.1, fun F => ?_, fun j => by linarith [(hA.2 j).1, (hA.2 j).2]⟩
      rw [hE.2 F]
      exact Finset.sum_nonneg fun s _ => mul_nonneg (hA.1 s) (hg s F)
    · exact hA.2

lemma xc_wedge_le {m k r : ℕ} {C : Type*} [Fintype C]
    {verts : C → (Fin m → ℝ)} {x₀ : Fin m → ℝ} {L : Submodule ℝ (Fin m → ℝ)}
    {ℓ : Fin k → (Fin m → ℝ) →ₗ[ℝ] ℝ} {β : Fin k → ℝ}
    {Q : Set (Fin m → ℝ)}
    (hQ_V : Q = convexHull ℝ (Set.range verts))
    (hQ_H : ∀ x : Fin m → ℝ, x ∈ Q ↔
      x - x₀ ∈ L ∧ (∀ F : Fin m, 0 ≤ x F) ∧ (∀ j : Fin k, 0 ≤ ℓ j x + β j))
    (hfac : HasNonnegFactorization (fun (F : Fin m) (c : C) => verts c F) r) :
    xc (wedgeSet Q (fun j x => ℓ j x + β j)) ≤ r + 2 * k :=
  Nat.sInf_le (hasExtendedFormulation_wedge hQ_V hQ_H hfac)

/-- **Wedge Transfer Upper Bound (Cartesian Square):**
If `Q = conv(V) = { x | x - x₀ ∈ L ∧ (∀ F, 0 ≤ x F) ∧ (∀ j, 0 ≤ σ j x) }` and the 1-product
`M ⊗₁ M` has a nonnegative factorization of size `r₂`, then
`xc(prodSet (wedgeSet Q σ) (wedgeSet Q σ)) ≤ r₂ + 4k`. -/
lemma xc_wedge_sq_le {m k r₂ : ℕ} {C : Type*} [Fintype C]
    {verts : C → (Fin m → ℝ)} {x₀ : Fin m → ℝ} {L : Submodule ℝ (Fin m → ℝ)}
    {ℓ : Fin k → (Fin m → ℝ) →ₗ[ℝ] ℝ} {β : Fin k → ℝ}
    {Q : Set (Fin m → ℝ)}
    (hQ_V : Q = convexHull ℝ (Set.range verts))
    (hQ_H : ∀ x : Fin m → ℝ, x ∈ Q ↔
      x - x₀ ∈ L ∧ (∀ F : Fin m, 0 ≤ x F) ∧ (∀ j : Fin k, 0 ≤ ℓ j x + β j))
    (hfac : HasNonnegFactorization
      (oneProd (fun (F : Fin m) (c : C) => verts c F)
               (fun (F : Fin m) (c : C) => verts c F)) r₂) :
    xc (prodSet (wedgeSet Q (fun j x => ℓ j x + β j))
                (wedgeSet Q (fun j x => ℓ j x + β j))) ≤ r₂ + 4 * k := by
  classical
  -- Reduce to `xc_wedge_le` applied to `Q × Q` with `2k` omitted facets!
  let σ : Fin k → (Fin m → ℝ) → ℝ := fun j x => ℓ j x + β j
  -- Rewrite `prodSet (wedgeSet Q σ) (wedgeSet Q σ)` via an explicit linear coordinate permutation
  -- from `wedgeSet (prodSet Q Q) σ₂` where `σ₂` has `k + k` functionals!
  let Q₂ : Set (Fin (m + m) → ℝ) := prodSet Q Q
  let verts₂ : C × C → (Fin (m + m) → ℝ) := fun p => Fin.append (verts p.1) (verts p.2)
  let x₀₂ : Fin (m + m) → ℝ := Fin.append x₀ x₀
  let L₂ : Submodule ℝ (Fin (m + m) → ℝ) :=
    { carrier := { w | (fun i => w (Fin.castAdd m i)) ∈ L ∧ (fun i => w (Fin.natAdd m i)) ∈ L }
      add_mem' := fun ha hb => ⟨L.add_mem ha.1 hb.1, L.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨L.zero_mem, L.zero_mem⟩
      smul_mem' := fun c _ hx => ⟨L.smul_mem c hx.1, L.smul_mem c hx.2⟩ }
  let pL : (Fin (m + m) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w i => w (Fin.castAdd m i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let pR : (Fin (m + m) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w i => w (Fin.natAdd m i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ℓ₂ : Fin (k + k) → (Fin (m + m) → ℝ) →ₗ[ℝ] ℝ :=
    Fin.addCases (fun j => (ℓ j).comp pL) (fun j => (ℓ j).comp pR)
  let β₂ : Fin (k + k) → ℝ := Fin.append β β
  -- Verify `Q₂ = convexHull ℝ (range verts₂)`
  have hQ₂_V : Q₂ = convexHull ℝ (Set.range verts₂) := by
    apply Set.Subset.antisymm
    · rintro w ⟨hw₁, hw₂⟩
      rw [hQ_V, convexHull_eq] at hw₁ hw₂
      rcases hw₁ with ⟨ι₁, t₁, α₁, z₁, hα₁0, hα₁1, hz₁, hEq₁⟩
      rcases hw₂ with ⟨ι₂, t₂, α₂, z₂, hα₂0, hα₂1, hz₂, hEq₂⟩
      rw [convexHull_eq]
      refine ⟨ι₁ × ι₂, t₁ ×ˢ t₂, fun p => α₁ p.1 * α₂ p.2,
        fun p => Fin.append (z₁ p.1) (z₂ p.2),
        fun p hp => mul_nonneg (hα₁0 p.1 (Finset.mem_product.mp hp).1)
          (hα₂0 p.2 (Finset.mem_product.mp hp).2),
        by rw [Finset.sum_product, ← Finset.sum_mul_sum, hα₁1, hα₂1, mul_one],
        fun p hp => ?_, ?_⟩
      · rcases hz₁ p.1 (Finset.mem_product.mp hp).1 with ⟨c₁, hc₁⟩
        rcases hz₂ p.2 (Finset.mem_product.mp hp).2 with ⟨c₂, hc₂⟩
        exact ⟨(c₁, c₂), by simp [verts₂, hc₁, hc₂]⟩
      · have hsum1 : ∑ p ∈ t₁ ×ˢ t₂, α₁ p.1 * α₂ p.2 = 1 := by
          rw [Finset.sum_product, ← Finset.sum_mul_sum, hα₁1, hα₂1, mul_one]
        ext idx
        refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
        · have hi := congrFun hEq₁ i
          simp only [Finset.centerMass, hsum1, hα₁1, inv_one, one_smul, one_mul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Fin.append_left] at hi ⊢
          rw [Finset.sum_product]
          calc
            ∑ x ∈ t₁, ∑ y ∈ t₂, α₁ x * α₂ y * z₁ x i
                = ∑ x ∈ t₁, (∑ y ∈ t₂, α₂ y) * (α₁ x * z₁ x i) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
            _ = ∑ x ∈ t₁, α₁ x * z₁ x i := by simp [hα₂1]
            _ = w (Fin.castAdd m i) := hi
        · have hi := congrFun hEq₂ i
          simp only [Finset.centerMass, hsum1, hα₂1, inv_one, one_smul, one_mul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Fin.append_right] at hi ⊢
          rw [Finset.sum_product]
          calc
            ∑ x ∈ t₁, ∑ y ∈ t₂, α₁ x * α₂ y * z₂ y i
                = (∑ x ∈ t₁, α₁ x) * ∑ y ∈ t₂, α₂ y * z₂ y i := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
            _ = ∑ y ∈ t₂, α₂ y * z₂ y i := by simp [hα₁1]
            _ = w (Fin.natAdd m i) := hi
    · apply convexHull_min
      · rintro _ ⟨⟨c₁, c₂⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [hQ_V]; convert subset_convexHull ℝ (Set.range verts) ⟨c₁, rfl⟩ using 1
          ext i; simp only [verts₂, Fin.append_left]
        · rw [hQ_V]; convert subset_convexHull ℝ (Set.range verts) ⟨c₂, rfl⟩ using 1
          ext i; simp only [verts₂, Fin.append_right]
      · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
        have hconv : Convex ℝ Q := by rw [hQ_V]; exact convex_convexHull ℝ _
        exact ⟨hconv hw₁.1 hw₂.1 ha hb hab, hconv hw₁.2 hw₂.2 ha hb hab⟩
  -- Verify H-description of `Q₂`
  have hQ₂_H : ∀ w : Fin (m + m) → ℝ, w ∈ Q₂ ↔
      w - x₀₂ ∈ L₂ ∧ (∀ F : Fin (m + m), 0 ≤ w F) ∧ (∀ j : Fin (k + k), 0 ≤ ℓ₂ j w + β₂ j) := by
    intro w
    rw [show w ∈ Q₂ ↔ (fun i => w (Fin.castAdd m i)) ∈ Q ∧ (fun i => w (Fin.natAdd m i)) ∈ Q from Iff.rfl]
    rw [hQ_H, hQ_H]
    constructor
    · rintro ⟨⟨hL1, hc1, hσ1⟩, ⟨hL2, hc2, hσ2⟩⟩
      refine ⟨⟨?_, ?_⟩, fun F => Fin.addCases (fun i => hc1 i) (fun i => hc2 i) F,
        fun j => Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j⟩
      · convert hL1 using 1; ext i; simp only [Pi.sub_apply, x₀₂, Fin.append_left]
      · convert hL2 using 1; ext i; simp only [Pi.sub_apply, x₀₂, Fin.append_right]
      · simp only [ℓ₂, β₂, pL, Fin.addCases_left, Fin.append_left, LinearMap.comp_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        exact hσ1 j1
      · simp only [ℓ₂, β₂, pR, Fin.addCases_right, Fin.append_right, LinearMap.comp_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        exact hσ2 j2
    · rintro ⟨⟨hL1, hL2⟩, hc, hσ⟩
      refine ⟨⟨?_, fun i => hc (Fin.castAdd m i), fun j => ?_⟩,
              ⟨?_, fun i => hc (Fin.natAdd m i), fun j => ?_⟩⟩
      · convert hL1 using 1; ext i; simp only [Pi.sub_apply, x₀₂, Fin.append_left]
      · have h1 := hσ (Fin.castAdd k j)
        simp only [ℓ₂, β₂, pL, Fin.addCases_left, Fin.append_left, LinearMap.comp_apply,
          LinearMap.coe_mk, AddHom.coe_mk] at h1
        exact h1
      · convert hL2 using 1; ext i; simp only [Pi.sub_apply, x₀₂, Fin.append_right]
      · have h2 := hσ (Fin.natAdd k j)
        simp only [ℓ₂, β₂, pR, Fin.addCases_right, Fin.append_right, LinearMap.comp_apply,
          LinearMap.coe_mk, AddHom.coe_mk] at h2
        exact h2
  -- Relabel `hfac` to `(fun (F : Fin (m + m)) (c : C × C) => verts₂ c F)`
  have hfac₂ : HasNonnegFactorization (fun (F : Fin (m + m)) (c : C × C) => verts₂ c F) r₂ := by
    rcases hfac with ⟨g, lam, hg, hlam, hrep⟩
    refine ⟨fun s F => Fin.addCases (fun i => g s (Sum.inl i)) (fun i => g s (Sum.inr i)) F,
      lam,
      fun s F => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) F
        · simp only [Fin.addCases_left]; exact hg s (Sum.inl i)
        · simp only [Fin.addCases_right]; exact hg s (Sum.inr i),
      hlam, fun c F => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) F
    · simp only [verts₂, Fin.append_left, Fin.addCases_left]
      exact hrep c (Sum.inl i)
    · simp only [verts₂, Fin.append_right, Fin.addCases_right]
      exact hrep c (Sum.inr i)
  -- Get extended formulation of `wedgeSet Q₂ σ₂` of size `r₂ + 2 * (k + k)`
  have hef_W := hasExtendedFormulation_wedge hQ₂_V hQ₂_H hfac₂
  -- Observe `prodSet (wedgeSet Q σ) (wedgeSet Q σ)` is a linear image of `wedgeSet Q₂ σ₂`!
  let swap : (Fin ((m + m) + (k + k)) → ℝ) →ₗ[ℝ] (Fin ((m + k) + (m + k)) → ℝ) :=
    { toFun := fun w idx =>
        Fin.addCases
          (fun idx1 => Fin.addCases
            (fun i => w (Fin.castAdd (k + k) (Fin.castAdd m i)))
            (fun j => w (Fin.natAdd (m + m) (Fin.castAdd k j))) idx1)
          (fun idx2 => Fin.addCases
            (fun i => w (Fin.castAdd (k + k) (Fin.natAdd m i)))
            (fun j => w (Fin.natAdd (m + m) (Fin.natAdd k j))) idx2) idx
      map_add' := fun u v => by
        ext idx
        refine Fin.addCases
          (fun idx1 => Fin.addCases
            (fun _ => by simp only [Fin.addCases_left, Pi.add_apply])
            (fun _ => by simp only [Fin.addCases_left, Fin.addCases_right, Pi.add_apply]) idx1)
          (fun idx2 => Fin.addCases
            (fun _ => by simp only [Fin.addCases_left, Fin.addCases_right, Pi.add_apply])
            (fun _ => by simp only [Fin.addCases_right, Pi.add_apply]) idx2) idx
      map_smul' := fun c u => by
        ext idx
        refine Fin.addCases
          (fun idx1 => Fin.addCases
            (fun _ => by simp only [Fin.addCases_left, Pi.smul_apply, RingHom.id_apply])
            (fun _ => by simp only [Fin.addCases_left, Fin.addCases_right, Pi.smul_apply, RingHom.id_apply]) idx1)
          (fun idx2 => Fin.addCases
            (fun _ => by simp only [Fin.addCases_left, Fin.addCases_right, Pi.smul_apply, RingHom.id_apply])
            (fun _ => by simp only [Fin.addCases_right, Pi.smul_apply, RingHom.id_apply]) idx2) idx }
  let unswap : (Fin ((m + k) + (m + k)) → ℝ) → (Fin ((m + m) + (k + k)) → ℝ) :=
    fun v idx =>
      Fin.addCases
        (fun idxM => Fin.addCases
          (fun i => v (Fin.castAdd (m + k) (Fin.castAdd k i)))
          (fun i => v (Fin.natAdd (m + k) (Fin.castAdd k i))) idxM)
        (fun idxK => Fin.addCases
          (fun j => v (Fin.castAdd (m + k) (Fin.natAdd m j)))
          (fun j => v (Fin.natAdd (m + k) (Fin.natAdd m j))) idxK) idx
  have hImg :
      prodSet (wedgeSet Q σ) (wedgeSet Q σ) =
        swap '' wedgeSet Q₂ (fun j x => ℓ₂ j x + β₂ j) := by
    ext v
    constructor
    · rintro ⟨⟨hQ1, hz1⟩, ⟨hQ2, hz2⟩⟩
      refine ⟨unswap v, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · convert hQ1 using 1; ext i; simp only [unswap, Fin.addCases_left]
      · convert hQ2 using 1; ext i; simp only [unswap, Fin.addCases_left, Fin.addCases_right]
      · intro j
        refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
        · simp only [unswap, ℓ₂, β₂, pL, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
            LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
          exact hz1 j1
        · simp only [unswap, ℓ₂, β₂, pR, Fin.addCases_left, Fin.addCases_right, Fin.append_right,
            LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
          exact hz2 j2
      · ext idx
        refine Fin.addCases
          (fun idx1 => Fin.addCases
            (fun i => by simp only [swap, unswap, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left])
            (fun j => by simp only [swap, unswap, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, Fin.addCases_right]) idx1)
          (fun idx2 => Fin.addCases
            (fun i => by simp only [swap, unswap, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, Fin.addCases_right])
            (fun j => by simp only [swap, unswap, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right]) idx2) idx
    · rintro ⟨w, ⟨⟨hQ1, hQ2⟩, hz⟩, rfl⟩
      refine ⟨⟨?_, fun j => ?_⟩, ⟨?_, fun j => ?_⟩⟩
      · convert hQ1 using 1; ext i; simp only [swap, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left]
      · have h1 := hz (Fin.castAdd k j)
        simp only [ℓ₂, β₂, pL, Fin.addCases_left, Fin.append_left, LinearMap.comp_apply,
          LinearMap.coe_mk, AddHom.coe_mk] at h1
        simpa only [swap, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, Fin.addCases_right, σ] using h1
      · convert hQ2 using 1; ext i; simp only [swap, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, Fin.addCases_right]
      · have h2 := hz (Fin.natAdd k j)
        simp only [ℓ₂, β₂, pR, Fin.addCases_right, Fin.append_right, LinearMap.comp_apply,
          LinearMap.coe_mk, AddHom.coe_mk] at h2
        simpa only [swap, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, Fin.addCases_right, σ] using h2
  have h4k : r₂ + 4 * k = r₂ + 2 * (k + k) := by omega
  rw [h4k]
  apply Nat.sInf_le
  rcases hef_W with ⟨e, eqs, E, b, A, c, π, hEq⟩
  refine ⟨e, eqs, E, b, A, c, swap.comp π, ?_⟩
  rw [hImg, hEq, ← Set.image_comp]
  rfl

/-- **Wedge Transfer Lower Bound:**
Let `Q ⊆ ℝ^m` contain `verts : C → ℝ^m`, let `σ j x = ℓ j x + β j` (`j : Fin k`) be affine
functionals nonnegative on `Q`, and suppose:
- every coordinate `F : Fin m` is nonnegative on `Q` and vanishes at some `verts c`,
- for every `j : Fin k`, `∃ c, 0 < σ j (verts c)`,
- for every `F : Fin m` and `j : Fin k`, `∃ c, verts c F = 0 ∧ 0 < σ j (verts c)`.
Then for EVERY `r` with `HasExtendedFormulation (wedgeSet Q σ) r`, we have
`nonnegRank (fun F c => verts c F) + 2 * k ≤ r`, hence
`nonnegRank (fun F c => verts c F) + 2 * k ≤ xc (wedgeSet Q σ)` (when `wedgeSet Q σ` is a polytope). -/
lemma nonnegRank_add_two_mul_le_of_hasExtendedFormulation_wedge {m k r : ℕ}
    {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    {verts : C → (Fin m → ℝ)}
    {ℓ : Fin k → (Fin m → ℝ) →ₗ[ℝ] ℝ} {β : Fin k → ℝ}
    {Q : Set (Fin m → ℝ)}
    (hverts : ∀ c, verts c ∈ Q)
    (hcoord_nn : ∀ F : Fin m, ∀ x ∈ Q, 0 ≤ x F)
    (hcoord_zero : ∀ F : Fin m, ∃ c : C, verts c F = 0)
    (hσ_nn : ∀ j : Fin k, ∀ x ∈ Q, 0 ≤ ℓ j x + β j)
    (hσ_pos : ∀ j : Fin k, ∃ c : C, 0 < ℓ j (verts c) + β j)
    (hcross : ∀ (F : Fin m) (j : Fin k), ∃ c : C, verts c F = 0 ∧ 0 < ℓ j (verts c) + β j)
    (hef : HasExtendedFormulation (wedgeSet Q (fun j x => ℓ j x + β j)) r) :
    nonnegRank (fun (F : Fin m) (c : C) => verts c F) + 2 * k ≤ r := by
  classical
  let σ : Fin k → (Fin m → ℝ) → ℝ := fun j x => ℓ j x + β j
  let R := wedgeSet Q σ
  -- Lifted vertices `(c, b) ∈ C × (Fin k → Bool)`
  let LVerts : C × (Fin k → Bool) → (Fin (m + k) → ℝ) :=
    fun p => wedgeLift σ (verts p.1) p.2
  have hLVerts_mem : ∀ p, LVerts p ∈ R := by
    intro ⟨c, b⟩
    refine ⟨?_, fun j => ?_⟩
    · convert hverts c using 1; ext i; simp [LVerts, wedgeLift, Fin.append_left]
    · have hleft : (fun i => LVerts (c, b) (Fin.castAdd k i)) = verts c := by
        ext i; simp [LVerts, wedgeLift, Fin.append_left]
      rw [hleft]
      simp only [LVerts, wedgeLift, Fin.append_right]
      have hnn := hσ_nn j (verts c) (hverts c)
      split_ifs <;> exact ⟨by linarith, by linarith⟩
  -- Row index set `Fin m ⊕ (Fin k × Fin 2)`:
  --   `inl F`     -> `w (castAdd k F) ≥ 0`
  --   `inr (j, 0)` -> `σ j (x) - z j ≥ 0`
  --   `inr (j, 1)` -> `z j ≥ 0`
  let projX : (Fin (m + k) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w i => w (Fin.castAdd k i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let aff : (Fin m ⊕ (Fin k × Fin 2)) → (Fin (m + k) → ℝ) →ₗ[ℝ] ℝ
    | Sum.inl F => LinearMap.proj (Fin.castAdd k F)
    | Sum.inr (j, ⟨0, _⟩) => (ℓ j).comp projX - LinearMap.proj (Fin.natAdd m j)
    | Sum.inr (j, ⟨1, _⟩) => LinearMap.proj (Fin.natAdd m j)
  let off : (Fin m ⊕ (Fin k × Fin 2)) → ℝ
    | Sum.inl _ => 0
    | Sum.inr (j, ⟨0, _⟩) => β j
    | Sum.inr (_, ⟨1, _⟩) => 0
  have hvalid : ∀ row, ∀ w ∈ R, 0 ≤ aff row w + off row := by
    intro row w hw
    rcases row with F | ⟨j, t⟩
    · simpa [aff, off, projX] using hcoord_nn F (projX w) hw.1
    · fin_cases t
      · simp only [aff, off, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          projX, LinearMap.coe_mk, AddHom.coe_mk]
        have := (hw.2 j).2; simp only [σ] at this; linarith
      · simp only [aff, off, LinearMap.proj_apply, add_zero]
        exact (hw.2 j).1
  have htight : ∀ row, ∃ w ∈ R, aff row w + off row = 0 := by
    intro row
    rcases row with F | ⟨j, t⟩
    · rcases hcoord_zero F with ⟨c, hc⟩
      refine ⟨LVerts (c, fun _ => false), hLVerts_mem _, ?_⟩
      simp [aff, off, LVerts, wedgeLift, Fin.append_left, hc]
    · obtain ⟨c₀⟩ := ‹Nonempty C›
      fin_cases t
      · refine ⟨LVerts (c₀, fun _ => true), hLVerts_mem _, ?_⟩
        have hleft : projX (LVerts (c₀, fun _ => true)) = verts c₀ := by
          ext i; simp [projX, LVerts, wedgeLift, Fin.append_left]
        simp only [aff, off, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, hleft]
        simp [LVerts, wedgeLift, Fin.append_right, σ]
      · refine ⟨LVerts (c₀, fun _ => false), hLVerts_mem _, ?_⟩
        simp [aff, off, LVerts, wedgeLift, Fin.append_right]
  -- By Farkas (`hasNonnegFactorization_of_hasExtendedFormulation`), the full wedge slack matrix has rank_+ ≤ r
  have hfac_full := hasNonnegFactorization_of_hasExtendedFormulation hef LVerts hLVerts_mem aff off hvalid htight
  -- Now prove by induction on `t ≤ k` that the prefix matrix with `t` wedge pairs has
  -- `nonnegRank M_0 + 2 * t ≤ nonnegRank M_t` (using `splitting_lemma_ge` at each step!).
  let M_prefix : (t : ℕ) → (ht : t ≤ k) →
      (Fin m ⊕ (Fin t × Fin 2)) → (C × (Fin t → Bool)) → ℝ :=
    fun t ht row col =>
      match row with
      | Sum.inl F => verts col.1 F
      | Sum.inr (j, s) =>
        let j' : Fin k := Fin.castLE ht j
        match s with
        | ⟨0, _⟩ => if col.2 j then 0 else σ j' (verts col.1)
        | ⟨1, _⟩ => if col.2 j then σ j' (verts col.1) else 0
  have hM_nn : ∀ (t : ℕ) (ht : t ≤ k) row col, 0 ≤ M_prefix t ht row col := by
    intro t ht row col
    rcases row with F | ⟨j, s⟩
    · exact hcoord_nn F (verts col.1) (hverts col.1)
    · fin_cases s
      · dsimp [M_prefix]; split_ifs; exact le_rfl; exact hσ_nn _ (verts col.1) (hverts col.1)
      · dsimp [M_prefix]; split_ifs; exact hσ_nn _ (verts col.1) (hverts col.1); exact le_rfl
  -- Step induction: `nonnegRank (M_prefix 0 _) + 2 * t ≤ nonnegRank (M_prefix t ht)`
  have hind : ∀ (t : ℕ) (ht : t ≤ k),
      nonnegRank (M_prefix 0 (Nat.zero_le k)) + 2 * t ≤ nonnegRank (M_prefix t ht) := by
    intro t
    induction t with
    | zero => intro _; omega
    | succ t ih =>
      intro htk
      have ht_le : t ≤ k := Nat.le_of_succ_le htk
      let j_last : Fin k := ⟨t, htk⟩
      -- Relate `M_prefix (t + 1) htk` to `splitMatrix (M_prefix t ht_le) σ_last`!
      let σ_last : C × (Fin t → Bool) → ℝ := fun col => σ j_last (verts col.1)
      let eR : (Fin m ⊕ (Fin t × Fin 2)) ⊕ Fin 2 ≃ Fin m ⊕ (Fin (t + 1) × Fin 2) :=
        { toFun := fun x =>
            match x with
            | Sum.inl (Sum.inl F) => Sum.inl F
            | Sum.inl (Sum.inr (j, s)) => Sum.inr (Fin.castSucc j, s)
            | Sum.inr s => Sum.inr (Fin.last t, s)
          invFun := fun y =>
            match y with
            | Sum.inl F => Sum.inl (Sum.inl F)
            | Sum.inr (j, s) =>
              Fin.lastCases (Sum.inr s) (fun j' => Sum.inl (Sum.inr (j', s))) j
          left_inv := fun x => by
            rcases x with (F | ⟨j, s⟩) | s <;> simp
          right_inv := fun y => by
            rcases y with F | ⟨j, s⟩
            · rfl
            · refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp }
      let eC : (C × (Fin t → Bool)) × Fin 2 ≃ C × (Fin (t + 1) → Bool) :=
        { toFun := fun ⟨⟨c, b⟩, s⟩ =>
            (c, Fin.snoc b (s == (1 : Fin 2)))
          invFun := fun ⟨c, b⟩ =>
            ((c, fun j => b (Fin.castSucc j)), if b (Fin.last t) then 1 else 0)
          left_inv := fun ⟨⟨c, b⟩, s⟩ => by
            ext
            · rfl
            · simp [Fin.snoc_castSucc]
            · fin_cases s <;> simp [Fin.snoc_last]
          right_inv := fun ⟨c, b⟩ => by
            ext
            · rfl
            · rename_i j
              refine Fin.lastCases ?_ (fun j' => ?_) j
              · cases h : b (Fin.last t) <;> simp [Fin.snoc_last, h]
              · simp [Fin.snoc_castSucc] }
      have hEq_split : ∀ row col,
          M_prefix (t + 1) htk (eR row) (eC col) = splitMatrix (M_prefix t ht_le) σ_last row col := by
        intro row ⟨⟨c, b⟩, s⟩
        rcases row with (F | ⟨j, s'⟩) | s'
        · rfl
        · fin_cases s' <;> simp [eR, eC, M_prefix, splitMatrix, Fin.snoc_castSucc]
        · have hlast : Fin.castLE htk (Fin.last t) = j_last := Fin.ext rfl
          fin_cases s' <;> fin_cases s <;>
            simp [eR, eC, M_prefix, splitMatrix, σ_last, hlast, Fin.snoc_last]
      -- Apply `le_nonnegRank_of_forall` + `splitting_lemma_ge`
      have hstep : nonnegRank (M_prefix t ht_le) + 2 ≤ nonnegRank (M_prefix (t + 1) htk) := by
        apply le_nonnegRank_of_forall (hM_nn (t + 1) htk)
        intro r' hfac'
        have hfac_split : HasNonnegFactorization (splitMatrix (M_prefix t ht_le) σ_last) r' := by
          have h1 := hasNonnegFactorization_relabel eR eC hfac'
          convert h1 using 1
          ext row col; exact (hEq_split row col).symm
        apply splitting_lemma_ge (hM_nn t ht_le)
        · intro col; exact hσ_nn j_last (verts col.1) (hverts col.1)
        · rcases hσ_pos j_last with ⟨c, hc⟩
          exact ⟨(c, fun _ => false), hc⟩
        · intro row _
          rcases row with F | ⟨j, s'⟩
          · rcases hcross F j_last with ⟨c, hcF, hcσ⟩
            exact ⟨(c, fun _ => false), hcF, hcσ⟩
          · rcases hσ_pos j_last with ⟨c, hcσ⟩
            fin_cases s'
            · refine ⟨(c, fun _ => true), ?_, hcσ⟩
              simp [M_prefix]
            · refine ⟨(c, fun _ => false), ?_, hcσ⟩
              simp [M_prefix]
        · exact hfac_split
      have hprev := ih ht_le
      omega
  -- Compare `M_prefix 0 _` with `fun F c => verts c F`, and `M_prefix k le_rfl` with `hfac_full`
  have hbase : nonnegRank (fun (F : Fin m) (c : C) => verts c F) ≤
      nonnegRank (M_prefix 0 (Nat.zero_le k)) := by
    apply le_nonnegRank_of_forall (hM_nn 0 (Nat.zero_le k))
    intro r0 hfac0
    apply nonnegRank_le_of_hasNonnegFactorization
    rcases hfac0 with ⟨g, lam, hg, hlam, hrep⟩
    refine ⟨fun s F => g s (Sum.inl F), fun c s => lam (c, Fin.elim0) s,
      fun s F => hg _ _, fun c s => hlam _ _, fun c F => ?_⟩
    simpa [M_prefix] using hrep (c, Fin.elim0) (Sum.inl F)
  have htop : nonnegRank (M_prefix k le_rfl) ≤ r := by
    apply nonnegRank_le_of_hasNonnegFactorization
    convert hfac_full using 1
    ext row col
    rcases row with F | ⟨j, s⟩
    · simp [M_prefix, aff, off, LVerts, wedgeLift, Fin.append_left]
    · have hleft : projX (LVerts col) = verts col.1 := by
        ext i; simp [projX, LVerts, wedgeLift, Fin.append_left]
      fin_cases s
      · simp only [M_prefix, aff, off, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.proj_apply, Fin.castLE_rfl]
        rw [hleft]
        simp only [LVerts, wedgeLift, Fin.append_right, σ]
        cases col.2 j <;> simp
      · simp only [M_prefix, aff, off, LinearMap.proj_apply, add_zero, LVerts, wedgeLift,
          Fin.append_right, σ, Fin.castLE_rfl]
        cases col.2 j <;> simp
  have hmid := hind k le_rfl
  omega

end Liu2611

end

