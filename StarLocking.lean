module

public import Defs
public import PolytopeTransfer
public import CoarseGraph
public import BlockConstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Liu2611

/-!
## Section 4.1: Normalization, Parameters, Star-Probe Locking, Claim 4.1 & Claim 4.2
-/

noncomputable def tauVal (n : ℕ) : ℝ :=
  1 / (1000 * (HVal n : ℝ) ^ 2 * ((n : ℝ) + 1))

noncomputable def betaVal (n : ℕ) : ℝ :=
  2 * tauVal n

noncomputable def epsVal (n : ℕ) : ℝ :=
  2 / LambdaVal n + (HVal n : ℝ) * tauVal n

noncomputable def deltaVal (n : ℕ) : ℝ :=
  1 / (20 * ((n : ℝ) + 1))

lemma tauVal_pos {n : ℕ} (hn : 1 ≤ n) : 0 < tauVal n := by
  unfold tauVal HVal
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

lemma betaVal_pos {n : ℕ} (hn : 1 ≤ n) : 0 < betaVal n := by
  unfold betaVal; linarith [tauVal_pos hn]

lemma deltaVal_pos (n : ℕ) : 0 < deltaVal n := by
  unfold deltaVal; positivity

lemma tau_sq_mul_Lambda {n : ℕ} (hn : 1 ≤ n) :
    (tauVal n) ^ 2 * LambdaVal n = 1 := by
  unfold tauVal LambdaVal HVal
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : 1000 * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]

lemma two_div_Lambda_tau {n : ℕ} (hn : 1 ≤ n) :
    2 / (LambdaVal n * tauVal n) = betaVal n := by
  unfold betaVal
  have h1 := tau_sq_mul_Lambda hn
  have hτ : tauVal n ≠ 0 := ne_of_gt (tauVal_pos hn)
  have hΛ : LambdaVal n ≠ 0 := ne_of_gt (LambdaVal_pos hn)
  field_simp [hτ, hΛ]
  nlinarith

lemma H_mul_two_beta_add_tau_lt_one {n : ℕ} (hn : 1 ≤ n) :
    (HVal n : ℝ) * (2 * betaVal n + tauVal n) < 1 := by
  unfold betaVal tauVal HVal
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < 1000 * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1) := by positivity
  rw [show 2 * (2 * (1 / (1000 * ((323 * n : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1)))) +
        1 / (1000 * ((323 * n : ℕ) : ℝ) ^ 2 * ((n : ℝ) + 1)) =
        5 / (1000 * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1)) by push_cast; ring]
  push_cast
  rw [mul_div_assoc', div_lt_one hden]
  nlinarith

lemma betaVal_lt_one {n : ℕ} (hn : 1 ≤ n) : betaVal n < 1 := by
  have h1 := H_mul_two_beta_add_tau_lt_one hn
  have hH : (1 : ℝ) ≤ (HVal n : ℝ) := by
    unfold HVal
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; linarith
  have hτ := tauVal_pos hn
  have hβ := betaVal_pos hn
  nlinarith

lemma epsVal_lt_half {n : ℕ} (hn : 1 ≤ n) : epsVal n < 1 / 2 := by
  unfold epsVal LambdaVal tauVal HVal
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast
  have hA : (1000 : ℝ) * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1) ≥ 200000000 := by nlinarith
  have h1 : 2 / (1000 * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1)) ^ 2 < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have h2 : 323 * (n : ℝ) * (1 / (1000 * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1))) < 1 / 4 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

lemma betaVal_le_epsVal_div {n : ℕ} (hn : 1 ≤ n) :
    betaVal n ≤ epsVal n / (1 - epsVal n) := by
  have hε0 : 0 < epsVal n := by
    unfold epsVal
    have h1 := LambdaVal_pos hn
    have h2 := tauVal_pos hn
    have hH : (0 : ℝ) < (HVal n : ℝ) := by
      unfold HVal
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    positivity
  have hε1 : epsVal n < 1 := by linarith [epsVal_lt_half hn]
  have hβ_le_ε : betaVal n ≤ epsVal n := by
    unfold betaVal epsVal
    have h1 : 0 < 2 / LambdaVal n := div_pos (by norm_num) (LambdaVal_pos hn)
    have hH : (2 : ℝ) ≤ (HVal n : ℝ) := by
      unfold HVal
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
    have hτ := tauVal_pos hn
    nlinarith
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma assigned_error_bound {n : ℕ} (hn : 1 ≤ n) :
    48 * (HVal n : ℝ) * epsVal n / (1 - epsVal n) ≤ deltaVal n := by
  have hε1 : 0 < 1 - epsVal n := by linarith [epsVal_lt_half hn]
  have hε_small : epsVal n ≤ 1 / 2000 := by
    unfold epsVal LambdaVal tauVal HVal
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    have hA : (1000 : ℝ) * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1) ≥ 200000000 := by nlinarith
    have h1 : 2 / (1000 * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1)) ^ 2 ≤ 1 / 4000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : 323 * (n : ℝ) * (1 / (1000 * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1))) ≤ 1 / 4000 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hHeps : (HVal n : ℝ) * epsVal n ≤ 1001 / (1000000 * ((n : ℝ) + 1)) := by
    unfold epsVal LambdaVal tauVal HVal
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    have hden1 : (0 : ℝ) < (1000 * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1)) ^ 2 := by positivity
    have hden3 : (0 : ℝ) < 1000000 * ((n : ℝ) + 1) := by positivity
    have hA : (1000 : ℝ) * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1) ≥ 100000000 * (n : ℝ) := by
      have hsq : (323 * (n : ℝ)) ^ 2 ≥ 100000 * (n : ℝ) := by nlinarith
      have hnp : (n : ℝ) + 1 ≥ 2 := by linarith
      nlinarith
    have ha : 323 * (n : ℝ) * (2 / (1000 * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1)) ^ 2) ≤
        1 / (1000000 * ((n : ℝ) + 1)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hden1 hden3]
      have hA1 : (1000 : ℝ) * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1) ≥ 100000000 * ((n : ℝ) + 1) := by
        have hsq : (323 * (n : ℝ)) ^ 2 ≥ 100000 := by nlinarith
        nlinarith
      have hprod := mul_le_mul hA hA1 (by positivity) (by positivity)
      nlinarith
    have hb : 323 * (n : ℝ) * (323 * (n : ℝ) * (1 / (1000 * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1)))) =
        1000 / (1000000 * ((n : ℝ) + 1)) := by
      have hne1 : 323 * (n : ℝ) ≠ 0 := by positivity
      have hne2 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne1, hne2]
      norm_num
    have hsum : 1 / (1000000 * ((n : ℝ) + 1)) + 1000 / (1000000 * ((n : ℝ) + 1)) =
        1001 / (1000000 * ((n : ℝ) + 1)) := by ring
    rw [mul_add]; linarith
  unfold deltaVal
  rw [div_le_iff₀ hε1]
  have h1m : 1999 / 2000 ≤ 1 - epsVal n := by linarith
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h48 : 48 * (HVal n : ℝ) * epsVal n ≤ 48 * (1001 / (1000000 * ((n : ℝ) + 1))) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hHeps (by norm_num)
  have hcmp : 48 * (1001 / (1000000 * ((n : ℝ) + 1))) ≤ 1 / (20 * ((n : ℝ) + 1)) * (1999 / 2000) := by
    have hne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hden
    have h1 : 48 * (1001 / (1000000 * ((n : ℝ) + 1))) = (48048 / 1000000) * (1 / ((n : ℝ) + 1)) := by
      field_simp [hne]; norm_num
    have h2 : 1 / (20 * ((n : ℝ) + 1)) * (1999 / 2000) = (1999 / 40000) * (1 / ((n : ℝ) + 1)) := by
      field_simp [hne]; norm_num
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hmul : 1 / (20 * ((n : ℝ) + 1)) * (1999 / 2000) ≤ 1 / (20 * ((n : ℝ) + 1)) * (1 - epsVal n) :=
    mul_le_mul_of_nonneg_left h1m (by positivity)
  linarith

/-- Selected row `(f, γ_i|_{I(f)})` of block `i`. -/
def selRow {n : ℕ} (γ : Fin n → CoarseEdge → Fin NCopies) (i : Fin n) (f : CoarseNode) : BlockRow :=
  ⟨f, fun e => γ i e.1⟩

/-- The alternating functional `Φ_{i, 0}` on the 16 selected rows of block `i`. -/
def Phi0 {n : ℕ} (γ : Fin n → CoarseEdge → Fin NCopies) (i : Fin n)
    (z : (Fin n × BlockRow) → ℝ) : ℝ :=
  (∑ s : Fin 5, z (i, selRow γ i (CoarseNode.left s))) -
  (∑ rn : RightNode, z (i, selRow γ i (CoarseNode.right rn)))

/-- The secondary modulus functional `Φ_{i, P, 1}` on block `i`. -/
def PhiP1 {n : ℕ} (γ : Fin n → CoarseEdge → Fin NCopies) (i : Fin n)
    (z : (Fin n × BlockRow) → ℝ) : ℝ :=
  z (i, selRow γ i (CoarseNode.left 0)) +
  z (i, selRow γ i (CoarseNode.left 1)) +
  z (i, selRow γ i (CoarseNode.left 2)) -
  z (i, selRow γ i (CoarseNode.right RightNode.p1))

lemma Phi0_linear {n : ℕ} (γ : Fin n → CoarseEdge → Fin NCopies) (i : Fin n)
    {ι : Type} (S : Finset ι) (c : ι → ℝ) (v : ι → (Fin n × BlockRow) → ℝ) :
    Phi0 γ i (fun r => ∑ k ∈ S, c k * v k r) = ∑ k ∈ S, c k * Phi0 γ i (v k) := by
  unfold Phi0
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_sub]

lemma PhiP1_linear {n : ℕ} (γ : Fin n → CoarseEdge → Fin NCopies) (i : Fin n)
    {ι : Type} (S : Finset ι) (c : ι → ℝ) (v : ι → (Fin n × BlockRow) → ℝ) :
    PhiP1 γ i (fun r => ∑ k ∈ S, c k * v k r) = ∑ k ∈ S, c k * PhiP1 γ i (v k) := by
  unfold PhiP1
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Output bundle of Section 4.1 (Star-Probe Locking + Claim 4.1 + Claim 4.2). -/
structure LockedFactorization (n r : ℕ) where
  g : Fin r → (Fin n × BlockRow) → ℝ
  lam : (Fin n → BlockCol) → Fin r → ℝ
  hg_nn : ∀ k row, 0 ≤ g k row
  hg_le1 : ∀ k row, g k row ≤ 1
  hlam_nn : ∀ col k, 0 ≤ lam col k
  hrep : ∀ col row, MnMat n row col = ∑ k : Fin r, lam col k * g k row
  b : ℕ
  a : ℕ
  unassigned : Finset (Fin r)
  G_good : Finset (Fin n)
  hcount : 320 * n + a + unassigned.card ≤ r + b
  hb_le : 10 * b ≤ 7 * a
  hgood_ge : 10 * (n - G_good.card) ≤ a
  γ : Fin n → CoarseEdge → Fin NCopies
  hPhi0 : ∀ (tgt : Fin n → Target) (i : Fin n), i ∈ G_good →
    |∑ k ∈ unassigned, lam (fun j => (tgt j, none)) k * Phi0 γ i (g k) - 1| ≤ deltaVal n
  hPhiP1 : ∀ (tgt : Fin n → Target) (i : Fin n), i ∈ G_good → tgt i = none →
    |∑ k ∈ unassigned, lam (fun j => (tgt j, none)) k * PhiP1 γ i (g k) - thetaVal n i| ≤ deltaVal n

/-- **Section 4.1 Extraction:** From any nonnegative factorization of `M_n` with `r ≤ H = 323 n`,
extract a normalized, star-probe-locked factorization satisfying Claim 4.1 and Claim 4.2. -/
lemma extract_locked_factorization {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ HVal n)
    (hfac : HasNonnegFactorization (MnMat n) r) :
    Nonempty (LockedFactorization n r) := by
  classical
  rcases hfac with ⟨g0, lam0, hg0_nn, hlam0_nn, hrep0⟩
  -- Step 1: Normalize nonzero generators so `‖g k‖_∞ = 1` (and zero generators stay `0` with `lam = 0`).
  have hrow_ne : (Finset.univ : Finset (Fin n × BlockRow)).Nonempty := by
    have hi : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i0⟩ := hi
    exact ⟨(i0, ⟨CoarseNode.left 0, fun _ => 0⟩), Finset.mem_univ _⟩
  let maxG : Fin r → ℝ := fun k => (Finset.univ : Finset (Fin n × BlockRow)).sup' hrow_ne (g0 k)
  have hmaxG_ge : ∀ k row, g0 k row ≤ maxG k := fun k row =>
    Finset.le_sup' (g0 k) (Finset.mem_univ row)
  have hmaxG_nn : ∀ k, 0 ≤ maxG k := fun k =>
    le_trans (hg0_nn k hrow_ne.choose) (hmaxG_ge k hrow_ne.choose)
  have hmaxG_att : ∀ k, ∃ row, g0 k row = maxG k := fun k =>
    let ⟨row, _, hEq⟩ := Finset.exists_mem_eq_sup' hrow_ne (g0 k); ⟨row, hEq.symm⟩
  let active : Finset (Fin r) := Finset.univ.filter fun k => 0 < maxG k
  let g : Fin r → (Fin n × BlockRow) → ℝ := fun k row =>
    if 0 < maxG k then g0 k row / maxG k else 0
  let lam : (Fin n → BlockCol) → Fin r → ℝ := fun col k =>
    if 0 < maxG k then lam0 col k * maxG k else 0
  have hg_nn : ∀ k row, 0 ≤ g k row := fun k row => by
    dsimp [g]; split_ifs with h
    · exact div_nonneg (hg0_nn k row) (le_of_lt h)
    · exact le_rfl
  have hg_le1 : ∀ k row, g k row ≤ 1 := fun k row => by
    dsimp [g]; split_ifs with h
    · exact (div_le_one h).mpr (hmaxG_ge k row)
    · norm_num
  have hlam_nn : ∀ col k, 0 ≤ lam col k := fun col k => by
    dsimp [lam]; split_ifs with h
    · exact mul_nonneg (hlam0_nn col k) (le_of_lt h)
    · exact le_rfl
  have hrep : ∀ col row, MnMat n row col = ∑ k : Fin r, lam col k * g k row := by
    intro col row
    rw [hrep0 col row]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [lam, g]
    split_ifs with h
    · have hne : maxG k ≠ 0 := ne_of_gt h
      field_simp [hne]
    · have h0 : maxG k = 0 := le_antisymm (le_of_not_gt h) (hmaxG_nn k)
      have hg0 : g0 k row = 0 := le_antisymm (h0 ▸ hmaxG_ge k row) (hg0_nn k row)
      rw [hg0, mul_zero, zero_mul]
  have hatt : ∀ k ∈ active, ∃ row, g k row = 1 := by
    intro k hk
    have hpos : 0 < maxG k := (Finset.mem_filter.mp hk).2
    rcases hmaxG_att k with ⟨row, hrow⟩
    refine ⟨row, ?_⟩
    simp [g, hpos, hrow, div_self (ne_of_gt hpos)]
  -- Coefficient bound: for any active `k` and column `col`, `lam col k ≤ MnMat n row_k col`
  have hlam_le_entry : ∀ col k row, g k row = 1 → lam col k ≤ MnMat n row col := by
    intro col k row hg1
    rw [hrep col row]
    have hle : lam col k * g k row ≤ ∑ j : Fin r, lam col j * g j row :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hlam_nn col j) (hg_nn j row)) (Finset.mem_univ k)
    rw [hg1, mul_one] at hle
    exact hle
  -- Step 2: Star probes and assignment
  let GStar := Fin n × Star
  let probeCol : GStar → (Fin n → BlockCol) := fun gs j =>
    (some T0, if j = gs.1 then some gs.2 else none)
  let gStarVec : GStar → (Fin n × BlockRow) → ℝ := fun gs row =>
    if row.1 = gs.1 then starVec gs.2 row.2 else 0
  let Λ := LambdaVal n
  let τ := tauVal n
  let β := betaVal n
  let ε := epsVal n
  have hΛpos : 0 < Λ := LambdaVal_pos hn
  have hτpos : 0 < τ := tauVal_pos hn
  let pLam : GStar → Fin r → ℝ := fun gs k => lam (probeCol gs) k / Λ
  have hpLam_nn : ∀ gs k, 0 ≤ pLam gs k := fun gs k => div_nonneg (hlam_nn _ _) (le_of_lt hΛpos)
  have hprobe_rep : ∀ gs row,
      ∑ k : Fin r, pLam gs k * g k row =
        gStarVec gs row + targetVec (thetaVal n row.1) (some T0) row.2 / Λ := by
    intro gs row
    have h1 := hrep (probeCol gs) row
    have h2 : MnMat n row (probeCol gs) =
        targetVec (thetaVal n row.1) (some T0) row.2 + Λ * gStarVec gs row := by
      unfold MnMat blockMat probeCol gStarVec
      by_cases h : row.1 = gs.1 <;> simp [h, Λ]
    have hsum : ∑ k : Fin r, pLam gs k * g k row =
        (∑ k : Fin r, lam (probeCol gs) k * g k row) / Λ := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by simp only [pLam]; ring
    rw [hsum, ← h1, h2]
    have hne : Λ ≠ 0 := ne_of_gt hΛpos
    field_simp [hne]; ring
  have hT0_le2 : ∀ (i : Fin n) (rB : BlockRow), targetVec (thetaVal n i) (some T0) rB ≤ 2 := by
    intro i rB
    unfold targetVec
    cases rB.1 with
    | left s => simp only [coarseTarget]; split_ifs <;> norm_num
    | right rn => cases rn with
      | triple T' => simp only [coarseTarget]; split_ifs <;> norm_num
      | p1 => simp [coarseTarget]
      | p2 => simp [coarseTarget]
  have hpLam_le2 : ∀ gs k, pLam gs k ≤ 2 := by
    intro gs k
    by_cases hact : k ∈ active
    · rcases hatt k hact with ⟨row, hrow⟩
      have h1 := hlam_le_entry (probeCol gs) k row hrow
      have h2 : MnMat n row (probeCol gs) ≤ 2 + Λ := by
        unfold MnMat blockMat probeCol
        have ht := hT0_le2 row.1 row.2
        by_cases h : row.1 = gs.1
        · simp only [h, ↓reduceIte]
          have ht' := hT0_le2 gs.1 row.2
          have hs := starVec_le_one gs.2 row.2
          have hΛ' : 0 < LambdaVal n := LambdaVal_pos hn
          have hmul : LambdaVal n * starVec gs.2 row.2 ≤ LambdaVal n := by nlinarith
          change targetVec (thetaVal n gs.1) (some T0) row.2 + LambdaVal n * starVec gs.2 row.2 ≤
            2 + LambdaVal n
          linarith
        · simp only [h, ↓reduceIte]; linarith
      have hΛ2 : 2 ≤ Λ := by
        unfold Λ LambdaVal HVal
        have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast
        have hA : (1000 : ℝ) * (323 * (n : ℝ)) ^ 2 * ((n : ℝ) + 1) ≥ 2 := by nlinarith
        nlinarith
      dsimp only [pLam]
      rw [div_le_iff₀ hΛpos]
      linarith
    · have h0 : ¬ (0 < maxG k) := fun hp => hact (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩)
      simp [pLam, lam, h0]
  -- Assignment relation
  let assigned : Fin r → GStar → Prop := fun k gs => k ∈ active ∧ τ ≤ pLam gs k
  have houtside_le_beta : ∀ k gs row, assigned k gs → gStarVec gs row = 0 → g k row ≤ β := by
    intro k gs row ⟨_, hτle⟩ hstar0
    have hsum := hprobe_rep gs row
    rw [hstar0, zero_add] at hsum
    have hterm : pLam gs k * g k row ≤ ∑ j : Fin r, pLam gs j * g j row :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hpLam_nn gs j) (hg_nn j row)) (Finset.mem_univ k)
    have ht_le : targetVec (thetaVal n row.1) (some T0) row.2 / Λ ≤ 2 / Λ :=
      div_le_div_of_nonneg_right (hT0_le2 row.1 row.2) (le_of_lt hΛpos)
    have hmul : τ * g k row ≤ 2 / Λ := by
      have h1 : τ * g k row ≤ pLam gs k * g k row :=
        mul_le_mul_of_nonneg_right hτle (hg_nn k row)
      linarith
    have hβeq : 2 / (Λ * τ) = β := two_div_Lambda_tau hn
    rw [← hβeq, le_div_iff₀ (mul_pos hΛpos hτpos)]
    have h2 : g k row * (Λ * τ) = Λ * (τ * g k row) := by ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left hmul (le_of_lt hΛpos)
    rw [mul_div_cancel₀ _ (ne_of_gt hΛpos)] at h3
    linarith
  -- Every row where `g k row = 1` lies in the support of EVERY star `gs` to which `k` is assigned!
  have hatt_in_star : ∀ k gs row, assigned k gs → g k row = 1 → gStarVec gs row = 1 := by
    intro k gs row hass hg1
    by_contra hne1
    have h0 : gStarVec gs row = 0 := by
      unfold gStarVec starVec at hne1 ⊢
      split_ifs at hne1 ⊢ <;> first | exact (hne1 rfl).elim | rfl
    have hle := houtside_le_beta k gs row hass h0
    linarith [betaVal_lt_one hn]
  -- Deduce structural locking: all stars assigned to `k` share one block, one coarse node, and distinct coarse edges!
  have hlock_same_block : ∀ k gs₁ gs₂, assigned k gs₁ → assigned k gs₂ → gs₁.1 = gs₂.1 := by
    intro k gs₁ gs₂ h1 h2
    rcases hatt k h1.1 with ⟨row, hrow⟩
    have hs1 := hatt_in_star k gs₁ row h1 hrow
    have hs2 := hatt_in_star k gs₂ row h2 hrow
    have hb1 : row.1 = gs₁.1 := by
      by_contra hne; simp [gStarVec, hne] at hs1
    have hb2 : row.1 = gs₂.1 := by
      by_contra hne; simp [gStarVec, hne] at hs2
    exact hb1.symm.trans hb2
  have hlock_distinct_edge : ∀ k gs₁ gs₂, assigned k gs₁ → assigned k gs₂ →
      gs₁.2.1 = gs₂.2.1 → gs₁ = gs₂ := by
    intro k gs₁ gs₂ h1 h2 hedge
    have hblk := hlock_same_block k gs₁ gs₂ h1 h2
    rcases hatt k h1.1 with ⟨row, hrow⟩
    have hs1 := hatt_in_star k gs₁ row h1 hrow
    have hs2 := hatt_in_star k gs₂ row h2 hrow
    have hb1 : row.1 = gs₁.1 := by by_contra hne; simp [gStarVec, hne] at hs1
    simp only [gStarVec, hb1, ↓reduceIte] at hs1
    have hb2 : row.1 = gs₂.1 := by rw [hb1, hblk]
    simp only [gStarVec, hb2, ↓reduceIte] at hs2
    have hinc1 : gs₁.2.1.incident row.2.1 := by
      by_contra hnot; simp [starVec, hnot] at hs1
    have hinc2 : gs₂.2.1.incident row.2.1 := by
      by_contra hnot; simp [starVec, hnot] at hs2
    have hc1 : row.2.2 ⟨gs₁.2.1, hinc1⟩ = gs₁.2.2 := by
      by_contra hne; simp [starVec, hinc1, hne] at hs1
    have hc2 : row.2.2 ⟨gs₂.2.1, hinc2⟩ = gs₂.2.2 := by
      by_contra hne; simp [starVec, hinc2, hne] at hs2
    have hcopy : gs₁.2.2 = gs₂.2.2 := by
      have heq : (⟨gs₁.2.1, hinc1⟩ : IncidentEdge row.2.1) = ⟨gs₂.2.1, hinc2⟩ := Subtype.ext hedge
      rw [← hc1, ← hc2, heq]
    exact Prod.ext hblk (Prod.ext hedge hcopy)
  have hlock_card_le7 : ∀ k : Fin r, (Finset.univ.filter fun gs : GStar => assigned k gs).card ≤ 7 := by
    intro k
    by_cases hne : (Finset.univ.filter fun gs : GStar => assigned k gs).Nonempty
    · rcases hne with ⟨gs₀, hgs₀⟩
      have hact : k ∈ active := (Finset.mem_filter.mp hgs₀).2.1
      rcases hatt k hact with ⟨row, hrow⟩
      -- Map each assigned `gs` to an incident edge of `row.2.1` injectively!
      have hinc_of : ∀ gs, assigned k gs → gs.2.1.incident row.2.1 := by
        intro gs hass
        have hs := hatt_in_star k gs row hass hrow
        by_contra hnot
        have : gStarVec gs row = 0 := by unfold gStarVec starVec; split_ifs <;> simp [hnot]
        linarith
      let S := Finset.univ.filter fun gs : GStar => assigned k gs
      have hinj : Set.InjOn (fun gs : GStar => gs.2.1) (S : Set GStar) := by
        intro gs₁ h1 gs₂ h2 heq
        exact hlock_distinct_edge k gs₁ gs₂
          (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
          (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2 heq
      have hsub : S.image (fun gs : GStar => gs.2.1) ⊆
          Finset.univ.filter (fun e : CoarseEdge => e.incident row.2.1) := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨gs, hgs, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc_of gs (Finset.mem_filter.mp hgs).2⟩
      have hcard_eq : S.card = (S.image fun gs : GStar => gs.2.1).card :=
        (Finset.card_image_of_injOn hinj).symm
      have hdeg := deg_le_seven row.2.1
      have hcard_inc : (Finset.univ.filter (fun e : CoarseEdge => e.incident row.2.1)).card =
          Fintype.card (IncidentEdge row.2.1) := by
        rw [Fintype.card_subtype]
      calc
        S.card = (S.image fun gs : GStar => gs.2.1).card := hcard_eq
        _ ≤ (Finset.univ.filter (fun e : CoarseEdge => e.incident row.2.1)).card :=
          Finset.card_le_card hsub
        _ = Fintype.card (IncidentEdge row.2.1) := hcard_inc
        _ ≤ 7 := hdeg
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  -- Step 3: Partition active generators into reserved (1 per non-deficient star), remAssigned (`a`), and unassigned (`u`).
  let isExclusive : Fin r → GStar → Prop := fun k gs =>
    assigned k gs ∧ ∀ gs', assigned k gs' → gs' = gs
  let deficient : GStar → Prop := fun gs => ¬ ∃ k : Fin r, isExclusive k gs
  let nonDefStars : Finset GStar := Finset.univ.filter fun gs => ¬ deficient gs
  let defStars : Finset GStar := Finset.univ.filter fun gs => deficient gs
  let b : ℕ := defStars.card
  have hpart_stars : nonDefStars.card + b = 320 * n := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset GStar)
      deficient (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, GStar,
      Fintype.card_prod, Fintype.card_fin, card_star] at h1
    change b + nonDefStars.card = n * 320 at h1
    omega
  -- Choose one exclusive generator for each non-deficient star
  have hex_excl : ∀ gs : GStar, gs ∈ nonDefStars → ∃ k : Fin r, isExclusive k gs := by
    intro gs hgs
    have hnd : ¬ deficient gs := (Finset.mem_filter.mp hgs).2
    simpa [deficient] using hnd
  let pickRes : (gs : GStar) → gs ∈ nonDefStars → Fin r := fun gs hgs =>
    Classical.choose (hex_excl gs hgs)
  let reserved : Finset (Fin r) := nonDefStars.attach.image fun gs => pickRes gs.1 gs.2
  have hres_card : reserved.card = nonDefStars.card := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro ⟨gs₁, h₁⟩ ⟨gs₂, h₂⟩ heq
      have hsp1 := Classical.choose_spec (hex_excl gs₁ h₁)
      have hsp2 := Classical.choose_spec (hex_excl gs₂ h₂)
      have h2' : isExclusive (pickRes gs₁ h₁) gs₂ := by
        dsimp only at heq
        rw [heq]; exact hsp2
      exact Subtype.ext (hsp1.2 gs₂ h2'.1).symm
  let assignedSet : Finset (Fin r) := active.filter fun k => ∃ gs : GStar, assigned k gs
  let remAssigned : Finset (Fin r) := assignedSet \ reserved
  let unassigned : Finset (Fin r) := active.filter fun k => ¬ ∃ gs : GStar, assigned k gs
  let a : ℕ := remAssigned.card
  have hres_sub_ass : reserved ⊆ assignedSet := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨⟨gs, hgs⟩, _, rfl⟩
    have hsp := Classical.choose_spec (hex_excl gs hgs)
    exact Finset.mem_filter.mpr ⟨hsp.1.1, gs, hsp.1⟩
  have hcount : 320 * n + a + unassigned.card ≤ r + b := by
    have hdisj1 : Disjoint assignedSet unassigned := by
      rw [Finset.disjoint_left]; intro k h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hcard_au : assignedSet.card + unassigned.card ≤ r := by
      rw [← Finset.card_union_of_disjoint hdisj1]
      exact le_trans (Finset.card_le_univ _) (by simp)
    have hcard_ass : reserved.card + a = assignedSet.card := by
      dsimp only [a, remAssigned]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hres_sub_ass]
      have := Finset.card_le_card hres_sub_ass
      omega
    omega
  -- Step 4: Claim 4.1 (`10 * b ≤ 7 * a` and `n_g ≥ n - a / 10`)
  -- First show every deficient star `gs` has at least `10` generators in `remAssigned` assigned to it!
  have hdef_ge10 : ∀ gs ∈ defStars,
      10 ≤ (remAssigned.filter fun k => assigned k gs).card := by
    intro gs hgs
    have hdef : deficient gs := (Finset.mem_filter.mp hgs).2
    let A_gs := remAssigned.filter fun k => assigned k gs
    -- Every generator assigned to `gs` lies in `remAssigned` (since `gs` is deficient, no exclusive gen exists for `gs`!)
    have hall_rem : ∀ k : Fin r, assigned k gs → k ∈ A_gs := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hk.1, gs, hk⟩, ?_⟩, hk⟩
      intro hkres
      rcases Finset.mem_image.mp hkres with ⟨⟨gs', hgs'⟩, _, hEq⟩
      have hsp := Classical.choose_spec (hex_excl gs' hgs')
      have hEq' : isExclusive k gs' := hEq ▸ hsp
      have hgsEq : gs = gs' := hEq'.2 gs hk
      exact hdef ⟨k, hgsEq ▸ hEq'⟩
    -- Every `k ∈ A_gs` is assigned to a SECOND star `gs2 k ≠ gs` (in the same block `gs.1`, with a different coarse edge!)
    have hsecond_ex : ∀ k ∈ A_gs, ∃ gs₂ : GStar, assigned k gs₂ ∧ gs₂.1 = gs.1 ∧ gs₂.2.1 ≠ gs.2.1 := by
      intro k hk
      have hk_ass : assigned k gs := (Finset.mem_filter.mp hk).2
      have hnot_excl : ¬ isExclusive k gs := fun he => hdef ⟨k, he⟩
      simp only [isExclusive, hk_ass, true_and, not_forall] at hnot_excl
      rcases hnot_excl with ⟨gs₂, hgs₂_ass, hgs₂_ne⟩
      have hblk := hlock_same_block k gs₂ gs hgs₂_ass hk_ass
      have hedge : gs₂.2.1 ≠ gs.2.1 := fun he => hgs₂_ne (hlock_distinct_edge k gs₂ gs hgs₂_ass hk_ass he)
      exact ⟨gs₂, hgs₂_ass, hblk, hedge⟩
    by_contra hlt10
    push Not at hlt10
    -- Pick one fixed second star `gs2 k` for each `k ∈ A_gs`
    let gs2 : (k : Fin r) → k ∈ A_gs → GStar := fun k hk => Classical.choose (hsecond_ex k hk)
    -- Fix left endpoint `f = CoarseNode.left gs.2.1.1.1` of edge `e₀ = gs.2.1`
    let f : CoarseNode := CoarseNode.left gs.2.1.1.1
    have hf_inc : gs.2.1.incident f := rfl
    let e₀ : IncidentEdge f := ⟨gs.2.1, hf_inc⟩
    -- Consider the space `Ω := { σ : IncidentEdge f → Fin 10 // σ e₀ = gs.2.2 }`
    let Ω := { σ : IncidentEdge f → Fin NCopies // σ e₀ = gs.2.2 }
    have hΩ_pos : 0 < Fintype.card Ω := by
      apply Fintype.card_pos_iff.mpr
      exact ⟨⟨fun _ => gs.2.2, rfl⟩⟩
    -- For each `k ∈ A_gs`, count how many `σ ∈ Ω` lie in the support of `gs2 k hk`
    let badSet : (k : Fin r) → k ∈ A_gs → Finset Ω := fun k hk =>
      Finset.univ.filter fun σ : Ω => gStarVec (gs2 k hk) (gs.1, ⟨f, σ.1⟩) = 1
    have hbad_le : ∀ (k : Fin r) (hk : k ∈ A_gs), 10 * (badSet k hk).card ≤ Fintype.card Ω := by
      intro k hk
      have hsp := Classical.choose_spec (hsecond_ex k hk)
      let st2 := (gs2 k hk).2
      by_cases hinc2 : st2.1.incident f
      · let e₂ : IncidentEdge f := ⟨st2.1, hinc2⟩
        have he₂_ne : e₂ ≠ e₀ := fun h => hsp.2.2 (congrArg Subtype.val h)
        -- Bijection `Fin 10 × { σ : Ω // σ.1 e₂ = st2.2 } ≃ Ω`
        let S2 := { σ : Ω // σ.1 e₂ = st2.2 }
        let eqvΩ : Fin NCopies × S2 ≃ Ω :=
          { toFun := fun ⟨d, σ⟩ =>
              ⟨Function.update σ.1.1 e₂ d, by
                rw [Function.update_of_ne he₂_ne.symm]; exact σ.1.2⟩
            invFun := fun σ =>
              (σ.1 e₂, ⟨⟨Function.update σ.1 e₂ st2.2, by
                rw [Function.update_of_ne he₂_ne.symm]; exact σ.2⟩, by simp⟩)
            left_inv := fun ⟨d, σ⟩ => by
              ext
              · simp
              · rename_i e
                by_cases h : e = e₂
                · subst h; simp [σ.2]
                · simp [Function.update_of_ne h]
            right_inv := fun σ => by
              ext e
              by_cases h : e = e₂
              · subst h; simp
              · simp [Function.update_of_ne h] }
        have hcard_eq : 10 * Fintype.card S2 = Fintype.card Ω := by
          have := Fintype.card_congr eqvΩ
          simpa [Fintype.card_prod, NCopies] using this
        have hsub : badSet k hk ⊆ Finset.univ.filter (fun σ : Ω => σ.1 e₂ = st2.2) := by
          intro σ hσ
          have h1 : gStarVec (gs2 k hk) (gs.1, ⟨f, σ.1⟩) = 1 := (Finset.mem_filter.mp hσ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_⟩
          by_contra hne
          have h0 : gStarVec (gs2 k hk) (gs.1, ⟨f, σ.1⟩) = 0 := by
            simp [gStarVec, starVec, hsp.2.1, st2, hinc2, e₂, hne]
          linarith
        have hle1 : (badSet k hk).card ≤ Fintype.card S2 := by
          rw [Fintype.card_subtype]; exact Finset.card_le_card hsub
        omega
      · have hempty : badSet k hk = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro σ hσ
          have h1 : gStarVec (gs2 k hk) (gs.1, ⟨f, σ.1⟩) = 1 := (Finset.mem_filter.mp hσ).2
          have h0 : gStarVec (gs2 k hk) (gs.1, ⟨f, σ.1⟩) = 0 := by
            simp [gStarVec, starVec, hsp.2.1, st2, hinc2]
          linarith
        simp [hempty]
    -- Union of `badSet k hk` over `k ∈ A_gs` (`< 10` sets) has card `< |Ω|`!
    let allBad : Finset Ω := A_gs.attach.biUnion fun x => badSet x.1 x.2
    have hallBad_lt : allBad.card < Fintype.card Ω := by
      have h1 : 10 * allBad.card ≤ A_gs.card * Fintype.card Ω := by
        calc
          10 * allBad.card ≤ 10 * ∑ x ∈ A_gs.attach, (badSet x.1 x.2).card :=
            Nat.mul_le_mul_left 10 Finset.card_biUnion_le
          _ = ∑ x ∈ A_gs.attach, 10 * (badSet x.1 x.2).card := by rw [Finset.mul_sum]
          _ ≤ ∑ _x ∈ A_gs.attach, Fintype.card Ω :=
            Finset.sum_le_sum fun x _ => hbad_le x.1 x.2
          _ = A_gs.card * Fintype.card Ω := by simp
      have h2 : A_gs.card * Fintype.card Ω < 10 * Fintype.card Ω :=
        Nat.mul_lt_mul_of_pos_right hlt10 hΩ_pos
      omega
    -- Pick `σ₀ ∈ Ω \ allBad`!
    have hex_good_σ : ∃ σ₀ : Ω, σ₀ ∉ allBad := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset Ω) ⊆ allBad := fun σ _ => hall σ
      have := Finset.card_le_card hsub
      simp only [Finset.card_univ] at this
      omega
    rcases hex_good_σ with ⟨σ₀, hσ₀_not⟩
    let row₀ : Fin n × BlockRow := (gs.1, ⟨f, σ₀.1⟩)
    have hstar1 : gStarVec gs row₀ = 1 := by
      simp [gStarVec, starVec, row₀, f, hf_inc, e₀, σ₀.2]
    -- At `row₀`, every `k : Fin r` contributes at most `2 * β + τ` to `∑ k, pLam gs k * g k row₀`!
    have hterm_le : ∀ k : Fin r, pLam gs k * g k row₀ ≤ 2 * β + τ := by
      intro k
      by_cases hass : assigned k gs
      · have hkA : k ∈ A_gs := hall_rem k hass
        have hnotbad : σ₀ ∉ badSet k hkA := fun hmem =>
          hσ₀_not (Finset.mem_biUnion.mpr ⟨⟨k, hkA⟩, Finset.mem_attach _ _, hmem⟩)
        have hgs2_0 : gStarVec (gs2 k hkA) row₀ = 0 := by
          have hne1 : gStarVec (gs2 k hkA) row₀ ≠ 1 := fun h1 =>
            hnotbad (Finset.mem_filter.mpr ⟨Finset.mem_univ σ₀, h1⟩)
          unfold gStarVec starVec at hne1 ⊢
          split_ifs at hne1 ⊢ <;> first | exact (hne1 rfl).elim | rfl
        have hsp := Classical.choose_spec (hsecond_ex k hkA)
        have hg_le : g k row₀ ≤ β := houtside_le_beta k (gs2 k hkA) row₀ hsp.1 hgs2_0
        have hp_le := hpLam_le2 gs k
        have h1 : pLam gs k * g k row₀ ≤ 2 * β :=
          mul_le_mul hp_le hg_le (hg_nn k row₀) (by norm_num)
        linarith
      · by_cases hact : k ∈ active
        · have hlt_τ : pLam gs k < τ := by
            by_contra hge; push Not at hge; exact hass ⟨hact, hge⟩
          have h1 : pLam gs k * g k row₀ ≤ τ * 1 :=
            mul_le_mul (le_of_lt hlt_τ) (hg_le1 k row₀) (hg_nn k row₀) (le_of_lt hτpos)
          have hβpos := betaVal_pos hn
          linarith
        · have h0 : ¬ (0 < maxG k) := fun hp => hact (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩)
          have hβpos := betaVal_pos hn
          simp only [pLam, lam, h0, ↓reduceIte, zero_div, zero_mul]
          linarith
    have hsum_le : ∑ k : Fin r, pLam gs k * g k row₀ ≤ (HVal n : ℝ) * (2 * β + τ) := by
      calc
        ∑ k : Fin r, pLam gs k * g k row₀
            ≤ ∑ _k : Fin r, (2 * β + τ) := Finset.sum_le_sum fun k _ => hterm_le k
        _ = (r : ℝ) * (2 * β + τ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (HVal n : ℝ) * (2 * β + τ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by linarith [betaVal_pos hn, tauVal_pos hn])
    have hsum_ge1 : 1 ≤ ∑ k : Fin r, pLam gs k * g k row₀ := by
      rw [hprobe_rep gs row₀, hstar1]
      have : 0 ≤ targetVec (thetaVal n row₀.1) (some T0) row₀.2 / Λ :=
        div_nonneg (targetVec_nonneg (thetaVal_pos _) (thetaVal_lt_one _) _ _) (le_of_lt hΛpos)
      linarith
    linarith [H_mul_two_beta_add_tau_lt_one hn]
  -- Double counting gives `10 * b ≤ 7 * a`!
  have hb_le : 10 * b ≤ 7 * a := by
    have h1 : 10 * b ≤ ∑ gs ∈ defStars, (remAssigned.filter fun k => assigned k gs).card := by
      calc
        10 * b = ∑ _gs ∈ defStars, 10 := by simp [b, mul_comm]
        _ ≤ ∑ gs ∈ defStars, (remAssigned.filter fun k => assigned k gs).card :=
          Finset.sum_le_sum fun gs hgs => hdef_ge10 gs hgs
    have h2 : ∑ gs ∈ defStars, (remAssigned.filter fun k => assigned k gs).card =
        ∑ k ∈ remAssigned, (defStars.filter fun gs => assigned k gs).card := by
      simp_rw [Finset.card_eq_sum_ones]
      calc
        ∑ gs ∈ defStars, ∑ _k ∈ remAssigned.filter (fun k => assigned k gs), 1
            = ∑ gs ∈ defStars, ∑ k ∈ remAssigned, if assigned k gs then 1 else 0 := by
              refine Finset.sum_congr rfl fun gs _ => by rw [Finset.sum_filter]
        _ = ∑ k ∈ remAssigned, ∑ gs ∈ defStars, if assigned k gs then 1 else 0 := Finset.sum_comm
        _ = ∑ k ∈ remAssigned, ∑ _gs ∈ defStars.filter (fun gs => assigned k gs), 1 := by
              refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_filter]
    have h3 : ∑ k ∈ remAssigned, (defStars.filter fun gs => assigned k gs).card ≤ 7 * a := by
      calc
        ∑ k ∈ remAssigned, (defStars.filter fun gs => assigned k gs).card
            ≤ ∑ k ∈ remAssigned, (Finset.univ.filter fun gs : GStar => assigned k gs).card :=
              Finset.sum_le_sum fun k _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        _ ≤ ∑ _k ∈ remAssigned, 7 := Finset.sum_le_sum fun k _ => hlock_card_le7 k
        _ = 7 * a := by simp [a, mul_comm]
    omega
  -- Marked stars and good blocks
  let marked : GStar → Prop := fun gs => ∃ k ∈ remAssigned, assigned k gs
  let G_good : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
    ∀ e : CoarseEdge, ∃ c : Fin NCopies, ¬ marked (i, (e, c))
  have hgood_ge : 10 * (n - G_good.card) ≤ a := by
    let badBlocks := Finset.univ \ G_good
    have hbad_card : badBlocks.card = n - G_good.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    -- Every bad block `i` has a coarse edge `e_i` all 10 copies of which are marked,
    -- giving 10 distinct generators in `remAssigned` assigned to block `i` (and disjoint across blocks!).
    have hex_bad_edge : ∀ i ∈ badBlocks, ∃ e : CoarseEdge, ∀ c : Fin NCopies, marked (i, (e, c)) := by
      intro i hi
      have hnot : ¬ (∀ e : CoarseEdge, ∃ c : Fin NCopies, ¬ marked (i, (e, c))) := by
        intro hg
        have := (Finset.mem_sdiff.mp hi).2
        exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hg⟩)
      push Not at hnot
      exact hnot
    let genInBlock : Fin n → Finset (Fin r) := fun i =>
      remAssigned.filter fun k => ∃ st : Star, assigned k (i, st)
    have hge10_bad : ∀ i ∈ badBlocks, 10 ≤ (genInBlock i).card := by
      intro i hi
      obtain ⟨e, he⟩ := hex_bad_edge i hi
      choose pickK hpickMem hpickAss using he
      have hinj : Function.Injective pickK := by
        intro c₁ c₂ hEq
        have h1 := hpickAss c₁
        have h2 := hpickAss c₂
        rw [← hEq] at h2
        have hgs := hlock_distinct_edge (pickK c₁) (i, (e, c₁)) (i, (e, c₂)) h1 h2 rfl
        exact congrArg (fun x : GStar => x.2.2) hgs
      have hsub : Finset.univ.image pickK ⊆ genInBlock i := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨c, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨hpickMem c, (e, c), hpickAss c⟩
      have hcard_im : (Finset.univ.image pickK).card = 10 := by
        rw [Finset.card_image_of_injective _ hinj]; simp [NCopies]
      have := Finset.card_le_card hsub
      omega
    have hdisj : Set.PairwiseDisjoint (badBlocks : Set (Fin n)) genInBlock := by
      intro i₁ _ i₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro k h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨st₁, hs₁⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨st₂, hs₂⟩
      exact hne (hlock_same_block k (i₁, st₁) (i₂, st₂) hs₁ hs₂)
    have hbiUnion_sub : badBlocks.biUnion genInBlock ⊆ remAssigned := by
      intro k hk
      rcases Finset.mem_biUnion.mp hk with ⟨i, _, hki⟩
      exact (Finset.mem_filter.mp hki).1
    calc
      10 * (n - G_good.card) = 10 * badBlocks.card := by rw [hbad_card]
      _ = ∑ _i ∈ badBlocks, 10 := by simp [mul_comm]
      _ ≤ ∑ i ∈ badBlocks, (genInBlock i).card := Finset.sum_le_sum hge10_bad
      _ = (badBlocks.biUnion genInBlock).card := (Finset.card_biUnion hdisj).symm
      _ ≤ remAssigned.card := Finset.card_le_card hbiUnion_sub
  -- Step 5: Choose unmarked copies `γ i e` for good blocks `i ∈ G_good`, and prove Claim 4.2!
  let γ : Fin n → CoarseEdge → Fin NCopies := fun i e =>
    if h : i ∈ G_good then Classical.choose ((Finset.mem_filter.mp h).2 e) else 0
  have hγ_unmarked : ∀ i ∈ G_good, ∀ e : CoarseEdge, ¬ marked (i, (e, γ i e)) := by
    intro i hi e
    simp only [γ, hi, ↓reduceDIte]
    exact Classical.choose_spec ((Finset.mem_filter.mp hi).2 e)
  -- Helper: exact evaluation of `Phi0` and `PhiP1` on targets and stars
  have hPhi0_target : ∀ (tgt : Fin n → Target) (i : Fin n),
      Phi0 γ i (fun row => MnMat n row (fun j => (tgt j, none))) = 1 := by
    intro tgt i
    unfold Phi0 MnMat blockMat targetVec selRow
    cases hti : tgt i with
    | some T =>
      simp only [hti]
      have hL : ∑ s : Fin 5, coarseTarget (thetaVal n i) (some T) (CoarseNode.left s) = 3 := by
        simp only [coarseTarget, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact_mod_cast B_card_three T
      have hR : ∑ rn : RightNode, coarseTarget (thetaVal n i) (some T) (CoarseNode.right rn) = 2 := by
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
        rw [← Equiv.sum_comp eqvR.symm, Fintype.sum_sum_type, Fintype.sum_bool]
        simp [eqvR, coarseTarget]
      linarith
    | none =>
      simp only [hti]
      have hL : ∑ s : Fin 5, coarseTarget (thetaVal n i) none (CoarseNode.left s) = 5 := by
        simp [coarseTarget]
      have hR : ∑ rn : RightNode, coarseTarget (thetaVal n i) none (CoarseNode.right rn) = 4 := by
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
        rw [← Equiv.sum_comp eqvR.symm, Fintype.sum_sum_type, Fintype.sum_bool]
        simp [eqvR, coarseTarget]; ring
      linarith
  have hPhiP1_target : ∀ (tgt : Fin n → Target) (i : Fin n), tgt i = none →
      PhiP1 γ i (fun row => MnMat n row (fun j => (tgt j, none))) = thetaVal n i := by
    intro tgt i hti
    unfold PhiP1 MnMat blockMat targetVec selRow
    simp only [hti, coarseTarget]; ring
  have hPhi0_star : ∀ (i : Fin n) (gs : GStar), Phi0 γ i (gStarVec gs) = 0 := by
    intro i gs
    unfold Phi0 gStarVec starVec selRow
    by_cases hb : i = gs.1
    · subst hb
      by_cases hc : γ gs.1 gs.2.1 = gs.2.2
      · have hL : ∑ s : Fin 5, (if h : gs.2.1.incident (CoarseNode.left s) then
            if γ gs.1 gs.2.1 = gs.2.2 then (1 : ℝ) else 0 else 0) = 1 := by
          have hrew : ∀ s : Fin 5,
              (if h : gs.2.1.incident (CoarseNode.left s) then
                if γ gs.1 gs.2.1 = gs.2.2 then (1 : ℝ) else 0 else 0) =
              if gs.2.1.1.1 = s then 1 else 0 := by
            intro s; simp only [CoarseEdge.incident, hc, ↓reduceIte]; split_ifs <;> rfl
          simp_rw [hrew]; simp
        have hR : ∑ rn : RightNode, (if h : gs.2.1.incident (CoarseNode.right rn) then
            if γ gs.1 gs.2.1 = gs.2.2 then (1 : ℝ) else 0 else 0) = 1 := by
          have hrew : ∀ rn : RightNode,
              (if h : gs.2.1.incident (CoarseNode.right rn) then
                if γ gs.1 gs.2.1 = gs.2.2 then (1 : ℝ) else 0 else 0) =
              if gs.2.1.1.2 = rn then 1 else 0 := by
            intro rn; simp only [CoarseEdge.incident, hc, ↓reduceIte]; split_ifs <;> rfl
          simp_rw [hrew]; simp
        simp only [↓reduceIte]
        rw [hL, hR]; ring
      · simp [hc]
    · simp [hb]
  -- Helper: bound `|Phi0 γ i v| ≤ 16 * M` and `|PhiP1 γ i v| ≤ 4 * M` whenever `|v| ≤ M` on all selected rows
  have hPhi0_abs_le : ∀ (i : Fin n) (v : (Fin n × BlockRow) → ℝ) (M : ℝ),
      (∀ f : CoarseNode, |v (i, selRow γ i f)| ≤ M) → |Phi0 γ i v| ≤ 16 * M := by
    intro i v M hM
    unfold Phi0
    have h1 : |∑ s : Fin 5, v (i, selRow γ i (CoarseNode.left s))| ≤ 5 * M := by
      calc
        |∑ s : Fin 5, v (i, selRow γ i (CoarseNode.left s))|
            ≤ ∑ s : Fin 5, |v (i, selRow γ i (CoarseNode.left s))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s : Fin 5, M := Finset.sum_le_sum fun s _ => hM _
        _ = 5 * M := by simp
    have h2 : |∑ rn : RightNode, v (i, selRow γ i (CoarseNode.right rn))| ≤ 11 * M := by
      have hcardR : Fintype.card RightNode = 11 := by decide
      calc
        |∑ rn : RightNode, v (i, selRow γ i (CoarseNode.right rn))|
            ≤ ∑ rn : RightNode, |v (i, selRow γ i (CoarseNode.right rn))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _rn : RightNode, M := Finset.sum_le_sum fun rn _ => hM _
        _ = 11 * M := by simp [hcardR]
    have htri := abs_sub (∑ s : Fin 5, v (i, selRow γ i (CoarseNode.left s)))
      (∑ rn : RightNode, v (i, selRow γ i (CoarseNode.right rn)))
    linarith
  have hPhiP1_abs_le : ∀ (i : Fin n) (v : (Fin n × BlockRow) → ℝ) (M : ℝ),
      (∀ f : CoarseNode, |v (i, selRow γ i f)| ≤ M) → |PhiP1 γ i v| ≤ 4 * M := by
    intro i v M hM
    unfold PhiP1
    have h0 := abs_le.mp (hM (CoarseNode.left 0))
    have h1 := abs_le.mp (hM (CoarseNode.left 1))
    have h2 := abs_le.mp (hM (CoarseNode.left 2))
    have hp := abs_le.mp (hM (CoarseNode.right RightNode.p1))
    rw [abs_le]
    constructor <;> linarith
  -- Coefficient bound on small targets: `lam (smallCol tgt) k ≤ 3`
  have hlam_small_le3 : ∀ (tgt : Fin n → Target) (k : Fin r),
      lam (fun j => (tgt j, none)) k ≤ 3 := by
    intro tgt k
    by_cases hact : k ∈ active
    · rcases hatt k hact with ⟨row, hrow⟩
      have h1 := hlam_le_entry (fun j => (tgt j, none)) k row hrow
      have h2 : MnMat n row (fun j => (tgt j, none)) < 3 := by
        unfold MnMat blockMat
        exact targetVec_lt_three (thetaVal_pos _) (thetaVal_lt_one _) _ _
      linarith
    · have h0 : ¬ (0 < maxG k) := fun hp => hact (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩)
      simp [lam, h0]
  -- Core per-generator error bound for every `k ∉ unassigned`
  have herr_per_gen : ∀ (tgt : Fin n → Target) (i : Fin n), i ∈ G_good →
      ∀ k : Fin r, k ∉ unassigned →
        |lam (fun j => (tgt j, none)) k * Phi0 γ i (g k)| ≤ 48 * ε / (1 - ε) ∧
        (tgt i = none → |lam (fun j => (tgt j, none)) k * PhiP1 γ i (g k)| ≤ 48 * ε / (1 - ε)) := by
    intro tgt i hi k hk_not_u
    have hε0 : 0 < ε := by
      unfold ε epsVal; have := LambdaVal_pos hn; have := tauVal_pos hn; positivity
    have h1mε : 0 < 1 - ε := by linarith [epsVal_lt_half hn]
    have h48nn : 0 ≤ 48 * ε / (1 - ε) := by positivity
    by_cases hact : k ∈ active
    · -- `k ∈ active` and `k ∉ unassigned`, so `k ∈ assignedSet`!
      have hk_ass : ∃ gs : GStar, assigned k gs := by
        by_contra hnot; exact hk_not_u (Finset.mem_filter.mpr ⟨hact, hnot⟩)
      -- Split: either `k` is assigned to a MARKED star, or `k` is the UNIQUE generator assigned to an UNMARKED star `gs`!
      by_cases hmarked_k : ∃ gs : GStar, assigned k gs ∧ marked gs
      · rcases hmarked_k with ⟨gs, hkg, hmark⟩
        have hzero_sel : ∀ f : CoarseNode, gStarVec gs (i, selRow γ i f) = 0 := by
          intro f
          unfold gStarVec starVec selRow
          by_cases hb : i = gs.1
          · subst hb
            simp only [↓reduceIte]
            by_cases hinc : gs.2.1.incident f
            · simp only [hinc, ↓reduceDIte]
              have hne : γ gs.1 gs.2.1 ≠ gs.2.2 := by
                intro heq
                have hunm := hγ_unmarked gs.1 hi gs.2.1
                rw [heq] at hunm
                exact hunm hmark
              simp [hne]
            · simp [hinc]
          · simp [hb]
        have hg_le_β : ∀ f : CoarseNode, |g k (i, selRow γ i f)| ≤ β := by
          intro f
          rw [abs_of_nonneg (hg_nn k _)]
          exact houtside_le_beta k gs _ hkg (hzero_sel f)
        have hβ_le : β ≤ ε / (1 - ε) := betaVal_le_epsVal_div hn
        have hlam_le3 := hlam_small_le3 tgt k
        have hlam_nn0 := hlam_nn (fun j => (tgt j, none)) k
        constructor
        · rw [abs_mul, abs_of_nonneg hlam_nn0]
          have h1 := hPhi0_abs_le i (g k) β hg_le_β
          have h2 : lam (fun j => (tgt j, none)) k * |Phi0 γ i (g k)| ≤ 3 * (16 * (ε / (1 - ε))) :=
            mul_le_mul hlam_le3 (by linarith) (abs_nonneg _) (by norm_num)
          linarith [show 3 * (16 * (ε / (1 - ε))) = 48 * ε / (1 - ε) by ring]
        · intro _
          rw [abs_mul, abs_of_nonneg hlam_nn0]
          have h1 := hPhiP1_abs_le i (g k) β hg_le_β
          have hβnn : 0 ≤ β := le_of_lt (betaVal_pos hn)
          have h2 : lam (fun j => (tgt j, none)) k * |PhiP1 γ i (g k)| ≤ 3 * (16 * (ε / (1 - ε))) :=
            mul_le_mul hlam_le3 (by linarith) (abs_nonneg _) (by norm_num)
          linarith [show 3 * (16 * (ε / (1 - ε))) = 48 * ε / (1 - ε) by ring]
      · -- No star assigned to `k` is marked! In particular `k ∉ remAssigned`, so `k ∈ reserved`,
        -- and `k` is the UNIQUE generator in all of `Fin r` assigned to its unmarked star `gs`!
        rcases hk_ass with ⟨gs, hkg⟩
        have hgs_unmarked : ¬ marked gs := fun hm => hmarked_k ⟨gs, hkg, hm⟩
        have huniq : ∀ j : Fin r, j ≠ k → ¬ assigned j gs := by
          intro j hjk hjg
          -- If `j ∈ remAssigned`, then `gs` is marked, contradiction!
          by_cases hjrem : j ∈ remAssigned
          · exact hgs_unmarked ⟨j, hjrem, hjg⟩
          · -- Otherwise `j ∈ reserved` (since `j ∈ assignedSet \ remAssigned`)
            have hjres : j ∈ reserved := by
              have hjass : j ∈ assignedSet := Finset.mem_filter.mpr ⟨hjg.1, gs, hjg⟩
              by_contra hnot
              exact hjrem (Finset.mem_sdiff.mpr ⟨hjass, hnot⟩)
            have hkres : k ∈ reserved := by
              have hkass : k ∈ assignedSet := Finset.mem_filter.mpr ⟨hkg.1, gs, hkg⟩
              by_contra hnot
              exact hgs_unmarked ⟨k, Finset.mem_sdiff.mpr ⟨hkass, hnot⟩, hkg⟩
            rcases Finset.mem_image.mp hjres with ⟨⟨gs1, hgs1⟩, _, hjEq⟩
            rcases Finset.mem_image.mp hkres with ⟨⟨gs2, hgs2⟩, _, hkEq⟩
            have hsp1 := Classical.choose_spec (hex_excl gs1 hgs1)
            have hsp2 := Classical.choose_spec (hex_excl gs2 hgs2)
            have h1 : isExclusive j gs1 := hjEq ▸ hsp1
            have h2 : isExclusive k gs2 := hkEq ▸ hsp2
            have heq1 : gs = gs1 := h1.2 gs hjg
            have heq2 : gs = gs2 := h2.2 gs hkg
            have hgs12 : gs1 = gs2 := heq1.symm.trans heq2
            subst hgs12
            exact hjk (hjEq.symm.trans hkEq)
        -- Now prove `∀ row, |pLam gs k * g k row - gStarVec gs row| ≤ ε` and `1 - ε ≤ pLam gs k`!
        let c := pLam gs k
        have happrox : ∀ row : Fin n × BlockRow, |c * g k row - gStarVec gs row| ≤ ε := by
          intro row
          have hrep_gs := hprobe_rep gs row
          have hsum_split : ∑ j : Fin r, pLam gs j * g j row =
              c * g k row + ∑ j ∈ Finset.univ.erase k, pLam gs j * g j row := by
            rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ k)]
          have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase k, pLam gs j * g j row :=
            Finset.sum_nonneg fun j _ => mul_nonneg (hpLam_nn gs j) (hg_nn j row)
          have hrest_le : ∑ j ∈ Finset.univ.erase k, pLam gs j * g j row ≤ (HVal n : ℝ) * τ := by
            calc
              ∑ j ∈ Finset.univ.erase k, pLam gs j * g j row
                  ≤ ∑ _j ∈ Finset.univ.erase k, τ := by
                    refine Finset.sum_le_sum fun j hj => ?_
                    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
                    have hnot_ass := huniq j hne
                    by_cases hjact : j ∈ active
                    · have hlt : pLam gs j < τ := by
                        by_contra hge; push Not at hge; exact hnot_ass ⟨hjact, hge⟩
                      exact le_trans (mul_le_mul_of_nonneg_left (hg_le1 j row) (hpLam_nn gs j))
                        (by linarith)
                    · have h0 : ¬ (0 < maxG j) := fun hp =>
                        hjact (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
                      simp only [pLam, lam, h0, ↓reduceIte, zero_div, zero_mul]
                      exact le_of_lt hτpos
              _ = ((Finset.univ.erase k).card : ℝ) * τ := by simp
              _ ≤ (HVal n : ℝ) * τ := by
                    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hτpos)
                    have h1 : (Finset.univ.erase k).card ≤ r := by
                      have := Finset.card_le_univ (Finset.univ.erase k); simpa using this
                    exact_mod_cast le_trans h1 hr
          have ht_nn : 0 ≤ targetVec (thetaVal n row.1) (some T0) row.2 / Λ :=
            div_nonneg (targetVec_nonneg (thetaVal_pos _) (thetaVal_lt_one _) _ _) (le_of_lt hΛpos)
          have ht_le : targetVec (thetaVal n row.1) (some T0) row.2 / Λ ≤ 2 / Λ :=
            div_le_div_of_nonneg_right (hT0_le2 row.1 row.2) (le_of_lt hΛpos)
          rw [abs_le]
          constructor
          · have : 0 ≤ 2 / Λ := div_nonneg (by norm_num) (le_of_lt hΛpos)
            dsimp only [ε, epsVal]; linarith
          · have : 0 ≤ (HVal n : ℝ) * τ := by positivity
            dsimp only [ε, epsVal]; linarith
        have hc_ge : 1 - ε ≤ c := by
          let row1 : Fin n × BlockRow := (gs.1, ⟨CoarseNode.left gs.2.1.1.1, fun _ => gs.2.2⟩)
          have hs1 : gStarVec gs row1 = 1 := by
            simp [gStarVec, starVec, row1, CoarseEdge.incident]
          have h1 := (abs_le.mp (happrox row1)).1
          rw [hs1] at h1
          have h2 : c * g k row1 ≤ c := by
            have := mul_le_mul_of_nonneg_left (hg_le1 k row1) (hpLam_nn gs k)
            linarith
          linarith
        have hc_pos : 0 < c := by linarith
        have hlam_le3 := hlam_small_le3 tgt k
        have hlam_nn0 := hlam_nn (fun j => (tgt j, none)) k
        constructor
        · -- `|Phi0 γ i (g k)| ≤ 16 * ε / (1 - ε)`
          have hlin : c * Phi0 γ i (g k) = Phi0 γ i (fun row => c * g k row - gStarVec gs row) := by
            unfold Phi0
            have h0 := hPhi0_star i gs
            unfold Phi0 at h0
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
            linarith
          have habs : |c * Phi0 γ i (g k)| ≤ 16 * ε := by
            rw [hlin]
            exact hPhi0_abs_le i (fun row => c * g k row - gStarVec gs row) ε (fun f => happrox _)
          rw [abs_mul, abs_of_pos hc_pos] at habs
          have hPhi_le : |Phi0 γ i (g k)| ≤ 16 * ε / (1 - ε) := by
            rw [le_div_iff₀ h1mε]
            have : (1 - ε) * |Phi0 γ i (g k)| ≤ c * |Phi0 γ i (g k)| :=
              mul_le_mul_of_nonneg_right hc_ge (abs_nonneg _)
            linarith
          rw [abs_mul, abs_of_nonneg hlam_nn0]
          have h2 : lam (fun j => (tgt j, none)) k * |Phi0 γ i (g k)| ≤ 3 * (16 * ε / (1 - ε)) :=
            mul_le_mul hlam_le3 hPhi_le (abs_nonneg _) (by norm_num)
          linarith [show 3 * (16 * ε / (1 - ε)) = 48 * ε / (1 - ε) by ring]
        · intro hti_none
          by_cases hstarP1 : PhiP1 γ i (gStarVec gs) = 0
          · have hlin : c * PhiP1 γ i (g k) = PhiP1 γ i (fun row => c * g k row - gStarVec gs row) := by
              unfold PhiP1 at hstarP1 ⊢
              linarith
            have habs : |c * PhiP1 γ i (g k)| ≤ 4 * ε := by
              rw [hlin]
              exact hPhiP1_abs_le i (fun row => c * g k row - gStarVec gs row) ε (fun f => happrox _)
            rw [abs_mul, abs_of_pos hc_pos] at habs
            have hPhi_le : |PhiP1 γ i (g k)| ≤ 16 * ε / (1 - ε) := by
              rw [le_div_iff₀ h1mε]
              have : (1 - ε) * |PhiP1 γ i (g k)| ≤ c * |PhiP1 γ i (g k)| :=
                mul_le_mul_of_nonneg_right hc_ge (abs_nonneg _)
              linarith
            rw [abs_mul, abs_of_nonneg hlam_nn0]
            have h2 : lam (fun j => (tgt j, none)) k * |PhiP1 γ i (g k)| ≤ 3 * (16 * ε / (1 - ε)) :=
              mul_le_mul hlam_le3 hPhi_le (abs_nonneg _) (by norm_num)
            linarith [show 3 * (16 * ε / (1 - ε)) = 48 * ε / (1 - ε) by ring]
          · -- `PhiP1 γ i (gStarVec gs) ≠ 0` forces `gs.1 = i`, `γ i gs.2.1 = gs.2.2`, and `gs.2.1.1.2 = triple T`!
            -- Then `g k` is positive at `row_T = (i, selRow γ i (right (triple T)))` where `v_{P(θ_i)} = 0`,
            -- forcing `lam (smallCol tgt) k = 0`!
            have hlam0 : lam (fun j => (tgt j, none)) k = 0 := by
              have hblk : i = gs.1 := by
                by_contra hne; apply hstarP1; simp [PhiP1, gStarVec, hne]
              have hcopy : γ gs.1 gs.2.1 = gs.2.2 := by
                by_contra hne
                apply hstarP1
                unfold PhiP1 gStarVec starVec selRow
                simp [hblk, hne]
              -- Case on `gs.2.1.1.2 : RightNode`: for `p1` and `p2`, `PhiP1 γ i (gStarVec gs) = 0`!
              cases hrn : gs.2.1.1.2 with
              | p1 =>
                exfalso; apply hstarP1
                have hs012 : gs.2.1.1.1 = 0 ∨ gs.2.1.1.1 = 1 ∨ gs.2.1.1.1 = 2 := by
                  have hmem := gs.2.1.2; rw [hrn] at hmem
                  simpa [RightNode.elems] using hmem
                unfold PhiP1 gStarVec starVec selRow
                simp only [hblk, ↓reduceIte, CoarseEdge.incident, hrn, hcopy]
                rcases hs012 with h | h | h <;> simp [h]
              | p2 =>
                exfalso; apply hstarP1
                have hs34 : gs.2.1.1.1 = 3 ∨ gs.2.1.1.1 = 4 := by
                  have hmem := gs.2.1.2; rw [hrn] at hmem
                  simpa [RightNode.elems] using hmem
                unfold PhiP1 gStarVec starVec selRow
                simp only [hblk, ↓reduceIte, CoarseEdge.incident, hrn, hcopy]
                rcases hs34 with h | h <;> simp [h]
              | triple T =>
                let rowT : Fin n × BlockRow := (i, selRow γ i (CoarseNode.right (RightNode.triple T)))
                have hsT : gStarVec gs rowT = 1 := by
                  dsimp only [rowT]
                  unfold gStarVec starVec selRow
                  simp [hblk, CoarseEdge.incident, hrn, hcopy]
                have hgk_pos : 0 < g k rowT := by
                  have h1 := (abs_le.mp (happrox rowT)).1
                  rw [hsT] at h1
                  by_contra hle; push Not at hle
                  have h0 : g k rowT = 0 := le_antisymm hle (hg_nn k rowT)
                  rw [h0, mul_zero] at h1; linarith
                have hM0 : MnMat n rowT (fun j => (tgt j, none)) = 0 := by
                  simp [MnMat, blockMat, targetVec, rowT, selRow, hti_none, coarseTarget]
                have hrepT := hrep (fun j => (tgt j, none)) rowT
                rw [hM0] at hrepT
                have hterm_le0 : lam (fun j => (tgt j, none)) k * g k rowT ≤ 0 := by
                  have hle := Finset.single_le_sum
                    (fun j _ => mul_nonneg (hlam_nn (fun l => (tgt l, none)) j) (hg_nn j rowT))
                    (Finset.mem_univ k)
                  linarith
                have hprod0 : lam (fun j => (tgt j, none)) k * g k rowT = 0 :=
                  le_antisymm hterm_le0 (mul_nonneg hlam_nn0 (le_of_lt hgk_pos))
                rcases mul_eq_zero.mp hprod0 with h | h
                · exact h
                · linarith
            rw [hlam0, zero_mul, abs_zero]
            exact h48nn
    · -- `k ∉ active`, so `lam _ k = 0`!
      have h0 : ¬ (0 < maxG k) := fun hp => hact (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hp⟩)
      simp [lam, h0, h48nn]
  -- Assemble Claim 4.2 for `Phi0` and `PhiP1`
  have hPhi0_final : ∀ (tgt : Fin n → Target) (i : Fin n), i ∈ G_good →
      |∑ k ∈ unassigned, lam (fun j => (tgt j, none)) k * Phi0 γ i (g k) - 1| ≤ deltaVal n := by
    intro tgt i hi
    have htotal : ∑ k : Fin r, lam (fun j => (tgt j, none)) k * Phi0 γ i (g k) = 1 := by
      rw [← Phi0_linear γ i Finset.univ (lam (fun j => (tgt j, none))) g]
      have hfun : (fun row => ∑ k : Fin r, lam (fun j => (tgt j, none)) k * g k row) =
          (fun row => MnMat n row (fun j => (tgt j, none))) := by
        ext row; exact (hrep (fun j => (tgt j, none)) row).symm
      rw [hfun]
      exact hPhi0_target tgt i
    have hsplit : ∑ k : Fin r, lam (fun j => (tgt j, none)) k * Phi0 γ i (g k) =
        (∑ k ∈ unassigned, lam (fun j => (tgt j, none)) k * Phi0 γ i (g k)) +
        (∑ k ∈ Finset.univ \ unassigned, lam (fun j => (tgt j, none)) k * Phi0 γ i (g k)) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1; ext k; by_cases h : k ∈ unassigned <;> simp [h]
    have hdiff : ∑ k ∈ unassigned, lam (fun j => (tgt j, none)) k * Phi0 γ i (g k) - 1 =
        -(∑ k ∈ Finset.univ \ unassigned, lam (fun j => (tgt j, none)) k * Phi0 γ i (g k)) := by
      linarith
    rw [hdiff, abs_neg]
    calc
      |∑ k ∈ Finset.univ \ unassigned, lam (fun j => (tgt j, none)) k * Phi0 γ i (g k)|
          ≤ ∑ k ∈ Finset.univ \ unassigned, |lam (fun j => (tgt j, none)) k * Phi0 γ i (g k)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.univ \ unassigned, (48 * ε / (1 - ε)) :=
            Finset.sum_le_sum fun k hk => (herr_per_gen tgt i hi k (Finset.mem_sdiff.mp hk).2).1
      _ = ((Finset.univ \ unassigned).card : ℝ) * (48 * ε / (1 - ε)) := by simp
      _ ≤ (HVal n : ℝ) * (48 * ε / (1 - ε)) := by
            have h1 : (Finset.univ \ unassigned).card ≤ HVal n :=
              le_trans (le_trans (Finset.card_le_univ _) (by simp)) hr
            have hε0 : 0 ≤ 48 * ε / (1 - ε) := by
              have := LambdaVal_pos hn; have := tauVal_pos hn
              have hε_pos : 0 < ε := by unfold ε epsVal; positivity
              have h1mε : 0 < 1 - ε := by linarith [epsVal_lt_half hn]
              positivity
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hε0
      _ = 48 * (HVal n : ℝ) * ε / (1 - ε) := by ring
      _ ≤ deltaVal n := assigned_error_bound hn
  have hPhiP1_final : ∀ (tgt : Fin n → Target) (i : Fin n), i ∈ G_good → tgt i = none →
      |∑ k ∈ unassigned, lam (fun j => (tgt j, none)) k * PhiP1 γ i (g k) - thetaVal n i| ≤ deltaVal n := by
    intro tgt i hi hti
    have htotal : ∑ k : Fin r, lam (fun j => (tgt j, none)) k * PhiP1 γ i (g k) = thetaVal n i := by
      rw [← PhiP1_linear γ i Finset.univ (lam (fun j => (tgt j, none))) g]
      have hfun : (fun row => ∑ k : Fin r, lam (fun j => (tgt j, none)) k * g k row) =
          (fun row => MnMat n row (fun j => (tgt j, none))) := by
        ext row; exact (hrep (fun j => (tgt j, none)) row).symm
      rw [hfun]
      exact hPhiP1_target tgt i hti
    have hsplit : ∑ k : Fin r, lam (fun j => (tgt j, none)) k * PhiP1 γ i (g k) =
        (∑ k ∈ unassigned, lam (fun j => (tgt j, none)) k * PhiP1 γ i (g k)) +
        (∑ k ∈ Finset.univ \ unassigned, lam (fun j => (tgt j, none)) k * PhiP1 γ i (g k)) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1; ext k; by_cases h : k ∈ unassigned <;> simp [h]
    have hdiff : ∑ k ∈ unassigned, lam (fun j => (tgt j, none)) k * PhiP1 γ i (g k) - thetaVal n i =
        -(∑ k ∈ Finset.univ \ unassigned, lam (fun j => (tgt j, none)) k * PhiP1 γ i (g k)) := by
      linarith
    rw [hdiff, abs_neg]
    calc
      |∑ k ∈ Finset.univ \ unassigned, lam (fun j => (tgt j, none)) k * PhiP1 γ i (g k)|
          ≤ ∑ k ∈ Finset.univ \ unassigned, |lam (fun j => (tgt j, none)) k * PhiP1 γ i (g k)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.univ \ unassigned, (48 * ε / (1 - ε)) :=
            Finset.sum_le_sum fun k hk => (herr_per_gen tgt i hi k (Finset.mem_sdiff.mp hk).2).2 hti
      _ = ((Finset.univ \ unassigned).card : ℝ) * (48 * ε / (1 - ε)) := by simp
      _ ≤ (HVal n : ℝ) * (48 * ε / (1 - ε)) := by
            have h1 : (Finset.univ \ unassigned).card ≤ HVal n :=
              le_trans (le_trans (Finset.card_le_univ _) (by simp)) hr
            have hε0 : 0 ≤ 48 * ε / (1 - ε) := by
              have := LambdaVal_pos hn; have := tauVal_pos hn
              have hε_pos : 0 < ε := by unfold ε epsVal; positivity
              have h1mε : 0 < 1 - ε := by linarith [epsVal_lt_half hn]
              positivity
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hε0
      _ = 48 * (HVal n : ℝ) * ε / (1 - ε) := by ring
      _ ≤ deltaVal n := assigned_error_bound hn
  exact ⟨⟨g, lam, hg_nn, hg_le1, hlam_nn, hrep, b, a, unassigned, G_good,
    hcount, hb_le, hgood_ge, γ, hPhi0_final, hPhiP1_final⟩⟩

end Liu2611

end
