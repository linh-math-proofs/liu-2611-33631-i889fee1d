module

public import Defs
public import PolytopeTransfer
public import CoarseGraph
public import BlockConstruction
public import StarLocking
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Liu2611

/-!
## Finite Weighted Expectation over `S → BTriple` under Product Measure `μ^S`
-/

/-- Finite expectation of `F` over `cfg : S → BTriple` under the product measure `∏ r, μ (cfg r)`. -/
noncomputable def wExp {n : ℕ} (S : Finset (Fin n)) (F : (S → BTriple) → ℝ) : ℝ :=
  ∑ cfg : S → BTriple, (∏ r : S, mu (cfg r)) * F cfg

lemma wExp_weight_nonneg {n : ℕ} (S : Finset (Fin n)) (cfg : S → BTriple) :
    0 ≤ ∏ r : S, mu (cfg r) :=
  Finset.prod_nonneg fun r _ => mu_nonneg (cfg r)

lemma wExp_one {n : ℕ} (S : Finset (Fin n)) :
    wExp S (fun _ => (1 : ℝ)) = 1 := by
  unfold wExp
  simp only [mul_one]
  rw [← Fintype.prod_sum (fun (_ : S) (T : BTriple) => mu T)]
  exact Finset.prod_eq_one fun _ _ => by convert sum_mu

lemma wExp_const {n : ℕ} (S : Finset (Fin n)) (c : ℝ) :
    wExp S (fun _ => c) = c := by
  unfold wExp
  have h : ∑ cfg : S → BTriple, (∏ r : S, mu (cfg r)) * c =
      (∑ cfg : S → BTriple, ∏ r : S, mu (cfg r)) * c := by
    rw [Finset.sum_mul]
  rw [h]
  have h1 := wExp_one S
  unfold wExp at h1
  simp only [mul_one] at h1
  rw [h1, one_mul]

lemma wExp_sum {n : ℕ} {ι : Type} (S : Finset (Fin n)) (I : Finset ι)
    (F : ι → (S → BTriple) → ℝ) :
    wExp S (fun cfg => ∑ k ∈ I, F k cfg) = ∑ k ∈ I, wExp S (F k) := by
  unfold wExp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma wExp_mono {n : ℕ} (S : Finset (Fin n)) {F G : (S → BTriple) → ℝ}
    (h : ∀ cfg, F cfg ≤ G cfg) : wExp S F ≤ wExp S G :=
  Finset.sum_le_sum fun cfg _ => mul_le_mul_of_nonneg_left (h cfg) (wExp_weight_nonneg S cfg)

lemma wExp_prod_indicator {n : ℕ} (S A : Finset (Fin n)) (hAS : A ⊆ S)
    (Q : Fin n → BTriple → Prop) [∀ r T, Decidable (Q r T)] :
    wExp S (fun cfg => if ∀ r : S, r.1 ∈ A → Q r.1 (cfg r) then (1 : ℝ) else 0) =
      ∏ r ∈ A, ∑ T : BTriple, if Q r T then mu T else 0 := by
  unfold wExp
  let factor : S → BTriple → ℝ := fun r T =>
    if r.1 ∈ A then (if Q r.1 T then mu T else 0) else mu T
  have hterm : ∀ cfg : S → BTriple,
      (∏ r : S, mu (cfg r)) * (if ∀ r : S, r.1 ∈ A → Q r.1 (cfg r) then (1 : ℝ) else 0) =
      ∏ r : S, factor r (cfg r) := by
    intro cfg
    by_cases hall : ∀ r : S, r.1 ∈ A → Q r.1 (cfg r)
    · rw [if_pos hall, mul_one]
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [factor]
      by_cases hrA : r.1 ∈ A
      · simp [hrA, hall r hrA]
      · simp [hrA]
    · rw [if_neg hall, mul_zero]
      push Not at hall
      rcases hall with ⟨r₀, hr₀A, hnotQ⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ r₀)
      simp [factor, hr₀A, hnotQ]
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  -- Evaluate the product over `r : S`: outside `A` each factor is `∑ T, mu T = 1`!
  have hprod_split :
      ∏ r : S, ∑ T : BTriple, factor r T =
      ∏ r ∈ (Finset.univ.filter fun r : S => r.1 ∈ A), ∑ T : BTriple, if Q r.1 T then mu T else 0 := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : S => r.1 ∈ A)]
    have houtside :
        ∏ r ∈ (Finset.univ.filter fun r : S => r.1 ∉ A), ∑ T : BTriple, factor r T = 1 := by
      apply Finset.prod_eq_one
      intro r hr
      have hnot : r.1 ∉ A := (Finset.mem_filter.mp hr).2
      simp only [factor, hnot, ↓reduceIte]
      convert sum_mu
    rw [houtside, mul_one]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrA : r.1 ∈ A := (Finset.mem_filter.mp hr).2
    simp [factor, hrA]
  rw [hprod_split]
  refine Finset.prod_bij (fun r _ => r.1)
    (fun r hr => (Finset.mem_filter.mp hr).2)
    (fun r₁ _ r₂ _ h => Subtype.ext h)
    (fun a ha => ⟨⟨a, hAS ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
    (fun _ _ => rfl)

lemma exists_zero_of_wExp_lt_one {n : ℕ} (S : Finset (Fin n)) (f : (S → BTriple) → ℕ)
    (hlt : wExp S (fun cfg => (f cfg : ℝ)) < 1) :
    ∃ cfg : S → BTriple, f cfg = 0 := by
  by_contra hall
  push Not at hall
  have hge1 : ∀ cfg, (1 : ℝ) ≤ (f cfg : ℝ) := fun cfg => by
    have : 1 ≤ f cfg := Nat.pos_of_ne_zero (hall cfg)
    exact_mod_cast this
  have hle := wExp_mono S hge1
  rw [wExp_one] at hle
  linarith

lemma exists_ge_of_wExp_ge {n : ℕ} (S : Finset (Fin n)) {F : (S → BTriple) → ℝ} {c : ℝ}
    (hge : c ≤ wExp S F) : ∃ cfg : S → BTriple, c ≤ F cfg := by
  by_contra hall
  push Not at hall
  have hlt : wExp S F < c := by
    have hsum : wExp S (fun cfg => c - F cfg) > 0 := by
      unfold wExp
      have h1 : ∀ cfg, 0 ≤ (∏ r : S, mu (cfg r)) * (c - F cfg) := fun cfg =>
        mul_nonneg (wExp_weight_nonneg S cfg) (by linarith [hall cfg])
      have hpos_ex : ∃ cfg : S → BTriple, 0 < (∏ r : S, mu (cfg r)) * (c - F cfg) := by
        refine ⟨fun _ => T0, mul_pos ?_ (by linarith [hall (fun _ => T0)])⟩
        apply Finset.prod_pos
        intro r _; unfold mu; split_ifs <;> norm_num
      rcases hpos_ex with ⟨cfg₀, hcfg₀⟩
      have hle := Finset.single_le_sum (fun cfg _ => h1 cfg) (Finset.mem_univ cfg₀)
      linarith
    have hlin : wExp S (fun cfg => c - F cfg) = c - wExp S F := by
      unfold wExp
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hc := wExp_const S c; unfold wExp at hc; rw [hc]
    linarith
  linarith

/-!
## Sections 4.2, 4.3, 4.4: Balanced Measure, Lemma 4, Lemma 5, and Proposition 6
-/

/-- Generator `k` is allowed at target `u` on block `i` if `g k (i, row) = 0` on every row of
block `i` where `v_u` vanishes. -/
def allowedFull {n r : ℕ} (L : LockedFactorization n r) (k : Fin r) (i : Fin n) (u : Target) : Prop :=
  ∀ row : BlockRow, targetPos row.1 u = false → L.g k (i, row) = 0

lemma lam_eq_zero_of_not_allowed {n r : ℕ} (L : LockedFactorization n r)
    (k : Fin r) (i : Fin n) (tgt : Fin n → Target)
    (hnot : ¬ allowedFull L k i (tgt i)) :
    L.lam (fun j => (tgt j, none)) k = 0 := by
  unfold allowedFull at hnot
  push Not at hnot
  rcases hnot with ⟨row, hpos_f, hne0⟩
  have hgk_pos : 0 < L.g k (i, row) := lt_of_le_of_ne (L.hg_nn k (i, row)) (Ne.symm hne0)
  have hM0 : MnMat n (i, row) (fun j => (tgt j, none)) = 0 := by
    unfold MnMat blockMat targetVec
    exact (coarseTarget_eq_zero_iff (thetaVal_pos i) (thetaVal_lt_one i) (tgt i) row.1).mpr hpos_f
  have hrep := L.hrep (fun j => (tgt j, none)) (i, row)
  rw [hM0] at hrep
  have hle : L.lam (fun j => (tgt j, none)) k * L.g k (i, row) ≤ 0 := by
    have := Finset.single_le_sum
      (fun j _ => mul_nonneg (L.hlam_nn (fun l => (tgt l, none)) j) (L.hg_nn j (i, row)))
      (Finset.mem_univ k)
    linarith
  have hprod0 : L.lam (fun j => (tgt j, none)) k * L.g k (i, row) = 0 :=
    le_antisymm hle (mul_nonneg (L.hlam_nn _ k) (le_of_lt hgk_pos))
  rcases mul_eq_zero.mp hprod0 with h | h
  · exact h
  · linarith

/-- Active unassigned generators `U₀` (allowed at `T₀` on not-good blocks and positive on some
selected row of some good block). -/
noncomputable def U0Set {n r : ℕ} (L : LockedFactorization n r) : Finset (Fin r) :=
  open scoped Classical in
  L.unassigned.filter fun k =>
    (∀ j : Fin n, j ∉ L.G_good → allowedFull L k j (some T0)) ∧
    (∃ i ∈ L.G_good, ∃ f : CoarseNode, 0 < L.g k (i, selRow L.γ i f))

/-- Active good-block set `J_k` of generator `k`. -/
noncomputable def JSet {n r : ℕ} (L : LockedFactorization n r) (k : Fin r) : Finset (Fin n) :=
  open scoped Classical in
  L.G_good.filter fun i => ∃ f : CoarseNode, 0 < L.g k (i, selRow L.γ i f)

/-- Local selected-row support `supp_k(i) ⊆ CoarseNode` of generator `k` on block `i`. -/
noncomputable def suppSet {n r : ℕ} (L : LockedFactorization n r) (k : Fin r) (i : Fin n) :
    Finset CoarseNode :=
  open scoped Classical in
  Finset.univ.filter fun f => 0 < L.g k (i, selRow L.γ i f)

lemma mem_JSet_iff_supp_nonempty {n r : ℕ} (L : LockedFactorization n r) (k : Fin r) (i : Fin n)
    (hi : i ∈ L.G_good) :
    i ∈ JSet L k ↔ (suppSet L k i).Nonempty := by
  classical
  simp only [JSet, suppSet, Finset.mem_filter, hi, true_and, Finset.Nonempty, Finset.mem_univ]

lemma allowedFull_imp_supp_pos {n r : ℕ} (L : LockedFactorization n r) (k : Fin r)
    (i : Fin n) (u : Target) (hall : allowedFull L k i u) :
    ∀ f ∈ suppSet L k i, targetPos f u = true := by
  classical
  intro f hf
  have hpos : 0 < L.g k (i, selRow L.γ i f) := (Finset.mem_filter.mp hf).2
  cases htp : targetPos f u
  · exfalso
    have h0 := hall (selRow L.γ i f) htp
    linarith
  · rfl

/-- Equation (1): Balanced-measure survival bound `Pr_{T ~ μ}[k allowed at T on block j] ≤ 3/5`. -/
lemma prob_allowed_le_three_fifths {n r : ℕ} (L : LockedFactorization n r)
    (k : Fin r) (j : Fin n) (hj : j ∈ JSet L k) :
    open scoped Classical in
    ∑ T : BTriple, (if allowedFull L k j (some T) then mu T else 0) ≤ 3 / 5 := by
  classical
  have hjG : j ∈ L.G_good := (Finset.mem_filter.mp hj).1
  rcases (mem_JSet_iff_supp_nonempty L k j hjG).mp hj with ⟨f, hf⟩
  have hle :
      ∑ T : BTriple, (if allowedFull L k j (some T) then mu T else 0) ≤
      ∑ T : BTriple, (if targetPos f (some T) = true then mu T else 0) := by
    refine Finset.sum_le_sum fun T _ => ?_
    by_cases h1 : allowedFull L k j (some T)
    · have h2 := allowedFull_imp_supp_pos L k j (some T) h1 f hf
      simp [h1, h2]
    · simp only [h1, ↓reduceIte]; split_ifs
      · exact mu_nonneg T
      · exact le_rfl
  refine le_trans hle ?_
  cases f with
  | left s =>
    have hEq : ∑ T : BTriple, (if targetPos (CoarseNode.left s) (some T) = true then mu T else 0) =
        ∑ T : BTriple, (if s ∈ T.1 then mu T else 0) := by
      refine Finset.sum_congr rfl fun T _ => by simp [targetPos]
    rw [hEq, sum_mu_mem s]
  | right rn =>
    cases rn with
    | triple T' =>
      have hEq : ∑ T : BTriple, (if targetPos (CoarseNode.right (RightNode.triple T')) (some T) = true then mu T else 0) =
          mu T' := by
        have hrew : ∀ T : BTriple,
            (if targetPos (CoarseNode.right (RightNode.triple T')) (some T) = true then mu T else 0) =
            if T' = T then mu T else 0 := fun T => by simp [targetPos]
        simp_rw [hrew]; simp
      rw [hEq]; linarith [mu_le_two_fifteenths T']
    | p1 =>
      simp [targetPos]; norm_num
    | p2 =>
      simp [targetPos]; norm_num

/-- Restricting the `unassigned` sum for `Phi0` and `PhiP1` to surviving generators in `U0Set`! -/
lemma sum_Phi0_surviving {n r : ℕ} (L : LockedFactorization n r)
    (i : Fin n) (hi : i ∈ L.G_good) (tgt : Fin n → Target)
    (hbad : ∀ j : Fin n, j ∉ L.G_good → tgt j = some T0) :
    open scoped Classical in
    let S := (U0Set L).filter fun k => i ∈ JSet L k ∧ ∀ q ∈ L.G_good, allowedFull L k q (tgt q)
    |∑ k ∈ S, L.lam (fun j => (tgt j, none)) k * Phi0 L.γ i (L.g k) - 1| ≤ deltaVal n := by
  classical
  intro S
  have hEq : ∑ k ∈ L.unassigned, L.lam (fun j => (tgt j, none)) k * Phi0 L.γ i (L.g k) =
      ∑ k ∈ S, L.lam (fun j => (tgt j, none)) k * Phi0 L.γ i (L.g k) := by
    symm
    apply Finset.sum_subset
    · intro k hk; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
    · intro k hku hknotS
      by_cases hnotbad : ¬ ∀ j : Fin n, j ∉ L.G_good → allowedFull L k j (some T0)
      · push Not at hnotbad
        rcases hnotbad with ⟨j, hjnot, hnotall⟩
        have hlam0 := lam_eq_zero_of_not_allowed L k j tgt (by rwa [hbad j hjnot])
        rw [hlam0, zero_mul]
      · push Not at hnotbad
        by_cases hnoti : ¬ (i ∈ JSet L k)
        · have hall0 : ∀ f : CoarseNode, L.g k (i, selRow L.γ i f) = 0 := by
            intro f
            have hle : L.g k (i, selRow L.γ i f) ≤ 0 := by
              by_contra hpos; push Not at hpos
              exact hnoti (Finset.mem_filter.mpr ⟨hi, f, hpos⟩)
            exact le_antisymm hle (L.hg_nn k _)
          have hPhi0 : Phi0 L.γ i (L.g k) = 0 := by simp [Phi0, hall0]
          rw [hPhi0, mul_zero]
        · push Not at hnoti
          have hkU0 : k ∈ U0Set L := by
            refine Finset.mem_filter.mpr ⟨hku, hnotbad, i, hi, (Finset.mem_filter.mp hnoti).2⟩
          have hnotgood : ¬ ∀ q ∈ L.G_good, allowedFull L k q (tgt q) := by
            intro hall; exact hknotS (Finset.mem_filter.mpr ⟨hkU0, hnoti, hall⟩)
          push Not at hnotgood
          rcases hnotgood with ⟨q, _, hnotall⟩
          rw [lam_eq_zero_of_not_allowed L k q tgt hnotall, zero_mul]
  rw [← hEq]
  exact L.hPhi0 tgt i hi

lemma sum_PhiP1_surviving {n r : ℕ} (L : LockedFactorization n r)
    (i : Fin n) (hi : i ∈ L.G_good) (tgt : Fin n → Target)
    (hti : tgt i = none)
    (hbad : ∀ j : Fin n, j ∉ L.G_good → tgt j = some T0) :
    open scoped Classical in
    let S := (U0Set L).filter fun k => i ∈ JSet L k ∧ ∀ q ∈ L.G_good, allowedFull L k q (tgt q)
    |∑ k ∈ S, L.lam (fun j => (tgt j, none)) k * PhiP1 L.γ i (L.g k) - thetaVal n i| ≤ deltaVal n := by
  classical
  intro S
  have hEq : ∑ k ∈ L.unassigned, L.lam (fun j => (tgt j, none)) k * PhiP1 L.γ i (L.g k) =
      ∑ k ∈ S, L.lam (fun j => (tgt j, none)) k * PhiP1 L.γ i (L.g k) := by
    symm
    apply Finset.sum_subset
    · intro k hk; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
    · intro k hku hknotS
      by_cases hnotbad : ¬ ∀ j : Fin n, j ∉ L.G_good → allowedFull L k j (some T0)
      · push Not at hnotbad
        rcases hnotbad with ⟨j, hjnot, hnotall⟩
        have hlam0 := lam_eq_zero_of_not_allowed L k j tgt (by rwa [hbad j hjnot])
        rw [hlam0, zero_mul]
      · push Not at hnotbad
        by_cases hnoti : ¬ (i ∈ JSet L k)
        · have hall0 : ∀ f : CoarseNode, L.g k (i, selRow L.γ i f) = 0 := by
            intro f
            have hle : L.g k (i, selRow L.γ i f) ≤ 0 := by
              by_contra hpos; push Not at hpos
              exact hnoti (Finset.mem_filter.mpr ⟨hi, f, hpos⟩)
            exact le_antisymm hle (L.hg_nn k _)
          have hPhi0 : PhiP1 L.γ i (L.g k) = 0 := by simp [PhiP1, hall0]
          rw [hPhi0, mul_zero]
        · push Not at hnoti
          have hkU0 : k ∈ U0Set L := by
            refine Finset.mem_filter.mpr ⟨hku, hnotbad, i, hi, (Finset.mem_filter.mp hnoti).2⟩
          have hnotgood : ¬ ∀ q ∈ L.G_good, allowedFull L k q (tgt q) := by
            intro hall; exact hknotS (Finset.mem_filter.mpr ⟨hkU0, hnoti, hall⟩)
          push Not at hnotgood
          rcases hnotgood with ⟨q, _, hnotall⟩
          rw [lam_eq_zero_of_not_allowed L k q tgt hnotall, zero_mul]
  rw [← hEq]
  exact L.hPhiP1 tgt i hi hti

/-- Helper: `deltaVal n < thetaVal n i`, `deltaVal n < 1 - thetaVal n i`, and `deltaVal n < 1`. -/
lemma deltaVal_lt_theta {n : ℕ} (i : Fin n) : deltaVal n < thetaVal n i := by
  unfold deltaVal thetaVal
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hi : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
  rw [div_lt_div_iff₀ (by positivity) hden]
  nlinarith

lemma two_deltaVal_lt_one_sub_theta {n : ℕ} (i : Fin n) :
    2 * deltaVal n < 1 - thetaVal n i := by
  unfold deltaVal thetaVal
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hi : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  have h1 : 1 - ((i.1 : ℝ) + 1) / ((n : ℝ) + 1) = ((n : ℝ) - (i.1 : ℝ)) / ((n : ℝ) + 1) := by
    field_simp [ne_of_gt hden]; ring
  rw [h1]
  have h2 : 2 * (1 / (20 * ((n : ℝ) + 1))) = (1 / 10) / ((n : ℝ) + 1) := by
    field_simp [ne_of_gt hden]; ring
  rw [h2, div_lt_div_iff₀ hden hden]
  nlinarith

/-- **Lemma 4 (Single-Block Minimum, `r_min = 3`):**
For any good block `i ∈ G_good` and any fixed targets on `G_good \ {i}`, at least 3 generators
`k ∈ U₀` with `i ∈ J_k` survive on `G_good \ {i}`. -/
lemma lemma4_rmin3 {n r : ℕ} (L : LockedFactorization n r)
    (i : Fin n) (hi : i ∈ L.G_good) (tgt0 : Fin n → Target)
    (hbad : ∀ j : Fin n, j ∉ L.G_good → tgt0 j = some T0) :
    open scoped Classical in
    3 ≤ ((U0Set L).filter fun k =>
      i ∈ JSet L k ∧ ∀ q ∈ L.G_good, q ≠ i → allowedFull L k q (tgt0 q)).card := by
  classical
  let S := (U0Set L).filter fun k =>
    i ∈ JSet L k ∧ ∀ q ∈ L.G_good, q ≠ i → allowedFull L k q (tgt0 q)
  -- For any `u : Target`, at least one `k ∈ S` must be allowed at `u` on block `i` (by Claim 4.2(1))!
  have hcover : ∀ u : Target, ∃ k ∈ S, allowedFull L k i u := by
    intro u
    let tgt := Function.update tgt0 i u
    have hbad' : ∀ j, j ∉ L.G_good → tgt j = some T0 := by
      intro j hj
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      simp [tgt, Function.update_of_ne hji, hbad j hj]
    have hPhi := sum_Phi0_surviving L i hi tgt hbad'
    let Su := (U0Set L).filter fun k => i ∈ JSet L k ∧ ∀ q ∈ L.G_good, allowedFull L k q (tgt q)
    have hSu_ne : Su.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp only [Su, hempty, Finset.sum_empty, zero_sub, abs_neg, abs_one] at hPhi
      unfold deltaVal at hPhi
      have h1 : (1 : ℝ) / (20 * ((n : ℝ) + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    rcases hSu_ne with ⟨k, hk⟩
    have hmem := Finset.mem_filter.mp hk
    refine ⟨k, Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1, fun q hq hqi => ?_⟩, ?_⟩
    · have := hmem.2.2 q hq
      simpa [tgt, Function.update_of_ne hqi] using this
    · have := hmem.2.2 i hi
      simpa [tgt] using this
  -- Also at `u = none`, some `k ∈ S` must have `PhiP1 L.γ i (L.g k) ≠ 0` (by Claim 4.2(2))!
  have hP1_nz : ∃ k ∈ S, PhiP1 L.γ i (L.g k) ≠ 0 := by
    let tgt := Function.update tgt0 i none
    have hbad' : ∀ j, j ∉ L.G_good → tgt j = some T0 := by
      intro j hj
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      simp [tgt, Function.update_of_ne hji, hbad j hj]
    have hPhi := sum_PhiP1_surviving L i hi tgt (by simp [tgt]) hbad'
    by_contra hall
    push Not at hall
    have hsum0 : ∑ k ∈ (U0Set L).filter (fun k => i ∈ JSet L k ∧ ∀ q ∈ L.G_good, allowedFull L k q (tgt q)),
        L.lam (fun j => (tgt j, none)) k * PhiP1 L.γ i (L.g k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hmem := Finset.mem_filter.mp hk
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1, fun q hq hqi => by
        simpa [tgt, Function.update_of_ne hqi] using hmem.2.2 q hq⟩
      rw [hall k hkS, mul_zero]
    dsimp only at hPhi
    rw [hsum0, zero_sub, abs_neg, abs_of_pos (thetaVal_pos i)] at hPhi
    linarith [deltaVal_lt_theta i]
  by_contra hlt3
  push Not at hlt3
  change S.card < 3 at hlt3
  have hScard_pos : 0 < S.card := by
    rcases hcover (some T0) with ⟨k, hk, _⟩; exact Finset.card_pos.mpr ⟨k, hk⟩
  have hcase : S.card = 1 ∨ S.card = 2 := by omega
  rcases hcase with hc1 | hc2
  · rcases Finset.card_eq_one.mp hc1 with ⟨k1, hk1⟩
    have hk1S : k1 ∈ S := by rw [hk1]; exact Finset.mem_singleton_self k1
    have hsupp_ne := (mem_JSet_iff_supp_nonempty L k1 i hi).mp (Finset.mem_filter.mp hk1S).2.1
    obtain ⟨T, f, hf, hforb⟩ := single_support_not_cover_B (suppSet L k1 i) hsupp_ne
    rcases hcover (some T) with ⟨k, hkS, hallT⟩
    rw [hk1, Finset.mem_singleton] at hkS; subst hkS
    have hpos := allowedFull_imp_supp_pos L k i (some T) hallT f hf
    rw [hforb] at hpos; cases hpos
  · rcases Finset.card_eq_two.mp hc2 with ⟨k1, k2, hne12, hEqS⟩
    have hk1S : k1 ∈ S := by rw [hEqS]; simp
    have hk2S : k2 ∈ S := by rw [hEqS]; simp
    have hne1 := (mem_JSet_iff_supp_nonempty L k1 i hi).mp (Finset.mem_filter.mp hk1S).2.1
    have hne2 := (mem_JSet_iff_supp_nonempty L k2 i hi).mp (Finset.mem_filter.mp hk2S).2.1
    have hcovB : ∀ T : BTriple,
        (∀ f ∈ suppSet L k1 i, targetPos f (some T) = true) ∨
        (∀ f ∈ suppSet L k2 i, targetPos f (some T) = true) := by
      intro T
      rcases hcover (some T) with ⟨k, hkS, hallT⟩
      rw [hEqS, Finset.mem_insert, Finset.mem_singleton] at hkS
      rcases hkS with rfl | rfl
      · exact Or.inl (allowedFull_imp_supp_pos L k i (some T) hallT)
      · exact Or.inr (allowedFull_imp_supp_pos L k i (some T) hallT)
    have h34 := two_supports_cover_B_subset_34 (suppSet L k1 i) (suppSet L k2 i) hne1 hne2 hcovB
    -- Both `k1` and `k2` vanish on `left 0, left 1, left 2, right p1`, so `PhiP1 = 0` on both!
    have hvan : ∀ k ∈ S, PhiP1 L.γ i (L.g k) = 0 := by
      intro k hkS
      have hsub34 : ∀ f ∈ suppSet L k i, f = CoarseNode.left 3 ∨ f = CoarseNode.left 4 := by
        rw [hEqS, Finset.mem_insert, Finset.mem_singleton] at hkS
        rcases hkS with rfl | rfl; exact h34.1; exact h34.2
      have hzero_f : ∀ f : CoarseNode, f ≠ CoarseNode.left 3 → f ≠ CoarseNode.left 4 →
          L.g k (i, selRow L.γ i f) = 0 := by
        intro f hf3 hf4
        by_contra hne0
        have hpos : 0 < L.g k (i, selRow L.γ i f) := lt_of_le_of_ne (L.hg_nn k _) (Ne.symm hne0)
        rcases hsub34 f (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hpos⟩) with h | h
        · exact hf3 h
        · exact hf4 h
      unfold PhiP1
      rw [hzero_f (CoarseNode.left 0) (by decide) (by decide),
          hzero_f (CoarseNode.left 1) (by decide) (by decide),
          hzero_f (CoarseNode.left 2) (by decide) (by decide),
          hzero_f (CoarseNode.right RightNode.p1) (by decide) (by decide)]
      ring
    rcases hP1_nz with ⟨k, hkS, hnz⟩
    exact hnz (hvan k hkS)

/-- **Lemma 5 (Two-Block Rigidity):**
For two distinct good blocks `i ≠ j` and any fixed targets on `G_good \ {i, j}`, if every surviving
generator touching `{i, j}` touches BOTH `i` and `j`, then at least 6 such generators survive. -/
lemma lemma5_two_block_rigidity {n r : ℕ} (L : LockedFactorization n r)
    (i j : Fin n) (hi : i ∈ L.G_good) (hj : j ∈ L.G_good) (hij : i ≠ j)
    (tgt0 : Fin n → Target)
    (hbad : ∀ q : Fin n, q ∉ L.G_good → tgt0 q = some T0)
    (hboth : ∀ k ∈ U0Set L, (i ∈ JSet L k ∨ j ∈ JSet L k) →
      (∀ q ∈ L.G_good, q ≠ i → q ≠ j → allowedFull L k q (tgt0 q)) →
      i ∈ JSet L k ∧ j ∈ JSet L k) :
    open scoped Classical in
    6 ≤ ((U0Set L).filter fun k =>
      (i ∈ JSet L k ∨ j ∈ JSet L k) ∧
      ∀ q ∈ L.G_good, q ≠ i → q ≠ j → allowedFull L k q (tgt0 q)).card := by
  classical
  let Sij := (U0Set L).filter fun k =>
    (i ∈ JSet L k ∨ j ∈ JSet L k) ∧
    ∀ q ∈ L.G_good, q ≠ i → q ≠ j → allowedFull L k q (tgt0 q)
  by_contra hlt6
  push Not at hlt6
  change Sij.card < 6 at hlt6
  -- Helper: set targets on blocks `i` and `j` to `(ui, uj)`
  let setIJ : Target → Target → Fin n → Target := fun ui uj =>
    Function.update (Function.update tgt0 i ui) j uj
  have hsetIJ_i : ∀ ui uj, setIJ ui uj i = ui := by
    intro ui uj; simp [setIJ, Function.update_of_ne hij]
  have hsetIJ_j : ∀ ui uj, setIJ ui uj j = uj := by
    intro ui uj; simp [setIJ]
  have hsetIJ_other : ∀ ui uj q, q ≠ i → q ≠ j → setIJ ui uj q = tgt0 q := by
    intro ui uj q hqi hqj
    simp [setIJ, Function.update_of_ne hqj, Function.update_of_ne hqi]
  have hsetIJ_bad : ∀ ui uj q, q ∉ L.G_good → setIJ ui uj q = some T0 := by
    intro ui uj q hq
    rw [hsetIJ_other ui uj q (fun h => hq (h ▸ hi)) (fun h => hq (h ▸ hj))]
    exact hbad q hq
  -- By Lemma 4 on block `j` with `ui` fixed on `i`: every `ui` leaves ≥ 3 generators of `Sij` allowed on `i`!
  have h3_i : ∀ ui : Target, 3 ≤ (Sij.filter fun k => allowedFull L k i ui).card := by
    intro ui
    have h4 := lemma4_rmin3 L j hj (setIJ ui (some T0)) (hsetIJ_bad ui (some T0))
    refine le_trans h4 (Finset.card_le_card fun k hk => ?_)
    have hmem := Finset.mem_filter.mp hk
    have hkU0 : k ∈ U0Set L := hmem.1
    have hkj : j ∈ JSet L k := hmem.2.1
    have hall : ∀ q ∈ L.G_good, q ≠ j → allowedFull L k q (setIJ ui (some T0) q) := hmem.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkU0, Or.inr hkj, fun q hq hqi hqj => ?_⟩, ?_⟩
    · simpa [hsetIJ_other ui (some T0) q hqi hqj] using hall q hq hqj
    · simpa [hsetIJ_i ui (some T0)] using hall i hi hij
  have h3_j : ∀ uj : Target, 3 ≤ (Sij.filter fun k => allowedFull L k j uj).card := by
    intro uj
    have h4 := lemma4_rmin3 L i hi (setIJ (some T0) uj) (hsetIJ_bad (some T0) uj)
    refine le_trans h4 (Finset.card_le_card fun k hk => ?_)
    have hmem := Finset.mem_filter.mp hk
    have hkU0 : k ∈ U0Set L := hmem.1
    have hki : i ∈ JSet L k := hmem.2.1
    have hall : ∀ q ∈ L.G_good, q ≠ i → allowedFull L k q (setIJ (some T0) uj q) := hmem.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkU0, Or.inl hki, fun q hq hqi hqj => ?_⟩, ?_⟩
    · simpa [hsetIJ_other (some T0) uj q hqi hqj] using hall q hq hqi
    · simpa [hsetIJ_j (some T0) uj] using hall j hj hij.symm
  -- Step 0: Force `Sij.card = 5` by double-counting forbidden incidences on `B`!
  have hcard5 : Sij.card = 5 := by
    have hforb_node : ∀ f : CoarseNode,
        3 ≤ (Finset.univ.filter fun T : BTriple => targetPos f (some T) = false).card := by decide
    have hge3_k : ∀ k ∈ Sij,
        3 ≤ (Finset.univ.filter fun T : BTriple => ¬ allowedFull L k i (some T)).card := by
      intro k hk
      have hmem := Finset.mem_filter.mp hk
      have hki : i ∈ JSet L k := (hboth k hmem.1 hmem.2.1 hmem.2.2).1
      rcases (mem_JSet_iff_supp_nonempty L k i hi).mp hki with ⟨f, hf⟩
      refine le_trans (hforb_node f) (Finset.card_le_card fun T hT => ?_)
      have hf0 : targetPos f (some T) = false := (Finset.mem_filter.mp hT).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ T, fun hall => ?_⟩
      have htrue := allowedFull_imp_supp_pos L k i (some T) hall f hf
      rw [hf0] at htrue; cases htrue
    have hle_T : ∀ T : BTriple,
        (Sij.filter fun k => ¬ allowedFull L k i (some T)).card ≤ Sij.card - 3 := by
      intro T
      have hpart : (Sij.filter fun k => allowedFull L k i (some T)).card +
          (Sij.filter fun k => ¬ allowedFull L k i (some T)).card = Sij.card := by
        have h := Finset.sum_filter_add_sum_filter_not Sij (fun k => allowedFull L k i (some T)) (fun _ => (1 : ℕ))
        simpa using h
      have hge := h3_i (some T)
      omega
    have hdouble :
        ∑ k ∈ Sij, (Finset.univ.filter fun T : BTriple => ¬ allowedFull L k i (some T)).card =
        ∑ T : BTriple, (Sij.filter fun k => ¬ allowedFull L k i (some T)).card := by
      simp_rw [Finset.card_eq_sum_ones]
      calc
        ∑ k ∈ Sij, ∑ _T ∈ Finset.univ.filter (fun T : BTriple => ¬ allowedFull L k i (some T)), 1
            = ∑ k ∈ Sij, ∑ T : BTriple, if ¬ allowedFull L k i (some T) then 1 else 0 := by
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_filter]
        _ = ∑ T : BTriple, ∑ k ∈ Sij, if ¬ allowedFull L k i (some T) then 1 else 0 := Finset.sum_comm
        _ = ∑ T : BTriple, ∑ _k ∈ Sij.filter (fun k => ¬ allowedFull L k i (some T)), 1 := by
              refine Finset.sum_congr rfl fun T _ => by rw [← Finset.sum_filter]
    have hlow : 3 * Sij.card ≤ ∑ k ∈ Sij, (Finset.univ.filter fun T : BTriple => ¬ allowedFull L k i (some T)).card := by
      calc
        3 * Sij.card = ∑ _k ∈ Sij, 3 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum hge3_k
    have hhigh : ∑ T : BTriple, (Sij.filter fun k => ¬ allowedFull L k i (some T)).card ≤ 9 * (Sij.card - 3) := by
      calc
        _ ≤ ∑ _T : BTriple, (Sij.card - 3) := Finset.sum_le_sum fun T _ => hle_T T
        _ = 9 * (Sij.card - 3) := by simp [card_B]
    have hge3 : 3 ≤ Sij.card := le_trans (h3_i (some T0)) (Finset.card_filter_le _ _)
    omega
  -- Enumerate `Sij` by `w : Fin 5 ≃ { k // k ∈ Sij }`
  let eqvS : Fin 5 ≃ { k // k ∈ Sij } := (finCongr hcard5).symm.trans Sij.equivFin.symm
  let w : Fin 5 → Fin r := fun t => (eqvS t).1
  have hw_mem : ∀ t, w t ∈ Sij := fun t => (eqvS t).2
  have hw_bij_i : ∀ q : Fin n, q = i ∨ q = j →
      ∃ π : Fin 5 ≃ Fin 5, ∀ t : Fin 5, suppSet L (w t) q = {CoarseNode.left (π t)} := by
    intro q hqij
    have hqG : q ∈ L.G_good := by rcases hqij with rfl | rfl; exact hi; exact hj
    apply five_supports_unique_singletons (fun t => suppSet L (w t) q)
    · intro t
      have hmem := Finset.mem_filter.mp (hw_mem t)
      have hboth_t := hboth (w t) hmem.1 hmem.2.1 hmem.2.2
      exact (mem_JSet_iff_supp_nonempty L (w t) q hqG).mp (by rcases hqij with rfl | rfl; exact hboth_t.1; exact hboth_t.2)
    · intro T
      have hge : 3 ≤ (Sij.filter fun k => allowedFull L k q (some T)).card := by
        rcases hqij with rfl | rfl; exact h3_i (some T); exact h3_j (some T)
      have hcard_eq : (Sij.filter fun k => allowedFull L k q (some T)).card =
          (Finset.univ.filter fun t : Fin 5 => allowedFull L (w t) q (some T)).card := by
        symm
        refine Finset.card_bij (fun t _ => w t)
          (fun t ht => Finset.mem_filter.mpr ⟨hw_mem t, (Finset.mem_filter.mp ht).2⟩)
          (fun t₁ _ t₂ _ h => eqvS.injective (Subtype.ext h))
          (fun k hk => ⟨eqvS.symm ⟨k, (Finset.mem_filter.mp hk).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [w] using (Finset.mem_filter.mp hk).2⟩,
            by simp [w]⟩)
      rw [hcard_eq] at hge
      refine le_trans hge (Finset.card_le_card fun t ht => ?_)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ t,
        allowedFull_imp_supp_pos L (w t) q (some T) (Finset.mem_filter.mp ht).2⟩
    · -- Show `∃ t, ∃ f ∈ suppSet L (w t) q, f ∈ {left 0, left 1, left 2, right p1}` via Claim 4.2(2) at `P(θ_q)`!
      let tgtP := setIJ none none
      have hPhiP := sum_PhiP1_surviving L q hqG tgtP
        (by rcases hqij with rfl | rfl; exact hsetIJ_i none none; exact hsetIJ_j none none)
        (hsetIJ_bad none none)
      by_contra hnot
      push Not at hnot
      have hsum0 : ∑ k ∈ (U0Set L).filter (fun k => q ∈ JSet L k ∧ ∀ p ∈ L.G_good, allowedFull L k p (tgtP p)),
          L.lam (fun l => (tgtP l, none)) k * PhiP1 L.γ q (L.g k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hmem := Finset.mem_filter.mp hk
        have hkSij : k ∈ Sij := Finset.mem_filter.mpr ⟨hmem.1,
          (by rcases hqij with rfl | rfl; exact Or.inl hmem.2.1; exact Or.inr hmem.2.1),
          fun p hp hpi hpj => by
            simpa [tgtP, hsetIJ_other none none p hpi hpj] using hmem.2.2 p hp⟩
        let t := eqvS.symm ⟨k, hkSij⟩
        have hwt : w t = k := by simp [w, t]
        have hzero_f : ∀ f : CoarseNode,
            (f = CoarseNode.left 0 ∨ f = CoarseNode.left 1 ∨ f = CoarseNode.left 2 ∨
              f = CoarseNode.right RightNode.p1) → L.g k (q, selRow L.γ q f) = 0 := by
          intro f hf012
          by_contra hne0
          have hpos : 0 < L.g k (q, selRow L.γ q f) := lt_of_le_of_ne (L.hg_nn k _) (Ne.symm hne0)
          have hmemS : f ∈ suppSet L (w t) q := by
            rw [hwt]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, hpos⟩
          have := hnot t f hmemS
          rcases hf012 with h | h | h | h
          · exact this.1 h
          · exact this.2.1 h
          · exact this.2.2.1 h
          · exact this.2.2.2 h
        have hPhi0 : PhiP1 L.γ q (L.g k) = 0 := by
          unfold PhiP1
          rw [hzero_f (CoarseNode.left 0) (Or.inl rfl),
              hzero_f (CoarseNode.left 1) (Or.inr (Or.inl rfl)),
              hzero_f (CoarseNode.left 2) (Or.inr (Or.inr (Or.inl rfl))),
              hzero_f (CoarseNode.right RightNode.p1) (Or.inr (Or.inr (Or.inr rfl)))]
          ring
        rw [hPhi0, mul_zero]
      dsimp only at hPhiP
      rw [hsum0, zero_sub, abs_neg, abs_of_pos (thetaVal_pos q)] at hPhiP
      linarith [deltaVal_lt_theta q]
  obtain ⟨πi, hπi⟩ := hw_bij_i i (Or.inl rfl)
  obtain ⟨πj, hπj⟩ := hw_bij_i j (Or.inr rfl)
  -- Relabel the 5 generators by `s : Fin 5` via `gen s := w (πi.symm s)`, and let `π := πi.symm.trans πj`!
  let gen : Fin 5 → Fin r := fun s => w (πi.symm s)
  let π : Fin 5 ≃ Fin 5 := πi.symm.trans πj
  have hgen_mem : ∀ s, gen s ∈ Sij := fun s => hw_mem (πi.symm s)
  have hgen_inj : Function.Injective gen := fun s₁ s₂ h =>
    πi.symm.injective (eqvS.injective (Subtype.ext h))
  have hgen_surj : ∀ k ∈ Sij, ∃ s : Fin 5, gen s = k := fun k hk =>
    ⟨πi (eqvS.symm ⟨k, hk⟩), by simp [gen, w]⟩
  have hsupp_i : ∀ s : Fin 5, suppSet L (gen s) i = {CoarseNode.left s} := fun s => by
    simp [gen, hπi]
  have hsupp_j : ∀ s : Fin 5, suppSet L (gen s) j = {CoarseNode.left (π s)} := fun s => by
    simp [gen, π, hπj]
  let a_wt : Fin 5 → ℝ := fun s => L.g (gen s) (i, selRow L.γ i (CoarseNode.left s))
  let b_wt : Fin 5 → ℝ := fun s => L.g (gen s) (j, selRow L.γ j (CoarseNode.left (π s)))
  have ha_pos : ∀ s, 0 < a_wt s := fun s => by
    have : CoarseNode.left s ∈ suppSet L (gen s) i := by rw [hsupp_i s]; simp
    exact (Finset.mem_filter.mp this).2
  have hb_pos : ∀ s, 0 < b_wt s := fun s => by
    have : CoarseNode.left (π s) ∈ suppSet L (gen s) j := by rw [hsupp_j s]; simp
    exact (Finset.mem_filter.mp this).2
  have hzero_i : ∀ (s : Fin 5) (f : CoarseNode), f ≠ CoarseNode.left s →
      L.g (gen s) (i, selRow L.γ i f) = 0 := by
    intro s f hne
    by_contra hne0
    have hpos : 0 < L.g (gen s) (i, selRow L.γ i f) := lt_of_le_of_ne (L.hg_nn _ _) (Ne.symm hne0)
    have hmem : f ∈ suppSet L (gen s) i := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hpos⟩
    rw [hsupp_i s, Finset.mem_singleton] at hmem
    exact hne hmem
  have hzero_j : ∀ (s : Fin 5) (f : CoarseNode), f ≠ CoarseNode.left (π s) →
      L.g (gen s) (j, selRow L.γ j f) = 0 := by
    intro s f hne
    by_contra hne0
    have hpos : 0 < L.g (gen s) (j, selRow L.γ j f) := lt_of_le_of_ne (L.hg_nn _ _) (Ne.symm hne0)
    have hmem : f ∈ suppSet L (gen s) j := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hpos⟩
    rw [hsupp_j s, Finset.mem_singleton] at hmem
    exact hne hmem
  have hPhi0_i : ∀ s : Fin 5, Phi0 L.γ i (L.g (gen s)) = a_wt s := by
    intro s; unfold Phi0
    have hL : ∑ t : Fin 5, L.g (gen s) (i, selRow L.γ i (CoarseNode.left t)) = a_wt s := by
      rw [Finset.sum_eq_single s]
      · intro t _ hts; exact hzero_i s (CoarseNode.left t) (fun h => hts (CoarseNode.left.inj h))
      · intro h; exact (h (Finset.mem_univ s)).elim
    have hR : ∑ rn : RightNode, L.g (gen s) (i, selRow L.γ i (CoarseNode.right rn)) = 0 :=
      Finset.sum_eq_zero fun rn _ => hzero_i s (CoarseNode.right rn) (fun h => by cases h)
    linarith
  have hPhi0_j : ∀ s : Fin 5, Phi0 L.γ j (L.g (gen s)) = b_wt s := by
    intro s; unfold Phi0
    have hL : ∑ t : Fin 5, L.g (gen s) (j, selRow L.γ j (CoarseNode.left t)) = b_wt s := by
      rw [Finset.sum_eq_single (π s)]
      · intro t _ hts; exact hzero_j s (CoarseNode.left t) (fun h => hts (CoarseNode.left.inj h))
      · intro h; exact (h (Finset.mem_univ (π s))).elim
    have hR : ∑ rn : RightNode, L.g (gen s) (j, selRow L.γ j (CoarseNode.right rn)) = 0 :=
      Finset.sum_eq_zero fun rn _ => hzero_j s (CoarseNode.right rn) (fun h => by cases h)
    linarith
  have hPhiP1_i : ∀ s : Fin 5,
      PhiP1 L.γ i (L.g (gen s)) = if s = 0 ∨ s = 1 ∨ s = 2 then a_wt s else 0 := by
    intro s; unfold PhiP1
    have hs5 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by fin_cases s <;> simp
    rcases hs5 with rfl | rfl | rfl | rfl | rfl
    · rw [hzero_i 0 (CoarseNode.left 1) (by decide), hzero_i 0 (CoarseNode.left 2) (by decide),
          hzero_i 0 (CoarseNode.right RightNode.p1) (fun h => by cases h)]; simp [a_wt]
    · rw [hzero_i 1 (CoarseNode.left 0) (by decide), hzero_i 1 (CoarseNode.left 2) (by decide),
          hzero_i 1 (CoarseNode.right RightNode.p1) (fun h => by cases h)]; simp [a_wt]
    · rw [hzero_i 2 (CoarseNode.left 0) (by decide), hzero_i 2 (CoarseNode.left 1) (by decide),
          hzero_i 2 (CoarseNode.right RightNode.p1) (fun h => by cases h)]; simp [a_wt]
    · rw [hzero_i 3 (CoarseNode.left 0) (by decide), hzero_i 3 (CoarseNode.left 1) (by decide),
          hzero_i 3 (CoarseNode.left 2) (by decide), hzero_i 3 (CoarseNode.right RightNode.p1) (fun h => by cases h)]; simp
    · rw [hzero_i 4 (CoarseNode.left 0) (by decide), hzero_i 4 (CoarseNode.left 1) (by decide),
          hzero_i 4 (CoarseNode.left 2) (by decide), hzero_i 4 (CoarseNode.right RightNode.p1) (fun h => by cases h)]; simp
  have hPhiP1_j : ∀ s : Fin 5,
      PhiP1 L.γ j (L.g (gen s)) = if π s = 0 ∨ π s = 1 ∨ π s = 2 then b_wt s else 0 := by
    intro s; unfold PhiP1
    have hπ5 : π s = 0 ∨ π s = 1 ∨ π s = 2 ∨ π s = 3 ∨ π s = 4 := by
      generalize π s = x; fin_cases x <;> simp
    rcases hπ5 with h0 | h1 | h2 | h3 | h4
    · rw [hzero_j s (CoarseNode.left 1) (by rw [h0]; decide),
          hzero_j s (CoarseNode.left 2) (by rw [h0]; decide),
          hzero_j s (CoarseNode.right RightNode.p1) (fun h => by cases h)]
      simp [b_wt, h0]
    · rw [hzero_j s (CoarseNode.left 0) (by rw [h1]; decide),
          hzero_j s (CoarseNode.left 2) (by rw [h1]; decide),
          hzero_j s (CoarseNode.right RightNode.p1) (fun h => by cases h)]
      simp [b_wt, h1]
    · rw [hzero_j s (CoarseNode.left 0) (by rw [h2]; decide),
          hzero_j s (CoarseNode.left 1) (by rw [h2]; decide),
          hzero_j s (CoarseNode.right RightNode.p1) (fun h => by cases h)]
      simp [b_wt, h2]
    · rw [hzero_j s (CoarseNode.left 0) (by rw [h3]; decide),
          hzero_j s (CoarseNode.left 1) (by rw [h3]; decide),
          hzero_j s (CoarseNode.left 2) (by rw [h3]; decide),
          hzero_j s (CoarseNode.right RightNode.p1) (fun h => by cases h)]
      simp [h3]
    · rw [hzero_j s (CoarseNode.left 0) (by rw [h4]; decide),
          hzero_j s (CoarseNode.left 1) (by rw [h4]; decide),
          hzero_j s (CoarseNode.left 2) (by rw [h4]; decide),
          hzero_j s (CoarseNode.right RightNode.p1) (fun h => by cases h)]
      simp [h4]
  -- Helper: evaluate `∑ k ∈ S_surv, lam * F k` as a sum over `s : Fin 5` using `gen s`!
  have hsum_gen : ∀ (ui uj : Target) (q : Fin n) (hq : q = i ∨ q = j) (F : Fin r → ℝ),
      let tgt := setIJ ui uj
      let Sq := (U0Set L).filter fun k => q ∈ JSet L k ∧ ∀ p ∈ L.G_good, allowedFull L k p (tgt p)
      ∑ k ∈ Sq, L.lam (fun l => (tgt l, none)) k * F k =
      ∑ s : Fin 5, L.lam (fun l => (tgt l, none)) (gen s) * F (gen s) := by
    intro ui uj q hq F tgt Sq
    have hsub : Sq ⊆ Sij := by
      intro k hk
      have hmem := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨hmem.1,
        (by rcases hq with rfl | rfl; exact Or.inl hmem.2.1; exact Or.inr hmem.2.1),
        fun p hp hpi hpj => by
          simpa [tgt, hsetIJ_other ui uj p hpi hpj] using hmem.2.2 p hp⟩
    have hEq_Sij : ∑ k ∈ Sq, L.lam (fun l => (tgt l, none)) k * F k =
        ∑ k ∈ Sij, L.lam (fun l => (tgt l, none)) k * F k := by
      apply Finset.sum_subset hsub
      intro k hkSij hknotSq
      have hmem := Finset.mem_filter.mp hkSij
      have hqJ : q ∈ JSet L k := by
        have hb := hboth k hmem.1 hmem.2.1 hmem.2.2
        rcases hq with rfl | rfl; exact hb.1; exact hb.2
      have hnotall : ¬ ∀ p ∈ L.G_good, allowedFull L k p (tgt p) := fun hall =>
        hknotSq (Finset.mem_filter.mpr ⟨hmem.1, hqJ, hall⟩)
      push Not at hnotall
      rcases hnotall with ⟨p, _, hnotp⟩
      rw [lam_eq_zero_of_not_allowed L k p tgt hnotp, zero_mul]
    rw [hEq_Sij]
    symm
    refine Finset.sum_bij (fun s _ => gen s) (fun s _ => hgen_mem s)
      (fun s₁ _ s₂ _ h => hgen_inj h)
      (fun k hk => let ⟨s, hs⟩ := hgen_surj k hk; ⟨s, Finset.mem_univ s, hs⟩)
      (fun _ _ => rfl)
  -- Step 2: `π` preserves `{0, 1, 2}`!
  have hπ_pres : ({0, 1, 2} : Finset (Fin 5)).image π = {0, 1, 2} := by
    by_contra hne012
    have hcard_im : (({0, 1, 2} : Finset (Fin 5)).image π).card = 3 := by
      rw [Finset.card_image_of_injective _ π.injective]; decide
    have hmemB : ({0, 1, 2} : Finset (Fin 5)).image π ∈ B := by
      unfold B
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_im⟩, hne012⟩
    let Tj : BTriple := ⟨({0, 1, 2} : Finset (Fin 5)).image π, hmemB⟩
    let tgt := setIJ none (some Tj)
    have h0 := sum_Phi0_surviving L i hi tgt (hsetIJ_bad none (some Tj))
    have hP := sum_PhiP1_surviving L i hi tgt (hsetIJ_i none (some Tj)) (hsetIJ_bad none (some Tj))
    dsimp only at h0 hP
    rw [hsum_gen none (some Tj) i (Or.inl rfl)] at h0 hP
    -- On `s ∈ {3, 4}`, `π s ∉ Tj.1`, so `gen s` is NOT allowed at `Tj` on block `j`, hence `lam = 0`!
    have hlam34 : ∀ s : Fin 5, s = 3 ∨ s = 4 → L.lam (fun l => (tgt l, none)) (gen s) = 0 := by
      intro s hs34
      apply lam_eq_zero_of_not_allowed L (gen s) j tgt
      dsimp only [tgt]
      rw [hsetIJ_j none (some Tj)]
      intro hall
      have hmem_s : CoarseNode.left (π s) ∈ suppSet L (gen s) j := by rw [hsupp_j s]; simp
      have hpos := allowedFull_imp_supp_pos L (gen s) j (some Tj) hall _ hmem_s
      simp only [targetPos, decide_eq_true_eq, Tj, Finset.mem_image] at hpos
      rcases hpos with ⟨t, ht012, hπeq⟩
      have hts : t = s := π.injective hπeq
      subst hts
      rcases hs34 with rfl | rfl <;> simp at ht012
    have hS_eq : ∑ s : Fin 5, L.lam (fun l => (tgt l, none)) (gen s) * Phi0 L.γ i (L.g (gen s)) =
        ∑ s : Fin 5, L.lam (fun l => (tgt l, none)) (gen s) * PhiP1 L.γ i (L.g (gen s)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hPhi0_i s, hPhiP1_i s]
      have hs5 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by fin_cases s <;> simp
      rcases hs5 with rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · simp [hlam34 3 (Or.inl rfl)]
      · simp [hlam34 4 (Or.inr rfl)]
    rw [hS_eq] at h0
    have h1 := abs_le.mp h0
    have h2 := abs_le.mp hP
    linarith [two_deltaVal_lt_one_sub_theta i]
  have hπ_012_iff : ∀ s : Fin 5, (π s = 0 ∨ π s = 1 ∨ π s = 2) ↔ (s = 0 ∨ s = 1 ∨ s = 2) := by
    intro s
    have hmem : π s ∈ ({0, 1, 2} : Finset (Fin 5)) ↔ s ∈ ({0, 1, 2} : Finset (Fin 5)) := by
      conv_lhs => rw [← hπ_pres]
      rw [Finset.mem_image]
      exact ⟨fun ⟨t, ht, h⟩ => π.injective h ▸ ht, fun hs => ⟨s, hs, rfl⟩⟩
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  -- Step 3: Weight matching `|b_wt k / a_wt k - 1| ≤ 2 * δ / (1 - δ)` for all `k ∈ Fin 5`!
  have hδ_lt_half : deltaVal n < 1 / 2 := by
    unfold deltaVal; rw [div_lt_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmatch : ∀ k : Fin 5, |b_wt k - a_wt k| ≤ (2 * deltaVal n / (1 - deltaVal n)) * a_wt k := by
    intro k
    let Ti := (singletonPair k).1
    let Tj' := (singletonPair k).2
    have hcard_im : (Tj'.1.image π).card = 3 := by
      rw [Finset.card_image_of_injective _ π.injective, B_card_three Tj']
    have hne012 : Tj'.1.image π ≠ {0, 1, 2} := by
      intro heq
      have : Tj'.1 = {0, 1, 2} := by
        have h1 : Tj'.1.image π = ({0, 1, 2} : Finset (Fin 5)).image π := heq.trans hπ_pres.symm
        ext x
        have hx : π x ∈ Tj'.1.image π ↔ π x ∈ ({0, 1, 2} : Finset (Fin 5)).image π := by rw [h1]
        simp only [Finset.mem_image] at hx
        exact ⟨fun h => let ⟨y, hy, hyx⟩ := hx.mp ⟨x, h, rfl⟩; π.injective hyx ▸ hy,
               fun h => let ⟨y, hy, hyx⟩ := hx.mpr ⟨x, h, rfl⟩; π.injective hyx ▸ hy⟩
      have hB := Tj'.2
      unfold B at hB
      exact (Finset.mem_filter.mp hB).2 this
    have hmemB : Tj'.1.image π ∈ B := by
      unfold B
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_im⟩, hne012⟩
    let Tj : BTriple := ⟨Tj'.1.image π, hmemB⟩
    let tgt := setIJ (some Ti) (some Tj)
    have h0i := sum_Phi0_surviving L i hi tgt (hsetIJ_bad (some Ti) (some Tj))
    have h0j := sum_Phi0_surviving L j hj tgt (hsetIJ_bad (some Ti) (some Tj))
    dsimp only at h0i h0j
    rw [hsum_gen (some Ti) (some Tj) i (Or.inl rfl)] at h0i
    rw [hsum_gen (some Ti) (some Tj) j (Or.inr rfl)] at h0j
    -- Every `s ≠ k` has `lam = 0`!
    have hlam_ne : ∀ s : Fin 5, s ≠ k → L.lam (fun l => (tgt l, none)) (gen s) = 0 := by
      intro s hsk
      have hnot_both : ¬ (s ∈ Ti.1 ∧ s ∈ Tj'.1) := by
        rintro ⟨h1, h2⟩
        have hmem : s ∈ Ti.1 ∩ Tj'.1 := Finset.mem_inter.mpr ⟨h1, h2⟩
        rw [singletonPair_inter k, Finset.mem_singleton] at hmem
        exact hsk hmem
      by_cases hs1 : s ∈ Ti.1
      · have hs2 : s ∉ Tj'.1 := fun h => hnot_both ⟨hs1, h⟩
        apply lam_eq_zero_of_not_allowed L (gen s) j tgt
        dsimp only [tgt]
        rw [hsetIJ_j (some Ti) (some Tj)]
        intro hall
        have hmem_s : CoarseNode.left (π s) ∈ suppSet L (gen s) j := by rw [hsupp_j s]; simp
        have hpos := allowedFull_imp_supp_pos L (gen s) j (some Tj) hall _ hmem_s
        simp only [targetPos, decide_eq_true_eq, Tj, Finset.mem_image] at hpos
        rcases hpos with ⟨t, ht, hπeq⟩
        exact hs2 (π.injective hπeq ▸ ht)
      · apply lam_eq_zero_of_not_allowed L (gen s) i tgt
        dsimp only [tgt]
        rw [hsetIJ_i (some Ti) (some Tj)]
        intro hall
        have hmem_s : CoarseNode.left s ∈ suppSet L (gen s) i := by rw [hsupp_i s]; simp
        have hpos := allowedFull_imp_supp_pos L (gen s) i (some Ti) hall _ hmem_s
        simp only [targetPos, decide_eq_true_eq] at hpos
        exact hs1 hpos
    have hsum_i : ∑ s : Fin 5, L.lam (fun l => (tgt l, none)) (gen s) * Phi0 L.γ i (L.g (gen s)) =
        L.lam (fun l => (tgt l, none)) (gen k) * a_wt k := by
      rw [Finset.sum_eq_single k (fun s _ hsk => by rw [hlam_ne s hsk, zero_mul])
        (fun h => (h (Finset.mem_univ k)).elim), hPhi0_i k]
    have hsum_j : ∑ s : Fin 5, L.lam (fun l => (tgt l, none)) (gen s) * Phi0 L.γ j (L.g (gen s)) =
        L.lam (fun l => (tgt l, none)) (gen k) * b_wt k := by
      rw [Finset.sum_eq_single k (fun s _ hsk => by rw [hlam_ne s hsk, zero_mul])
        (fun h => (h (Finset.mem_univ k)).elim), hPhi0_j k]
    rw [hsum_i] at h0i; rw [hsum_j] at h0j
    set lamk := L.lam (fun l => (tgt l, none)) (gen k)
    have h1 := abs_le.mp h0i
    have h2 := abs_le.mp h0j
    have hlamk_a_ge : 1 - deltaVal n ≤ lamk * a_wt k := by linarith
    have hlamk_nn : 0 ≤ lamk := L.hlam_nn _ _
    have hlamk_pos : 0 < lamk := by
      by_contra hle
      have h0 : lamk = 0 := le_antisymm (le_of_not_gt hle) hlamk_nn
      rw [h0, zero_mul] at hlamk_a_ge; linarith
    have hdiff : |lamk * b_wt k - lamk * a_wt k| ≤ 2 * deltaVal n := by
      rw [abs_le]; constructor <;> linarith
    have hfactor : |lamk * b_wt k - lamk * a_wt k| = lamk * |b_wt k - a_wt k| := by
      rw [← mul_sub, abs_mul, abs_of_pos hlamk_pos]
    rw [hfactor] at hdiff
    have h1mδ : 0 < 1 - deltaVal n := by linarith
    -- Multiply desired inequality by `lamk * (1 - δ) > 0`!
    have hgoal_mul : lamk * (1 - deltaVal n) * |b_wt k - a_wt k| ≤
        lamk * (1 - deltaVal n) * ((2 * deltaVal n / (1 - deltaVal n)) * a_wt k) := by
      have hRHS : lamk * (1 - deltaVal n) * ((2 * deltaVal n / (1 - deltaVal n)) * a_wt k) =
          (2 * deltaVal n) * (lamk * a_wt k) := by
        field_simp [ne_of_gt h1mδ]
      rw [hRHS]
      have hLHS : lamk * (1 - deltaVal n) * |b_wt k - a_wt k| =
          (1 - deltaVal n) * (lamk * |b_wt k - a_wt k|) := by ring
      rw [hLHS]
      have hδ0 := le_of_lt (deltaVal_pos n)
      nlinarith
    exact le_of_mul_le_mul_left hgoal_mul (mul_pos hlamk_pos h1mδ)
  -- Step 4: Contradiction at `(P(θ_i), P(θ_j))`!
  let tgtP := setIJ none none
  have hPi := sum_PhiP1_surviving L i hi tgtP (hsetIJ_i none none) (hsetIJ_bad none none)
  have hPj := sum_PhiP1_surviving L j hj tgtP (hsetIJ_j none none) (hsetIJ_bad none none)
  dsimp only at hPi hPj
  rw [hsum_gen none none i (Or.inl rfl)] at hPi
  rw [hsum_gen none none j (Or.inr rfl)] at hPj
  let lamP : Fin 5 → ℝ := fun s => L.lam (fun l => (tgtP l, none)) (gen s)
  have hSi : ∑ s : Fin 5, lamP s * PhiP1 L.γ i (L.g (gen s)) =
      lamP 0 * a_wt 0 + lamP 1 * a_wt 1 + lamP 2 * a_wt 2 := by
    rw [Fin.sum_univ_five]
    simp [hPhiP1_i]
  have hSj : ∑ s : Fin 5, lamP s * PhiP1 L.γ j (L.g (gen s)) =
      lamP 0 * b_wt 0 + lamP 1 * b_wt 1 + lamP 2 * b_wt 2 := by
    rw [Fin.sum_univ_five]
    simp [hPhiP1_j, hπ_012_iff]
  change |∑ s : Fin 5, lamP s * PhiP1 L.γ i (L.g (gen s)) - thetaVal n i| ≤ deltaVal n at hPi
  change |∑ s : Fin 5, lamP s * PhiP1 L.γ j (L.g (gen s)) - thetaVal n j| ≤ deltaVal n at hPj
  rw [hSi] at hPi; rw [hSj] at hPj
  set Si := lamP 0 * a_wt 0 + lamP 1 * a_wt 1 + lamP 2 * a_wt 2
  set Sj := lamP 0 * b_wt 0 + lamP 1 * b_wt 1 + lamP 2 * b_wt 2
  have hSi_le : Si ≤ thetaVal n i + deltaVal n := by linarith [(abs_le.mp hPi).2]
  have hdiff_S : |Sj - Si| ≤ (2 * deltaVal n / (1 - deltaVal n)) * Si := by
    have hcalc : Sj - Si =
        lamP 0 * (b_wt 0 - a_wt 0) + lamP 1 * (b_wt 1 - a_wt 1) + lamP 2 * (b_wt 2 - a_wt 2) := by
      ring
    rw [hcalc]
    have h0 := mul_le_mul_of_nonneg_left (hmatch 0) (L.hlam_nn (fun l => (tgtP l, none)) (gen 0))
    have h1 := mul_le_mul_of_nonneg_left (hmatch 1) (L.hlam_nn (fun l => (tgtP l, none)) (gen 1))
    have h2 := mul_le_mul_of_nonneg_left (hmatch 2) (L.hlam_nn (fun l => (tgtP l, none)) (gen 2))
    have ht0 : |lamP 0 * (b_wt 0 - a_wt 0)| = lamP 0 * |b_wt 0 - a_wt 0| := by
      rw [abs_mul, abs_of_nonneg (L.hlam_nn _ _)]
    have ht1 : |lamP 1 * (b_wt 1 - a_wt 1)| = lamP 1 * |b_wt 1 - a_wt 1| := by
      rw [abs_mul, abs_of_nonneg (L.hlam_nn _ _)]
    have ht2 : |lamP 2 * (b_wt 2 - a_wt 2)| = lamP 2 * |b_wt 2 - a_wt 2| := by
      rw [abs_mul, abs_of_nonneg (L.hlam_nn _ _)]
    have htri := abs_add_le (lamP 0 * (b_wt 0 - a_wt 0) + lamP 1 * (b_wt 1 - a_wt 1))
      (lamP 2 * (b_wt 2 - a_wt 2))
    have htri2 := abs_add_le (lamP 0 * (b_wt 0 - a_wt 0)) (lamP 1 * (b_wt 1 - a_wt 1))
    change lamP 0 * |b_wt 0 - a_wt 0| ≤ _ at h0
    change lamP 1 * |b_wt 1 - a_wt 1| ≤ _ at h1
    change lamP 2 * |b_wt 2 - a_wt 2| ≤ _ at h2
    linarith [show (2 * deltaVal n / (1 - deltaVal n)) * Si =
      lamP 0 * ((2 * deltaVal n / (1 - deltaVal n)) * a_wt 0) +
      lamP 1 * ((2 * deltaVal n / (1 - deltaVal n)) * a_wt 1) +
      lamP 2 * ((2 * deltaVal n / (1 - deltaVal n)) * a_wt 2) by ring]
  have hθ_sep : 1 / ((n : ℝ) + 1) ≤ |thetaVal n i - thetaVal n j| := by
    unfold thetaVal
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiff : ((i.1 : ℝ) + 1) / ((n : ℝ) + 1) - ((j.1 : ℝ) + 1) / ((n : ℝ) + 1) =
        ((i.1 : ℝ) - (j.1 : ℝ)) / ((n : ℝ) + 1) := by ring
    rw [hdiff, abs_div, abs_of_pos hden, div_le_div_iff_of_pos_right hden]
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hθ_upper : |thetaVal n i - thetaVal n j| ≤ 2 * deltaVal n + |Sj - Si| := by
    have h1 := abs_le.mp hPi
    have h2 := abs_le.mp hPj
    have h3 := abs_le.mp (le_refl |Sj - Si|)
    rw [abs_le]; constructor <;> linarith
  have hδ_le_1_40 : deltaVal n ≤ 1 / 40 := by
    unfold deltaVal
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 0 < n := Fin.pos i; exact_mod_cast this
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1mδ : 0 < 1 - deltaVal n := by linarith
  have hbound6 : 2 * deltaVal n + (2 * deltaVal n / (1 - deltaVal n)) * (thetaVal n i + deltaVal n) <
      6 * deltaVal n := by
    have hθ1 := thetaVal_lt_one i
    have hδ0 := deltaVal_pos n
    have hmul : (2 * deltaVal n / (1 - deltaVal n)) * (thetaVal n i + deltaVal n) <
        4 * deltaVal n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ h1mδ]
      nlinarith
    linarith
  have h6δ_lt : 6 * deltaVal n < 1 / ((n : ℝ) + 1) := by
    unfold deltaVal
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : 6 * (1 / (20 * ((n : ℝ) + 1))) = (3 / 10) * (1 / ((n : ℝ) + 1)) := by
      field_simp [ne_of_gt hden]; ring
    rw [this]
    nlinarith [div_pos one_pos hden]
  have h2δ_nn : 0 ≤ 2 * deltaVal n / (1 - deltaVal n) := by
    have := deltaVal_pos n; positivity
  have hstep := mul_le_mul_of_nonneg_left hSi_le h2δ_nn
  linarith

/-!
## Proposition 6: Quantitative Stability and Multigraph Charging
-/

private lemma ratio_d_ge3 (d : ℕ) (hd : 3 ≤ d) :
    (d : ℝ) * ((3 : ℝ) / 5) ^ (d - 1) ≤ (27 : ℝ) / 25 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ]
    have hmul : ((k + 1 : ℕ) : ℝ) * ((3 : ℝ) / 5) ≤ (k : ℝ) := by
      have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast; linarith
    have hpow_nn : (0 : ℝ) ≤ ((3 : ℝ) / 5) ^ (k - 1) := by positivity
    have h1 : ((k + 1 : ℕ) : ℝ) * (((3 : ℝ) / 5) ^ (k - 1) * (3 / 5)) =
        (((k + 1 : ℕ) : ℝ) * (3 / 5)) * ((3 : ℝ) / 5) ^ (k - 1) := by ring
    rw [h1]
    exact le_trans (mul_le_mul_of_nonneg_right hmul hpow_nn) ih

private lemma pow_three_fifths_shift (d : ℕ) (hd : 3 ≤ d) :
    ((3 : ℝ) / 5) ^ (d - 4) ≤ (125 : ℝ) / 27 * ((3 : ℝ) / 5) ^ (d - 1) := by
  by_cases h3 : d = 3
  · subst h3; norm_num
  · have hge4 : 4 ≤ d := by omega
    have hEq : d - 1 = (d - 4) + 3 := by omega
    rw [hEq, pow_add]
    have : (125 : ℝ) / 27 * (((3 : ℝ) / 5) ^ (d - 4) * ((3 : ℝ) / 5) ^ 3) =
        ((3 : ℝ) / 5) ^ (d - 4) := by ring
    linarith

/-- **Proposition 6 (Unassigned Lower Bound):**
`u ≥ (5/2 + 1/600) * n_g`. -/
lemma prop6_unassigned_ge {n r : ℕ} (L : LockedFactorization n r) :
    ((5 : ℝ) / 2 + 1 / 600) * (L.G_good.card : ℝ) ≤ (L.unassigned.card : ℝ) := by
  classical
  let ng := L.G_good.card
  by_cases hng0 : ng = 0
  · simp [ng, hng0]
  have hng_pos : (0 : ℝ) < (ng : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hng0
  let ε0 : ℝ := 1 / 600
  by_contra hlt
  push Not at hlt
  -- `u < (5/2 + ε0) * ng`
  let U0 := U0Set L
  have hU0_le : U0.card ≤ L.unassigned.card := Finset.card_filter_le _ _
  have hU0_lt : (U0.card : ℝ) < ((5 : ℝ) / 2 + ε0) * (ng : ℝ) :=
    lt_of_le_of_lt (by exact_mod_cast hU0_le) hlt
  -- Partition `U0` into `d = 1`, `d = 2`, `d ≥ 3`
  have hd_ge1 : ∀ k ∈ U0, 1 ≤ (JSet L k).card := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2.2 with ⟨i, hi, f, hf⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, f, hf⟩⟩
  let U1 := U0.filter fun k => (JSet L k).card = 1
  let U2 := U0.filter fun k => (JSet L k).card = 2
  let U3 := U0.filter fun k => 3 ≤ (JSet L k).card
  have hU_sum : U1.card + U2.card + U3.card = U0.card := by
    have hdisj12 : Disjoint U1 U2 := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj123 : Disjoint (U1 ∪ U2) U3 := by
      rw [Finset.disjoint_left]; intro k h12 h3
      have h3' := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    have hunion : U1 ∪ U2 ∪ U3 = U0 := by
      ext k; simp only [U1, U2, U3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
      · intro hk
        have h1 := hd_ge1 k hk
        by_cases hc1 : (JSet L k).card = 1
        · exact Or.inl (Or.inl ⟨hk, hc1⟩)
        · by_cases hc2 : (JSet L k).card = 2
          · exact Or.inl (Or.inr ⟨hk, hc2⟩)
          · exact Or.inr ⟨hk, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj123, hunion]
  -- Local counts per good block `i ∈ L.G_good`
  let u1Of : Fin n → ℕ := fun i => (U1.filter fun k => i ∈ JSet L k).card
  let deg2 : Fin n → ℕ := fun i => (U2.filter fun k => i ∈ JSet L k).card
  let E3 : Fin n → ℝ := fun i =>
    ∑ k ∈ U3.filter (fun k => i ∈ JSet L k), ((3 : ℝ) / 5) ^ ((JSet L k).card - 1)
  have hE3_nn : ∀ i, 0 ≤ E3 i := fun i => Finset.sum_nonneg fun k _ => by positivity
  -- Helper: expected survival probability of `k` over `S ⊆ G_good` is `≤ (3/5)^(J_k ∩ S).card`!
  have hwExp_surv_le : ∀ (S : Finset (Fin n)) (_ : S ⊆ L.G_good) (k : Fin r),
      wExp S (fun cfg => if ∀ r : S, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r) then (1 : ℝ) else 0) ≤
        ((3 : ℝ) / 5) ^ ((JSet L k ∩ S).card) := by
    intro S hSG k
    have hEq := wExp_prod_indicator S (JSet L k ∩ S) Finset.inter_subset_right
      (fun r T => allowedFull L k r T)
    have hrew : (fun cfg : S → BTriple => if ∀ r : S, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r) then (1 : ℝ) else 0) =
        (fun cfg : S → BTriple => if ∀ r : S, r.1 ∈ JSet L k ∩ S → allowedFull L k r.1 (cfg r) then (1 : ℝ) else 0) := by
      ext cfg; congr 1; apply propext
      constructor <;> intro h r hr
      · exact h r (Finset.mem_inter.mp hr).1
      · exact h r (Finset.mem_inter.mpr ⟨hr, r.2⟩)
    rw [hrew, hEq]
    calc
      ∏ r ∈ JSet L k ∩ S, ∑ T : BTriple, (if allowedFull L k r T then mu T else 0)
          ≤ ∏ _r ∈ JSet L k ∩ S, ((3 : ℝ) / 5) := by
            refine Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun T _ => by
              split_ifs; exact mu_nonneg T; exact le_rfl)
              (fun r hr => prob_allowed_le_three_fifths L k r (Finset.mem_inter.mp hr).1)
      _ = ((3 : ℝ) / 5) ^ ((JSet L k ∩ S).card) := Finset.prod_const _
  -- Step 1: Conditional counting inequality (2): `3 ≤ u1Of i + (3/5) * deg2 i + E3 i`!
  have hineq2 : ∀ i ∈ L.G_good, (3 : ℝ) ≤ (u1Of i : ℝ) + (3 / 5 : ℝ) * (deg2 i : ℝ) + E3 i := by
    intro i hi
    let Si := L.G_good.erase i
    have hSi_sub : Si ⊆ L.G_good := Finset.erase_subset i L.G_good
    let tgtOf : (Si → BTriple) → Fin n → Target := fun cfg q =>
      if h : q ∈ Si then some (cfg ⟨q, h⟩) else some T0
    -- For every `cfg : Si → BTriple`, Lemma 4 gives `3 ≤ ∑ k ∈ U0_i, surv(k, cfg)`!
    let U0i := U0.filter fun k => i ∈ JSet L k
    have hdet : ∀ cfg : Si → BTriple,
        (3 : ℝ) ≤ ∑ k ∈ U0i, if ∀ r : Si, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r) then (1 : ℝ) else 0 := by
      intro cfg
      have hbad : ∀ q, q ∉ L.G_good → tgtOf cfg q = some T0 := by
        intro q hq; have hnot : q ∉ Si := fun h => hq (hSi_sub h); simp [tgtOf, hnot]
      have h4 := lemma4_rmin3 L i hi (tgtOf cfg) hbad
      have hsub :
          (U0.filter fun k => i ∈ JSet L k ∧ ∀ q ∈ L.G_good, q ≠ i → allowedFull L k q (tgtOf cfg q)) ⊆
          U0i.filter fun k => ∀ r : Si, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r) := by
        intro k hk
        have hmem := Finset.mem_filter.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem.1, hmem.2.1⟩, fun r _ => ?_⟩
        have hri : r.1 ≠ i := (Finset.mem_erase.mp r.2).1
        have hrG : r.1 ∈ L.G_good := (Finset.mem_erase.mp r.2).2
        simpa [tgtOf, r.2] using hmem.2.2 r.1 hrG hri
      have hcard : (3 : ℕ) ≤ (U0i.filter fun k => ∀ r : Si, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r)).card :=
        le_trans h4 (Finset.card_le_card hsub)
      have hsum_eq :
          (∑ k ∈ U0i, if ∀ r : Si, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r) then (1 : ℝ) else 0) =
          ((U0i.filter fun k => ∀ r : Si, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r)).card : ℝ) := by
        simp [Finset.sum_boole]
      rw [hsum_eq]; exact_mod_cast hcard
    -- Take `wExp Si` of both sides!
    have hexp := wExp_mono Si hdet
    rw [wExp_const, wExp_sum] at hexp
    have hbound : ∑ k ∈ U0i, wExp Si (fun cfg => if ∀ r : Si, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r) then (1 : ℝ) else 0) ≤
        ∑ k ∈ U0i, ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hki : i ∈ JSet L k := (Finset.mem_filter.mp hk).2
      have hcard_inter : (JSet L k ∩ Si).card = (JSet L k).card - 1 := by
        have hEq : JSet L k ∩ Si = (JSet L k).erase i := by
          ext q; simp only [Si, Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hqJ, hqi, _⟩; exact ⟨hqi, hqJ⟩
          · rintro ⟨hqi, hqJ⟩; exact ⟨hqJ, hqi, (Finset.mem_filter.mp hqJ).1⟩
        rw [hEq, Finset.card_erase_of_mem hki]
      rw [← hcard_inter]
      exact hwExp_surv_le Si hSi_sub k
    -- Split `U0i` into `U1_i`, `U2_i`, `U3_i`
    have hsplit_U0i :
        ∑ k ∈ U0i, ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) =
        (u1Of i : ℝ) + (3 / 5 : ℝ) * (deg2 i : ℝ) + E3 i := by
      let U1i := U1.filter fun k => i ∈ JSet L k
      let U2i := U2.filter fun k => i ∈ JSet L k
      let U3i := U3.filter fun k => i ∈ JSet L k
      have hd12 : Disjoint U1i U2i := by
        rw [Finset.disjoint_left]; intro k h1 h2
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
      have hd123 : Disjoint (U1i ∪ U2i) U3i := by
        rw [Finset.disjoint_left]; intro k h12 h3
        have h3' := (Finset.mem_filter.mp (Finset.mem_filter.mp h3).1).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2; omega
        · have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2; omega
      have hunion : U1i ∪ U2i ∪ U3i = U0i := by
        ext k; simp only [U1i, U2i, U3i, U1, U2, U3, U0i, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨⟨hk, _⟩, hki⟩ | ⟨⟨hk, _⟩, hki⟩) | ⟨⟨hk, _⟩, hki⟩) <;> exact ⟨hk, hki⟩
        · rintro ⟨hk, hki⟩
          have h1 := hd_ge1 k hk
          by_cases hc1 : (JSet L k).card = 1
          · exact Or.inl (Or.inl ⟨⟨hk, hc1⟩, hki⟩)
          · by_cases hc2 : (JSet L k).card = 2
            · exact Or.inl (Or.inr ⟨⟨hk, hc2⟩, hki⟩)
            · exact Or.inr ⟨⟨hk, by omega⟩, hki⟩
      rw [← hunion, Finset.sum_union hd123, Finset.sum_union hd12]
      have hs1 : ∑ k ∈ U1i, ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) = (u1Of i : ℝ) := by
        trans ∑ _k ∈ U1i, (1 : ℝ)
        · refine Finset.sum_congr rfl fun k hk => ?_
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2; simp [h1]
        · simp [u1Of, U1i]
      have hs2 : ∑ k ∈ U2i, ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) = (3 / 5 : ℝ) * (deg2 i : ℝ) := by
        trans ∑ _k ∈ U2i, ((3 : ℝ) / 5)
        · refine Finset.sum_congr rfl fun k hk => ?_
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2; simp [h2]
        · simp [deg2, U2i, mul_comm]
      rw [hs1, hs2]
    linarith
  -- Double counting identities for sums over `i ∈ L.G_good`
  have hsum_u1 : ∑ i ∈ L.G_good, (u1Of i : ℝ) = (U1.card : ℝ) := by
    have hnat : ∑ i ∈ L.G_good, u1Of i = U1.card := by
      simp only [u1Of, Finset.card_eq_sum_ones]
      calc
        ∑ i ∈ L.G_good, ∑ _k ∈ U1.filter (fun k => i ∈ JSet L k), 1
            = ∑ i ∈ L.G_good, ∑ k ∈ U1, if i ∈ JSet L k then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
        _ = ∑ k ∈ U1, ∑ i ∈ L.G_good, if i ∈ JSet L k then 1 else 0 := Finset.sum_comm
        _ = ∑ k ∈ U1, (JSet L k).card := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_filter]
              have hEq : L.G_good.filter (fun i => i ∈ JSet L k) = JSet L k := by
                ext i; simp only [Finset.mem_filter, JSet]; tauto
              rw [hEq, Finset.card_eq_sum_ones]
        _ = ∑ _k ∈ U1, 1 := Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
    exact_mod_cast hnat
  have hsum_deg2 : ∑ i ∈ L.G_good, (deg2 i : ℝ) = 2 * (U2.card : ℝ) := by
    have hnat : ∑ i ∈ L.G_good, deg2 i = 2 * U2.card := by
      simp only [deg2, Finset.card_eq_sum_ones]
      calc
        ∑ i ∈ L.G_good, ∑ _k ∈ U2.filter (fun k => i ∈ JSet L k), 1
            = ∑ i ∈ L.G_good, ∑ k ∈ U2, if i ∈ JSet L k then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
        _ = ∑ k ∈ U2, ∑ i ∈ L.G_good, if i ∈ JSet L k then 1 else 0 := Finset.sum_comm
        _ = ∑ k ∈ U2, (JSet L k).card := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_filter]
              have hEq : L.G_good.filter (fun i => i ∈ JSet L k) = JSet L k := by
                ext i; simp only [Finset.mem_filter, JSet]; tauto
              rw [hEq, Finset.card_eq_sum_ones]
        _ = ∑ _k ∈ U2, 2 := Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
        _ = 2 * ∑ _k ∈ U2, 1 := by simp [mul_comm]
    exact_mod_cast hnat
  let S3 : ℝ := ∑ i ∈ L.G_good, E3 i
  have hS3_eq : S3 = ∑ k ∈ U3, ((JSet L k).card : ℝ) * ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) := by
    unfold S3 E3
    calc
      ∑ i ∈ L.G_good, ∑ k ∈ U3.filter (fun k => i ∈ JSet L k), ((3 : ℝ) / 5) ^ ((JSet L k).card - 1)
          = ∑ i ∈ L.G_good, ∑ k ∈ U3, if i ∈ JSet L k then ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) else 0 := by
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
      _ = ∑ k ∈ U3, ∑ i ∈ L.G_good, if i ∈ JSet L k then ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) else 0 := Finset.sum_comm
      _ = ∑ k ∈ U3, ((JSet L k).card : ℝ) * ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_filter]
            have hEq : L.G_good.filter (fun i => i ∈ JSet L k) = JSet L k := by
              ext i; simp only [Finset.mem_filter, JSet]; tauto
            rw [hEq, Finset.sum_const, nsmul_eq_mul]
  -- Inequality (3): `(1/5) * U1.card + (1/9) * S3 < (6/5) * ε0 * ng`!
  have hineq3 : (1 / 5 : ℝ) * (U1.card : ℝ) + (1 / 9 : ℝ) * S3 < (6 / 5 : ℝ) * ε0 * (ng : ℝ) := by
    have hsum2 : (3 : ℝ) * (ng : ℝ) ≤ (U1.card : ℝ) + (6 / 5 : ℝ) * (U2.card : ℝ) + S3 := by
      have h := Finset.sum_le_sum fun i hi => hineq2 i hi
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h
      rw [hsum_u1, hsum_deg2] at h
      change (ng : ℝ) * 3 ≤ (U1.card : ℝ) + (3 / 5 : ℝ) * (2 * (U2.card : ℝ)) + S3 at h
      linarith
    have hS3_gap : (1 / 9 : ℝ) * S3 ≤ (6 / 5 : ℝ) * (U3.card : ℝ) - S3 := by
      rw [hS3_eq]
      have h10 : (10 / 9 : ℝ) * ∑ k ∈ U3, ((JSet L k).card : ℝ) * ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) ≤
          (6 / 5 : ℝ) * (U3.card : ℝ) := by
        rw [Finset.mul_sum]
        calc
          ∑ k ∈ U3, (10 / 9 : ℝ) * (((JSet L k).card : ℝ) * ((3 : ℝ) / 5) ^ ((JSet L k).card - 1))
              ≤ ∑ _k ∈ U3, ((6 : ℝ) / 5) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hd3 := (Finset.mem_filter.mp hk).2
                have := ratio_d_ge3 (JSet L k).card hd3
                linarith
          _ = (6 / 5 : ℝ) * (U3.card : ℝ) := by simp [mul_comm]
      linarith
    have hU0_cast : (U1.card : ℝ) + (U2.card : ℝ) + (U3.card : ℝ) = (U0.card : ℝ) := by
      exact_mod_cast hU_sum
    linarith
  -- Step 2: Clean vs dirty blocks
  let Clean : Finset (Fin n) := L.G_good.filter fun i => u1Of i = 0 ∧ E3 i < 1 / 5
  let Dirty : Finset (Fin n) := L.G_good \ Clean
  have hpart_G : Clean.card + Dirty.card = ng := by
    have hsub : Clean ⊆ L.G_good := Finset.filter_subset _ _
    dsimp only [Dirty, ng]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have := Finset.card_le_card hsub; omega
  have hdirty_lt : (Dirty.card : ℝ) < 54 * ε0 * (ng : ℝ) := by
    have hmarkov : (Dirty.card : ℝ) ≤ (U1.card : ℝ) + 5 * S3 := by
      have hper : ∀ i ∈ Dirty, (1 : ℝ) ≤ (u1Of i : ℝ) + 5 * E3 i := by
        intro i hi
        have hnotC : ¬ (u1Of i = 0 ∧ E3 i < 1 / 5) := fun h =>
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, h⟩)
        by_cases h1 : u1Of i = 0
        · have h2 : (1 / 5 : ℝ) ≤ E3 i := by
            by_contra hlt; push Not at hlt; exact hnotC ⟨h1, hlt⟩
          linarith
        · have hge1 : (1 : ℝ) ≤ (u1Of i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h1
          linarith [hE3_nn i]
      have hsumD := Finset.sum_le_sum hper
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum] at hsumD
      have hsubD : Dirty ⊆ L.G_good := Finset.sdiff_subset
      have h1 : ∑ i ∈ Dirty, (u1Of i : ℝ) ≤ ∑ i ∈ L.G_good, (u1Of i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubD fun i _ _ => Nat.cast_nonneg _
      have h2 : ∑ i ∈ Dirty, E3 i ≤ ∑ i ∈ L.G_good, E3 i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubD fun i _ _ => hE3_nn i
      rw [hsum_u1] at h1
      linarith
    have hstep1 : (U1.card : ℝ) + 5 * S3 ≤ 45 * ((1 / 5 : ℝ) * (U1.card : ℝ) + (1 / 9 : ℝ) * S3) := by
      have hu1_nn : (0 : ℝ) ≤ (U1.card : ℝ) := Nat.cast_nonneg _
      linarith
    have hstep2 : 45 * ((1 / 5 : ℝ) * (U1.card : ℝ) + (1 / 9 : ℝ) * S3) < 45 * (6 / 5 * ε0 * (ng : ℝ)) :=
      mul_lt_mul_of_pos_left hineq3 (by norm_num)
    have h45 : 45 * (6 / 5 * ε0 * (ng : ℝ)) = 54 * ε0 * (ng : ℝ) := by ring
    exact lt_of_le_of_lt (le_trans hmarkov hstep1) (h45 ▸ hstep2)
  have hclean_deg_ge5 : ∀ i ∈ Clean, 5 ≤ deg2 i := by
    intro i hi
    have hmem := Finset.mem_filter.mp hi
    have h2 := hineq2 i hmem.1
    rw [hmem.2.1] at h2
    simp only [Nat.cast_zero, zero_add] at h2
    have hgt : (14 / 3 : ℝ) < (deg2 i : ℝ) := by linarith [hmem.2.2]
    by_contra hlt5; push Not at hlt5
    have hle4 : (deg2 i : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hlt5
    linarith
  -- Excess degree `S_ex`
  let Sex : ℝ := (∑ i ∈ Clean, ((deg2 i : ℝ) - 5)) + (∑ j ∈ Dirty, (deg2 j : ℝ))
  have hSex_lt : Sex < 272 * ε0 * (ng : ℝ) := by
    have hsplit_deg : (∑ i ∈ Clean, (deg2 i : ℝ)) + (∑ j ∈ Dirty, (deg2 j : ℝ)) = 2 * (U2.card : ℝ) := by
      rw [← hsum_deg2, ← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext i; by_cases h : i ∈ Clean
      · simp [h, (Finset.mem_filter.mp h).1]
      · simp [h]
    have hSex_eq : Sex = 2 * (U2.card : ℝ) - 5 * (Clean.card : ℝ) := by
      unfold Sex
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
    have hU2_le : (U2.card : ℝ) ≤ (U0.card : ℝ) := by exact_mod_cast (show U2.card ≤ U0.card by omega)
    have hC_cast : (Clean.card : ℝ) + (Dirty.card : ℝ) = (ng : ℝ) := by exact_mod_cast hpart_G
    have h1 : 2 * (U2.card : ℝ) < 2 * (((5 : ℝ) / 2 + ε0) * (ng : ℝ)) := by
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hU2_le hU0_lt) (by norm_num)
    have h2 : 5 * (Dirty.card : ℝ) < 5 * (54 * ε0 * (ng : ℝ)) :=
      mul_lt_mul_of_pos_left hdirty_lt (by norm_num)
    have h3 : Sex = 2 * (U2.card : ℝ) + 5 * (Dirty.card : ℝ) - 5 * (ng : ℝ) := by
      linarith [hSex_eq, hC_cast]
    have hmul_ε : 2 * (((5 : ℝ) / 2 + ε0) * (ng : ℝ)) + 5 * (54 * ε0 * (ng : ℝ)) - 5 * (ng : ℝ) =
        272 * ε0 * (ng : ℝ) := by ring
    rw [h3, ← hmul_ε]
    exact sub_lt_sub_right (add_lt_add h1 h2) (5 * (ng : ℝ))
  -- Step 3: Case A — No clean degree-5 block can have ≥ 2 distinct neighbors in `G₂`!
  let edgesOf : Fin n → Finset (Fin r) := fun i => U2.filter fun k => i ∈ JSet L k
  let edgesBetween : Fin n → Fin n → Finset (Fin r) := fun i j =>
    U2.filter fun k => JSet L k = {i, j}
  have hcaseA : ∀ i ∈ Clean, deg2 i = 5 →
      ∃ j ∈ L.G_good, j ≠ i ∧ edgesOf i = edgesBetween i j := by
    intro i hi hdeg5
    have hiG : i ∈ L.G_good := (Finset.mem_filter.mp hi).1
    have hu1_0 : u1Of i = 0 := (Finset.mem_filter.mp hi).2.1
    have hE3_lt : E3 i < 1 / 5 := (Finset.mem_filter.mp hi).2.2
    -- Every `k ∈ edgesOf i` has `JSet L k = {i, j}` for a unique `j ∈ L.G_good \ {i}`!
    have hex_other : ∀ k ∈ edgesOf i, ∃ j ∈ L.G_good.erase i, JSet L k = {i, j} := by
      intro k hk
      have hcard2 : (JSet L k).card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
      have hki : i ∈ JSet L k := (Finset.mem_filter.mp hk).2
      have herase1 : ((JSet L k).erase i).card = 1 := by rw [Finset.card_erase_of_mem hki, hcard2]
      rcases Finset.card_eq_one.mp herase1 with ⟨j, hj⟩
      have hj_mem : j ∈ (JSet L k).erase i := by rw [hj]; exact Finset.mem_singleton_self j
      have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
      have hjJ : j ∈ JSet L k := (Finset.mem_erase.mp hj_mem).2
      have hjG : j ∈ L.G_good := (Finset.mem_filter.mp hjJ).1
      refine ⟨j, Finset.mem_erase.mpr ⟨hji, hjG⟩, ?_⟩
      ext q
      by_cases hqi : q = i
      · subst hqi; simp [hki]
      · simp only [Finset.mem_insert, Finset.mem_singleton, hqi, false_or]
        have : q ∈ (JSet L k).erase i ↔ q = j := by rw [hj]; simp
        simpa [Finset.mem_erase, hqi] using this
    let nbrs : Finset (Fin n) := (L.G_good.erase i).filter fun j => (edgesBetween i j).Nonempty
    have hsum_m : ∑ j ∈ nbrs, (edgesBetween i j).card = 5 := by
      have hbiU : nbrs.biUnion (edgesBetween i) = edgesOf i := by
        ext k; simp only [Finset.mem_biUnion, nbrs, edgesBetween, edgesOf, Finset.mem_filter]
        constructor
        · rintro ⟨j, _, hkU2, hEq⟩
          exact ⟨hkU2, by rw [hEq]; simp⟩
        · intro hk
          obtain ⟨j, hj, hEq⟩ := hex_other k (Finset.mem_filter.mpr hk)
          exact ⟨j, ⟨hj, ⟨k, Finset.mem_filter.mpr ⟨hk.1, hEq⟩⟩⟩, hk.1, hEq⟩
      have hdisj : Set.PairwiseDisjoint (nbrs : Set (Fin n)) (edgesBetween i) := by
        intro j₁ _ j₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]; intro k h1 h2
        have hEq1 := (Finset.mem_filter.mp h1).2
        have hEq2 := (Finset.mem_filter.mp h2).2
        have hmem : j₁ ∈ ({i, j₂} : Finset (Fin n)) := by rw [← hEq2, hEq1]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact (Finset.mem_erase.mp (Finset.mem_filter.mp ‹j₁ ∈ nbrs›).1).1 rfl
        · exact hne rfl
      rw [← Finset.card_biUnion hdisj, hbiU]
      exact hdeg5
    -- If `nbrs.card = 1`, we have our unique neighbor `j`!
    by_cases h1 : nbrs.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨j, hj⟩
      have hj_mem : j ∈ nbrs := by rw [hj]; simp
      have hj_er := (Finset.mem_filter.mp hj_mem).1
      refine ⟨j, (Finset.mem_erase.mp hj_er).2, (Finset.mem_erase.mp hj_er).1, ?_⟩
      ext k
      constructor
      · intro hk
        obtain ⟨j', hj', hEq⟩ := hex_other k hk
        have hj'_nbr : j' ∈ nbrs := Finset.mem_filter.mpr ⟨hj', ⟨k, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, hEq⟩⟩⟩
        rw [hj, Finset.mem_singleton] at hj'_nbr; subst hj'_nbr
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, hEq⟩
      · intro hk
        have hmem := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨hmem.1, by rw [hmem.2]; simp⟩
    · -- Otherwise `nbrs.card ≥ 2`: derive a contradiction!
      exfalso
      have hnbrs_pos : 0 < nbrs.card := by
        by_contra h0; have : nbrs = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [this] at hsum_m
      have hnbrs_ge2 : 2 ≤ nbrs.card := by omega
      -- Adversarial target lemma on one neighbor `j ∈ nbrs`:
      -- `∃ T_j, (2/5) * m_j ≤ #{k ∈ edgesBetween i j | ¬ allowedFull L k j (some T_j)}`!
      have hadv : ∀ j ∈ nbrs,
          ∃ Tj : BTriple,
            (2 / 5 : ℝ) * ((edgesBetween i j).card : ℝ) ≤
              ((edgesBetween i j).filter fun k => ¬ allowedFull L k j (some Tj)).card := by
        intro j hj
        have hforb_exp : (2 / 5 : ℝ) * ((edgesBetween i j).card : ℝ) ≤
            wExp ({j} : Finset (Fin n)) (fun cfg =>
              ∑ k ∈ edgesBetween i j, if ¬ allowedFull L k j (some (cfg ⟨j, Finset.mem_singleton_self j⟩)) then (1 : ℝ) else 0) := by
          rw [wExp_sum]
          calc
            (2 / 5 : ℝ) * ((edgesBetween i j).card : ℝ)
                = ∑ _k ∈ edgesBetween i j, ((2 : ℝ) / 5) := by simp [mul_comm]
            _ ≤ ∑ k ∈ edgesBetween i j, wExp ({j} : Finset (Fin n)) (fun cfg =>
                  if ¬ allowedFull L k j (some (cfg ⟨j, Finset.mem_singleton_self j⟩)) then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hkj : j ∈ JSet L k := by rw [(Finset.mem_filter.mp hk).2]; simp
                have hprob := prob_allowed_le_three_fifths L k j hkj
                have hcomp :
                    wExp ({j} : Finset (Fin n)) (fun cfg =>
                      if ¬ allowedFull L k j (some (cfg ⟨j, Finset.mem_singleton_self j⟩)) then (1 : ℝ) else 0) =
                    1 - ∑ T : BTriple, (if allowedFull L k j (some T) then mu T else 0) := by
                  have h1 := wExp_prod_indicator ({j} : Finset (Fin n)) ({j} : Finset (Fin n))
                    Finset.Subset.rfl (fun r T => ¬ allowedFull L k r T)
                  have hEqL :
                      wExp ({j} : Finset (Fin n)) (fun cfg =>
                        if ¬ allowedFull L k j (some (cfg ⟨j, Finset.mem_singleton_self j⟩)) then (1 : ℝ) else 0) =
                      wExp ({j} : Finset (Fin n)) (fun cfg =>
                        if ∀ r : ({j} : Finset (Fin n)), r.1 ∈ ({j} : Finset (Fin n)) → ¬ allowedFull L k r.1 (some (cfg r)) then (1 : ℝ) else 0) := by
                    unfold wExp; refine Finset.sum_congr rfl fun cfg _ => ?_
                    dsimp only
                    congr 1; congr 1; apply propext
                    constructor
                    · intro h r _; have hrj : r = ⟨j, Finset.mem_singleton_self j⟩ := by
                        apply Subtype.ext; exact Finset.mem_singleton.mp r.2
                      rw [hrj]; exact h
                    · intro h; exact h ⟨j, Finset.mem_singleton_self j⟩ (Finset.mem_singleton_self j)
                  rw [hEqL, h1, Finset.prod_singleton]
                  have hsum_split := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset BTriple)
                    (fun T => allowedFull L k j (some T)) mu
                  have hsm : ∑ T : BTriple, mu T = 1 := by convert sum_mu
                  rw [hsm] at hsum_split
                  simp only [Finset.sum_filter] at hsum_split
                  linarith
                rw [hcomp]; linarith
        obtain ⟨cfg, hcfg⟩ := exists_ge_of_wExp_ge ({j} : Finset (Fin n)) hforb_exp
        refine ⟨cfg ⟨j, Finset.mem_singleton_self j⟩, ?_⟩
        have hRHS : (∑ k ∈ edgesBetween i j,
            if ¬ allowedFull L k j (some (cfg ⟨j, Finset.mem_singleton_self j⟩)) then (1 : ℝ) else 0) =
            ((edgesBetween i j).filter fun k => ¬ allowedFull L k j (some (cfg ⟨j, Finset.mem_singleton_self j⟩))).card := by
          rw [Finset.card_filter]; simp
        exact hRHS ▸ hcfg
      let advT : Fin n → BTriple := fun j =>
        if h : j ∈ nbrs then Classical.choose (hadv j h) else T0
      have hadvT : ∀ j ∈ nbrs,
          (2 / 5 : ℝ) * ((edgesBetween i j).card : ℝ) ≤
            ((edgesBetween i j).filter fun k => ¬ allowedFull L k j (some (advT j))).card := by
        intro j hj
        simp only [advT, hj, ↓reduceDIte]
        exact Classical.choose_spec (hadv j hj)
      have hkill_ge1 : ∀ j ∈ nbrs,
          1 ≤ ((edgesBetween i j).filter fun k => ¬ allowedFull L k j (some (advT j))).card := by
        intro j hj
        have hne : (edgesBetween i j).Nonempty := (Finset.mem_filter.mp hj).2
        have hpos : (1 : ℝ) ≤ ((edgesBetween i j).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hne
        have h25 := hadvT j hj
        by_contra hlt1
        have h0 : ((edgesBetween i j).filter fun k => ¬ allowedFull L k j (some (advT j))).card = 0 := by omega
        rw [h0] at h25; simp at h25; linarith
      have hkill_ge2 : ∀ j ∈ nbrs, 3 ≤ (edgesBetween i j).card →
          2 ≤ ((edgesBetween i j).filter fun k => ¬ allowedFull L k j (some (advT j))).card := by
        intro j hj hm3
        have hm3' : (3 : ℝ) ≤ ((edgesBetween i j).card : ℝ) := by exact_mod_cast hm3
        have h25 := hadvT j hj
        by_contra hlt2
        have hle1 : (((edgesBetween i j).filter fun k => ¬ allowedFull L k j (some (advT j))).card : ℝ) ≤ 1 := by
          exact_mod_cast (show ((edgesBetween i j).filter fun k => ¬ allowedFull L k j (some (advT j))).card ≤ 1 by omega)
        linarith
      -- Find `S ⊆ nbrs` with `S.card ≤ 3` whose adversarial targets forbid ≥ 3 edges of `edgesOf i`!
      have hex_S : ∃ S : Finset (Fin n), S ⊆ nbrs ∧ S.card ≤ 3 ∧
          3 ≤ ∑ j ∈ S, ((edgesBetween i j).filter fun k => ¬ allowedFull L k j (some (advT j))).card := by
        by_cases hheavy : ∃ j₁ ∈ nbrs, 3 ≤ (edgesBetween i j₁).card
        · rcases hheavy with ⟨j₁, hj₁, hm₁⟩
          have herase_ne : (nbrs.erase j₁).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hj₁]; omega
          rcases herase_ne with ⟨j₂, hj₂er⟩
          have hj₂1 : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂er).1
          have hj₂ : j₂ ∈ nbrs := (Finset.mem_erase.mp hj₂er).2
          refine ⟨{j₁, j₂}, ?_, ?_, ?_⟩
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hj₁; exact hj₂
          · rw [Finset.card_pair hj₂1.symm]; omega
          · rw [Finset.sum_pair hj₂1.symm]
            have h1 := hkill_ge2 j₁ hj₁ hm₁
            have h2 := hkill_ge1 j₂ hj₂
            omega
        · push Not at hheavy
          have hcard3 : 3 ≤ nbrs.card := by
            by_contra hlt3
            have hle4 : ∑ j ∈ nbrs, (edgesBetween i j).card ≤ 2 * nbrs.card := by
              calc
                ∑ j ∈ nbrs, (edgesBetween i j).card ≤ ∑ _j ∈ nbrs, 2 :=
                  Finset.sum_le_sum fun j hj => Nat.le_of_lt_succ (hheavy j hj)
                _ = 2 * nbrs.card := by simp [mul_comm]
            omega
          obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard3
          refine ⟨S, hSsub, by omega, ?_⟩
          calc
            3 = ∑ _j ∈ S, 1 := by simp [hScard]
            _ ≤ ∑ j ∈ S, ((edgesBetween i j).filter fun k => ¬ allowedFull L k j (some (advT j))).card :=
              Finset.sum_le_sum fun j hj => hkill_ge1 j (hSsub hj)
      rcases hex_S with ⟨S, hSsub, hScard3, hkill3⟩
      have hSsub_G : S ⊆ L.G_good.erase i := fun j hj => (Finset.mem_filter.mp (hSsub hj)).1
      -- Sample remaining good blocks `R := (L.G_good.erase i) \ S` under `μ`!
      let R := (L.G_good.erase i) \ S
      have hRsub : R ⊆ L.G_good := fun q hq => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).2
      let U3i := U3.filter fun k => i ∈ JSet L k
      -- Expected surviving `U3i` generators on `R` is `< 1`!
      have hexp_lt1 :
          wExp R (fun cfg => ((U3i.filter fun k => ∀ r : R, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r)).card : ℝ)) < 1 := by
        have hrew : (fun cfg : R → BTriple =>
            ((U3i.filter fun k => ∀ r : R, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r)).card : ℝ)) =
            (fun cfg => ∑ k ∈ U3i, if ∀ r : R, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r) then (1 : ℝ) else 0) := by
          ext cfg; simp [Finset.sum_boole]
        rw [hrew, wExp_sum]
        have hle : ∑ k ∈ U3i, wExp R (fun cfg => if ∀ r : R, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r) then (1 : ℝ) else 0) ≤
            (125 : ℝ) / 27 * E3 i := by
          unfold E3; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          have hkU3 : k ∈ U3 := (Finset.mem_filter.mp hk).1
          have hki : i ∈ JSet L k := (Finset.mem_filter.mp hk).2
          have hd3 : 3 ≤ (JSet L k).card := (Finset.mem_filter.mp hkU3).2
          have hcard_inter : (JSet L k).card - 4 ≤ (JSet L k ∩ R).card := by
            have hEq : JSet L k ∩ R = (JSet L k).erase i \ S := by
              ext q; simp only [R, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · rintro ⟨hqJ, ⟨hqi, _⟩, hqS⟩; exact ⟨⟨hqi, hqJ⟩, hqS⟩
              · rintro ⟨⟨hqi, hqJ⟩, hqS⟩; exact ⟨hqJ, ⟨hqi, (Finset.mem_filter.mp hqJ).1⟩, hqS⟩
            rw [hEq, Finset.card_sdiff]
            have h1 : (S ∩ (JSet L k).erase i).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
            have h2 : ((JSet L k).erase i).card = (JSet L k).card - 1 := Finset.card_erase_of_mem hki
            omega
          have hpow_mono : ((3 : ℝ) / 5) ^ ((JSet L k ∩ R).card) ≤ ((3 : ℝ) / 5) ^ ((JSet L k).card - 4) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard_inter
          exact le_trans (hwExp_surv_le R hRsub k) (le_trans hpow_mono (pow_three_fifths_shift _ hd3))
        linarith
      obtain ⟨cfg, hcfg0⟩ := exists_zero_of_wExp_lt_one R
        (fun cfg => (U3i.filter fun k => ∀ r : R, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r)).card)
        hexp_lt1
      -- Combine adversarial targets on `S` with `cfg` on `R` and `T0` outside `L.G_good`!
      let tgt : Fin n → Target := fun q =>
        if hS : q ∈ S then some (advT q)
        else if hR : q ∈ R then some (cfg ⟨q, hR⟩)
        else some T0
      have hbad : ∀ q, q ∉ L.G_good → tgt q = some T0 := by
        intro q hq
        have hnotS : q ∉ S := fun h => hq (Finset.mem_erase.mp (hSsub_G h)).2
        have hnotR : q ∉ R := fun h => hq (hRsub h)
        simp [tgt, hnotS, hnotR]
      -- Apply Lemma 4 on block `i`: ≥ 3 generators survive!
      have h4 := lemma4_rmin3 L i hiG tgt hbad
      let Surv := U0.filter fun k => i ∈ JSet L k ∧ ∀ q ∈ L.G_good, q ≠ i → allowedFull L k q (tgt q)
      -- Every `k ∈ Surv` must lie in `edgesOf i` (since `u1Of i = 0` and `cfg` killed all of `U3i`)
      -- AND must NOT lie in the `≥ 3` killed edges on `S`!
      let Killed : Finset (Fin r) := S.biUnion fun j =>
        (edgesBetween i j).filter fun k => ¬ allowedFull L k j (some (advT j))
      have hKilled_sub : Killed ⊆ edgesOf i := by
        intro k hk
        rcases Finset.mem_biUnion.mp hk with ⟨j, _, hkj⟩
        have hmem := Finset.mem_filter.mp (Finset.mem_filter.mp hkj).1
        exact Finset.mem_filter.mpr ⟨hmem.1, by rw [hmem.2]; simp⟩
      have hKilled_card : 3 ≤ Killed.card := by
        have hdisj : Set.PairwiseDisjoint (S : Set (Fin n))
            (fun j => (edgesBetween i j).filter fun k => ¬ allowedFull L k j (some (advT j))) := by
          intro j₁ hj₁ j₂ hj₂ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]; intro k h1 h2
          have hEq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have hEq2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          have hmem : j₁ ∈ ({i, j₂} : Finset (Fin n)) := by rw [← hEq2, hEq1]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact (Finset.mem_erase.mp (hSsub_G hj₁)).1 rfl
          · exact hne rfl
        rw [Finset.card_biUnion hdisj]
        exact hkill3
      have hSurv_sub : Surv ⊆ edgesOf i \ Killed := by
        intro k hk
        have hmem := Finset.mem_filter.mp hk
        have hkU0 : k ∈ U0 := hmem.1
        have hki : i ∈ JSet L k := hmem.2.1
        have hall : ∀ q ∈ L.G_good, q ≠ i → allowedFull L k q (tgt q) := hmem.2.2
        -- Rule out `d = 1` and `d ≥ 3`
        have hd1 : (JSet L k).card ≠ 1 := by
          intro h1
          have hk1 : k ∈ U1.filter fun k => i ∈ JSet L k :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkU0, h1⟩, hki⟩
          have hpos : 0 < u1Of i := Finset.card_pos.mpr ⟨k, hk1⟩
          omega
        have hd3 : ¬ (3 ≤ (JSet L k).card) := by
          intro h3
          have hk3 : k ∈ U3i.filter fun k => ∀ r : R, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkU0, h3⟩, hki⟩, fun r _ => ?_⟩
            have hrG : r.1 ∈ L.G_good := hRsub r.2
            have hri : r.1 ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp r.2).1).1
            have hrnotS : r.1 ∉ S := (Finset.mem_sdiff.mp r.2).2
            simpa [tgt, hrnotS, r.2] using hall r.1 hrG hri
          have hpos := Finset.card_pos.mpr ⟨k, hk3⟩
          omega
        have hd2 : (JSet L k).card = 2 := by have := hd_ge1 k hkU0; omega
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkU0, hd2⟩, hki⟩, ?_⟩
        intro hkKill
        rcases Finset.mem_biUnion.mp hkKill with ⟨j, hjS, hkj⟩
        have hnotall : ¬ allowedFull L k j (some (advT j)) := (Finset.mem_filter.mp hkj).2
        have hjG : j ∈ L.G_good := (Finset.mem_erase.mp (hSsub_G hjS)).2
        have hji : j ≠ i := (Finset.mem_erase.mp (hSsub_G hjS)).1
        exact hnotall (by simpa [tgt, hjS] using hall j hjG hji)
      have hcard_diff : (edgesOf i \ Killed).card ≤ 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKilled_sub]
        change deg2 i - Killed.card ≤ 2; omega
      have hle := Finset.card_le_card hSurv_sub
      change 3 ≤ Surv.card at h4
      omega
  -- Step 4: Case B — No two clean degree-5 blocks can share all 5 edges!
  have hcaseB : ∀ i ∈ Clean, ∀ j ∈ Clean, i ≠ j → deg2 i = 5 → deg2 j = 5 →
      edgesOf i ≠ edgesBetween i j := by
    intro i hi j hj hij hdi5 hdj5 hEqij
    have hiG : i ∈ L.G_good := (Finset.mem_filter.mp hi).1
    have hjG : j ∈ L.G_good := (Finset.mem_filter.mp hj).1
    have hu1i : u1Of i = 0 := (Finset.mem_filter.mp hi).2.1
    have hu1j : u1Of j = 0 := (Finset.mem_filter.mp hj).2.1
    have hE3i : E3 i < 1 / 5 := (Finset.mem_filter.mp hi).2.2
    have hE3j : E3 j < 1 / 5 := (Finset.mem_filter.mp hj).2.2
    -- Note `edgesBetween i j = edgesBetween j i`, and since `deg2 j = 5 = (edgesBetween i j).card`,
    -- `edgesOf j = edgesBetween i j` too!
    have hsub_j : edgesBetween i j ⊆ edgesOf j := by
      intro k hk
      have hmem := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hmem.1, by rw [hmem.2]; simp⟩
    have hcard_ij : (edgesBetween i j).card = 5 := by rw [← hEqij]; exact hdi5
    have hEq_j : edgesOf j = edgesBetween i j :=
      (Finset.eq_of_subset_of_card_le hsub_j (by change deg2 j ≤ (edgesBetween i j).card; omega)).symm
    -- Sample `R := (L.G_good.erase i).erase j` under `μ` to kill all `U3` generators touching `{i, j}`!
    let R := (L.G_good.erase i).erase j
    have hRsub : R ⊆ L.G_good := fun q hq => (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2
    let U3ij := U3.filter fun k => i ∈ JSet L k ∨ j ∈ JSet L k
    have hexp_lt1 :
        wExp R (fun cfg => ((U3ij.filter fun k => ∀ r : R, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r)).card : ℝ)) < 1 := by
      have hrew : (fun cfg : R → BTriple =>
          ((U3ij.filter fun k => ∀ r : R, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r)).card : ℝ)) =
          (fun cfg => ∑ k ∈ U3ij, if ∀ r : R, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r) then (1 : ℝ) else 0) := by
        ext cfg; simp [Finset.sum_boole]
      rw [hrew, wExp_sum]
      have hle : ∑ k ∈ U3ij, wExp R (fun cfg => if ∀ r : R, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r) then (1 : ℝ) else 0) ≤
          E3 i + E3 j := by
        have hsum_ij : E3 i + E3 j =
            ∑ k ∈ U3ij, ((if i ∈ JSet L k then (1 : ℝ) else 0) + (if j ∈ JSet L k then 1 else 0)) *
              ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) := by
          unfold E3
          have hi_eq : ∑ k ∈ U3.filter (fun k => i ∈ JSet L k), ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) =
              ∑ k ∈ U3ij, (if i ∈ JSet L k then (1 : ℝ) else 0) * ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) := by
            simp_rw [ite_mul, one_mul, zero_mul]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext k; simp [U3ij]; tauto) (fun _ _ => rfl)
          have hj_eq : ∑ k ∈ U3.filter (fun k => j ∈ JSet L k), ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) =
              ∑ k ∈ U3ij, (if j ∈ JSet L k then (1 : ℝ) else 0) * ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) := by
            simp_rw [ite_mul, one_mul, zero_mul]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext k; simp [U3ij]; tauto) (fun _ _ => rfl)
          rw [hi_eq, hj_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum_ij]
        refine Finset.sum_le_sum fun k hk => ?_
        have hd3 : 3 ≤ (JSet L k).card := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
        have hmem_ij : i ∈ JSet L k ∨ j ∈ JSet L k := (Finset.mem_filter.mp hk).2
        have hsurv := hwExp_surv_le R hRsub k
        by_cases hki : i ∈ JSet L k
        · by_cases hkj : j ∈ JSet L k
          · -- Touches BOTH `i` and `j`: `|J_k ∩ R| = |J_k| - 2`, and `(3/5)^(d-2) = (5/3)*(3/5)^(d-1) ≤ 2*(3/5)^(d-1)`!
            have hcard_inter : (JSet L k ∩ R).card = (JSet L k).card - 2 := by
              have hEq : JSet L k ∩ R = ((JSet L k).erase i).erase j := by
                ext q; simp only [R, Finset.mem_inter, Finset.mem_erase]
                constructor
                · rintro ⟨hqJ, hqj, hqi, _⟩; exact ⟨hqj, hqi, hqJ⟩
                · rintro ⟨hqj, hqi, hqJ⟩; exact ⟨hqJ, hqj, hqi, (Finset.mem_filter.mp hqJ).1⟩
              rw [hEq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hkj⟩),
                Finset.card_erase_of_mem hki]
              omega
            rw [hcard_inter] at hsurv
            simp only [hki, hkj, ↓reduceIte]
            have hpow : ((3 : ℝ) / 5) ^ ((JSet L k).card - 2) ≤ (1 + 1) * ((3 : ℝ) / 5) ^ ((JSet L k).card - 1) := by
              have hsub : (JSet L k).card - 1 = ((JSet L k).card - 2) + 1 := by omega
              rw [hsub, pow_succ]
              have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 5) ^ ((JSet L k).card - 2) := by positivity
              linarith
            exact le_trans hsurv hpow
          · -- Touches `i` only: `|J_k ∩ R| = |J_k| - 1`!
            have hcard_inter : (JSet L k ∩ R).card = (JSet L k).card - 1 := by
              have hEq : JSet L k ∩ R = (JSet L k).erase i := by
                ext q; simp only [R, Finset.mem_inter, Finset.mem_erase]
                constructor
                · rintro ⟨hqJ, _, hqi, _⟩; exact ⟨hqi, hqJ⟩
                · rintro ⟨hqi, hqJ⟩
                  refine ⟨hqJ, fun hqj => hkj (hqj ▸ hqJ), hqi, (Finset.mem_filter.mp hqJ).1⟩
              rw [hEq, Finset.card_erase_of_mem hki]
            rw [hcard_inter] at hsurv
            simp only [hki, hkj, ↓reduceIte, add_zero, one_mul]
            exact hsurv
        · have hkj : j ∈ JSet L k := hmem_ij.resolve_left hki
          have hcard_inter : (JSet L k ∩ R).card = (JSet L k).card - 1 := by
            have hEq : JSet L k ∩ R = (JSet L k).erase j := by
              ext q; simp only [R, Finset.mem_inter, Finset.mem_erase]
              constructor
              · rintro ⟨hqJ, hqj, _, _⟩; exact ⟨hqj, hqJ⟩
              · rintro ⟨hqj, hqJ⟩
                refine ⟨hqJ, hqj, fun hqi => hki (hqi ▸ hqJ), (Finset.mem_filter.mp hqJ).1⟩
            rw [hEq, Finset.card_erase_of_mem hkj]
          rw [hcard_inter] at hsurv
          simp only [hki, hkj, ↓reduceIte, zero_add, one_mul]
          exact hsurv
      linarith
    obtain ⟨cfg, hcfg0⟩ := exists_zero_of_wExp_lt_one R
      (fun cfg => (U3ij.filter fun k => ∀ r : R, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r)).card)
      hexp_lt1
    let tgt : Fin n → Target := fun q => if hR : q ∈ R then some (cfg ⟨q, hR⟩) else some T0
    have hbad : ∀ q, q ∉ L.G_good → tgt q = some T0 := by
      intro q hq; have hnot : q ∉ R := fun h => hq (hRsub h); simp [tgt, hnot]
    -- Every surviving `k ∈ Sij` must be in `edgesBetween i j` (hence has `i ∈ J_k ∧ j ∈ J_k`, and `|Sij| ≤ 5`)!
    have hsurv_in : ∀ k ∈ U0, (i ∈ JSet L k ∨ j ∈ JSet L k) →
        (∀ q ∈ L.G_good, q ≠ i → q ≠ j → allowedFull L k q (tgt q)) →
        k ∈ edgesBetween i j := by
      intro k hkU0 hmem_ij hall
      have hd1 : (JSet L k).card ≠ 1 := by
        intro h1
        rcases hmem_ij with hki | hkj
        · have hpos : 0 < u1Of i := Finset.card_pos.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkU0, h1⟩, hki⟩⟩
          omega
        · have hpos : 0 < u1Of j := Finset.card_pos.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkU0, h1⟩, hkj⟩⟩
          omega
      have hd3 : ¬ (3 ≤ (JSet L k).card) := by
        intro h3
        have hk3 : k ∈ U3ij.filter fun k => ∀ r : R, r.1 ∈ JSet L k → allowedFull L k r.1 (cfg r) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkU0, h3⟩, hmem_ij⟩, fun r _ => ?_⟩
          have hrG := hRsub r.2
          have hrj : r.1 ≠ j := (Finset.mem_erase.mp r.2).1
          have hri : r.1 ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
          simpa [tgt, r.2] using hall r.1 hrG hri hrj
        have hpos := Finset.card_pos.mpr ⟨k, hk3⟩
        omega
      have hd2 : (JSet L k).card = 2 := by have := hd_ge1 k hkU0; omega
      rcases hmem_ij with hki | hkj
      · rw [← hEqij]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkU0, hd2⟩, hki⟩
      · rw [← hEq_j]; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkU0, hd2⟩, hkj⟩
    have hboth : ∀ k ∈ U0, (i ∈ JSet L k ∨ j ∈ JSet L k) →
        (∀ q ∈ L.G_good, q ≠ i → q ≠ j → allowedFull L k q (tgt q)) →
        i ∈ JSet L k ∧ j ∈ JSet L k := by
      intro k hkU0 hmem_ij hall
      have hmem := Finset.mem_filter.mp (hsurv_in k hkU0 hmem_ij hall)
      rw [hmem.2]; simp
    have h6 := lemma5_two_block_rigidity L i j hiG hjG hij tgt hbad hboth
    change 6 ≤ (U0.filter fun k => (i ∈ JSet L k ∨ j ∈ JSet L k) ∧
        ∀ q ∈ L.G_good, q ≠ i → q ≠ j → allowedFull L k q (tgt q)).card at h6
    have hsub5 : (U0.filter fun k => (i ∈ JSet L k ∨ j ∈ JSet L k) ∧
        ∀ q ∈ L.G_good, q ≠ i → q ≠ j → allowedFull L k q (tgt q)) ⊆ edgesBetween i j := by
      intro k hk; have hmem := Finset.mem_filter.mp hk
      exact hsurv_in k hmem.1 hmem.2.1 hmem.2.2
    have hle5 := Finset.card_le_card hsub5
    omega
  -- Step 5: Four-class counting contradiction!
  let CleanHigh : Finset (Fin n) := Clean.filter fun i => 6 ≤ deg2 i
  let Clean5 : Finset (Fin n) := Clean.filter fun i => deg2 i = 5
  -- For each `i ∈ Clean5`, pick its unique neighbor `uniqNbr i`!
  let uniqNbr : Fin n → Fin n := fun i =>
    if h : i ∈ Clean5 then
      Classical.choose (hcaseA i (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
    else i
  have huniqNbr_spec : ∀ i ∈ Clean5,
      uniqNbr i ∈ L.G_good ∧ uniqNbr i ≠ i ∧ edgesOf i = edgesBetween i (uniqNbr i) := by
    intro i hi
    simp only [uniqNbr, hi, ↓reduceDIte]
    exact Classical.choose_spec (hcaseA i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  -- Every `i ∈ Clean5` has `uniqNbr i ∈ CleanHigh ∪ Dirty` (cannot be in `Clean5` by Case B!)
  have huniqNbr_class : ∀ i ∈ Clean5, uniqNbr i ∈ CleanHigh ∨ uniqNbr i ∈ Dirty := by
    intro i hi
    have hsp := huniqNbr_spec i hi
    by_cases hC : uniqNbr i ∈ Clean
    · left
      refine Finset.mem_filter.mpr ⟨hC, ?_⟩
      have hge5 := hclean_deg_ge5 (uniqNbr i) hC
      by_contra hlt6
      have h5 : deg2 (uniqNbr i) = 5 := by omega
      exact hcaseB i (Finset.mem_filter.mp hi).1 (uniqNbr i) hC hsp.2.1.symm
        (Finset.mem_filter.mp hi).2 h5 hsp.2.2
    · right
      exact Finset.mem_sdiff.mpr ⟨hsp.1, hC⟩
  -- For any `j ∈ L.G_good`, the fiber `P_j = { i ∈ Clean5 | uniqNbr i = j }` has `5 * P_j.card ≤ deg2 j`!
  have hfiber_le : ∀ j ∈ L.G_good,
      5 * (Clean5.filter fun i => uniqNbr i = j).card ≤ deg2 j := by
    intro j _
    let Pj := Clean5.filter fun i => uniqNbr i = j
    have hdisj : Set.PairwiseDisjoint (Pj : Set (Fin n)) edgesOf := by
      intro i₁ hi₁ i₂ hi₂ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have h1 := (huniqNbr_spec i₁ (Finset.mem_filter.mp hi₁).1)
      have h2 := (huniqNbr_spec i₂ (Finset.mem_filter.mp hi₂).1)
      have hj1 : uniqNbr i₁ = j := (Finset.mem_filter.mp hi₁).2
      have hj2 : uniqNbr i₂ = j := (Finset.mem_filter.mp hi₂).2
      rw [h1.2.2, hj1] at hk1
      rw [h2.2.2, hj2] at hk2
      have hEq1 := (Finset.mem_filter.mp hk1).2
      have hEq2 := (Finset.mem_filter.mp hk2).2
      have hmem : i₁ ∈ ({i₂, j} : Finset (Fin n)) := by rw [← hEq2, hEq1]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hne rfl
      · exact h1.2.1 hj1
    have hsub_j : Pj.biUnion edgesOf ⊆ edgesOf j := by
      intro k hk
      rcases Finset.mem_biUnion.mp hk with ⟨i, hi, hki⟩
      have hsp := huniqNbr_spec i (Finset.mem_filter.mp hi).1
      have hj : uniqNbr i = j := (Finset.mem_filter.mp hi).2
      rw [hsp.2.2, hj] at hki
      have hmem := Finset.mem_filter.mp hki
      exact Finset.mem_filter.mpr ⟨hmem.1, by rw [hmem.2]; simp⟩
    have hcard_u : (Pj.biUnion edgesOf).card = 5 * Pj.card := by
      rw [Finset.card_biUnion hdisj]
      calc
        ∑ i ∈ Pj, (edgesOf i).card = ∑ _i ∈ Pj, 5 :=
          Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        _ = 5 * Pj.card := by simp [mul_comm]
    have hle := Finset.card_le_card hsub_j
    rw [hcard_u] at hle
    exact hle
  -- Bound `Clean5.card ≤ ∑ j ∈ CleanHigh, (deg2 j - 5) + ∑ j ∈ Dirty, deg2 j`
  let Clean5High := Clean5.filter fun i => uniqNbr i ∈ CleanHigh
  let Clean5Dirty := Clean5.filter fun i => uniqNbr i ∈ Dirty
  have hC5_le : Clean5.card ≤ Clean5High.card + Clean5Dirty.card := by
    have hsub : Clean5 ⊆ Clean5High ∪ Clean5Dirty := by
      intro i hi
      rcases huniqNbr_class i hi with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h2⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hC5H_bound : (Clean5High.card : ℝ) ≤ ∑ j ∈ CleanHigh, ((deg2 j : ℝ) - 5) := by
    have hnat : Clean5High.card ≤ ∑ j ∈ CleanHigh, (deg2 j - 5) := by
      have hfib : Clean5High.card = ∑ j ∈ CleanHigh, (Clean5.filter fun i => uniqNbr i = j).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp only [Clean5High, Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨hi, hj⟩; exact ⟨uniqNbr i, hj, hi, rfl⟩
          · rintro ⟨j, hj, hi, hEq⟩; exact ⟨hi, hEq ▸ hj⟩
        · intro j₁ _ j₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]
          intro i h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfib]
      refine Finset.sum_le_sum fun j hj => ?_
      have h6 : 6 ≤ deg2 j := (Finset.mem_filter.mp hj).2
      have hf := hfiber_le j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      omega
    have hcast : ((∑ j ∈ CleanHigh, (deg2 j - 5) : ℕ) : ℝ) = ∑ j ∈ CleanHigh, ((deg2 j : ℝ) - 5) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h6 : 6 ≤ deg2 j := (Finset.mem_filter.mp hj).2
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [← hcast]; exact_mod_cast hnat
  have hC5D_bound : (Clean5Dirty.card : ℝ) ≤ ∑ j ∈ Dirty, (deg2 j : ℝ) := by
    have hnat : Clean5Dirty.card ≤ ∑ j ∈ Dirty, deg2 j := by
      have hfib : Clean5Dirty.card = ∑ j ∈ Dirty, (Clean5.filter fun i => uniqNbr i = j).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp only [Clean5Dirty, Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · rintro ⟨hi, hj⟩; exact ⟨uniqNbr i, hj, hi, rfl⟩
          · rintro ⟨j, hj, hi, hEq⟩; exact ⟨hi, hEq ▸ hj⟩
        · intro j₁ _ j₂ _ hne; show Disjoint _ _; rw [Finset.disjoint_left]
          intro i h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hfib]
      refine Finset.sum_le_sum fun j hj => ?_
      have hf := hfiber_le j (Finset.mem_sdiff.mp hj).1
      omega
    exact_mod_cast hnat
  have hCH_bound : (CleanHigh.card : ℝ) ≤ ∑ j ∈ CleanHigh, ((deg2 j : ℝ) - 5) := by
    calc
      (CleanHigh.card : ℝ) = ∑ _j ∈ CleanHigh, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ CleanHigh, ((deg2 j : ℝ) - 5) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h6 : (6 : ℝ) ≤ (deg2 j : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hj).2
        linarith
  have hCH_sub_Clean : ∑ j ∈ CleanHigh, ((deg2 j : ℝ) - 5) ≤ ∑ i ∈ Clean, ((deg2 i : ℝ) - 5) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro i hi _
    have h5 : (5 : ℝ) ≤ (deg2 i : ℝ) := by exact_mod_cast hclean_deg_ge5 i hi
    linarith
  have hClean_part : Clean.card = CleanHigh.card + Clean5.card := by
    have hdisj : Disjoint CleanHigh Clean5 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i; simp only [CleanHigh, Clean5, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi; have := hclean_deg_ge5 i hi
      by_cases h6 : 6 ≤ deg2 i
      · exact Or.inl ⟨hi, h6⟩
      · exact Or.inr ⟨hi, by omega⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hng_bound : (ng : ℝ) ≤ (Dirty.card : ℝ) + 2 * Sex := by
    have h1 : (ng : ℝ) = (CleanHigh.card : ℝ) + (Clean5.card : ℝ) + (Dirty.card : ℝ) := by
      exact_mod_cast (show ng = CleanHigh.card + Clean5.card + Dirty.card by omega)
    have h2 : (Clean5.card : ℝ) ≤ (Clean5High.card : ℝ) + (Clean5Dirty.card : ℝ) := by
      exact_mod_cast hC5_le
    have hD_nn : (0 : ℝ) ≤ ∑ j ∈ Dirty, (deg2 j : ℝ) :=
      Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
    dsimp only [Sex]
    linarith
  -- Final contradiction: `ng ≤ Dirty + 2 * Sex < (54 + 544) * (1/600) * ng = (598/600) * ng < ng`!
  dsimp only [ε0] at hdirty_lt hSex_lt
  linarith

/-- **Main Lower Bound (Proposition 6 Finale):**
For every `n ≥ 1`, `rank_+(M_n) ≥ (320 + 5/2 + 1/600) * n`. -/
theorem lower_bound_Mn {n : ℕ} (hn : 1 ≤ n) {r : ℕ}
    (hfac : HasNonnegFactorization (MnMat n) r) :
    ((320 : ℝ) + 5 / 2 + 1 / 600) * (n : ℝ) ≤ (r : ℝ) := by
  by_cases hr : r ≤ HVal n
  · obtain ⟨L⟩ := extract_locked_factorization hn hr hfac
    have hu := prop6_unassigned_ge L
    have hcnt : (320 : ℝ) * (n : ℝ) + (L.a : ℝ) + (L.unassigned.card : ℝ) ≤ (r : ℝ) + (L.b : ℝ) := by
      exact_mod_cast L.hcount
    have hb : (10 : ℝ) * (L.b : ℝ) ≤ 7 * (L.a : ℝ) := by exact_mod_cast L.hb_le
    have hng_le : L.G_good.card ≤ n := by
      have := Finset.card_le_univ L.G_good; simpa using this
    have hgood : (10 : ℝ) * ((n : ℝ) - (L.G_good.card : ℝ)) ≤ (L.a : ℝ) := by
      have h1 : 10 * (n - L.G_good.card) ≤ L.a := L.hgood_ge
      have h2 : ((10 * (n - L.G_good.card) : ℕ) : ℝ) ≤ (L.a : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_sub hng_le] at h2
      simpa using h2
    have ha_nn : (0 : ℝ) ≤ (L.a : ℝ) := Nat.cast_nonneg _
    linarith
  · push Not at hr
    have hgt : (323 : ℝ) * (n : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith

end Liu2611

end
