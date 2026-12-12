module

public import Defs
public import PolytopeTransfer
public import CoarseGraph
public import BlockConstruction
public import StarLocking
public import LowerBound
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Liu2611

/-!
# Final Assembly: Settling Minhao Liu's Open Question (`arXiv:2611.33631`, Section 7.3)

For each `n ≥ 1`, we take the Cartesian product `Q_n = ∏_{i : Fin n} C(θ_i, Λ)` of `n`
coordinate-facet block polytopes from `BlockConstruction.lean`, apply Weyl's H-description
splitting (`exists_omitted_facets_of_coord_facets`) on each block to obtain `k_n ≤ 2^3210 * n`
omitted facets, and form the `k_n`-fold iterated facet wedge `R_n = wedgeSet Q_n σ_n`.

Combining:
- Proposition 3 (`prop3_single_upper` + `xc_wedge_le`):
  `xc(R_n) ≤ 323 * n + 2 * k_n ≤ (323 + 2^3211) * n`,
- Proposition 3 (`prop3_square_upper` + `xc_wedge_sq_le`):
  `xc(R_n × R_n) ≤ 645 * n + 4 * k_n`,
- Wedge transfer + Proposition 6 (`nonnegRank_add_two_mul_le_of_hasExtendedFormulation_wedge`
  + `lower_bound_Mn`):
  `(320 + 5/2 + 1/600) * n + 2 * k_n ≤ xc(R_n)`,

yields `xc(R_n) ≥ 322 * n → ∞`, `δ(R_n, R_n) ≥ (1 / 300) * n`, and
`δ(R_n, R_n) / (2 * xc(R_n)) ≥ 1 / (600 * (323 + 2^3211)) > 0`.
-/

/-- Helper: any point in `convexHull ℝ (Set.range f)` for a finite domain `α` can be written
as a convex combination `∑ a : α, w a • f a` with `w ≥ 0` and `∑ w = 1`. -/
private lemma mem_convexHull_range_exists_weights {α E : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup E] [Module ℝ E] {f : α → E} {y : E}
    (hy : y ∈ convexHull ℝ (Set.range f)) :
    ∃ w : α → ℝ, (∀ a, 0 ≤ w a) ∧ (∑ a : α, w a = 1) ∧ (∑ a : α, w a • f a = y) := by
  classical
  rw [convexHull_eq] at hy
  rcases hy with ⟨ι, t, αw, z, hα0, hα1, hz, rfl⟩
  have hne : t.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hα1
  rcases hne with ⟨u0, hu0⟩
  have hpick : ∀ u ∈ t, ∃ a : α, f a = z u := fun u hu => hz u hu
  let aOf : ι → α := fun u =>
    if h : u ∈ t then Classical.choose (hpick u h) else Classical.choose (hpick u0 hu0)
  have haOf_eq : ∀ u ∈ t, f (aOf u) = z u := by
    intro u hu
    simp only [aOf, hu, ↓reduceDIte]
    exact Classical.choose_spec (hpick u hu)
  let w : α → ℝ := fun a => ∑ u ∈ t, if aOf u = a then αw u else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro a
    exact Finset.sum_nonneg fun u hu => by split_ifs; exact hα0 u hu; exact le_rfl
  · calc
      ∑ a : α, w a = ∑ u ∈ t, ∑ a : α, (if aOf u = a then αw u else 0) := by
        dsimp only [w]; exact Finset.sum_comm
      _ = ∑ u ∈ t, αw u := by simp
      _ = 1 := hα1
  · calc
      ∑ a : α, w a • f a
          = ∑ a : α, ∑ u ∈ t, (if aOf u = a then αw u else 0) • f a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp only [w]; rw [Finset.sum_smul]
      _ = ∑ u ∈ t, ∑ a : α, (if aOf u = a then αw u else 0) • f a := Finset.sum_comm
      _ = ∑ u ∈ t, αw u • f (aOf u) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hite : ∀ a : α, (if aOf u = a then αw u else 0) • f a =
                if aOf u = a then αw u • f a else 0 := by
              intro a; split_ifs <;> simp
            simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ u ∈ t, αw u • z u := Finset.sum_congr rfl fun u hu => by rw [haOf_eq u hu]
      _ = t.centerMass αw z := by simp [Finset.centerMass, hα1]

/-- For every `n ≥ 1`, there exists a polytope `R ⊆ ℝ^d` satisfying:
- `322 * n ≤ xc R`,
- `xc R ≤ (323 + 2^3211) * n`,
- `(1 / 300) * n ≤ deficit R R`. -/
private lemma exists_Rn_of_pos (n : ℕ) (hn : 1 ≤ n) :
    ∃ (d : ℕ) (R : Set (Fin d → ℝ)),
      IsPolytope R ∧
      322 * n ≤ xc R ∧
      (xc R : ℝ) ≤ ((323 : ℝ) + (2 : ℝ) ^ (3211 : ℕ)) * (n : ℝ) ∧
      ((1 : ℝ) / 300) * (n : ℝ) ≤ deficit R R := by
  classical
  let m : ℕ := Fintype.card BlockRow
  let eR : BlockRow ≃ Fin m := Fintype.equivFin BlockRow
  let colVec : Fin n → BlockCol → (Fin m → ℝ) := fun i col F =>
    blockMat (thetaVal n i) (LambdaVal n) (eR.symm F) col
  let V : Fin n → Finset (Fin m → ℝ) := fun i => Finset.univ.image (colVec i)
  let x₀ : Fin n → (Fin m → ℝ) := fun i => colVec i (some T0, none)
  let starF : Star → (Fin m → ℝ) := fun st F => starVec st (eR.symm F)
  let L : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ (Set.range starF)
  -- Step 1: Apply Lemma 7 + Weyl's omitted-facet splitting on each block `i : Fin n`
  have hblock_omit : ∀ i : Fin n,
      ∃ (ki : ℕ) (ℓi : Fin ki → (Fin m → ℝ) →ₗ[ℝ] ℝ) (βi : Fin ki → ℝ),
        ki ≤ 2 ^ (V i).card ∧
        (∀ x : Fin m → ℝ, x ∈ convexHull ℝ (V i : Set (Fin m → ℝ)) ↔
          x - x₀ i ∈ L ∧ (∀ F : Fin m, 0 ≤ x F) ∧ (∀ j : Fin ki, 0 ≤ ℓi j (x - x₀ i) + βi j)) ∧
        (∀ j : Fin ki, ∃ v ∈ V i, 0 < ℓi j (v - x₀ i) + βi j) ∧
        (∀ F : Fin m, ∀ j : Fin ki, ∃ v ∈ V i, v F = 0 ∧ 0 < ℓi j (v - x₀ i) + βi j) := by
    intro i
    have h7 := lemma7_block_coord_facets (thetaVal_pos i) (thetaVal_lt_one i) (LambdaVal_pos hn)
    exact exists_omitted_facets_of_coord_facets h7.1 h7.2.1 h7.2.2.1 h7.2.2.2
  choose k_blk ℓ_blk β_blk hk_card hH_blk hpos_blk hcross_blk using hblock_omit
  have hk_le_pow : ∀ i : Fin n, k_blk i ≤ 2 ^ 3210 := by
    intro i
    have hVcard : (V i).card ≤ 3210 := by
      calc
        (V i).card ≤ (Finset.univ : Finset BlockCol).card := Finset.card_image_le
        _ = Fintype.card BlockCol := Finset.card_univ
        _ = 3210 := card_blockCol
    exact le_trans (hk_card i) (Nat.pow_le_pow_right (by norm_num) hVcard)
  -- Step 2: Assemble the product polytope `Q_n ⊆ ℝ^{n * m}` and its `k_n` omitted facets
  let eNM : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  let projBlock : Fin n → (Fin (n * m) → ℝ) →ₗ[ℝ] (Fin m → ℝ) := fun i =>
    { toFun := fun x F => x (eNM (i, F))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let verts_n : (Fin n → BlockCol) → (Fin (n * m) → ℝ) := fun cols idx =>
    let p := eNM.symm idx
    colVec p.1 (cols p.1) p.2
  have hproj_verts : ∀ (i : Fin n) (cols : Fin n → BlockCol),
      projBlock i (verts_n cols) = colVec i (cols i) := by
    intro i cols
    ext F
    simp [projBlock, verts_n]
  let Q_n : Set (Fin (n * m) → ℝ) :=
    { x | ∀ i : Fin n, projBlock i x ∈ convexHull ℝ (V i : Set (Fin m → ℝ)) }
  have hV_eq_range : ∀ i : Fin n, (V i : Set (Fin m → ℝ)) = Set.range (colVec i) := by
    intro i; ext v; simp [V]
  -- Show `Q_n = convexHull ℝ (Set.range verts_n)`
  have hQ_V : Q_n = convexHull ℝ (Set.range verts_n) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hw_ex : ∀ i : Fin n, ∃ w : BlockCol → ℝ,
          (∀ c, 0 ≤ w c) ∧ (∑ c : BlockCol, w c = 1) ∧
          (∑ c : BlockCol, w c • colVec i c = projBlock i x) := by
        intro i
        have hi := hx i
        rw [hV_eq_range i] at hi
        exact mem_convexHull_range_exists_weights hi
      choose w hw_nn hw_sum hw_eq using hw_ex
      let W : (Fin n → BlockCol) → ℝ := fun cols => ∏ i : Fin n, w i (cols i)
      have hW_nn : ∀ cols, 0 ≤ W cols := fun cols =>
        Finset.prod_nonneg fun i _ => hw_nn i (cols i)
      have hW_sum : ∑ cols : Fin n → BlockCol, W cols = 1 := by
        dsimp only [W]
        rw [← Fintype.prod_sum]
        simp [hw_sum]
      rw [convexHull_eq]
      refine ⟨Fin n → BlockCol, Finset.univ, W, verts_n, fun cols _ => hW_nn cols,
        hW_sum, fun cols _ => ⟨cols, rfl⟩, ?_⟩
      ext idx
      simp only [Finset.centerMass, hW_sum, inv_one, one_mul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rcases heq : eNM.symm idx with ⟨i₀, F₀⟩
      have hidx : idx = eNM (i₀, F₀) := (Equiv.symm_apply_eq eNM).mp heq
      rw [hidx]
      have hterm : ∀ cols : Fin n → BlockCol,
          W cols * verts_n cols (eNM (i₀, F₀)) =
          ∏ i : Fin n, (if i = i₀ then w i (cols i) * colVec i₀ (cols i) F₀ else w i (cols i)) := by
        intro cols
        have hv : verts_n cols (eNM (i₀, F₀)) = colVec i₀ (cols i₀) F₀ := by simp [verts_n]
        rw [hv]
        dsimp only [W]
        rw [Finset.prod_ite, Finset.prod_filter, Finset.prod_filter]
        have h1 : (∏ x : Fin n, if x = i₀ then w x (cols x) * colVec i₀ (cols x) F₀ else 1) =
            w i₀ (cols i₀) * colVec i₀ (cols i₀) F₀ := by simp
        have h2 : (∏ x : Fin n, if ¬ x = i₀ then w x (cols x) else 1) =
            ∏ x ∈ Finset.univ.erase i₀, w x (cols x) := by
          rw [← Finset.prod_filter]
          congr 1; ext x; simp [Finset.mem_erase]
        rw [h1, h2]
        have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
          (fun i => w i (cols i)) (Finset.mem_univ i₀)
        rw [← hsplit]; ring
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (i : Fin n) (c : BlockCol) =>
        if i = i₀ then w i c * colVec i₀ c F₀ else w i c)]
      have hprod_eval :
          ∏ i : Fin n, ∑ c : BlockCol, (if i = i₀ then w i c * colVec i₀ c F₀ else w i c) =
          ∑ c : BlockCol, w i₀ c * colVec i₀ c F₀ := by
        have hfactor : ∀ i : Fin n,
            (∑ c : BlockCol, if i = i₀ then w i c * colVec i₀ c F₀ else w i c) =
            if i = i₀ then ∑ c : BlockCol, w i₀ c * colVec i₀ c F₀ else 1 := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi, hw_sum i]
        simp_rw [hfactor]
        simp
      rw [hprod_eval]
      have hxEq := congrFun (hw_eq i₀) F₀
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, projBlock] using hxEq
    · apply convexHull_min
      · rintro _ ⟨cols, rfl⟩ i
        rw [hproj_verts i cols]
        exact subset_convexHull ℝ (V i : Set (Fin m → ℝ))
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨cols i, Finset.mem_univ _, rfl⟩))
      · intro x hx y hy a b ha hb hab i
        have hconv : Convex ℝ (convexHull ℝ (V i : Set (Fin m → ℝ))) := convex_convexHull ℝ _
        have hlin : projBlock i (a • x + b • y) = a • projBlock i x + b • projBlock i y := by
          rw [map_add, map_smul, map_smul]
        rw [hlin]
        exact hconv (hx i) (hy i) ha hb hab
  -- Define product basepoint, subspace, and omitted facets
  let x₀_n : Fin (n * m) → ℝ := fun idx =>
    let p := eNM.symm idx
    x₀ p.1 p.2
  have hproj_x₀ : ∀ i : Fin n, projBlock i x₀_n = x₀ i := by
    intro i; ext F; simp [projBlock, x₀_n]
  let L_n : Submodule ℝ (Fin (n * m) → ℝ) :=
    { carrier := { y | ∀ i : Fin n, projBlock i y ∈ L }
      add_mem' := fun ha hb i => by rw [map_add]; exact L.add_mem (ha i) (hb i)
      zero_mem' := fun i => by rw [map_zero]; exact L.zero_mem
      smul_mem' := fun c _ hx i => by rw [map_smul]; exact L.smul_mem c (hx i) }
  let OmitIdx := Σ i : Fin n, Fin (k_blk i)
  let k_n : ℕ := Fintype.card OmitIdx
  have hk_n_le : k_n ≤ 2 ^ 3210 * n := by
    have hcard : k_n = ∑ i : Fin n, k_blk i := by
      simp [k_n, OmitIdx]
    rw [hcard]
    calc
      ∑ i : Fin n, k_blk i ≤ ∑ _i : Fin n, (2 ^ 3210 : ℕ) :=
        Finset.sum_le_sum fun i _ => hk_le_pow i
      _ = n * 2 ^ 3210 := by simp
      _ = 2 ^ 3210 * n := by ring
  let eK : Fin k_n ≃ OmitIdx := (Fintype.equivFin OmitIdx).symm
  let ℓ_n : Fin k_n → (Fin (n * m) → ℝ) →ₗ[ℝ] ℝ := fun j =>
    (ℓ_blk (eK j).1 (eK j).2).comp (projBlock (eK j).1)
  let β_n : Fin k_n → ℝ := fun j =>
    β_blk (eK j).1 (eK j).2 - ℓ_blk (eK j).1 (eK j).2 (x₀ (eK j).1)
  have hσ_eval : ∀ (j : Fin k_n) (x : Fin (n * m) → ℝ),
      ℓ_n j x + β_n j =
      ℓ_blk (eK j).1 (eK j).2 (projBlock (eK j).1 x - x₀ (eK j).1) + β_blk (eK j).1 (eK j).2 := by
    intro j x
    simp only [ℓ_n, β_n, LinearMap.comp_apply, map_sub]
    ring
  -- Verify H-description of `Q_n`
  have hQ_H : ∀ x : Fin (n * m) → ℝ, x ∈ Q_n ↔
      x - x₀_n ∈ L_n ∧ (∀ F : Fin (n * m), 0 ≤ x F) ∧ (∀ j : Fin k_n, 0 ≤ ℓ_n j x + β_n j) := by
    intro x
    change (∀ i : Fin n, projBlock i x ∈ convexHull ℝ (V i : Set (Fin m → ℝ))) ↔ _
    simp_rw [hH_blk]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun F => ?_, fun j => ?_⟩
      · have := (h i).1
        rwa [map_sub, hproj_x₀ i]
      · rcases heq : eNM.symm F with ⟨i, F'⟩
        have hF : F = eNM (i, F') := (Equiv.symm_apply_eq eNM).mp heq
        rw [hF]
        exact (h i).2.1 F'
      · rw [hσ_eval j x]
        exact (h (eK j).1).2.2 (eK j).2
    · rintro ⟨hL, hcoord, homit⟩ i
      refine ⟨?_, fun F' => hcoord (eNM (i, F')), fun j' => ?_⟩
      · have hi := hL i
        rwa [map_sub, hproj_x₀ i] at hi
      · let j : Fin k_n := eK.symm ⟨i, j'⟩
        have hj := homit j
        rw [hσ_eval j x] at hj
        let p : OmitIdx := eK j
        have hEq : p = ⟨i, j'⟩ := eK.apply_symm_apply ⟨i, j'⟩
        change 0 ≤ ℓ_blk p.1 p.2 (projBlock p.1 x - x₀ p.1) + β_blk p.1 p.2 at hj
        rw [hEq] at hj
        exact hj
  -- Step 3: Build the wedge polytope `R_n` in dimension `n * m + k_n`
  let σ_n : Fin k_n → (Fin (n * m) → ℝ) → ℝ := fun j x => ℓ_n j x + β_n j
  let R_n : Set (Fin (n * m + k_n) → ℝ) := wedgeSet Q_n σ_n
  -- Step 3a: `R_n` is a nonempty polytope
  have hR_poly : IsPolytope R_n := by
    let V_n : Finset (Fin (n * m) → ℝ) := Finset.univ.image verts_n
    have hQ_Vfin : Q_n = convexHull ℝ (V_n : Set (Fin (n * m) → ℝ)) := by
      rw [hQ_V]; congr 1; ext v; simp [V_n]
    have hσ_nn_V : ∀ j, ∀ v ∈ V_n, 0 ≤ ℓ_n j v + β_n j := by
      intro j v hv
      have hvQ : v ∈ Q_n := by
        rw [hQ_Vfin]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
      exact ((hQ_H v).mp hvQ).2.2 j
    have hW_eq := wedgeSet_eq_convexHull hσ_nn_V
    dsimp only at hW_eq
    rw [← hQ_Vfin] at hW_eq
    refine ⟨_, ?_, hW_eq⟩
    refine Finset.Nonempty.image ?_ _
    refine Finset.Nonempty.product ?_ ⟨fun _ => false, Finset.mem_univ _⟩
    exact ⟨verts_n (fun _ => (some T0, none)),
      Finset.mem_image.mpr ⟨fun _ => (some T0, none), Finset.mem_univ _, rfl⟩⟩
  -- Step 3b: Relate `fun F cols => verts_n cols F` and `MnMat n` via `eRow`
  let eRow : Fin n × BlockRow ≃ Fin (n * m) :=
    (Equiv.prodCongr (Equiv.refl (Fin n)) eR).trans eNM
  have hM_relabel : ∀ (row : Fin n × BlockRow) (cols : Fin n → BlockCol),
      verts_n cols (eRow row) = MnMat n row cols := by
    rintro ⟨i, r⟩ cols
    simp [eRow, verts_n, colVec, MnMat]
  have hfac_single : HasNonnegFactorization
      (fun (F : Fin (n * m)) (cols : Fin n → BlockCol) => verts_n cols F) (323 * n) := by
    have h1 := hasNonnegFactorization_relabel eRow.symm (Equiv.refl _) (prop3_single_upper hn)
    convert h1 using 1
    ext F cols
    have h := hM_relabel (eRow.symm F) cols
    rwa [eRow.apply_symm_apply] at h
  have hfac_sq : HasNonnegFactorization
      (oneProd (fun (F : Fin (n * m)) (cols : Fin n → BlockCol) => verts_n cols F)
               (fun (F : Fin (n * m)) (cols : Fin n → BlockCol) => verts_n cols F)) (645 * n) := by
    have h1 := hasNonnegFactorization_relabel (Equiv.sumCongr eRow.symm eRow.symm)
      (Equiv.refl _) (prop3_square_upper hn)
    convert h1 using 1
    ext row cols
    rcases row with F | F <;> simp only [oneProd, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl,
      Sum.map_inr]
    · have h := hM_relabel (eRow.symm F) cols.1
      rwa [eRow.apply_symm_apply] at h
    · have h := hM_relabel (eRow.symm F) cols.2
      rwa [eRow.apply_symm_apply] at h
  -- Step 3c: Upper bounds on `xc R_n` and `xc (prodSet R_n R_n)`
  have hef_Rn : HasExtendedFormulation R_n (323 * n + 2 * k_n) :=
    hasExtendedFormulation_wedge hQ_V hQ_H hfac_single
  have hxc_upper : xc R_n ≤ 323 * n + 2 * k_n :=
    xc_wedge_le hQ_V hQ_H hfac_single
  have hxc_sq_upper : xc (prodSet R_n R_n) ≤ 645 * n + 4 * k_n :=
    xc_wedge_sq_le hQ_V hQ_H hfac_sq
  -- Step 3d: Lower bound on `xc R_n` via `nonnegRank_add_two_mul_le_of_hasExtendedFormulation_wedge`
  have : Nonempty (Fin n → BlockCol) := ⟨fun _ => (some T0, none)⟩
  have hverts_in : ∀ cols : Fin n → BlockCol, verts_n cols ∈ Q_n := by
    intro cols; rw [hQ_V]; exact subset_convexHull ℝ _ ⟨cols, rfl⟩
  have hcoord_nn : ∀ F : Fin (n * m), ∀ x ∈ Q_n, 0 ≤ x F := fun F x hx =>
    ((hQ_H x).mp hx).2.1 F
  have hcoord_zero_blk : ∀ (i : Fin n) (F' : Fin m), ∃ c : BlockCol, colVec i c F' = 0 := by
    intro i F'
    have h7 := lemma7_block_coord_facets (thetaVal_pos i) (thetaVal_lt_one i) (LambdaVal_pos hn)
    rcases (h7.2.2.2 F').zero_nonempty with ⟨v, hvV, hv0⟩
    simp only [LinearMap.proj_apply, Pi.sub_apply, sub_add_cancel] at hv0
    rcases Finset.mem_image.mp hvV with ⟨c, _, rfl⟩
    exact ⟨c, hv0⟩
  have hcoord_zero : ∀ F : Fin (n * m), ∃ cols : Fin n → BlockCol, verts_n cols F = 0 := by
    intro F
    rcases heq : eNM.symm F with ⟨i, F'⟩
    have hF : F = eNM (i, F') := (Equiv.symm_apply_eq eNM).mp heq
    rcases hcoord_zero_blk i F' with ⟨c, hc⟩
    refine ⟨fun _ => c, ?_⟩
    rw [hF]; simpa [verts_n] using hc
  have hσ_nn : ∀ j : Fin k_n, ∀ x ∈ Q_n, 0 ≤ ℓ_n j x + β_n j := fun j x hx =>
    ((hQ_H x).mp hx).2.2 j
  have hσ_pos_blk : ∀ (i : Fin n) (j' : Fin (k_blk i)),
      ∃ c : BlockCol, 0 < ℓ_blk i j' (colVec i c - x₀ i) + β_blk i j' := by
    intro i j'
    rcases hpos_blk i j' with ⟨v, hvV, hvpos⟩
    rcases Finset.mem_image.mp hvV with ⟨c, _, rfl⟩
    exact ⟨c, hvpos⟩
  have hσ_pos : ∀ j : Fin k_n, ∃ cols : Fin n → BlockCol, 0 < ℓ_n j (verts_n cols) + β_n j := by
    intro j
    rcases hσ_pos_blk (eK j).1 (eK j).2 with ⟨c, hc⟩
    refine ⟨fun _ => c, ?_⟩
    rw [hσ_eval j (verts_n (fun _ => c)), hproj_verts (eK j).1 (fun _ => c)]
    exact hc
  have hcross : ∀ (F : Fin (n * m)) (j : Fin k_n),
      ∃ cols : Fin n → BlockCol, verts_n cols F = 0 ∧ 0 < ℓ_n j (verts_n cols) + β_n j := by
    intro F j
    rcases heq : eNM.symm F with ⟨iF, F'⟩
    have hF : F = eNM (iF, F') := (Equiv.symm_apply_eq eNM).mp heq
    by_cases hsame : iF = (eK j).1
    · subst hsame
      rcases hcross_blk (eK j).1 F' (eK j).2 with ⟨v, hvV, hv0, hvpos⟩
      rcases Finset.mem_image.mp hvV with ⟨c, _, rfl⟩
      refine ⟨fun _ => c, ?_, ?_⟩
      · rw [hF]; simpa [verts_n] using hv0
      · rw [hσ_eval j (verts_n (fun _ => c)), hproj_verts (eK j).1 (fun _ => c)]
        exact hvpos
    · rcases hcoord_zero_blk iF F' with ⟨cF, hcF⟩
      rcases hσ_pos_blk (eK j).1 (eK j).2 with ⟨cJ, hcJ⟩
      let cols : Fin n → BlockCol := fun i => if i = iF then cF else cJ
      refine ⟨cols, ?_, ?_⟩
      · rw [hF]; simp [verts_n, cols, hcF]
      · rw [hσ_eval, hproj_verts]
        have hne : (eK j).1 ≠ iF := Ne.symm hsame
        simp only [cols, hne, ↓reduceIte]
        exact hcJ
  have hef_min : HasExtendedFormulation R_n (xc R_n) := by
    unfold xc
    exact Nat.sInf_mem (s := { r : ℕ | HasExtendedFormulation R_n r }) ⟨323 * n + 2 * k_n, hef_Rn⟩
  have hxc_ge_rank :
      nonnegRank (fun (F : Fin (n * m)) (cols : Fin n → BlockCol) => verts_n cols F) + 2 * k_n ≤
        xc R_n :=
    nonnegRank_add_two_mul_le_of_hasExtendedFormulation_wedge
      hverts_in hcoord_nn hcoord_zero hσ_nn hσ_pos hcross hef_min
  -- Lower-bound `nonnegRank` via `lower_bound_Mn`
  have hrank_lb :
      ((320 : ℝ) + 5 / 2 + 1 / 600) * (n : ℝ) ≤
        (nonnegRank (fun (F : Fin (n * m)) (cols : Fin n → BlockCol) => verts_n cols F) : ℝ) := by
    have hfac_min : HasNonnegFactorization
        (fun (F : Fin (n * m)) (cols : Fin n → BlockCol) => verts_n cols F)
        (nonnegRank (fun (F : Fin (n * m)) (cols : Fin n → BlockCol) => verts_n cols F)) := by
      unfold nonnegRank
      exact Nat.sInf_mem
        (s := { r : ℕ | HasNonnegFactorization
          (fun (F : Fin (n * m)) (cols : Fin n → BlockCol) => verts_n cols F) r })
        ⟨323 * n, hfac_single⟩
    have hfac_Mn : HasNonnegFactorization (MnMat n)
        (nonnegRank (fun (F : Fin (n * m)) (cols : Fin n → BlockCol) => verts_n cols F)) := by
      have h1 := hasNonnegFactorization_relabel eRow (Equiv.refl _) hfac_min
      convert h1 using 1
      ext row cols
      exact (hM_relabel row cols).symm
    exact lower_bound_Mn hn hfac_Mn
  -- Combine all bounds!
  have hxc_lb_real :
      ((320 : ℝ) + 5 / 2 + 1 / 600) * (n : ℝ) + 2 * (k_n : ℝ) ≤ (xc R_n : ℝ) := by
    have h1 : (nonnegRank (fun (F : Fin (n * m)) (cols : Fin n → BlockCol) => verts_n cols F) : ℝ) +
        2 * (k_n : ℝ) ≤ (xc R_n : ℝ) := by exact_mod_cast hxc_ge_rank
    linarith
  have hxc_ge_322 : 322 * n ≤ xc R_n := by
    have h1 : (322 * n : ℝ) ≤ (xc R_n : ℝ) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hkn_nn : (0 : ℝ) ≤ (k_n : ℝ) := Nat.cast_nonneg k_n
      linarith
    exact_mod_cast h1
  have hxc_ub_real : (xc R_n : ℝ) ≤ ((323 : ℝ) + (2 : ℝ) ^ (3211 : ℕ)) * (n : ℝ) := by
    have h1 : (xc R_n : ℝ) ≤ 323 * (n : ℝ) + 2 * (k_n : ℝ) := by exact_mod_cast hxc_upper
    have h2 : (k_n : ℝ) ≤ (2 : ℝ) ^ (3210 : ℕ) * (n : ℝ) := by exact_mod_cast hk_n_le
    have hpow : (2 : ℝ) * (2 : ℝ) ^ (3210 : ℕ) = (2 : ℝ) ^ (3211 : ℕ) :=
      (pow_succ' (2 : ℝ) 3210).symm
    have hmul : 2 * (k_n : ℝ) ≤ (2 : ℝ) ^ (3211 : ℕ) * (n : ℝ) := by
      have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
      rwa [← mul_assoc, hpow] at h2'
    rw [add_mul]
    exact le_trans h1 (add_le_add le_rfl hmul)
  have hdef_lb : ((1 : ℝ) / 300) * (n : ℝ) ≤ deficit R_n R_n := by
    unfold deficit
    have hsq : (xc (prodSet R_n R_n) : ℝ) ≤ 645 * (n : ℝ) + 4 * (k_n : ℝ) := by
      exact_mod_cast hxc_sq_upper
    linarith
  exact ⟨n * m + k_n, R_n, hR_poly, hxc_ge_322, hxc_ub_real, hdef_lb⟩

/-- Open truth value of Liu's open question (`arXiv:2611.33631`, Section 7.3): affirmative. -/
def answer : Bool := true

/-- Main target: settle Liu's open question (`arXiv:2611.33631`, Section 7.3) affirmatively. -/
theorem main_target :
    if answer then LiuOpenQuestion else ¬ LiuOpenQuestion := by
  classical
  change LiuOpenQuestion
  have hex : ∀ i : ℕ, ∃ (d : ℕ) (R : Set (Fin d → ℝ)),
      IsPolytope R ∧
      322 * (i + 1) ≤ xc R ∧
      (xc R : ℝ) ≤ ((323 : ℝ) + (2 : ℝ) ^ (3211 : ℕ)) * ((i + 1 : ℕ) : ℝ) ∧
      ((1 : ℝ) / 300) * ((i + 1 : ℕ) : ℝ) ≤ deficit R R :=
    fun i => exists_Rn_of_pos (i + 1) (Nat.succ_pos i)
  let d : ℕ → ℕ := fun i => Classical.choose (hex i)
  let R : ∀ i : ℕ, Set (Fin (d i) → ℝ) := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hR : ∀ i : ℕ,
      IsPolytope (R i) ∧
      322 * (i + 1) ≤ xc (R i) ∧
      (xc (R i) : ℝ) ≤ ((323 : ℝ) + (2 : ℝ) ^ (3211 : ℕ)) * ((i + 1 : ℕ) : ℝ) ∧
      ((1 : ℝ) / 300) * ((i + 1 : ℕ) : ℝ) ≤ deficit (R i) (R i) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hex i))
  let C : ℝ := (323 : ℝ) + (2 : ℝ) ^ (3211 : ℕ)
  let c : ℝ := 1 / (600 * C)
  have hC_pos : 0 < C := add_pos (by norm_num) (pow_pos (by norm_num) 3211)
  have hc_pos : 0 < c := div_pos one_pos (mul_pos (by norm_num) hC_pos)
  refine ⟨d, R, c, hc_pos, fun i => (hR i).1, ?_, ?_⟩
  · intro M
    refine ⟨M, fun i hi => ?_⟩
    have hge := (hR i).2.1
    omega
  · intro i
    have hge := (hR i).2.1
    have hxc_pos : 0 < xc (R i) := by omega
    refine ⟨hxc_pos, ?_⟩
    have hxc_pos_r : (0 : ℝ) < (xc (R i) : ℝ) := by exact_mod_cast hxc_pos
    have hden_pos : (0 : ℝ) < 2 * (xc (R i) : ℝ) := by linarith
    have hub : (xc (R i) : ℝ) ≤ C * ((i + 1 : ℕ) : ℝ) := (hR i).2.2.1
    have hdef : ((1 : ℝ) / 300) * ((i + 1 : ℕ) : ℝ) ≤ deficit (R i) (R i) := (hR i).2.2.2
    rw [le_div_iff₀ hden_pos]
    dsimp only [c]
    have hmul : 1 / (600 * C) * (2 * (xc (R i) : ℝ)) ≤
        1 / (600 * C) * (2 * (C * ((i + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hub (by norm_num)) (le_of_lt hc_pos)
    have hEq : 1 / (600 * C) * (2 * (C * ((i + 1 : ℕ) : ℝ))) =
        ((1 : ℝ) / 300) * ((i + 1 : ℕ) : ℝ) := by
      have hCne : C ≠ 0 := ne_of_gt hC_pos
      field_simp [hCne]; ring
    exact le_trans hmul (hEq ▸ hdef)

end Liu2611

end
