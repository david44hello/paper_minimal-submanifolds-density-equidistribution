/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
Version 1
-/
module

public import MinimalEquidistribution.Proofs.ChartDistance

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Classical
open MeasureTheory Set Filter Bundle

namespace MinimalEquidistribution

open DistinctAreas

set_option maxHeartbeats 1000000 in
/-- The limiting measure is finite on bounded sets. Its support lies in the image
of the differential, so a classical junction pulls back to one in orthonormal coordinates. -/
theorem tangent_junction_in_chart {n : ℕ} {M : ClosedManifold n} [ConnectedSpace M]
    (hn : 3 ≤ n) (hMono : StationaryMonotonicity n (n - 1) M)
    (g : SymTensor n M) (hg : g ∈ Met n M) (V : Measure (Plane n M))
    (hVm : IsMVarifold (n - 1) V) {U : Set M} (hU : IsOpen U)
    (hV_stat_U : IsStationaryIn g U V)
    (hV_int_U : IsIntegralVarifold (n - 1) g (V.restrict (Plane.pt ⁻¹' U)))
    {x : M} (hx_supp : x ∈ varifoldSupport V) (hxU : x ∈ U)
    {ψ : Eu n → M} {δ_ψ : ℝ} (hδ_ψ : 0 < δ_ψ)
    (hψ_sm : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ) (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    (hψ_0 : ψ 0 = x)
    (hψ_iso : ∀ u v : Eu n,
      g.1 (ψ 0) (mfderiv (𝓡 n) (𝓡 n) ψ 0 u) (mfderiv (𝓡 n) (𝓡 n) ψ 0 v) = inner ℝ u v)
    {C : Set (Eu (canonicalAmbient M).N)}
    {ρ_raw : ℕ → ℝ} {μ : Measure (Eu (canonicalAmbient M).N)}
    (hρ_raw_pos : ∀ j, 0 < ρ_raw j) (hρ_raw_lim : Tendsto ρ_raw atTop (𝓝 0))
    (hμ_tend : ∀ (φ : C(Eu (canonicalAmbient M).N, ℝ)), HasCompactSupport φ →
      Tendsto (fun j => (ρ_raw j)⁻¹ ^ (n - 1) *
        ∫ y, φ ((ρ_raw j)⁻¹ • ((canonicalAmbient M).e.1 y - (canonicalAmbient M).e.1 x))
          ∂(varifoldWeight V)) atTop (𝓝 (∫ z, φ z ∂μ)))
    (hC_eq : C = {z | ∀ U : Set (Eu (canonicalAmbient M).N), IsOpen U → z ∈ U → 0 < μ U})
    (T : Eu n →ₗ[ℝ] Eu (canonicalAmbient M).N) (hT_inj : Function.Injective T)
    (hTJ : HasClassicalTripleJunction n (T ⁻¹' C)) :
    let A_M := canonicalAmbient M
    let A_e : Eu n →L[ℝ] Eu A_M.N := mfderiv (𝓡 n) (𝓡 A_M.N) (A_M.e.1 ∘ ψ) 0
    (∀ R : ℝ, 0 < R → μ (Metric.closedBall (0 : Eu A_M.N) R) < ⊤) ∧
      HasClassicalTripleJunction n (A_e ⁻¹' C) := by
  intro A_M A_e
  have hn2 : 2 ≤ n := by omega
  have hm1 : 1 ≤ n - 1 := by omega
  have hmn : n - 1 ≤ n - 1 := le_rfl
  have hAe_inj : Function.Injective A_e := by
    have hc := mfderiv_comp (0 : Eu n) (A_M.e.2.1.mdifferentiable (by simp) (ψ 0))
      (hψ_sm.mdifferentiable (by simp) 0)
    change Function.Injective (mfderiv (𝓡 n) (𝓡 A_M.N) (A_M.e.1 ∘ ψ) 0)
    rw [hc]
    exact (A_M.e.2.2.2 (ψ 0)).comp (hψ_inj 0)
  -- A positive lower mass forces integrability of a cutoff on every bounded set.
  have hμ_fin_ball : ∀ R : ℝ, 0 < R → μ (Metric.closedBall (0 : Eu A_M.N) R) < ⊤ := by
    intro R hR
    -- Find `c_m > 0, r_m > 0` from `StationaryMonotonicity` on `M`!
    obtain ⟨_, ρ₀, c_m, _, hρ₀, hcm, hMono_M⟩ := hMono hn2 hm1 hmn inferInstance g hg
    have hlb_V := (hMono_M U hU V hVm hV_stat_U).2.2 hV_int_U x ⟨hx_supp, hxU⟩
    -- Choose `C_e > 0` so `‖e (ψ w) - e x‖ ≤ C_e * ‖w‖` for `‖w‖ < δ_ψ / 2`:
    obtain ⟨L_e, hLe⟩ := (isCompact_closedBall (0 : Eu n) (δ_ψ / 2)).exists_bound_of_continuousOn
      ((contMDiff_iff_contDiff.mp (A_M.e.2.1.comp hψ_sm)).continuous_fderiv (by simp)).norm.continuousOn
    let C_e : ℝ := max L_e 0 + 1
    have hCe_pos : 0 < C_e := by dsimp only [C_e]; linarith [le_max_right L_e 0]
    let R' : ℝ := max R (2 * C_e)
    have hR'_pos : 0 < R' := lt_of_lt_of_le hR (le_max_left _ _)
    let b_R : ContDiffBump (0 : Eu A_M.N) := ⟨R', R' + 1, hR'_pos, by linarith⟩
    let φ_R : C(Eu A_M.N, ℝ) := ⟨b_R, b_R.continuous⟩
    have hφR_lim := hμ_tend φ_R b_R.hasCompactSupport
    -- Show `liminf_j (ρ_raw j)⁻¹^(n-1) * ∫ φ_R(...) d\|V\| ≥ c_m > 0`!
    -- Actually use `riemDist_near_orthonormal_chart` with `ε = 1 / 4`!
    obtain ⟨δ_r, hδr_pos, _, hδr_balls⟩ :=
      riemDist_near_orthonormal_chart g hg x hψ_sm hψ_emb hψ_inj hψ_0 hψ_iso (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    -- Find `r_in > 0` such that `geodesicBall g x r_in ⊆ U`!
    obtain ⟨r_in, hrin_pos, hrin_sub⟩ := exists_geodesicBall_subset_of_isOpen g hg hU hxU
    have hlb_ev : ∀ᶠ j in atTop,
        c_m * (3 / 4 : ℝ) ^ (n - 1) ≤ (ρ_raw j)⁻¹ ^ (n - 1) *
          ∫ y, φ_R (((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)) ∂(varifoldWeight V) := by
      let r_cut : ℝ := min (min ρ₀ r_in) (min (δ_r / 2) (δ_ψ / 4))
      have hrcut_pos : 0 < r_cut := lt_min (lt_min hρ₀ hrin_pos) (lt_min (by positivity) (by positivity))
      filter_upwards [hρ_raw_lim (Iio_mem_nhds hrcut_pos)] with j hj
      have hρj : ρ_raw j < r_cut := hj
      have hρj_pos : 0 < ρ_raw j := hρ_raw_pos j
      have hρ_lt_δr : ρ_raw j < δ_r := lt_of_lt_of_le hρj ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
      have hρ_lt_δψ : ρ_raw j < δ_ψ / 2 := lt_of_lt_of_le hρj ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
      have h34_lt_ρ0 : (3 / 4 : ℝ) * ρ_raw j < ρ₀ :=
        lt_of_lt_of_le (show (3 / 4 : ℝ) * ρ_raw j < r_cut by linarith only [hρj, hρj_pos])
          ((min_le_left _ _).trans (min_le_left _ _))
      have h34_sub_U : geodesicBall g x ((3 / 4 : ℝ) * ρ_raw j) ⊆ U := by
        intro y hy
        refine hrin_sub (show y ∈ geodesicBall g x r_in from
          lt_trans hy ((ENNReal.ofReal_lt_ofReal_iff hrin_pos).mpr ?_))
        have h1 : ρ_raw j < r_in := lt_of_lt_of_le hρj ((min_le_left _ _).trans (min_le_right _ _))
        linarith
      have hB_sub_ψ : geodesicBall g x ((3 / 4 : ℝ) * ρ_raw j) ⊆ ψ '' Metric.ball (0 : Eu n) (ρ_raw j) := by
        simpa only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using (hδr_balls (ρ_raw j) hρj_pos hρ_lt_δr).1
      -- On `geodesicBall g x ((3/4) * ρ_raw j)`, `φ_R ((ρ_raw j)⁻¹ • (e y - e x)) = 1`!
      have hφ_one_on : ∀ y ∈ geodesicBall g x ((3 / 4 : ℝ) * ρ_raw j),
          φ_R (((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)) = 1 := fun y hy => by
        rcases hB_sub_ψ hy with ⟨w, hw, rfl⟩
        have hwn : ‖w‖ < ρ_raw j := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have hlip_e : ‖A_M.e.1 (ψ w) - A_M.e.1 x‖ ≤ C_e * ‖w‖ := by
          have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
            (f := A_M.e.1 ∘ ψ) (s := Metric.closedBall (0 : Eu n) (δ_ψ / 2))
            (C := max L_e 0) (x := 0) (y := w)
            (fun z _ => ((contMDiff_iff_contDiff.mp (A_M.e.2.1.comp hψ_sm)).differentiable (by simp) z))
            (fun z hz => by
              have h1 := hLe z hz; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
              exact h1.trans (le_max_left _ _))
            (convex_closedBall 0 (δ_ψ / 2))
            (Metric.mem_closedBall_self (by positivity))
            (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
          simp only [Function.comp_apply, hψ_0, sub_zero] at hlip
          calc ‖A_M.e.1 (ψ w) - A_M.e.1 x‖ ≤ max L_e 0 * ‖w‖ := hlip
            _ ≤ C_e * ‖w‖ := mul_le_mul_of_nonneg_right (by dsimp only [C_e]; linarith) (norm_nonneg w)
        refine b_R.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hρj_pos)]
        calc (ρ_raw j)⁻¹ * ‖A_M.e.1 (ψ w) - A_M.e.1 x‖
            ≤ (ρ_raw j)⁻¹ * (C_e * ‖w‖) := mul_le_mul_of_nonneg_left hlip_e (by positivity)
          _ ≤ (ρ_raw j)⁻¹ * (C_e * ρ_raw j) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwn.le hCe_pos.le) (by positivity)
          _ = C_e := by field_simp [hρj_pos.ne']
          _ ≤ R' := (by linarith : C_e ≤ 2 * C_e).trans (le_max_right _ _)
      have : IsFiniteMeasure (varifoldWeight V) := ⟨by
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
        exact hVm.1.lt_top⟩
      have hB_open : IsOpen (geodesicBall g x ((3 / 4 : ℝ) * ρ_raw j)) := isOpen_geodesicBall g x _
      have hint_ge : (varifoldWeight V).real (geodesicBall g x ((3 / 4 : ℝ) * ρ_raw j)) ≤
          ∫ y, φ_R (((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)) ∂(varifoldWeight V) := by
        have hφ_int : Integrable (fun y => φ_R (((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x))) (varifoldWeight V) :=
          (φ_R.continuous.comp ((continuous_const (y := (ρ_raw j)⁻¹)).smul
            (A_M.e.2.1.continuous.sub (continuous_const (y := A_M.e.1 x))))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        calc (varifoldWeight V).real (geodesicBall g x ((3 / 4 : ℝ) * ρ_raw j))
            = ∫ _ in geodesicBall g x ((3 / 4 : ℝ) * ρ_raw j), (1 : ℝ) ∂(varifoldWeight V) := by simp
          _ = ∫ y in geodesicBall g x ((3 / 4 : ℝ) * ρ_raw j),
                φ_R (((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)) ∂(varifoldWeight V) :=
              setIntegral_congr_fun hB_open.measurableSet fun y hy => (hφ_one_on y hy).symm
          _ ≤ ∫ y, φ_R (((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)) ∂(varifoldWeight V) :=
              setIntegral_le_integral hφ_int (Eventually.of_forall fun _ => b_R.nonneg)
      have hmono_j := hlb_V ((3 / 4 : ℝ) * ρ_raw j) (by positivity) h34_lt_ρ0 h34_sub_U
      calc c_m * (3 / 4 : ℝ) ^ (n - 1)
          = (ρ_raw j)⁻¹ ^ (n - 1) * (c_m * ((3 / 4 : ℝ) * ρ_raw j) ^ (n - 1)) := by
            rw [mul_pow, ← mul_assoc c_m, mul_left_comm, ← mul_pow, inv_mul_cancel₀ hρj_pos.ne',
              one_pow, mul_one]
        _ ≤ (ρ_raw j)⁻¹ ^ (n - 1) * (varifoldWeight V).real (geodesicBall g x ((3 / 4 : ℝ) * ρ_raw j)) :=
            mul_le_mul_of_nonneg_left hmono_j (by positivity)
        _ ≤ (ρ_raw j)⁻¹ ^ (n - 1) * ∫ y, φ_R (((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)) ∂(varifoldWeight V) :=
            mul_le_mul_of_nonneg_left hint_ge (by positivity)
    have hpos_int : 0 < ∫ z, φ_R z ∂μ :=
      lt_of_lt_of_le (by positivity : 0 < c_m * (3 / 4 : ℝ) ^ (n - 1)) (ge_of_tendsto hφR_lim hlb_ev)
    have hφR_int : Integrable φ_R μ := by
      by_contra hnot_int
      rw [integral_undef hnot_int] at hpos_int
      exact lt_irrefl 0 hpos_int
    -- Since `1 ≤ φ_R` on `Metric.closedBall 0 R ⊆ Metric.closedBall 0 R'`, `μ (closedBall 0 R) < ⊤`!
    have hle_lint : μ (Metric.closedBall (0 : Eu A_M.N) R) ≤ ∫⁻ z, ‖φ_R z‖ₑ ∂μ := by
      calc μ (Metric.closedBall (0 : Eu A_M.N) R)
          = ∫⁻ _ in Metric.closedBall (0 : Eu A_M.N) R, 1 ∂μ := by simp
        _ ≤ ∫⁻ z in Metric.closedBall (0 : Eu A_M.N) R, ‖φ_R z‖ₑ ∂μ :=
            setLIntegral_mono' measurableSet_closedBall fun z hz => by
              have hz' : z ∈ Metric.closedBall (0 : Eu A_M.N) R' :=
                Metric.closedBall_subset_closedBall (le_max_left _ _) hz
              simp [show φ_R z = 1 from b_R.one_of_mem_closedBall hz']
        _ ≤ ∫⁻ z, ‖φ_R z‖ₑ ∂μ := setLIntegral_le_lintegral _ _
    exact lt_of_le_of_lt hle_lint hφR_int.2
  -- Step 2a: Prove `C ⊆ range A_e`!
  have hC_sub_Ae : C ⊆ range A_e := by
    intro z₀ hz₀
    by_contra hnot
    -- Since `range A_e` is a finite-dimensional subspace, it is closed, so `∃ δ_z > 0, B(z₀, δ_z) ∩ range A_e = ∅`!
    have hcl : IsClosed (range A_e) := by
      change IsClosed (A_e.toLinearMap.range : Set (Eu A_M.N))
      exact Submodule.closed_of_finiteDimensional _
    obtain ⟨δ_z, hδz_pos, hδz_disj⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl z₀ hnot
    -- Pick a nonnegative bump `φ : C(Eu A_M.N, ℝ)` supported in `B(z₀, δ_z / 2)` with `φ = 1` on `B(z₀, δ_z / 4)`!
    let b_z : ContDiffBump z₀ := ⟨δ_z / 4, δ_z / 2, by linarith, by linarith⟩
    let φ_z : C(Eu A_M.N, ℝ) := ⟨b_z, b_z.continuous⟩
    have hφ_cs : HasCompactSupport φ_z := b_z.hasCompactSupport
    -- Since `z₀ ∈ C = spt μ`, `∫ φ_z dμ > 0`!
    have hμ_ball_pos : 0 < μ (Metric.ball z₀ (δ_z / 4)) := by
      rw [hC_eq] at hz₀
      exact hz₀ (Metric.ball z₀ (δ_z / 4)) Metric.isOpen_ball (Metric.mem_ball_self (by linarith))
    -- Show for all sufficiently large `j`, NO `y ∈ M` satisfies `(e y - e x) / ρ_raw j ∈ B(z₀, δ_z / 2)`!
    have hno_hit : ∀ᶠ j in atTop, ∀ y : M,
        ((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x) ∉ Metric.ball z₀ (δ_z / 2) := by
      -- Differentiability of `e ∘ ψ` at `0`: `‖e (ψ w) - e x - A_e w‖ ≤ η * ‖w‖` for small `w`!
      have hcomp_f : HasFDerivAt (A_M.e.1 ∘ ψ) A_e 0 := by
        have hmd : MDifferentiableAt (𝓡 n) (𝓡 A_M.N) (A_M.e.1 ∘ ψ) 0 :=
          (A_M.e.2.1.comp hψ_sm).mdifferentiable (by simp) 0
        have hdiff : DifferentiableAt ℝ (A_M.e.1 ∘ ψ) 0 := hmd.differentiableAt
        exact hdiff.hasFDerivAt.congr_fderiv (mfderiv_eu hdiff).symm
      -- Coercivity of `A_e`: `∃ c_A > 0, ∀ w, c_A * ‖w‖ ≤ ‖A_e w‖`!
      have hAe_coerc : ∃ c_A > 0, ∀ w : Eu n, c_A * ‖w‖ ≤ ‖A_e w‖ := by
        by_cases hn0 : n = 0
        · exact ⟨1, one_pos, fun w => by
            have hw0 : w = 0 := by ext i; exact (Nat.not_lt_zero i.1 (hn0 ▸ i.2)).elim
            simp [hw0]⟩
        · have hcomp_s : IsCompact (Metric.sphere (0 : Eu n) 1) := isCompact_sphere 0 1
          have hne_s : (Metric.sphere (0 : Eu n) 1).Nonempty :=
            ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp [Metric.mem_sphere, PiLp.norm_single]⟩
          obtain ⟨u₀, hu₀_s, hu₀_min⟩ := hcomp_s.exists_isMinOn hne_s (A_e.continuous.norm.continuousOn)
          have hu₀_ne : u₀ ≠ 0 := fun h => by
            have : (1 : ℝ) = 0 := by simpa [Metric.mem_sphere, h] using hu₀_s
            norm_num at this
          have hcA_pos : 0 < ‖A_e u₀‖ := norm_pos_iff.mpr fun h0 => hu₀_ne (hAe_inj (by rw [h0, map_zero]))
          refine ⟨‖A_e u₀‖, hcA_pos, fun w => ?_⟩
          by_cases hw0 : w = 0
          · simp [hw0]
          · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
            have hu_s : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : Eu n) 1 := by
              simp [Metric.mem_sphere, norm_smul, inv_mul_cancel₀ hwn.ne']
            have hle : ‖A_e u₀‖ ≤ ‖A_e (‖w‖⁻¹ • w)‖ := hu₀_min hu_s
            rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn),
              le_inv_mul_iff₀ hwn] at hle
            linarith
      rcases hAe_coerc with ⟨c_A, hcA_pos, hAe_lb⟩
      let R_b : ℝ := ‖z₀‖ + δ_z
      let η_e : ℝ := min (c_A / 2) (δ_z * c_A / (4 * (R_b + 1)))
      have hηe_pos : 0 < η_e := lt_min (by positivity) (by positivity)
      obtain ⟨δ_w, hδw_pos, hδw_bd⟩ := Metric.mem_nhds_iff.mp (hcomp_f.isLittleO.bound hηe_pos)
      -- Since `A_M.e` is a topological embedding on compact `M`, `A_M.e.1 '' (ψ '' B(0, δ_w))` is open in `range A_M.e.1`,
      -- so there is `r_e > 0` such that `‖e y - e x‖ < r_e → y ∈ ψ '' B(0, δ_w)`!
      have hopen_im : IsOpen (ψ '' Metric.ball (0 : Eu n) δ_w) := hψ_emb.isOpenMap _ Metric.isOpen_ball
      have hnb_e : ∃ r_e > 0, ∀ y : M, ‖A_M.e.1 y - A_M.e.1 x‖ < r_e → y ∈ ψ '' Metric.ball (0 : Eu n) δ_w := by
        have h1 : ψ '' Metric.ball (0 : Eu n) δ_w ∈ 𝓝 x :=
          hopen_im.mem_nhds ⟨0, Metric.mem_ball_self hδw_pos, hψ_0⟩
        rw [(A_M.e.2.1.continuous.isClosedEmbedding A_M.e.2.2.1).isInducing.nhds_eq_comap x,
          Filter.mem_comap] at h1
        rcases h1 with ⟨V_e, hVe_nb, hVe_sub⟩
        obtain ⟨r_e, hre_pos, hre_ball⟩ := Metric.mem_nhds_iff.mp hVe_nb
        exact ⟨r_e, hre_pos, fun y hy => hVe_sub (hre_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hy))⟩
      rcases hnb_e with ⟨r_e, hre_pos, hre_sub⟩
      filter_upwards [hρ_raw_lim (Iio_mem_nhds (div_pos hre_pos (by positivity : (0 : ℝ) < R_b + 1)))] with j hj
      intro y hy_ball
      have hy_norm : ‖((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)‖ < R_b := by
        have h1 : ‖((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x) - z₀‖ < δ_z / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
        have h2 := norm_sub_norm_le (((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)) z₀
        dsimp only [R_b]; linarith
      have hy_dist : ‖A_M.e.1 y - A_M.e.1 x‖ < r_e := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hρ_raw_pos j)),
          inv_mul_lt_iff₀ (hρ_raw_pos j)] at hy_norm
        have h1 : ρ_raw j < r_e / (R_b + 1) := hj
        have h2 : ρ_raw j * (R_b + 1) < r_e := (lt_div_iff₀ (by positivity)).mp h1
        nlinarith [hρ_raw_pos j]
      rcases hre_sub y hy_dist with ⟨w, hw_ball, rfl⟩
      have hlo := hδw_bd hw_ball
      simp only [Set.mem_ofPred_eq, Function.comp_apply, hψ_0, sub_zero] at hlo
      have hρj_pos : 0 < ρ_raw j := hρ_raw_pos j
      have hη_le1 : η_e ≤ c_A / 2 := min_le_left _ _
      have hη_le2 : η_e ≤ δ_z * c_A / (4 * (R_b + 1)) := min_le_right _ _
      have hw_bd : (c_A / 2) * ‖w‖ ≤ ‖A_M.e.1 (ψ w) - A_M.e.1 x‖ := by
        have htri := norm_sub_norm_le (A_e w) (A_M.e.1 (ψ w) - A_M.e.1 x)
        rw [norm_sub_rev (A_e w)] at htri
        linarith only [hAe_lb w, htri, hlo, mul_le_mul_of_nonneg_right hη_le1 (norm_nonneg w)]
      have hw_div_bd : ‖w‖ ≤ (2 / c_A) * (ρ_raw j * R_b) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hρ_raw_pos j)),
          inv_mul_lt_iff₀ (hρ_raw_pos j)] at hy_norm
        rw [div_mul_eq_mul_div, le_div_iff₀ hcA_pos]
        linarith
      have hdist_Ae : ‖((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 (ψ w) - A_M.e.1 x) - A_e ((ρ_raw j)⁻¹ • w)‖ < δ_z / 2 := by
        rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hρ_raw_pos j))]
        calc (ρ_raw j)⁻¹ * ‖A_M.e.1 (ψ w) - A_M.e.1 x - A_e w‖
            ≤ (ρ_raw j)⁻¹ * (η_e * ‖w‖) := mul_le_mul_of_nonneg_left hlo (by positivity)
          _ ≤ (ρ_raw j)⁻¹ * (η_e * ((2 / c_A) * (ρ_raw j * R_b))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_div_bd hηe_pos.le) (by positivity)
          _ = η_e * (2 / c_A) * R_b := by field_simp [(hρ_raw_pos j).ne']
          _ ≤ (δ_z * c_A / (4 * (R_b + 1))) * (2 / c_A) * R_b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_le2 (by positivity)) (by positivity)
          _ = (δ_z / 2) * (R_b / (R_b + 1)) := by field_simp [hcA_pos.ne', show R_b + 1 ≠ 0 by positivity]; ring
          _ < (δ_z / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
          _ = δ_z / 2 := mul_one _
      -- Triangle inequality: `A_e ((ρ_raw j)⁻¹ • w) ∈ Metric.ball z₀ δ_z`, contradicting `hδz_disj`!
      have hin_ball : A_e ((ρ_raw j)⁻¹ • w) ∈ Metric.ball z₀ δ_z := by
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 : ‖((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 (ψ w) - A_M.e.1 x) - z₀‖ < δ_z / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
        calc ‖A_e ((ρ_raw j)⁻¹ • w) - z₀‖
            = ‖(A_e ((ρ_raw j)⁻¹ • w) - ((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 (ψ w) - A_M.e.1 x)) +
                (((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 (ψ w) - A_M.e.1 x) - z₀)‖ := by congr 1; abel
          _ ≤ ‖A_e ((ρ_raw j)⁻¹ • w) - ((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 (ψ w) - A_M.e.1 x)‖ +
                ‖((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 (ψ w) - A_M.e.1 x) - z₀‖ := norm_add_le _ _
          _ < δ_z / 2 + δ_z / 2 := by rw [norm_sub_rev]; linarith
          _ = δ_z := by ring
      exact hδz_disj hin_ball ⟨(ρ_raw j)⁻¹ • w, rfl⟩
    -- Therefore `∫ φ_z dμ = lim_j 0 = 0`, contradicting `μ (B(z₀, δ_z / 4)) > 0`!
    have hlim0 : Tendsto (fun j => (ρ_raw j)⁻¹ ^ (n - 1) *
        ∫ y, φ_z (((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)) ∂(varifoldWeight V)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hno_hit] with j hj
      have hzero_f : ∀ y : M, φ_z (((ρ_raw j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)) = 0 := fun y =>
        b_z.zero_of_le_dist (by
          have hnot_b := hj y
          rw [Metric.mem_ball, not_lt] at hnot_b
          exact hnot_b)
      simp [hzero_f]
    have hint0 : ∫ z, φ_z z ∂μ = 0 := tendsto_nhds_unique (hμ_tend φ_z hφ_cs) hlim0
    -- Now `μ (Metric.closedBall 0 (‖z₀‖ + δ_z)) < ⊤`, so `φ_z` IS `μ`-integrable!
    have hφz_int : Integrable φ_z μ := by
      have hsub : tsupport φ_z ⊆ Metric.closedBall (0 : Eu A_M.N) (‖z₀‖ + δ_z) := fun z hz => by
        have h1 : z ∈ Metric.closedBall z₀ (δ_z / 2) := b_z.tsupport_eq ▸ hz
        rw [Metric.mem_closedBall, dist_zero_right]
        have h2 : ‖z - z₀‖ ≤ δ_z / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using h1
        have h3 := norm_sub_norm_le z z₀
        linarith
      have hfin : μ (tsupport φ_z) < ⊤ :=
        lt_of_le_of_lt (measure_mono hsub) (hμ_fin_ball (‖z₀‖ + δ_z) (by positivity))
      refine ⟨φ_z.continuous.aestronglyMeasurable, ?_⟩
      calc ∫⁻ z, ‖φ_z z‖ₑ ∂μ
          = ∫⁻ z in tsupport φ_z, ‖φ_z z‖ₑ ∂μ :=
            (setLIntegral_eq_of_support_subset (f := fun z => ‖φ_z z‖ₑ) (s := tsupport φ_z)
              (by rw [Function.support_enorm]; exact subset_tsupport φ_z)).symm
        _ ≤ ∫⁻ _ in tsupport φ_z, (1 : ℝ≥0∞) ∂μ :=
            setLIntegral_mono' (isClosed_tsupport φ_z).measurableSet fun z _ => by
              change ‖b_z z‖ₑ ≤ 1
              rw [Real.enorm_of_nonneg b_z.nonneg, ENNReal.ofReal_le_one]
              exact b_z.le_one
        _ = μ (tsupport φ_z) := by simp
        _ < ⊤ := hfin
    have hpos_int : 0 < ∫ z, φ_z z ∂μ := by
      have hfin_b : μ (Metric.ball z₀ (δ_z / 4)) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]
          have h1 : ‖z - z₀‖ < δ_z / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          linarith [norm_sub_norm_le z z₀]) (hμ_fin_ball (‖z₀‖ + δ_z) (by positivity))).ne
      have hpos_r : 0 < μ.real (Metric.ball z₀ (δ_z / 4)) := ENNReal.toReal_pos hμ_ball_pos.ne' hfin_b
      calc (0 : ℝ) < μ.real (Metric.ball z₀ (δ_z / 4)) := hpos_r
        _ = ∫ _ in Metric.ball z₀ (δ_z / 4), (1 : ℝ) ∂μ := by simp
        _ = ∫ z in Metric.ball z₀ (δ_z / 4), φ_z z ∂μ :=
            setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz =>
              (b_z.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)).symm
        _ ≤ ∫ z, φ_z z ∂μ := setIntegral_le_integral hφz_int (Eventually.of_forall fun _ => b_z.nonneg)
    linarith
  -- Step 2b: Transfer `HasClassicalTripleJunction n (T ⁻¹' C)` to `HasClassicalTripleJunction n (A_e ⁻¹' C)`!
  have hTJ_Ae : HasClassicalTripleJunction n (A_e ⁻¹' C) := by
    rcases hTJ with ⟨L, k, v, hL_dim, hk3, hv_notL, hv_sep, hTC_eq⟩
    -- Show `L ⊔ Submodule.span ℝ {v 0, v 1, v 2} = ⊤` via 1D sign pigeonhole!
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    let i2 : Fin k := ⟨2, by omega⟩
    let S_sp : Submodule ℝ (Eu n) := L ⊔ Submodule.span ℝ ({v i0, v i1, v i2} : Set (Eu n))
    have hS_top : S_sp = ⊤ := by
      by_contra hne
      have hlt : Module.finrank ℝ S_sp < n := by
        have hle : Module.finrank ℝ S_sp ≤ n := by
          have := Submodule.finrank_le S_sp; simpa using this
        rcases hle.eq_or_lt with heq | hlt
        · exfalso; apply hne
          exact Submodule.eq_top_of_finrank_eq (by simpa using heq)
        · exact hlt
      have hge : n - 1 ≤ Module.finrank ℝ S_sp := by
        have hL_lt : L < S_sp := lt_of_le_of_ne le_sup_left fun hEq =>
          hv_notL i0 (hEq ▸ Submodule.mem_sup_right (Submodule.subset_span (by simp)))
        have h1 := Submodule.finrank_lt_finrank_of_lt hL_lt
        omega
      have hS_dim : Module.finrank ℝ S_sp = n - 1 := by omega
      have hSL_dim : Module.finrank ℝ (S_sp ⊓ Lᗮ : Submodule ℝ (Eu n)) = 1 := by
        have hsup : L ⊔ (S_sp ⊓ Lᗮ) = S_sp := by
          refine le_antisymm (sup_le le_sup_left inf_le_left) fun y hy => ?_
          have hsp : y = L.starProjection y + (y - L.starProjection y) := by abel
          rw [hsp]
          exact Submodule.add_mem_sup (Submodule.coe_mem _)
            ⟨S_sp.sub_mem hy (Submodule.mem_sup_left (L.starProjection_apply_mem y)),
              Submodule.sub_starProjection_mem_orthogonal y⟩
        have hinf : L ⊓ (S_sp ⊓ Lᗮ) = ⊥ := by
          rw [eq_bot_iff]; intro y ⟨hyL, _, hyO⟩
          exact inner_self_eq_zero.mp ((L.mem_orthogonal y).mp hyO y hyL)
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq L (S_sp ⊓ Lᗮ)
        rw [hsup, hinf, finrank_bot, add_zero, hL_dim, hS_dim] at hadd; omega
      let b1 := stdOrthonormalBasis ℝ (S_sp ⊓ Lᗮ : Submodule ℝ (Eu n))
      let e_H : Eu n := (b1 ⟨0, by omega⟩ : Eu n)
      let c_i : Fin k → ℝ := fun i => inner ℝ e_H (v i - L.starProjection (v i))
      have hv_in_S : ∀ i ∈ ({i0, i1, i2} : Finset (Fin k)), v i ∈ S_sp := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;>
          exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
      have hv_dec : ∀ i ∈ ({i0, i1, i2} : Finset (Fin k)), v i - L.starProjection (v i) = c_i i • e_H := fun i hi => by
        have hmem : v i - L.starProjection (v i) ∈ (S_sp ⊓ Lᗮ : Submodule ℝ (Eu n)) :=
          ⟨S_sp.sub_mem (hv_in_S i hi) (Submodule.mem_sup_left (L.starProjection_apply_mem (v i))),
            Submodule.sub_starProjection_mem_orthogonal (v i)⟩
        have hval := congrArg Subtype.val (b1.sum_repr ⟨v i - L.starProjection (v i), hmem⟩).symm
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, OrthonormalBasis.repr_apply_apply] at hval
        have huniq : ∀ j : Fin (Module.finrank ℝ (S_sp ⊓ Lᗮ : Submodule ℝ (Eu n))), j = ⟨0, by omega⟩ := fun j => Fin.ext (by omega)
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hne => (hne (huniq j)).elim) (fun h => (h (Finset.mem_univ _)).elim)] at hval
        exact hval
      have hc_ne : ∀ i ∈ ({i0, i1, i2} : Finset (Fin k)), c_i i ≠ 0 := fun i hi hc0 => hv_notL i (by
        have h1 := hv_dec i hi; rw [hc0, zero_smul, sub_eq_zero] at h1; rw [h1]; exact Submodule.coe_mem _)
      have hpair : ∃ i j : Fin k, i ∈ ({i0, i1, i2} : Finset (Fin k)) ∧ j ∈ ({i0, i1, i2} : Finset (Fin k)) ∧
          i ≠ j ∧ 0 < c_i i / c_i j := by
        rcases lt_or_gt_of_ne (hc_ne i0 (by simp)) with h0 | h0 <;>
        rcases lt_or_gt_of_ne (hc_ne i1 (by simp)) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (hc_ne i2 (by simp)) with h2 | h2
        · exact ⟨i0, i1, by simp, by simp, by simp [i0, i1], div_pos_of_neg_of_neg h0 h1⟩
        · exact ⟨i0, i1, by simp, by simp, by simp [i0, i1], div_pos_of_neg_of_neg h0 h1⟩
        · exact ⟨i0, i2, by simp, by simp, by simp [i0, i2], div_pos_of_neg_of_neg h0 h2⟩
        · exact ⟨i1, i2, by simp, by simp, by simp [i1, i2], div_pos h1 h2⟩
        · exact ⟨i1, i2, by simp, by simp, by simp [i1, i2], div_pos_of_neg_of_neg h1 h2⟩
        · exact ⟨i0, i2, by simp, by simp, by simp [i0, i2], div_pos h0 h2⟩
        · exact ⟨i0, i1, by simp, by simp, by simp [i0, i1], div_pos h0 h1⟩
        · exact ⟨i0, i1, by simp, by simp, by simp [i0, i1], div_pos h0 h1⟩
      rcases hpair with ⟨i, j, hi, hj, hij, ht_pos⟩
      apply hv_sep i j hij (c_i i / c_i j) ht_pos
      have h1 : v i = L.starProjection (v i) + c_i i • e_H := eq_add_of_sub_eq' (hv_dec i hi)
      have h2 : v j = L.starProjection (v j) + c_i j • e_H := eq_add_of_sub_eq' (hv_dec j hj)
      have heq : v i - (c_i i / c_i j) • v j =
          L.starProjection (v i) - (c_i i / c_i j) • L.starProjection (v j) := by
        conv_lhs => rw [h1, h2, smul_add, smul_smul, div_mul_cancel₀ _ (hc_ne j hj)]
        abel
      rw [heq]; exact L.sub_mem (Submodule.coe_mem _) (L.smul_mem _ (Submodule.coe_mem _))
    -- Every `w ∈ L` and `v i0, v i1, v i2` lies in `T ⁻¹' C`, hence `T` maps them into `C ⊆ range A_e`!
    have hrange_le : LinearMap.range T ≤ LinearMap.range A_e.toLinearMap := by
      rintro _ ⟨u, rfl⟩
      have hu : u ∈ S_sp := hS_top ▸ Submodule.mem_top
      have hL_in : ∀ w ∈ L, T w ∈ LinearMap.range A_e.toLinearMap := fun w hw => by
        have hmem : w ∈ T ⁻¹' C := by
          rw [hTC_eq]; exact mem_iUnion.mpr ⟨i0, w, 0, hw, le_rfl, by simp⟩
        exact hC_sub_Ae hmem
      have hv_in : ∀ i : Fin k, T (v i) ∈ LinearMap.range A_e.toLinearMap := fun i => by
        have hmem : v i ∈ T ⁻¹' C := by
          rw [hTC_eq]; exact mem_iUnion.mpr ⟨i, 0, 1, L.zero_mem, zero_le_one, by simp⟩
        exact hC_sub_Ae hmem
      have hsub_le : S_sp ≤ (LinearMap.range A_e.toLinearMap).comap T := by
        refine sup_le (fun w hw => hL_in w hw) (Submodule.span_le.mpr ?_)
        rintro z (rfl | rfl | rfl)
        · exact hv_in i0
        · exact hv_in i1
        · exact hv_in i2
      exact hsub_le hu
    have hrange_eq : LinearMap.range T = LinearMap.range A_e.toLinearMap :=
      Submodule.eq_of_le_of_finrank_eq hrange_le (by
        rw [LinearMap.finrank_range_of_inj hT_inj, LinearMap.finrank_range_of_inj hAe_inj])
    -- Build the linear equivalence `E : Eu n ≃ₗ[ℝ] Eu n` with `A_e (E u) = T u`!
    let eT : Eu n ≃ₗ[ℝ] LinearMap.range T := LinearEquiv.ofInjective T hT_inj
    let eA : Eu n ≃ₗ[ℝ] LinearMap.range A_e.toLinearMap := LinearEquiv.ofInjective A_e.toLinearMap hAe_inj
    let E : Eu n ≃ₗ[ℝ] Eu n := eT.trans ((LinearEquiv.ofEq _ _ hrange_eq).trans eA.symm)
    have hAE : ∀ u : Eu n, A_e (E u) = T u := fun u => by
      have h1 := congrArg Subtype.val (eA.apply_symm_apply (LinearEquiv.ofEq _ _ hrange_eq (eT u)))
      exact h1
    refine ⟨L.map E.toLinearMap, k, fun i => E (v i), ?_, hk3, ?_, ?_, ?_⟩
    · have h1 : L.map E.toLinearMap = LinearMap.range (E.toLinearMap.domRestrict L) := by
        ext w; simp [Submodule.mem_map, LinearMap.mem_range]
      rw [h1, LinearMap.finrank_range_of_inj (fun a b hab => Subtype.ext (E.injective (by simpa using hab))), hL_dim]
    · intro i ⟨w, hwL, hwe⟩; exact hv_notL i (E.injective hwe ▸ hwL)
    · intro i j hij t ht ⟨w, hwL, hwe⟩
      apply hv_sep i j hij t ht
      have h1 : E (v i - t • v j) = E w := by
        rw [map_sub, map_smul]
        exact hwe.symm
      exact (E.injective h1).symm ▸ hwL
    · ext z; constructor
      · intro hz
        have h1 : E.symm z ∈ T ⁻¹' C := by
          change T (E.symm z) ∈ C
          rw [← hAE, E.apply_symm_apply]; exact hz
        rw [hTC_eq] at h1
        rcases mem_iUnion.mp h1 with ⟨i, w, t, hwL, ht0, hze⟩
        refine mem_iUnion.mpr ⟨i, E w, t, ⟨w, hwL, rfl⟩, ht0, ?_⟩
        have := congrArg E hze
        simpa [map_add, map_smul] using this
      · intro hz
        rcases mem_iUnion.mp hz with ⟨i, _, t, ⟨w, hwL, rfl⟩, ht0, rfl⟩
        change A_e (E w + t • E (v i)) ∈ C
        rw [← map_smul, ← map_add, hAE]
        have hmem : w + t • v i ∈ T ⁻¹' C := by
          rw [hTC_eq]; exact mem_iUnion.mpr ⟨i, w, t, hwL, ht0, rfl⟩
        exact hmem
  exact ⟨hμ_fin_ball, hTJ_Ae⟩

end MinimalEquidistribution
