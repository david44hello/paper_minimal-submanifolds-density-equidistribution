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

set_option maxHeartbeats 1200000 in
/-- Transfer asymptotic ball masses on an interval to a weak limit of torus blowups.
The two inequalities use smooth cutoffs above and below the indicator. -/
theorem blowup_ball_mass_limit {n : ℕ} {M : ClosedManifold n} [ConnectedSpace M]
    (g : SymTensor n M) (hg : g ∈ Met n M) (x : M)
    {ψ : Eu n → M} (hψ_sm : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    (hψ_0 : ψ 0 = x)
    (hψ_iso : ∀ u v : Eu n,
      g.1 (ψ 0) (mfderiv (𝓡 n) (𝓡 n) ψ 0 u) (mfderiv (𝓡 n) (𝓡 n) ψ 0 v) = inner ℝ u v)
    {ρ : ℕ → ℝ} (hρ_pos : ∀ j, 0 < ρ j) (hρ_lim : Tendsto ρ atTop (𝓝 0))
    {φ_sub : ℕ → ℕ} (hφ_mono : StrictMono φ_sub)
    (V : Measure (Plane n M)) {Θ₀ : ℝ}
    (hΘ₀_lim : Tendsto (fun r : ℝ => r⁻¹ ^ (n - 1) * (varifoldWeight V).real
      (geodesicBall g x r)) (𝓝[>] 0) (𝓝 Θ₀)) :
    let TMan := TorusN.toClosedManifold n
    ∀ (M_seq : ℕ → Measure (Plane n M)) (W : Measure (Plane n TMan))
        (hM_fin : ∀ j, M_seq j univ ≠ ⊤)
        (hWm : IsMVarifold (n - 1) W)
        (hWtend : VarifoldTendsto (fun j => blowupVarifold (n - 1) ψ (ρ (φ_sub j)) (M_seq j)) W)
        (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 4)
        (heq_ball : ∀ r_sc : ℝ, a < r_sc → r_sc < b →
          ∀ᶠ j in atTop, (varifoldWeight (M_seq j)).real (geodesicBall g x (r_sc * ρ (φ_sub j))) =
            (varifoldWeight V).real (geodesicBall g x (r_sc * ρ (φ_sub j)))),
        ∀ σ : ℝ, a < σ → σ < b →
          varifoldWeight W (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) =
            ENNReal.ofReal (Θ₀ * σ ^ (n - 1)) := by
  intro TMan
  intro M_seq W hM_fin hWm hWtend a b ha hb heq_ball σ hσa hσb
  have hW_fin : varifoldWeight W (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) ≠ ⊤ := by
    rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable
      (TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by linarith))).measurableSet]
    exact ne_top_of_le_ne_top hWm.1 (measure_mono (subset_univ _))
  rw [← ENNReal.ofReal_toReal hW_fin]
  congr 1
  change (varifoldWeight W).real (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) = Θ₀ * σ ^ (n - 1)
  have : IsFiniteMeasure (varifoldWeight W) := ⟨by
    rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
    exact hWm.1.lt_top⟩
  have hσ_pos : 0 < σ := lt_of_le_of_lt ha hσa
  have hle : (varifoldWeight W).real (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) ≤ Θ₀ * σ ^ (n - 1) := by
    refine le_of_forall_pos_le_add fun ε_tot hεtot => ?_
    have hex_δ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < 1 / 4 ∧ (1 + 2 * δ₁) * σ < b ∧
        (1 + 2 * δ₁) ^ (n - 1) * (Θ₀ * σ ^ (n - 1)) ≤ Θ₀ * σ ^ (n - 1) + ε_tot := by
      have hc : ContinuousAt (fun t : ℝ => (1 + 2 * t) ^ (n - 1) * (Θ₀ * σ ^ (n - 1))) 0 :=
        (((continuous_const.add (continuous_const.mul continuous_id)).pow (n - 1)).mul continuous_const).continuousAt
      obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.continuousAt_iff.mp hc ε_tot hεtot
      let δ₁ := min (min (r₁ / 2) (1 / 8)) ((b - σ) / (4 * σ))
      refine ⟨δ₁, lt_min (lt_min (by positivity) (by norm_num)) (div_pos (by linarith) (by positivity)),
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num),
        by
          have h1 : δ₁ ≤ (b - σ) / (4 * σ) := min_le_right _ _
          have h2 : 4 * σ * δ₁ ≤ b - σ := by rwa [le_div_iff₀ (by positivity), mul_comm] at h1
          linarith, ?_⟩
      have h1 := hr₁_bd (show dist δ₁ 0 < r₁ by
        rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (lt_min (by positivity) (by norm_num)) (div_pos (by linarith) (by positivity)))]
        exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr₁))
      rw [Real.dist_eq] at h1; simp only [mul_zero, add_zero, one_pow, one_mul] at h1
      linarith [(abs_lt.mp h1).2]
    rcases hex_δ with ⟨δ₁, hδ₁_pos, hδ₁_lt, hδ₁_b, hδ₁_eps⟩
    obtain ⟨δ_c, hδc_pos, _, hδc_balls⟩ :=
      riemDist_near_orthonormal_chart g hg x hψ_sm hψ_emb hψ_inj hψ_0 hψ_iso (half_pos hδ₁_pos) (by linarith)
    let b_u : ContDiffBump (0 : Eu n) := ⟨σ, (1 + δ₁) * σ, hσ_pos, by nlinarith⟩
    let φ_u : TMan → ℝ := fun p => if p ∈ TorusN.torusOpen n then b_u (TorusN.torusLog n p) else 0
    have hφu_cont : Continuous φ_u := by
      rw [continuous_iff_continuousAt]; intro p₀
      by_cases hp₀ : p₀ ∈ TorusN.torusExp n '' Metric.ball (0 : Eu n) 5
      · have hopen : IsOpen (TorusN.torusExp n '' Metric.ball (0 : Eu n) 5) :=
          TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
        have hsub : TorusN.torusExp n '' Metric.ball (0 : Eu n) 5 ⊆ TorusN.torusOpen n := by
          rintro _ ⟨z, hz, rfl⟩
          exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
        have hc : ContinuousAt (fun p => b_u (TorusN.torusLog n p)) p₀ :=
          b_u.continuous.continuousAt.comp
            (((TorusN.contMDiffOn_torusLog n).continuousOn.continuousAt
              ((TorusN.isOpen_torusOpen n).mem_nhds (hsub hp₀))))
        refine hc.congr ?_
        filter_upwards [hopen.mem_nhds hp₀] with p hp; simp [φ_u, hsub hp]
      · have hcl : IsClosed (TorusN.torusExp n '' Metric.closedBall (0 : Eu n) ((1 + δ₁) * σ)) :=
          ((isCompact_closedBall (0 : Eu n) _).image (TorusN.contMDiff_torusExp n).continuous).isClosed
        have hnot : p₀ ∉ TorusN.torusExp n '' Metric.closedBall (0 : Eu n) ((1 + δ₁) * σ) := by
          rintro ⟨z, hz, rfl⟩
          exact hp₀ ⟨z, Metric.closedBall_subset_ball (by nlinarith) hz, rfl⟩
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with p hp
        by_cases hpo : p ∈ TorusN.torusOpen n
        · simp only [φ_u, hpo, ↓reduceIte]
          symm; refine b_u.zero_of_le_dist ?_
          by_contra hlt; push Not at hlt
          exact hp ⟨TorusN.torusLog n p, by simpa [Metric.mem_closedBall] using hlt.le, TorusN.torusExp_torusLog hpo⟩
        · simp [φ_u, hpo]
    let f_u : BoundedContinuousFunction (Plane n TMan) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun Q => φ_u Q.pt, hφu_cont.comp continuous_plane_pt⟩
    have hlim_u := hWtend f_u
    have hW_le_int : (varifoldWeight W).real (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) ≤ ∫ Q, f_u Q ∂W := by
      change _ ≤ ∫ Q, φ_u Q.pt ∂W
      rw [← integral_map continuous_plane_pt.measurable.aemeasurable hφu_cont.aestronglyMeasurable]
      change (varifoldWeight W).real (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) ≤ ∫ p, φ_u p ∂(varifoldWeight W)
      calc (varifoldWeight W).real (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ)
          = ∫ _ in TorusN.torusExp n '' Metric.ball (0 : Eu n) σ, (1 : ℝ) ∂(varifoldWeight W) := by simp
        _ = ∫ p in TorusN.torusExp n '' Metric.ball (0 : Eu n) σ, φ_u p ∂(varifoldWeight W) :=
            setIntegral_congr_fun
              (TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by linarith))).measurableSet
              fun p ⟨z, hz, hze⟩ => by
                rw [← hze]; have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by linarith) hz
                simp [φ_u, TorusN.torusExp_mem_torusOpen hz6, TorusN.torusLog_torusExp hz6,
                  b_u.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
        _ ≤ ∫ p, φ_u p ∂(varifoldWeight W) :=
            setIntegral_le_integral (hφu_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (Eventually.of_forall fun p => by dsimp only [φ_u]; split_ifs; exact b_u.nonneg; exact le_rfl)
    let r_up : ℝ := (1 + 2 * δ₁) * σ
    have hrup_gt : a < r_up := by dsimp only [r_up]; nlinarith
    have hrup_lt : r_up < b := hδ₁_b
    have hlim_V : Tendsto (fun j => (ρ (φ_sub j))⁻¹ ^ (n - 1) *
        (varifoldWeight V).real (geodesicBall g x (r_up * ρ (φ_sub j)))) atTop
        (𝓝 (r_up ^ (n - 1) * Θ₀)) := by
      have hpos_r : 0 < r_up := lt_of_le_of_lt ha hrup_gt
      have hsc : Tendsto (fun j => r_up * ρ (φ_sub j)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (hρ_lim.comp hφ_mono.tendsto_atTop).const_mul r_up)
          (Eventually.of_forall fun j => mul_pos hpos_r (hρ_pos _))
      have h1 := (hΘ₀_lim.comp hsc).const_mul (r_up ^ (n - 1))
      refine h1.congr fun j => ?_
      simp only [Function.comp_apply, mul_inv, mul_pow]
      rw [← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos_r.ne', one_pow, one_mul]
    have hseq_le : ∀ᶠ j in atTop,
        ∫ Q, f_u Q ∂(blowupVarifold (n - 1) ψ (ρ (φ_sub j)) (M_seq j)) ≤
          (ρ (φ_sub j))⁻¹ ^ (n - 1) * (varifoldWeight V).real (geodesicBall g x (r_up * ρ (φ_sub j))) := by
      have hρ_sub_lim : Tendsto (fun j => ρ (φ_sub j)) atTop (𝓝 0) := hρ_lim.comp hφ_mono.tendsto_atTop
      filter_upwards [heq_ball r_up hrup_gt hrup_lt,
        hρ_sub_lim (Iio_mem_nhds (div_pos hδc_pos (by positivity : (0 : ℝ) < (1 + δ₁) * σ)))] with j hj_eq hj_δ
      have hρj_pos : 0 < ρ (φ_sub j) := hρ_pos (φ_sub j)
      have hsub_ball : ψ '' Metric.ball (0 : Eu n) ((1 + δ₁) * σ * ρ (φ_sub j)) ⊆
          geodesicBall g x (r_up * ρ (φ_sub j)) := by
        have h1 := (hδc_balls ((1 + δ₁) * σ * ρ (φ_sub j)) (by positivity)
          (by have hlt : ρ (φ_sub j) < δ_c / ((1 + δ₁) * σ) := hj_δ; rwa [lt_div_iff₀ (by positivity), mul_comm] at hlt)).2
        refine h1.trans fun y hy => lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal ?_)
        -- Use half the tolerance in the chart so the product of the two errors fits.
        dsimp only [r_up]
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by nlinarith) hσ_pos.le) hρj_pos.le
      change ∫ Q, φ_u Q.pt ∂(blowupVarifold (n - 1) ψ (ρ (φ_sub j)) (M_seq j)) ≤ _
      rw [← integral_map continuous_plane_pt.measurable.aemeasurable hφu_cont.aestronglyMeasurable]
      change ∫ p, φ_u p ∂(varifoldWeight (blowupVarifold (n - 1) ψ (ρ (φ_sub j)) (M_seq j))) ≤ _
      rw [integral_varifoldWeight_blowupVarifold hψ_sm hψ_emb hψ_inj hρj_pos φ_u hφu_cont, ← hj_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : IsFiniteMeasure (varifoldWeight (M_seq j)) := ⟨by
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
        exact (hM_fin j).lt_top⟩
      have hopenM : IsOpen (blowupBallM ψ (ρ (φ_sub j))) := hψ_emb.isOpenMap _ Metric.isOpen_ball
      have hsubR : blowupBallM ψ (ρ (φ_sub j)) ⊆ range ψ := by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
      have hpt_le : ∀ y ∈ blowupBallM ψ (ρ (φ_sub j)),
          φ_u (blowupMap ψ (ρ (φ_sub j)) y) ≤ (geodesicBall g x (r_up * ρ (φ_sub j))).indicator 1 y := by
        rintro _ ⟨w, hw, rfl⟩
        have hwn : ‖w‖ < (9 / 2 : ℝ) * ρ (φ_sub j) := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have hz_ball : (ρ (φ_sub j))⁻¹ • w ∈ Metric.ball (0 : Eu n) 6 := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρj_pos),
            inv_mul_lt_iff₀ hρj_pos]
          linarith
        have hb_val : blowupMap ψ (ρ (φ_sub j)) (ψ w) = TorusN.torusExp n ((ρ (φ_sub j))⁻¹ • w) := by
          simp only [blowupMap, Function.leftInverse_invFun hψ_emb.injective w]
        rw [hb_val]
        simp only [φ_u, TorusN.torusExp_mem_torusOpen hz_ball, ↓reduceIte, TorusN.torusLog_torusExp hz_ball]
        by_cases hlt : ‖(ρ (φ_sub j))⁻¹ • w‖ < (1 + δ₁) * σ
        · have hw_in : ψ w ∈ geodesicBall g x (r_up * ρ (φ_sub j)) := by
            refine hsub_ball ⟨w, ?_, rfl⟩
            rw [Metric.mem_ball, dist_zero_right]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρj_pos),
              inv_mul_lt_iff₀ hρj_pos] at hlt
            linarith
          rw [Set.indicator_of_mem hw_in, Pi.one_apply]
          exact b_u.le_one
        · push Not at hlt
          have h0 : b_u ((ρ (φ_sub j))⁻¹ • w) = 0 := b_u.zero_of_le_dist (by simpa [dist_zero_right] using hlt)
          rw [h0]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hint_l : IntegrableOn (fun y => φ_u (blowupMap ψ (ρ (φ_sub j)) y))
          (blowupBallM ψ (ρ (φ_sub j))) (varifoldWeight (M_seq j)) :=
        Integrable.mono' (integrable_const (1 : ℝ))
          ((hφu_cont.comp_continuousOn ((contMDiffOn_blowupMap hψ_sm hψ_emb hψ_inj _).continuousOn.mono hsubR)).aestronglyMeasurable
            hopenM.measurableSet)
          (Eventually.of_forall fun y => by
            dsimp only [φ_u]; split_ifs
            · rw [Real.norm_eq_abs, abs_of_nonneg b_u.nonneg]; exact b_u.le_one
            · simp)
      have hint_r : Integrable ((geodesicBall g x (r_up * ρ (φ_sub j))).indicator (fun _ => (1 : ℝ)))
          (varifoldWeight (M_seq j)) :=
        (integrable_const (1 : ℝ)).indicator (isOpen_geodesicBall g x _).measurableSet
      calc ∫ y in blowupBallM ψ (ρ (φ_sub j)), φ_u (blowupMap ψ (ρ (φ_sub j)) y) ∂(varifoldWeight (M_seq j))
          ≤ ∫ y in blowupBallM ψ (ρ (φ_sub j)),
              (geodesicBall g x (r_up * ρ (φ_sub j))).indicator (fun _ => (1 : ℝ)) y ∂(varifoldWeight (M_seq j)) :=
            setIntegral_mono_on hint_l hint_r.integrableOn hopenM.measurableSet hpt_le
        _ ≤ ∫ y, (geodesicBall g x (r_up * ρ (φ_sub j))).indicator (fun _ => (1 : ℝ)) y ∂(varifoldWeight (M_seq j)) :=
            setIntegral_le_integral hint_r (Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        _ = (varifoldWeight (M_seq j)).real (geodesicBall g x (r_up * ρ (φ_sub j))) := by
            rw [integral_indicator (isOpen_geodesicBall g x _).measurableSet]; simp
    have hlim_le := le_of_tendsto_of_tendsto hlim_u hlim_V hseq_le
    have hmul : r_up ^ (n - 1) * Θ₀ = (1 + 2 * δ₁) ^ (n - 1) * (Θ₀ * σ ^ (n - 1)) := by
      dsimp only [r_up]; rw [mul_pow]; ring
    linarith
  have hge : Θ₀ * σ ^ (n - 1) ≤ (varifoldWeight W).real (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) := by
    refine le_of_forall_pos_le_add fun ε_tot hεtot => ?_
    have hex_δ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < 1 / 4 ∧ a < (1 - 2 * δ₁) * σ ∧
        Θ₀ * σ ^ (n - 1) ≤ (1 - 2 * δ₁) ^ (n - 1) * (Θ₀ * σ ^ (n - 1)) + ε_tot := by
      have hc : ContinuousAt (fun t : ℝ => (1 - 2 * t) ^ (n - 1) * (Θ₀ * σ ^ (n - 1))) 0 :=
        (((continuous_const.sub (continuous_const.mul continuous_id)).pow (n - 1)).mul continuous_const).continuousAt
      obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.continuousAt_iff.mp hc ε_tot hεtot
      let δ₁ := min (min (r₁ / 2) (1 / 8)) ((σ - a) / (4 * σ))
      refine ⟨δ₁, lt_min (lt_min (by positivity) (by norm_num)) (div_pos (by linarith) (by positivity)),
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num),
        by
          have h1 : δ₁ ≤ (σ - a) / (4 * σ) := min_le_right _ _
          have h2 : 4 * σ * δ₁ ≤ σ - a := by rwa [le_div_iff₀ (by positivity), mul_comm] at h1
          linarith, ?_⟩
      have h1 := hr₁_bd (show dist δ₁ 0 < r₁ by
        rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (lt_min (by positivity) (by norm_num)) (div_pos (by linarith) (by positivity)))]
        exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr₁))
      rw [Real.dist_eq] at h1; simp only [mul_zero, sub_zero, one_pow, one_mul] at h1
      linarith [(abs_lt.mp h1).1]
    rcases hex_δ with ⟨δ₁, hδ₁_pos, hδ₁_lt, hδ₁_a, hδ₁_eps⟩
    obtain ⟨δ_c, hδc_pos, _, hδc_balls⟩ :=
      riemDist_near_orthonormal_chart g hg x hψ_sm hψ_emb hψ_inj hψ_0 hψ_iso hδ₁_pos (by linarith)
    let b_l : ContDiffBump (0 : Eu n) := ⟨(1 - δ₁) * σ, σ, by nlinarith, by nlinarith⟩
    let φ_l : TMan → ℝ := fun p => if p ∈ TorusN.torusOpen n then b_l (TorusN.torusLog n p) else 0
    have hφl_cont : Continuous φ_l := by
      rw [continuous_iff_continuousAt]; intro p₀
      by_cases hp₀ : p₀ ∈ TorusN.torusExp n '' Metric.ball (0 : Eu n) 5
      · have hopen : IsOpen (TorusN.torusExp n '' Metric.ball (0 : Eu n) 5) :=
          TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
        have hsub : TorusN.torusExp n '' Metric.ball (0 : Eu n) 5 ⊆ TorusN.torusOpen n := by
          rintro _ ⟨z, hz, rfl⟩
          exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
        have hc : ContinuousAt (fun p => b_l (TorusN.torusLog n p)) p₀ :=
          b_l.continuous.continuousAt.comp
            (((TorusN.contMDiffOn_torusLog n).continuousOn.continuousAt
              ((TorusN.isOpen_torusOpen n).mem_nhds (hsub hp₀))))
        refine hc.congr ?_
        filter_upwards [hopen.mem_nhds hp₀] with p hp; simp [φ_l, hsub hp]
      · have hcl : IsClosed (TorusN.torusExp n '' Metric.closedBall (0 : Eu n) σ) :=
          ((isCompact_closedBall (0 : Eu n) σ).image (TorusN.contMDiff_torusExp n).continuous).isClosed
        have hnot : p₀ ∉ TorusN.torusExp n '' Metric.closedBall (0 : Eu n) σ := by
          rintro ⟨z, hz, rfl⟩
          exact hp₀ ⟨z, Metric.closedBall_subset_ball (by linarith) hz, rfl⟩
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with p hp
        by_cases hpo : p ∈ TorusN.torusOpen n
        · simp only [φ_l, hpo, ↓reduceIte]
          symm; refine b_l.zero_of_le_dist ?_
          by_contra hlt; push Not at hlt
          exact hp ⟨TorusN.torusLog n p, by simpa [Metric.mem_closedBall] using hlt.le, TorusN.torusExp_torusLog hpo⟩
        · simp [φ_l, hpo]
    let f_l : BoundedContinuousFunction (Plane n TMan) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun Q => φ_l Q.pt, hφl_cont.comp continuous_plane_pt⟩
    have hlim_l := hWtend f_l
    have hint_le_W : ∫ Q, f_l Q ∂W ≤ (varifoldWeight W).real (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) := by
      change ∫ Q, φ_l Q.pt ∂W ≤ _
      rw [← integral_map continuous_plane_pt.measurable.aemeasurable hφl_cont.aestronglyMeasurable]
      change ∫ p, φ_l p ∂(varifoldWeight W) ≤ (varifoldWeight W).real (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ)
      have hball_open := TorusN.isOpen_torusExp_image (U := Metric.ball (0 : Eu n) σ) Metric.isOpen_ball (Metric.ball_subset_ball (by linarith : σ ≤ 6))
      have hle_ind : ∀ p : TMan, φ_l p ≤ (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ).indicator 1 p := fun p => by
        by_cases hp : p ∈ TorusN.torusExp n '' Metric.ball (0 : Eu n) σ
        · rw [Set.indicator_of_mem hp, Pi.one_apply]
          dsimp only [φ_l]; split_ifs; exact b_l.le_one; exact zero_le_one
        · rw [Set.indicator_of_notMem hp]
          by_cases hpo : p ∈ TorusN.torusOpen n
          · simp only [φ_l, hpo, ↓reduceIte]
            have h0 : b_l (TorusN.torusLog n p) = 0 := b_l.zero_of_le_dist (by
              by_contra hlt; push Not at hlt
              exact hp ⟨TorusN.torusLog n p, by simpa [Metric.mem_ball] using hlt, TorusN.torusExp_torusLog hpo⟩)
            rw [h0]
          · simp [φ_l, hpo]
      calc ∫ p, φ_l p ∂(varifoldWeight W)
          ≤ ∫ p, (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ).indicator (fun _ => (1 : ℝ)) p ∂(varifoldWeight W) :=
            integral_mono (hφl_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              ((integrable_const (1 : ℝ)).indicator hball_open.measurableSet) hle_ind
        _ = (varifoldWeight W).real (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) := by
            rw [integral_indicator hball_open.measurableSet]; simp
    let r_lo : ℝ := (1 - 2 * δ₁) * σ
    have hrlo_gt : a < r_lo := hδ₁_a
    have hrlo_lt : r_lo < b := by dsimp only [r_lo]; nlinarith
    have hlim_V : Tendsto (fun j => (ρ (φ_sub j))⁻¹ ^ (n - 1) *
        (varifoldWeight V).real (geodesicBall g x (r_lo * ρ (φ_sub j)))) atTop
        (𝓝 (r_lo ^ (n - 1) * Θ₀)) := by
      have hpos_r : 0 < r_lo := lt_of_le_of_lt ha hrlo_gt
      have hsc : Tendsto (fun j => r_lo * ρ (φ_sub j)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (hρ_lim.comp hφ_mono.tendsto_atTop).const_mul r_lo)
          (Eventually.of_forall fun j => mul_pos hpos_r (hρ_pos _))
      have h1 := (hΘ₀_lim.comp hsc).const_mul (r_lo ^ (n - 1))
      refine h1.congr fun j => ?_
      simp only [Function.comp_apply, mul_inv, mul_pow]
      rw [← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos_r.ne', one_pow, one_mul]
    have hseq_ge : ∀ᶠ j in atTop,
        (ρ (φ_sub j))⁻¹ ^ (n - 1) * (varifoldWeight V).real (geodesicBall g x (r_lo * ρ (φ_sub j))) ≤
          ∫ Q, f_l Q ∂(blowupVarifold (n - 1) ψ (ρ (φ_sub j)) (M_seq j)) := by
      have hρ_sub_lim : Tendsto (fun j => ρ (φ_sub j)) atTop (𝓝 0) := hρ_lim.comp hφ_mono.tendsto_atTop
      filter_upwards [heq_ball r_lo hrlo_gt hrlo_lt,
        hρ_sub_lim (Iio_mem_nhds (div_pos hδc_pos (mul_pos (by linarith : 0 < 1 - δ₁) hσ_pos)))] with j hj_eq hj_δ
      have hρj_pos : 0 < ρ (φ_sub j) := hρ_pos (φ_sub j)
      have hsub_ball : geodesicBall g x (r_lo * ρ (φ_sub j)) ⊆
          ψ '' Metric.ball (0 : Eu n) ((1 - δ₁) * σ * ρ (φ_sub j)) := by
        have h1 := (hδc_balls ((1 - δ₁) * σ * ρ (φ_sub j)) (by nlinarith)
          (by have hlt : ρ (φ_sub j) < δ_c / ((1 - δ₁) * σ) := hj_δ; rwa [lt_div_iff₀ (by nlinarith), mul_comm] at hlt)).1
        intro y hy
        apply h1
        refine lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal ?_)
        dsimp only [r_lo]
        rw [← mul_assoc (1 - δ₁), ← mul_assoc (1 - δ₁)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg δ₁]) hσ_pos.le) hρj_pos.le
      have hball_sub_BM : geodesicBall g x (r_lo * ρ (φ_sub j)) ⊆ blowupBallM ψ (ρ (φ_sub j)) :=
        hsub_ball.trans (image_mono (Metric.ball_subset_ball (by nlinarith)))
      change _ ≤ ∫ Q, φ_l Q.pt ∂(blowupVarifold (n - 1) ψ (ρ (φ_sub j)) (M_seq j))
      rw [← integral_map continuous_plane_pt.measurable.aemeasurable hφl_cont.aestronglyMeasurable]
      change _ ≤ ∫ p, φ_l p ∂(varifoldWeight (blowupVarifold (n - 1) ψ (ρ (φ_sub j)) (M_seq j)))
      rw [integral_varifoldWeight_blowupVarifold hψ_sm hψ_emb hψ_inj hρj_pos φ_l hφl_cont, ← hj_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : IsFiniteMeasure (varifoldWeight (M_seq j)) := ⟨by
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
        exact (hM_fin j).lt_top⟩
      have hopenM : IsOpen (blowupBallM ψ (ρ (φ_sub j))) := hψ_emb.isOpenMap _ Metric.isOpen_ball
      have hsubR : blowupBallM ψ (ρ (φ_sub j)) ⊆ range ψ := by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
      have hint_r : IntegrableOn (fun y => φ_l (blowupMap ψ (ρ (φ_sub j)) y))
          (blowupBallM ψ (ρ (φ_sub j))) (varifoldWeight (M_seq j)) :=
        Integrable.mono' (integrable_const (1 : ℝ))
          ((hφl_cont.comp_continuousOn ((contMDiffOn_blowupMap hψ_sm hψ_emb hψ_inj _).continuousOn.mono hsubR)).aestronglyMeasurable
            hopenM.measurableSet)
          (Eventually.of_forall fun y => by
            dsimp only [φ_l]; split_ifs
            · rw [Real.norm_eq_abs, abs_of_nonneg b_l.nonneg]; exact b_l.le_one
            · simp)
      have hφl_one : ∀ y ∈ geodesicBall g x (r_lo * ρ (φ_sub j)), φ_l (blowupMap ψ (ρ (φ_sub j)) y) = 1 := fun y hy => by
        rcases hsub_ball hy with ⟨w, hw, rfl⟩
        have hwn : ‖w‖ < (1 - δ₁) * σ * ρ (φ_sub j) := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have hz_ball : (ρ (φ_sub j))⁻¹ • w ∈ Metric.ball (0 : Eu n) 6 := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρj_pos),
            inv_mul_lt_iff₀ hρj_pos]
          nlinarith
        have hb_val : blowupMap ψ (ρ (φ_sub j)) (ψ w) = TorusN.torusExp n ((ρ (φ_sub j))⁻¹ • w) := by
          simp only [blowupMap, Function.leftInverse_invFun hψ_emb.injective w]
        rw [hb_val]
        simp only [φ_l, TorusN.torusExp_mem_torusOpen hz_ball, ↓reduceIte, TorusN.torusLog_torusExp hz_ball]
        refine b_l.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρj_pos),
          inv_mul_le_iff₀ hρj_pos]
        linarith
      calc (varifoldWeight (M_seq j)).real (geodesicBall g x (r_lo * ρ (φ_sub j)))
          = ∫ _ in geodesicBall g x (r_lo * ρ (φ_sub j)), (1 : ℝ) ∂(varifoldWeight (M_seq j)) := by simp
        _ = ∫ y in geodesicBall g x (r_lo * ρ (φ_sub j)),
              φ_l (blowupMap ψ (ρ (φ_sub j)) y) ∂(varifoldWeight (M_seq j)) :=
            setIntegral_congr_fun (isOpen_geodesicBall g x _).measurableSet fun y hy => (hφl_one y hy).symm
        _ ≤ ∫ y in blowupBallM ψ (ρ (φ_sub j)),
              φ_l (blowupMap ψ (ρ (φ_sub j)) y) ∂(varifoldWeight (M_seq j)) :=
            setIntegral_mono_set hint_r
              (Eventually.of_forall fun y => by dsimp only [φ_l]; split_ifs; exact b_l.nonneg; exact le_rfl)
              (Eventually.of_forall hball_sub_BM)
    have hlim_ge := le_of_tendsto_of_tendsto hlim_V hlim_l hseq_ge
    have hmul : r_lo ^ (n - 1) * Θ₀ = (1 - 2 * δ₁) ^ (n - 1) * (Θ₀ * σ ^ (n - 1)) := by
      dsimp only [r_lo]; rw [mul_pow]; ring
    linarith
  exact le_antisymm hle hge

end MinimalEquidistribution
