/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
Version 1
-/
module

public import MinimalEquidistribution.Proofs.AlmostMinIntegrality

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Classical
open MeasureTheory Set Filter Bundle

namespace MinimalEquidistribution

open DistinctAreas

set_option maxHeartbeats 1100000 in
/-- A point in the ambient tangent support gives positive weight to the corresponding
bump function in the rescaled torus chart. -/
theorem positive_blowup_of_tangent_support {n : ℕ} {M : ClosedManifold n}
    (hn : 3 ≤ n) {x : M} {ψ : Eu n → M}
    (hψ_sm : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ) (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w)) (hψ_0 : ψ 0 = x)
    {V : Measure (Plane n M)} (hVm : IsMVarifold (n - 1) V)
    {ρ : ℕ → ℝ} (hρ_pos : ∀ j, 0 < ρ j) (hρ_lim : Tendsto ρ atTop (𝓝 0))
    {μ : Measure (Eu (canonicalAmbient M).N)}
    (hμ_fin_ball : ∀ R : ℝ, 0 < R → μ (Metric.closedBall 0 R) < ⊤)
    (hμ_tend : ∀ (φ : C(Eu (canonicalAmbient M).N, ℝ)), HasCompactSupport φ →
      Tendsto (fun j => (ρ j)⁻¹ ^ (n - 1) *
        ∫ y, φ ((ρ j)⁻¹ • ((canonicalAmbient M).e.1 y - (canonicalAmbient M).e.1 x))
          ∂(varifoldWeight V)) atTop (𝓝 (∫ z, φ z ∂μ)))
    {W₀ : Measure (Plane n (TorusN.toClosedManifold n))}
    (hW0_tend' : VarifoldTendsto (fun j => blowupVarifold (n - 1) ψ (ρ j) V) W₀)
    (z₀ : Eu n) (hhi : ‖z₀‖ < 3 / 2) {ε : ℝ} (hε_pos : 0 < ε)
    (hε2 : ε ≤ (3 / 2 - ‖z₀‖) / 2) :
    let A_M := canonicalAmbient M
    let A_e : Eu n →L[ℝ] Eu A_M.N := mfderiv (𝓡 n) (𝓡 A_M.N) (A_M.e.1 ∘ ψ) 0
    let b_z₀ : ContDiffBump z₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
    Function.Injective A_e →
    (∀ U : Set (Eu A_M.N), IsOpen U → A_e z₀ ∈ U → 0 < μ U) →
    tsupport b_z₀ ⊆ {z : Eu n | 3 / 4 < ‖z‖ ∧ ‖z‖ < 3 / 2} →
    0 < ∫ p in TorusN.torusExp n '' Metric.ball (0 : Eu n) 4,
      b_z₀ (TorusN.torusLog n p) ∂(varifoldWeight W₀) := by
  intro A_M A_e b_z₀ hAe_inj hz₀_in_C hbz₀_supp
  let TMan := TorusN.toClosedManifold n
  let U_T : Set TMan := TorusN.torusExp n '' Metric.ball (0 : Eu n) 4
  have hUT_open : IsOpen U_T :=
    TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
  let W0_seq : ℕ → Measure (Plane n TMan) := fun j => blowupVarifold (n - 1) ψ (ρ j) V
  -- Coercivity of `A_e`: `∃ c_A > 0, ∀ u, c_A * ‖u‖ ≤ ‖A_e u‖`!
  have hAe_coerc : ∃ c_A > 0, ∀ u : Eu n, c_A * ‖u‖ ≤ ‖A_e u‖ := by
    have hcomp_s : IsCompact (Metric.sphere (0 : Eu n) 1) := isCompact_sphere 0 1
    have hne_s : (Metric.sphere (0 : Eu n) 1).Nonempty :=
      ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp [PiLp.norm_single]⟩
    obtain ⟨u₀, hu₀_s, hu₀_min⟩ := hcomp_s.exists_isMinOn hne_s A_e.continuous.norm.continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h => by
      have : (1 : ℝ) = 0 := by simpa [Metric.mem_sphere, h] using hu₀_s
      norm_num at this
    refine ⟨‖A_e u₀‖, norm_pos_iff.mpr fun h0 => hu₀_ne (hAe_inj (by rw [h0, map_zero])), fun u => ?_⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hle : ‖A_e u₀‖ ≤ ‖A_e (‖u‖⁻¹ • u)‖ := hu₀_min (show (‖u‖⁻¹ • u) ∈ Metric.sphere (0 : Eu n) 1 by
        simp [norm_smul, inv_mul_cancel₀ hun.ne'])
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), le_inv_mul_iff₀ hun] at hle
      linarith
  rcases hAe_coerc with ⟨c_A, hcA_pos, hAe_lb⟩
  -- Ambient bump `b_amb` centered at `A_e z₀` of radius `c_A * ε / 8`!
  let r_a : ℝ := c_A * ε / 8
  have hra_pos : 0 < r_a := by positivity
  let b_amb : ContDiffBump (A_e z₀) := ⟨r_a / 2, r_a, by positivity, by linarith⟩
  let φ_amb : C(Eu A_M.N, ℝ) := ⟨b_amb, b_amb.continuous⟩
  have hμ_pos_ball : 0 < μ (Metric.ball (A_e z₀) (r_a / 2)) := by
    exact hz₀_in_C _ Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
  have hμ_fin_amb := hμ_fin_ball (‖A_e z₀‖ + r_a + 1) (by positivity)
  have hφamb_int : Integrable φ_amb μ := by
    have hsub : tsupport φ_amb ⊆ Metric.closedBall (0 : Eu A_M.N) (‖A_e z₀‖ + r_a + 1) := fun z hz => by
      change z ∈ tsupport b_amb at hz
      rw [b_amb.tsupport_eq, Metric.mem_closedBall, dist_eq_norm] at hz
      have h1 : ‖z - A_e z₀‖ ≤ r_a := hz
      rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_sub_norm_le z (A_e z₀)]
    refine ⟨φ_amb.continuous.aestronglyMeasurable, ?_⟩
    calc ∫⁻ z, ‖φ_amb z‖ₑ ∂μ
        = ∫⁻ z in tsupport φ_amb, ‖φ_amb z‖ₑ ∂μ := (setLIntegral_eq_of_support_subset (f := fun z => ‖φ_amb z‖ₑ) (s := tsupport φ_amb)
            (by rw [Function.support_enorm]; exact subset_tsupport φ_amb)).symm
      _ ≤ ∫⁻ _ in tsupport φ_amb, (1 : ℝ≥0∞) ∂μ :=
          setLIntegral_mono' (isClosed_tsupport φ_amb).measurableSet fun z _ => by
            change ‖b_amb z‖ₑ ≤ 1
            rw [Real.enorm_of_nonneg b_amb.nonneg, ENNReal.ofReal_le_one]
            exact b_amb.le_one
      _ = μ (tsupport φ_amb) := by simp
      _ < ⊤ := lt_of_le_of_lt (measure_mono hsub) hμ_fin_amb
  have hμ_int_pos : 0 < ∫ z, φ_amb z ∂μ := by
    have hfin_b : μ (Metric.ball (A_e z₀) (r_a / 2)) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖z - A_e z₀‖ < r_a / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        linarith [norm_sub_norm_le z (A_e z₀)]) hμ_fin_amb).ne
    calc (0 : ℝ) < μ.real (Metric.ball (A_e z₀) (r_a / 2)) := ENNReal.toReal_pos hμ_pos_ball.ne' hfin_b
      _ = ∫ _ in Metric.ball (A_e z₀) (r_a / 2), (1 : ℝ) ∂μ := by simp
      _ = ∫ z in Metric.ball (A_e z₀) (r_a / 2), φ_amb z ∂μ :=
          setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z hz =>
            (b_amb.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)).symm
      _ ≤ ∫ z, φ_amb z ∂μ := setIntegral_le_integral hφamb_int (Eventually.of_forall fun _ => b_amb.nonneg)
  -- Compare `φ_amb (((ρ j)⁻¹) • (e y - e x))` with `φ_T₀ (blowupMap ψ (ρ j) y)` for large `j`!
  let φ_T₀ : TMan → ℝ := fun p => if p ∈ U_T then b_z₀ (TorusN.torusLog n p) else 0
  have hφT0_cont : Continuous φ_T₀ := by
    rw [continuous_iff_continuousAt]; intro p₀
    by_cases hp₀ : p₀ ∈ U_T
    · have hc : ContinuousAt (fun p => b_z₀ (TorusN.torusLog n p)) p₀ :=
        b_z₀.continuous.continuousAt.comp
          ((TorusN.contMDiffOn_torusLog n).continuousOn.continuousAt
            ((TorusN.isOpen_torusOpen n).mem_nhds
              (by rcases hp₀ with ⟨z, hz, rfl⟩; exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz))))
      refine hc.congr ?_
      filter_upwards [hUT_open.mem_nhds hp₀] with p hp; simp [φ_T₀, hp]
    · have hcl : IsClosed (TorusN.torusExp n '' tsupport b_z₀) :=
        (b_z₀.hasCompactSupport.isCompact.image (TorusN.contMDiff_torusExp n).continuous).isClosed
      have hnot : p₀ ∉ TorusN.torusExp n '' tsupport b_z₀ := fun ⟨z, hz, hze⟩ =>
        hp₀ ⟨z, by rw [Metric.mem_ball, dist_zero_right]; linarith [(hbz₀_supp hz).2], hze⟩
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with p hp
      dsimp only [φ_T₀]; split_ifs with hpU
      · rcases hpU with ⟨z, hz, rfl⟩
        rw [TorusN.torusLog_torusExp (Metric.ball_subset_ball (by norm_num) hz)]
        exact (image_eq_zero_of_notMem_tsupport fun h => hp ⟨z, h, rfl⟩).symm
      · rfl
  let f_T₀ : BoundedContinuousFunction (Plane n TMan) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun Q => φ_T₀ Q.pt, hφT0_cont.comp continuous_plane_pt⟩
  have hlim_T0 : Tendsto (fun j => ∫ Q, f_T₀ Q ∂(W0_seq j)) atTop
      (𝓝 (∫ p in U_T, b_z₀ (TorusN.torusLog n p) ∂(varifoldWeight W₀))) := by
    have hrew : ∫ Q, f_T₀ Q ∂W₀ = ∫ p in U_T, b_z₀ (TorusN.torusLog n p) ∂(varifoldWeight W₀) := by
      change ∫ Q, φ_T₀ Q.pt ∂W₀ = _
      rw [← integral_map continuous_plane_pt.measurable.aemeasurable hφT0_cont.aestronglyMeasurable]
      change ∫ p, φ_T₀ p ∂(varifoldWeight W₀) = _
      have h1 : φ_T₀ = U_T.indicator (fun p => b_z₀ (TorusN.torusLog n p)) := by
        funext p; by_cases hp : p ∈ U_T <;> simp [φ_T₀, hp]
      rw [h1, integral_indicator hUT_open.measurableSet]
    rw [← hrew]; exact hW0_tend' f_T₀
  have hlim_amb : Tendsto (fun j => (ρ j)⁻¹ ^ (n - 1) *
      ∫ y, φ_amb (((ρ j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)) ∂(varifoldWeight V)) atTop
      (𝓝 (∫ z, φ_amb z ∂μ)) :=
    hμ_tend φ_amb b_amb.hasCompactSupport
  -- Pointwise comparison for large `j`: whenever `(e y - e x) / ρ j ∈ B(A_e z₀, r_a)`,
  -- `y = ψ (ρ j • z)` with `‖z - z₀‖ < ε / 4`!
  have hcomp_ev : ∀ᶠ j in atTop,
      (ρ j)⁻¹ ^ (n - 1) *
        ∫ y, φ_amb (((ρ j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)) ∂(varifoldWeight V) ≤
      ∫ Q, f_T₀ Q ∂(W0_seq j) := by
    have hcomp_f : HasFDerivAt (A_M.e.1 ∘ ψ) A_e 0 := by
      have hdiff : DifferentiableAt ℝ (A_M.e.1 ∘ ψ) 0 :=
        ((A_M.e.2.1.comp hψ_sm).mdifferentiable (by simp) 0).differentiableAt
      exact hdiff.hasFDerivAt.congr_fderiv (mfderiv_eu hdiff).symm
    let R_b : ℝ := ‖A_e z₀‖ + r_a + 1
    let η_e : ℝ := min (c_A / 2) (r_a * c_A / (4 * (R_b + 1)))
    have hηe_pos : 0 < η_e := lt_min (by positivity) (by positivity)
    obtain ⟨δ_w, hδw_pos, hδw_bd⟩ := Metric.mem_nhds_iff.mp (hcomp_f.isLittleO.bound hηe_pos)
    have hopen_im : IsOpen (ψ '' Metric.ball (0 : Eu n) δ_w) := hψ_emb.isOpenMap _ Metric.isOpen_ball
    have hnb_e : ∃ r_e > 0, ∀ y : M, ‖A_M.e.1 y - A_M.e.1 x‖ < r_e → y ∈ ψ '' Metric.ball (0 : Eu n) δ_w := by
      have h1 : ψ '' Metric.ball (0 : Eu n) δ_w ∈ 𝓝 x :=
        hopen_im.mem_nhds ⟨0, Metric.mem_ball_self hδw_pos, hψ_0⟩
      rw [(A_M.e.2.1.continuous.isClosedEmbedding A_M.e.2.2.1).isInducing.nhds_eq_comap x, Filter.mem_comap] at h1
      rcases h1 with ⟨V_e, hVe_nb, hVe_sub⟩
      obtain ⟨r_e, hre_pos, hre_ball⟩ := Metric.mem_nhds_iff.mp hVe_nb
      exact ⟨r_e, hre_pos, fun y hy => hVe_sub (hre_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hy))⟩
    rcases hnb_e with ⟨r_e, hre_pos, hre_sub⟩
    have hρ_sub_lim : Tendsto (fun j => ρ j) atTop (𝓝 0) := hρ_lim
    filter_upwards [hρ_sub_lim (Iio_mem_nhds (div_pos hre_pos (by positivity : (0 : ℝ) < R_b + 1)))] with j hj
    have hρj_pos : 0 < ρ j := hρ_pos j
    change _ ≤ ∫ Q, φ_T₀ Q.pt ∂(W0_seq j)
    rw [← integral_map continuous_plane_pt.measurable.aemeasurable hφT0_cont.aestronglyMeasurable]
    change _ ≤ ∫ p, φ_T₀ p ∂(varifoldWeight (W0_seq j))
    rw [integral_varifoldWeight_blowupVarifold hψ_sm hψ_emb hψ_inj hρj_pos φ_T₀ hφT0_cont]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : IsFiniteMeasure (varifoldWeight V) := ⟨by
      rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
      exact hVm.1.lt_top⟩
    have hopenM : IsOpen (blowupBallM ψ (ρ j)) := hψ_emb.isOpenMap _ Metric.isOpen_ball
    have hsubR : blowupBallM ψ (ρ j) ⊆ range ψ := by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
    rw [← integral_indicator hopenM.measurableSet]
    have hint1 : Integrable (fun y => φ_amb (((ρ j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x))) (varifoldWeight V) :=
      (φ_amb.continuous.comp ((continuous_const (y := (ρ j)⁻¹)).smul
        (A_M.e.2.1.continuous.sub (continuous_const (y := A_M.e.1 x))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable ((blowupBallM ψ (ρ j)).indicator (fun y => φ_T₀ (blowupMap ψ (ρ j) y))) (varifoldWeight V) := by
      rw [integrable_indicator_iff hopenM.measurableSet]
      exact Integrable.mono' (integrable_const (1 : ℝ))
        ((hφT0_cont.comp_continuousOn ((contMDiffOn_blowupMap hψ_sm hψ_emb hψ_inj _).continuousOn.mono hsubR)).aestronglyMeasurable
          hopenM.measurableSet)
        (Eventually.of_forall fun y => by
          dsimp only [φ_T₀]; split_ifs
          · rw [Real.norm_eq_abs, abs_of_nonneg b_z₀.nonneg]; exact b_z₀.le_one
          · simp)
    refine integral_mono hint1 hint2 fun y => ?_
    by_cases hy_b : ((ρ j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x) ∈ Metric.ball (A_e z₀) r_a
    · have hy_n : ‖((ρ j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)‖ < R_b := by
        have h1 : ‖((ρ j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x) - A_e z₀‖ < r_a := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy_b
        dsimp only [R_b]; linarith [norm_sub_norm_le (((ρ j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)) (A_e z₀)]
      have hy_d : ‖A_M.e.1 y - A_M.e.1 x‖ < r_e := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρj_pos), inv_mul_lt_iff₀ hρj_pos] at hy_n
        have h1 : ρ j * (R_b + 1) < r_e := (lt_div_iff₀ (by positivity)).mp hj
        nlinarith
      rcases hre_sub y hy_d with ⟨w, hw_ball, rfl⟩
      have hlo_w := hδw_bd hw_ball
      simp only [Set.mem_ofPred_eq, Function.comp_apply, hψ_0, sub_zero] at hlo_w
      have hw_bd : (c_A / 2) * ‖w‖ ≤ ‖A_M.e.1 (ψ w) - A_M.e.1 x‖ := by
        have htri := norm_sub_norm_le (A_e w) (A_M.e.1 (ψ w) - A_M.e.1 x)
        rw [norm_sub_rev (A_e w)] at htri
        have hη : η_e ≤ c_A / 2 := min_le_left _ _
        linarith only [hAe_lb w, htri, hlo_w, mul_le_mul_of_nonneg_right hη (norm_nonneg w)]
      have hw_div_bd : ‖w‖ ≤ (2 / c_A) * (ρ j * R_b) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρj_pos), inv_mul_lt_iff₀ hρj_pos] at hy_n
        rw [div_mul_eq_mul_div, le_div_iff₀ hcA_pos]; linarith
      have hdist_Ae : ‖((ρ j)⁻¹ : ℝ) • (A_M.e.1 (ψ w) - A_M.e.1 x) - A_e ((ρ j)⁻¹ • w)‖ < r_a / 2 := by
        rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρj_pos)]
        calc (ρ j)⁻¹ * ‖A_M.e.1 (ψ w) - A_M.e.1 x - A_e w‖
            ≤ (ρ j)⁻¹ * (η_e * ‖w‖) := mul_le_mul_of_nonneg_left hlo_w (by positivity)
          _ ≤ (ρ j)⁻¹ * (η_e * ((2 / c_A) * (ρ j * R_b))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_div_bd hηe_pos.le) (by positivity)
          _ = η_e * (2 / c_A) * R_b := by field_simp [hρj_pos.ne']
          _ ≤ (r_a * c_A / (4 * (R_b + 1))) * (2 / c_A) * R_b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (by positivity)
          _ = (r_a / 2) * (R_b / (R_b + 1)) := by field_simp [hcA_pos.ne', show R_b + 1 ≠ 0 by positivity]; ring
          _ < (r_a / 2) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
          _ = r_a / 2 := mul_one _
      -- Hence `‖A_e ((ρ j)⁻¹ • w - z₀)‖ < 3/2 * r_a < c_A * (ε / 4)` ⇒ `‖(ρ j)⁻¹ • w - z₀‖ < ε / 4`!
      have hz_close : ‖(ρ j)⁻¹ • w - z₀‖ < ε / 4 := by
        have h1 : ‖A_e ((ρ j)⁻¹ • w - z₀)‖ < 2 * r_a := by
          rw [map_sub]
          have h2 : ‖((ρ j)⁻¹ : ℝ) • (A_M.e.1 (ψ w) - A_M.e.1 x) - A_e z₀‖ < r_a := by
            simpa [Metric.mem_ball, dist_eq_norm] using hy_b
          calc ‖A_e ((ρ j)⁻¹ • w) - A_e z₀‖
              = ‖(A_e ((ρ j)⁻¹ • w) - ((ρ j)⁻¹ : ℝ) • (A_M.e.1 (ψ w) - A_M.e.1 x)) +
                  (((ρ j)⁻¹ : ℝ) • (A_M.e.1 (ψ w) - A_M.e.1 x) - A_e z₀)‖ := by congr 1; abel
            _ ≤ ‖A_e ((ρ j)⁻¹ • w) - ((ρ j)⁻¹ : ℝ) • (A_M.e.1 (ψ w) - A_M.e.1 x)‖ +
                  ‖((ρ j)⁻¹ : ℝ) • (A_M.e.1 (ψ w) - A_M.e.1 x) - A_e z₀‖ := norm_add_le _ _
            _ < r_a / 2 + r_a := by rw [norm_sub_rev]; linarith
            _ < 2 * r_a := by linarith
        have hlb := hAe_lb ((ρ j)⁻¹ • w - z₀)
        have h2ra : 2 * r_a = c_A * (ε / 4) := by dsimp only [r_a]; ring
        rw [h2ra] at h1
        exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hlb h1) hcA_pos.le
      have hz_n4 : ‖(ρ j)⁻¹ • w‖ < 4 := by
        have htri := norm_sub_norm_le ((ρ j)⁻¹ • w) z₀
        linarith
      have hw_BM : ψ w ∈ blowupBallM ψ (ρ j) := by
        refine ⟨w, ?_, rfl⟩
        rw [Metric.mem_ball, dist_zero_right]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρj_pos), inv_mul_lt_iff₀ hρj_pos] at hz_n4
        linarith
      have hb_val : blowupMap ψ (ρ j) (ψ w) = TorusN.torusExp n ((ρ j)⁻¹ • w) := by
        simp only [blowupMap, Function.leftInverse_invFun hψ_emb.injective w]
      have hin_U : TorusN.torusExp n ((ρ j)⁻¹ • w) ∈ U_T :=
        ⟨(ρ j)⁻¹ • w, by simpa [Metric.mem_ball, dist_zero_right] using hz_n4, rfl⟩
      rw [Set.indicator_of_mem hw_BM, hb_val]
      simp only [φ_T₀, hin_U, ↓reduceIte,
        TorusN.torusLog_torusExp (by rw [Metric.mem_ball, dist_zero_right]; linarith)]
      rw [b_z₀.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_close.le)]
      exact b_amb.le_one
    · have h0 : b_amb (((ρ j)⁻¹ : ℝ) • (A_M.e.1 y - A_M.e.1 x)) = 0 :=
        b_amb.zero_of_le_dist (by rw [Metric.mem_ball, not_lt] at hy_b; exact hy_b)
      change b_amb _ ≤ _
      rw [h0]
      exact Set.indicator_nonneg (fun _ _ => by dsimp only [φ_T₀]; split_ifs; exact b_z₀.nonneg; exact le_rfl) _
  exact lt_of_lt_of_le hμ_int_pos (le_of_tendsto_of_tendsto hlim_amb hlim_T0 hcomp_ev)

end MinimalEquidistribution
