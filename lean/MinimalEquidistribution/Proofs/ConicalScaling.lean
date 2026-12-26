/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
Version 1
-/
module

public import MinimalEquidistribution.Proofs.RadialTangency

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Classical
open MeasureTheory Set Filter Bundle

namespace MinimalEquidistribution

open DistinctAreas

set_option maxHeartbeats 3200000 in
/-- **Elementary 2-variation cone rigidity on `(TorusN n, gFlat n)`:**
If `W` is a finite `(n - 1)`-varifold (`3 ≤ n`) stationary in `U_T = torusExp n '' B(0, 4)` under
`gFlat n` with `\|W\|({torusExp n 0}) = 0` and
`\|W\|(torusExp n '' B(0, σ)) = Θ₀ * σ^(n - 1)` for all `σ ∈ (0, 1/3) ∪ (11/4, 19/5)`,
then for every smooth `φ : Eu n → ℝ` with compact support inside `{z | 3/4 < ‖z‖ ∧ ‖z‖ < 3/2}`:
`∫ p in U_T, φ (torusLog n p) ∂\|W\| = 5^(n - 1) * ∫ p in U_T, φ (5 • torusLog n p) ∂\|W\|`. -/
theorem conical_scaling_eq_of_stationary_ball_mass {n : ℕ} (hn : 3 ≤ n)
    (W : Measure (Plane n (TorusN.toClosedManifold n)))
    (hWm : IsMVarifold (n - 1) W)
    (hstat : IsStationaryIn (TorusN.gFlat n) (TorusN.torusExp n '' Metric.ball (0 : Eu n) 4) W)
    (hzero : varifoldWeight W {TorusN.torusExp n 0} = 0)
    {Θ₀ : ℝ} (hΘ₀ : 0 ≤ Θ₀)
    (hball_in : ∀ σ : ℝ, 0 < σ → σ < 1 / 3 →
      varifoldWeight W (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) = ENNReal.ofReal (Θ₀ * σ ^ (n - 1)))
    (hball_out : ∀ σ : ℝ, 11 / 4 < σ → σ < 19 / 5 →
      varifoldWeight W (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) = ENNReal.ofReal (Θ₀ * σ ^ (n - 1)))
    (φ : Eu n → ℝ) (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : tsupport φ ⊆ {z : Eu n | 3 / 4 < ‖z‖ ∧ ‖z‖ < 3 / 2}) :
    ∫ p in TorusN.torusExp n '' Metric.ball (0 : Eu n) 4, φ (TorusN.torusLog n p) ∂(varifoldWeight W) =
      (5 : ℝ) ^ (n - 1) *
        ∫ p in TorusN.torusExp n '' Metric.ball (0 : Eu n) 4, φ ((5 : ℝ) • TorusN.torusLog n p) ∂(varifoldWeight W) := by
  let TMan := TorusN.toClosedManifold n
  let U_T : Set TMan := TorusN.torusExp n '' Metric.ball (0 : Eu n) 4
  have hUT_open : IsOpen U_T :=
    TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
  have hUT_sub_open : U_T ⊆ TorusN.torusOpen n := by
    rintro _ ⟨z, hz, rfl⟩
    exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
  have : IsFiniteMeasure W := ⟨hWm.1.lt_top⟩
  have hμ_fin : varifoldWeight W univ ≠ ⊤ := by
    rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
    exact hWm.1
  have : IsFiniteMeasure (varifoldWeight W) := ⟨hμ_fin.lt_top⟩
  have hdiv_zero := stationary_torus_divergence W hWm hstat
  let E_mid_e : Set (Eu n) := {z : Eu n | 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
  let E_mid_T : Set TMan := TorusN.torusExp n '' E_mid_e
  have hEmid_comp : IsCompact E_mid_e :=
    (isCompact_closedBall (0 : Eu n) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hEmidT_cl : IsClosed E_mid_T :=
    (hEmid_comp.image (TorusN.contMDiff_torusExp n).continuous).isClosed
  have hz_in_Qe_ae := torus_radial_tangent hn W hWm hstat hzero hΘ₀ hball_in hball_out
  -- **Step 2 (Variation 2, radial scaling `X_scale(z) = η(z) • z`):**
  -- For any smooth `η : Eu n → ℝ` with `tsupport η ⊆ {z | 1/10 < ‖z‖ ∧ ‖z‖ < 2}`,
  -- `∫ p in U_T, ((n - 1) * η (torusLog n p) + fderiv ℝ η (torusLog n p) (torusLog n p)) ∂\|W\| = 0`!
  have hscale_div : ∀ (η : Eu n → ℝ), ContDiff ℝ ∞ η →
      tsupport η ⊆ {z : Eu n | 1 / 10 < ‖z‖ ∧ ‖z‖ < 2} →
      ∫ p in U_T, (((n - 1 : ℕ) : ℝ) * η (TorusN.torusLog n p) +
        fderiv ℝ η (TorusN.torusLog n p) (TorusN.torusLog n p)) ∂(varifoldWeight W) = 0 := by
    intro η hη_cd hη_supp
    let X : Eu n → Eu n := fun z => η z • z
    have hX_cd : ContDiff ℝ ∞ X := hη_cd.smul contDiff_id
    have hX_out : ∀ z : Eu n, 7 / 2 ≤ ‖z‖ → X z = 0 := fun z hz => by
      have h0 : η z = 0 := by
        by_contra hne
        have h1 := hη_supp (subset_tsupport η hne)
        linarith [h1.2]
      simp [X, h0]
    obtain ⟨J₁, hJ₁_c, hJ₁_in, hJ₁_int0⟩ := hdiv_zero X hX_cd hX_out
    have hJ₁_ae : ∀ᵐ Q ∂(W.restrict (Plane.pt ⁻¹' U_T)),
        J₁ Q = ((n - 1 : ℕ) : ℝ) * η (TorusN.torusLog n Q.pt) +
          fderiv ℝ η (TorusN.torusLog n Q.pt) (TorusN.torusLog n Q.pt) := by
      have hae_rank : ∀ᵐ Q ∂(W.restrict (Plane.pt ⁻¹' U_T)), Module.finrank ℝ Q.dir = n - 1 := by
        have h0 : (W.restrict (Plane.pt ⁻¹' U_T)) {Q | Module.finrank ℝ Q.dir ≠ n - 1} = 0 :=
          measure_mono_null subset_rfl (le_antisymm ((Measure.restrict_le_self _).trans hWm.2.le) bot_le)
        exact ae_iff.mpr h0
      have hae_mid : ∀ᵐ Q ∂(W.restrict (Plane.pt ⁻¹' U_T)),
          Q.pt ∈ E_mid_T →
          TorusN.torusLog n Q.pt ∈ Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap := by
        rw [ae_iff] at hz_in_Qe_ae ⊢
        rw [Measure.restrict_apply'] at hz_in_Qe_ae
        · have hsub : {Q : Plane n TMan | ¬(Q.pt ∈ E_mid_T →
              TorusN.torusLog n Q.pt ∈ Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap)} ∩
              (Plane.pt ⁻¹' U_T) ⊆
              {Q : Plane n TMan | ¬(TorusN.torusLog n Q.pt ∈
                Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap)} ∩
                (Plane.pt ⁻¹' E_mid_T) := by
            rintro Q ⟨h1, _⟩; push Not at h1; exact ⟨h1.2, h1.1⟩
          rw [Measure.restrict_apply' (hUT_open.preimage continuous_plane_pt).measurableSet]
          exact measure_mono_null hsub hz_in_Qe_ae
        · exact (hEmidT_cl.preimage continuous_plane_pt).measurableSet
      filter_upwards [ae_restrict_mem (hUT_open.preimage continuous_plane_pt).measurableSet, hae_rank, hae_mid] with Q hQU hQrank hQmid
      rw [hJ₁_in Q hQU]
      rcases hQU with ⟨z, hz, hpt_eq⟩
      have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz
      have hopenQ : Q.pt ∈ TorusN.torusOpen n := hpt_eq ▸ TorusN.torusExp_mem_torusOpen hz6
      have hlogQ : TorusN.torusLog n Q.pt = z := by rw [← hpt_eq, TorusN.torusLog_torusExp hz6]
      let Q_e : Submodule ℝ (Eu n) := Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
      let bQ := stdOrthonormalBasis ℝ Q_e
      have hfdX : ∀ v : Eu n, fderiv ℝ X z v = η z • v + fderiv ℝ η z v • z := fun v => by
        have hd := (hη_cd.differentiable (by simp) z).hasFDerivAt.smul (hasFDerivAt_id z)
        simpa using! congrArg (fun T : Eu n →L[ℝ] Eu n => T v) hd.fderiv
      by_cases hzM : Q.pt ∈ E_mid_T
      · have hz_mem : z ∈ Q_e := hlogQ ▸ hQmid hzM
        have hQe_dim : Module.finrank ℝ Q_e = n - 1 := by
          have hdlog_inj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt) := fun a b hab => by
            have ha := TorusN.mfderiv_torusExp_comp_torusLog hopenQ a
            have hb := TorusN.mfderiv_torusExp_comp_torusLog hopenQ b
            change (a : Eu n) = (b : Eu n); rw [← ha, ← hb, hab]
          exact (Submodule.equivMapOfInjective
            (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
            hdlog_inj Q.dir).finrank_eq.symm.trans hQrank
        have hz_repr : z = ∑ i : Fin (Module.finrank ℝ Q_e), inner ℝ (bQ i : Eu n) z • (bQ i : Eu n) := by
          have hval := congrArg Subtype.val (bQ.sum_repr ⟨z, hz_mem⟩).symm
          simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, OrthonormalBasis.repr_apply_apply] using hval
        simp_rw [hlogQ, hfdX, inner_add_right, real_inner_smul_right, Finset.sum_add_distrib]
        have h1 : (∑ i : Fin (Module.finrank ℝ Q_e), η z * inner ℝ (bQ i : Eu n) (bQ i : Eu n)) =
            ((n - 1 : ℕ) : ℝ) * η z := by
          have hunit : ∀ i, inner ℝ (bQ i : Eu n) (bQ i : Eu n) = 1 := fun i => by
            exact (orthonormal_iff_ite.mp bQ.orthonormal i i).trans (ite_eq_left rfl)
          simp_rw [hunit, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hQe_dim]
        have h2 : (∑ i : Fin (Module.finrank ℝ Q_e), fderiv ℝ η z (bQ i : Eu n) * inner ℝ (bQ i : Eu n) z) =
            fderiv ℝ η z z := by
          rw [congrArg (fderiv ℝ η z) hz_repr, map_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
        rw [h1, h2]
      · -- Outside `E_mid_T`, `z ∉ tsupport η`, so `η = 0` on a neighborhood of `z` -> both sides are `0`!
        have hz_not : z ∉ tsupport η := fun h => by
          have h1 := hη_supp h
          exact hzM ⟨z, ⟨h1.1.le, h1.2.le⟩, hpt_eq⟩
        have hev0 : η =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz_not
        have hη0 : η z = 0 := hev0.eq_of_nhds
        have hfd0 : fderiv ℝ η z = 0 := by rw [hev0.fderiv_eq]; simp
        simp [hlogQ, hfdX, hη0, hfd0]
    rw [← hJ₁_int0, integral_congr_ae hJ₁_ae]
    rw [varifoldWeight, Measure.restrict_map continuous_plane_pt.measurable hUT_open.measurableSet]
    have hae_m : AEStronglyMeasurable (fun p : TMan =>
        ((n - 1 : ℕ) : ℝ) * η (TorusN.torusLog n p) +
          fderiv ℝ η (TorusN.torusLog n p) (TorusN.torusLog n p))
        ((W.restrict (Plane.pt ⁻¹' U_T)).map Plane.pt) := by
      rw [← Measure.restrict_map continuous_plane_pt.measurable hUT_open.measurableSet]
      have hlog_c : ContinuousOn (TorusN.torusLog n) U_T :=
        (TorusN.contMDiffOn_torusLog n).continuousOn.mono hUT_sub_open
      have h1 : ContinuousOn (fun p => ((n - 1 : ℕ) : ℝ) * η (TorusN.torusLog n p)) U_T :=
        continuousOn_const.mul (hη_cd.continuous.comp_continuousOn hlog_c)
      have h2 : ContinuousOn (fun p => fderiv ℝ η (TorusN.torusLog n p) (TorusN.torusLog n p)) U_T :=
        ((hη_cd.continuous_fderiv (by simp)).comp_continuousOn hlog_c).clm_apply hlog_c
      exact (h1.add h2).aestronglyMeasurable hUT_open.measurableSet
    exact integral_map continuous_plane_pt.measurable.aemeasurable hae_m
  -- Differentiate `F(t) := t⁻¹^(n-1) * ∫ p in U_T, φ (t⁻¹ • torusLog n p) ∂\|W\|` on `[1/5, 1]`!
  let F_sc : ℝ → ℝ := fun t =>
    t⁻¹ ^ (n - 1) * ∫ p in U_T, φ (t⁻¹ • TorusN.torusLog n p) ∂(varifoldWeight W)
  have hF_deriv : ∀ t ∈ Icc (1 / 5 : ℝ) 1, HasDerivAt F_sc 0 t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    -- Show `g(t) := ∫ p in U_T, φ (t⁻¹ • torusLog n p) ∂\|W\|` has derivative
    -- `- t⁻¹ * ∫ p in U_T, fderiv ℝ φ (t⁻¹ • z) (t⁻¹ • z) ∂\|W\|` via dominated convergence!
    let g_sc : ℝ → ℝ := fun s => ∫ p in U_T, φ (s⁻¹ • TorusN.torusLog n p) ∂(varifoldWeight W)
    have hg_deriv : HasDerivAt g_sc
        (-t⁻¹ * ∫ p in U_T, fderiv ℝ φ (t⁻¹ • TorusN.torusLog n p) (t⁻¹ • TorusN.torusLog n p) ∂(varifoldWeight W)) t := by
      have hφ_comp : IsCompact (tsupport φ) :=
        (isCompact_closedBall (0 : Eu n) (3 / 2)).of_isClosed_subset (isClosed_tsupport φ)
          fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact (hφ_supp hz).2.le
      obtain ⟨M_dφ, hMdφ⟩ := hφ_comp.exists_bound_of_continuousOn
        (hφ_cd.continuous_fderiv (by simp)).norm.continuousOn
      have hMdφ_all : ∀ w : Eu n, ‖fderiv ℝ φ w‖ ≤ max M_dφ 0 := fun w => by
        by_cases hw : w ∈ tsupport φ
        · have h1 := hMdφ w hw; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
          exact h1.trans (le_max_left _ _)
        · have hev0 : φ =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hw
          rw [hev0.fderiv_eq]; simp
      let bound : TMan → ℝ := fun _ => (100 : ℝ) * max M_dφ 0 * 4
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := (varifoldWeight W).restrict U_T)
        (F := fun s p => φ (s⁻¹ • TorusN.torusLog n p))
        (F' := fun s p => -(s ^ 2)⁻¹ * fderiv ℝ φ (s⁻¹ • TorusN.torusLog n p) (TorusN.torusLog n p))
        (s := Metric.ball t (1 / 10)) (x₀ := t) (bound := bound)
        (Metric.ball_mem_nhds t (by norm_num))
        (Eventually.of_forall fun s =>
          (hφ_cd.continuous.comp_continuousOn
            (((TorusN.contMDiffOn_torusLog n).continuousOn.mono hUT_sub_open).const_smul s⁻¹)).aestronglyMeasurable
            hUT_open.measurableSet)
        (by
          obtain ⟨M_φ, hMφ⟩ := hφ_comp.exists_bound_of_continuousOn hφ_cd.continuous.norm.continuousOn
          refine Integrable.mono' (integrable_const (max M_φ 0))
            ((hφ_cd.continuous.comp_continuousOn
              (((TorusN.contMDiffOn_torusLog n).continuousOn.mono hUT_sub_open).const_smul t⁻¹)).aestronglyMeasurable
              hUT_open.measurableSet)
            (Eventually.of_forall fun p => ?_)
          by_cases hw : t⁻¹ • TorusN.torusLog n p ∈ tsupport φ
          · have h1 := hMφ _ hw; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
            exact h1.trans (le_max_left _ _)
          · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]; exact le_max_right _ _)
        (by
          have hlog_c : ContinuousOn (TorusN.torusLog n) U_T :=
            (TorusN.contMDiffOn_torusLog n).continuousOn.mono hUT_sub_open
          have h1 : ContinuousOn (fun p => -(t ^ 2)⁻¹ * fderiv ℝ φ (t⁻¹ • TorusN.torusLog n p) (TorusN.torusLog n p)) U_T :=
            continuousOn_const.mul
              (((hφ_cd.continuous_fderiv (by simp)).comp_continuousOn (hlog_c.const_smul t⁻¹)).clm_apply hlog_c)
          exact h1.aestronglyMeasurable hUT_open.measurableSet)
        (by
          filter_upwards [ae_restrict_mem hUT_open.measurableSet] with p hp s hs
          have hs_gt : 1 / 10 < s := by
            have h1 : |s - t| < 1 / 10 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
            linarith [(abs_lt.mp h1).1, ht.1]
          have hzn : ‖TorusN.torusLog n p‖ < 4 := by
            rcases hp with ⟨z, hz, rfl⟩
            rw [TorusN.torusLog_torusExp (Metric.ball_subset_ball (by norm_num) hz)]
            simpa [Metric.mem_ball, dist_zero_right] using hz
          dsimp only [bound]
          rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (s ^ 2)⁻¹)]
          have hs2 : (s ^ 2)⁻¹ ≤ 100 := by
            rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
          calc (s ^ 2)⁻¹ * ‖fderiv ℝ φ (s⁻¹ • TorusN.torusLog n p) (TorusN.torusLog n p)‖
              ≤ 100 * (‖fderiv ℝ φ (s⁻¹ • TorusN.torusLog n p)‖ * ‖TorusN.torusLog n p‖) :=
                mul_le_mul hs2 (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)
            _ ≤ 100 * (max M_dφ 0 * 4) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (hMdφ_all _) hzn.le (norm_nonneg _) (le_max_right _ _)) (by positivity)
            _ = 100 * max M_dφ 0 * 4 := by ring)
        (integrable_const _)
        (by
          filter_upwards [ae_restrict_mem hUT_open.measurableSet] with p _ s hs
          have hs_pos : 0 < s := by
            have h1 : |s - t| < 1 / 10 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
            linarith [(abs_lt.mp h1).1, ht.1]
          have hd1 : HasDerivAt (fun r : ℝ => r⁻¹ • TorusN.torusLog n p)
              (-(s ^ 2)⁻¹ • TorusN.torusLog n p) s :=
            (hasDerivAt_inv hs_pos.ne').smul_const (TorusN.torusLog n p)
          have hd2 := (hφ_cd.differentiable (by simp) (s⁻¹ • TorusN.torusLog n p)).hasFDerivAt.comp_hasDerivAt s hd1
          simpa [Function.comp_def, map_smul, smul_eq_mul] using hd2)
      have hrew : (∫ p in U_T, -(t ^ 2)⁻¹ * fderiv ℝ φ (t⁻¹ • TorusN.torusLog n p) (TorusN.torusLog n p) ∂(varifoldWeight W)) =
          -t⁻¹ * ∫ p in U_T, fderiv ℝ φ (t⁻¹ • TorusN.torusLog n p) (t⁻¹ • TorusN.torusLog n p) ∂(varifoldWeight W) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hUT_open.measurableSet fun p _ => ?_
        rw [map_smul, smul_eq_mul]; field_simp [ht_pos.ne']
      rw [← hrew]
      exact hdom.2
    have hpow_d : HasDerivAt (fun s : ℝ => s⁻¹ ^ (n - 1)) (-((n - 1 : ℕ) : ℝ) * t⁻¹ ^ n) t := by
      have hd := (hasDerivAt_pow (n - 1) t⁻¹).comp t (hasDerivAt_inv ht_pos.ne')
      rw [mul_neg, mul_assoc, ← inv_pow, ← pow_add,
        show n - 1 - 1 + 2 = n by omega, ← neg_mul] at hd
      exact hd
    have hprod := hpow_d.mul hg_deriv
    -- Simplify the derivative using `hscale_div` applied to `η_t(z) := φ (t⁻¹ • z)`!
    let η_t : Eu n → ℝ := fun z => φ (t⁻¹ • z)
    have hηt_cd : ContDiff ℝ ∞ η_t := hφ_cd.comp (contDiff_id.const_smul t⁻¹)
    have hηt_supp : tsupport η_t ⊆ {z : Eu n | 1 / 10 < ‖z‖ ∧ ‖z‖ < 2} := by
      intro z hz
      have hmem : t⁻¹ • z ∈ tsupport φ := by
        -- Continuous preimage of `tsupport φ` is closed and contains `support η_t`!
        have hcl : IsClosed ((fun w : Eu n => t⁻¹ • w) ⁻¹' tsupport φ) :=
          (isClosed_tsupport φ).preimage (continuous_const_smul t⁻¹)
        have hsub : Function.support η_t ⊆ (fun w : Eu n => t⁻¹ • w) ⁻¹' tsupport φ := fun w hw =>
          subset_tsupport φ hw
        exact closure_minimal hsub hcl hz
      have h1 := hφ_supp hmem
      rw [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)] at h1
      have h2 : (3 / 4 : ℝ) * t < ‖z‖ := by
        have := mul_lt_mul_of_pos_right h1.1 ht_pos
        rwa [inv_mul_eq_div, div_mul_cancel₀ _ ht_pos.ne'] at this
      have h3 : ‖z‖ < (3 / 2 : ℝ) * t := by
        have := mul_lt_mul_of_pos_right h1.2 ht_pos
        rwa [inv_mul_eq_div, div_mul_cancel₀ _ ht_pos.ne'] at this
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdiv0 := hscale_div η_t hηt_cd hηt_supp
    have hfd_ηt : ∀ z : Eu n, fderiv ℝ η_t z z = fderiv ℝ φ (t⁻¹ • z) (t⁻¹ • z) := fun z => by
      have hd1 : HasFDerivAt (fun w : Eu n => t⁻¹ • w) (t⁻¹ • ContinuousLinearMap.id ℝ (Eu n)) z :=
        (hasFDerivAt_id z).const_smul t⁻¹
      have hd2 := (hφ_cd.differentiable (by simp) (t⁻¹ • z)).hasFDerivAt.comp z hd1
      have hval := congrArg (fun T : Eu n →L[ℝ] ℝ => T z) hd2.fderiv
      simpa [η_t, Function.comp_def] using hval
    have hval0 : -((n - 1 : ℕ) : ℝ) * t⁻¹ ^ n * g_sc t +
        t⁻¹ ^ (n - 1) * (-t⁻¹ * ∫ p in U_T, fderiv ℝ φ (t⁻¹ • TorusN.torusLog n p) (t⁻¹ • TorusN.torusLog n p) ∂(varifoldWeight W)) = 0 := by
      have h1 : t⁻¹ ^ (n - 1) * t⁻¹ = t⁻¹ ^ n := by rw [← pow_succ]; congr 1; omega
      have hsum_int : ∫ p in U_T, (((n - 1 : ℕ) : ℝ) * η_t (TorusN.torusLog n p) +
          fderiv ℝ η_t (TorusN.torusLog n p) (TorusN.torusLog n p)) ∂(varifoldWeight W) =
          ((n - 1 : ℕ) : ℝ) * g_sc t +
            ∫ p in U_T, fderiv ℝ φ (t⁻¹ • TorusN.torusLog n p) (t⁻¹ • TorusN.torusLog n p) ∂(varifoldWeight W) := by
        have hφ_comp : IsCompact (tsupport φ) :=
          (isCompact_closedBall (0 : Eu n) (3 / 2)).of_isClosed_subset (isClosed_tsupport φ)
            fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact (hφ_supp hz).2.le
        have h1_int : IntegrableOn (fun p => ((n - 1 : ℕ) : ℝ) * η_t (TorusN.torusLog n p)) U_T (varifoldWeight W) := by
          obtain ⟨M_φ, hMφ⟩ := hφ_comp.exists_bound_of_continuousOn hφ_cd.continuous.norm.continuousOn
          refine (Integrable.mono' (integrable_const (max M_φ 0))
            ((hηt_cd.continuous.comp_continuousOn ((TorusN.contMDiffOn_torusLog n).continuousOn.mono hUT_sub_open)).aestronglyMeasurable
              hUT_open.measurableSet)
            (Eventually.of_forall fun p => ?_)).const_mul _
          by_cases hw : t⁻¹ • TorusN.torusLog n p ∈ tsupport φ
          · have h2 := hMφ _ hw; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h2
            exact h2.trans (le_max_left _ _)
          · change ‖φ (t⁻¹ • TorusN.torusLog n p)‖ ≤ max M_φ 0
            rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]
            exact le_max_right _ _
        have h2_int : IntegrableOn (fun p => fderiv ℝ η_t (TorusN.torusLog n p) (TorusN.torusLog n p)) U_T (varifoldWeight W) := by
          obtain ⟨M_dφ, hMdφ⟩ := hφ_comp.exists_bound_of_continuousOn
            (hφ_cd.continuous_fderiv (by simp)).norm.continuousOn
          have hlog_c : ContinuousOn (TorusN.torusLog n) U_T :=
            (TorusN.contMDiffOn_torusLog n).continuousOn.mono hUT_sub_open
          refine Integrable.mono' (integrable_const (max M_dφ 0 * (t⁻¹ * 4)))
            ((((hηt_cd.continuous_fderiv (by simp)).comp_continuousOn hlog_c).clm_apply hlog_c).aestronglyMeasurable
              hUT_open.measurableSet)
            ((ae_restrict_mem hUT_open.measurableSet).mono fun p hp => ?_)
          rw [hfd_ηt]
          by_cases hw : t⁻¹ • TorusN.torusLog n p ∈ tsupport φ
          · have hzn : ‖TorusN.torusLog n p‖ < 4 := by
              rcases hp with ⟨z, hz, rfl⟩
              rw [TorusN.torusLog_torusExp (Metric.ball_subset_ball (by norm_num) hz)]
              simpa [Metric.mem_ball, dist_zero_right] using hz
            have h2 := hMdφ _ hw; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h2
            calc ‖fderiv ℝ φ (t⁻¹ • TorusN.torusLog n p) (t⁻¹ • TorusN.torusLog n p)‖
                ≤ ‖fderiv ℝ φ (t⁻¹ • TorusN.torusLog n p)‖ * ‖t⁻¹ • TorusN.torusLog n p‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ max M_dφ 0 * (t⁻¹ * 4) := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
                  exact mul_le_mul (h2.trans (le_max_left _ _))
                    (mul_le_mul_of_nonneg_left hzn.le (inv_pos.mpr ht_pos).le) (by positivity) (le_max_right _ _)
          · have hev0 : φ =ᶠ[𝓝 (t⁻¹ • TorusN.torusLog n p)] 0 := notMem_tsupport_iff_eventuallyEq.mp hw
            rw [hev0.fderiv_eq]; simp; positivity
        rw [integral_add h1_int h2_int, integral_const_mul]
        congr 1
        refine setIntegral_congr_fun hUT_open.measurableSet fun p _ => hfd_ηt _
      rw [hsum_int] at hdiv0
      calc -((n - 1 : ℕ) : ℝ) * t⁻¹ ^ n * g_sc t +
            t⁻¹ ^ (n - 1) * (-t⁻¹ * ∫ p in U_T, fderiv ℝ φ (t⁻¹ • TorusN.torusLog n p) (t⁻¹ • TorusN.torusLog n p) ∂(varifoldWeight W))
          = -(t⁻¹ ^ n) * (((n - 1 : ℕ) : ℝ) * g_sc t +
              ∫ p in U_T, fderiv ℝ φ (t⁻¹ • TorusN.torusLog n p) (t⁻¹ • TorusN.torusLog n p) ∂(varifoldWeight W)) := by
            rw [← h1]; ring
        _ = 0 := by rw [hdiv0, mul_zero]
    rwa [hval0] at hprod
  -- By MVT (`exists_hasDerivAt_eq_slope`), `F_sc 1 = F_sc (1 / 5)`!
  have hF_eq : F_sc 1 = F_sc (1 / 5) := by
    have hcont : ContinuousOn F_sc (Icc (1 / 5 : ℝ) 1) := fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo (1 / 5 : ℝ) 1, HasDerivAt F_sc 0 t := fun t ht => hF_deriv t (Ioo_subset_Icc_self ht)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F_sc (fun _ => (0 : ℝ)) (by norm_num : (1 / 5 : ℝ) < 1) hcont hdiff
    have hsub0 : F_sc 1 - F_sc (1 / 5) = 0 := by
      have hne : (1 : ℝ) - 1 / 5 ≠ 0 := by norm_num
      exact (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith
  simpa [F_sc] using hF_eq

end MinimalEquidistribution
