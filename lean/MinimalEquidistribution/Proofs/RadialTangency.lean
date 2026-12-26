/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
Version 1
-/
module

public import MinimalEquidistribution.Proofs.RadialIntegration
public import MinimalEquidistribution.Proofs.TorusDivergence

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Classical
open MeasureTheory Set Filter Bundle

namespace MinimalEquidistribution

open DistinctAreas

set_option maxHeartbeats 2400000 in
/-- A radial first variation detects the component orthogonal to each tangent plane.
Matching the inner and outer ball masses makes this component vanish almost everywhere. -/
theorem torus_radial_tangent {n : ℕ} (hn : 3 ≤ n)
    (W : Measure (Plane n (TorusN.toClosedManifold n)))
    (hWm : IsMVarifold (n - 1) W)
    (hstat : IsStationaryIn (TorusN.gFlat n) (TorusN.torusExp n '' Metric.ball (0 : Eu n) 4) W)
    (hzero : varifoldWeight W {TorusN.torusExp n 0} = 0)
    {Θ₀ : ℝ} (hΘ₀ : 0 ≤ Θ₀)
    (hball_in : ∀ σ : ℝ, 0 < σ → σ < 1 / 3 →
      varifoldWeight W (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) = ENNReal.ofReal (Θ₀ * σ ^ (n - 1)))
    (hball_out : ∀ σ : ℝ, 11 / 4 < σ → σ < 19 / 5 →
      varifoldWeight W (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) = ENNReal.ofReal (Θ₀ * σ ^ (n - 1))) :
    let TMan := TorusN.toClosedManifold n
    let E_mid_e : Set (Eu n) := {z : Eu n | 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
    let E_mid_T : Set TMan := TorusN.torusExp n '' E_mid_e
    ∀ᵐ Q ∂(W.restrict (Plane.pt ⁻¹' E_mid_T)),
      TorusN.torusLog n Q.pt ∈ Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap := by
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
  let χ : ℝ → ℝ := fun r => 1 - Real.smoothTransition (2 * (r - 3))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hχ_one : ∀ r : ℝ, r ≤ 3 → χ r = 1 := fun r hr => by
    simp [χ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * (r - 3) ≤ 0)]
  have hχ_zero : ∀ r : ℝ, 7 / 2 ≤ r → χ r = 0 := fun r hr => by
    simp [χ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * (r - 3))]
  have hχ_nn : ∀ r : ℝ, 0 ≤ χ r := fun r => sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hχ_deriv_nonpos : ∀ r : ℝ, deriv χ r ≤ 0 := fun r => by
    have hanti : Antitone χ := fun a b hab =>
      sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) 1
    have hd : HasDerivAt χ (deriv χ r) r := (hχ_cd.differentiable (by simp) r).hasDerivAt
    have hlim := hd.tendsto_slope_zero_right
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : (0 : ℝ) < t := ht
    have hle : χ (r + t) ≤ χ r := hanti (by linarith)
    exact smul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) (sub_nonpos.mpr hle)
  -- Set `E_mid := {Q | Q.pt ∈ torusExp n '' {z | 1/10 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}}` and show
  -- `∫ Q in E_mid, ‖z - Q_e.starProjection z‖^2 ∂W = 0`!
  let E_mid_e : Set (Eu n) := {z : Eu n | 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}
  let E_mid_T : Set TMan := TorusN.torusExp n '' E_mid_e
  have hEmid_comp : IsCompact E_mid_e :=
    (isCompact_closedBall (0 : Eu n) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hEmidT_cl : IsClosed E_mid_T :=
    (hEmid_comp.image (TorusN.contMDiff_torusExp n).continuous).isClosed
  have hEmidT_sub : E_mid_T ⊆ U_T := image_mono fun z hz => by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2]
  let perpSq : Plane n TMan → ℝ := fun Q =>
    let z := TorusN.torusLog n Q.pt
    let Q_e : Submodule ℝ (Eu n) := Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
    ‖z - Q_e.starProjection z‖ ^ 2
  -- Continuity/integrability of `perpSq` on `Plane.pt ⁻¹' E_mid_T` via the `ε = 1` vector field!
  have hperpSq_int : IntegrableOn perpSq (Plane.pt ⁻¹' E_mid_T) W := by
    let p₁ : ℝ := -(((n - 1 : ℕ) : ℝ) / 2)
    let p₂ : ℝ := -(((n + 1 : ℕ) : ℝ) / 2)
    let g₁ : Eu n → ℝ := fun z => (‖z‖ ^ 2 + 1) ^ p₁
    let X₁ : Eu n → Eu n := fun z => (χ ‖z‖ * g₁ z) • z
    have hg₁_cd : ContDiff ℝ ∞ g₁ :=
      (contDiff_norm_sq ℝ |>.add contDiff_const).rpow_const_of_ne fun z =>
        (show 0 < ‖z‖ ^ 2 + 1 by positivity).ne'
    have hX₁_cd : ContDiff ℝ ∞ X₁ := by
      refine contDiff_iff_contDiffAt.mpr fun z₀ => ?_
      by_cases hz₀ : ‖z₀‖ < 3
      · refine (hg₁_cd.contDiffAt.smul contDiffAt_id).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_norm.tendsto z₀).eventually_le_const hz₀] with z hz
        simp [X₁, hχ_one ‖z‖ hz]
      · push Not at hz₀
        have hz_ne : z₀ ≠ 0 := fun h => by rw [h, norm_zero] at hz₀; linarith
        exact ((hχ_cd.contDiffAt.comp z₀ (contDiffAt_norm ℝ hz_ne)).mul hg₁_cd.contDiffAt).smul contDiffAt_id
    obtain ⟨J₁, hJ₁_c, hJ₁_in, _⟩ := hdiv_zero X₁ hX₁_cd fun z hz => by simp [X₁, hχ_zero ‖z‖ hz]
    -- On `Plane.pt ⁻¹' E_mid_T ∩ {finrank = n - 1}`, `perpSq Q = ((n-1) : ℝ)⁻¹ * (‖z‖^2 + 1)^{(n+1)/2} * J₁ Q - 1`!
    let expr : Plane n TMan → ℝ := fun Q =>
      ((n - 1 : ℕ) : ℝ)⁻¹ * (‖TorusN.torusLog n Q.pt‖ ^ 2 + 1) ^ (((n + 1 : ℕ) : ℝ) / 2) * J₁ Q - 1
    have hexpr_cont : ContinuousOn expr (Plane.pt ⁻¹' E_mid_T) := by
      have hlog_c : ContinuousOn (fun Q : Plane n TMan => TorusN.torusLog n Q.pt) (Plane.pt ⁻¹' E_mid_T) :=
        ((TorusN.contMDiffOn_torusLog n).continuousOn.mono (hEmidT_sub.trans hUT_sub_open)).comp
          continuous_plane_pt.continuousOn fun _ h => h
      have hpow_c : ContinuousOn (fun Q : Plane n TMan => (‖TorusN.torusLog n Q.pt‖ ^ 2 + 1) ^ (((n + 1 : ℕ) : ℝ) / 2))
          (Plane.pt ⁻¹' E_mid_T) :=
        ((hlog_c.norm.pow 2).add continuousOn_const).rpow_const fun _ _ => Or.inr (by positivity)
      exact ((continuousOn_const.mul hpow_c).mul hJ₁_c.continuousOn).sub continuousOn_const
    have hcomp_pre : IsCompact (Plane.pt (n := n) (M := TMan) ⁻¹' E_mid_T) :=
      (hEmidT_cl.preimage continuous_plane_pt).isCompact
    have hexpr_int : IntegrableOn expr (Plane.pt ⁻¹' E_mid_T) W :=
      hexpr_cont.integrableOn_compact hcomp_pre
    refine Integrable.congr hexpr_int.integrable ?_
    have hae_rank : ∀ᵐ Q ∂(W.restrict (Plane.pt ⁻¹' E_mid_T)), Module.finrank ℝ Q.dir = n - 1 := by
      apply ae_restrict_of_ae
      exact ae_iff.mpr hWm.2
    filter_upwards [ae_restrict_mem (hEmidT_cl.preimage continuous_plane_pt).measurableSet, hae_rank] with Q hQE hQrank
    rcases hQE with ⟨z, hz, hpt_eq⟩
    have hz3 : ‖z‖ < 3 := by linarith [hz.2]
    have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := by rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2]
    have hopenQ : Q.pt ∈ TorusN.torusOpen n := hpt_eq ▸ TorusN.torusExp_mem_torusOpen hz6
    have hlogQ : TorusN.torusLog n Q.pt = z := by rw [← hpt_eq, TorusN.torusLog_torusExp hz6]
    let Q_e : Submodule ℝ (Eu n) := Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
    let bQ := stdOrthonormalBasis ℝ Q_e
    have hQe_dim : Module.finrank ℝ Q_e = n - 1 := by
      have hdlog_inj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt) := fun a b hab => by
        have ha := TorusN.mfderiv_torusExp_comp_torusLog hopenQ a
        have hb := TorusN.mfderiv_torusExp_comp_torusLog hopenQ b
        change (a : Eu n) = (b : Eu n); rw [← ha, ← hb, hab]
      let e : Q.dir ≃ₗ[ℝ] Q_e := Submodule.equivMapOfInjective
        (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap hdlog_inj Q.dir
      exact e.finrank_eq.symm.trans hQrank
    have hproj_norm : (∑ i : Fin (Module.finrank ℝ Q_e), (inner ℝ (bQ i : Eu n) z) ^ 2) =
        ‖z‖ ^ 2 - ‖z - Q_e.starProjection z‖ ^ 2 := by
      have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection z Q_e
      rw [Submodule.starProjection_orthogonal_val] at hpyth
      rw [hpyth, add_sub_cancel_right]
      simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using!
        bQ.sum_sq_inner_right (Q_e.orthogonalProjectionOnto z)
    have hevX : X₁ =ᶠ[𝓝 z] fun w => g₁ w • w := by
      filter_upwards [(continuous_norm.tendsto z).eventually_le_const hz3] with w hw
      simp [X₁, hχ_one ‖w‖ hw]
    have hg₁_fd : ∀ v : Eu n, fderiv ℝ g₁ z v =
        -((n - 1 : ℕ) : ℝ) * (‖z‖ ^ 2 + 1) ^ p₂ * inner ℝ z v := fun v => by
      have h1 : HasFDerivAt (fun w : Eu n => ‖w‖ ^ 2 + 1) ((2 : ℝ) • innerSL ℝ z) z := by
        simpa only [two_smul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (1 : ℝ)
      have hpos : 0 < ‖z‖ ^ 2 + 1 := by positivity
      have hval := (h1.rpow_const (p := p₁) (Or.inl hpos.ne')).fderiv
      have hexp : p₁ - 1 = p₂ := by
        dsimp only [p₁, p₂]
        have : ((n + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) + 2 := by exact_mod_cast (show n + 1 = (n - 1) + 2 by omega)
        rw [this]; ring
      have h2p : p₁ * 2 = -((n - 1 : ℕ) : ℝ) := by dsimp only [p₁]; ring
      unfold g₁
      rw [hval, hexp, ← h2p]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    have hfdX : ∀ v : Eu n, fderiv ℝ X₁ z v = g₁ z • v + fderiv ℝ g₁ z v • z := fun v => by
      rw [hevX.fderiv_eq]
      have hd := (hg₁_cd.differentiable (by simp) z).hasFDerivAt.smul (hasFDerivAt_id z)
      exact congrArg (fun T : Eu n →L[ℝ] Eu n => T v) hd.fderiv
    have hJ₁_val : J₁ Q = ((n - 1 : ℕ) : ℝ) * (‖z‖ ^ 2 + 1) ^ p₂ * (1 + perpSq Q) := by
      rw [hJ₁_in Q (hEmidT_sub ⟨z, hz, hpt_eq⟩)]
      change (∑ i : Fin (Module.finrank ℝ Q_e),
        inner ℝ (bQ i : Eu n) (fderiv ℝ X₁ (TorusN.torusLog n Q.pt) (bQ i : Eu n))) = _
      simp_rw [hlogQ, hfdX, inner_add_right, real_inner_smul_right, hg₁_fd, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin (Module.finrank ℝ Q_e), g₁ z * inner ℝ (bQ i : Eu n) (bQ i : Eu n)) =
          ((n - 1 : ℕ) : ℝ) * g₁ z := by
        have hunit : ∀ i, inner ℝ (bQ i : Eu n) (bQ i : Eu n) = 1 := fun i => by
          exact (orthonormal_iff_ite.mp bQ.orthonormal i i).trans (ite_eq_left rfl)
        simp_rw [hunit, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hQe_dim]
      have h2 : (∑ i : Fin (Module.finrank ℝ Q_e),
          (-((n - 1 : ℕ) : ℝ) * (‖z‖ ^ 2 + 1) ^ p₂ * inner ℝ z (bQ i : Eu n)) * inner ℝ (bQ i : Eu n) z) =
          -((n - 1 : ℕ) : ℝ) * (‖z‖ ^ 2 + 1) ^ p₂ * (‖z‖ ^ 2 - ‖z - Q_e.starProjection z‖ ^ 2) := by
        rw [← hproj_norm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [real_inner_comm z (bQ i : Eu n)]; ring
      have hpos : 0 < ‖z‖ ^ 2 + 1 := by positivity
      have hrpow : (‖z‖ ^ 2 + 1) ^ p₁ = (‖z‖ ^ 2 + 1) ^ p₂ * (‖z‖ ^ 2 + 1) := by
        have hexp : p₂ + 1 = p₁ := by
          dsimp only [p₁, p₂]
          have : ((n + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) + 2 := by exact_mod_cast (show n + 1 = (n - 1) + 2 by omega)
          rw [this]; ring
        rw [← Real.rpow_add_one hpos.ne', hexp]
      rw [h1, h2]
      have hperp : perpSq Q = ‖z - Q_e.starProjection z‖ ^ 2 := by
        change ‖TorusN.torusLog n Q.pt - Q_e.starProjection (TorusN.torusLog n Q.pt)‖ ^ 2 = _
        rw [hlogQ]
      unfold g₁
      rw [hperp, hrpow]
      ring
    dsimp only [expr]
    rw [hlogQ, hJ₁_val]
    have hpos : 0 < ‖z‖ ^ 2 + 1 := by positivity
    have hmul_inv : (‖z‖ ^ 2 + 1) ^ (((n + 1 : ℕ) : ℝ) / 2) * (‖z‖ ^ 2 + 1) ^ p₂ = 1 := by
      rw [← Real.rpow_add hpos]
      simp [p₂]
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < n - 1 := by omega
      positivity
    calc ((n - 1 : ℕ) : ℝ)⁻¹ * (‖z‖ ^ 2 + 1) ^ (((n + 1 : ℕ) : ℝ) / 2) *
          (((n - 1 : ℕ) : ℝ) * (‖z‖ ^ 2 + 1) ^ p₂ * (1 + perpSq Q)) - 1
        = (((n - 1 : ℕ) : ℝ)⁻¹ * ((n - 1 : ℕ) : ℝ)) *
          ((‖z‖ ^ 2 + 1) ^ (((n + 1 : ℕ) : ℝ) / 2) * (‖z‖ ^ 2 + 1) ^ p₂) * (1 + perpSq Q) - 1 := by ring
      _ = 1 * 1 * (1 + perpSq Q) - 1 := by rw [inv_mul_cancel₀ hn1_ne, hmul_inv]
      _ = perpSq Q := by ring
  have hperpSq_zero_int : ∫ Q in Plane.pt ⁻¹' E_mid_T, perpSq Q ∂W = 0 := by
    -- For every `ε ∈ (0, 1]`, test `hdiv_zero` with `X_ε(z) := χ ‖z‖ * (‖z‖^2 + ε^2)^{-(n-1)/2} • z`!
    have hbd_ε : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) / 2)) *
            (∫ Q in Plane.pt ⁻¹' E_mid_T, perpSq Q ∂W) +
          Θ₀ * ((n - 1 : ℕ) : ℝ) * ((1 / (3 * ε)) / Real.sqrt ((1 / (3 * ε)) ^ 2 + 1)) ^ (n - 1) +
          Θ₀ * ((n - 1 : ℕ) : ℝ) *
            (∫ r in (3 : ℝ)..(7 / 2), deriv χ r * (r / Real.sqrt (r ^ 2 + ε ^ 2)) ^ (n - 1)) ≤ 0 := by
      intro ε hε0 hε1
      let p_exp : ℝ := -(((n - 1 : ℕ) : ℝ) / 2)
      let p_exp2 : ℝ := -(((n + 1 : ℕ) : ℝ) / 2)
      let g_ε : Eu n → ℝ := fun z => (‖z‖ ^ 2 + ε ^ 2) ^ p_exp
      let X_ε : Eu n → Eu n := fun z => (χ ‖z‖ * g_ε z) • z
      have hgε_cd : ContDiff ℝ ∞ g_ε :=
        (contDiff_norm_sq ℝ |>.add contDiff_const).rpow_const_of_ne fun z => by positivity
      have hXε_cd : ContDiff ℝ ∞ X_ε := by
        refine contDiff_iff_contDiffAt.mpr fun z₀ => ?_
        by_cases hz₀ : ‖z₀‖ < 3
        · have h1 : ContDiffAt ℝ ∞ (fun z : Eu n => g_ε z • z) z₀ := hgε_cd.contDiffAt.smul contDiffAt_id
          refine h1.congr_of_eventuallyEq ?_
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz₀] with z hz
          simp [X_ε, hχ_one ‖z‖ hz.le]
        · push Not at hz₀
          have hz_ne : z₀ ≠ 0 := fun h => by rw [h, norm_zero] at hz₀; linarith
          have hnorm_cd : ContDiffAt ℝ ∞ (fun z : Eu n => ‖z‖) z₀ := contDiffAt_norm ℝ hz_ne
          exact ((hχ_cd.contDiffAt.comp z₀ hnorm_cd).mul hgε_cd.contDiffAt).smul contDiffAt_id
      have hXε_out : ∀ z : Eu n, 7 / 2 ≤ ‖z‖ → X_ε z = 0 := fun z hz => by
        simp [X_ε, hχ_zero ‖z‖ hz]
      obtain ⟨J₁ε, hJ₁ε_c, hJ₁ε_in, hJ₁ε_int0⟩ := hdiv_zero X_ε hXε_cd hXε_out
      -- Compute the pointwise divergence lower bound for every `Q` with `Q.pt ∈ U_T` and `finrank Q.dir = n - 1`!
      let divX : Plane n TMan → ℝ := fun Q =>
        ∑ i : Fin (Module.finrank ℝ (Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap : Submodule ℝ (Eu n))),
          let bQ := stdOrthonormalBasis ℝ (Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap : Submodule ℝ (Eu n))
          inner ℝ (bQ i : Eu n) (fderiv ℝ X_ε (TorusN.torusLog n Q.pt) (bQ i : Eu n))
      let lb : Plane n TMan → ℝ := fun Q =>
        let z := TorusN.torusLog n Q.pt
        (if Q.pt ∈ E_mid_T then ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ p_exp2 * perpSq Q else 0) +
        (if Q.pt ∈ TorusN.torusExp n '' {w : Eu n | 0 < ‖w‖ ∧ ‖w‖ < 1 / 3} then
          ((n - 1 : ℕ) : ℝ) * ε ^ 2 * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 else 0) +
        (if Q.pt ∈ TorusN.torusExp n '' {w : Eu n | 11 / 4 < ‖w‖ ∧ ‖w‖ < 19 / 5} then
          deriv χ ‖z‖ * ‖z‖ * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp else 0)
      have hdiv_ge : ∀ Q : Plane n TMan, Q.pt ∈ U_T → Module.finrank ℝ Q.dir = n - 1 → lb Q ≤ divX Q := by
        intro Q hQU hQrank
        rcases hQU with ⟨z, hz, hpt_eq⟩
        have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz
        have hopenQ : Q.pt ∈ TorusN.torusOpen n := hpt_eq ▸ TorusN.torusExp_mem_torusOpen hz6
        have hlogQ : TorusN.torusLog n Q.pt = z := by rw [← hpt_eq, TorusN.torusLog_torusExp hz6]
        let Q_e : Submodule ℝ (Eu n) := Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
        let bQ := stdOrthonormalBasis ℝ Q_e
        have hQe_dim : Module.finrank ℝ Q_e = n - 1 := by
          have hdlog_inj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt) := fun a b hab => by
            have ha := TorusN.mfderiv_torusExp_comp_torusLog hopenQ a
            have hb := TorusN.mfderiv_torusExp_comp_torusLog hopenQ b
            change (a : Eu n) = (b : Eu n); rw [← ha, ← hb, hab]
          exact (Submodule.equivMapOfInjective
            (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
            hdlog_inj Q.dir).finrank_eq.symm.trans hQrank
        -- Compute `∑ i, (inner z (bQ i))^2 = ‖z‖^2 - perpSq Q`!
        have hproj_norm : (∑ i : Fin (Module.finrank ℝ Q_e), (inner ℝ (bQ i : Eu n) z) ^ 2) =
            ‖z‖ ^ 2 - ‖z - Q_e.starProjection z‖ ^ 2 := by
          rw [Q_e.norm_sq_eq_add_norm_sq_starProjection z,
            Submodule.starProjection_orthogonal_val, add_sub_cancel_right]
          simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using!
            bQ.sum_sq_inner_right (Q_e.orthogonalProjectionOnto z)
        -- Compute `fderiv ℝ g_ε z v = -(n - 1) * (‖z‖^2 + ε^2)^{p_exp2} * inner ℝ z v`!
        have hgε_fd : ∀ v : Eu n, fderiv ℝ g_ε z v =
            -((n - 1 : ℕ) : ℝ) * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 * inner ℝ z v := fun v => by
          have h1 : HasFDerivAt (fun w : Eu n => ‖w‖ ^ 2 + ε ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
            simpa only [two_smul] using
              (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (ε ^ 2)
          have hpos : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
          have h2 : HasDerivAt (fun t : ℝ => t ^ p_exp) (p_exp * (‖z‖ ^ 2 + ε ^ 2) ^ (p_exp - 1)) (‖z‖ ^ 2 + ε ^ 2) :=
            Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
          have hcomp := h2.comp_hasFDerivAt z h1
          have hfe := hcomp.fderiv
          have hval := congrArg (fun T : Eu n →L[ℝ] ℝ => T v) hfe
          simp only [smul_apply, innerSL_apply_apply, smul_eq_mul] at hval
          have hexp : p_exp - 1 = p_exp2 := by
            dsimp only [p_exp, p_exp2]
            have hn1 : ((n + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) + 2 := by
              have : n + 1 = (n - 1) + 2 := by omega
              exact_mod_cast this
            rw [hn1]; ring
          have h2p : p_exp * 2 = -((n - 1 : ℕ) : ℝ) := by dsimp only [p_exp]; ring
          refine hval.trans ?_
          rw [hexp, ← h2p]
          ring
        -- Split into `‖z‖ < 3` and `3 ≤ ‖z‖`!
        have hpos_r : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
        have hrpow_mul : (‖z‖ ^ 2 + ε ^ 2) ^ p_exp = (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 * (‖z‖ ^ 2 + ε ^ 2) := by
          have hexp : p_exp2 + 1 = p_exp := by
            dsimp only [p_exp, p_exp2]
            have : ((n + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) + 2 := by exact_mod_cast (show n + 1 = (n - 1) + 2 by omega)
            rw [this]; ring
          rw [← Real.rpow_add_one hpos_r.ne', hexp]
        have hdiv_formula :
            ((n - 1 : ℕ) : ℝ) * χ ‖z‖ * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 *
              (ε ^ 2 + ‖z - Q_e.starProjection z‖ ^ 2) +
            deriv χ ‖z‖ * ‖z‖ * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp ≤ divX Q := by
          by_cases hz3 : ‖z‖ < 3
          · have hχ1 : χ ‖z‖ = 1 := hχ_one ‖z‖ hz3.le
            have hdχ0 : deriv χ ‖z‖ = 0 := by
              have hev : χ =ᶠ[𝓝 ‖z‖] fun _ => (1 : ℝ) := by
                filter_upwards [Iio_mem_nhds hz3] with r hr; exact hχ_one r hr.le
              rw [hev.deriv_eq, deriv_const]
            have hevX : X_ε =ᶠ[𝓝 z] fun w => g_ε w • w := by
              filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz3] with w hw
              simp [X_ε, hχ_one ‖w‖ hw.le]
            have hfdX : ∀ v : Eu n, fderiv ℝ X_ε z v = g_ε z • v + fderiv ℝ g_ε z v • z := fun v => by
              rw [hevX.fderiv_eq]
              have hd := (hgε_cd.differentiable (by simp) z).hasFDerivAt.smul (hasFDerivAt_id z)
              have hval := congrArg (fun T : Eu n →L[ℝ] Eu n => T v) hd.fderiv
              exact hval
            have hdiv_eq : divX Q =
                ((n - 1 : ℕ) : ℝ) * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 * (ε ^ 2 + ‖z - Q_e.starProjection z‖ ^ 2) := by
              dsimp only [divX]
              simp_rw [hlogQ, hfdX, inner_add_right, real_inner_smul_right, hgε_fd,
                Finset.sum_add_distrib]
              have h1 : (∑ i : Fin (Module.finrank ℝ Q_e), g_ε z * inner ℝ (bQ i : Eu n) (bQ i : Eu n)) =
                  ((n - 1 : ℕ) : ℝ) * g_ε z := by
                have hunit : ∀ i, inner ℝ (bQ i : Eu n) (bQ i : Eu n) = 1 := fun i => by
                  exact (orthonormal_iff_ite.mp bQ.orthonormal i i).trans (ite_eq_left rfl)
                simp_rw [hunit, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hQe_dim]
              have h2 : (∑ i : Fin (Module.finrank ℝ Q_e),
                  (-((n - 1 : ℕ) : ℝ) * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 * inner ℝ z (bQ i : Eu n)) *
                    inner ℝ (bQ i : Eu n) z) =
                  -((n - 1 : ℕ) : ℝ) * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 *
                    (‖z‖ ^ 2 - ‖z - Q_e.starProjection z‖ ^ 2) := by
                rw [← hproj_norm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [real_inner_comm z (bQ i : Eu n)]; ring
              rw [h1, h2]
              dsimp only [g_ε]
              rw [hrpow_mul]; ring
            rw [hdiv_eq, hχ1, hdχ0]; linarith
          · push Not at hz3
            have hzn_pos : 0 < ‖z‖ := by linarith
            have hnorm := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt
              (pow_ne_zero 2 hzn_pos.ne')
            simp only [Real.sqrt_sq, norm_nonneg, two_smul] at hnorm
            have hnorm_fd : ∀ v : Eu n, fderiv ℝ (fun w : Eu n => ‖w‖) z v = inner ℝ z v / ‖z‖ := fun v => by
              rw [hnorm.fderiv]
              change 1 / (2 * ‖z‖) * (inner ℝ z v + inner ℝ z v) = _
              rw [← two_mul]
              field_simp
            have hχ_fd : HasFDerivAt (fun w : Eu n => χ ‖w‖)
                ((deriv χ ‖z‖) • fderiv ℝ (fun w : Eu n => ‖w‖) z) z :=
              (hχ_cd.differentiable (by simp) ‖z‖).hasDerivAt.comp_hasFDerivAt z
                hnorm.differentiableAt.hasFDerivAt
            have hprod_fd := hχ_fd.mul (hgε_cd.differentiable (by simp) z).hasFDerivAt
            have hX_fd := hprod_fd.smul (hasFDerivAt_id z)
            have hfdX : ∀ v : Eu n, fderiv ℝ X_ε z v =
                (χ ‖z‖ * g_ε z) • v +
                (deriv χ ‖z‖ * (inner ℝ z v / ‖z‖) * g_ε z + χ ‖z‖ * fderiv ℝ g_ε z v) • z := fun v => by
              have hval := congrArg (fun T : Eu n →L[ℝ] Eu n => T v) hX_fd.fderiv
              simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
                ContinuousLinearMap.id_apply, smul_eq_mul, hnorm_fd, Pi.mul_apply, id_eq] at hval
              rw [add_comm (χ ‖z‖ * fderiv ℝ g_ε z v), mul_comm (g_ε z)] at hval
              exact hval
            have hdiv_eq : divX Q =
                ((n - 1 : ℕ) : ℝ) * χ ‖z‖ * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 * (ε ^ 2 + ‖z - Q_e.starProjection z‖ ^ 2) +
                (deriv χ ‖z‖ / ‖z‖) * g_ε z * (‖z‖ ^ 2 - ‖z - Q_e.starProjection z‖ ^ 2) := by
              dsimp only [divX]
              simp_rw [hlogQ, hfdX, inner_add_right, real_inner_smul_right, hgε_fd,
                Finset.sum_add_distrib]
              have h1 : (∑ i : Fin (Module.finrank ℝ Q_e), (χ ‖z‖ * g_ε z) * inner ℝ (bQ i : Eu n) (bQ i : Eu n)) =
                  ((n - 1 : ℕ) : ℝ) * χ ‖z‖ * g_ε z := by
                have hunit : ∀ i, inner ℝ (bQ i : Eu n) (bQ i : Eu n) = 1 := fun i => by
                  exact (orthonormal_iff_ite.mp bQ.orthonormal i i).trans (ite_eq_left rfl)
                simp_rw [hunit, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hQe_dim]
                ring
              have h2 : (∑ i : Fin (Module.finrank ℝ Q_e),
                  (deriv χ ‖z‖ * (inner ℝ z (bQ i : Eu n) / ‖z‖) * g_ε z +
                    χ ‖z‖ * (-((n - 1 : ℕ) : ℝ) * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 * inner ℝ z (bQ i : Eu n))) *
                    inner ℝ (bQ i : Eu n) z) =
                  ((deriv χ ‖z‖ / ‖z‖) * g_ε z - χ ‖z‖ * ((n - 1 : ℕ) : ℝ) * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2) *
                    (‖z‖ ^ 2 - ‖z - Q_e.starProjection z‖ ^ 2) := by
                rw [← hproj_norm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [real_inner_comm z (bQ i : Eu n)]; ring
              rw [h1, h2]
              dsimp only [g_ε]
              rw [hrpow_mul]; ring
            rw [hdiv_eq]
            have hterm_ge : deriv χ ‖z‖ * ‖z‖ * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp ≤
                (deriv χ ‖z‖ / ‖z‖) * g_ε z * (‖z‖ ^ 2 - ‖z - Q_e.starProjection z‖ ^ 2) := by
              have h1 : (deriv χ ‖z‖ / ‖z‖) * g_ε z * (‖z‖ ^ 2 - ‖z - Q_e.starProjection z‖ ^ 2) =
                  deriv χ ‖z‖ * ‖z‖ * g_ε z - (deriv χ ‖z‖ / ‖z‖) * g_ε z * ‖z - Q_e.starProjection z‖ ^ 2 := by
                field_simp [hzn_pos.ne']
              rw [h1]
              have hnonpos : (deriv χ ‖z‖ / ‖z‖) * g_ε z * ‖z - Q_e.starProjection z‖ ^ 2 ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (hχ_deriv_nonpos ‖z‖) hzn_pos.le)
                    (Real.rpow_nonneg hpos_r.le _)) (sq_nonneg _)
              dsimp only [g_ε]; linarith
            linarith
        -- Now deduce `lb Q ≤ divX Q` from `hdiv_formula`!
        refine le_trans ?_ hdiv_formula
        dsimp only [lb]; rw [hlogQ]
        have hpos_t1 : 0 ≤ ((n - 1 : ℕ) : ℝ) * χ ‖z‖ * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 * ‖z - Q_e.starProjection z‖ ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hχ_nn ‖z‖)) (Real.rpow_nonneg hpos_r.le _)) (sq_nonneg _)
        have hpos_t2 : 0 ≤ ((n - 1 : ℕ) : ℝ) * χ ‖z‖ * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 * ε ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hχ_nn ‖z‖)) (Real.rpow_nonneg hpos_r.le _)) (sq_nonneg _)
        have h1 : (if Q.pt ∈ E_mid_T then ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ p_exp2 * perpSq Q else 0) ≤
            ((n - 1 : ℕ) : ℝ) * χ ‖z‖ * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 * ‖z - Q_e.starProjection z‖ ^ 2 := by
          split_ifs with hm
          · rcases hm with ⟨z', hz', hz'eq⟩
            have hzz' : z' = z := by
              have := congrArg (TorusN.torusLog n) (hz'eq.trans hpt_eq.symm)
              rwa [TorusN.torusLog_torusExp (by rw [Metric.mem_ball, dist_zero_right]; linarith [hz'.2]),
                TorusN.torusLog_torusExp hz6] at this
            subst z'
            have hχ1 : χ ‖z‖ = 1 := hχ_one ‖z‖ (by linarith [hz'.2])
            have hr_le : ‖z‖ ^ 2 + ε ^ 2 ≤ 10 := by nlinarith [hz'.2, norm_nonneg z]
            have hrpow_ge : (10 : ℝ) ^ p_exp2 ≤ (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 :=
              Real.rpow_le_rpow_of_nonpos hpos_r hr_le (by
                dsimp only [p_exp2]
                exact neg_nonpos.mpr (by positivity))
            have hperp_eq : perpSq Q = ‖z - Q_e.starProjection z‖ ^ 2 := by simp [perpSq, hlogQ, Q_e]
            rw [hχ1, mul_one, hperp_eq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_ge (by positivity)) (sq_nonneg _)
          · exact hpos_t1
        have h2 : (if Q.pt ∈ TorusN.torusExp n '' {w : Eu n | 0 < ‖w‖ ∧ ‖w‖ < 1 / 3} then
              ((n - 1 : ℕ) : ℝ) * ε ^ 2 * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 else 0) ≤
            ((n - 1 : ℕ) : ℝ) * χ ‖z‖ * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp2 * ε ^ 2 := by
          split_ifs with hm
          · rcases hm with ⟨z', hz', hz'eq⟩
            have hzz' : z' = z := by
              have := congrArg (TorusN.torusLog n) (hz'eq.trans hpt_eq.symm)
              rwa [TorusN.torusLog_torusExp (by rw [Metric.mem_ball, dist_zero_right]; linarith [hz'.2]),
                TorusN.torusLog_torusExp hz6] at this
            subst z'
            rw [hχ_one ‖z‖ (by linarith [hz'.2]), mul_one]; linarith
          · exact hpos_t2
        have h3 : (if Q.pt ∈ TorusN.torusExp n '' {w : Eu n | 11 / 4 < ‖w‖ ∧ ‖w‖ < 19 / 5} then
              deriv χ ‖z‖ * ‖z‖ * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp else 0) =
            deriv χ ‖z‖ * ‖z‖ * (‖z‖ ^ 2 + ε ^ 2) ^ p_exp := by
          split_ifs with hm
          · rfl
          · have hnot : ¬ (11 / 4 < ‖z‖ ∧ ‖z‖ < 19 / 5) := fun h => hm ⟨z, h, hpt_eq⟩
            have hdχ0 : deriv χ ‖z‖ = 0 := by
              rcases lt_or_ge ‖z‖ 3 with hlt | hge
              · have hev : χ =ᶠ[𝓝 ‖z‖] fun _ => (1 : ℝ) := by
                  filter_upwards [Iio_mem_nhds hlt] with r hr; exact hχ_one r hr.le
                rw [hev.deriv_eq, deriv_const]
              · have hgt : 7 / 2 < ‖z‖ := by
                  by_contra hle; push Not at hle
                  exact hnot ⟨by linarith, by linarith⟩
                have hev : χ =ᶠ[𝓝 ‖z‖] fun _ => (0 : ℝ) := by
                  filter_upwards [Ioi_mem_nhds hgt] with r hr; exact hχ_zero r hr.le
                rw [hev.deriv_eq, deriv_const]
            simp [hdχ0]
        rw [h3]; linarith
      -- Integrate `lb Q ≤ divX Q = J₁ε Q` over `Plane.pt ⁻¹' U_T`!
      have hJ₁ε_int : IntegrableOn J₁ε (Plane.pt ⁻¹' U_T) W :=
        (hJ₁ε_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
      let B_in_T : Set TMan := TorusN.torusExp n '' {w : Eu n | 0 < ‖w‖ ∧ ‖w‖ < 1 / 3}
      let A_out_T : Set TMan := TorusN.torusExp n '' {w : Eu n | 11 / 4 < ‖w‖ ∧ ‖w‖ < 19 / 5}
      have hBin_open : IsOpen B_in_T := TorusN.isOpen_torusExp_image
        ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
        fun w hw => by rw [Metric.mem_ball, dist_zero_right]; linarith [hw.2]
      have hAout_open : IsOpen A_out_T := TorusN.isOpen_torusExp_image
        ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
        fun w hw => by rw [Metric.mem_ball, dist_zero_right]; linarith [hw.2]
      have hBin_sub : B_in_T ⊆ U_T := image_mono fun w hw => by rw [Metric.mem_ball, dist_zero_right]; linarith [hw.2]
      have hAout_sub : A_out_T ⊆ U_T := image_mono fun w hw => by rw [Metric.mem_ball, dist_zero_right]; linarith [hw.2]
      let h_in : ℝ → ℝ := fun r => ((n - 1 : ℕ) : ℝ) * ε ^ 2 * (r ^ 2 + ε ^ 2) ^ p_exp2
      let h_out : ℝ → ℝ := fun r => deriv χ r * r * (r ^ 2 + ε ^ 2) ^ p_exp
      have hhin_c : Continuous h_in :=
        continuous_const.mul (((continuous_pow 2).add continuous_const).rpow_const fun r =>
          Or.inl (show r ^ 2 + ε ^ 2 ≠ 0 by positivity))
      have hhout_c : Continuous h_out :=
        (((hχ_cd.continuous_deriv (by simp)).mul continuous_id).mul
          (((continuous_pow 2).add continuous_const).rpow_const fun r =>
            Or.inl (show r ^ 2 + ε ^ 2 ≠ 0 by positivity)))
      have ht1_int : IntegrableOn (fun Q : Plane n TMan =>
          if Q.pt ∈ E_mid_T then ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ p_exp2 * perpSq Q else 0) (Plane.pt ⁻¹' U_T) W := by
        have h1 : IntegrableOn (fun Q : Plane n TMan => ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ p_exp2 * perpSq Q)
            (Plane.pt ⁻¹' E_mid_T) W := hperpSq_int.const_mul _
        have h2 : Integrable ((Plane.pt (n := n) (M := TMan) ⁻¹' E_mid_T).indicator
            (fun Q => ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ p_exp2 * perpSq Q)) W :=
          (integrable_indicator_iff (hEmidT_cl.preimage continuous_plane_pt).measurableSet).mpr h1
        exact h2.integrableOn.congr_fun (fun Q _ => by by_cases h : Q.pt ∈ E_mid_T <;> simp [h])
          (hUT_open.preimage continuous_plane_pt).measurableSet
      have ht2_int : IntegrableOn (fun Q : Plane n TMan =>
          if Q.pt ∈ B_in_T then h_in ‖TorusN.torusLog n Q.pt‖ else 0) (Plane.pt ⁻¹' U_T) W := by
        have hcont_in : ContinuousOn (fun Q : Plane n TMan => h_in ‖TorusN.torusLog n Q.pt‖) (Plane.pt ⁻¹' B_in_T) :=
          hhin_c.comp_continuousOn (((TorusN.contMDiffOn_torusLog n).continuousOn.mono
            (hBin_sub.trans hUT_sub_open)).norm.comp continuous_plane_pt.continuousOn fun _ h => h)
        have hbdd : ∃ C : ℝ, ∀ Q ∈ (Plane.pt (n := n) (M := TMan)) ⁻¹' B_in_T, ‖h_in ‖TorusN.torusLog n Q.pt‖‖ ≤ C := by
          obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 3)).exists_bound_of_continuousOn hhin_c.continuousOn
          exact ⟨C, fun Q ⟨w, hw, hwe⟩ => by
            have hlog : TorusN.torusLog n Q.pt = w := by
              rw [← hwe, TorusN.torusLog_torusExp (by rw [Metric.mem_ball, dist_zero_right]; linarith [hw.2])]
            rw [hlog]; exact hC ‖w‖ ⟨hw.1.le, hw.2.le⟩⟩
        rcases hbdd with ⟨C, hC⟩
        have h1 : IntegrableOn (fun Q : Plane n TMan => h_in ‖TorusN.torusLog n Q.pt‖) (Plane.pt ⁻¹' B_in_T) W :=
          Integrable.mono' (integrable_const C)
            (hcont_in.aestronglyMeasurable (hBin_open.preimage continuous_plane_pt).measurableSet)
            ((ae_restrict_mem (hBin_open.preimage continuous_plane_pt).measurableSet).mono hC)
        have h2 := (integrable_indicator_iff (hBin_open.preimage continuous_plane_pt).measurableSet).mpr h1
        exact h2.integrableOn.congr_fun (fun Q _ => by by_cases h : Q.pt ∈ B_in_T <;> simp [h])
          (hUT_open.preimage continuous_plane_pt).measurableSet
      have ht3_int : IntegrableOn (fun Q : Plane n TMan =>
          if Q.pt ∈ A_out_T then h_out ‖TorusN.torusLog n Q.pt‖ else 0) (Plane.pt ⁻¹' U_T) W := by
        have hcont_out : ContinuousOn (fun Q : Plane n TMan => h_out ‖TorusN.torusLog n Q.pt‖) (Plane.pt ⁻¹' A_out_T) :=
          hhout_c.comp_continuousOn (((TorusN.contMDiffOn_torusLog n).continuousOn.mono
            (hAout_sub.trans hUT_sub_open)).norm.comp continuous_plane_pt.continuousOn fun _ h => h)
        have hbdd : ∃ C : ℝ, ∀ Q ∈ (Plane.pt (n := n) (M := TMan)) ⁻¹' A_out_T, ‖h_out ‖TorusN.torusLog n Q.pt‖‖ ≤ C := by
          obtain ⟨C, hC⟩ := (isCompact_Icc (a := (11 / 4 : ℝ)) (b := 19 / 5)).exists_bound_of_continuousOn hhout_c.continuousOn
          exact ⟨C, fun Q ⟨w, hw, hwe⟩ => by
            have hlog : TorusN.torusLog n Q.pt = w := by
              rw [← hwe, TorusN.torusLog_torusExp (by rw [Metric.mem_ball, dist_zero_right]; linarith [hw.2])]
            rw [hlog]; exact hC ‖w‖ ⟨hw.1.le, hw.2.le⟩⟩
        rcases hbdd with ⟨C, hC⟩
        have h1 : IntegrableOn (fun Q : Plane n TMan => h_out ‖TorusN.torusLog n Q.pt‖) (Plane.pt ⁻¹' A_out_T) W :=
          Integrable.mono' (integrable_const C)
            (hcont_out.aestronglyMeasurable (hAout_open.preimage continuous_plane_pt).measurableSet)
            ((ae_restrict_mem (hAout_open.preimage continuous_plane_pt).measurableSet).mono hC)
        have h2 := (integrable_indicator_iff (hAout_open.preimage continuous_plane_pt).measurableSet).mpr h1
        exact h2.integrableOn.congr_fun (fun Q _ => by by_cases h : Q.pt ∈ A_out_T <;> simp [h])
          (hUT_open.preimage continuous_plane_pt).measurableSet
      have hlb_int : IntegrableOn lb (Plane.pt ⁻¹' U_T) W := (ht1_int.add ht2_int).add ht3_int
      have hle_ae : ∀ᵐ Q ∂(W.restrict (Plane.pt ⁻¹' U_T)), lb Q ≤ J₁ε Q := by
        have hae_rank : ∀ᵐ Q ∂(W.restrict (Plane.pt ⁻¹' U_T)), Module.finrank ℝ Q.dir = n - 1 := by
          have h0 : (W.restrict (Plane.pt ⁻¹' U_T)) {Q | Module.finrank ℝ Q.dir ≠ n - 1} = 0 :=
            measure_mono_null subset_rfl (le_antisymm ((Measure.restrict_le_self _).trans hWm.2.le) bot_le)
          exact ae_iff.mpr h0
        filter_upwards [ae_restrict_mem (hUT_open.preimage continuous_plane_pt).measurableSet, hae_rank] with Q hQU hQrank
        rw [hJ₁ε_in Q hQU]
        exact hdiv_ge Q hQU hQrank
      have hint_le : ∫ Q in Plane.pt ⁻¹' U_T, lb Q ∂W ≤ 0 := by
        rw [← hJ₁ε_int0]; exact setIntegral_mono_ae_restrict hlb_int hJ₁ε_int hle_ae
      -- Split `∫ lb` into the 3 terms and compute terms 2 & 3 via `radial_integral_eq_of_ball_power`!
      have hsplit_lb : ∫ Q in Plane.pt ⁻¹' U_T, lb Q ∂W =
          ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ p_exp2 * (∫ Q in Plane.pt ⁻¹' E_mid_T, perpSq Q ∂W) +
          (∫ p in B_in_T, h_in ‖TorusN.torusLog n p‖ ∂(varifoldWeight W)) +
          (∫ p in A_out_T, h_out ‖TorusN.torusLog n p‖ ∂(varifoldWeight W)) := by
        have hadd1 : ∫ Q in Plane.pt ⁻¹' U_T, lb Q ∂W =
            (∫ Q in Plane.pt ⁻¹' U_T, (if Q.pt ∈ E_mid_T then ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ p_exp2 * perpSq Q else 0) ∂W) +
            (∫ Q in Plane.pt ⁻¹' U_T, (if Q.pt ∈ B_in_T then h_in ‖TorusN.torusLog n Q.pt‖ else 0) ∂W) +
            (∫ Q in Plane.pt ⁻¹' U_T, (if Q.pt ∈ A_out_T then h_out ‖TorusN.torusLog n Q.pt‖ else 0) ∂W) := by
          rw [← integral_add' ht1_int ht2_int]
          exact integral_add' (ht1_int.add ht2_int) ht3_int
        rw [hadd1]
        have heq1 : ∫ Q in Plane.pt ⁻¹' U_T, (if Q.pt ∈ E_mid_T then ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ p_exp2 * perpSq Q else 0) ∂W =
            ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ p_exp2 * (∫ Q in Plane.pt ⁻¹' E_mid_T, perpSq Q ∂W) := by
          rw [← integral_const_mul]
          have h1 : (fun Q : Plane n TMan => if Q.pt ∈ E_mid_T then ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ p_exp2 * perpSq Q else 0) =
              (Plane.pt ⁻¹' E_mid_T).indicator (fun Q => ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ p_exp2 * perpSq Q) := by
            funext Q; by_cases h : Q.pt ∈ E_mid_T <;> simp [h]
          rw [h1, setIntegral_indicator (hEmidT_cl.preimage continuous_plane_pt).measurableSet,
            inter_eq_right.mpr (preimage_mono hEmidT_sub)]
        have heq2 : ∫ Q in Plane.pt ⁻¹' U_T, (if Q.pt ∈ B_in_T then h_in ‖TorusN.torusLog n Q.pt‖ else 0) ∂W =
            ∫ p in B_in_T, h_in ‖TorusN.torusLog n p‖ ∂(varifoldWeight W) := by
          have h1 : (fun Q : Plane n TMan => if Q.pt ∈ B_in_T then h_in ‖TorusN.torusLog n Q.pt‖ else 0) =
              (Plane.pt ⁻¹' B_in_T).indicator (fun Q => h_in ‖TorusN.torusLog n Q.pt‖) := by
            funext Q; by_cases h : Q.pt ∈ B_in_T <;> simp [h]
          rw [h1, setIntegral_indicator (hBin_open.preimage continuous_plane_pt).measurableSet,
            inter_eq_right.mpr (preimage_mono hBin_sub),
            varifoldWeight, Measure.restrict_map continuous_plane_pt.measurable hBin_open.measurableSet]
          have hae_m : AEStronglyMeasurable (fun p => h_in ‖TorusN.torusLog n p‖)
              ((W.restrict (Plane.pt ⁻¹' B_in_T)).map Plane.pt) := by
            rw [← Measure.restrict_map continuous_plane_pt.measurable hBin_open.measurableSet]
            exact (hhin_c.comp_continuousOn ((TorusN.contMDiffOn_torusLog n).continuousOn.mono
              (hBin_sub.trans hUT_sub_open)).norm).aestronglyMeasurable hBin_open.measurableSet
          exact (integral_map continuous_plane_pt.measurable.aemeasurable hae_m).symm
        have heq3 : ∫ Q in Plane.pt ⁻¹' U_T, (if Q.pt ∈ A_out_T then h_out ‖TorusN.torusLog n Q.pt‖ else 0) ∂W =
            ∫ p in A_out_T, h_out ‖TorusN.torusLog n p‖ ∂(varifoldWeight W) := by
          have h1 : (fun Q : Plane n TMan => if Q.pt ∈ A_out_T then h_out ‖TorusN.torusLog n Q.pt‖ else 0) =
              (Plane.pt ⁻¹' A_out_T).indicator (fun Q => h_out ‖TorusN.torusLog n Q.pt‖) := by
            funext Q; by_cases h : Q.pt ∈ A_out_T <;> simp [h]
          rw [h1, setIntegral_indicator (hAout_open.preimage continuous_plane_pt).measurableSet,
            inter_eq_right.mpr (preimage_mono hAout_sub),
            varifoldWeight, Measure.restrict_map continuous_plane_pt.measurable hAout_open.measurableSet]
          have hae_m : AEStronglyMeasurable (fun p => h_out ‖TorusN.torusLog n p‖)
              ((W.restrict (Plane.pt ⁻¹' A_out_T)).map Plane.pt) := by
            rw [← Measure.restrict_map continuous_plane_pt.measurable hAout_open.measurableSet]
            exact (hhout_c.comp_continuousOn ((TorusN.contMDiffOn_torusLog n).continuousOn.mono
              (hAout_sub.trans hUT_sub_open)).norm).aestronglyMeasurable hAout_open.measurableSet
          exact (integral_map continuous_plane_pt.measurable.aemeasurable hae_m).symm
        rw [heq1, heq2, heq3]
      -- Compute term 2 by exact 1D FTC with antiderivative `F(r) = Θ₀ * (n-1) * (r / √(r^2 + ε^2))^(n-1)`!
      have hterm2_eq : ∫ p in B_in_T, h_in ‖TorusN.torusLog n p‖ ∂(varifoldWeight W) =
          Θ₀ * ((n - 1 : ℕ) : ℝ) * ((1 / (3 * ε)) / Real.sqrt ((1 / (3 * ε)) ^ 2 + 1)) ^ (n - 1) := by
        rw [radial_integral_eq_of_ball_power hn (varifoldWeight W) hμ_fin le_rfl (by norm_num) (by norm_num)
          hΘ₀ hball_in (fun _ => hzero) h_in hhin_c]
        let F_in : ℝ → ℝ := fun r => Θ₀ * ((n - 1 : ℕ) : ℝ) * (r / Real.sqrt (r ^ 2 + ε ^ 2)) ^ (n - 1)
        have hF_deriv : ∀ r ∈ uIcc (0 : ℝ) (1 / 3),
            HasDerivAt F_in (h_in r * (Θ₀ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2))) r := fun r _ => by
          have hpos : 0 < r ^ 2 + ε ^ 2 := by positivity
          have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + ε ^ 2))
              ((2 * r) / (2 * Real.sqrt (r ^ 2 + ε ^ 2))) r := by
            have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * r) r := by
              simpa using (hasDerivAt_pow 2 r).add_const (ε ^ 2)
            exact h1.sqrt hpos.ne'
          have hquot : HasDerivAt (fun t : ℝ => t / Real.sqrt (t ^ 2 + ε ^ 2))
              (ε ^ 2 / (Real.sqrt (r ^ 2 + ε ^ 2)) ^ 3) r := by
            refine ((hasDerivAt_id' r).fun_div hsq (Real.sqrt_pos.mpr hpos).ne').congr_deriv ?_
            have hsq2 : Real.sqrt (r ^ 2 + ε ^ 2) ^ 2 = r ^ 2 + ε ^ 2 := Real.sq_sqrt hpos.le
            have hne : Real.sqrt (r ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
            field_simp [hne]
            nlinarith [hsq2]
          have hpow := (hasDerivAt_pow (n - 1) (r / Real.sqrt (r ^ 2 + ε ^ 2))).comp r hquot
          have hmul := hpow.const_mul (Θ₀ * ((n - 1 : ℕ) : ℝ))
          refine hmul.congr_deriv ?_
          have hsub : n - 1 - 1 = n - 2 := by omega
          have hne : Real.sqrt (r ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          have hrpow_eq : (r ^ 2 + ε ^ 2) ^ p_exp2 = ((Real.sqrt (r ^ 2 + ε ^ 2)) ^ (n + 1))⁻¹ := by
            dsimp only [p_exp2]
            rw [Real.rpow_neg hpos.le, Real.rpow_div_two_eq_sqrt _ hpos.le, Real.rpow_natCast]
          have hpow_split : (Real.sqrt (r ^ 2 + ε ^ 2)) ^ (n + 1) =
              (Real.sqrt (r ^ 2 + ε ^ 2)) ^ (n - 2) * (Real.sqrt (r ^ 2 + ε ^ 2)) ^ 3 := by
            rw [← pow_add]; congr 1; omega
          dsimp only [h_in]; rw [hsub, hrpow_eq, hpow_split, div_pow]
          field_simp [hne] <;> ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
          ((hhin_c.mul (continuous_const.mul (continuous_pow (n - 2)))).intervalIntegrable _ _)]
        have hF0 : F_in 0 = 0 := by simp [F_in, zero_pow (by omega : n - 1 ≠ 0)]
        rw [hF0, sub_zero]
        dsimp only [F_in]; congr 2
        have hε_ne : ε ≠ 0 := hε0.ne'
        have h1 : Real.sqrt ((1 / 3 : ℝ) ^ 2 + ε ^ 2) = ε * Real.sqrt ((1 / (3 * ε)) ^ 2 + 1) := by
          rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
            Real.sq_sqrt (by positivity)]
          field_simp [hε_ne] <;> ring
        rw [h1]; field_simp [hε_ne]
      -- Compute term 3 (`deriv χ r = 0` outside `[3, 7/2]`)!
      have hterm3_eq : ∫ p in A_out_T, h_out ‖TorusN.torusLog n p‖ ∂(varifoldWeight W) =
          Θ₀ * ((n - 1 : ℕ) : ℝ) *
            ∫ r in (3 : ℝ)..(7 / 2), deriv χ r * (r / Real.sqrt (r ^ 2 + ε ^ 2)) ^ (n - 1) := by
        rw [radial_integral_eq_of_ball_power hn (varifoldWeight W) hμ_fin (by norm_num) (by norm_num) (by norm_num)
          hΘ₀ hball_out (fun h => by norm_num at h) h_out hhout_c]
        have hzero_l : ∀ r ∈ Ioo (11 / 4 : ℝ) 3, h_out r * (Θ₀ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2)) = 0 := fun r hr => by
          have hd0 : deriv χ r = 0 := by
            have hev : χ =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
              filter_upwards [Iio_mem_nhds hr.2] with s hs; exact hχ_one s hs.le
            rw [hev.deriv_eq, deriv_const]
          simp [h_out, hd0]
        have hzero_r : ∀ r ∈ Ioo (7 / 2 : ℝ) (19 / 5), h_out r * (Θ₀ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2)) = 0 := fun r hr => by
          have hd0 : deriv χ r = 0 := by
            have hev : χ =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
              filter_upwards [Ioi_mem_nhds hr.1] with s hs; exact hχ_zero s hs.le
            rw [hev.deriv_eq, deriv_const]
          simp [h_out, hd0]
        have hint_all : ∀ c d : ℝ, IntervalIntegrable (fun r => h_out r * (Θ₀ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2))) volume c d :=
          fun c d => (hhout_c.mul (continuous_const.mul (continuous_pow (n - 2)))).intervalIntegrable c d
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all (11 / 4) 3) (hint_all 3 (19 / 5)),
          ← intervalIntegral.integral_add_adjacent_intervals (hint_all 3 (7 / 2)) (hint_all (7 / 2) (19 / 5))]
        have hI1 : ∫ r in (11 / 4 : ℝ)..3, h_out r * (Θ₀ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2)) = 0 := by
          rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
            setIntegral_congr_fun measurableSet_Ioo hzero_l, integral_zero]
        have hI3 : ∫ r in (7 / 2 : ℝ)..(19 / 5), h_out r * (Θ₀ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2)) = 0 := by
          rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
            setIntegral_congr_fun measurableSet_Ioo hzero_r, integral_zero]
        rw [hI1, hI3, zero_add, add_zero, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r hr => ?_
        have hr_pos : 0 < r := by rw [uIcc_of_le (by norm_num)] at hr; linarith [hr.1]
        have hpos : 0 < r ^ 2 + ε ^ 2 := by positivity
        have hrpow_eq : (r ^ 2 + ε ^ 2) ^ p_exp = ((Real.sqrt (r ^ 2 + ε ^ 2)) ^ (n - 1))⁻¹ := by
          dsimp only [p_exp]
          rw [Real.rpow_neg hpos.le, Real.rpow_div_two_eq_sqrt _ hpos.le, Real.rpow_natCast]
        have hpow_r : r * r ^ (n - 2) = r ^ (n - 1) := by
          rw [← pow_succ']; congr 1; omega
        dsimp only [h_out]; rw [hrpow_eq, div_pow, div_eq_mul_inv]
        calc deriv χ r * r * ((Real.sqrt (r ^ 2 + ε ^ 2)) ^ (n - 1))⁻¹ * (Θ₀ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2))
            = Θ₀ * ((n - 1 : ℕ) : ℝ) * (deriv χ r * ((r * r ^ (n - 2)) * ((Real.sqrt (r ^ 2 + ε ^ 2)) ^ (n - 1))⁻¹)) := by ring
          _ = Θ₀ * ((n - 1 : ℕ) : ℝ) * (deriv χ r * (r ^ (n - 1) * ((Real.sqrt (r ^ 2 + ε ^ 2)) ^ (n - 1))⁻¹)) := by rw [hpow_r]
      rw [hsplit_lb, hterm2_eq, hterm3_eq] at hint_le
      exact hint_le
    -- Send `ε = 1 / (k + 1) → 0⁺` in `hbd_ε` to obtain `∫ E_mid_T, perpSq ≤ 0`!
    have hlim_le : ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) / 2)) *
        (∫ Q in Plane.pt ⁻¹' E_mid_T, perpSq Q ∂W) ≤ 0 := by
      let ε_k : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
      have hεk_pos : ∀ k, 0 < ε_k k := fun k => by dsimp only [ε_k]; positivity
      have hεk_le1 : ∀ k, ε_k k ≤ 1 := fun k => by
        dsimp only [ε_k]; exact div_le_one_of_le₀ (by linarith) (by positivity)
      have hεk_lim : Tendsto ε_k atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have ht2_lim : Tendsto (fun k =>
          Θ₀ * ((n - 1 : ℕ) : ℝ) * ((1 / (3 * ε_k k)) / Real.sqrt ((1 / (3 * ε_k k)) ^ 2 + 1)) ^ (n - 1))
          atTop (𝓝 (Θ₀ * ((n - 1 : ℕ) : ℝ))) := by
        have hrew : ∀ k, (1 / (3 * ε_k k)) / Real.sqrt ((1 / (3 * ε_k k)) ^ 2 + 1) =
            1 / Real.sqrt (1 + 9 * (ε_k k) ^ 2) := fun k => by
          have hpos : 0 < 3 * ε_k k := by positivity
          have h1 : Real.sqrt ((1 / (3 * ε_k k)) ^ 2 + 1) = (1 / (3 * ε_k k)) * Real.sqrt (1 + 9 * (ε_k k) ^ 2) := by
            rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
              Real.sq_sqrt (by positivity)]
            field_simp [(hεk_pos k).ne'] <;> ring
          rw [h1, div_mul_cancel_left₀ (one_div_ne_zero hpos.ne'), one_div]
        simp_rw [hrew]
        have hbase : Tendsto (fun k => 1 / Real.sqrt (1 + 9 * (ε_k k) ^ 2)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun k => 1 + 9 * (ε_k k) ^ 2) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.add ((hεk_lim.pow 2).const_mul 9)
          simpa only [one_div, Real.sqrt_one, inv_one] using h1.sqrt.inv₀ (by norm_num)
        simpa using (hbase.pow (n - 1)).const_mul (Θ₀ * ((n - 1 : ℕ) : ℝ))
      have ht3_lim : Tendsto (fun k =>
          Θ₀ * ((n - 1 : ℕ) : ℝ) *
            ∫ r in (3 : ℝ)..(7 / 2), deriv χ r * (r / Real.sqrt (r ^ 2 + (ε_k k) ^ 2)) ^ (n - 1))
          atTop (𝓝 (-(Θ₀ * ((n - 1 : ℕ) : ℝ)))) := by
        have hint_lim : Tendsto (fun k =>
            ∫ r in (3 : ℝ)..(7 / 2), deriv χ r * (r / Real.sqrt (r ^ 2 + (ε_k k) ^ 2)) ^ (n - 1))
            atTop (𝓝 (∫ r in (3 : ℝ)..(7 / 2), deriv χ r)) := by
          obtain ⟨M_dχ, hMdχ⟩ := (isCompact_Icc (a := (3 : ℝ)) (b := 7 / 2)).exists_bound_of_continuousOn
            (hχ_cd.continuous_deriv (by simp)).continuousOn
          refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => max M_dχ 0)
            (Eventually.of_forall fun k =>
              ((hχ_cd.continuous_deriv (by simp)).mul
                ((continuous_id.div (((continuous_pow 2).add continuous_const).sqrt)
                  fun r => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
                    (sq_nonneg r) (sq_pos_of_pos (hεk_pos k)))).ne').pow (n - 1))).aestronglyMeasurable)
            (Eventually.of_forall fun k => Eventually.of_forall fun r hr => ?_)
            intervalIntegrable_const
            (Eventually.of_forall fun r hr => ?_)
          · rw [uIoc_of_le (by norm_num)] at hr
            have hr0 : 0 ≤ r := by linarith [hr.1]
            have hfrac_le : ‖(r / Real.sqrt (r ^ 2 + (ε_k k) ^ 2)) ^ (n - 1)‖ ≤ 1 := by
              rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr0 (Real.sqrt_nonneg _))]
              refine pow_le_one₀ (div_nonneg hr0 (Real.sqrt_nonneg _)) ?_
              rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
              calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0).symm
                _ ≤ Real.sqrt (r ^ 2 + (ε_k k) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε_k k)])
            calc ‖deriv χ r * (r / Real.sqrt (r ^ 2 + (ε_k k) ^ 2)) ^ (n - 1)‖
                = ‖deriv χ r‖ * ‖(r / Real.sqrt (r ^ 2 + (ε_k k) ^ 2)) ^ (n - 1)‖ := norm_mul _ _
              _ ≤ ‖deriv χ r‖ * 1 := mul_le_mul_of_nonneg_left hfrac_le (norm_nonneg _)
              _ = ‖deriv χ r‖ := mul_one _
              _ ≤ M_dχ := hMdχ r ⟨hr.1.le, hr.2⟩
              _ ≤ max M_dχ 0 := le_max_left _ _
          · rw [uIoc_of_le (by norm_num)] at hr
            have hr_pos : 0 < r := by linarith [hr.1]
            have hsq_lim : Tendsto (fun k => Real.sqrt (r ^ 2 + (ε_k k) ^ 2)) atTop (𝓝 r) := by
              have h1 : Tendsto (fun k => r ^ 2 + (ε_k k) ^ 2) atTop (𝓝 (r ^ 2)) := by
                simpa using tendsto_const_nhds.add (hεk_lim.pow 2)
              simpa only [Real.sqrt_sq hr_pos.le] using h1.sqrt
            have hfrac_lim : Tendsto (fun k => r / Real.sqrt (r ^ 2 + (ε_k k) ^ 2)) atTop (𝓝 1) := by
              exact (tendsto_div_nhds_one_iff_eq₀ (tendsto_const_nhds (x := r))
                hsq_lim hr_pos.ne').mpr rfl
            simpa using (hfrac_lim.pow (n - 1)).const_mul (deriv χ r)
        have hftc_χ : ∫ r in (3 : ℝ)..(7 / 2), deriv χ r = -1 := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun r _ => (hχ_cd.differentiable (by simp) r).hasDerivAt)
            ((hχ_cd.continuous_deriv (by simp)).intervalIntegrable _ _),
            hχ_zero (7 / 2) le_rfl, hχ_one 3 le_rfl]
          norm_num
        rw [hftc_χ] at hint_lim
        simpa using hint_lim.const_mul (Θ₀ * ((n - 1 : ℕ) : ℝ))
      have hsum_lim := ((tendsto_const_nhds (x :=
        ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) / 2)) *
          (∫ Q in Plane.pt ⁻¹' E_mid_T, perpSq Q ∂W))).add ht2_lim).add ht3_lim
      have hval_lim : ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) / 2)) *
          (∫ Q in Plane.pt ⁻¹' E_mid_T, perpSq Q ∂W) +
          Θ₀ * ((n - 1 : ℕ) : ℝ) + -(Θ₀ * ((n - 1 : ℕ) : ℝ)) =
          ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) / 2)) *
            (∫ Q in Plane.pt ⁻¹' E_mid_T, perpSq Q ∂W) := by ring
      rw [hval_lim] at hsum_lim
      exact le_of_tendsto hsum_lim (Eventually.of_forall fun k => hbd_ε (ε_k k) (hεk_pos k) (hεk_le1 k))
    have hc_pos : 0 < ((n - 1 : ℕ) : ℝ) * (10 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) / 2)) := by
      have hn1 : 0 < n - 1 := by omega
      exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)
    have hnonpos : ∫ Q in Plane.pt ⁻¹' E_mid_T, perpSq Q ∂W ≤ 0 :=
      nonpos_of_mul_nonpos_right hlim_le hc_pos
    have hnonneg : 0 ≤ ∫ Q in Plane.pt ⁻¹' E_mid_T, perpSq Q ∂W :=
      setIntegral_nonneg (hEmidT_cl.preimage continuous_plane_pt).measurableSet fun Q _ => sq_nonneg _
    exact le_antisymm hnonpos hnonneg
  -- Extract `torusLog n Q.pt ∈ Q_e` for `W`-a.e. `Q ∈ Plane.pt ⁻¹' E_mid_T`!
  have hz_in_Qe_ae : ∀ᵐ Q ∂(W.restrict (Plane.pt ⁻¹' E_mid_T)),
      TorusN.torusLog n Q.pt ∈ Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap := by
    have h0_ae : perpSq =ᵐ[W.restrict (Plane.pt ⁻¹' E_mid_T)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hperpSq_int).mp hperpSq_zero_int
    filter_upwards [h0_ae] with Q hQ
    have hsq0 : ‖TorusN.torusLog n Q.pt -
        (Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap : Submodule ℝ (Eu n)).starProjection
          (TorusN.torusLog n Q.pt)‖ ^ 2 = 0 := hQ
    have hsub0 : TorusN.torusLog n Q.pt -
        (Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap : Submodule ℝ (Eu n)).starProjection
          (TorusN.torusLog n Q.pt) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    let P : Submodule ℝ (Eu n) :=
      Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
    rw [sub_eq_zero.mp hsub0]
    exact P.starProjection_apply_mem (TorusN.torusLog n Q.pt)

  exact hz_in_Qe_ae

end MinimalEquidistribution
