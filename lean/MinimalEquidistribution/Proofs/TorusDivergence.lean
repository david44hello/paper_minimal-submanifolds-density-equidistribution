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

set_option maxHeartbeats 800000 in
/-- Stationarity in the flat torus chart annihilates the tangential divergence of
every smooth vector field supported in the closed ball of radius 7/2. -/
theorem stationary_torus_divergence {n : ℕ}
    (W : Measure (Plane n (TorusN.toClosedManifold n)))
    (hWm : IsMVarifold (n - 1) W)
    (hstat : IsStationaryIn (TorusN.gFlat n) (TorusN.torusExp n '' Metric.ball (0 : Eu n) 4) W) :
    let TMan := TorusN.toClosedManifold n
    let U_T : Set TMan := TorusN.torusExp n '' Metric.ball (0 : Eu n) 4
    ∀ (X : Eu n → Eu n), ContDiff ℝ ∞ X →
      (∀ z : Eu n, 7 / 2 ≤ ‖z‖ → X z = 0) →
      ∃ J₁ : Plane n TMan → ℝ, Continuous J₁ ∧
        (∀ Q : Plane n TMan, Q.pt ∈ U_T →
          let Q_e : Submodule ℝ (Eu n) := Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
          J₁ Q = ∑ i : Fin (Module.finrank ℝ Q_e),
            let bQ := stdOrthonormalBasis ℝ Q_e
            inner ℝ (bQ i : Eu n) (fderiv ℝ X (TorusN.torusLog n Q.pt) (bQ i : Eu n))) ∧
        ∫ Q in Plane.pt ⁻¹' U_T, J₁ Q ∂W = 0 := by
  intro TMan U_T
  have hUT_open : IsOpen U_T :=
    TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
  have hUT_sub_open : U_T ⊆ TorusN.torusOpen n := by
    rintro _ ⟨z, hz, rfl⟩
    exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
  have : IsFiniteMeasure W := ⟨hWm.1.lt_top⟩
  intro X hX_cd hX_out
  -- Choose `δ_X > 0` so `‖z + s • X z‖ < 4` for all `|s| ≤ δ_X` and `‖z‖ ≤ 7/2`!
  obtain ⟨M_X, hMX⟩ := (isCompact_closedBall (0 : Eu n) (7 / 2)).exists_bound_of_continuousOn
    hX_cd.continuous.norm.continuousOn
  let M₁ : ℝ := max M_X 1
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let b_s : ContDiffBump (0 : ℝ) := ⟨1 / (4 * M₁), 1 / (2 * M₁), by positivity, by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith⟩
  let τ : ℝ → ℝ := fun s => s * b_s s
  have hτ_cd : ContDiff ℝ ∞ τ := contDiff_id.mul b_s.contDiff
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ_id : ∀ s : ℝ, |s| ≤ 1 / (4 * M₁) → τ s = s := fun s hs => by
    simp [τ, b_s.one_of_mem_closedBall (x := s) (by simpa [b_s, Metric.mem_closedBall, Real.dist_eq] using hs)]
  have hτ_lt : ∀ s : ℝ, |τ s| ≤ 1 / (2 * M₁) := fun s => by
    by_cases hs : |s| < 1 / (2 * M₁)
    · rw [abs_mul, abs_of_nonneg b_s.nonneg]
      calc |s| * b_s s ≤ |s| * 1 := mul_le_mul_of_nonneg_left b_s.le_one (abs_nonneg s)
        _ = |s| := mul_one _
        _ ≤ 1 / (2 * M₁) := hs.le
    · push Not at hs
      simp only [τ, b_s.zero_of_le_dist (x := s) (by simpa [b_s, Real.dist_eq] using hs), mul_zero, abs_zero]
      positivity
  let K_T : Set TMan := TorusN.torusExp n '' Metric.closedBall (0 : Eu n) (7 / 2)
  have hKT_comp : IsCompact K_T :=
    (isCompact_closedBall (0 : Eu n) (7 / 2)).image (TorusN.contMDiff_torusExp n).continuous
  have hKT_sub : K_T ⊆ U_T := image_mono (Metric.closedBall_subset_ball (by norm_num))
  let Φ : ℝ × TMan → TMan := fun sp =>
    if sp.2 ∈ U_T then TorusN.torusExp n (TorusN.torusLog n sp.2 + τ sp.1 • X (TorusN.torusLog n sp.2)) else sp.2
  have hΦ0 : ∀ p, Φ (0, p) = p := fun p => by
    dsimp only [Φ]; split_ifs with hp
    · rw [hτ0, zero_smul, add_zero, TorusN.torusExp_torusLog (hUT_sub_open hp)]
    · rfl
  have hΦ_out : ∀ s p, p ∉ K_T → Φ (s, p) = p := fun s p hp => by
    dsimp only [Φ]; split_ifs with hpU
    · rcases hpU with ⟨z, hz, rfl⟩
      have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz
      have hzn : 7 / 2 ≤ ‖z‖ := by
        by_contra hlt; push Not at hlt
        exact hp ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le, rfl⟩
      rw [TorusN.torusLog_torusExp hz6, hX_out z hzn, smul_zero, add_zero]
    · rfl
  have hΦ_sm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ := by
    intro ⟨s₀, p₀⟩
    by_cases hp₀ : p₀ ∈ U_T
    · have hlog : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun sp : ℝ × TMan => TorusN.torusLog n sp.2) (s₀, p₀) := by
        change ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ (TorusN.torusLog n ∘ Prod.snd) (s₀, p₀)
        exact ((TorusN.contMDiffOn_torusLog n).contMDiffAt ((TorusN.isOpen_torusOpen n).mem_nhds (hUT_sub_open hp₀))).comp
          (s₀, p₀) contMDiffAt_snd
      have hX_md : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun sp : ℝ × TMan => X (TorusN.torusLog n sp.2)) (s₀, p₀) :=
        hX_cd.contMDiff.contMDiffAt.comp (s₀, p₀) hlog
      have hτ_md : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ (fun sp : ℝ × TMan => τ sp.1) (s₀, p₀) :=
        hτ_cd.contMDiff.contMDiffAt.comp (s₀, p₀) contMDiffAt_fst
      have hadd : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
          (fun sp : ℝ × TMan => TorusN.torusLog n sp.2 + τ sp.1 • X (TorusN.torusLog n sp.2)) (s₀, p₀) :=
        hlog.add (hτ_md.smul hX_md)
      refine ((TorusN.contMDiff_torusExp n).contMDiffAt.comp (s₀, p₀) hadd).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd (hUT_open.mem_nhds hp₀)] with sp hsp
      simp only [Φ, ite_eq_left (show sp.2 ∈ U_T from hsp), Function.comp_apply]
    · have hp₀_not : p₀ ∉ K_T := fun h => hp₀ (hKT_sub h)
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd (hKT_comp.isClosed.isOpen_compl.mem_nhds hp₀_not)] with sp hsp
      exact hΦ_out sp.1 sp.2 hsp
  have hstat_Φ := hstat Φ K_T hΦ_sm hΦ0 hKT_comp hKT_sub hΦ_out
  obtain ⟨_, _, J₁, _, _, _, hJ₁_c, _, hExp⟩ :=
    planeJacobian_C2_expansion (TorusN.gFlat n) (TorusN.gFlat_mem_Met n) Φ hΦ_sm hΦ0
  have hJ₁_int0 : ∫ Q, J₁ Q ∂W = 0 := (hExp W hWm.1).1.unique hstat_Φ
  -- Compute `J₁ Q` pointwise on `U_T` and outside `U_T`!
  have hJ₁_out : ∀ Q : Plane n TMan, Q.pt ∉ U_T → J₁ Q = 0 := fun Q hQ => by
    have hnotK : Q.pt ∉ K_T := fun h => hQ (hKT_sub h)
    have h1 : ∀ s : ℝ, planeJacobian (TorusN.gFlat n) (fun p => Φ (s, p)) Q = 1 := fun s => by
      have hev : (fun p => Φ (s, p)) =ᶠ[𝓝 Q.pt] id := by
        filter_upwards [hKT_comp.isClosed.isOpen_compl.mem_nhds hnotK] with p hp; exact hΦ_out s p hp
      have hpt : Φ (s, Q.pt) = Q.pt := hΦ_out s Q.pt hnotK
      have hd_f : MDifferentiableAt (𝓡 n) (𝓡 n) (fun p => Φ (s, p)) Q.pt :=
        (hΦ_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) Q.pt
      have hwr : writtenInExtChartAt (𝓡 n) (𝓡 n) Q.pt (fun p => Φ (s, p)) =ᶠ[𝓝 (extChartAt (𝓡 n) Q.pt Q.pt)] id := by
        let c := extChartAt (𝓡 n) Q.pt
        have hcont : ContinuousAt c.symm (c Q.pt) :=
          (continuousOn_extChartAt_symm Q.pt).continuousAt (extChartAt_target_mem_nhds Q.pt)
        have hmap : c.symm (c Q.pt) = Q.pt := c.left_inv (mem_extChartAt_source Q.pt)
        filter_upwards [hcont.tendsto.eventually (by rw [hmap]; exact hev), extChartAt_target_mem_nhds Q.pt] with z hz hzt
        simp only [writtenInExtChartAt, Function.comp_apply, c, hz, hpt]
        exact (extChartAt (𝓡 n) Q.pt).right_inv hzt
      have h1_d : ∀ u : TangentSpace (𝓡 n) Q.pt,
          (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ (s, p)) Q.pt u : Eu n) = (u : Eu n) := fun u => by
        rw [mfderiv, ite_eq_left hd_f, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hwr.fderiv_eq, fderiv_id]; rfl
      have haux : ∀ (y : TMan) (hy : y = Q.pt) (L : TangentSpace (𝓡 n) Q.pt →L[ℝ] TangentSpace (𝓡 n) y),
          (∀ u, (L u : Eu n) = (u : Eu n)) →
          (gram (TorusN.gFlat n) y fun i => L (Module.finBasis ℝ Q.dir i).1) =
            gram (TorusN.gFlat n) Q.pt fun i => (Module.finBasis ℝ Q.dir i).1 := by
        rintro _ rfl L hL; ext a b; simp only [gram, Matrix.of_apply]
        have ha : L (Module.finBasis ℝ Q.dir a).1 = (Module.finBasis ℝ Q.dir a).1 := hL _
        have hb : L (Module.finBasis ℝ Q.dir b).1 = (Module.finBasis ℝ Q.dir b).1 := hL _
        rw [ha, hb]
      unfold planeJacobian; rw [haux _ hpt _ h1_d]
      have hpos : 0 < (gram (TorusN.gFlat n) Q.pt fun i => (Module.finBasis ℝ Q.dir i).1).det :=
        det_gram_pos (TorusN.gFlat_mem_Met n) Q.pt
          ((Module.finBasis ℝ Q.dir).linearIndependent.map' Q.dir.subtype (Submodule.ker_subtype Q.dir))
      rw [div_self hpos.ne', Real.sqrt_one]
    have hd := (hExp (Measure.dirac Q) (by simp)).1
    simp_rw [integral_dirac] at hd
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (h1 s).symm)).unique (hasDerivAt_const 0 1)
  have hJ₁_in : ∀ Q : Plane n TMan, Q.pt ∈ U_T →
      let Q_e : Submodule ℝ (Eu n) := Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
      J₁ Q = ∑ i : Fin (Module.finrank ℝ Q_e),
        let bQ := stdOrthonormalBasis ℝ Q_e
        inner ℝ (bQ i : Eu n) (fderiv ℝ X (TorusN.torusLog n Q.pt) (bQ i : Eu n)) := by
    intro Q hQU
    rcases hQU with ⟨z, hz, hpt_eq⟩
    have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz
    have hopenQ : Q.pt ∈ TorusN.torusOpen n := hpt_eq ▸ TorusN.torusExp_mem_torusOpen hz6
    have hlogQ : TorusN.torusLog n Q.pt = z := by rw [← hpt_eq, TorusN.torusLog_torusExp hz6]
    let Q_e : Submodule ℝ (Eu n) := Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
    let bQ := stdOrthonormalBasis ℝ Q_e
    let d := Module.finrank ℝ Q_e
    -- Lift `bQ` back to a basis `b_M` of `Q.dir` via `mfderiv (torusExp n) z`!
    have hdlog_inj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt) := fun a b hab => by
      have ha := TorusN.mfderiv_torusExp_comp_torusLog hopenQ a
      have hb := TorusN.mfderiv_torusExp_comp_torusLog hopenQ b
      change (a : Eu n) = (b : Eu n); rw [← ha, ← hb, hab]
    let e_dir : Q.dir ≃ₗ[ℝ] Q_e :=
      LinearEquiv.ofInjective ((mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap.domRestrict Q.dir)
        (fun a b hab => Subtype.ext (hdlog_inj (by simpa using hab)))
      |>.trans (LinearEquiv.ofEq _ _ (by
        ext w; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Q_e]
        exact ⟨fun ⟨⟨a, ha⟩, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩))
    let b_M : Module.Basis (Fin d) ℝ Q.dir := bQ.toBasis.map e_dir.symm
    have hbM_log : ∀ i : Fin d,
        mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt (b_M i).1 = (bQ i : Eu n) := fun i => by
      have h1 : e_dir (b_M i) = bQ i := by simp [b_M]
      exact congrArg Subtype.val h1
    -- For `|s| ≤ 1 / (4 * M₁)`, compute `planeJacobian (gFlat n) (Φ s) Q` in the basis `b_M`!
    have hpj_eq : ∀ s : ℝ, |s| ≤ 1 / (4 * M₁) →
        planeJacobian (TorusN.gFlat n) (fun p => Φ (s, p)) Q =
          Real.sqrt (Matrix.of fun i j : Fin d =>
            inner ℝ ((bQ i : Eu n) + s • fderiv ℝ X z (bQ i : Eu n))
              ((bQ j : Eu n) + s • fderiv ℝ X z (bQ j : Eu n))).det := by
      intro s hs
      have hτs : τ s = s := hτ_id s hs
      -- On a neighborhood of `Q.pt`, `Φ (s, p) = torusExp n (torusLog n p + s • X (torusLog n p))`!
      let f_s : Eu n → Eu n := fun w => w + s • X w
      have hf_s_cd : ContDiff ℝ ∞ f_s := contDiff_id.add (hX_cd.const_smul s)
      have hfs_d : fderiv ℝ f_s z = ContinuousLinearMap.id ℝ (Eu n) + s • fderiv ℝ X z := by
        have hd1 : HasFDerivAt (fun w : Eu n => w) (ContinuousLinearMap.id ℝ (Eu n)) z := hasFDerivAt_id z
        have hd2 : HasFDerivAt (fun w : Eu n => s • X w) (s • fderiv ℝ X z) z :=
          (hX_cd.differentiable (by simp) z).hasFDerivAt.const_smul s
        exact (hd1.add hd2).fderiv
      have hchain_s : ∀ v : TangentSpace (𝓡 n) Q.pt,
          (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ (s, p)) Q.pt v : Eu n) =
            (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n) (f_s z)
              (fderiv ℝ f_s z (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt v)) : Eu n) := fun v => by
        have hev : (fun p => Φ (s, p)) =ᶠ[𝓝 Q.pt] (TorusN.torusExp n ∘ f_s ∘ TorusN.torusLog n) := by
          filter_upwards [hUT_open.mem_nhds (hpt_eq ▸ ⟨z, hz, rfl⟩)] with p hp
          simp [Φ, hp, hτs, f_s]
        have hd_log : MDifferentiableAt (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt :=
          ((TorusN.contMDiffOn_torusLog n).contMDiffAt ((TorusN.isOpen_torusOpen n).mem_nhds hopenQ)).mdifferentiableAt (by simp)
        have hd_fs : MDifferentiableAt (𝓡 n) (𝓡 n) f_s z := hf_s_cd.contMDiff.mdifferentiable (by simp) z
        have hd_exp : MDifferentiableAt (𝓡 n) (𝓡 n) (TorusN.torusExp n) (f_s z) :=
          (TorusN.contMDiff_torusExp n).mdifferentiable (by simp) (f_s z)
        have hc1 := mfderiv_comp Q.pt (by rw [hlogQ]; exact hd_exp.comp z hd_fs) hd_log
        have hc2 := mfderiv_comp z hd_exp hd_fs
        have hfe : mfderiv (𝓡 n) (𝓡 n) f_s z = fderiv ℝ f_s z := mfderiv_eu (hf_s_cd.differentiable (by simp) z)
        have hcast : ∀ (y₁ y₂ : TMan) (h : y₁ = y₂) (a : TangentSpace (𝓡 n) y₁),
            (tangentSpaceCast (𝓡 n) y₁ y₂ a : Eu n) = (a : Eu n) := by rintro _ _ rfl _; rfl
        have hpt_s : Φ (s, Q.pt) = TorusN.torusExp n (f_s z) := by
          simp [Φ, show Q.pt ∈ U_T from ⟨z, hz, hpt_eq⟩, hτs, hlogQ, f_s]
        have hev_m := congrArg (fun T : TangentSpace (𝓡 n) Q.pt →L[ℝ] TangentSpace (𝓡 n) (Φ (s, Q.pt)) => (T v : Eu n)) hev.mfderiv_eq
        change (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ (s, p)) Q.pt v : Eu n) =
          (tangentSpaceCast (𝓡 n) _ _ (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n ∘ f_s ∘ TorusN.torusLog n) Q.pt v) : Eu n) at hev_m
        rw [hev_m, hcast _ _ (by simp [hpt_s, hlogQ])]
        have h1 := congrArg (fun T : TangentSpace (𝓡 n) Q.pt →L[ℝ] TangentSpace (𝓡 n) (TorusN.torusExp n (f_s (TorusN.torusLog n Q.pt))) => (T v : Eu n)) hc1
        change (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n ∘ f_s ∘ TorusN.torusLog n) Q.pt v : Eu n) =
          (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n ∘ f_s) (TorusN.torusLog n Q.pt)
            (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt v) : Eu n) at h1
        rw [h1]
        have haux : ∀ (w : Eu n) (hw : w = z) (a : Eu n),
            (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n ∘ f_s) w a : Eu n) =
            (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n ∘ f_s) z a : Eu n) := by rintro _ rfl _; rfl
        let a : Eu n := mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt v
        rw [hfe] at hc2
        exact (haux _ hlogQ a).trans (congrArg (fun L : Eu n →L[ℝ] Eu n => L a) hc2)
      -- Use `gram_det_div_eq` to switch from `Module.finBasis ℝ Q.dir` to `b_M`!
      let β₁ : LinearMap.BilinForm ℝ Q.dir :=
        LinearMap.mk₂ ℝ
          (fun x y => (TorusN.gFlat n).1 (Φ (s, Q.pt))
            (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ (s, p)) Q.pt x.1)
            (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ (s, p)) Q.pt y.1))
          (fun x y w => by change (TorusN.gFlat n).1 _ (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ (s, p)) _ (x.1 + y.1)) _ = _; rw [map_add, map_add]; rfl)
          (fun c x y => by change (TorusN.gFlat n).1 _ (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ (s, p)) _ (c • x.1)) _ = _; rw [map_smul, map_smul]; rfl)
          (fun x y w => by change (TorusN.gFlat n).1 _ _ (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ (s, p)) _ (y.1 + w.1)) = _; rw [map_add, map_add])
          (fun c x y => by change (TorusN.gFlat n).1 _ _ (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ (s, p)) _ (c • y.1)) = _; rw [map_smul, map_smul])
      let β₂ : LinearMap.BilinForm ℝ Q.dir :=
        LinearMap.mk₂ ℝ (fun x y => (TorusN.gFlat n).1 Q.pt x.1 y.1)
          (fun x y w => by change (TorusN.gFlat n).1 _ (x.1 + y.1) w.1 = _; rw [map_add]; rfl)
          (fun c x y => by change (TorusN.gFlat n).1 _ (c • x.1) y.1 = _; rw [map_smul]; rfl)
          (fun x y w => by change (TorusN.gFlat n).1 _ x.1 (y.1 + w.1) = _; rw [map_add])
          (fun c x y => by change (TorusN.gFlat n).1 _ x.1 (c • y.1) = _; rw [map_smul])
      unfold planeJacobian
      congr 1
      have hrat := gram_det_div_eq b_M (Module.finBasis ℝ Q.dir) β₁ β₂
      change (Matrix.of fun i j => β₁ (Module.finBasis ℝ Q.dir i) (Module.finBasis ℝ Q.dir j)).det /
        (Matrix.of fun i j => β₂ (Module.finBasis ℝ Q.dir i) (Module.finBasis ℝ Q.dir j)).det = _
      rw [hrat]
      have hden : (Matrix.of fun i j : Fin d => β₂ (b_M i) (b_M j)) = 1 := by
        ext i j
        simp only [Matrix.of_apply, Matrix.one_apply, β₂, LinearMap.mk₂_apply]
        rw [← TorusN.inner_mfderiv_torusLog hopenQ, hbM_log i, hbM_log j]
        exact orthonormal_iff_ite.mp bQ.orthonormal i j
      have hnum : (Matrix.of fun i j : Fin d => β₁ (b_M i) (b_M j)) =
          Matrix.of fun i j : Fin d =>
            inner ℝ ((bQ i : Eu n) + s • fderiv ℝ X z (bQ i : Eu n))
              ((bQ j : Eu n) + s • fderiv ℝ X z (bQ j : Eu n)) := by
        ext i j
        simp only [Matrix.of_apply, β₁, LinearMap.mk₂_apply]
        have hpt_s : Φ (s, Q.pt) = TorusN.torusExp n (f_s z) := by
          simp [Φ, show Q.pt ∈ U_T from ⟨z, hz, hpt_eq⟩, hτs, hlogQ, f_s]
        have haux : ∀ (y : TMan) (hy : y = TorusN.torusExp n (f_s z))
            (a b : TangentSpace (𝓡 n) y) (a' b' : TangentSpace (𝓡 n) (TorusN.torusExp n (f_s z))),
            (a : Eu n) = (a' : Eu n) → (b : Eu n) = (b' : Eu n) →
            (TorusN.gFlat n).1 y a b = (TorusN.gFlat n).1 (TorusN.torusExp n (f_s z)) a' b' := by
          rintro _ rfl a b a' b' ha hb; have ha' : a = a' := ha; have hb' : b = b' := hb; rw [ha', hb']
        rw [haux _ hpt_s _ _ _ _ (hchain_s (b_M i).1) (hchain_s (b_M j).1),
          TorusN.gFlat_torusExp, hbM_log i, hbM_log j, hfs_d]
        simp
      rw [hnum, hden, Matrix.det_one, div_one]
    have hd_exp := (hExp (Measure.dirac Q) (by simp)).1
    simp_rw [integral_dirac] at hd_exp
    have hd_jac := hasDerivAt_sqrt_det_gram_eu (fun i : Fin d => (bQ i : Eu n))
      (by rw [orthonormal_iff_ite]; intro i j; exact orthonormal_iff_ite.mp bQ.orthonormal i j)
      (fderiv ℝ X z)
    have hev_pj : (fun s => planeJacobian (TorusN.gFlat n) (fun p => Φ (s, p)) Q) =ᶠ[𝓝 0]
        (fun s => Real.sqrt (Matrix.of fun i j : Fin d =>
          inner ℝ ((bQ i : Eu n) + s • fderiv ℝ X z (bQ i : Eu n))
            ((bQ j : Eu n) + s • fderiv ℝ X z (bQ j : Eu n))).det) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 1 / (4 * M₁))] with s hs
      exact hpj_eq s (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hs))
    have heq_d := (hd_exp.congr_of_eventuallyEq hev_pj.symm).unique hd_jac
    simpa [hlogQ, Q_e, bQ, d] using heq_d
  have hsplit := integral_add_compl (μ := W) (hUT_open.preimage continuous_plane_pt).measurableSet
    (hJ₁_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hcompl : ∫ Q in (Plane.pt ⁻¹' U_T)ᶜ, J₁ Q ∂W = 0 := by
    calc
      _ = ∫ _Q in (Plane.pt ⁻¹' U_T)ᶜ, (0 : ℝ) ∂W := setIntegral_congr_fun
        (hUT_open.preimage continuous_plane_pt).measurableSet.compl (fun Q hQ => hJ₁_out Q hQ)
      _ = 0 := by simp
  rw [hcompl, add_zero] at hsplit
  exact ⟨J₁, hJ₁_c, hJ₁_in, hsplit.trans hJ₁_int0⟩

end MinimalEquidistribution
