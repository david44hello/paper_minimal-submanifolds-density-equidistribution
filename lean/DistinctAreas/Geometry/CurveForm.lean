/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Inputs.Textbook

/-!
# The energy density of a smooth family of curves

The value of a tensor on the velocity of a curve is smooth, and the derivative of the length of a
family of curves is given by the derivative of the energy.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

set_option backward.isDefEq.respectTransparency false in
/-- The velocity of a curve in a smooth family is the partial derivative of the family. -/
private theorem mfderiv_curve_slice {Ψ : ℝ × ℝ → M}
    (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ Ψ) (s t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 n) (fun u => Ψ (s, u)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) Ψ (s, t) ((0, 1) : ℝ × ℝ) := by
  have hιf : HasFDerivAt (fun u : ℝ => (s, u))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) t := by
    exact (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hι : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun u : ℝ => (s, u)) t
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    hιf.hasMFDerivAt
  have hdΨ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 n) Ψ (s, t) :=
    (hΨ (s, t)).mdifferentiableAt (by simp)
  have hcomp :
      mfderiv 𝓘(ℝ) (𝓡 n) (Ψ ∘ (fun u : ℝ => (s, u))) t =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) Ψ (s, t)).comp
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) := by
    calc
      mfderiv 𝓘(ℝ) (𝓡 n) (Ψ ∘ (fun u : ℝ => (s, u))) t =
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) Ψ (s, t)).comp
            (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (s, u)) t) :=
        mfderiv_comp t hdΨ hι.mdifferentiableAt
      _ = _ :=
        congrArg
          (fun A : ℝ →L[ℝ] (ℝ × ℝ) =>
            (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) Ψ (s, t)).comp A)
          hι.mfderiv
  exact congrArg (fun A : ℝ →L[ℝ] Eu n => A (1 : ℝ)) hcomp

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The value of a tensor on the velocities of a smooth family of curves is smooth. -/
theorem contDiff_curveForm (k : SymTensor n M) {Ψ : ℝ × ℝ → M}
    (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ Ψ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => curveForm k (fun t => Ψ (x.1, t)) x.2 := by
  simp_rw [curveForm, mfderiv_curve_slice hΨ]
  change ContDiff ℝ ∞ (fun x : ℝ × ℝ =>
    k.1 (Ψ x)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) Ψ x ((0, 1) : ℝ × ℝ))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) Ψ x ((0, 1) : ℝ × ℝ)))
  have hconst :
      ContMDiff 𝓘(ℝ, ℝ × ℝ)
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ∞
        (fun x : ℝ × ℝ =>
          (⟨x, ((0, 1) : ℝ × ℝ)⟩ :
            TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := by
    intro x
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨contMDiffAt_id, ?_⟩
    simpa [TangentBundle.trivializationAt_apply, mfld_simps] using
      (contMDiffAt_const (c := ((0, 1) : ℝ × ℝ)) :
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun _ : ℝ × ℝ => ((0, 1) : ℝ × ℝ)) x)
  have hV :
      ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod 𝓘(ℝ, Eu n)) ∞
        (fun x : ℝ × ℝ =>
          (⟨Ψ x, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) Ψ x ((0, 1) : ℝ × ℝ)⟩ :
            TangentBundle (𝓡 n) M)) := by
    exact (hΨ.contMDiff_tangentMap (by simp)).comp hconst
  have hK :
      ContMDiff 𝓘(ℝ, ℝ × ℝ)
        ((𝓡 n).prod 𝓘(ℝ, Eu n →L[ℝ] Eu n →L[ℝ] ℝ)) ∞
        (fun x : ℝ × ℝ =>
          Bundle.TotalSpace.mk' (Eu n →L[ℝ] Eu n →L[ℝ] ℝ)
            (E := fun p : M =>
              TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ)
            (Ψ x) (k.1 (Ψ x))) := by
    exact k.1.contMDiff.comp hΨ
  have hQ :
      ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod 𝓘(ℝ)) ∞
        (fun x : ℝ × ℝ =>
          Bundle.TotalSpace.mk' ℝ (E := fun _ : M => ℝ) (Ψ x)
            (k.1 (Ψ x)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) Ψ x ((0, 1) : ℝ × ℝ))
              (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) Ψ x ((0, 1) : ℝ × ℝ)))) :=
    hK.clm_bundle_apply₂ hV hV
  apply contMDiff_iff_contDiff.mp
  intro x
  simpa using (Bundle.contMDiffAt_totalSpace.mp (hQ x)).2

/-- The value of a tensor on the velocity of a smooth curve is smooth. -/
theorem contDiff_curveForm_one (k : SymTensor n M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) :
    ContDiff ℝ ∞ (curveForm k γ) := by
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
      (fun x : ℝ × ℝ => x.2) :=
    contMDiff_iff_contDiff.mpr
      (contDiff_snd : ContDiff ℝ ∞ (fun x : ℝ × ℝ => x.2))
  have hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun x : ℝ × ℝ => γ x.2) :=
    hγ.comp hsnd
  simpa only [Function.comp_def] using
    (contDiff_curveForm k hΨ).comp
      (contDiff_const.prodMk contDiff_id :
        ContDiff ℝ ∞ (fun t : ℝ => ((0 : ℝ), t)))

/-- Let the first curve of a smooth family have the constant speed `l > 0` on the unit interval. The
derivative of the length of the curves is the derivative of the energy, divided by `2 l`. -/
theorem hasDerivAt_length {g : SymTensor n M} {Ψ : ℝ × ℝ → M}
    (hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ Ψ) {l : ℝ} (hl : 0 < l)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, curveForm g (fun t => Ψ (0, t)) t = l ^ 2) {D : ℝ}
    (hD : HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, curveForm g (fun t => Ψ (s, t)) t) D 0) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, √(curveForm g (fun t => Ψ (s, t)) t))
      (D / (2 * l)) 0 := by
  let H : ℝ × ℝ → ℝ :=
    fun x => curveForm g (fun t => Ψ (x.1, t)) x.2
  have hH : ContDiff ℝ ∞ H := contDiff_curveForm g hΨ
  have hH_zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      H (0, t) = l ^ 2 :=
    hspeed t ht
  have hH_pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 < H (0, t) := by
    rw [hH_zero t ht]
    positivity
  have hsqrt_zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      √(H (0, t)) = l := by
    rw [hH_zero t ht, Real.sqrt_sq_eq_abs, abs_of_pos hl]
  have hH_partial_cont :
      Continuous (fun x : ℝ × ℝ =>
        fderiv ℝ H x ((1, 0) : ℝ × ℝ)) :=
    (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  have hH_deriv (s t : ℝ) :
      HasDerivAt (fun u : ℝ => H (u, t))
        (fderiv ℝ H (s, t) ((1, 0) : ℝ × ℝ)) s := by
    have hι : HasDerivAt (fun u : ℝ => (u, t)) ((1, 0) : ℝ × ℝ) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    exact ((hH.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s hι
  have hsqrt_deriv (s t : ℝ) (hpos : 0 < H (s, t)) :
      HasDerivAt (fun u : ℝ => √(H (u, t)))
        (fderiv ℝ H (s, t) ((1, 0) : ℝ × ℝ) / (2 * √(H (s, t)))) s :=
    (hH_deriv s t).sqrt (ne_of_gt hpos)
  have hsqrt_deriv_zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => √(H (s, t)))
        (fderiv ℝ H (0, t) ((1, 0) : ℝ × ℝ) / (2 * l)) 0 := by
    simpa only [hsqrt_zero t ht] using hsqrt_deriv 0 t (hH_pos t ht)

  have hH_slice_cont (s : ℝ) :
      Continuous (fun t : ℝ => H (s, t)) :=
    hH.continuous.comp (continuous_const.prodMk continuous_id)
  have hH_partial_slice_cont (s : ℝ) :
      Continuous (fun t : ℝ =>
        fderiv ℝ H (s, t) ((1, 0) : ℝ × ℝ)) :=
    hH_partial_cont.comp (continuous_const.prodMk continuous_id)
  have huIoc (t : ℝ) (ht : t ∈ Set.uIoc (0 : ℝ) 1) :
      t ∈ Icc (0 : ℝ) 1 := by
    have ht' : t ∈ Ioc (0 : ℝ) 1 := by
      simpa only [uIoc_of_le zero_le_one] using ht
    exact ⟨ht'.1.le, ht'.2⟩

  obtain ⟨C, hC⟩ :=
    ((isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).image
        hH_partial_cont.norm).bddAbove
  have hC_bound (s t : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1)
      (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ H (s, t) ((1, 0) : ℝ × ℝ)‖ ≤ C :=
    hC ⟨(s, t), ⟨hs, ht⟩, rfl⟩

  have henergy :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s t : ℝ => H (s, t))
      (F' := fun s t : ℝ => fderiv ℝ H (s, t) ((1, 0) : ℝ × ℝ))
      (bound := fun _ : ℝ => C)
      (s := Icc (-1 : ℝ) 1) (x₀ := (0 : ℝ))
      (a := (0 : ℝ)) (b := 1) (μ := volume)
      (Icc_mem_nhds (by norm_num) (by norm_num))
      (Eventually.of_forall fun s =>
        (hH_slice_cont s).aestronglyMeasurable)
      ((hH_slice_cont 0).intervalIntegrable 0 1)
      (hH_partial_slice_cont 0).aestronglyMeasurable
      (ae_of_all _ fun t ht s hs => hC_bound s t hs (huIoc t ht))
      (by simp)
      (ae_of_all _ fun t _ s _ => hH_deriv s t)

  have henergy_eq :
      (∫ t in (0 : ℝ)..1,
        fderiv ℝ H (0, t) ((1, 0) : ℝ × ℝ)) = D :=
    henergy.2.unique hD
  have hscaled :
      (∫ t in (0 : ℝ)..1,
        fderiv ℝ H (0, t) ((1, 0) : ℝ × ℝ) / (2 * l)) =
          D / (2 * l) := by
    rw [intervalIntegral.integral_div, henergy_eq]

  have hsqrt_partial_contAt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContinuousAt (fun x : ℝ × ℝ =>
        fderiv ℝ H x ((1, 0) : ℝ × ℝ) / (2 * √(H x))) (0, t) := by
    apply hH_partial_cont.continuousAt.div
      (continuousAt_const.mul hH.continuous.sqrt.continuousAt)
    change 2 * √(H (0, t)) ≠ 0
    rw [hsqrt_zero t ht]
    positivity

  suffices hlength :
      HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, √(H (s, t)))
        (∫ t in (0 : ℝ)..1,
          fderiv ℝ H (0, t) ((1, 0) : ℝ × ℝ) / (2 * l)) 0 by
    simpa only [hscaled] using hlength

  have hopen : IsOpen {x : ℝ × ℝ | 0 < H x} :=
    isOpen_lt continuous_const hH.continuous
  have hbase :
      ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1) ⊆
        {x : ℝ × ℝ | 0 < H x} := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hs0 : s = 0 := Set.mem_singleton_iff.mp hs
    subst s
    exact hH_pos t ht
  obtain ⟨V, W, hV, hW, h0V, hIW, hVW⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)) hopen hbase
  have hVnhds : V ∈ 𝓝 (0 : ℝ) :=
    hV.mem_nhds (h0V (by simp))
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hVnhds

  have hstrip_pos (s t : ℝ)
      (hs : s ∈ Icc (-(ε / 2)) (ε / 2))
      (ht : t ∈ Icc (0 : ℝ) 1) :
      0 < H (s, t) := by
    have hsball : s ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (abs_le.mpr ⟨hs.1, hs.2⟩) (by linarith)
    exact hVW ⟨hεV hsball, hIW ht⟩

  let Q : ℝ × ℝ → ℝ :=
    fun x => fderiv ℝ H x ((1, 0) : ℝ × ℝ) / (2 * √(H x))
  have hQ_contOn :
      ContinuousOn Q
        (Icc (-(ε / 2)) (ε / 2) ×ˢ Icc (0 : ℝ) 1) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply hH_partial_cont.continuousAt.div
      (continuousAt_const.mul hH.continuous.sqrt.continuousAt)
    change 2 * √(H x) ≠ 0
    exact mul_ne_zero (by norm_num)
      (ne_of_gt (Real.sqrt_pos.2 (hstrip_pos x.1 x.2 hx.1 hx.2)))
  have hQ_meas (s : ℝ) :
      Measurable (fun t : ℝ => Q (s, t)) :=
    (hH_partial_slice_cont s).measurable.div
      (continuous_const.mul (hH_slice_cont s).sqrt).measurable

  obtain ⟨B, hB⟩ :=
    ((isCompact_Icc.prod isCompact_Icc :
      IsCompact
        (Icc (-(ε / 2)) (ε / 2) ×ˢ Icc (0 : ℝ) 1)).image_of_continuousOn
          hQ_contOn.norm).bddAbove
  have hB_bound (s t : ℝ)
      (hs : s ∈ Icc (-(ε / 2)) (ε / 2))
      (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖Q (s, t)‖ ≤ B :=
    hB ⟨(s, t), ⟨hs, ht⟩, rfl⟩

  have hlength_raw :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s t : ℝ => √(H (s, t)))
      (F' := fun s t : ℝ => Q (s, t))
      (bound := fun _ : ℝ => B)
      (s := Icc (-(ε / 2)) (ε / 2)) (x₀ := (0 : ℝ))
      (a := (0 : ℝ)) (b := 1) (μ := volume)
      (Icc_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun s =>
        (hH_slice_cont s).sqrt.aestronglyMeasurable)
      ((hH_slice_cont 0).sqrt.intervalIntegrable 0 1)
      (hQ_meas 0).aestronglyMeasurable
      (ae_of_all _ fun t ht s hs => hB_bound s t hs (huIoc t ht))
      (by simp)
      (ae_of_all _ fun t ht s hs =>
        hsqrt_deriv s t (hstrip_pos s t hs (huIoc t ht)))

  have hQ_integral :
      (∫ t in (0 : ℝ)..1, Q (0, t)) =
        ∫ t in (0 : ℝ)..1,
          fderiv ℝ H (0, t) ((1, 0) : ℝ × ℝ) / (2 * l) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using ht
    simp only [Q, hsqrt_zero t ht']
  simpa only [hQ_integral] using hlength_raw.2

end DistinctAreas
