/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.VolChart
public import DistinctAreas.Surface.JetOperators
public import DistinctAreas.Surface.Lagrangian

/-!
# Integration by parts for the volume measure of a metric

The fields `X_a` in charts, and the divergence of these fields for the volume measure.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

set_option linter.unusedSectionVars false

namespace DistinctAreas

/-- The integral of a partial derivative of a function with compact support is zero. -/
theorem integral_fderiv_eq_zero {m : ℕ} {G : Eu m → ℝ} (hG : ContDiff ℝ ∞ G)
    (hc : HasCompactSupport G) (v : Eu m) : ∫ y, fderiv ℝ G y v = 0 := by
  have h1 : Integrable fun y => fderiv ℝ G y v :=
    ((hG.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h2 : Integrable G := hG.continuous.integrable_of_hasCompactSupport hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Eu m => (1 : ℝ)) (g := G) (v := v) (by simp) (by simpa using h1)
    (by simpa using h2) (fun _ _ => differentiableAt_const _)
    (fun y _ => hG.differentiable (by simp) y)
  simpa using h

variable {m : ℕ} {S : ClosedManifold m} (B : Ambient S)

namespace Ambient

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The field `X_a` in the chart at `p`. -/
noncomputable def chartX (p : S) (a : Fin B.N) (y : Eu m) : Eu m :=
  fderiv ℝ (chartAt (Eu m) p ∘ B.ρ) (B.e.1 ((chartAt (Eu m) p).symm y))
    (EuclideanSpace.single a (1 : ℝ))

theorem contDiffAt_chart_ρ (p : S) {x : S} (hx : x ∈ (chartAt (Eu m) p).source) :
    ContDiffAt ℝ ∞ (chartAt (Eu m) p ∘ B.ρ) (B.e.1 x) := by
  have h1 : ContMDiffAt (𝓡 B.N) (𝓡 m) ∞ B.ρ (B.e.1 x) :=
    B.smooth.contMDiffAt (B.isOpen.mem_nhds (B.mem_O x))
  have h2 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (chartAt (Eu m) p) (B.ρ (B.e.1 x)) := by
    rw [B.retract]
    exact contMDiffOn_chart.contMDiffAt ((chartAt (Eu m) p).open_source.mem_nhds hx)
  exact contMDiffAt_iff_contDiffAt.1 (h2.comp _ h1)

/-- The fields `X_a` are smooth in the charts. -/
theorem contDiffOn_chartX (p : S) (a : Fin B.N) :
    ContDiffOn ℝ ∞ (B.chartX p a) (chartAt (Eu m) p).target := by
  intro y hy
  have h1 := (B.contDiffAt_chart_ρ p ((chartAt (Eu m) p).map_target hy)).fderiv_right
    (m := ∞) (by simp)
  have h2 : ContDiffAt ℝ ∞ (B.e.1 ∘ (chartAt (Eu m) p).symm) y :=
    contDiffAt_comp_chart_symm S B.e.2.1 p hy
  have h3 := ContDiffAt.comp y h1 h2
  exact (h3.clm_apply contDiffAt_const).contDiffWithinAt

/-- **The derivatives `X_a φ` in a chart.** -/
theorem D_chart (φ : Smth S W) (p : S) {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target)
    (a : Fin B.N) : B.D φ ((chartAt (Eu m) p).symm y) a =
      fderiv ℝ (fun y => φ ((chartAt (Eu m) p).symm y)) y (B.chartX p a y) := by
  set x := (chartAt (Eu m) p).symm y with hx
  have hxs : x ∈ (chartAt (Eu m) p).source := (chartAt (Eu m) p).map_target hy
  have hxy : chartAt (Eu m) p x = y := (chartAt (Eu m) p).right_inv hy
  have h1 := (B.contDiffAt_chart_ρ p hxs).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (φ ∘ (chartAt (Eu m) p).symm)
      ((chartAt (Eu m) p ∘ B.ρ) (B.e.1 x)) := by
    rw [Function.comp_apply, B.retract, hxy]
    exact (contDiffAt_comp_chart_symm S φ.contMDiff p hy).differentiableAt (by simp)
  have hρ : ContinuousAt B.ρ (B.e.1 x) :=
    (B.smooth.contMDiffAt (B.isOpen.mem_nhds (B.mem_O x))).continuousAt
  have h3 : φ ∘ B.ρ =ᶠ[𝓝 (B.e.1 x)]
      (φ ∘ (chartAt (Eu m) p).symm) ∘ (chartAt (Eu m) p ∘ B.ρ) := by
    have h4 : ∀ᶠ z in 𝓝 (B.e.1 x), B.ρ z ∈ (chartAt (Eu m) p).source :=
      hρ.eventually ((chartAt (Eu m) p).open_source.mem_nhds (by rwa [B.retract]))
    filter_upwards [h4] with z hz
    simp [(chartAt (Eu m) p).left_inv hz]
  have h5 := fderiv_comp (B.e.1 x) h2 h1
  have h6 : B.D φ x a = fderiv ℝ (φ ∘ B.ρ) (B.e.1 x) (EuclideanSpace.single a (1 : ℝ)) := rfl
  rw [h6, h3.fderiv_eq, h5, Function.comp_apply, B.retract, hxy]
  rfl

/-- The derivatives vanish outside of the support. -/
theorem D_eq_zero (φ : Smth S W) {x : S} (hx : x ∉ tsupport φ) : B.D φ x = 0 := by
  have hρ : ContinuousAt B.ρ (B.e.1 x) :=
    (B.smooth.contMDiffAt (B.isOpen.mem_nhds (B.mem_O x))).continuousAt
  have h1 : ∀ᶠ z in 𝓝 (B.e.1 x), φ (B.ρ z) = 0 := by
    have h2 := notMem_tsupport_iff_eventuallyEq.1 hx
    refine hρ.eventually (p := fun x => φ x = 0) ?_
    rw [B.retract]
    exact h2
  have h3 : φ ∘ B.ρ =ᶠ[𝓝 (B.e.1 x)] fun _ => 0 := h1
  funext a
  have h6 : B.D φ x a = fderiv ℝ (φ ∘ B.ρ) (B.e.1 x) (EuclideanSpace.single a (1 : ℝ)) := rfl
  rw [h6, h3.fderiv_eq]
  simp

theorem D_sum {ι : Type*} [Fintype ι] (ψ : ι → Smth S W) (φ : Smth S W)
    (h : ∀ x, φ x = ∑ i, ψ i x) (x : S) (a : Fin B.N) : B.D φ x a = ∑ i, B.D (ψ i) x a := by
  have h1 : φ ∘ B.ρ = fun z => ∑ i, (ψ i ∘ B.ρ) z := by funext z; exact h _
  have h6 : B.D φ x a = fderiv ℝ (φ ∘ B.ρ) (B.e.1 x) (EuclideanSpace.single a (1 : ℝ)) := rfl
  rw [h6, h1, fderiv_fun_sum fun i _ => B.differentiableAt_comp_ρ (ψ i) (B.mem_O x)]
  simp only [sum_apply]
  rfl

/-- **Integration by parts in a chart,** for the products `ζ φ` with a fixed smooth function `ζ`
with support in the chart. -/
theorem exists_local_divergence {h : SymTensor m S} (hh : h ∈ Met m S) (p : S) (ζ : Smth S ℝ)
    (hζ : tsupport ζ ⊆ (chartAt (Eu m) p).source) (a : Fin B.N) :
    ∃ d : Smth S ℝ, ∀ φ ψ : Smth S ℝ, (∀ x, ψ x = ζ x * φ x) →
      ∫ x, B.D ψ x a ∂(areaMeasure h S id) = ∫ x, d x * φ x ∂(areaMeasure h S id) := by
  have := isFiniteMeasure_areaMeasure h
  set θ := chartAt (Eu m) p with hθ
  have ho := θ.open_target
  set w := volDensity h p with hw
  have hws : ContDiffOn ℝ ∞ w θ.target := contDiffOn_volDensity hh p
  set F : Eu m → Eu m := fun y => w y • B.chartX p a y with hF
  have hFs : ContDiffOn ℝ ∞ F θ.target := hws.smul (B.contDiffOn_chartX p a)
  set dv : Eu m → ℝ := fun y => ∑ i, (fderiv ℝ F y (stdE i)) i with hdv
  have hdvs : ContDiffOn ℝ ∞ dv θ.target := by
    refine ContDiffOn.sum fun i _ => ?_
    have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ F y (stdE i)) θ.target :=
      (hFs.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn h1
  obtain ⟨d, hd⟩ := exists_smth_of_chart p ζ hζ (g := fun y => -((w y)⁻¹ * dv y))
    ((hws.inv fun y hy => (volDensity_pos hh p hy).ne').mul hdvs).neg
  refine ⟨d, fun φ ψ hψ => ?_⟩
  have hψs : tsupport ψ ⊆ tsupport ζ := by
    refine closure_mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by rw [hψ, h0, zero_mul])
  have hc1 : Continuous fun x : S => B.D ψ x a :=
    (continuous_apply a).comp (B.contMDiff_D ψ.contMDiff).continuous
  have hc2 : Continuous fun x : S => d x * φ x := d.contMDiff.continuous.mul φ.contMDiff.continuous
  have hi1 : Integrable (fun x : S => B.D ψ x a) (areaMeasure h S id) :=
    hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x : S => d x * φ x) (areaMeasure h S id) :=
    hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc3 : Continuous fun x : S => B.D ψ x a - d x * φ x := hc1.sub hc2
  rw [← sub_eq_zero, ← integral_sub hi1 hi2, integral_chart hh p hc3 fun x hx => ?_]
  swap
  · have h1 : x ∉ tsupport ζ := fun h => hx (hζ h)
    have h2 : ζ x = 0 := image_eq_zero_of_notMem_tsupport h1
    rw [B.D_eq_zero ψ fun h => h1 (hψs h), hd, h2]
    simp
  set K : Set (Eu m) := θ '' tsupport ζ with hK
  have hKc : IsCompact K := (isClosed_tsupport ζ).isCompact.image_of_continuousOn
    (θ.continuousOn.mono hζ)
  have hKt : K ⊆ θ.target := by
    rintro _ ⟨x, hx, rfl⟩; exact θ.map_source (hζ hx)
  set u : Eu m → ℝ := fun y => ψ (θ.symm y) with hu
  have hus : ContDiffOn ℝ ∞ u θ.target := contDiffOn_chart ψ.contMDiff p
  set G : Eu m → Eu m := θ.target.indicator fun y => u y • F y with hG
  have hG0 : ∀ y, y ∉ K → G y = 0 := by
    intro y hy
    by_cases hyt : y ∈ θ.target
    · have h1 : θ.symm y ∉ tsupport ζ := fun h => hy ⟨_, h, θ.right_inv hyt⟩
      have h2 : ψ (θ.symm y) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := ψ) fun h => h1 (hψs h)
      have h2 : u y = 0 := h2
      rw [hG, indicator_of_mem hyt, h2, zero_smul]
    · rw [hG, indicator_of_notMem hyt]
  have hGe : ∀ y ∈ θ.target, G =ᶠ[𝓝 y] fun y => u y • F y := fun y hy => by
    filter_upwards [ho.mem_nhds hy] with z hz
    rw [hG, indicator_of_mem hz]
  have hGz : ∀ y, y ∉ K → G =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hy] with z hz using hG0 z hz
  have hGs : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyt : y ∈ θ.target
    · exact ((hus.smul hFs).contDiffAt (ho.mem_nhds hyt)).congr_of_eventuallyEq (hGe y hyt)
    · exact contDiffAt_const.congr_of_eventuallyEq (hGz y fun h => hyt (hKt h))
  have hGc : HasCompactSupport G := HasCompactSupport.intro hKc hG0
  have hdiv : ∫ y, ∑ i, (fderiv ℝ G y (stdE i)) i = 0 := by
    have h1 : ∀ i : Fin m, ContDiff ℝ ∞ fun y => G y i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hGs
    have h2 : ∀ i : Fin m, HasCompactSupport fun y => G y i := fun i =>
      hGc.comp_left (g := fun v : Eu m => v i) rfl
    have h3 : ∀ (i : Fin m) y, (fderiv ℝ G y (stdE i)) i =
        fderiv ℝ (fun y => G y i) y (stdE i) := by
      intro i y
      have h4 := (EuclideanSpace.proj i : Eu m →L[ℝ] ℝ).hasFDerivAt.comp y
        (hGs.differentiable (by simp) y).hasFDerivAt
      exact (congrArg (fun L : Eu m →L[ℝ] ℝ => L (stdE i)) h4.fderiv).symm
    simp only [h3]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ => integral_fderiv_eq_zero (h1 i) (h2 i) _
    · intro i _
      exact (((h1 i).continuous_fderiv (by simp)).clm_apply
        continuous_const).integrable_of_hasCompactSupport ((h2 i).fderiv_apply ℝ _)
  have hdiv' : ∫ y in θ.target, ∑ i, (fderiv ℝ G y (stdE i)) i = 0 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).trans hdiv
    rw [(hGz y fun h => hy (hKt h)).fderiv_eq]
    simp
  rw [← hdiv']
  refine setIntegral_congr_fun ho.measurableSet fun y hy => ?_
  have hu' : DifferentiableAt ℝ u y := (hus.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  have hF' : DifferentiableAt ℝ F y := (hFs.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  have e1 : ∀ i : Fin m, (fderiv ℝ G y (stdE i)) i =
      u y * (fderiv ℝ F y (stdE i)) i + fderiv ℝ u y (stdE i) * F y i := by
    intro i
    rw [(hGe y hy).fderiv_eq, fderiv_fun_smul hu' hF']
    simp
  have e2 : ∑ i, fderiv ℝ u y (stdE i) * F y i = w y * B.D ψ (θ.symm y) a := by
    rw [B.D_chart ψ p hy a]
    have h1 : fderiv ℝ u y (F y) = ∑ i, F y i * fderiv ℝ u y (stdE i) := by
      conv_lhs => rw [eq_sum_stdE (F y)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    have h2 : fderiv ℝ u y (F y) = w y * fderiv ℝ u y (B.chartX p a y) := map_smul _ _ _
    rw [← h2, h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e3 : w y * (d (θ.symm y) * φ (θ.symm y)) = -(u y * dv y) := by
    have h1 : w y ≠ 0 := (volDensity_pos hh p hy).ne'
    have h2 : u y = ζ (θ.symm y) * φ (θ.symm y) := hψ _
    rw [hd, θ.right_inv hy, h2, smul_eq_mul]
    field_simp
  change w y * (B.D ψ (θ.symm y) a - d (θ.symm y) * φ (θ.symm y)) = _
  rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, e2, ← Finset.mul_sum, mul_sub,
    e3]
  ring

/-- A smooth partition of unity for finitely many charts. -/
theorem exists_partition (S : ClosedManifold m) (V : S → Set S) (hV : ∀ p, IsOpen (V p))
    (hp : ∀ p, p ∈ V p) : ∃ (t : Finset S) (f : t → Smth S ℝ), (∀ i, tsupport (f i) ⊆ V i) ∧
      ∀ x, ∑ i, f i x = 1 := by
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover V fun p => (hV p).mem_nhds (hp p)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 m) (isClosed_univ (X := S))
    (fun i : t => V i) (fun i => hV i) (by
      intro x _
      have h1 : x ∈ ⋃ p ∈ t, V p := by rw [ht]; exact mem_univ x
      simp only [mem_iUnion] at h1 ⊢
      obtain ⟨p, hpt, hx⟩ := h1
      exact ⟨⟨p, hpt⟩, hx⟩)
  refine ⟨t, fun i => f i, hf, fun x => ?_⟩
  rw [← finsum_eq_sum_of_fintype]
  exact f.sum_eq_one (mem_univ x)

/-- **The divergence of the fields `X_a`** for the volume measure of a Riemannian metric is a smooth
function. -/
theorem exists_divergence_vol {h : SymTensor m S} (hh : h ∈ Met m S) :
    ∃ d : Smth S (Fin B.N → ℝ), B.IsDivergence (B.vol h) d := by
  have := isFiniteMeasure_areaMeasure h
  obtain ⟨t, f, hf, hsum⟩ := exists_partition S (fun p => (chartAt (Eu m) p).source)
    (fun p => (chartAt (Eu m) p).open_source) (fun p => mem_chart_source _ p)
  choose d hd using fun (i : t) (a : Fin B.N) =>
    B.exists_local_divergence hh (i : S) (f i) (hf i) a
  refine ⟨⟨fun x a => ∑ i, d i a x, contMDiff_pi_module_iff.2 fun a =>
    contMDiff_finsetSum fun i _ => (d i a).contMDiff⟩, fun φ a => ?_⟩
  let ψ : t → Smth S ℝ := fun i => ⟨fun x => f i x * φ x, (f i).contMDiff.mul φ.contMDiff⟩
  have h1 : ∀ x, φ x = ∑ i, ψ i x := fun x => by
    change φ x = ∑ i, f i x * φ x
    rw [← Finset.sum_mul, hsum, one_mul]
  change ∫ x : S, B.D φ x a ∂(areaMeasure h S id) =
    ∫ x : S, (∑ i, d i a x) * φ x ∂(areaMeasure h S id)
  simp only [B.D_sum ψ φ h1, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => hd i a φ (ψ i) fun x => rfl
  · intro i _
    exact ((d i a).contMDiff.continuous.mul
      φ.contMDiff.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro i _
    exact ((continuous_apply a).comp
      (B.contMDiff_D (ψ i).contMDiff).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end Ambient

end DistinctAreas
