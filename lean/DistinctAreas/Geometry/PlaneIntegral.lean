/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.CurveForm
public import DistinctAreas.Geometry.NearestPoint
public import DistinctAreas.Geometry.Weights

/-!
# Integrals over the varifold of a curve

An integral over the varifold of a curve is an integral over the unit interval.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- The bundle of tangent planes is a Hausdorff space: a plane is determined by its base point and
by its image under an embedding. -/
private theorem plane_hausdorff_of_embedding {N : ℕ}
    (e : EuclideanEmbedding n M N) : T2Space (Plane n M) := by
  let j : Plane n M → Eu N × (Eu N →L[ℝ] Eu N) :=
    fun P => (e.1 P.pt, (e.image P).starProjection)
  have hj : Function.Injective j := by
    rintro ⟨p, S⟩ ⟨q, T⟩ hpq
    have hp : p = q := e.2.2.1 (congrArg Prod.fst hpq)
    cases hp
    have hproj :
        (e.image ⟨p, S⟩).starProjection = (e.image ⟨p, T⟩).starProjection :=
      congrArg Prod.snd hpq
    have hmap : e.image ⟨p, S⟩ = e.image ⟨p, T⟩ := by
      simpa only [Submodule.range_starProjection] using
        congrArg (fun A : Eu N →L[ℝ] Eu N => A.range) hproj
    have hST : S = T :=
      Submodule.map_injective_of_injective (e.2.2.2 p) hmap
    cases hST
    rfl
  have hc : Continuous j := by
    exact continuous_iInf_dom (i := N) (continuous_iInf_dom (i := e) continuous_induced_dom)
  exact T2Space.of_injective_continuous hj hc

/-- The bundle of tangent planes is a Hausdorff space. -/
instance t2Space_plane : T2Space (Plane n M) := by
  obtain ⟨N, e, -⟩ := exists_embedding_retraction M
  exact plane_hausdorff_of_embedding e

/-- An integral over an image measure under a continuous map `τ` of a compact space, for a function
`F` such that `F ∘ τ` is continuous. No measurability of `F` is needed. -/
theorem integral_map_of_continuous_comp {K Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] (μ : Measure K) {τ : K → Y} (hτ : Continuous τ) {F : Y → ℝ}
    (hF : Continuous (F ∘ τ)) : AEStronglyMeasurable F (μ.map τ) ∧
      ∫ y, F y ∂(μ.map τ) = ∫ x, F (τ x) ∂μ := by
  classical
  let G : Y → ℝ := (Set.range τ).indicator F
  have hC : IsClosed (Set.range τ) :=
    (isCompact_range hτ).isClosed
  have hG : Measurable G := by
    apply measurable_of_isClosed
    intro s hs
    have hImage :
        τ '' ((F ∘ τ) ⁻¹' s) = Set.range τ ∩ F ⁻¹' s := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, rfl⟩, hx⟩
      · rintro ⟨⟨x, rfl⟩, hx⟩
        exact ⟨x, hx, rfl⟩
    have hMeas : MeasurableSet (Set.range τ ∩ F ⁻¹' s) := by
      rw [← hImage]
      exact ((hs.preimage hF).isCompact.image hτ).isClosed.measurableSet
    by_cases hzero : (0 : ℝ) ∈ s
    · have hpre :
          G ⁻¹' s = (Set.range τ ∩ F ⁻¹' s) ∪ (Set.range τ)ᶜ := by
        ext y
        by_cases hy : y ∈ Set.range τ <;> simp [G, hy, hzero]
      rw [hpre]
      exact hMeas.union hC.measurableSet.compl
    · have hpre : G ⁻¹' s = Set.range τ ∩ F ⁻¹' s := by
        ext y
        by_cases hy : y ∈ Set.range τ <;> simp [G, hy, hzero]
      rw [hpre]
      exact hMeas
  have hmem : ∀ᵐ y ∂(μ.map τ), y ∈ Set.range τ := by
    rw [ae_iff]
    change (μ.map τ) (Set.range τ)ᶜ = 0
    rw [Measure.map_apply hτ.measurable hC.measurableSet.compl]
    have hpre : τ ⁻¹' (Set.range τ)ᶜ = (∅ : Set K) := by
      ext x
      simp
    rw [hpre, measure_empty]
  have hFG : F =ᵐ[μ.map τ] G := by
    filter_upwards [hmem] with y hy
    simp [G, hy]
  have hFm : AEStronglyMeasurable F (μ.map τ) :=
    hG.aestronglyMeasurable.congr hFG.symm
  exact ⟨hFm, MeasureTheory.integral_map hτ.measurable.aemeasurable hFm⟩

/-- The tangent line of a curve. -/
noncomputable def curvePlane (γ : ℝ → M) (t : ℝ) : Plane n M :=
  ⟨γ t, (mfderiv 𝓘(ℝ) (𝓡 n) γ t).range⟩

/-- The tangent line of a curve is spanned by the velocity. -/
private theorem curvePlane_dir_eq_span (γ : ℝ → M) (t : ℝ) :
    (curvePlane γ t).dir =
      ℝ ∙ (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) := by
  let L := mfderiv 𝓘(ℝ) (𝓡 n) γ t
  change L.range = ℝ ∙ L (1 : ℝ)
  ext v
  constructor
  · rintro ⟨s, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨s, ?_⟩
    exact (L.map_smul s (1 : ℝ)).symm.trans (congrArg L (mul_one (M := ℝ) s))
  · intro hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    calc
      L s = s • L (1 : ℝ) := by
        exact (congrArg L (mul_one (M := ℝ) s)).symm.trans (L.map_smul s (1 : ℝ))
      _ = v := hs

/-- The speed of a smooth curve is continuous. -/
private theorem continuous_curveSpeed (g : SymTensor n M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) :
    Continuous (fun t => √(curveForm g γ t)) := by
  exact (contDiff_curveForm_one g hγ).continuous.sqrt

/-- The product of the speed and a continuous function is integrable on the unit interval. -/
private theorem integrableOn_curveSpeed_mul (g : SymTensor n M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 1)) :
    IntegrableOn (fun t => √(curveForm g γ t) * h t) (Icc (0 : ℝ) 1) := by
  exact ((continuous_curveSpeed g hγ).continuousOn.mul hh).integrableOn_Icc

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the map `y ↦ γ (y 0)` on the Euclidean line. -/
private theorem mfderiv_curve_coord {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) (y v : Eu 1) :
    (mfderiv (𝓡 1) (𝓡 n) (fun y : Eu 1 => γ (y 0)) y v : Eu n) =
      mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0) (v 0) := by
  have h0 : HasMFDerivAt (𝓡 1) 𝓘(ℝ) (fun y : Eu 1 => y 0) y
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.hasMFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡 n) γ (y 0) (mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0)) :=
    ((hγ (y 0)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (h1.comp y h0).mfderiv
  exact congrArg (fun A : Eu 1 →L[ℝ] Eu n => A v) h2

/-- The tangent line of a curve is the image of the derivative of `y ↦ γ (y 0)`. -/
private theorem plane_curve_coord {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) (y : Eu 1) :
    (⟨γ (y 0), (mfderiv (𝓡 1) (𝓡 n) (fun y : Eu 1 => γ (y 0)) y).range⟩ : Plane n M) =
      curvePlane γ (y 0) := by
  refine congrArg (Plane.mk (γ (y 0))) (Submodule.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨v, rfl⟩
    exact ⟨(show Eu 1 from v) 0, (mfderiv_curve_coord hγ y v).symm⟩
  · rintro ⟨s, rfl⟩
    have h1 (s : ℝ) : (EuclideanSpace.single 0 s : Eu 1) 0 = s := by simp
    exact ⟨EuclideanSpace.single 0 (show ℝ from s), (mfderiv_curve_coord hγ y _).trans
      (congrArg (mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0)) (h1 s))⟩

/-- The area density of the map `y ↦ γ (y 0)` is the speed of the curve. -/
private theorem areaDensity_curve_coord (g : SymTensor n M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) (y : Eu 1) :
    areaDensity g (fun y : Eu 1 => γ (y 0)) y = √(curveForm g γ (y 0)) := by
  have h1 : (mfderiv (𝓡 1) (𝓡 n) (fun y : Eu 1 => γ (y 0)) y
      (EuclideanSpace.single 0 (1 : ℝ)) : Eu n) = mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0) (1 : ℝ) := by
    refine (mfderiv_curve_coord hγ y _).trans ?_
    simp
  unfold areaDensity gram curveForm
  rw [Matrix.det_fin_one, Matrix.of_apply]
  exact congrArg (fun v : TangentSpace (𝓡 n) (γ (y 0)) => √(g.1 (γ (y 0)) v v)) h1

/-- The tangent line of an immersed curve depends continuously on the parameter. -/
private theorem continuousOn_curvePlane {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0) :
    ContinuousOn (fun y : Eu 1 => curvePlane γ (y 0)) {y | y 0 ∈ Icc (0 : ℝ) 1} := by
  have h0 : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun y : Eu 1 => y 0) :=
    contMDiff_iff_contDiff.2 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hinj (y : Eu 1) (hy : y ∈ {y : Eu 1 | y 0 ∈ Icc (0 : ℝ) 1}) :
      Function.Injective (mfderiv (𝓡 1) (𝓡 n) (fun y : Eu 1 => γ (y 0)) y) := by
    refine (injective_iff_map_eq_zero _).2 fun (v : Eu 1) hv => ?_
    have h1 : mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0) (v 0) = 0 := (mfderiv_curve_coord hγ y v).symm.trans hv
    have h2 : (v 0) • mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0) (1 : ℝ) = 0 := by
      refine Eq.trans ?_ h1
      refine ((mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0)).map_smul (v 0) (1 : ℝ)).symm.trans ?_
      exact congrArg (mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0)) (mul_one (M := ℝ) (v 0))
    have h3 : v 0 = 0 := (smul_eq_zero.1 h2).resolve_right (hi _ hy)
    refine PiLp.ext (x := v) (y := (0 : Eu 1)) fun i => ?_
    rw [Subsingleton.elim i 0]
    exact h3
  have h := continuousOn_tangentPlane (F := fun y : Eu 1 => γ (y 0))
    (K := {y | y 0 ∈ Icc (0 : ℝ) 1})
    (fun y _ => ((hγ.comp h0) y).of_le (by simp)) hinj
  exact h.congr fun y _ => (plane_curve_coord hγ y).symm

/-- The image of a measure with a density under a measure preserving map. -/
private theorem map_withDensity_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {φ : X → Y} (hφ : MeasurePreserving φ μ ν) {ρ : Y → ENNReal}
    (hρ : Measurable ρ) : (μ.withDensity fun x => ρ (φ x)).map φ = ν.withDensity ρ := by
  ext s hs
  rw [Measure.map_apply hφ.measurable hs, withDensity_apply _ hs,
    withDensity_apply _ (hφ.measurable hs), hφ.setLIntegral_comp_preimage hs hρ]

/-- The varifold of a curve is the image of the length measure on the unit interval under the
tangent line. -/
private theorem curveVarifold_eq_map {g : SymTensor n M} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0) :
    Continuous (fun t : unitInterval => curvePlane γ (t : ℝ)) ∧
      curveVarifold g γ = ((volume : Measure unitInterval).withDensity
        fun t => ENNReal.ofReal √(curveForm g γ t)).map
          fun t : unitInterval => curvePlane γ (t : ℝ) := by
  let K : Set (Eu 1) := {y | y 0 ∈ Icc (0 : ℝ) 1}
  let φ : ℝ → Eu 1 := fun t => WithLp.toLp 2 fun _ => t
  have hφ : MeasurePreserving φ volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hφc : Continuous φ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
  have hcoord : Continuous fun y : Eu 1 => y 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hK : MeasurableSet K := hcoord.measurable measurableSet_Icc
  let j : unitInterval → Eu 1 := fun t => φ t
  have hj : MeasurePreserving j volume (volume.restrict K) :=
    (hφ.restrict_preimage hK).comp unitInterval.measurePreserving_coe
  have hT := continuousOn_curvePlane hγ hi
  have hτ : Continuous (fun t : unitInterval => curvePlane γ (t : ℝ)) :=
    hT.comp_continuous (f := j) (hφc.comp continuous_subtype_val) fun t => t.2
  refine ⟨hτ, ?_⟩
  have hρ : Measurable fun y : Eu 1 => ENNReal.ofReal √(curveForm g γ (y 0)) :=
    ((continuous_curveSpeed g hγ).comp hcoord).measurable.ennreal_ofReal
  have hmap := map_withDensity_comp hj hρ
  have hTm : AEMeasurable (fun y : Eu 1 => curvePlane γ (y 0))
      ((volume.restrict K).withDensity fun y => ENNReal.ofReal √(curveForm g γ (y 0))) :=
    (hT.aemeasurable hK).mono_ac (withDensity_absolutelyContinuous _ _)
  unfold curveVarifold pieceVarifold
  simp only [areaDensity_curve_coord g hγ, plane_curve_coord hγ]
  change Measure.map _ ((volume.restrict K).withDensity _) = _
  rw [← hmap] at hTm ⊢
  exact AEMeasurable.map_map_of_aemeasurable hTm hj.measurable.aemeasurable

/-- An integral over the varifold of a smooth curve with nonzero velocity on the unit interval is
`∫ |γ'| h`, if the integrand has the value `h t` at the tangent line at the time `t`, with a
continuous function `h`. -/
theorem integral_curveVarifold {g : SymTensor n M} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0) {F : Plane n M → ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 1)) (hF : ∀ t ∈ Icc (0 : ℝ) 1, F (curvePlane γ t) = h t) :
    Integrable F (curveVarifold g γ) ∧
      ∫ P, F P ∂(curveVarifold g γ) = ∫ t in (0 : ℝ)..1, √(curveForm g γ t) * h t := by
  obtain ⟨hτ, hV⟩ := curveVarifold_eq_map (g := g) hγ hi
  have hs : Continuous fun t : unitInterval => √(curveForm g γ (t : ℝ)) :=
    (continuous_curveSpeed g hγ).comp continuous_subtype_val
  have hFτ : (F ∘ fun t : unitInterval => curvePlane γ (t : ℝ)) =
      fun t : unitInterval => h (t : ℝ) :=
    funext fun t => hF t t.2
  have hhc : Continuous fun t : unitInterval => h (t : ℝ) :=
    hh.comp_continuous continuous_subtype_val fun t => t.2
  have hfin : IsFiniteMeasure ((volume : Measure unitInterval).withDensity
      fun t => ENNReal.ofReal √(curveForm g γ t)) :=
    isFiniteMeasure_withDensity_ofReal
      (hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
  obtain ⟨hFm, hint⟩ := integral_map_of_continuous_comp
    ((volume : Measure unitInterval).withDensity fun t => ENNReal.ofReal √(curveForm g γ t))
    hτ (F := F) (hFτ ▸ hhc)
  rw [hV]
  refine ⟨?_, ?_⟩
  · rw [integrable_map_measure hFm hτ.measurable.aemeasurable, hFτ]
    exact hhc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · rw [hint, integral_withDensity_eq_integral_toReal_smul hs.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    calc
      _ = ∫ t : unitInterval, (fun t : ℝ => √(curveForm g γ t) * h t) (t : ℝ) := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        change (ENNReal.ofReal √(curveForm g γ t)).toReal • F (curvePlane γ t) = _
        rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), hF t t.2, smul_eq_mul]
      _ = ∫ t in Icc (0 : ℝ) 1, √(curveForm g γ t) * h t :=
        integral_subtype_comap measurableSet_Icc fun t : ℝ => √(curveForm g γ t) * h t
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- The mass of the varifold of a smooth curve with nonzero velocity on the unit interval is finite,
and it is the length of the curve. -/
theorem curveVarifold_univ {g : SymTensor n M} {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0) :
    curveVarifold g γ univ ≠ ⊤ ∧
      (curveVarifold g γ).real univ = ∫ t in (0 : ℝ)..1, √(curveForm g γ t) := by
  have h :=
    integral_curveVarifold (g := g) hγ hi
      (F := fun _ => (1 : ℝ)) (h := fun _ => (1 : ℝ))
      continuousOn_const (fun _ _ => rfl)
  refine ⟨?_, ?_⟩
  · have hfinite : curveVarifold g γ univ < ⊤ := by
      simpa [HasFiniteIntegral] using h.1.hasFiniteIntegral
    exact ne_of_lt hfinite
  · simpa only [integral_const, smul_eq_mul, mul_one] using h.2

end DistinctAreas
