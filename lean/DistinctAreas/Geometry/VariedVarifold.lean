/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.AreaVarifold
public import DistinctAreas.Geometry.PlaneIntegral
public import DistinctAreas.Surface.AreaLagrangian
public import DistinctAreas.Surface.PlaneMap

/-!
# Minimal immersions give stationary varifolds

The mass of the image of an immersed varifold under a smooth map `φ : M → M` is the area of the map
`φ ∘ f`. So the varifold of a closed minimal immersion is stationary and not zero.
-/

@[expose] public section

open scoped Manifold ContDiff Topology Matrix
open MeasureTheory Set Filter

namespace DistinctAreas

/-- The quotient of the Gram determinants of two bilinear forms does not depend on the basis. -/
theorem gram_det_div_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {ι κ : Type} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (b : Module.Basis ι ℝ V) (c : Module.Basis κ ℝ V)
    (β β' : LinearMap.BilinForm ℝ V) :
    (Matrix.of fun i j => β (c i) (c j)).det / (Matrix.of fun i j => β' (c i) (c j)).det =
      (Matrix.of fun i j => β (b i) (b j)).det / (Matrix.of fun i j => β' (b i) (b j)).det := by
  let e : κ ≃ ι := c.indexEquiv b
  let P : Matrix ι ι ℝ := b.toMatrix (c.reindex e)
  have h1 : ∀ γ : LinearMap.BilinForm ℝ V, (Matrix.of fun i j => γ (c i) (c j)).det =
      P.det ^ 2 * (Matrix.of fun i j => γ (b i) (b j)).det := by
    intro γ
    have h2 : (Matrix.of fun i j => γ (c.reindex e i) (c.reindex e j)) =
        Pᵀ * (Matrix.of fun i j => γ (b i) (b j)) * P := by
      ext i j
      have h3 : ∀ i, c.reindex e i = ∑ k, P k i • b k := fun i =>
        (b.sum_toMatrix_smul_self (c.reindex e) i).symm
      rw [Matrix.of_apply, h3 i, h3 j]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have h4 : (Matrix.of fun i j => γ (c i) (c j)) =
        (Matrix.of fun i j => γ (c.reindex e i) (c.reindex e j)).submatrix e e := by
      ext i j
      simp
    rw [h4, Matrix.det_submatrix_equiv_self, h2, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    ring
  have hP : P.det ≠ 0 := by
    have h5 := b.isUnit_det (c.reindex e)
    rw [Module.Basis.det_apply] at h5
    exact h5.ne_zero
  rw [h1 β, h1 β']
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hP)

variable {n m : ℕ} {M : ClosedManifold n} {S : ClosedManifold m}

/-- The unit vectors are linearly independent. -/
theorem linearIndependent_unit : LinearIndependent ℝ
    fun i : Fin m => (EuclideanSpace.single i (1 : ℝ) : Eu m) := by
  have h := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.linearIndependent
  convert h using 1
  ext1 i
  simp

/-- The Gram determinant of the derivatives of an immersion is positive. -/
theorem det_gram_immersion_pos {g : SymTensor n M} (hg : g ∈ Met n M) {f : S → M} {x : S}
    (hi : Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) :
    0 < (gram g (f x) fun i : Fin m =>
      mfderiv (𝓡 m) (𝓡 n) f x (EuclideanSpace.single i (1 : ℝ) : Eu m)).det :=
  det_gram_pos hg (f x) (linearIndependent_unit.map'
    (mfderiv (𝓡 m) (𝓡 n) f x).toLinearMap (LinearMap.ker_eq_bot.2 hi))

/-- A tensor as a bilinear form on a tangent space. -/
def formAt (g : SymTensor n M) (x : M) : LinearMap.BilinForm ℝ (Eu n) :=
  LinearMap.mk₂ ℝ (fun v w => form g x v w) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) fun _ _ _ => by simp

set_option backward.isDefEq.respectTransparency false in
/-- The factor by which `φ` changes the area of a tangent plane of `f` is the quotient of the
relative densities of `φ ∘ f` and `f`. -/
theorem planeJacobian_planeMap {g : SymTensor n M} (hg : g ∈ Met n M) {h : SymTensor m S}
    (hh : h ∈ Met m S) {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) {φ : M → M}
    (hφ : ContMDiff (𝓡 n) (𝓡 n) ∞ φ) (x : S) :
    planeJacobian g φ (planeMap f x) = relativeDensity g h (φ ∘ f) x / relativeDensity g h f x := by
  let D : Eu m →ₗ[ℝ] Eu n := (mfderiv (𝓡 m) (𝓡 n) f x).toLinearMap
  let D' : Eu n →ₗ[ℝ] Eu n := (mfderiv (𝓡 n) (𝓡 n) φ (f x)).toLinearMap
  have hD : Function.Injective D := hi x
  let W : Submodule ℝ (Eu n) := LinearMap.range D
  let b : Module.Basis (Fin m) ℝ W :=
    ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis).map (LinearEquiv.ofInjective D hD)
  let c : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W := Module.finBasis ℝ W
  let β : LinearMap.BilinForm ℝ W :=
    (formAt g (φ (f x))).compl₁₂ (D' ∘ₗ W.subtype) (D' ∘ₗ W.subtype)
  let β' : LinearMap.BilinForm ℝ W := (formAt g (f x)).compl₁₂ W.subtype W.subtype
  have hcomp : mfderiv (𝓡 m) (𝓡 n) (φ ∘ f) x =
      (mfderiv (𝓡 n) (𝓡 n) φ (f x)).comp (mfderiv (𝓡 m) (𝓡 n) f x) :=
    mfderiv_comp x (hφ.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have hb : ∀ i, ((b i : W) : Eu n) = D (EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    simp only [b, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    rfl
  have h1 : planeJacobian g φ (planeMap f x) = √((Matrix.of fun i j => β (c i) (c j)).det /
      (Matrix.of fun i j => β' (c i) (c j)).det) := rfl
  have h2 : (Matrix.of fun i j => β (b i) (b j)) = gram g ((φ ∘ f) x) fun i : Fin m =>
      mfderiv (𝓡 m) (𝓡 n) (φ ∘ f) x (EuclideanSpace.single i (1 : ℝ) : Eu m) := by
    ext i j
    change form g (φ (f x)) (D' (b i : W)) (D' (b j : W)) = _
    rw [hb, hb, hcomp]
    rfl
  have h3 : (Matrix.of fun i j => β' (b i) (b j)) = gram g (f x) fun i : Fin m =>
      mfderiv (𝓡 m) (𝓡 n) f x (EuclideanSpace.single i (1 : ℝ) : Eu m) := by
    ext i j
    change form g (f x) (b i : W) (b j : W) = _
    rw [hb, hb]
    rfl
  have hpos : 0 < (gram h x fun i : Fin m => (EuclideanSpace.single i (1 : ℝ) : Eu m)).det :=
    det_gram_pos hh x linearIndependent_unit
  rw [h1, gram_det_div_eq b c β β', h2, h3]
  unfold relativeDensity
  rw [← Real.sqrt_div' _ (div_pos (det_gram_immersion_pos hg (hi x)) hpos).le,
    div_div_div_cancel_right₀ hpos.ne']

/-- **The mass of the image** of the varifold of a smooth immersion `f` under a smooth map
`φ : M → M` is the area of the composed map `φ ∘ f`, for a Riemannian metric on `M`. -/
theorem integral_planeJacobian_immersedVarifold {g : SymTensor n M} (hg : g ∈ Met n M) {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x))
    {φ : M → M} (hφ : ContMDiff (𝓡 n) (𝓡 n) ∞ φ) :
    ∫ P, planeJacobian g φ P ∂(immersedVarifold g S f) =
      (areaMeasure g S fun x => φ (f x)).real univ := by
  obtain ⟨A⟩ := nonempty_ambient M
  obtain ⟨B⟩ := nonempty_ambient S
  let 𝓑 : Base M S := ⟨A, B, g, hg, f, hf, hi⟩
  have hh : 𝓑.pull ∈ Met m S := 𝓑.pull_mem_met
  have hφf : ContMDiff (𝓡 m) (𝓡 n) ∞ (φ ∘ f) := hφ.comp hf
  have hc1 := continuous_relativeDensity g hh hφf
  have hc2 := continuous_relativeDensity g hh hf
  have hpos : ∀ x, 0 < relativeDensity g 𝓑.pull f x := fun x =>
    Real.sqrt_pos.2 (div_pos (det_gram_immersion_pos hg (hi x))
      (det_gram_pos hh x linearIndependent_unit))
  have hJ : (planeJacobian g φ ∘ planeMap f) = fun x =>
      relativeDensity g 𝓑.pull (φ ∘ f) x / relativeDensity g 𝓑.pull f x :=
    funext fun x => planeJacobian_planeMap hg hh hf hi hφ x
  have hτ : Continuous (planeMap f) := continuous_planeMap hf hi
  have h1 := (integral_map_of_continuous_comp (areaMeasure g S f) hτ (F := planeJacobian g φ)
    (by rw [hJ]; exact hc1.div hc2 fun x => (hpos x).ne')).2
  have h2 : immersedVarifold g S f = (areaMeasure g S f).map (planeMap f) := rfl
  rw [h2, h1]
  have h3 : ∀ x, planeJacobian g φ (planeMap f x) =
      relativeDensity g 𝓑.pull (φ ∘ f) x / relativeDensity g 𝓑.pull f x := congrFun hJ
  simp only [h3]
  rw [areaMeasure_eq_withDensity g hh hf, integral_withDensity_eq_integral_toReal_smul
    hc2.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  change _ = (areaMeasure g S (φ ∘ f)).real univ
  have h5 : ∀ x, 0 ≤ relativeDensity g 𝓑.pull (φ ∘ f) x := fun x => Real.sqrt_nonneg _
  rw [areaMeasure_eq_withDensity g hh hφf, measureReal_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ h5) hc1.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (ENNReal.ofReal (relativeDensity g 𝓑.pull f x)).toReal •
    (relativeDensity g 𝓑.pull (φ ∘ f) x / relativeDensity g 𝓑.pull f x) = _
  rw [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_div_cancel₀ _ (hpos x).ne']

/-- The area of an immersion of a closed manifold is positive. -/
theorem area_pos_of_immersion {g : SymTensor n M} (hg : g ∈ Met n M) {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) :
    0 < (areaMeasure g S f).real univ := by
  let p : S := Classical.arbitrary S
  let φ := chartAt (Eu m) p
  have hpos : areaMeasure g S f φ.source ≠ 0 := by
    rw [isAreaMeasure_areaMeasure g S hf p φ.source φ.open_source.measurableSet Subset.rfl,
      φ.image_source_eq_target]
    intro h0
    have hmeas : AEMeasurable (fun y => ENNReal.ofReal (areaDensity g (f ∘ φ.symm) y))
        (volume.restrict φ.target) :=
      ((continuousOn_areaDensity_chart g S hf p).aemeasurable
        φ.open_target.measurableSet).ennreal_ofReal
    rw [lintegral_eq_zero_iff' hmeas, EventuallyEq, ae_restrict_iff' φ.open_target.measurableSet]
      at h0
    have h1 : volume φ.target = 0 := by
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h0)
      simp only [mem_ofPred_eq, Classical.not_imp]
      exact ⟨hy, (ENNReal.ofReal_pos.2
        (areaDensity_pos hg (injective_mfderiv_chart hf hi p hy))).ne'⟩
    exact (φ.open_target.measure_pos volume ⟨φ p, φ.map_source (mem_chart_source _ p)⟩).ne' h1
  exact ENNReal.toReal_pos (fun h => hpos (measure_mono_null (subset_univ _) h))
    (areaMeasure_univ_ne_top g S hf)

/-- **The varifold of a closed minimal immersion is stationary,** for a Riemannian metric. -/
theorem isStationary_immersedVarifold {g : SymTensor n M} (hg : g ∈ Met n M) {f : S → M}
    (hf : IsMinimalImmersion g S f) : IsStationary g (immersedVarifold g S f) := by
  refine ⟨(isIntegralVarifold_immersedVarifold g hf.smooth hf.immersion).1, fun Φ hΦ hΦ0 => ?_⟩
  have h1 := hf.critical (fun p => Φ (p.1, f p.2))
    (hΦ.comp (contMDiff_fst.prodMk (hf.smooth.comp contMDiff_snd))) fun x => hΦ0 (f x)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact integral_planeJacobian_immersedVarifold hg hf.smooth hf.immersion
    (hΦ.comp (contMDiff_const.prodMk contMDiff_id))

end DistinctAreas
