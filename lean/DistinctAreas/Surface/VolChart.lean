/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Tensor.Objects
public import DistinctAreas.Geometry.AreaMeasure
public import DistinctAreas.Geometry.NearestPoint

/-!
# The volume measure and the Gram matrix of a metric in charts

In a chart the volume measure has the density `√ det h_{ij}`, and the scalar product of covectors
does not depend on the basis. This gives the integral of a function with support in a chart.
-/

@[expose] public section

open scoped Manifold ContDiff Topology Matrix
open MeasureTheory Set Filter

namespace DistinctAreas

section Matrices

variable {m : ℕ}

/-- The standard basis vectors. -/
noncomputable abbrev stdE (i : Fin m) : Eu m := EuclideanSpace.single i (1 : ℝ)

theorem eq_sum_stdE (v : Eu m) : v = ∑ i, v i • stdE i := by
  ext j
  simp [stdE, Finset.sum_apply, Pi.single_apply]

/-- The determinant of a matrix of smooth functions is smooth. -/
theorem contDiffOn_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {M : E → Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i j, ContDiffOn ℝ ∞ (fun y => M y i j) s) :
    ContDiffOn ℝ ∞ (fun y => (M y).det) s := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM _ _)

/-- The inverse of a matrix of smooth functions is smooth. -/
theorem contDiffOn_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {M : E → Matrix (Fin m) (Fin m) ℝ} (hM : ∀ i j, ContDiffOn ℝ ∞ (fun y => M y i j) s)
    (h0 : ∀ y ∈ s, (M y).det ≠ 0) (i j : Fin m) : ContDiffOn ℝ ∞ (fun y => (M y)⁻¹ i j) s := by
  have h1 : ContDiffOn ℝ ∞ (fun y => ((M y).updateRow j (Pi.single i 1)).det) s := by
    refine contDiffOn_det fun k l => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffOn_const
    · exact hM k l
  have h2 : ContDiffOn ℝ ∞ (fun y => ((M y).det)⁻¹) s := (contDiffOn_det hM).inv h0
  refine (h2.mul h1).congr fun y _ => ?_
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]

/-- The matrix of a scalar product in a basis is positive definite. -/
theorem posDef_of_form (b : Bil m) (hs : ∀ v w, b v w = b w v) (hp : ∀ v, v ≠ 0 → 0 < b v v)
    (T : Eu m →L[ℝ] Eu m) (hT : Function.Injective T) :
    (Matrix.of fun i j => b (T (stdE i)) (T (stdE j))).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, hs (T (stdE j))]
  · set V : Eu m := WithLp.toLp 2 v with hV
    have h1 : V ≠ 0 := fun h => hv (by
      funext i; exact congrFun (congrArg (fun u : Eu m => (u : Fin m → ℝ)) h) i)
    have h2 : T V ≠ 0 := fun h => h1 (hT (h.trans (map_zero T).symm))
    have h3 : T V = ∑ i, v i • T (stdE i) := by
      conv_lhs => rw [eq_sum_stdE V]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul T _ _
    have h4 : star v ⬝ᵥ (Matrix.of fun i j => b (T (stdE i)) (T (stdE j))) *ᵥ v =
        b (T V) (T V) := by
      rw [h3]
      simp only [map_sum, map_smul, sum_apply, smul_apply,
        dotProduct, Matrix.mulVec, Matrix.of_apply, smul_eq_mul, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hs (T (stdE j)) (T (stdE i))]
      ring
    rw [h4]
    exact hp _ h2

theorem sum_sum_eq_dotProduct (M : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    ∑ i, ∑ j, M i j * u i * v j = u ⬝ᵥ M *ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The scalar product of covectors does not depend on the basis.** -/
theorem dual_invariance (b : Bil m) (T : Eu m →L[ℝ] Eu m) (hT : Function.Injective T)
    (α β : Eu m →L[ℝ] ℝ) :
    ∑ i, ∑ j, (Matrix.of fun i j => b (T (stdE i)) (T (stdE j)))⁻¹ i j * α (T (stdE i)) *
        β (T (stdE j)) =
      ∑ i, ∑ j, (Matrix.of fun i j => b (stdE i) (stdE j))⁻¹ i j * α (stdE i) * β (stdE j) := by
  set G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => b (stdE i) (stdE j) with hG
  set C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k i => T (stdE i) k with hC
  have hTe : ∀ i, T (stdE i) = ∑ k, C k i • stdE k := fun i => eq_sum_stdE _
  have h1 : (Matrix.of fun i j => b (T (stdE i)) (T (stdE j))) = Cᵀ * G * C := by
    ext i j
    rw [Matrix.of_apply, hTe i, hTe j]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, hG,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hC1 : IsUnit C := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    have h2 : ∀ v : Fin m → ℝ, T (WithLp.toLp 2 v) = WithLp.toLp 2 (C *ᵥ v) := by
      intro v
      have h3 : T (WithLp.toLp 2 v) = ∑ i, v i • T (stdE i) := by
        conv_lhs => rw [eq_sum_stdE (WithLp.toLp 2 v)]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul T _ _
      rw [h3]
      ext k
      simp [Matrix.mulVec, dotProduct, hC, mul_comm]
    have h4 : T (WithLp.toLp 2 v) = T (WithLp.toLp 2 w) := by
      rw [h2, h2]; exact congrArg _ hvw
    funext i
    exact congrFun (congrArg (fun u : Eu m => (u : Fin m → ℝ)) (hT h4)) i
  have hC2 : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).1 hC1
  have hC3 : IsUnit Cᵀ.det := by rwa [Matrix.det_transpose]
  have hα : ∀ γ : Eu m →L[ℝ] ℝ, (fun i => γ (T (stdE i))) = Cᵀ *ᵥ fun k => γ (stdE k) := by
    intro γ
    funext i
    rw [hTe i]
    simp [Matrix.mulVec, dotProduct]
  have e1 := sum_sum_eq_dotProduct (Cᵀ * G * C)⁻¹ (fun i => α (T (stdE i)))
    (fun i => β (T (stdE i)))
  have e2 := sum_sum_eq_dotProduct G⁻¹ (fun i => α (stdE i)) (fun i => β (stdE i))
  rw [h1]
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [hα, hα, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  congr 2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hC3, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hC2, Matrix.one_mul]

/-- Two double sums. -/
theorem sum_form_comm {K : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → Fin K → ℝ)
    (q : Fin K → Fin K → ℝ) :
    ∑ a, ∑ b, (∑ i, ∑ j, M i j * u i a * v j b) * q a b =
      ∑ i, ∑ j, M i j * ∑ a, ∑ b, u i a * v j b * q a b := by
  calc ∑ a, ∑ b, (∑ i, ∑ j, M i j * u i a * v j b) * q a b
      = ∑ a, ∑ b, ∑ i, ∑ j, M i j * (u i a * v j b * q a b) := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ a, ∑ i, ∑ b, ∑ j, M i j * (u i a * v j b * q a b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, M i j * (u i a * v j b * q a b) := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, M i j * (u i a * v j b * q a b) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ a, ∑ b, M i j * (u i a * v j b * q a b) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

end Matrices

section Charts

variable {m : ℕ} {S : ClosedManifold m} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Smoothness of a function can be checked in the charts. -/
theorem contMDiff_of_chart {f : S → W} (h : ∀ p : S,
    ContDiffOn ℝ ∞ (fun y => f ((chartAt (Eu m) p).symm y)) (chartAt (Eu m) p).target) :
    ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ f := by
  intro x
  have h1 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (chartAt (Eu m) x) x :=
    contMDiffOn_chart.contMDiffAt
      ((chartAt (Eu m) x).open_source.mem_nhds (mem_chart_source _ x))
  have h2 : ContDiffAt ℝ ∞ (fun y => f ((chartAt (Eu m) x).symm y)) (chartAt (Eu m) x x) :=
    (h x).contDiffAt ((chartAt (Eu m) x).open_target.mem_nhds (mem_chart_target _ x))
  refine (ContMDiffAt.comp x h2.contMDiffAt h1).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Eu m) x).open_source.mem_nhds (mem_chart_source _ x)] with z hz
  simp [(chartAt (Eu m) x).left_inv hz]

/-- A smooth function in a chart. -/
theorem contDiffOn_chart {f : S → W} (hf : ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ f) (p : S) :
    ContDiffOn ℝ ∞ (fun y => f ((chartAt (Eu m) p).symm y)) (chartAt (Eu m) p).target :=
  fun _ hy => (contDiffAt_comp_chart_symm S hf p hy).contDiffWithinAt

/-- A smooth function in a chart, multiplied with a cut-off function, is smooth on `S`. -/
theorem exists_smth_of_chart (p : S) (ζ : SmoothFun m S)
    (hζ : tsupport ζ ⊆ (chartAt (Eu m) p).source) {g : Eu m → W}
    (hg : ContDiffOn ℝ ∞ g (chartAt (Eu m) p).target) :
    ∃ f : C^∞⟮𝓡 m, S; 𝓘(ℝ, W), W⟯, ∀ x, f x = ζ x • g (chartAt (Eu m) p x) := by
  refine ⟨⟨fun x => ζ x • g (chartAt (Eu m) p x), contMDiff_of_tsupport fun x hx => ?_⟩,
    fun _ => rfl⟩
  have hx' : x ∈ (chartAt (Eu m) p).source := hζ (tsupport_smul_subset_left _ _ hx)
  have h1 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (chartAt (Eu m) p) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt (Eu m) p).open_source.mem_nhds hx')
  have h2 : ContDiffAt ℝ ∞ g (chartAt (Eu m) p x) :=
    hg.contDiffAt ((chartAt (Eu m) p).open_target.mem_nhds ((chartAt (Eu m) p).map_source hx'))
  exact ζ.contMDiff.contMDiffAt.smul (ContMDiffAt.comp x h2.contMDiffAt h1)

/-- The matrix of a tensor in a chart. -/
noncomputable def chartGram (h : SymTensor m S) (p : S) (y : Eu m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => SymTensor.coord h p y (stdE i) (stdE j)

theorem contDiffOn_chartGram (h : SymTensor m S) (p : S) (i j : Fin m) :
    ContDiffOn ℝ ∞ (fun y => chartGram h p y i j) (chartAt (Eu m) p).target :=
  (evalBil (stdE i) (stdE j)).contDiff.comp_contDiffOn (isRep_symTensor.smooth h p)

theorem chartD_injective (p : S) {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target) :
    Function.Injective (chartD p y) :=
  (mdifferentiable_chart (I := 𝓡 m) p).symm.mfderiv_injective hy

/-- The matrix of a Riemannian metric in a chart is positive definite. -/
theorem posDef_chartGram {h : SymTensor m S} (hh : h ∈ Met m S) (p : S) {y : Eu m}
    (hy : y ∈ (chartAt (Eu m) p).target) : (chartGram h p y).PosDef :=
  posDef_of_form (form h ((chartAt (Eu m) p).symm y)) (fun v w => h.2 _ v w) (fun v hv => hh _ v hv)
    (chartD p y) (chartD_injective p hy)

theorem posDef_gram {h : SymTensor m S} (hh : h ∈ Met m S) (x : S) :
    (gram h x fun l : Fin m => (stdE l : Eu m)).PosDef :=
  posDef_of_form (form h x) (fun v w => h.2 _ v w) (fun v hv => hh _ v hv)
    (ContinuousLinearMap.id ℝ (Eu m)) fun _ _ h => h

/-- The density of the volume in a chart. -/
noncomputable def volDensity (h : SymTensor m S) (p : S) (y : Eu m) : ℝ := √(chartGram h p y).det

theorem areaDensity_id (h : SymTensor m S) (p : S) (y : Eu m) :
    areaDensity h (id ∘ (chartAt (Eu m) p).symm) y = volDensity h p y := rfl

/-- The density of the volume of a Riemannian metric in a chart is positive. -/
theorem volDensity_pos {h : SymTensor m S} (hh : h ∈ Met m S) (p : S) {y : Eu m}
    (hy : y ∈ (chartAt (Eu m) p).target) : 0 < volDensity h p y :=
  Real.sqrt_pos.2 (posDef_chartGram hh p hy).det_pos

/-- The density of the volume of a Riemannian metric in a chart is smooth. -/
theorem contDiffOn_volDensity {h : SymTensor m S} (hh : h ∈ Met m S) (p : S) :
    ContDiffOn ℝ ∞ (volDensity h p) (chartAt (Eu m) p).target :=
  (contDiffOn_det (contDiffOn_chartGram h p)).sqrt
    fun _ hy => (posDef_chartGram hh p hy).det_pos.ne'

/-- The volume of a subset of a chart. -/
theorem areaMeasure_chart (h : SymTensor m S) (p : S) {A : Set S} (hA : MeasurableSet A)
    (hAp : A ⊆ (chartAt (Eu m) p).source) : areaMeasure h S id A =
      ∫⁻ y in chartAt (Eu m) p '' A, ENNReal.ofReal (volDensity h p y) :=
  isAreaMeasure_areaMeasure h S contMDiff_id p A hA hAp

/-- The volume of a closed manifold is finite. -/
theorem isFiniteMeasure_areaMeasure (h : SymTensor m S) : IsFiniteMeasure (areaMeasure h S id) :=
  ⟨(areaMeasure_univ_ne_top h S contMDiff_id).lt_top⟩

/-- Nonempty open sets have positive volume. -/
theorem areaMeasure_pos_of_isOpen {h : SymTensor m S} (hh : h ∈ Met m S) {V : Set S}
    (hV : IsOpen V) (hne : V.Nonempty) : areaMeasure h S id V ≠ 0 := by
  obtain ⟨p, hp⟩ := hne
  set φ := chartAt (Eu m) p with hφ
  have hA : IsOpen (V ∩ φ.source) := hV.inter φ.open_source
  have h1 := areaMeasure_chart h p hA.measurableSet inter_subset_right
  have h2 : IsOpen (φ '' (V ∩ φ.source)) := φ.isOpen_image_of_subset_source hA inter_subset_right
  have h3 : (φ '' (V ∩ φ.source)).Nonempty := ⟨φ p, p, ⟨hp, mem_chart_source _ p⟩, rfl⟩
  have h4 : φ '' (V ∩ φ.source) ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩; exact φ.map_source hx.2
  have h5 : areaMeasure h S id (V ∩ φ.source) ≠ 0 := by
    rw [h1]
    intro h0
    have h6 : AEMeasurable (fun y => ENNReal.ofReal (volDensity h p y))
        (volume.restrict (φ '' (V ∩ φ.source))) :=
      (((contDiffOn_volDensity hh p).continuousOn.mono h4).aemeasurable
        h2.measurableSet).ennreal_ofReal
    rw [lintegral_eq_zero_iff' h6, EventuallyEq, ae_restrict_iff' h2.measurableSet] at h0
    have h7 : volume (φ '' (V ∩ φ.source)) = 0 := by
      refine measure_mono_null (fun y hy => ?_) h0
      simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp]
      exact ⟨hy, by
        simpa using volDensity_pos hh p (h4 hy)⟩
    exact (h2.measure_pos volume h3).ne' h7
  exact fun h0 => h5 (measure_mono_null inter_subset_left h0)

/-- **The integral of a function with support in a chart,** for a Riemannian metric and a continuous
function that vanishes outside of the domain of the chart. -/
theorem integral_chart {h : SymTensor m S} (hh : h ∈ Met m S) (p : S) {g : S → ℝ}
    (hg : Continuous g) (h0 : ∀ x, x ∉ (chartAt (Eu m) p).source → g x = 0) :
    ∫ x, g x ∂(areaMeasure h S id) = ∫ y in (chartAt (Eu m) p).target,
      volDensity h p y * g ((chartAt (Eu m) p).symm y) := by
  set φ := chartAt (Eu m) p with hφ
  have hts : MeasurableSet φ.target := φ.open_target.measurableSet
  have hss : MeasurableSet φ.source := φ.open_source.measurableSet
  have hw : AEMeasurable (fun y => ENNReal.ofReal (volDensity h p y)) (volume.restrict φ.target) :=
    ((contDiffOn_volDensity hh p).continuousOn.aemeasurable hts).ennreal_ofReal
  have hsy : AEMeasurable φ.symm
      ((volume.restrict φ.target).withDensity fun y => ENNReal.ofReal (volDensity h p y)) :=
    (φ.continuousOn_symm.aemeasurable hts).mono_ac (withDensity_absolutelyContinuous _ _)
  have h1 : (areaMeasure h S id).restrict φ.source = Measure.map φ.symm
      ((volume.restrict φ.target).withDensity fun y => ENNReal.ofReal (volDensity h p y)) := by
    ext A hA
    rw [Measure.restrict_apply hA, areaMeasure_chart h p (hA.inter hss) inter_subset_right,
      Measure.map_apply_of_aemeasurable hsy hA]
    have h2 : φ '' (A ∩ φ.source) = φ.target ∩ φ.symm ⁻¹' A := by
      ext y
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨φ.map_source hx2, by simpa [φ.left_inv hx2] using hx1⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨φ.symm y, ⟨hy2, φ.map_target hy1⟩, φ.right_inv hy1⟩
    rw [h2, withDensity_apply', Measure.restrict_restrict' hts, inter_comm]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ.source) h0, h1,
    integral_map hsy hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hw (Eventually.of_forall fun y =>
      ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hts fun y hy => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (volDensity_pos hh p hy).le]

end Charts

end DistinctAreas
