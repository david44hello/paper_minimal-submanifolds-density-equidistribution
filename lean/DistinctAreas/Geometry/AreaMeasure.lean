/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Tensor.Objects

/-!
# The area measure of an immersion

Existence and uniqueness of the area measure, and its density with respect to a metric on the
source.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {m n : ℕ} {M : ClosedManifold n}

/-- The Gram matrix transforms by congruence under linear combinations of its vectors. -/
private theorem gram_sum_smul (g : SymTensor n M) (x : M)
    (v : Fin m → TangentSpace (𝓡 n) x) (B : Matrix (Fin m) (Fin m) ℝ) :
    gram g x (fun i => ∑ j, B j i • v j) =
      B.transpose * gram g x v * B := by
  classical
  ext i j
  simp only [gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- The determinant transformation does not require positive definiteness. -/
private theorem det_gram_sum_smul (g : SymTensor n M) (x : M)
    (v : Fin m → TangentSpace (𝓡 n) x) (B : Matrix (Fin m) (Fin m) ℝ) :
    (gram g x (fun i => ∑ j, B j i • v j)).det =
      B.det ^ 2 * (gram g x v).det := by
  rw [gram_sum_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- The corresponding square-root identity is valid even for indefinite tensors. -/
private theorem sqrt_det_gram_sum_smul (g : SymTensor n M) (x : M)
    (v : Fin m → TangentSpace (𝓡 n) x) (B : Matrix (Fin m) (Fin m) ℝ) :
    Real.sqrt ((gram g x (fun i => ∑ j, B j i • v j)).det) =
      |B.det| * Real.sqrt ((gram g x v).det) := by
  rw [det_gram_sum_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The square-root ratio identity needed for a positive reference metric.
The numerator is allowed to be negative. -/
private theorem sqrt_sq_mul_ratio (a b d : ℝ) (hb : 0 < b) :
    Real.sqrt (d ^ 2 * a) =
      Real.sqrt (a / b) * Real.sqrt (d ^ 2 * b) := by
  have hcancel : Real.sqrt (a / b) * Real.sqrt b = Real.sqrt a := by
    calc
      Real.sqrt (a / b) * Real.sqrt b =
          Real.sqrt b * Real.sqrt (a / b) := mul_comm _ _
      _ = Real.sqrt (b * (a / b)) := (Real.sqrt_mul hb.le (a / b)).symm
      _ = Real.sqrt a := by
        rw [mul_comm b, div_mul_cancel₀ _ hb.ne']
  simp only [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq_eq_abs]
  calc
    |d| * Real.sqrt a =
        |d| * (Real.sqrt (a / b) * Real.sqrt b) := by rw [hcancel]
    _ = Real.sqrt (a / b) * (|d| * Real.sqrt b) := by ring

/-- A linear map is given by its matrix for the standard basis. -/
private theorem exists_matrix (T : Eu m →L[ℝ] Eu m) : ∃ B : Matrix (Fin m) (Fin m) ℝ,
    B.det = T.det ∧ ∀ i, T (EuclideanSpace.single i (1 : ℝ)) =
      ∑ j, B j i • (EuclideanSpace.single j (1 : ℝ) : Eu m) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hb (i : Fin m) : b i = EuclideanSpace.single i (1 : ℝ) := by
    change EuclideanSpace.basisFun (Fin m) ℝ i = _
    simp only [EuclideanSpace.basisFun_apply]
  refine ⟨LinearMap.toMatrix b b T.toLinearMap, ?_, fun i => ?_⟩
  · simp only [LinearMap.det_toMatrix, ContinuousLinearMap.det]
  · have hrepr := b.sum_repr (T.toLinearMap (b i))
    simp only [hb] at hrepr
    exact hrepr.symm

/-- The square root of the Gram determinant of the images of the standard basis under `A ∘ T`. -/
private theorem sqrt_det_gram_comp (g : SymTensor n M) (x : M)
    (A : Eu m →L[ℝ] TangentSpace (𝓡 n) x) (T : Eu m →L[ℝ] Eu m) :
    √(gram g x fun i : Fin m => A (T (EuclideanSpace.single i (1 : ℝ)))).det =
      |T.det| * √(gram g x fun i : Fin m => A (EuclideanSpace.single i (1 : ℝ))).det := by
  obtain ⟨B, hdet, hB⟩ := exists_matrix T
  rw [← hdet, ← sqrt_det_gram_sum_smul]
  simp only [hB, map_sum, map_smul]

/-- Between Euclidean spaces the derivative of manifolds is the usual derivative. -/
theorem mfderiv_eu {a b : ℕ} {F : Eu a → Eu b} {y : Eu a} (hF : DifferentiableAt ℝ F y) :
    (mfderiv (𝓡 a) (𝓡 b) F y : Eu a →L[ℝ] Eu b) = fderiv ℝ F y :=
  hF.hasFDerivAt.hasMFDerivAt.mfderiv

/-- Under a map `σ` of the parameter domain the area density is multiplied by `|det dσ|`. -/
theorem areaDensity_comp (g : SymTensor n M) {F : Eu m → M} {σ : Eu m → Eu m} {y : Eu m}
    (hF : MDifferentiableAt (𝓡 m) (𝓡 n) F (σ y)) (hσ : DifferentiableAt ℝ σ y) :
    areaDensity g (F ∘ σ) y = |(fderiv ℝ σ y).det| * areaDensity g F (σ y) := by
  unfold areaDensity
  rw [mfderiv_comp y hF hσ.mdifferentiableAt, ← mfderiv_eu hσ]
  exact sqrt_det_gram_comp g (F (σ y)) (mfderiv (𝓡 m) (𝓡 n) F (σ y)) (mfderiv (𝓡 m) (𝓡 m) σ y)

/-- The area density depends only on the germ of the map. -/
private theorem areaDensity_congr_of_eventuallyEq (g : SymTensor n M)
    {F G : Eu m → M} {y : Eu m} (h : F =ᶠ[𝓝 y] G) :
    areaDensity g F y = areaDensity g G y := by
  have hval : F y = G y := h.eq_of_nhds
  have hderiv :
      mfderiv (𝓡 m) (𝓡 n) F y = mfderiv (𝓡 m) (𝓡 n) G y := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : Eu m →L[ℝ] Eu n => L v)
      (h.mfderiv_eq (I := 𝓡 m) (I' := 𝓡 n))
  unfold areaDensity
  rw [hderiv, hval]

/-- A measurable subset of a chart source has measurable coordinate image. -/
theorem measurableSet_chart_image (S : ClosedManifold m) (p : S)
    (A : Set S) (hA : MeasurableSet A)
    (hsub : A ⊆ (chartAt (Eu m) p).source) :
    MeasurableSet (chartAt (Eu m) p '' A) := by
  let e := chartAt (Eu m) p
  let F : e.source → Eu m := e.source.domRestrict e
  have hF : MeasurableEmbedding F :=
    e.isOpenEmbedding_restrict.measurableEmbedding
  have hpre : MeasurableSet (((↑) : e.source → S) ⁻¹' A) :=
    measurable_subtype_coe hA
  have himage :
      F '' (((↑) : e.source → S) ⁻¹' A) = e '' A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
  change MeasurableSet (e '' A)
  rw [← himage]
  exact hF.measurableSet_image' hpre

/-- The change of variables formula for the area of a map in two parametrizations. -/
theorem lintegral_areaDensity_image (g : SymTensor n M) {F G : Eu m → M} {σ : Eu m → Eu m}
    {E : Set (Eu m)} (hE : MeasurableSet E) (hinj : InjOn σ E)
    (hσ : ∀ y ∈ E, DifferentiableAt ℝ σ y)
    (hF : ∀ y ∈ E, MDifferentiableAt (𝓡 m) (𝓡 n) F (σ y))
    (hG : ∀ y ∈ E, G =ᶠ[𝓝 y] F ∘ σ) :
    ∫⁻ y in E, ENNReal.ofReal (areaDensity g G y) =
      ∫⁻ z in σ '' E, ENNReal.ofReal (areaDensity g F z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hE
    (fun y hy => (hσ y hy).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hE fun y hy => ?_
  rw [areaDensity_congr_of_eventuallyEq g (hG y hy), areaDensity_comp g (hF y hy) (hσ y hy),
    ENNReal.ofReal_mul (abs_nonneg _)]

/-- An inverse chart is smooth on the target of the chart. -/
theorem contMDiffAt_chart_symm (S : ClosedManifold m) (p : S) {y : Eu m}
    (hy : y ∈ (chartAt (Eu m) p).target) :
    ContMDiffAt (𝓡 m) (𝓡 m) ∞ (chartAt (Eu m) p).symm y :=
  contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy

/-- The area of a set in a chart of `S` and in a chart of `T` is the same for a map that is
transported by a diffeomorphism `ψ : S → T`. -/
theorem lintegral_areaDensity_diffeo (g : SymTensor n M) {S T : ClosedManifold m} {f : T → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (ψ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T) (p : S) (q : T) {A : Set T}
    (hA : MeasurableSet A) (hAq : A ⊆ (chartAt (Eu m) q).source)
    (hAp : ψ ⁻¹' A ⊆ (chartAt (Eu m) p).source) :
    ∫⁻ y in chartAt (Eu m) p '' (ψ ⁻¹' A),
        ENNReal.ofReal (areaDensity g ((f ∘ ψ) ∘ (chartAt (Eu m) p).symm) y) =
      ∫⁻ z in chartAt (Eu m) q '' A,
        ENNReal.ofReal (areaDensity g (f ∘ (chartAt (Eu m) q).symm) z) := by
  set φ := chartAt (Eu m) p with hφ
  set χ := chartAt (Eu m) q with hχ
  let σ : Eu m → Eu m := χ ∘ ψ ∘ φ.symm
  have hσφ : ∀ x ∈ ψ ⁻¹' A, σ (φ x) = χ (ψ x) := fun x hx => by
    simp only [σ, Function.comp_apply, φ.left_inv (hAp hx)]
  have himage : σ '' (φ '' (ψ ⁻¹' A)) = χ '' A := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨ψ x, hx, (hσφ x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : ψ.symm x ∈ ψ ⁻¹' A := by simpa using hx
      exact ⟨_, ⟨ψ.symm x, hx', rfl⟩, by rw [hσφ _ hx', ψ.apply_symm_apply]⟩
  have hinj : InjOn σ (φ '' (ψ ⁻¹' A)) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hσφ a ha, hσφ b hb] at hab
    rw [ψ.injective (χ.injOn (hAq ha) (hAq hb) hab)]
  have hψ : ContMDiff (𝓡 m) (𝓡 m) ∞ ψ := ψ.contMDiff
  have hsymm : ∀ y ∈ φ '' (ψ ⁻¹' A), y ∈ φ.target ∧ ψ (φ.symm y) ∈ χ.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨φ.map_source (hAp hx), by rw [φ.left_inv (hAp hx)]; exact hAq hx⟩
  rw [← himage]
  refine lintegral_areaDensity_image g
    (measurableSet_chart_image S p _ (hψ.continuous.measurable hA) hAp) hinj ?_ ?_ ?_
  · intro y hy
    obtain ⟨h1, h2⟩ := hsymm y hy
    have h3 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ σ y :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) h2).comp y
        (hψ.contMDiffAt.comp y (contMDiffAt_chart_symm S p h1))
    exact (h3.mdifferentiableAt (by simp)).differentiableAt
  · intro y hy
    exact (hf.contMDiffAt.comp (σ y) (contMDiffAt_chart_symm T q
      (χ.map_source (hsymm y hy).2))).mdifferentiableAt (by simp)
  · intro y hy
    obtain ⟨h1, h2⟩ := hsymm y hy
    have h3 : ContinuousAt (ψ ∘ φ.symm) y :=
      hψ.continuous.continuousAt.comp (contMDiffAt_chart_symm S p h1).continuousAt
    filter_upwards [h3.preimage_mem_nhds (χ.open_source.mem_nhds h2)] with z hz
    have hz' : ψ (φ.symm z) ∈ χ.source := hz
    simp only [σ, Function.comp_apply, χ.left_inv hz']

/-- The chart integrals agree on measurable subsets of an overlap. -/
private theorem chart_area_integral_eq (g : SymTensor n M) (S : ClosedManifold m)
    {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (p q : S) (A : Set S) (hA : MeasurableSet A)
    (hAp : A ⊆ (chartAt (Eu m) p).source)
    (hAq : A ⊆ (chartAt (Eu m) q).source) :
    (∫⁻ y in chartAt (Eu m) p '' A,
      ENNReal.ofReal (areaDensity g (f ∘ (chartAt (Eu m) p).symm) y)) =
    ∫⁻ y in chartAt (Eu m) q '' A,
      ENNReal.ofReal (areaDensity g (f ∘ (chartAt (Eu m) q).symm) y) :=
  lintegral_areaDensity_diffeo g hf (Diffeomorph.refl (𝓡 m) S ∞) p q hA hAq hAp

/-- Two measures are equal if every point has a Borel neighbourhood such that they agree on its
Borel subsets. -/
theorem measure_ext_of_local (S : ClosedManifold m) {μ ν : Measure S} (U : S → Set S)
    (hU : ∀ p, U p ∈ 𝓝 p) (hm : ∀ p, MeasurableSet (U p))
    (h : ∀ (p : S) (A : Set S), MeasurableSet A → A ⊆ U p → μ A = ν A) : μ = ν := by
  obtain ⟨t, ht, hcover⟩ := countable_cover_nhds hU
  refine (Measure.ext_iff_of_biUnion_eq_univ ht hcover).2 fun p _ => ?_
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  exact h p _ (hA.inter (hm p)) inter_subset_right

/-- The chart formulas determine an area measure uniquely, without a smoothness assumption. -/
theorem isAreaMeasure_unique (g : SymTensor n M) (S : ClosedManifold m)
    {f : S → M} {μ ν : Measure S}
    (hμ : IsAreaMeasure g S f μ) (hν : IsAreaMeasure g S f ν) : μ = ν :=
  measure_ext_of_local S (fun p => (chartAt (Eu m) p).source)
    (fun p => (chartAt (Eu m) p).open_source.mem_nhds (mem_chart_source _ p))
    (fun p => (chartAt (Eu m) p).open_source.measurableSet)
    fun p A hA hAp => (hμ p A hA hAp).trans (hν p A hA hAp).symm

/-- Compatible local chart measures can be glued using a finite chart cover. -/
private theorem glue_chart_measures (S : ClosedManifold m) (ρ : S → Measure S)
    (hρ : ∀ (p q : S) (A : Set S), MeasurableSet A →
      A ⊆ (chartAt (Eu m) p).source →
      A ⊆ (chartAt (Eu m) q).source → ρ p A = ρ q A) :
    ∃ μ : Measure S, ∀ (p : S) (A : Set S), MeasurableSet A →
      A ⊆ (chartAt (Eu m) p).source → μ A = ρ p A := by
  classical
  have hfinite :
      ∀ t : Finset S, ∃ μ : Measure S,
        ∀ (q : S) (A : Set S), MeasurableSet A →
          A ⊆ (chartAt (Eu m) q).source →
          A ⊆ ⋃ p ∈ t, (chartAt (Eu m) p).source → μ A = ρ q A := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        refine ⟨0, ?_⟩
        intro q A hA hAq hsub
        have hAempty : A ⊆ (∅ : Set S) := by
          simpa using hsub
        have hAeq : A = ∅ :=
          Set.Subset.antisymm hAempty (Set.empty_subset A)
        simp [hAeq]
    | @insert p t hp ih =>
        obtain ⟨μ, hμ⟩ := ih
        let U : Set S := (chartAt (Eu m) p).source
        have hU : MeasurableSet U :=
          (chartAt (Eu m) p).open_source.measurableSet
        refine ⟨(ρ p).restrict U + μ.restrict Uᶜ, ?_⟩
        intro q A hA hAq hsub
        have hrest : A \ U ⊆ ⋃ r ∈ t, (chartAt (Eu m) r).source := by
          intro x hx
          rcases mem_iUnion.mp (hsub hx.1) with ⟨r, hr⟩
          rcases mem_iUnion.mp hr with ⟨hrt, hxr⟩
          rcases Finset.mem_insert.mp hrt with hrp | hrt
          · subst r
            exact (hx.2 hxr).elim
          · exact mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨hrt, hxr⟩⟩
        have hfirst : ρ p (A ∩ U) = ρ q (A ∩ U) :=
          hρ p q (A ∩ U) (hA.inter hU) inter_subset_right
            (fun x hx => hAq hx.1)
        have hsecond : μ (A \ U) = ρ q (A \ U) :=
          hμ q (A \ U) (hA.diff hU) (fun x hx => hAq hx.1) hrest
        have hsplit : A = (A ∩ U) ∪ (A \ U) := by
          ext x
          simp
        have hdis : Disjoint (A ∩ U) (A \ U) := by
          apply Set.disjoint_left.mpr
          intro x hx hx'
          exact hx'.2 hx.2
        calc
          ((ρ p).restrict U + μ.restrict Uᶜ) A =
              ρ p (A ∩ U) + μ (A \ U) := by
            simp only [Measure.add_apply, Measure.restrict_apply hA, Set.sdiff_eq]
          _ = ρ q (A ∩ U) + ρ q (A \ U) := by rw [hfirst, hsecond]
          _ = ρ q ((A ∩ U) ∪ (A \ U)) :=
            (measure_union hdis (hA.diff hU)).symm
          _ = ρ q A := congrArg (ρ q) hsplit.symm
  have hcover : (univ : Set S) ⊆ ⋃ p : S, (chartAt (Eu m) p).source := by
    intro x hx
    exact mem_iUnion.mpr ⟨x, mem_chart_source (Eu m) x⟩
  obtain ⟨t, ht⟩ :=
    (isCompact_univ : IsCompact (univ : Set S)).elim_finite_subcover
      (fun p : S => (chartAt (Eu m) p).source)
      (fun p => (chartAt (Eu m) p).open_source)
      hcover
  obtain ⟨μ, hμ⟩ := hfinite t
  refine ⟨μ, ?_⟩
  intro p A hA hsub
  exact hμ p A hA hsub (fun x hx => ht (mem_univ x))

/-- A single chart defines a measure, without any compatibility or smoothness assumption. -/
private theorem exists_chart_area_measure (g : SymTensor n M) (S : ClosedManifold m)
    {f : S → M} (p : S) :
    ∃ μ : Measure S, ∀ A : Set S, MeasurableSet A →
      A ⊆ (chartAt (Eu m) p).source →
      μ A = ∫⁻ y in chartAt (Eu m) p '' A,
        ENNReal.ofReal (areaDensity g (f ∘ (chartAt (Eu m) p).symm) y) := by
  let e := chartAt (Eu m) p
  let F : e.source → Eu m := e.source.domRestrict e
  have hF : MeasurableEmbedding F :=
    e.isOpenEmbedding_restrict.measurableEmbedding
  let ν : Measure (Eu m) :=
    volume.withDensity fun y => ENNReal.ofReal (areaDensity g (f ∘ e.symm) y)
  refine ⟨(ν.comap F).map ((↑) : e.source → S), ?_⟩
  intro A hA hsub
  have hpre : MeasurableSet (((↑) : e.source → S) ⁻¹' A) :=
    measurable_subtype_coe hA
  have himage :
      F '' (((↑) : e.source → S) ⁻¹' A) = e '' A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
  have hEA : MeasurableSet (e '' A) :=
    measurableSet_chart_image S p A hA hsub
  calc
    ((ν.comap F).map ((↑) : e.source → S)) A =
        ν (F '' (((↑) : e.source → S) ⁻¹' A)) := by
      rw [Measure.map_apply measurable_subtype_coe hA, hF.comap_apply]
    _ = ν (e '' A) := congrArg ν himage
    _ = _ := by
      change
        (volume.withDensity fun y =>
          ENNReal.ofReal (areaDensity g (f ∘ e.symm) y)) (e '' A) = _
      exact withDensity_apply _ hEA

/-- Local chart measures and their change-of-charts compatibility. -/
private theorem exists_compatible_chart_measures (g : SymTensor n M) (S : ClosedManifold m)
    {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) :
    ∃ ρ : S → Measure S,
      (∀ (p : S) (A : Set S), MeasurableSet A →
        A ⊆ (chartAt (Eu m) p).source →
        ρ p A = ∫⁻ y in chartAt (Eu m) p '' A,
          ENNReal.ofReal (areaDensity g (f ∘ (chartAt (Eu m) p).symm) y)) ∧
      (∀ (p q : S) (A : Set S), MeasurableSet A →
        A ⊆ (chartAt (Eu m) p).source →
        A ⊆ (chartAt (Eu m) q).source → ρ p A = ρ q A) := by
  classical
  choose ρ hρ using
    (fun p : S => exists_chart_area_measure g S (f := f) p)
  refine ⟨ρ, hρ, ?_⟩
  intro p q A hA hAp hAq
  calc
    ρ p A = ∫⁻ y in chartAt (Eu m) p '' A,
        ENNReal.ofReal (areaDensity g (f ∘ (chartAt (Eu m) p).symm) y) :=
      hρ p A hA hAp
    _ = ∫⁻ y in chartAt (Eu m) q '' A,
        ENNReal.ofReal (areaDensity g (f ∘ (chartAt (Eu m) q).symm) y) :=
      chart_area_integral_eq g S hf p q A hA hAp hAq
    _ = ρ q A := (hρ q A hA hAq).symm

/-- Existence follows by gluing the compatible chart measures. -/
private theorem exists_isAreaMeasure (g : SymTensor n M) (S : ClosedManifold m)
    {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) :
    ∃ μ : Measure S, IsAreaMeasure g S f μ := by
  obtain ⟨ρ, hformula, hcompatible⟩ := exists_compatible_chart_measures g S hf
  obtain ⟨μ, hμ⟩ := glue_chart_measures S ρ hcompatible
  refine ⟨μ, ?_⟩
  intro p A hA hsub
  exact (hμ p A hA hsub).trans (hformula p A hA hsub)

/-- There is exactly one area measure for a smooth map. -/
theorem existsUnique_isAreaMeasure (g : SymTensor n M) (S : ClosedManifold m) {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) : ∃! μ : Measure S, IsAreaMeasure g S f μ := by
  obtain ⟨μ, hμ⟩ := exists_isAreaMeasure g S hf
  refine ⟨μ, hμ, ?_⟩
  intro ν hν
  exact isAreaMeasure_unique g S hν hμ

/-- For a smooth map the measure `areaMeasure` has the area density of the map in every chart. -/
theorem isAreaMeasure_areaMeasure (g : SymTensor n M) (S : ClosedManifold m) {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) : IsAreaMeasure g S f (areaMeasure g S f) := by
  classical
  have hμ : ∃ μ : Measure S, IsAreaMeasure g S f μ :=
    (existsUnique_isAreaMeasure g S hf).exists
  unfold areaMeasure
  rw [dite_eq_left hμ]
  exact hμ.choose_spec

/-- A measure on a compact space is finite if each point has an open set of finite measure. -/
private theorem measure_univ_ne_top_of_local_open (S : ClosedManifold m) (μ : Measure S)
    (hloc : ∀ p : S, ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ μ U ≠ ⊤) :
    μ univ ≠ ⊤ := by
  classical
  choose U hU using hloc
  have hcover : (univ : Set S) ⊆ ⋃ p : S, U p := by
    intro x hx
    exact mem_iUnion.mpr ⟨x, (hU x).2.1⟩
  obtain ⟨t, ht⟩ :=
    (isCompact_univ : IsCompact (univ : Set S)).elim_finite_subcover
      U (fun p => (hU p).1) hcover
  have hfinite : ∀ t : Finset S, μ (⋃ p ∈ t, U p) ≠ ⊤ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        simp
    | @insert p t hp ih =>
        have hset : (⋃ q ∈ insert p t, U q) = U p ∪ ⋃ q ∈ t, U q := by
          simp
        rw [hset]
        have hsum : μ (U p) + μ (⋃ q ∈ t, U q) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨(hU p).2.2, ih⟩
        exact ne_top_of_le_ne_top hsum (measure_union_le _ _)
  exact ne_top_of_le_ne_top (hfinite t) (measure_mono ht)

/-- The area density in terms of the coordinate expressions of the tensor and of the map in a chart
of the target. -/
theorem areaDensity_eq_coord (g : SymTensor n M) {F : Eu m → M} {y : Eu m} (q : M)
    (hF : ContMDiffAt (𝓡 m) (𝓡 n) ∞ F y) (hq : F y ∈ (chartAt (Eu n) q).source) :
    areaDensity g F y = √(Matrix.of fun i j : Fin m =>
      SymTensor.coord g q (chartAt (Eu n) q (F y))
        (fderiv ℝ (chartAt (Eu n) q ∘ F) y (EuclideanSpace.single i (1 : ℝ)))
        (fderiv ℝ (chartAt (Eu n) q ∘ F) y (EuclideanSpace.single j (1 : ℝ)))).det := by
  set φ := chartAt (Eu n) q with hφ
  have h1 : ContMDiffAt (𝓡 m) (𝓡 n) ∞ (φ ∘ F) y :=
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hq).comp y hF
  have h2 : F =ᶠ[𝓝 y] φ.symm ∘ (φ ∘ F) := by
    filter_upwards [hF.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hq)] with z hz
    exact (φ.left_inv hz).symm
  have h3 : ∀ v : Eu m, (mfderiv (𝓡 m) (𝓡 n) F y v : Eu n) =
      chartD q (φ (F y)) (fderiv ℝ (φ ∘ F) y v) := by
    intro v
    have h4 : (mfderiv (𝓡 m) (𝓡 n) F y v : Eu n) =
        mfderiv (𝓡 m) (𝓡 n) (φ.symm ∘ (φ ∘ F)) y v :=
      congrArg (fun L : Eu m →L[ℝ] Eu n => L v) (h2.mfderiv_eq (I := 𝓡 m) (I' := 𝓡 n))
    rw [h4, mfderiv_comp y ((contMDiffAt_chart_symm M q (φ.map_source hq)).mdifferentiableAt
      (by simp)) (h1.mdifferentiableAt (by simp))]
    exact congrArg (fun L : Eu m →L[ℝ] Eu n => chartD q (φ (F y)) (L v))
      (mfderiv_eu (h1.mdifferentiableAt (by simp)).differentiableAt)
  have h5 : form g (φ.symm (φ (F y))) = form g (F y) := by rw [φ.left_inv hq]
  unfold areaDensity
  congr 2
  ext i j
  rw [Matrix.of_apply, coord_eq, pull_apply, ← hφ, h5, ← h3, ← h3]
  rfl

/-- The area density of a smooth map is continuous. -/
theorem continuousAt_areaDensity (g : SymTensor n M) {F : Eu m → M} {y : Eu m}
    (hF : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 m) (𝓡 n) ∞ F z) : ContinuousAt (areaDensity g F) y := by
  set φ := chartAt (Eu n) (F y) with hφ
  have hy : F y ∈ φ.source := mem_chart_source _ _
  have hFy : ContMDiffAt (𝓡 m) (𝓡 n) ∞ F y := hF.self_of_nhds
  have h1 : ContDiffAt ℝ ∞ (φ ∘ F) y := ContMDiffAt.contDiffAt
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F y)) hy).comp y hFy)
  have h2 : ContinuousAt (fun z => SymTensor.coord g (F y) (φ (F z))) y :=
    ContinuousAt.comp (f := φ ∘ F) (g := SymTensor.coord g (F y))
      ((isRep_symTensor.smooth g (F y)).continuousOn.continuousAt
        (φ.open_target.mem_nhds (φ.map_source hy))) h1.continuousAt
  have h3 : ContinuousAt (fderiv ℝ (φ ∘ F)) y :=
    (h1.fderiv_right (m := 0) (by simp)).continuousAt
  have h4 : ContinuousAt (fun z => √(Matrix.of fun i j : Fin m =>
      SymTensor.coord g (F y) (φ (F z))
        (fderiv ℝ (φ ∘ F) z (EuclideanSpace.single i (1 : ℝ)))
        (fderiv ℝ (φ ∘ F) z (EuclideanSpace.single j (1 : ℝ)))).det) y := by
    refine Real.continuous_sqrt.continuousAt.comp
      ((continuous_id.matrix_det (n := Fin m) (R := ℝ)).continuousAt.comp ?_)
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    exact (h2.clm_apply (h3.clm_apply continuousAt_const)).clm_apply
      (h3.clm_apply continuousAt_const)
  refine h4.congr ?_
  filter_upwards [hF, hFy.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hy)] with z hz hz'
  exact (areaDensity_eq_coord g (F y) hz hz').symm

/-- The area density of a smooth map of `S` in a chart is continuous on the target of the chart. -/
theorem continuousOn_areaDensity_chart (g : SymTensor n M) (S : ClosedManifold m)
    {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (p : S) :
    ContinuousOn (areaDensity g (f ∘ (chartAt (Eu m) p).symm)) (chartAt (Eu m) p).target := by
  intro y hy
  refine (continuousAt_areaDensity g ?_).continuousWithinAt
  filter_upwards [(chartAt (Eu m) p).open_target.mem_nhds hy] with z hz
  exact hf.contMDiffAt.comp z (contMDiffAt_chart_symm S p hz)

/-- Every point has a neighbourhood in its chart with finite area. -/
private theorem exists_finite_chart_neighborhood (g : SymTensor n M) (S : ClosedManifold m)
    {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (p : S) :
    ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ U ⊆ (chartAt (Eu m) p).source ∧
      (∫⁻ y in chartAt (Eu m) p '' U,
        ENNReal.ofReal (areaDensity g (f ∘ (chartAt (Eu m) p).symm) y)) ≠ ⊤ := by
  set φ := chartAt (Eu m) p with hφ
  set D := areaDensity g (f ∘ φ.symm) with hD
  have hy : φ p ∈ φ.target := mem_chart_target _ p
  have hcont : ContinuousAt D (φ p) :=
    (continuousOn_areaDensity_chart g S hf p).continuousAt (φ.open_target.mem_nhds hy)
  have h1 : ∀ᶠ y in 𝓝 (φ p), D y < D (φ p) + 1 := hcont.eventually_lt_const (lt_add_one _)
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 (h1.and (Metric.ball_mem_nhds (φ p) one_pos))
  refine ⟨φ.source ∩ φ ⁻¹' V, φ.isOpen_inter_preimage hVo, ⟨mem_chart_source _ p, hpV⟩,
    inter_subset_left, ne_top_of_le_ne_top (b := ENNReal.ofReal (D (φ p) + 1) *
      volume (Metric.ball (φ p) 1)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        measure_ball_lt_top.ne) ?_⟩
  have h2 : φ '' (φ.source ∩ φ ⁻¹' V) ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  calc ∫⁻ y in φ '' (φ.source ∩ φ ⁻¹' V), ENNReal.ofReal (D y)
      ≤ ∫⁻ y in V, ENNReal.ofReal (D y) := lintegral_mono_set h2
    _ ≤ ∫⁻ _ in V, ENNReal.ofReal (D (φ p) + 1) :=
      setLIntegral_mono' hVo.measurableSet fun y hy => ENNReal.ofReal_le_ofReal (hV y hy).1.le
    _ = ENNReal.ofReal (D (φ p) + 1) * volume V := setLIntegral_const _ _
    _ ≤ _ := by gcongr; exact fun y hy => (hV y hy).2

/-- The area of a smooth map of a closed manifold is finite. -/
theorem areaMeasure_univ_ne_top (g : SymTensor n M) (S : ClosedManifold m) {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) : areaMeasure g S f univ ≠ ⊤ := by
  refine measure_univ_ne_top_of_local_open S (areaMeasure g S f) ?_
  intro p
  obtain ⟨U, hUopen, hpU, hUsub, hUfinite⟩ :=
    exists_finite_chart_neighborhood g S hf p
  refine ⟨U, hUopen, hpU, ?_⟩
  rw [(isAreaMeasure_areaMeasure g S hf) p U hUopen.measurableSet hUsub]
  exact hUfinite

/-- An inverse chart is measurable on the image of the chart. -/
theorem aemeasurable_chart_symm (S : ClosedManifold m) (p : S) {A : Set S}
    (hAp : A ⊆ (chartAt (Eu m) p).source) (hE : MeasurableSet (chartAt (Eu m) p '' A)) :
    AEMeasurable (chartAt (Eu m) p).symm (volume.restrict (chartAt (Eu m) p '' A)) := by
  refine ((chartAt (Eu m) p).continuousOn_symm.mono ?_).aemeasurable hE
  rintro _ ⟨x, hx, rfl⟩
  exact (chartAt (Eu m) p).map_source (hAp hx)

/-- The density of the area of `f` for the metric `g` with respect to the metric `h` on `S`. -/
noncomputable def relativeDensity (g : SymTensor n M) {S : ClosedManifold m} (h : SymTensor m S)
    (f : S → M) (x : S) : ℝ :=
  √((gram g (f x) fun i : Fin m =>
      mfderiv (𝓡 m) (𝓡 n) f x (EuclideanSpace.single i (1 : ℝ) : Eu m)).det /
    (gram h x fun i : Fin m => (EuclideanSpace.single i (1 : ℝ) : Eu m)).det)

/-- The area measure on a Borel set in a chart is the image of the measure with the area density
under the inverse chart. -/
theorem IsAreaMeasure.restrict_eq_map {g : SymTensor n M} {S : ClosedManifold m} {f : S → M}
    {μ : Measure S} (hμ : IsAreaMeasure g S f μ) (p : S) {A : Set S} (hA : MeasurableSet A)
    (hAp : A ⊆ (chartAt (Eu m) p).source) :
    μ.restrict A = ((volume.restrict (chartAt (Eu m) p '' A)).withDensity fun y =>
      ENNReal.ofReal (areaDensity g (f ∘ (chartAt (Eu m) p).symm) y)).map
        (chartAt (Eu m) p).symm := by
  have hE := measurableSet_chart_image S p A hA hAp
  have hm := aemeasurable_chart_symm S p hAp hE
  ext B hB
  rw [Measure.map_apply_of_aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hB,
    withDensity_apply', Measure.restrict_restrict' hE, Measure.restrict_apply hB,
    hμ p _ (hB.inter hA) (inter_subset_right.trans hAp)]
  congr 2
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, x, hx.2, rfl⟩
    rw [mem_preimage, (chartAt (Eu m) p).left_inv (hAp hx.2)]
    exact hx.1
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, (chartAt (Eu m) p).left_inv (hAp hx)] at hy
    exact ⟨x, ⟨hy, hx⟩, rfl⟩

/-- The Gram determinant of linearly independent vectors for a metric is positive. -/
theorem det_gram_pos {h : SymTensor n M} (hh : h ∈ Met n M) (x : M)
    {v : Fin m → TangentSpace (𝓡 n) x} (hv : LinearIndependent ℝ v) : 0 < (gram h x v).det := by
  refine Matrix.PosDef.det_pos (Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc => ?_)
  · ext i j
    simp only [Matrix.conjTranspose_apply, gram, Matrix.of_apply, star_trivial]
    exact h.2 x _ _
  · have h1 : ∑ i, c i • v i ≠ 0 := fun h0 =>
      hc (funext fun i => Fintype.linearIndependent_iff.1 hv c h0 i)
    have h2 := hh x _ h1
    have h3 : star c ⬝ᵥ (gram h x v).mulVec c = h.1 x (∑ i, c i • v i) (∑ i, c i • v i) := by
      simp only [dotProduct, Matrix.mulVec, gram, Matrix.of_apply, map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul, Finset.mul_sum, Pi.star_apply, star_trivial]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h3]
    exact h2

/-- The standard basis of `ℝ^m` is linearly independent. -/
private theorem linearIndependent_single :
    LinearIndependent ℝ fun i : Fin m => (EuclideanSpace.single i (1 : ℝ) : Eu m) := by
  have h1 := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.linearIndependent
  have h2 : (fun i : Fin m => (EuclideanSpace.single i (1 : ℝ) : Eu m)) =
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis := by
    funext i
    simp
  rwa [h2]

/-- The area density of an immersion for a metric is positive. -/
theorem areaDensity_pos {h : SymTensor n M} (hh : h ∈ Met n M) {F : Eu m → M} {y : Eu m}
    (hF : Function.Injective (mfderiv (𝓡 m) (𝓡 n) F y)) : 0 < areaDensity h F y :=
  Real.sqrt_pos.2 (det_gram_pos hh (F y) (linearIndependent_single.map'
    (mfderiv (𝓡 m) (𝓡 n) F y).toLinearMap (LinearMap.ker_eq_bot.2 hF)))

/-- The area density of a composition is the product of the relative density and of the area density
of the inner map. -/
private theorem areaDensity_eq_relativeDensity_mul (g : SymTensor n M) {S : ClosedManifold m}
    {h : SymTensor m S} (hh : h ∈ Met m S) {f : S → M} {F : Eu m → S} {y : Eu m}
    (hf : MDifferentiableAt (𝓡 m) (𝓡 n) f (F y)) (hF : MDifferentiableAt (𝓡 m) (𝓡 m) F y) :
    areaDensity g (f ∘ F) y = relativeDensity g h f (F y) * areaDensity h F y := by
  have h1 : areaDensity g (f ∘ F) y = |(mfderiv (𝓡 m) (𝓡 m) F y : Eu m →L[ℝ] Eu m).det| *
      √(gram g (f (F y)) fun i : Fin m =>
        mfderiv (𝓡 m) (𝓡 n) f (F y) (EuclideanSpace.single i (1 : ℝ) : Eu m)).det := by
    unfold areaDensity
    rw [mfderiv_comp y hf hF]
    exact sqrt_det_gram_comp g (f (F y)) (mfderiv (𝓡 m) (𝓡 n) f (F y)) (mfderiv (𝓡 m) (𝓡 m) F y)
  have h2 : areaDensity h F y = |(mfderiv (𝓡 m) (𝓡 m) F y : Eu m →L[ℝ] Eu m).det| *
      √(gram h (F y) fun i : Fin m => (EuclideanSpace.single i (1 : ℝ) : Eu m)).det :=
    sqrt_det_gram_comp h (F y) (ContinuousLinearMap.id ℝ (Eu m)) (mfderiv (𝓡 m) (𝓡 m) F y)
  have h3 := sqrt_sq_mul_ratio
    (gram g (f (F y)) fun i : Fin m =>
      mfderiv (𝓡 m) (𝓡 n) f (F y) (EuclideanSpace.single i (1 : ℝ) : Eu m)).det _
    (mfderiv (𝓡 m) (𝓡 m) F y : Eu m →L[ℝ] Eu m).det
    (det_gram_pos hh (F y) linearIndependent_single)
  simp only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at h3
  rw [h1, h2]
  exact h3

/-- The derivative of an inverse chart is bijective. -/
theorem bijective_mfderiv_chart_symm (S : ClosedManifold m) (p : S) {y : Eu m}
    (hy : y ∈ (chartAt (Eu m) p).target) :
    Function.Bijective (mfderiv (𝓡 m) (𝓡 m) (chartAt (Eu m) p).symm y) :=
  (mdifferentiable_chart (I := 𝓡 m) p).symm.mfderiv_bijective hy

/-- The relative density in a chart. -/
private theorem relativeDensity_chart (g : SymTensor n M) {S : ClosedManifold m} {h : SymTensor m S}
    (hh : h ∈ Met m S) {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (p : S) {y : Eu m}
    (hy : y ∈ (chartAt (Eu m) p).target) :
    areaDensity g (f ∘ (chartAt (Eu m) p).symm) y =
      relativeDensity g h f ((chartAt (Eu m) p).symm y) *
        areaDensity h (id ∘ (chartAt (Eu m) p).symm) y :=
  areaDensity_eq_relativeDensity_mul g hh (hf.mdifferentiableAt (by simp))
    ((contMDiffAt_chart_symm S p hy).mdifferentiableAt (by simp))

/-- The relative density is continuous. -/
theorem continuous_relativeDensity (g : SymTensor n M) {S : ClosedManifold m} {h : SymTensor m S}
    (hh : h ∈ Met m S) {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) :
    Continuous (relativeDensity g h f) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  set φ := chartAt (Eu m) p with hφ
  have hp : p ∈ φ.source := mem_chart_source _ p
  have hpos : ∀ y ∈ φ.target, 0 < areaDensity h (id ∘ φ.symm) y := fun y hy =>
    areaDensity_pos hh (bijective_mfderiv_chart_symm S p hy).injective
  have h1 : ContinuousAt (fun y => areaDensity g (f ∘ φ.symm) y /
      areaDensity h (id ∘ φ.symm) y) (φ p) :=
    ((continuousOn_areaDensity_chart g S hf p).continuousAt
      (φ.open_target.mem_nhds (φ.map_source hp))).div
      ((continuousOn_areaDensity_chart h S contMDiff_id p).continuousAt
        (φ.open_target.mem_nhds (φ.map_source hp))) (hpos _ (φ.map_source hp)).ne'
  refine (ContinuousAt.comp (f := φ) h1 (φ.continuousAt hp)).congr ?_
  filter_upwards [φ.open_source.mem_nhds hp] with x hx
  have h2 := relativeDensity_chart g hh hf p (φ.map_source hx)
  rw [← hφ, φ.left_inv hx] at h2
  simp only [Function.comp_apply]
  rw [div_eq_iff (hpos _ (φ.map_source hx)).ne', ← h2]

/-- The area measure of `f` has the relative density with respect to the Riemannian measure of any
metric `h` on `S`. -/
theorem areaMeasure_eq_withDensity (g : SymTensor n M) {S : ClosedManifold m} {h : SymTensor m S}
    (hh : h ∈ Met m S) {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) :
    areaMeasure g S f =
      (areaMeasure h S id).withDensity fun x => ENNReal.ofReal (relativeDensity g h f x) := by
  refine isAreaMeasure_unique g S (isAreaMeasure_areaMeasure g S hf) fun p A hA hAp => ?_
  have hρ : Measurable fun x => ENNReal.ofReal (relativeDensity g h f x) :=
    (continuous_relativeDensity g hh hf).measurable.ennreal_ofReal
  have hE := measurableSet_chart_image S p A hA hAp
  have hm := aemeasurable_chart_symm S p hAp hE
  have hsub : chartAt (Eu m) p '' A ⊆ (chartAt (Eu m) p).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (chartAt (Eu m) p).map_source (hAp hx)
  have hD : AEMeasurable (fun y => ENNReal.ofReal
      (areaDensity h (id ∘ (chartAt (Eu m) p).symm) y))
      (volume.restrict (chartAt (Eu m) p '' A)) :=
    (((continuousOn_areaDensity_chart h S contMDiff_id p).mono hsub).aemeasurable hE).ennreal_ofReal
  rw [withDensity_apply _ hA,
    (isAreaMeasure_areaMeasure h S contMDiff_id).restrict_eq_map p hA hAp,
    lintegral_map' hρ.aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous _ _))]
  refine (lintegral_withDensity_eq_lintegral_mul₀ hD (hρ.comp_aemeasurable hm)).trans ?_
  refine setLIntegral_congr_fun hE fun y hy => ?_
  have h0 : 0 ≤ relativeDensity g h f ((chartAt (Eu m) p).symm y) := Real.sqrt_nonneg _
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [relativeDensity_chart g hh hf p (hsub hy), mul_comm, ENNReal.ofReal_mul h0]

end DistinctAreas
