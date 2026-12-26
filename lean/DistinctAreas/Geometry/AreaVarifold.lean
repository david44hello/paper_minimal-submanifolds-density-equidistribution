/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.AreaMeasure
public import DistinctAreas.Geometry.NearestPoint

/-!
# The varifold of an immersion

The varifold of an immersion does not change under diffeomorphisms of the source, and it is an
integral varifold.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {m n : ℕ} {M : ClosedManifold n}

/-- The Gram operator of an injective map between finite-dimensional Euclidean spaces is a unit. -/
private theorem areaVarifold_gram_isUnit {a b : ℕ}
    (B : Eu a →L[ℝ] Eu b) (hB : Function.Injective B) :
    IsUnit (B.adjoint.comp B) := by
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap,
    LinearMap.isUnit_iff_ker_eq_bot]
  change (B.adjoint.comp B).ker = ⊥
  rw [ContinuousLinearMap.ker_adjoint_comp_self]
  exact LinearMap.ker_eq_bot.mpr hB

/-- A right inverse for the Gram operator gives the orthogonal projection onto the range. -/
private theorem areaVarifold_starProjection_eq {a b : ℕ}
    (B : Eu a →L[ℝ] Eu b) (C : Eu a →L[ℝ] Eu a)
    (hC : B.adjoint.comp (B.comp C) = ContinuousLinearMap.id ℝ (Eu a)) :
    B.range.starProjection = (B.comp C).comp B.adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  have hmem : B (C (B.adjoint v)) ∈ B.range :=
    ⟨C (B.adjoint v), rfl⟩
  have horth : v - B (C (B.adjoint v)) ∈ B.rangeᗮ := by
    rw [ContinuousLinearMap.orthogonal_range]
    change B.adjoint (v - B (C (B.adjoint v))) = 0
    have hv : B.adjoint (B (C (B.adjoint v))) = B.adjoint v := by
      exact congrArg (fun L : Eu a →L[ℝ] Eu a => L (B.adjoint v)) hC
    rw [map_sub, hv, sub_self]
  change B.range.starProjection v = B (C (B.adjoint v))
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth

/-- The inverse Gram operator is continuous wherever the operator family is continuous and
injective. -/
private theorem areaVarifold_continuousAt_gramInverse
    {X : Type*} [TopologicalSpace X] {a b : ℕ}
    (B : X → Eu a →L[ℝ] Eu b) {x₀ : X}
    (hB : ContinuousAt B x₀) (hi : Function.Injective (B x₀)) :
    ContinuousAt (fun x => Ring.inverse ((B x).adjoint.comp (B x))) x₀ := by
  have hadjoint : ContinuousAt (fun x => (B x).adjoint) x₀ :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.comp hB
  have hGram :
      ContinuousAt (fun x => (B x).adjoint.comp (B x)) x₀ :=
    hadjoint.clm_comp hB
  obtain ⟨u, hu⟩ := areaVarifold_gram_isUnit (B x₀) hi
  have hinverse :
      ContinuousAt
        (Ring.inverse : (Eu a →L[ℝ] Eu a) → (Eu a →L[ℝ] Eu a))
        ((B x₀).adjoint.comp (B x₀)) := by
    rw [← hu]
    set_option synthInstance.maxHeartbeats 400000 in
      exact NormedRing.inverse_continuousAt u
  exact hinverse.comp (f := fun x => (B x).adjoint.comp (B x)) hGram

/-- An injective operator family has continuously varying range projections at every point
where the operator family is continuous. -/
private theorem areaVarifold_continuousAt_starProjection_of_injective
    {X : Type*} [TopologicalSpace X] {a b : ℕ}
    (B : X → Eu a →L[ℝ] Eu b) {x₀ : X}
    (hB : ContinuousAt B x₀) (hi : ∀ x, Function.Injective (B x)) :
    ContinuousAt (fun x => (B x).range.starProjection) x₀ := by
  let C : X → Eu a →L[ℝ] Eu a :=
    fun x => Ring.inverse ((B x).adjoint.comp (B x))
  have hC : ContinuousAt C x₀ := by
    exact areaVarifold_continuousAt_gramInverse B hB (hi x₀)
  have hright (x : X) :
      (B x).adjoint.comp ((B x).comp (C x)) =
        ContinuousLinearMap.id ℝ (Eu a) := by
    change
      ((B x).adjoint.comp (B x)) *
          Ring.inverse ((B x).adjoint.comp (B x)) = 1
    obtain ⟨u, hu⟩ := areaVarifold_gram_isUnit (B x) (hi x)
    rw [← hu, Ring.inverse_unit]
    exact congrArg
      (fun v : (Eu a →L[ℝ] Eu a)ˣ => (v : Eu a →L[ℝ] Eu a))
      (mul_inv_cancel u)
  have hadjoint : ContinuousAt (fun x => (B x).adjoint) x₀ :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.comp hB
  have heq :
      (fun x => (B x).range.starProjection) =
        (fun x => ((B x).comp (C x)).comp (B x).adjoint) := by
    funext x
    exact areaVarifold_starProjection_eq (B x) (C x) (hright x)
  rw [heq]
  exact (hB.clm_comp hC).clm_comp hadjoint

/-- The embedded image of the tangent plane is the range of the derivative of the composite. -/
private theorem areaVarifold_embedding_image_range
    {S : ClosedManifold m} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    {N : ℕ} (e : EuclideanEmbedding n M N) (x : S) :
    e.image (⟨f x, (mfderiv (𝓡 m) (𝓡 n) f x).range⟩ : Plane n M) =
      (mfderiv (𝓡 m) (𝓡 N) (e.1 ∘ f) x).range := by
  have hde : MDifferentiable (𝓡 n) (𝓡 N) e.1 :=
    e.2.1.mdifferentiable (by simp)
  have hdf : MDifferentiable (𝓡 m) (𝓡 n) f :=
    hf.mdifferentiable (by simp)
  rw [mfderiv_comp x hde.mdifferentiableAt hdf.mdifferentiableAt]
  change
    ((mfderiv (𝓡 m) (𝓡 n) f x).range.map
      (mfderiv (𝓡 n) (𝓡 N) e.1 (f x)).toLinearMap) =
    ((mfderiv (𝓡 n) (𝓡 N) e.1 (f x)).comp
      (mfderiv (𝓡 m) (𝓡 n) f x)).range
  ext v
  constructor
  · rintro ⟨w, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨mfderiv (𝓡 m) (𝓡 n) f x u, ⟨u, rfl⟩, rfl⟩

/-- In a chart of `S` the derivative of a map has the same range as in the manifold. -/
theorem range_mfderiv_chart {S : ClosedManifold m} {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (p : S) {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target) :
    (mfderiv (𝓡 m) (𝓡 n) (f ∘ (chartAt (Eu m) p).symm) y).range =
      (mfderiv (𝓡 m) (𝓡 n) f ((chartAt (Eu m) p).symm y)).range := by
  rw [mfderiv_comp y (hf.mdifferentiableAt (by simp))
    ((contMDiffAt_chart_symm S p hy).mdifferentiableAt (by simp))]
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨u, rfl⟩ := (bijective_mfderiv_chart_symm S p hy).surjective w
    exact ⟨u, rfl⟩

/-- An immersion of `S` is an immersion in every chart of `S`. -/
theorem injective_mfderiv_chart {S : ClosedManifold m} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x))
    (p : S) {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target) :
    Function.Injective (mfderiv (𝓡 m) (𝓡 n) (f ∘ (chartAt (Eu m) p).symm) y) := by
  rw [mfderiv_comp y (hf.mdifferentiableAt (by simp))
    ((contMDiffAt_chart_symm S p hy).mdifferentiableAt (by simp))]
  exact (hi _).comp (bijective_mfderiv_chart_symm S p hy).injective

/-- The Euclidean space as a target: the range of the derivative in a chart. -/
private theorem range_mfderiv_chart_eu {S : ClosedManifold m} {N : ℕ} {F : S → Eu N}
    (hF : ContMDiff (𝓡 m) (𝓡 N) ∞ F) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 N) F x))
    (p : S) {x : S} (hx : x ∈ (chartAt (Eu m) p).source) :
    Function.Injective (fderiv ℝ (F ∘ (chartAt (Eu m) p).symm) (chartAt (Eu m) p x)) ∧
      (mfderiv (𝓡 m) (𝓡 N) F x : Eu m →L[ℝ] Eu N).range =
        (fderiv ℝ (F ∘ (chartAt (Eu m) p).symm) (chartAt (Eu m) p x)).range := by
  obtain ⟨T, hT, hTv⟩ := mfderiv_eq_chart S hF p hx
  constructor
  · intro v w hvw
    obtain ⟨v, rfl⟩ := hT.surjective v
    obtain ⟨w, rfl⟩ := hT.surjective w
    rw [← hTv, ← hTv] at hvw
    rw [hi x hvw]
  · ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨T w, (hTv w).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨u, rfl⟩ := hT.surjective w
      exact ⟨u, hTv u⟩

/-- For an immersion into a Euclidean space the orthogonal projection onto the tangent space
depends continuously on the point. -/
private theorem continuous_starProjection_range {S : ClosedManifold m} {N : ℕ} {F : S → Eu N}
    (hF : ContMDiff (𝓡 m) (𝓡 N) ∞ F) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 N) F x))
    (D : S → Eu m →L[ℝ] Eu N) (hD : ∀ x, D x = mfderiv (𝓡 m) (𝓡 N) F x) :
    Continuous fun x : S => (D x).range.starProjection := by
  classical
  refine continuous_iff_continuousAt.2 fun p => ?_
  set φ := chartAt (Eu m) p with hφ
  let D' : S → Eu m →L[ℝ] Eu N := fun x => fderiv ℝ (F ∘ φ.symm) (φ x)
  let B : S → Eu m →L[ℝ] Eu N := fun x => if x ∈ φ.source then D' x else D x
  have hp : p ∈ φ.source := mem_chart_source _ p
  have hD' : ContinuousAt D' p := ContinuousAt.comp (f := φ)
    ((contDiffAt_comp_chart_symm S hF p (φ.map_source hp)).fderiv_right (m := 0)
      (by simp)).continuousAt (φ.continuousAt hp)
  have hB : ContinuousAt B p := by
    refine hD'.congr ?_
    filter_upwards [φ.open_source.mem_nhds hp] with x hx
    simp only [B, ite_eq_left hx]
  have hBi : ∀ x, Function.Injective (B x) := by
    intro x
    by_cases hx : x ∈ φ.source
    · simp only [B, ite_eq_left hx]
      exact (range_mfderiv_chart_eu hF hi p hx).1
    · rw [show B x = D x from ite_eq_right hx, hD]
      exact hi x
  have hrange : ∀ x, (D x).range = (B x).range := by
    intro x
    by_cases hx : x ∈ φ.source
    · rw [show B x = D' x from ite_eq_left hx, hD]
      exact (range_mfderiv_chart_eu hF hi p hx).2
    · simp only [B, ite_eq_right hx]
  have heq : (fun x : S => (D x).range.starProjection) =
      fun x : S => (B x).range.starProjection :=
    funext fun x => congrArg (fun V : Submodule ℝ (Eu N) => V.starProjection) (hrange x)
  rw [heq]
  exact areaVarifold_continuousAt_starProjection_of_injective B hB hBi

/-- The map `x ↦ df (T_x S)` into the tangent planes is measurable for an immersion. -/
theorem measurable_tangentPlane {S : ClosedManifold m} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) :
    Measurable fun x : S => (⟨f x, (mfderiv (𝓡 m) (𝓡 n) f x).range⟩ : Plane n M) := by
  apply Continuous.measurable
  change @Continuous S (Plane n M) _
    (⨅ (N : ℕ) (e : EuclideanEmbedding n M N),
      TopologicalSpace.induced
        (fun P : Plane n M => (e.1 P.pt, (e.image P).starProjection))
        inferInstance)
    (fun x : S => (⟨f x, (mfderiv (𝓡 m) (𝓡 n) f x).range⟩ : Plane n M))
  refine continuous_iInf_rng.mpr fun N => ?_
  refine continuous_iInf_rng.mpr fun e => ?_
  apply continuous_induced_rng.mpr
  change Continuous (fun x : S =>
    (e.1 (f x),
      (e.image (⟨f x, (mfderiv (𝓡 m) (𝓡 n) f x).range⟩ : Plane n M)).starProjection))
  have hprojection : Continuous (fun x : S =>
      (e.image (⟨f x, (mfderiv (𝓡 m) (𝓡 n) f x).range⟩ : Plane n M)).starProjection) := by
    simp_rw [areaVarifold_embedding_image_range hf e]
    refine continuous_starProjection_range (e.2.1.comp hf) (fun x => ?_)
      (fun x => mfderiv (𝓡 m) (𝓡 N) (e.1 ∘ f) x) fun _ => rfl
    rw [mfderiv_comp x (e.2.1.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
    exact (e.2.2.2 (f x)).comp (hi x)
  exact (e.2.1.continuous.comp hf.continuous).prodMk hprojection

/-- A diffeomorphism of the source transports the area measures. -/
theorem map_areaMeasure_diffeo (g : SymTensor n M) {S T : ClosedManifold m} {f : T → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (ψ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T) :
    (areaMeasure g S (f ∘ ψ)).map ψ = areaMeasure g T f := by
  have hψ : Continuous ψ := ψ.contMDiff.continuous
  have hψ' : Continuous ψ.symm := ψ.symm.contMDiff.continuous
  have hopen : ∀ q : T, IsOpen ((chartAt (Eu m) q).source ∩
      ψ.symm ⁻¹' (chartAt (Eu m) (ψ.symm q)).source) := fun q =>
    (chartAt (Eu m) q).open_source.inter ((chartAt (Eu m) (ψ.symm q)).open_source.preimage hψ')
  refine measure_ext_of_local T _ (fun q => (hopen q).mem_nhds
    ⟨mem_chart_source _ q, mem_chart_source (Eu m) (ψ.symm q)⟩)
    (fun q => (hopen q).measurableSet) fun q A hA hAq => ?_
  have hAp : ψ ⁻¹' A ⊆ (chartAt (Eu m) (ψ.symm q)).source := fun x hx => by
    simpa using (hAq hx).2
  rw [Measure.map_apply hψ.measurable hA,
    isAreaMeasure_areaMeasure g S (hf.comp ψ.contMDiff) (ψ.symm q) _ (hψ.measurable hA) hAp,
    isAreaMeasure_areaMeasure g T hf q A hA (hAq.trans inter_subset_left)]
  exact lintegral_areaDensity_diffeo g hf ψ (ψ.symm q) q hA (hAq.trans inter_subset_left) hAp

/-- The varifold of an immersion does not change under a diffeomorphism of the source. -/
theorem immersedVarifold_comp (g : SymTensor n M) {S T : ClosedManifold m} {f : T → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x))
    (ψ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T) :
    immersedVarifold g S (f ∘ ψ) = immersedVarifold g T f := by
  have hrange (x : S) : (mfderiv (𝓡 m) (𝓡 n) (f ∘ ψ) x).range =
      (mfderiv (𝓡 m) (𝓡 n) f (ψ x)).range := by
    rw [mfderiv_comp x (hf.mdifferentiableAt (by simp))
      (ψ.contMDiff.mdifferentiableAt (by simp))]
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨u, hu⟩ := (ψ.mfderivToContinuousLinearEquiv (by simp) x).surjective w
      rw [← ContinuousLinearEquiv.coe_coe, Diffeomorph.mfderivToContinuousLinearEquiv_coe] at hu
      exact ⟨u, congrArg (mfderiv (𝓡 m) (𝓡 n) f (ψ x)) hu⟩
  have htangent : (fun x : S =>
      (⟨(f ∘ ψ) x, (mfderiv (𝓡 m) (𝓡 n) (f ∘ ψ) x).range⟩ : Plane n M)) =
        (fun y : T => (⟨f y, (mfderiv (𝓡 m) (𝓡 n) f y).range⟩ : Plane n M)) ∘ ψ := by
    funext x
    change (⟨f (ψ x), (mfderiv (𝓡 m) (𝓡 n) (f ∘ ψ) x).range⟩ : Plane n M) =
      ⟨f (ψ x), (mfderiv (𝓡 m) (𝓡 n) f (ψ x)).range⟩
    rw [hrange x]
  unfold immersedVarifold
  rw [htangent, ← Measure.map_map (measurable_tangentPlane hf hi)
    ψ.contMDiff.continuous.measurable, map_areaMeasure_diffeo g hf ψ]

/-- A map between Euclidean spaces with an injective derivative at a point is injective near this
point. -/
private theorem exists_injOn_of_injective_fderiv {a b : ℕ} {G : Eu a → Eu b} {y : Eu a}
    (hG : ContDiffAt ℝ ∞ G y) (hi : Function.Injective (fderiv ℝ G y)) :
    ∃ V ∈ 𝓝 y, InjOn G V := by
  obtain ⟨P, hP⟩ := (fderiv ℝ G y).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hi)
  let P' : Eu b →L[ℝ] Eu a := LinearMap.toContinuousLinearMap P
  have h1 : HasStrictFDerivAt G (fderiv ℝ G y) y := hG.hasStrictFDerivAt (by simp)
  have h2 : HasStrictFDerivAt (P' ∘ G)
      ((ContinuousLinearEquiv.refl ℝ (Eu a) : Eu a ≃L[ℝ] Eu a) : Eu a →L[ℝ] Eu a) y := by
    have h3 := P'.hasStrictFDerivAt.comp y h1
    have h4 : P'.comp (fderiv ℝ G y) =
        ((ContinuousLinearEquiv.refl ℝ (Eu a) : Eu a ≃L[ℝ] Eu a) : Eu a →L[ℝ] Eu a) := by
      ext1 v
      exact congrArg (fun L : Eu a →ₗ[ℝ] Eu a => L v) hP
    rwa [h4] at h3
  refine ⟨(h2.toOpenPartialHomeomorph _).source,
    (h2.toOpenPartialHomeomorph _).open_source.mem_nhds h2.mem_toOpenPartialHomeomorph_source,
    fun v hv w hw hvw => (h2.toOpenPartialHomeomorph _).injOn hv hw ?_⟩
  exact congrArg P' hvw

/-- An immersion is injective near every point. -/
theorem exists_injOn_of_injective_mfderiv {F : Eu m → M} {y : Eu m}
    (hF : ContMDiffAt (𝓡 m) (𝓡 n) ∞ F y)
    (hi : Function.Injective (mfderiv (𝓡 m) (𝓡 n) F y)) : ∃ V ∈ 𝓝 y, InjOn F V := by
  set φ := chartAt (Eu n) (F y) with hφ
  have hy : F y ∈ φ.source := mem_chart_source _ _
  have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ (F y) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F y)) hy
  have h2 : Function.Injective (fderiv ℝ (φ ∘ F) y) := by
    rw [← mfderiv_eu ((h1.comp y hF).mdifferentiableAt (by simp)).differentiableAt,
      mfderiv_comp y (h1.mdifferentiableAt (by simp))
      (hF.mdifferentiableAt (by simp))]
    exact ((mdifferentiable_chart (I := 𝓡 n) (F y)).mfderiv_bijective hy).injective.comp hi
  obtain ⟨V, hV, hVi⟩ := exists_injOn_of_injective_fderiv (h1.comp y hF).contDiffAt h2
  exact ⟨V, hV, fun v hv w hw hvw => hVi hv hw (congrArg φ hvw)⟩

/-- A Borel set of finite volume is a countable disjoint union of compact sets and a null set. -/
theorem exists_compact_pieces {E : Set (Eu m)} (hE : MeasurableSet E) (hfin : volume E ≠ ⊤) :
    ∃ K : ℕ → Set (Eu m), (∀ j, IsCompact (K j) ∧ K j ⊆ E) ∧
      Pairwise (Function.onFun Disjoint K) ∧ volume (E \ ⋃ j, K j) = 0 := by
  have hstep : ∀ (C : {C : Set (Eu m) // IsClosed C}) (j : ℕ), ∃ K : Set (Eu m),
      K ⊆ E \ C.1 ∧ IsCompact K ∧ volume ((E \ C.1) \ K) < ((j : ENNReal) + 1)⁻¹ := fun C j =>
    (hE.diff C.2.measurableSet).exists_isCompact_sdiff_lt
      (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset))
      (ENNReal.inv_ne_zero.2 (by finiteness))
  choose P hPE hPc hPv using hstep
  let C : ℕ → {C : Set (Eu m) // IsClosed C} := fun j => Nat.rec ⟨∅, isClosed_empty⟩
    (fun j C => ⟨C.1 ∪ P C j, C.2.union (hPc C j).isClosed⟩) j
  have hC : ∀ j, (C (j + 1)).1 = (C j).1 ∪ P (C j) j := fun j => rfl
  have hmono : ∀ i j, i < j → P (C i) i ⊆ (C j).1 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => rw [hC]; exact subset_union_right
    | succ j _ ih => rw [hC]; exact ih.trans subset_union_left
  have hsub : ∀ j, (C j).1 ⊆ ⋃ i, P (C i) i := by
    intro j
    induction j with
    | zero => exact empty_subset _
    | succ j ih => rw [hC]; exact union_subset ih (subset_iUnion (fun i => P (C i) i) j)
  refine ⟨fun j => P (C j) j, fun j => ⟨hPc _ _, (hPE _ _).trans sdiff_subset⟩, ?_, ?_⟩
  · refine (pairwise_disjoint_on _).2 fun i j hij => ?_
    exact disjoint_left.2 fun x hx hx' => (hPE _ _ hx').2 (hmono i j hij hx)
  · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.2 hε).ne'
    rw [zero_add]
    calc volume (E \ ⋃ i, P (C i) i) ≤ volume ((E \ (C j).1) \ P (C j) j) :=
          measure_mono fun x hx => ⟨⟨hx.1, fun h => hx.2 (hsub j h)⟩,
            fun h => hx.2 (mem_iUnion.2 ⟨j, h⟩)⟩
      _ ≤ ((j : ENNReal) + 1)⁻¹ := (hPv _ _).le
      _ ≤ (j : ENNReal)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
      _ ≤ ε := hj.le

/-- The part of the varifold of an immersion over a compact piece of a chart. -/
private theorem map_restrict_eq_pieceVarifold (g : SymTensor n M) {S : ClosedManifold m}
    {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) (p : S) {A : Set S}
    (hA : MeasurableSet A) (hAp : A ⊆ (chartAt (Eu m) p).source) :
    ((areaMeasure g S f).restrict A).map
        (fun x : S => (⟨f x, (mfderiv (𝓡 m) (𝓡 n) f x).range⟩ : Plane n M)) =
      pieceVarifold g (f ∘ (chartAt (Eu m) p).symm) (chartAt (Eu m) p '' A) := by
  have hE := measurableSet_chart_image S p A hA hAp
  have hac := withDensity_absolutelyContinuous (volume.restrict (chartAt (Eu m) p '' A))
    fun y => ENNReal.ofReal (areaDensity g (f ∘ (chartAt (Eu m) p).symm) y)
  rw [(isAreaMeasure_areaMeasure g S hf).restrict_eq_map p hA hAp,
    AEMeasurable.map_map_of_aemeasurable (measurable_tangentPlane hf hi).aemeasurable
      ((aemeasurable_chart_symm S p hAp hE).mono_ac hac)]
  refine Measure.map_congr (hac.ae_le ?_)
  filter_upwards [ae_restrict_mem hE] with y hy
  have hy' : y ∈ (chartAt (Eu m) p).target := by
    obtain ⟨x, hx, rfl⟩ := hy
    exact (chartAt (Eu m) p).map_source (hAp hx)
  change (⟨f ((chartAt (Eu m) p).symm y), _⟩ : Plane n M) = ⟨f ((chartAt (Eu m) p).symm y), _⟩
  rw [range_mfderiv_chart hf p hy']

/-- Every point of the source of an immersion `f` has an open neighbourhood in its chart with a
bounded image in the chart, on which `f` is injective. -/
private theorem exists_good_nhds {S : ClosedManifold m} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x))
    (p : S) : ∃ W : Set S, IsOpen W ∧ p ∈ W ∧ W ⊆ (chartAt (Eu m) p).source ∧
      volume (chartAt (Eu m) p '' W) ≠ ⊤ ∧ InjOn f W := by
  set φ := chartAt (Eu m) p with hφ
  have hp : p ∈ φ.source := mem_chart_source _ p
  have hy : φ p ∈ φ.target := φ.map_source hp
  obtain ⟨V, hV, hVi⟩ := exists_injOn_of_injective_mfderiv
    (hf.contMDiffAt.comp (φ p) (contMDiffAt_chart_symm S p hy))
    (injective_mfderiv_chart hf hi p hy)
  obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 (inter_mem hV (Metric.ball_mem_nhds (φ p) one_pos))
  refine ⟨φ.source ∩ φ ⁻¹' O, φ.isOpen_inter_preimage hOo, ⟨hp, hpO⟩, inter_subset_left,
    ne_top_of_le_ne_top (measure_ball_lt_top (x := φ p) (r := 1)).ne (measure_mono ?_), ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hO hx.2).2
  · intro x hx x' hx' hxx'
    refine φ.injOn hx.1 hx'.1 (hVi (hO hx.2).1 (hO hx'.2).1 ?_)
    have h1 : f (φ.symm (φ x)) = f (φ.symm (φ x')) := by
      rw [φ.left_inv hx.1, φ.left_inv hx'.1, hxx']
    exact h1

/-- The source of an immersion is, up to a set of area zero, a countable disjoint union of compact
sets, each in the domain of a chart, on which the immersion is injective. -/
private theorem exists_pieces (g : SymTensor n M) {S : ClosedManifold m} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) :
    ∃ (p : ℕ → S) (A : ℕ → Set S),
      (∀ j, IsCompact (A j) ∧ A j ⊆ (chartAt (Eu m) (p j)).source ∧ InjOn f (A j)) ∧
      Pairwise (Function.onFun Disjoint A) ∧ areaMeasure g S f (⋃ j, A j)ᶜ = 0 := by
  choose W hWo hpW hWs hWv hWi using exists_good_nhds hf hi
  obtain ⟨t, ht, hcover⟩ := countable_cover_nhds
    fun p => (hWo p).mem_nhds (hpW p)
  have htne : t.Nonempty := by
    obtain ⟨x⟩ := S.nonempty
    obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 (hcover ▸ mem_univ x)
    exact ⟨p, hp⟩
  obtain ⟨p, rfl⟩ := ht.exists_eq_range htne
  rw [biUnion_range] at hcover
  let B : ℕ → Set S := disjointed fun i => W (p i)
  have hBW : ∀ i, B i ⊆ W (p i) := disjointed_subset _
  have hBm : ∀ i, MeasurableSet (B i) :=
    MeasurableSet.disjointed fun i => (hWo (p i)).measurableSet
  have hBs : ∀ i, B i ⊆ (chartAt (Eu m) (p i)).source := fun i => (hBW i).trans (hWs _)
  have hBu : ⋃ i, B i = univ := (iUnion_disjointed).trans hcover
  have hBd : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed _
  choose K hK hKd hKv using fun i => exists_compact_pieces
    (measurableSet_chart_image S (p i) (B i) (hBm i) (hBs i))
    (ne_top_of_le_ne_top (hWv (p i)) (measure_mono (image_mono (hBW i))))
  have hKt : ∀ i j, K i j ⊆ (chartAt (Eu m) (p i)).target := fun i j y hy => by
    obtain ⟨x, hx, rfl⟩ := (hK i j).2 hy
    exact (chartAt (Eu m) (p i)).map_source (hBs i hx)
  let A : ℕ × ℕ → Set S := fun q => (chartAt (Eu m) (p q.1)).symm '' K q.1 q.2
  have hAB : ∀ q, A q ⊆ B q.1 := by
    rintro ⟨i, j⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (hK i j).2 hy
    simpa only [(chartAt (Eu m) (p i)).left_inv (hBs i hx)] using hx
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    by_cases h : i = i'
    · subst h
      have hj : j ≠ j' := fun h => hne (by rw [h])
      refine disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', hyy'⟩
      have h1 := (chartAt (Eu m) (p i)).symm.injOn (hKt i j' hy') (hKt i j hy) hyy'
      exact disjoint_left.1 (hKd i hj) hy (h1 ▸ hy')
    · exact (hBd h).mono (hAB (i, j)) (hAB (i', j'))
  refine ⟨fun k => p (Nat.pairEquiv.symm k).1, fun k => A (Nat.pairEquiv.symm k), fun k => ?_,
    fun k l hkl => hAd (Nat.pairEquiv.symm.injective.ne hkl), ?_⟩
  · refine ⟨(hK _ _).1.image_of_continuousOn
      ((chartAt (Eu m) _).continuousOn_symm.mono (hKt _ _)), (hAB _).trans (hBs _),
      (hWi _).mono ((hAB _).trans (hBW _))⟩
  · rw [Nat.pairEquiv.symm.surjective.iUnion_comp A]
    have h1 : (⋃ q, A q)ᶜ ⊆ ⋃ i, B i \ ⋃ j, A (i, j) := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hBu ▸ mem_univ x)
      refine mem_iUnion.2 ⟨i, hi, fun h => hx ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨(i, j), hj⟩
    refine measure_mono_null h1 (measure_iUnion_null fun i => ?_)
    have hAm : ∀ j, MeasurableSet (A (i, j)) := fun j =>
      ((hK _ _).1.image_of_continuousOn
        ((chartAt (Eu m) _).continuousOn_symm.mono (hKt _ _))).measurableSet
    rw [isAreaMeasure_areaMeasure g S hf (p i) _ ((hBm i).diff (MeasurableSet.iUnion hAm))
      (sdiff_subset.trans (hBs i))]
    refine setLIntegral_measure_zero _ _ (measure_mono_null ?_ (hKv i))
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨mem_image_of_mem _ hx.1, fun h => hx.2 ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨j, _, hj, (chartAt (Eu m) (p i)).left_inv (hBs i hx.1)⟩

/-- The varifold of an immersion is an integral varifold. -/
theorem isIntegralVarifold_immersedVarifold (g : SymTensor n M) {S : ClosedManifold m} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) :
    IsIntegralVarifold m g (immersedVarifold g S f) := by
  constructor
  · unfold immersedVarifold
    rw [Measure.map_apply (measurable_tangentPlane hf hi) MeasurableSet.univ]
    simpa only [Set.preimage_univ] using areaMeasure_univ_ne_top g S hf
  obtain ⟨p, A, hA, hAd, hAv⟩ := exists_pieces g hf hi
  have hsub : ∀ j, chartAt (Eu m) (p j) '' A j ⊆ (chartAt (Eu m) (p j)).target := by
    rintro j _ ⟨x, hx, rfl⟩
    exact (chartAt (Eu m) (p j)).map_source ((hA j).2.1 hx)
  refine ⟨fun j => f ∘ (chartAt (Eu m) (p j)).symm, fun j => chartAt (Eu m) (p j) '' A j,
    fun j => ⟨(hA j).1.image_of_continuousOn
      ((chartAt (Eu m) (p j)).continuousOn.mono (hA j).2.1), ?_, (chartAt (Eu m) (p j)).target,
      (chartAt (Eu m) (p j)).open_target, hsub j, fun y hy => ?_,
      fun y hy => injective_mfderiv_chart hf hi (p j) (hsub j hy)⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hxx'
    simp only [Function.comp_apply, (chartAt (Eu m) (p j)).left_inv ((hA j).2.1 hx),
      (chartAt (Eu m) (p j)).left_inv ((hA j).2.1 hx')] at hxx'
    rw [(hA j).2.2 hx hx' hxx']
  · exact ((hf.contMDiffAt.comp y (contMDiffAt_chart_symm S (p j) hy)).of_le
      (by simp)).contMDiffWithinAt
  · have h1 : areaMeasure g S f = Measure.sum fun j => (areaMeasure g S f).restrict (A j) := by
      rw [← Measure.restrict_iUnion hAd fun j => (hA j).1.measurableSet]
      exact (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hAv)).symm
    unfold immersedVarifold
    conv_lhs => rw [h1]
    rw [Measure.map_sum (measurable_tangentPlane hf hi).aemeasurable]
    exact congrArg Measure.sum (funext fun j =>
      map_restrict_eq_pieceVarifold g hf hi (p j) (hA j).1.measurableSet (hA j).2.1)

end DistinctAreas
