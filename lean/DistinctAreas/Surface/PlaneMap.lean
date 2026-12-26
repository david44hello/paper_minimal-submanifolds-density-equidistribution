/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.GraphArea
public import DistinctAreas.Main.Assembly

/-!
# The tangent planes of an immersion

The map `x ↦ df (T_x S)` into the bundle of tangent planes is continuous, and the trace of a tensor
on the plane `df (T_x S)` is the trace of a product of matrices for the standard basis.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {m n : ℕ} {M : ClosedManifold n} {S : ClosedManifold m}

/-- The tangent plane `df (T_x S)`. -/
noncomputable def planeMap (f : S → M) (x : S) : Plane n M :=
  ⟨f x, (mfderiv (𝓡 m) (𝓡 n) f x).range⟩

section Projection

variable {a b : ℕ}

private theorem isUnit_gramOp {L : Eu a →L[ℝ] Eu b} (hL : Function.Injective L) :
    IsUnit (L.adjoint ∘L L) := by
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot]
  change (L.adjoint ∘L L).ker = ⊥
  rw [ContinuousLinearMap.ker_adjoint_comp_self]
  exact LinearMap.ker_eq_bot.2 hL

/-- The orthogonal projection onto the range of an injective linear map. -/
private theorem starProjection_range {L : Eu a →L[ℝ] Eu b} (hL : Function.Injective L) :
    L.range.starProjection = (L ∘L Ring.inverse (L.adjoint ∘L L)) ∘L L.adjoint := by
  have h1 : (L.adjoint ∘L L) * Ring.inverse (L.adjoint ∘L L) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_gramOp hL)
  ext1 v
  refine Submodule.eq_starProjection_of_mem_orthogonal ⟨_, rfl⟩ ?_
  rw [ContinuousLinearMap.orthogonal_range]
  change L.adjoint (v - L (Ring.inverse (L.adjoint ∘L L) (L.adjoint v))) = 0
  rw [map_sub, sub_eq_zero]
  exact (DFunLike.congr_fun h1 (L.adjoint v)).symm

set_option synthInstance.maxHeartbeats 400000 in
/-- The orthogonal projection onto the range depends continuously on an injective linear map. -/
private theorem continuousAt_projection {L : Eu a →L[ℝ] Eu b} (hL : Function.Injective L) :
    ContinuousAt (fun L : Eu a →L[ℝ] Eu b =>
      (L ∘L Ring.inverse (L.adjoint ∘L L)) ∘L L.adjoint) L := by
  have h1 : Continuous fun L : Eu a →L[ℝ] Eu b => L.adjoint :=
    ContinuousLinearMap.adjoint.continuous
  have h2 : ContinuousAt (fun L : Eu a →L[ℝ] Eu b => Ring.inverse (L.adjoint ∘L L)) L := by
    obtain ⟨u, hu⟩ := isUnit_gramOp hL
    have h3 : ContinuousAt (Ring.inverse : (Eu a →L[ℝ] Eu a) → _) (L.adjoint ∘L L) := by
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp (f := fun L : Eu a →L[ℝ] Eu b => L.adjoint ∘L L) h3
      (h1.clm_comp continuous_id).continuousAt
  exact (continuousAt_id.clm_comp h2).clm_comp h1.continuousAt

end Projection

/-- The projections onto the images of the tangent spaces under an immersion into a Euclidean space
are continuous. -/
private theorem continuous_starProjection_range {N : ℕ} {h : S → Eu N}
    (hh : ContMDiff (𝓡 m) (𝓡 N) ∞ h)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 N) h x)) :
    Continuous fun x => (dEu h x).range.starProjection := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let φ := chartAt (Eu m) x₀
  have hx₀ : x₀ ∈ φ.source := mem_chart_source _ x₀
  let L : Eu m → Eu m →L[ℝ] Eu N := fderiv ℝ (h ∘ φ.symm)
  have hL : ContinuousAt L (φ x₀) :=
    ((contDiffAt_comp_chart_symm S hh x₀ (φ.map_source hx₀)).fderiv_right (m := 0)
      (by simp)).continuousAt
  have h1 : ∀ x ∈ φ.source, Function.Injective (L (φ x)) ∧ (dEu h x).range = (L (φ x)).range := by
    intro x hx
    obtain ⟨T, hT, hT'⟩ := mfderiv_eq_chart S hh x₀ hx
    have h2 : ∀ v : Eu m, dEu h x v = L (φ x) (T v) := hT'
    refine ⟨fun v w hvw => ?_, ?_⟩
    · obtain ⟨v, rfl⟩ := hT.2 v
      obtain ⟨w, rfl⟩ := hT.2 w
      rw [hi x ((h2 v).trans (Eq.trans hvw (h2 w).symm))]
    · ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨T v, (h2 v).symm⟩
      · rintro ⟨v, rfl⟩
        obtain ⟨v, rfl⟩ := hT.2 v
        exact ⟨v, h2 v⟩
  have h2 : ContinuousAt (fun x => L (φ x)) x₀ :=
    ContinuousAt.comp (g := L) (f := φ) hL (φ.continuousAt hx₀)
  refine (ContinuousAt.comp (f := fun x => L (φ x))
    (continuousAt_projection (h1 x₀ hx₀).1) h2).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hx₀] with x hx
  exact (congrArg (fun V : Submodule ℝ (Eu N) => V.starProjection) (h1 x hx).2).trans
    (starProjection_range (h1 x hx).1)

/-- The map `x ↦ df (T_x S)` into the tangent planes is continuous for an immersion. -/
theorem continuous_planeMap {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) : Continuous (planeMap f) := by
  refine continuous_iInf_rng.2 fun N => continuous_iInf_rng.2 fun e =>
    continuous_induced_rng.2 ?_
  have h1 : ∀ x (v : Eu m), dEu (e.1 ∘ f) x v = mfderiv (𝓡 n) (𝓡 N) e.1 (f x) (dMan f x v) :=
    fun x v => mfderiv_comp_apply x (e.2.1.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) v
  have h2 : ∀ x, e.image (planeMap f x) = (dEu (e.1 ∘ f) x).range := by
    intro x
    ext y
    constructor
    · rintro ⟨w, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, h1 x v⟩
    · rintro ⟨v, rfl⟩
      exact ⟨dMan f x v, ⟨v, rfl⟩, (h1 x v).symm⟩
  have h3 := continuous_starProjection_range (e.2.1.comp hf) fun x v w hvw =>
    hi x (e.2.2.2 (f x) ((h1 x v).symm.trans (Eq.trans hvw (h1 x w))))
  exact (e.2.1.continuous.comp hf.continuous).prodMk (h3.congr fun x =>
    congrArg (fun V : Submodule ℝ (Eu N) => V.starProjection) (h2 x).symm)

/-- The pull-back of a Riemannian metric under an immersion is positive definite. -/
theorem posDef_pullTensor {g : SymTensor n M} (hg : g ∈ Met n M) {f : S → M} {x : S}
    (hi : Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) : (formMat (pullTensor g f x)).PosDef :=
  posDef_formMat (fun _ _ => form_symm g _ _ _) fun v hv =>
    hg (f x) (dMan f x v) fun h => hv (hi (h.trans (map_zero (dMan f x)).symm))

/-- The trace of a tensor on the tangent plane of an immersion, for the standard basis. -/
theorem planeTrace_planeMap {g : SymTensor n M} (hg : g ∈ Met n M) (k : SymTensor n M) {f : S → M}
    {x : S} (hi : Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) :
    planeTrace g k (planeMap f x) =
      ((formMat (pullTensor g f x))⁻¹ * formMat (pullTensor k f x)).trace := by
  let V : Submodule ℝ (Eu n) := (dMan f x).range
  let e : Eu m ≃ₗ[ℝ] V := LinearEquiv.ofInjective (dMan f x).toLinearMap hi
  let c := (Module.finBasis ℝ V).map e.symm
  let C : Matrix (Fin (Module.finrank ℝ V)) (Fin m) ℝ := Matrix.of fun i j => c i j
  let D : Matrix (Fin m) (Fin (Module.finrank ℝ V)) ℝ :=
    Matrix.of fun j i => c.repr (EuclideanSpace.single j (1 : ℝ)) i
  have hCD : C * D = 1 := by
    ext i j
    have h1 : c.repr (c i) j = ∑ l, c i l * c.repr (EuclideanSpace.single l (1 : ℝ)) j := by
      conv_lhs => rw [← sum_smul_single (c i), map_sum]
      simp [Finsupp.finsetSum_apply]
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine h1.symm.trans ?_
    rw [c.repr_self, Finsupp.single_apply]
  have hDC : D * C = 1 := by
    ext i j
    have h1 := congrArg (fun v : Eu m => v j) (c.sum_repr (EuclideanSpace.single i (1 : ℝ)))
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h2 : (EuclideanSpace.single i (1 : ℝ) : Eu m) j = if i = j then 1 else 0 := by
      simp [eq_comm]
    refine Eq.trans ?_ (h1.trans h2)
    simp [C, D, -Module.Basis.sum_repr]
  have key : ∀ t : SymTensor n M, (Matrix.of fun i j =>
      form t (f x) (Module.finBasis ℝ V i : Eu n) (Module.finBasis ℝ V j : Eu n)) =
        C * formMat (pullTensor t f x) * C.transpose := by
    intro t
    ext i j
    have h1 : ∀ i, (Module.finBasis ℝ V i : Eu n) = dMan f x (c i) := by
      intro i
      have h2 : e (c i) = Module.finBasis ℝ V i := by simp [c]
      rw [← h2]
      rfl
    rw [Matrix.of_apply, h1, h1, ← pullTensor_apply, formMat_apply, Matrix.mul_apply,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    rfl
  have h1 := trace_inv_mul_congr hCD hDC (posDef_pullTensor hg hi).det_pos.ne'
    (formMat (pullTensor k f x))
  rw [← key, ← key] at h1
  exact h1

end DistinctAreas
