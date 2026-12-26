/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Defs.All

/-!
# Weights determine varifolds

This is the second half of Lemma 2.1 of the paper: a linear relation between the weights of finitely
many integral varifolds, with the dimensions as factors, is a relation between the varifolds.

The proof has three steps. Two `C¹` pieces have the same tangent plane at almost every common point
of the piece of larger dimension; in particular a piece of smaller dimension is a null set for it.
So for a Borel set `A` of planes and a dimension `d` there is a Borel set `B` of points with
`‖V_a‖ (B) = V_a (A)` for the varifolds of dimension `d` and `‖V_a‖ (B) = 0` for the others.
The relation for the weights on `B` is then the relation for the varifolds of dimension `d` on `A`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-! ### Intersections of `C¹` pieces in Euclidean space -/

/-- The zero set of a `C¹` function is a null set near a point where the derivative is not zero. -/
private theorem exists_nhds_volume_zeroSet_eq_zero {q : ℕ} {w : Eu q → ℝ} {y₀ : Eu q}
    (hw : ContDiffAt ℝ 1 w y₀) (hd : fderiv ℝ w y₀ ≠ 0) :
    ∃ U ∈ 𝓝 y₀, volume (U ∩ {y | w y = 0}) = 0 := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = fderiv ℝ w y₀ := ⟨_, rfl⟩
  rw [← hℓ] at hd
  obtain ⟨v, hv⟩ : ∃ v, ℓ v = 1 := by
    obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by
      by_contra! h
      exact hd (ContinuousLinearMap.ext h)
    exact ⟨(ℓ u)⁻¹ • u, by simp [hu]⟩
  -- the local diffeomorphism that has `w` as its coordinate in the direction of `ℓ`
  let Φ : Eu q → Eu q := fun y => y + (w y - ℓ y) • v
  have hΦ : ContDiffAt ℝ 1 Φ y₀ :=
    contDiffAt_id.add ((hw.sub ℓ.contDiff.contDiffAt).smul contDiffAt_const)
  have hΦ' : HasFDerivAt Φ (ContinuousLinearEquiv.refl ℝ (Eu q) : Eu q →L[ℝ] Eu q) y₀ := by
    have h1 : HasFDerivAt w ℓ y₀ := hℓ ▸ (hw.differentiableAt one_ne_zero).hasFDerivAt
    have h2 := (hasFDerivAt_id y₀).add ((h1.sub ℓ.hasFDerivAt).smul_const v)
    refine h2.congr_fderiv ?_
    ext x
    simp
  let e := hΦ.toOpenPartialHomeomorph Φ hΦ' one_ne_zero
  have hy : y₀ ∈ e.source := hΦ.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero
  have hinv : ContDiffAt ℝ 1 e.symm (e y₀) := hΦ.to_localInverse hΦ' one_ne_zero
  obtain ⟨W, hW, hWd⟩ := hinv.contDiffOn (m := 1) le_rfl (by simp)
  refine ⟨e.source ∩ e ⁻¹' W, Filter.inter_mem (e.open_source.mem_nhds hy)
    ((e.continuousAt hy).preimage_mem_nhds hW), ?_⟩
  have hne : ℓ.toLinearMap.ker ≠ ⊤ := by
    intro h
    have : v ∈ ℓ.toLinearMap.ker := h ▸ Submodule.mem_top
    have h0 : ℓ v = 0 := this
    exact one_ne_zero (hv.symm.trans h0)
  have hnull : volume (e.symm '' ((ℓ.toLinearMap.ker : Set (Eu q)) ∩ W)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      ((hWd.differentiableOn one_ne_zero).mono inter_subset_right)
      (measure_mono_null inter_subset_left (Measure.addHaar_submodule _ _ hne))
  refine measure_mono_null ?_ hnull
  rintro y ⟨⟨hy1, hy2⟩, hy3⟩
  refine ⟨e y, ⟨?_, hy2⟩, e.left_inv hy1⟩
  change ℓ (y + (w y - ℓ y) • v) = 0
  have hy3' : w y = 0 := hy3
  simp [hv, hy3']

/-- If two `C¹` maps meet at a point where the tangent space of the first is not contained in the
tangent space of the second, an immersion, then the first meets the second near this point only in
a null set of parameters. -/
private theorem exists_nhds_volume_intersection_eq_zero {p q r : ℕ} {F : Eu q → Eu r}
    {G : Eu p → Eu r} {y₀ : Eu q} {z₀ : Eu p} (hF : ContDiffAt ℝ 1 F y₀) (hG : ContDiffAt ℝ 1 G z₀)
    (hi : Function.Injective (fderiv ℝ G z₀)) (h0 : F y₀ = G z₀)
    (hne : ¬ (fderiv ℝ F y₀).range ≤ (fderiv ℝ G z₀).range) :
    ∃ U ∈ 𝓝 y₀, ∃ U' ∈ 𝓝 z₀, volume (U ∩ {y | ∃ z ∈ U', F y = G z}) = 0 := by
  obtain ⟨L, hL⟩ : (fderiv ℝ G z₀).HasLeftInverse :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have hu : ContDiffAt ℝ 1 (fun z => L (G z)) z₀ := L.contDiff.contDiffAt.comp z₀ hG
  have hG' : HasFDerivAt G (fderiv ℝ G z₀) z₀ := (hG.differentiableAt one_ne_zero).hasFDerivAt
  have hF' : HasFDerivAt F (fderiv ℝ F y₀) y₀ := (hF.differentiableAt one_ne_zero).hasFDerivAt
  have hu' : HasFDerivAt (fun z => L (G z))
      (ContinuousLinearEquiv.refl ℝ (Eu p) : Eu p →L[ℝ] Eu p) z₀ := by
    refine (L.hasFDerivAt.comp z₀ hG').congr_fderiv ?_
    ext1 v
    exact hL v
  let e := hu.toOpenPartialHomeomorph (fun z => L (G z)) hu' one_ne_zero
  have hz : z₀ ∈ e.source := hu.mem_toOpenPartialHomeomorph_source hu' one_ne_zero
  have he : ∀ z, e z = L (G z) := fun z => rfl
  have hinv : ContDiffAt ℝ 1 e.symm (L (F y₀)) := by
    rw [h0]
    exact hu.to_localInverse hu' one_ne_zero
  have hinv' : HasFDerivAt e.symm
      (ContinuousLinearEquiv.refl ℝ (Eu p) : Eu p →L[ℝ] Eu p) (L (F y₀)) := by
    rw [h0]
    exact (hu.hasStrictFDerivAt' hu' one_ne_zero).to_localInverse.hasFDerivAt
  have hez : e.symm (L (F y₀)) = z₀ := by
    rw [h0, ← he]
    exact e.left_inv hz
  -- the retraction onto the image of `G` near `G z₀`, composed with `F`
  let R : Eu q → Eu r := fun y => G (e.symm (L (F y)))
  have hR : ContDiffAt ℝ 1 R y₀ := by
    refine ContDiffAt.comp y₀ (g := G) (f := fun y => e.symm (L (F y))) ?_
      (ContDiffAt.comp y₀ (g := e.symm) (f := fun y => L (F y)) hinv
        (L.contDiff.contDiffAt.comp y₀ hF))
    rw [hez]
    exact hG
  have hR' : HasFDerivAt R ((fderiv ℝ G z₀).comp (L.comp (fderiv ℝ F y₀))) y₀ := by
    have h1 : HasFDerivAt (fun y => e.symm (L (F y)))
        ((ContinuousLinearEquiv.refl ℝ (Eu p) : Eu p →L[ℝ] Eu p).comp
          (L.comp (fderiv ℝ F y₀))) y₀ :=
      HasFDerivAt.comp y₀ (g := e.symm) (f := fun y => L (F y)) hinv'
        (L.hasFDerivAt.comp y₀ hF')
    have h2 : HasFDerivAt G (fderiv ℝ G z₀) (e.symm (L (F y₀))) := by
      rw [hez]
      exact hG'
    refine (HasFDerivAt.comp y₀ (g := G) (f := fun y => e.symm (L (F y))) h2 h1).congr_fderiv ?_
    ext1 v
    rfl
  obtain ⟨x, hx⟩ : ∃ x, fderiv ℝ F y₀ x - fderiv ℝ G z₀ (L (fderiv ℝ F y₀ x)) ≠ 0 := by
    by_contra! h
    refine hne ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨L (fderiv ℝ F y₀ x), (sub_eq_zero.1 (h x)).symm⟩
  obtain ⟨a, ha⟩ : ∃ a, a = fderiv ℝ F y₀ x - fderiv ℝ G z₀ (L (fderiv ℝ F y₀ x)) := ⟨_, rfl⟩
  rw [← ha] at hx
  have hw : ContDiffAt ℝ 1 (fun y => innerSL ℝ a (F y - R y)) y₀ :=
    (innerSL ℝ a).contDiff.contDiffAt.comp y₀ (hF.sub hR)
  have hw' := (innerSL ℝ a).hasFDerivAt.comp y₀ (hF'.sub hR')
  have hd : fderiv ℝ (fun y => innerSL ℝ a (F y - R y)) y₀ ≠ 0 := by
    intro h
    have h1 : (innerSL ℝ a).comp
        (fderiv ℝ F y₀ - (fderiv ℝ G z₀).comp (L.comp (fderiv ℝ F y₀))) = 0 :=
      hw'.fderiv.symm.trans h
    have h2 : inner ℝ a a = 0 := by
      have h3 : innerSL ℝ a (fderiv ℝ F y₀ x - fderiv ℝ G z₀ (L (fderiv ℝ F y₀ x))) = 0 :=
        congrArg (fun T : Eu q →L[ℝ] ℝ => T x) h1
      rw [← ha] at h3
      exact h3
    exact hx (inner_self_eq_zero.1 h2)
  obtain ⟨U, hU, hUn⟩ := exists_nhds_volume_zeroSet_eq_zero hw hd
  refine ⟨U, hU, e.source, e.open_source.mem_nhds hz, measure_mono_null ?_ hUn⟩
  rintro y ⟨hy, z, hz', hyz⟩
  refine ⟨hy, ?_⟩
  have h1 : R y = F y := by
    change G (e.symm (L (F y))) = F y
    rw [hyz, ← he, e.left_inv hz']
  change innerSL ℝ a (F y - R y) = 0
  rw [h1, sub_self, map_zero]

/-- At almost every common point of a `C¹` map `F` and a `C¹` immersion `G` the tangent space of
`F` is contained in the tangent space of `G`. -/
private theorem volume_transverse_eq_zero {p q r : ℕ} {F : Eu q → Eu r} {G : Eu p → Eu r}
    {H : Set (Eu q)} {K : Set (Eu p)} (hF : ∀ y ∈ H, ContDiffAt ℝ 1 F y)
    (hG : ∀ z ∈ K, ContDiffAt ℝ 1 G z) (hi : ∀ z ∈ K, Function.Injective (fderiv ℝ G z)) :
    volume {y | y ∈ H ∧ ∃ z ∈ K, F y = G z ∧
      ¬ (fderiv ℝ F y).range ≤ (fderiv ℝ G z).range} = 0 := by
  classical
  let P : Set (Eu q × Eu p) := {x | x.1 ∈ H ∧ x.2 ∈ K ∧ F x.1 = G x.2 ∧
    ¬ (fderiv ℝ F x.1).range ≤ (fderiv ℝ G x.2).range}
  have hloc : ∀ x ∈ P, ∃ W ∈ 𝓝 x, volume (Prod.fst '' (W ∩ P)) = 0 := by
    rintro ⟨y, z⟩ ⟨hy, hz, h0, hne⟩
    obtain ⟨U, hU, U', hU', hn⟩ :=
      exists_nhds_volume_intersection_eq_zero (hF y hy) (hG z hz) (hi z hz) h0 hne
    refine ⟨U ×ˢ U', prod_mem_nhds hU hU', measure_mono_null ?_ hn⟩
    rintro _ ⟨⟨y', z'⟩, ⟨⟨hy', hz'⟩, -, -, h0', -⟩, rfl⟩
    exact ⟨hy', z', hz', h0'⟩
  choose! W hW hWn using hloc
  obtain ⟨t, htP, htc, htW⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin fun x hx => mem_nhdsWithin_of_mem_nhds (hW x hx)
  refine measure_mono_null ?_ ((measure_biUnion_null_iff htc).2 fun x hx => hWn x (htP hx))
  rintro y ⟨hy, z, hz, h0, hne⟩
  have hP : (y, z) ∈ P := ⟨hy, hz, h0, hne⟩
  obtain ⟨x, hx, hxW⟩ := mem_iUnion₂.1 (htW hP)
  exact mem_iUnion₂.2 ⟨x, hx, (y, z), ⟨hxW, hP⟩, rfl⟩

/-! ### Tangent planes of `C¹` pieces in a manifold -/

/-- The tangent plane of a map `F : ℝ^m → M` at the point `F y`. -/
noncomputable def tangentPlane {m : ℕ} (F : Eu m → M) (y : Eu m) : Plane n M :=
  ⟨F y, (mfderiv (𝓡 m) (𝓡 n) F y).range⟩

/-- A plane is determined by its image under an embedding in Euclidean space. -/
private theorem plane_eq_of_image_eq {N : ℕ} (e : EuclideanEmbedding n M N) {P Q : Plane n M}
    (h : e.1 P.pt = e.1 Q.pt) (h' : e.image P = e.image Q) : P = Q := by
  obtain ⟨x, S⟩ := P
  obtain ⟨y, T⟩ := Q
  obtain rfl : x = y := e.2.2.1 h
  have hST : S = T := Submodule.map_injective_of_injective (e.2.2.2 x) h'
  rw [hST]

/-- The composition of a `C¹` map with an embedding in Euclidean space is `C¹`. -/
private theorem contDiffAt_embedding_comp {m N : ℕ} (e : EuclideanEmbedding n M N) {F : Eu m → M}
    {y : Eu m} (hF : ContMDiffAt (𝓡 m) (𝓡 n) 1 F y) : ContDiffAt ℝ 1 (e.1 ∘ F) y :=
  contMDiffAt_iff_contDiffAt.1 (((e.2.1.of_le (by simp)).contMDiffAt).comp y hF)

/-- The chain rule for the composition of a `C¹` map with an embedding in Euclidean space. -/
private theorem fderiv_embedding_comp {m N : ℕ} (e : EuclideanEmbedding n M N) {F : Eu m → M}
    {y : Eu m} (hF : ContMDiffAt (𝓡 m) (𝓡 n) 1 F y) (v : Eu m) :
    fderiv ℝ (e.1 ∘ F) y v =
      mfderiv (𝓡 n) (𝓡 N) e.1 (F y) (mfderiv (𝓡 m) (𝓡 n) F y v) := by
  have h := mfderiv_comp_apply y (e.2.1.mdifferentiable (by simp) (F y))
    (hF.mdifferentiableAt one_ne_zero) v
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- An embedding maps the tangent plane of `F` to the image of the derivative of `e ∘ F`. -/
private theorem image_tangentPlane {m N : ℕ} (e : EuclideanEmbedding n M N) {F : Eu m → M}
    {y : Eu m} (hF : ContMDiffAt (𝓡 m) (𝓡 n) 1 F y) :
    e.image (tangentPlane F y) = (fderiv ℝ (e.1 ∘ F) y).range := by
  ext w
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, fderiv_embedding_comp e hF v⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, (fderiv_embedding_comp e hF v).symm⟩

/-- The composition of an immersion with an embedding in Euclidean space is an immersion. -/
private theorem injective_fderiv_embedding_comp {m N : ℕ} (e : EuclideanEmbedding n M N)
    {F : Eu m → M} {y : Eu m} (hF : ContMDiffAt (𝓡 m) (𝓡 n) 1 F y)
    (hi : Function.Injective (mfderiv (𝓡 m) (𝓡 n) F y)) :
    Function.Injective (fderiv ℝ (e.1 ∘ F) y) := by
  intro v w hvw
  rw [fderiv_embedding_comp e hF, fderiv_embedding_comp e hF] at hvw
  exact hi (e.2.2.2 _ hvw)

/-- There is an embedding in Euclidean space. -/
private theorem exists_euclideanEmbedding (M : ClosedManifold n) :
    ∃ N, Nonempty (EuclideanEmbedding n M N) := by
  obtain ⟨N, e, he, hemb, hi⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  exact ⟨N, ⟨⟨e, he, hemb.injective, hi⟩⟩⟩

/-- **Tangent planes agree almost everywhere.** At almost every common point of two `C¹` immersions
of dimensions `p ≤ q` the dimensions and the tangent planes are the same. -/
private theorem ae_tangentPlane_eq {p q : ℕ} {F : Eu q → M} {G : Eu p → M} {H : Set (Eu q)}
    {K : Set (Eu p)} (hF : ∀ y ∈ H, ContMDiffAt (𝓡 q) (𝓡 n) 1 F y)
    (hFi : ∀ y ∈ H, Function.Injective (mfderiv (𝓡 q) (𝓡 n) F y))
    (hG : ∀ z ∈ K, ContMDiffAt (𝓡 p) (𝓡 n) 1 G z)
    (hGi : ∀ z ∈ K, Function.Injective (mfderiv (𝓡 p) (𝓡 n) G z)) :
    ∀ᵐ y : Eu q, y ∈ H → ∀ z ∈ K, F y = G z → p ≤ q →
      p = q ∧ tangentPlane F y = tangentPlane G z := by
  obtain ⟨N, ⟨e⟩⟩ := exists_euclideanEmbedding M
  have hnull := volume_transverse_eq_zero (fun y hy => contDiffAt_embedding_comp e (hF y hy))
    (fun z hz => contDiffAt_embedding_comp e (hG z hz))
    (fun z hz => injective_fderiv_embedding_comp e (hG z hz) (hGi z hz))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy hyH z hz hyz hpq
  have hle : (fderiv ℝ (e.1 ∘ F) y).range ≤ (fderiv ℝ (e.1 ∘ G) z).range := by
    by_contra h
    exact hy ⟨hyH, z, hz, congrArg e.1 hyz, h⟩
  have h1 : Module.finrank ℝ (fderiv ℝ (e.1 ∘ F) y).range = q := by
    have := LinearMap.finrank_range_of_inj
      (f := (fderiv ℝ (e.1 ∘ F) y).toLinearMap)
      (injective_fderiv_embedding_comp e (hF y hyH) (hFi y hyH))
    simpa using this
  have h2 : Module.finrank ℝ (fderiv ℝ (e.1 ∘ G) z).range = p := by
    have := LinearMap.finrank_range_of_inj
      (f := (fderiv ℝ (e.1 ∘ G) z).toLinearMap)
      (injective_fderiv_embedding_comp e (hG z hz) (hGi z hz))
    simpa using this
  have h3 := Submodule.finrank_mono hle
  rw [h1, h2] at h3
  have hpq' : p = q := le_antisymm hpq h3
  refine ⟨hpq', plane_eq_of_image_eq e (congrArg e.1 hyz) ?_⟩
  rw [image_tangentPlane e (hF y hyH), image_tangentPlane e (hG z hz)]
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [h1, h2, hpq'])

/-! ### Measurability -/

/-- The orthogonal projection onto the image of an injective linear map `D` is
`D (D* D)⁻¹ D*`. -/
private theorem starProjection_range_eq {m N : ℕ} (D : Eu m →L[ℝ] Eu N)
    (hD : Function.Injective D) :
    IsUnit (D.adjoint.comp D) ∧
      D.range.starProjection = D.comp ((Ring.inverse (D.adjoint.comp D)).comp D.adjoint) := by
  have hinj : Function.Injective (D.adjoint.comp D) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : inner ℝ (D v) (D v) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      change inner ℝ ((D.adjoint.comp D) v) v = 0
      rw [hv, inner_zero_left]
    exact (injective_iff_map_eq_zero D).1 hD v (inner_self_eq_zero.1 h1)
  have hunit : IsUnit (D.adjoint.comp D) := by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (D.adjoint.comp D).toLinearMap) hinj⟩
  refine ⟨hunit, ?_⟩
  ext1 v
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨_, rfl⟩ ?_
  rintro _ ⟨w, rfl⟩
  have h1 : D.adjoint (D (Ring.inverse (D.adjoint.comp D) (D.adjoint v))) = D.adjoint v := by
    have h2 := Ring.mul_inverse_cancel _ hunit
    exact congrArg (fun T : Eu m →L[ℝ] Eu m => T (D.adjoint v)) h2
  change inner ℝ (v - D (Ring.inverse (D.adjoint.comp D) (D.adjoint v))) (D w) = 0
  rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, h1, sub_self, inner_zero_left]

/-- The inverse in a complete normed ring is continuous at units. -/
private theorem continuousWithinAt_ringInverse {X R : Type*} [TopologicalSpace X] [NormedRing R]
    [HasSummableGeomSeries R] {f : X → R} {K : Set X} {x : X} (hf : ContinuousWithinAt f K x)
    (hx : IsUnit (f x)) : ContinuousWithinAt (fun x => Ring.inverse (f x)) K x := by
  obtain ⟨u, hu⟩ := hx
  have h1 : ContinuousAt Ring.inverse (f x) := hu ▸ NormedRing.inverse_continuousAt u
  exact h1.comp_continuousWithinAt hf

set_option synthInstance.maxHeartbeats 200000 in
/-- The orthogonal projection onto the image of an injective linear map depends continuously on the
map. -/
theorem continuousOn_starProjection_range {X : Type*} [TopologicalSpace X] {m N : ℕ}
    {D : X → Eu m →L[ℝ] Eu N} {K : Set X} (hD : ContinuousOn D K)
    (hi : ∀ x ∈ K, Function.Injective (D x)) :
    ContinuousOn (fun x => (D x).range.starProjection) K := by
  have hadj : ContinuousOn (fun x => (D x).adjoint) K :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Eu m) (F := Eu N)).continuous.comp_continuousOn hD
  have hinv : ContinuousOn (fun x => Ring.inverse ((D x).adjoint.comp (D x))) K := fun x hx =>
    continuousWithinAt_ringInverse ((hadj.clm_comp hD) x hx)
      (starProjection_range_eq (D x) (hi x hx)).1
  exact (hD.clm_comp (hinv.clm_comp hadj)).congr
    fun x hx => (starProjection_range_eq (D x) (hi x hx)).2

/-- The tangent plane of a `C¹` immersion depends continuously on the point. -/
theorem continuousOn_tangentPlane {m : ℕ} {F : Eu m → M} {K : Set (Eu m)}
    (hF : ∀ y ∈ K, ContMDiffAt (𝓡 m) (𝓡 n) 1 F y)
    (hi : ∀ y ∈ K, Function.Injective (mfderiv (𝓡 m) (𝓡 n) F y)) :
    ContinuousOn (tangentPlane F) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iInf_rng.2 fun N => continuous_iInf_rng.2 fun e => continuous_induced_rng.2 ?_
  have h1 : ContinuousOn (e.1 ∘ F) K := fun y hy =>
    (contDiffAt_embedding_comp e (hF y hy)).continuousAt.continuousWithinAt
  have h2 : ContinuousOn (fderiv ℝ (e.1 ∘ F)) K := fun y hy =>
    ((contDiffAt_embedding_comp e (hF y hy)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have h3 := continuousOn_starProjection_range h2
    fun y hy => injective_fderiv_embedding_comp e (hF y hy) (hi y hy)
  have h4 : ContinuousOn
      (fun y => (e.1 (F y), (e.image (tangentPlane F y)).starProjection)) K :=
    h1.prodMk (h3.congr fun y hy => by rw [image_tangentPlane e (hF y hy)])
  exact continuousOn_iff_continuous_domRestrict.1 h4

/-- The base point of a plane depends continuously on the plane. -/
theorem continuous_plane_pt : Continuous (fun P : Plane n M => P.pt) := by
  obtain ⟨N, e, he, hemb, hi⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  let e' : EuclideanEmbedding n M N := ⟨e, he, hemb.injective, hi⟩
  have h : Continuous (fun P : Plane n M => (e'.1 P.pt, (e'.image P).starProjection)) :=
    continuous_iff_le_induced.mpr (iInf_le_of_le N (iInf_le _ e'))
  exact hemb.isEmbedding.continuous_iff.mpr h.fst

/-- The points of a compact piece whose tangent planes lie in a given Borel set form a Borel set. -/
private theorem measurableSet_image_tangentPlane {m : ℕ} {F : Eu m → M} {K : Set (Eu m)}
    (hK : IsCompact K) (hKi : InjOn F K) (hF : ∀ y ∈ K, ContMDiffAt (𝓡 m) (𝓡 n) 1 F y)
    (hi : ∀ y ∈ K, Function.Injective (mfderiv (𝓡 m) (𝓡 n) F y)) {A : Set (Plane n M)}
    (hA : MeasurableSet A) : MeasurableSet (F '' (K ∩ tangentPlane F ⁻¹' A)) := by
  have h1 : MeasurableSet (K ∩ tangentPlane F ⁻¹' A) := by
    have h2 := (continuousOn_iff_continuous_domRestrict.1
      (continuousOn_tangentPlane hF hi)).measurable hA
    have h3 := hK.measurableSet.subtype_image h2
    have h4 : (Subtype.val '' (K.domRestrict (tangentPlane F) ⁻¹' A)) =
        K ∩ tangentPlane F ⁻¹' A := by
      ext y
      constructor
      · rintro ⟨⟨y, hy⟩, hyA, rfl⟩
        exact ⟨hy, hyA⟩
      · rintro ⟨hy, hyA⟩
        exact ⟨⟨y, hy⟩, hyA, rfl⟩
    rwa [h4] at h3
  exact h1.image_of_continuousOn_injOn
    (fun y hy => (hF y hy.1).continuousAt.continuousWithinAt) (hKi.mono inter_subset_left)

/-! ### Slices of integral varifolds -/

/-- Two Borel sets of planes have the same measure for a sum of pieces if they contain the same
tangent planes at almost all points of the pieces. -/
private theorem sum_pieceVarifold_congr (g : SymTensor n M) {m : ℕ} {F : ℕ → Eu m → M}
    {K : ℕ → Set (Eu m)} (hK : ∀ j, IsCompact (K j))
    (hF : ∀ j, ContinuousOn (tangentPlane (F j)) (K j)) {S T : Set (Plane n M)}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : ∀ j, ∀ᵐ y : Eu m, y ∈ K j → (tangentPlane (F j) y ∈ S ↔ tangentPlane (F j) y ∈ T)) :
    Measure.sum (fun j => pieceVarifold g (F j) (K j)) S =
      Measure.sum (fun j => pieceVarifold g (F j) (K j)) T := by
  rw [Measure.sum_apply _ hS, Measure.sum_apply _ hT]
  congr 1
  ext1 j
  change Measure.map (tangentPlane (F j)) _ S = Measure.map (tangentPlane (F j)) _ T
  have hm : AEMeasurable (tangentPlane (F j)) ((volume.restrict (K j)).withDensity
      fun y => ENNReal.ofReal (areaDensity g (F j) y)) :=
    ((hF j).aemeasurable (hK j).measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [Measure.map_apply_of_aemeasurable hm hS, Measure.map_apply_of_aemeasurable hm hT]
  refine measure_congr ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  filter_upwards [(ae_restrict_iff' (hK j).measurableSet).2 (h j)] with y hy
  exact propext hy

/-- For a Borel set `A` of planes and a dimension `d` there is a Borel set `B` of points such that
the weight of `B` is the measure of `A` for the varifolds of dimension `d` and zero for all
others. -/
theorem integralVarifold_borel_dimension_slice {g : SymTensor n M} {N : ℕ}
    (V : Fin N → Measure (Plane n M)) (m : Fin N → ℕ)
    (hV : ∀ a, IsIntegralVarifold (m a) g (V a))
    (A : Set (Plane n M)) (hA : MeasurableSet A) (d : ℕ) :
    ∃ B : Set M, MeasurableSet B ∧
      ∀ a, (V a).real {P | P.pt ∈ B} = if m a = d then (V a).real A else 0 := by
  classical
  choose _ F K hFK hVeq using hV
  have hK : ∀ a j, IsCompact (K a j) := fun a j => (hFK a j).1
  have hinj : ∀ a j, InjOn (F a j) (K a j) := fun a j => (hFK a j).2.1
  have hF : ∀ a j, ∀ y ∈ K a j, ContMDiffAt (𝓡 (m a)) (𝓡 n) 1 (F a j) y := by
    intro a j y hy
    obtain ⟨-, -, O, hO, hKO, hFO, -⟩ := hFK a j
    exact hFO.contMDiffAt (hO.mem_nhds (hKO hy))
  have hi : ∀ a j, ∀ y ∈ K a j, Function.Injective (mfderiv (𝓡 (m a)) (𝓡 n) (F a j) y) := by
    intro a j
    obtain ⟨-, -, O, -, -, -, h⟩ := hFK a j
    exact h
  have hT : ∀ a j, ContinuousOn (tangentPlane (F a j)) (K a j) := fun a j =>
    continuousOn_tangentPlane (hF a j) (hi a j)
  have hae : ∀ a i, ∀ᵐ y : Eu (m a), ∀ b j, y ∈ K a i → ∀ z ∈ K b j, F a i y = F b j z →
      m b ≤ m a → m b = m a ∧ tangentPlane (F a i) y = tangentPlane (F b j) z := fun a i =>
    ae_all_iff.2 fun b => ae_all_iff.2 fun j =>
      ae_tangentPlane_eq (hF a i) (hi a i) (hF b j) (hi b j)
  -- the points of `A` on the pieces of dimension `d`, without the pieces of smaller dimension
  let B : Set M :=
    (⋃ a, ⋃ (_ : m a = d), ⋃ j, F a j '' (K a j ∩ tangentPlane (F a j) ⁻¹' A)) \
      ⋃ b, ⋃ (_ : m b < d), ⋃ j, F b j '' K b j
  have hB : MeasurableSet B := by
    refine MeasurableSet.diff ?_ ?_
    · exact .iUnion fun a => .iUnion fun _ => .iUnion fun j =>
        measurableSet_image_tangentPlane (hK a j) (hinj a j) (hF a j) (hi a j) hA
    · exact .iUnion fun b => .iUnion fun _ => .iUnion fun j =>
        ((hK b j).image_of_continuousOn fun y hy =>
          (hF b j y hy).continuousAt.continuousWithinAt).measurableSet
  have hB' : MeasurableSet {P : Plane n M | P.pt ∈ B} := continuous_plane_pt.measurable hB
  refine ⟨B, hB, fun a => ?_⟩
  by_cases had : m a = d
  · rw [ite_eq_left had, measureReal_def, measureReal_def, hVeq a]
    congr 1
    refine sum_pieceVarifold_congr g (hK a) (hT a) hB' hA fun i => ?_
    filter_upwards [hae a i] with y hy hyK
    constructor
    · rintro ⟨hyB, -⟩
      simp only [mem_iUnion] at hyB
      obtain ⟨b, hb, j, z, ⟨hz, hzA⟩, hzy⟩ := hyB
      rw [(hy b j hyK z hz hzy.symm (hb.trans had.symm).le).2]
      exact hzA
    · intro hyA
      refine ⟨?_, fun hyB => ?_⟩
      · simp only [mem_iUnion]
        exact ⟨a, had, i, y, ⟨hyK, hyA⟩, rfl⟩
      · simp only [mem_iUnion] at hyB
        obtain ⟨b, hb, j, z, hz, hzy⟩ := hyB
        have := (hy b j hyK z hz hzy.symm (by omega)).1
        omega
  · rw [ite_eq_right had, measureReal_def, hVeq a, sum_pieceVarifold_congr g (hK a) (hT a) hB'
      MeasurableSet.empty fun i => ?_, measure_empty, ENNReal.toReal_zero]
    filter_upwards [hae a i] with y hy hyK
    refine iff_of_false ?_ (notMem_empty _)
    rintro ⟨hyB, hyB'⟩
    simp only [mem_iUnion] at hyB hyB'
    obtain ⟨b, hb, j, z, ⟨hz, -⟩, hzy⟩ := hyB
    rcases lt_or_gt_of_ne had with h | h
    · exact hyB' ⟨a, h, i, y, hyK, rfl⟩
    · have := (hy b j hyK z hz hzy.symm (by omega)).1
      omega

/-- **Weights determine varifolds.** Let `V a` be integral varifolds of dimensions `m a ≥ 1`. If
`∑ c_a m_a ‖V_a‖ = 0` for their weights, then `∑ c_a V_a = 0`. -/
theorem varifold_relation_of_weights {g : SymTensor n M} (hg : g ∈ Met n M) {N : ℕ}
    (V : Fin N → Measure (Plane n M)) (m : Fin N → ℕ) (c : Fin N → ℝ)
    (hV : ∀ a, 1 ≤ m a ∧ IsIntegralVarifold (m a) g (V a))
    (h : ∀ A : Set M, MeasurableSet A → ∑ a, c a * m a * (V a).real {P | P.pt ∈ A} = 0) :
    ∀ A : Set (Plane n M), MeasurableSet A → ∑ a, c a * (V a).real A = 0 := by
  classical
  have _ := hg -- the proof does not need that `g` is positive definite
  intro A hA
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image m)
    fun a _ => Finset.mem_image_of_mem m (Finset.mem_univ a)]
  refine Finset.sum_eq_zero fun d hd => ?_
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hd
  obtain ⟨B, hB, hBA⟩ := integralVarifold_borel_dimension_slice V m (fun a => (hV a).2) A hA (m b)
  have hpos : (m b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hV b).1)
  refine (mul_eq_zero.1 ?_).resolve_left hpos
  rw [← h B hB, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hBA a]
  split_ifs with hab
  · rw [hab]
    ring
  · ring

end DistinctAreas
