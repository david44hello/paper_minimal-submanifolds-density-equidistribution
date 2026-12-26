/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.Borel
public import DistinctAreas.Geometry.CurvePieces
public import DistinctAreas.Geometry.VariedVarifold

/-!
# Finite sums of elements of `S_m(g)`

A finite sum of varifolds in `S_m(g)` belongs to `S_m(g)`. For `m = 1` this holds because sums of
stationary integral varifolds are stationary and integral. For `m ≥ 2` the sum is the varifold of
the minimal immersion of the disjoint union.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

namespace Sums

/-! ### Sums of stationary varifolds -/

/-- A map that agrees with the identity does not change the area of a plane. -/
theorem planeJacobian_of_eq_id {g : SymTensor n M} (hg : g ∈ Met n M) {φ : M → M}
    (hφ : ∀ x, φ x = x) (P : Plane n M) : planeJacobian g φ P = 1 := by
  obtain rfl : φ = id := funext hφ
  have h1 : (planeGram g P).det ≠ 0 := (isUnit_planeGram_det hg P).ne_zero
  have h2 : planeJacobian g id P = √((planeGram g P).det / (planeGram g P).det) := by
    unfold planeJacobian planeGram
    rw [mfderiv_id]
    rfl
  rw [h2, div_self h1, Real.sqrt_one]

/-- For a smooth family `Φ s` with `Φ 0 = id` and a stationary varifold that is not zero, the area
factor of `Φ s` is integrable for all `s` near `0`: its integral is continuous at `s = 0` and equal
to the positive mass there, and the integral of a function that is not integrable is `0`. -/
theorem eventually_integrable {g : SymTensor n M} (hg : g ∈ Met n M) {V : Measure (Plane n M)}
    (h0 : V ≠ 0) (hV : IsStationary g V) {Φ : ℝ × M → M}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ) (hΦ0 : ∀ x, Φ (0, x) = x) :
    ∀ᶠ s in 𝓝 (0 : ℝ), Integrable (planeJacobian g fun x => Φ (s, x)) V := by
  have h1 := (hV.2 Φ hΦ hΦ0).continuousAt
  have h2 : ∫ P, planeJacobian g (fun x => Φ (0, x)) P ∂V = V.real univ := by
    simp only [planeJacobian_of_eq_id hg hΦ0, integral_const, smul_eq_mul, mul_one]
  have h3 : V.real univ ≠ 0 :=
    (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 h0) hV.1).ne'
  have h4 : ∫ P, planeJacobian g (fun x => Φ (0, x)) P ∂V ≠ 0 := by rwa [h2]
  filter_upwards [h1.eventually_ne h4] with s hs
  exact not_imp_comm.1 integral_undef hs

/-- The sum of two stationary varifolds that are not zero is stationary. -/
theorem isStationary_add {g : SymTensor n M} (hg : g ∈ Met n M) {V W : Measure (Plane n M)}
    (hV0 : V ≠ 0) (hW0 : W ≠ 0) (hV : IsStationary g V) (hW : IsStationary g W) :
    IsStationary g (V + W) := by
  refine ⟨?_, fun Φ hΦ hΦ0 => ?_⟩
  · rw [Measure.add_apply]
    exact ENNReal.add_ne_top.2 ⟨hV.1, hW.1⟩
  · have h1 := (hV.2 Φ hΦ hΦ0).add (hW.2 Φ hΦ hΦ0)
    rw [add_zero] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_integrable hg hV0 hV hΦ hΦ0,
      eventually_integrable hg hW0 hW hΦ hΦ0] with s h2 h3
    exact integral_add_measure h2 h3

/-! ### The disjoint union of two closed manifolds -/

section DisjointUnion

variable {m : ℕ} (S T : ClosedManifold m)

/-- The disjoint union of two closed manifolds of the same dimension. -/
noncomputable def union : ClosedManifold m where
  carrier := S.carrier ⊕ T.carrier

/-- The inclusion of the first part of a disjoint union. -/
def left : S → union S T := Sum.inl

/-- The inclusion of the second part of a disjoint union. -/
def right : T → union S T := Sum.inr

theorem contMDiff_left : ContMDiff (𝓡 m) (𝓡 m) ∞ (left S T) :=
  ContMDiff.inl (M := S.carrier) (M' := T.carrier)

theorem contMDiff_right : ContMDiff (𝓡 m) (𝓡 m) ∞ (right S T) :=
  ContMDiff.inr (M := S.carrier) (M' := T.carrier)

theorem hasMFDerivAt_left (x : S) :
    HasMFDerivAt (𝓡 m) (𝓡 m) (left S T) x (ContinuousLinearMap.id ℝ (Eu m)) :=
  hasMFDerivWithinAt_univ.1
    (hasMFDerivWithinAt_inl (I := 𝓡 m) (M := S.carrier) (M' := T.carrier) (q := x) (s := univ))

theorem hasMFDerivAt_right (x : T) :
    HasMFDerivAt (𝓡 m) (𝓡 m) (right S T) x (ContinuousLinearMap.id ℝ (Eu m)) :=
  hasMFDerivWithinAt_univ.1
    (hasMFDerivWithinAt_inr (I := 𝓡 m) (M := S.carrier) (M' := T.carrier) (q' := x) (t := univ))

/-- The chart of the disjoint union at a point of the first part. -/
theorem chartAt_left (p : S) :
    (chartAt (Eu m) (left S T p)).source = left S T '' (chartAt (Eu m) p).source ∧
    (∀ x, chartAt (Eu m) (left S T p) (left S T x) = chartAt (Eu m) p x) ∧
    ⇑(chartAt (Eu m) (left S T p)).symm = left S T ∘ (chartAt (Eu m) p).symm := by
  have h1 := ChartedSpace.sum_chartAt_inl (H := Eu m) (M' := T.carrier) (p : S.carrier)
  refine ⟨?_, fun x => sum_chartAt_inl_apply (H := Eu m) (M' := T.carrier), ?_⟩
  · exact (congrArg (fun e : OpenPartialHomeomorph (S.carrier ⊕ T.carrier) (Eu m) => e.source) h1)
  · exact (congrArg (fun e : OpenPartialHomeomorph (S.carrier ⊕ T.carrier) (Eu m) => ⇑e.symm) h1)

/-- The chart of the disjoint union at a point of the second part. -/
theorem chartAt_right (p : T) :
    (chartAt (Eu m) (right S T p)).source = right S T '' (chartAt (Eu m) p).source ∧
    (∀ x, chartAt (Eu m) (right S T p) (right S T x) = chartAt (Eu m) p x) ∧
    ⇑(chartAt (Eu m) (right S T p)).symm = right S T ∘ (chartAt (Eu m) p).symm := by
  have h1 := ChartedSpace.sum_chartAt_inr (H := Eu m) (M := S.carrier) (p : T.carrier)
  refine ⟨?_, fun x => sum_chartAt_inr_apply (H := Eu m) (M := S.carrier), ?_⟩
  · exact (congrArg (fun e : OpenPartialHomeomorph (S.carrier ⊕ T.carrier) (Eu m) => e.source) h1)
  · exact (congrArg (fun e : OpenPartialHomeomorph (S.carrier ⊕ T.carrier) (Eu m) => ⇑e.symm) h1)

variable {S T}

/-- The area formula in a chart of a manifold `U` that comes from a chart of a manifold `S` by an
injective map `j : S → U`. -/
theorem area_chart_of_inclusion (g : SymTensor n M) {S U : ClosedManifold m} {j : S → U}
    (hj : ContMDiff (𝓡 m) (𝓡 m) ∞ j) {F : U → M} (hF : ContMDiff (𝓡 m) (𝓡 n) ∞ F) (p : S)
    (h1 : (chartAt (Eu m) (j p)).source = j '' (chartAt (Eu m) p).source)
    (h2 : ∀ x, chartAt (Eu m) (j p) (j x) = chartAt (Eu m) p x)
    (h3 : ⇑(chartAt (Eu m) (j p)).symm = j ∘ (chartAt (Eu m) p).symm)
    (hinj : Function.Injective j)
    {A : Set U} (hA : MeasurableSet A) (hAp : A ⊆ (chartAt (Eu m) (j p)).source) :
    (areaMeasure g S (F ∘ j)).map j A = ∫⁻ y in chartAt (Eu m) (j p) '' A,
      ENNReal.ofReal (areaDensity g (F ∘ (chartAt (Eu m) (j p)).symm) y) := by
  have h4 : j ⁻¹' A ⊆ (chartAt (Eu m) p).source := fun x hx => by
    have h5 := hAp hx
    rw [h1] at h5
    obtain ⟨z, hz, hzx⟩ := h5
    rwa [← hinj hzx]
  have h6 : chartAt (Eu m) (j p) '' A = chartAt (Eu m) p '' (j ⁻¹' A) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h7 := hAp hu
      rw [h1] at h7
      obtain ⟨x, -, rfl⟩ := h7
      exact ⟨x, hu, (h2 x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨j x, hx, h2 x⟩
  rw [Measure.map_apply hj.continuous.measurable hA, h6, h3,
    isAreaMeasure_areaMeasure g S (hF.comp hj) p _ (hj.continuous.measurable hA) h4]
  rfl

/-- **The area measure of a map on a disjoint union** is the sum of the images of the area measures
of the two restrictions. -/
theorem areaMeasure_union (g : SymTensor n M) {F : union S T → M}
    (hF : ContMDiff (𝓡 m) (𝓡 n) ∞ F) :
    areaMeasure g (union S T) F = (areaMeasure g S (F ∘ left S T)).map (left S T) +
      (areaMeasure g T (F ∘ right S T)).map (right S T) := by
  refine isAreaMeasure_unique g _ (isAreaMeasure_areaMeasure g _ hF) fun p A hA hAp => ?_
  rw [Measure.add_apply]
  rcases p with p | p
  · obtain ⟨h1, h2, h3⟩ := chartAt_left S T p
    have h4 : right S T ⁻¹' A = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have h5 : right S T x ∈ (chartAt (Eu m) (left S T p)).source := hAp hx
      rw [h1] at h5
      obtain ⟨z, -, hz⟩ := h5
      exact Sum.inl_ne_inr hz
    rw [Measure.map_apply (contMDiff_right S T).continuous.measurable hA, h4, measure_empty,
      add_zero]
    exact area_chart_of_inclusion g (contMDiff_left S T) hF p h1 h2 h3 Sum.inl_injective hA hAp
  · obtain ⟨h1, h2, h3⟩ := chartAt_right S T p
    have h4 : left S T ⁻¹' A = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have h5 : left S T x ∈ (chartAt (Eu m) (right S T p)).source := hAp hx
      rw [h1] at h5
      obtain ⟨z, -, hz⟩ := h5
      exact Sum.inr_ne_inl hz
    rw [Measure.map_apply (contMDiff_left S T).continuous.measurable hA, h4, measure_empty,
      zero_add]
    exact area_chart_of_inclusion g (contMDiff_right S T) hF p h1 h2 h3 Sum.inr_injective hA hAp

/-- The area of a map on a disjoint union is the sum of the areas of the two restrictions. -/
theorem area_union (g : SymTensor n M) {F : union S T → M} (hF : ContMDiff (𝓡 m) (𝓡 n) ∞ F) :
    (areaMeasure g (union S T) F).real univ = (areaMeasure g S (F ∘ left S T)).real univ +
      (areaMeasure g T (F ∘ right S T)).real univ := by
  simp only [measureReal_def]
  rw [areaMeasure_union g hF, Measure.add_apply,
    Measure.map_apply (contMDiff_left S T).continuous.measurable MeasurableSet.univ,
    Measure.map_apply (contMDiff_right S T).continuous.measurable MeasurableSet.univ,
    preimage_univ, preimage_univ]
  exact ENNReal.toReal_add (areaMeasure_univ_ne_top g S (hF.comp (contMDiff_left S T)))
    (areaMeasure_univ_ne_top g T (hF.comp (contMDiff_right S T)))

/-- The derivative of the restriction to the first part. -/
theorem mfderiv_comp_left {F : union S T → M} (hF : ContMDiff (𝓡 m) (𝓡 n) ∞ F) (x : S) :
    (mfderiv (𝓡 m) (𝓡 n) (F ∘ left S T) x : Eu m →L[ℝ] Eu n) =
      mfderiv (𝓡 m) (𝓡 n) F (left S T x) :=
  ((hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp x (hasMFDerivAt_left S T x)).mfderiv

/-- The derivative of the restriction to the second part. -/
theorem mfderiv_comp_right {F : union S T → M} (hF : ContMDiff (𝓡 m) (𝓡 n) ∞ F) (x : T) :
    (mfderiv (𝓡 m) (𝓡 n) (F ∘ right S T) x : Eu m →L[ℝ] Eu n) =
      mfderiv (𝓡 m) (𝓡 n) F (right S T x) :=
  ((hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp x (hasMFDerivAt_right S T x)).mfderiv

/-- **The varifold of an immersion of a disjoint union** is the sum of the varifolds of the two
restrictions. -/
theorem immersedVarifold_union (g : SymTensor n M) {F : union S T → M}
    (hF : ContMDiff (𝓡 m) (𝓡 n) ∞ F) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) F x)) :
    immersedVarifold g (union S T) F =
      immersedVarifold g S (F ∘ left S T) + immersedVarifold g T (F ∘ right S T) := by
  have h1 := measurable_tangentPlane hF hi
  have h2 : (fun x : S => (⟨(F ∘ left S T) x,
      (mfderiv (𝓡 m) (𝓡 n) (F ∘ left S T) x).range⟩ : Plane n M)) =
      (fun x => (⟨F x, (mfderiv (𝓡 m) (𝓡 n) F x).range⟩ : Plane n M)) ∘ left S T :=
    funext fun x => congrArg (fun L : Eu m →L[ℝ] Eu n => (⟨F (left S T x), L.range⟩ : Plane n M))
      (mfderiv_comp_left hF x)
  have h3 : (fun x : T => (⟨(F ∘ right S T) x,
      (mfderiv (𝓡 m) (𝓡 n) (F ∘ right S T) x).range⟩ : Plane n M)) =
      (fun x => (⟨F x, (mfderiv (𝓡 m) (𝓡 n) F x).range⟩ : Plane n M)) ∘ right S T :=
    funext fun x => congrArg (fun L : Eu m →L[ℝ] Eu n => (⟨F (right S T x), L.range⟩ : Plane n M))
      (mfderiv_comp_right hF x)
  unfold immersedVarifold
  rw [areaMeasure_union g hF, Measure.map_add _ _ h1, h2, h3,
    Measure.map_map h1 (contMDiff_left S T).continuous.measurable,
    Measure.map_map h1 (contMDiff_right S T).continuous.measurable]

/-- The map on a disjoint union that is given by a map on each part. -/
def glue (f : S → M) (h : T → M) : union S T → M := Sum.elim f h

theorem contMDiff_glue {f : S → M} {h : T → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hh : ContMDiff (𝓡 m) (𝓡 n) ∞ h) : ContMDiff (𝓡 m) (𝓡 n) ∞ (glue f h) :=
  ContMDiff.sumElim (M := S.carrier) (M' := T.carrier) hf hh

/-- **Two minimal immersions give a minimal immersion of the disjoint union.** -/
theorem isMinimalImmersion_glue {g : SymTensor n M} {f : S → M} {h : T → M}
    (hf : IsMinimalImmersion g S f) (hh : IsMinimalImmersion g T h) :
    IsMinimalImmersion g (union S T) (glue f h) := by
  have hs := contMDiff_glue hf.smooth hh.smooth
  refine ⟨hs, ?_, fun F hF hF0 => ?_⟩
  · rintro (x | x)
    · have h1 := hf.immersion x
      exact (congrArg (fun L : Eu m →L[ℝ] Eu n => Function.Injective L)
        (mfderiv_comp_left hs x)).mp h1
    · have h1 := hh.immersion x
      exact (congrArg (fun L : Eu m →L[ℝ] Eu n => Function.Injective L)
        (mfderiv_comp_right hs x)).mp h1
  · have h1 := hf.critical (fun q => F (q.1, left S T q.2))
      (hF.comp (contMDiff_fst.prodMk ((contMDiff_left S T).comp contMDiff_snd)))
      fun x => hF0 (left S T x)
    have h2 := hh.critical (fun q => F (q.1, right S T q.2))
      (hF.comp (contMDiff_fst.prodMk ((contMDiff_right S T).comp contMDiff_snd)))
      fun x => hF0 (right S T x)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact area_union g (hF.comp (contMDiff_const.prodMk contMDiff_id))

end DisjointUnion

end Sums

/-- The sum of two elements of `S_m(g)` belongs to `S_m(g)`. -/
theorem add_mem_stationaryClass {g : SymTensor n M} (hg : g ∈ Met n M) {m : ℕ} (hm : 1 ≤ m)
    {V W : Measure (Plane n M)} (hV : V ∈ stationaryClass g m) (hW : W ∈ stationaryClass g m) :
    V + W ∈ stationaryClass g m := by
  by_cases h1 : m = 1
  · subst h1
    simp only [stationaryClass, ite_eq_left, Set.mem_ofPred_eq] at hV hW ⊢
    refine ⟨fun h0 => hV.1 ?_, IsIntegralVarifold.add hV.2.1 hW.2.1,
      Sums.isStationary_add hg hV.1 hW.1 hV.2.2 hW.2.2⟩
    refine Measure.measure_univ_eq_zero.1 ?_
    have h2 : (V + W) univ = 0 := by rw [h0]; rfl
    rw [Measure.add_apply] at h2
    exact (add_eq_zero.1 h2).1
  · simp only [stationaryClass, ite_eq_right h1, Set.mem_ofPred_eq] at hV hW ⊢
    obtain ⟨S, f, hf, rfl⟩ := hV
    obtain ⟨T, h, hh, rfl⟩ := hW
    have h2 := Sums.isMinimalImmersion_glue hf hh
    exact ⟨Sums.union S T, Sums.glue f h, h2,
      (Sums.immersedVarifold_union g h2.smooth h2.immersion).symm⟩

/-- A finite sum of elements of `S_m(g)` with at least one summand belongs to `S_m(g)`. -/
theorem sum_mem_stationaryClass {g : SymTensor n M} (hg : g ∈ Met n M) {m : ℕ} (hm : 1 ≤ m) {N : ℕ}
    (hN : 1 ≤ N) {V : Fin N → Measure (Plane n M)} (hV : ∀ a, V a ∈ stationaryClass g m) :
    ∑ a, V a ∈ stationaryClass g m := by
  induction N, hN using Nat.le_induction with
  | base => simpa using hV 0
  | succ N hN ih =>
    rw [Fin.sum_univ_castSucc]
    exact add_mem_stationaryClass hg hm (ih fun a => hV a.castSucc) (hV (Fin.last N))

/-- An element of `S_m(g)` has a finite and positive mass. -/
theorem mass_pos_of_mem_stationaryClass {g : SymTensor n M} (hg : g ∈ Met n M) {m : ℕ} (hm : 1 ≤ m)
    {V : Measure (Plane n M)} (hV : V ∈ stationaryClass g m) : 0 < V univ ∧ V univ ≠ ⊤ := by
  refine ⟨?_, (isIntegralVarifold_of_mem hV).1⟩
  by_cases h1 : m = 1
  · subst h1
    simp only [stationaryClass, ite_eq_left, Set.mem_ofPred_eq] at hV
    exact pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2 hV.1)
  · simp only [stationaryClass, ite_eq_right h1, Set.mem_ofPred_eq] at hV
    obtain ⟨S, f, hf, rfl⟩ := hV
    unfold immersedVarifold
    rw [Measure.map_apply (measurable_tangentPlane hf.smooth hf.immersion) MeasurableSet.univ,
      preimage_univ]
    exact (ENNReal.toReal_pos_iff.1 (area_pos_of_immersion hg hf.smooth hf.immersion)).1

end DistinctAreas
