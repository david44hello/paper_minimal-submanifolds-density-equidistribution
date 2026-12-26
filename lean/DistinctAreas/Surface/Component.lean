/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.VolChart
public import DistinctAreas.Inputs.Laplace

/-!
# The Laplace equation on a connected component

An open and closed part of a closed manifold is a closed manifold with the restricted metric and the
restricted volume. So the Laplace equation can be solved on every connected component.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter TopologicalSpace

set_option linter.unusedSectionVars false

namespace DistinctAreas

variable {m : ℕ} {S : ClosedManifold m}

section Part

/-- A nonempty open and closed part of a closed manifold, as a closed manifold. -/
noncomputable def part (S : ClosedManifold m) (U : Opens S) (hU : IsClosed (U : Set S))
    (hne : (U : Set S).Nonempty) : ClosedManifold m :=
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  haveI : Nonempty U := hne.to_subtype
  { carrier := U }

variable (U : Opens S) (hU : IsClosed (U : Set S)) (hne : (U : Set S).Nonempty)

/-- The inclusion of the part. -/
def incl : part S U hU hne → S := fun x : U => x.1

/-- The inclusion of the part is an open embedding. -/
theorem isOpenEmbedding_incl : Topology.IsOpenEmbedding (incl U hU hne) :=
  U.2.isOpenEmbedding_subtypeVal

theorem range_incl : range (incl U hU hne) = U := Subtype.range_coe

/-- The inclusion of the part is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡 m) (𝓡 m) ∞ (incl U hU hne) :=
  contMDiff_subtype_val (U := U)

/-- The charts of the part are restrictions of the charts of `S`. -/
theorem chartAt_part (p : part S U hU hne) :
    (chartAt (Eu m) p).source = incl U hU hne ⁻¹' (chartAt (Eu m) (incl U hU hne p)).source ∧
    (∀ x, chartAt (Eu m) p x = chartAt (Eu m) (incl U hU hne p) (incl U hU hne x)) ∧
    (chartAt (Eu m) p).target ⊆ (chartAt (Eu m) (incl U hU hne p)).target ∧
    ∀ y ∈ (chartAt (Eu m) p).target,
      incl U hU hne ((chartAt (Eu m) p).symm y) = (chartAt (Eu m) (incl U hU hne p)).symm y := by
  let q : U := p
  exact ⟨(chartAt (Eu m) q.1).subtypeRestr_source ⟨q⟩, fun x => rfl, fun y hy => hy.1,
    fun y hy => (chartAt (Eu m) q.1).subtypeRestr_symm_apply ⟨q⟩ hy⟩

/-- The derivative of the inclusion is the identity. -/
theorem hasMFDerivAt_incl (x : part S U hU hne) :
    HasMFDerivAt (𝓡 m) (𝓡 m) (incl U hU hne) x (ContinuousLinearMap.id ℝ (Eu m)) := by
  refine ⟨(contMDiff_incl U hU hne).continuous.continuousAt, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := chartAt_part U hU hne x
  have h5 : writtenInExtChartAt (𝓡 m) (𝓡 m) x (incl U hU hne)
      =ᶠ[𝓝 (extChartAt (𝓡 m) x x)] id := by
    have h6 : (chartAt (Eu m) x).target ∈ 𝓝 (extChartAt (𝓡 m) x x) :=
      (chartAt (Eu m) x).open_target.mem_nhds (mem_chart_target _ x)
    filter_upwards [h6] with y hy
    change chartAt (Eu m) (incl U hU hne x) (incl U hU hne ((chartAt (Eu m) x).symm y)) = y
    rw [h4 y hy, (chartAt (Eu m) (incl U hU hne x)).right_inv (h3 hy)]
  exact ((hasFDerivAt_id _).congr_of_eventuallyEq h5).hasFDerivWithinAt

/-- The derivative of a restricted function. -/
theorem mfderiv_comp_incl (w : C^∞⟮𝓡 m, S; 𝓘(ℝ), ℝ⟯) (x : part S U hU hne) (v : Eu m) :
    mfderiv (𝓡 m) 𝓘(ℝ) (w ∘ incl U hU hne) x v = mfderiv (𝓡 m) 𝓘(ℝ) w (incl U hU hne x) v := by
  have h1 : MDifferentiableAt (𝓡 m) 𝓘(ℝ) w (incl U hU hne x) :=
    (w.contMDiff _).mdifferentiableAt (by simp)
  have h2 := (h1.hasMFDerivAt.comp x (hasMFDerivAt_incl U hU hne x)).mfderiv
  exact congrArg (fun L : Eu m →L[ℝ] ℝ => L v) h2

/-- The derivative of the inverse chart of the part. -/
theorem chartD_part (p : part S U hU hne) {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target) :
    chartD p y = chartD (incl U hU hne p) y := by
  obtain ⟨h1, h2, h3, h4⟩ := chartAt_part U hU hne p
  have h5 : MDifferentiableAt (𝓡 m) (𝓡 m) (chartAt (Eu m) p).symm y :=
    (mdifferentiable_chart (I := 𝓡 m) p).symm.mdifferentiableAt hy
  have h6 := ((hasMFDerivAt_incl U hU hne ((chartAt (Eu m) p).symm y)).comp y
    h5.hasMFDerivAt).mfderiv
  have h7 : incl U hU hne ∘ (chartAt (Eu m) p).symm =ᶠ[𝓝 y]
      (chartAt (Eu m) (incl U hU hne p)).symm := by
    filter_upwards [(chartAt (Eu m) p).open_target.mem_nhds hy] with z hz using h4 z hz
  rw [h7.mfderiv_eq] at h6
  exact h6.symm

/-- The restriction of a tensor. -/
theorem exists_restrict (h : SymTensor m S) :
    ∃ h' : SymTensor m (part S U hU hne), ∀ x, form h' x = form h (incl U hU hne x) := by
  have h1 := (contMDiff_section_iff (M := part S U hU hne)
    fun _ x => form h (incl U hU hne x)).2 fun p => by
      obtain ⟨h1, h2, h3, h4⟩ := chartAt_part U hU hne p
      have h5 : ContDiffOn ℝ ∞ (fun z : ℝ × Eu m => SymTensor.coord h (incl U hU hne p) z.2)
          (univ ×ˢ (chartAt (Eu m) p).target) :=
        (isRep_symTensor.smooth h (incl U hU hne p)).comp contDiffOn_snd fun z hz => h3 hz.2
      refine h5.congr fun z hz => ?_
      rw [coord_eq, ← h4 z.2 hz.2, ← chartD_part U hU hne p hz.2]
  exact ⟨⟨⟨fun x => form h (incl U hU hne x),
    h1.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)⟩,
    fun x v w => h.2 (incl U hU hne x) v w⟩, fun x => rfl⟩

variable {U hU hne} {h : SymTensor m S} {h' : SymTensor m (part S U hU hne)}

/-- The restriction of a Riemannian metric is a Riemannian metric. -/
theorem mem_met_of_restrict (hh : h ∈ Met m S)
    (H : ∀ x, form h' x = form h (incl U hU hne x)) : h' ∈ Met m (part S U hU hne) := by
  intro x v hv
  change 0 < form h' x v v
  rw [H]
  exact hh _ v hv

theorem chartGram_restrict (H : ∀ x, form h' x = form h (incl U hU hne x))
    (p : part S U hU hne) {y : Eu m} (hy : y ∈ (chartAt (Eu m) p).target) :
    chartGram h' p y = chartGram h (incl U hU hne p) y := by
  obtain ⟨-, -, -, h4⟩ := chartAt_part U hU hne p
  unfold chartGram
  simp only [coord_eq, H]
  rw [h4 y hy, chartD_part U hU hne p hy]

/-- **The volume of the part** is the restricted volume. -/
theorem areaMeasure_restrict (H : ∀ x, form h' x = form h (incl U hU hne x)) :
    areaMeasure h' (part S U hU hne) id =
      (areaMeasure h S id).comap (incl U hU hne) := by
  have hemb : MeasurableEmbedding (incl U hU hne) :=
    (isOpenEmbedding_incl U hU hne).measurableEmbedding
  refine (existsUnique_isAreaMeasure h' (part S U hU hne) contMDiff_id).unique
    (isAreaMeasure_areaMeasure h' (part S U hU hne) contMDiff_id) fun p A hA hAp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := chartAt_part U hU hne p
  have h5 : incl U hU hne '' A ⊆ (chartAt (Eu m) (incl U hU hne p)).source := by
    rintro _ ⟨x, hx, rfl⟩
    have := hAp hx
    rwa [h1] at this
  have h6 : chartAt (Eu m) (incl U hU hne p) '' (incl U hU hne '' A) = chartAt (Eu m) p '' A := by
    rw [image_image]
    exact image_congr fun x _ => (h2 x).symm
  have hAt : chartAt (Eu m) p '' A ⊆ (chartAt (Eu m) p).target := by
    rintro _ ⟨x, hx, rfl⟩; exact (chartAt (Eu m) p).map_source (hAp hx)
  have h7 : MeasurableSet (chartAt (Eu m) p '' A) := by
    have h8 : chartAt (Eu m) p '' A = (chartAt (Eu m) p).target ∩
        (chartAt (Eu m) p).symm ⁻¹' A := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(chartAt (Eu m) p).map_source (hAp hx), by
          rw [mem_preimage, (chartAt (Eu m) p).left_inv (hAp hx)]; exact hx⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨_, hy2, (chartAt (Eu m) p).right_inv hy1⟩
    have h9 : Measurable fun y : (chartAt (Eu m) p).target => (chartAt (Eu m) p).symm y.1 :=
      ((chartAt (Eu m) p).continuousOn_symm.comp_continuous continuous_subtype_val
        fun y => y.2).measurable
    have h10 := (chartAt (Eu m) p).open_target.measurableSet.subtype_image (h9 hA)
    rw [h8]
    convert h10 using 1
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩; exact ⟨⟨y, hy1⟩, hy2, rfl⟩
    · rintro ⟨⟨z, hz⟩, hz2, rfl⟩; exact ⟨hz, hz2⟩
  rw [hemb.comap_apply, areaMeasure_chart h _ (hemb.measurableSet_image.2 hA) h5, h6]
  refine setLIntegral_congr_fun h7 fun y hy => ?_
  have h10 : volDensity h (incl U hU hne p) y = volDensity h' p y := by
    unfold volDensity
    rw [chartGram_restrict H p (hAt hy)]
  exact congrArg ENNReal.ofReal h10

/-- Integrals over the part. -/
theorem integral_part (H : ∀ x, form h' x = form h (incl U hU hne x)) (g : S → ℝ) :
    ∫ x, g (incl U hU hne x) ∂(areaMeasure h' (part S U hU hne) id) =
      ∫ x in (U : Set S), g x ∂(areaMeasure h S id) := by
  have hemb : MeasurableEmbedding (incl U hU hne) :=
    (isOpenEmbedding_incl U hU hne).measurableEmbedding
  rw [areaMeasure_restrict H, ← hemb.integral_map, hemb.map_comap, range_incl]

end Part

theorem covectorInner_zero_left (h : SymTensor m S) (x : S) (b : TangentSpace (𝓡 m) x →L[ℝ] ℝ) :
    covectorInner h x 0 b = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    mul_eq_zero_of_left (mul_eq_zero_of_right _ rfl) _

/-- **The Laplace equation on a component.** Let `h` be a Riemannian metric on the closed manifold
`S` of dimension `m ≥ 1`, let `U` be a connected open and closed set, and `f` a smooth function that
vanishes outside of `U` and has mean value zero. Then the Laplace equation with the right-hand side
`f` has a smooth solution. The solvability on closed connected manifolds is a hypothesis. -/
theorem exists_solution_part (hL : LaplaceSolvability) (hm : 1 ≤ m) {h : SymTensor m S}
    (hh : h ∈ Met m S) (U : Opens S) (hU : IsClosed (U : Set S)) (hc : IsConnected (U : Set S))
    (f : SmoothFun m S) (hf : ∀ x, x ∉ U → f x = 0)
    (h0 : ∫ x in (U : Set S), f x ∂(areaMeasure h S id) = 0) :
    ∃ u : SmoothFun m S, ∀ v : SmoothFun m S,
      ∫ x, covectorInner h x (mfderiv (𝓡 m) 𝓘(ℝ) u x) (mfderiv (𝓡 m) 𝓘(ℝ) v x)
        ∂(areaMeasure h S id) = ∫ x, f x * v x ∂(areaMeasure h S id) := by
  classical
  have hne := hc.nonempty
  set i := incl U hU hne with hi
  obtain ⟨h', H⟩ := exists_restrict U hU hne h
  have hconn : ConnectedSpace (part S U hU hne) := isConnected_iff_connectedSpace.1 hc
  let r : SmoothFun m S → SmoothFun m (part S U hU hne) := fun w =>
    ⟨w ∘ i, w.contMDiff.comp (contMDiff_incl U hU hne)⟩
  obtain ⟨u', hu'⟩ := hL m (part S U hU hne) hm hconn h' (mem_met_of_restrict hh H) (r f)
    ((integral_part H f).trans h0)
  -- the extension by zero
  let u₀ : S → ℝ := fun x => if hx : x ∈ U then u' (⟨x, hx⟩ : U) else 0
  have hu₀ : ∀ x : part S U hU hne, u₀ (i x) = u' x := by
    intro x
    have hx : i x ∈ U := (x : U).2
    change (if hx : i x ∈ U then u' (⟨i x, hx⟩ : U) else 0) = _
    rw [dite_eq_left hx]
    rfl
  have hu₀s : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ u₀ := by
    intro x
    by_cases hx : x ∈ U
    · have h1 : ContMDiffAt (𝓡 m) 𝓘(ℝ) ∞ (fun z : U => u₀ z) ⟨x, hx⟩ := by
        have h2 : (fun z : U => u₀ z) = u' := funext fun z => hu₀ z
        rw [h2]
        exact u'.contMDiff _
      exact contMDiffAt_subtype_iff.1 h1
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hU.isOpen_compl.mem_nhds hx] with z hz
      exact dite_eq_right hz
  let u : SmoothFun m S := ⟨u₀, hu₀s⟩
  refine ⟨u, fun v => ?_⟩
  have e1 : ∫ x, covectorInner h x (mfderiv (𝓡 m) 𝓘(ℝ) u x) (mfderiv (𝓡 m) 𝓘(ℝ) v x)
      ∂(areaMeasure h S id) = ∫ x in (U : Set S), covectorInner h x (mfderiv (𝓡 m) 𝓘(ℝ) u x)
        (mfderiv (𝓡 m) 𝓘(ℝ) v x) ∂(areaMeasure h S id) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have h1 : (u : S → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hU.isOpen_compl.mem_nhds hx] with z hz
      exact dite_eq_right hz
    have h2 : mfderiv (𝓡 m) 𝓘(ℝ) u x = 0 := by
      refine (h1.mfderiv_eq (I := 𝓡 m) (I' := 𝓘(ℝ))).trans ?_
      rw [mfderiv_const]
      exact ContinuousLinearMap.comp_zero _
    rw [h2]
    exact covectorInner_zero_left h x _
  have e2 : ∫ x, f x * v x ∂(areaMeasure h S id) =
      ∫ x in (U : Set S), f x * v x ∂(areaMeasure h S id) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [hf x hx, zero_mul]
  rw [e1, e2, ← integral_part H, ← integral_part H]
  refine Eq.trans ?_ (hu' (r v))
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h3 : (u' : part S U hU hne → ℝ) = u ∘ i := funext fun x => (hu₀ x).symm
  have h4 : ∀ (w : SmoothFun m S) (j : Eu m), mfderiv (𝓡 m) 𝓘(ℝ) w (i x) j =
      mfderiv (𝓡 m) 𝓘(ℝ) (w ∘ i) x j := fun w j => (mfderiv_comp_incl U hU hne w x j).symm
  have h5 : (gram h' x fun l : Fin m => (stdE l : Eu m)) =
      gram h (i x) fun l : Fin m => (stdE l : Eu m) := by
    ext a b
    exact congrArg (fun b' : Bil m => b' (stdE a) (stdE b)) (H x)
  change covectorInner h (i x) (mfderiv (𝓡 m) 𝓘(ℝ) u (i x)) (mfderiv (𝓡 m) 𝓘(ℝ) v (i x)) =
    covectorInner h' x (mfderiv (𝓡 m) 𝓘(ℝ) u' x) (mfderiv (𝓡 m) 𝓘(ℝ) (v ∘ i) x)
  rw [h3]
  unfold covectorInner
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h6 := h4 u (stdE a)
  have h7 := h4 v (stdE b)
  have h8 := congrArg (fun G : Matrix (Fin m) (Fin m) ℝ => G⁻¹ a b) h5
  exact congrArg₂ (fun s t : ℝ => s * t) (congrArg₂ (fun s t : ℝ => s * t) h8.symm h6) h7

end DistinctAreas
