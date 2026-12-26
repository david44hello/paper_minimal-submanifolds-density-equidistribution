/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.Weights

/-!
# Smooth functions determine a relation between weights

A linear relation between the integrals of all smooth functions with respect to the weights of
finitely many varifolds is a relation between the weights of all Borel sets.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- The weight of a closed set is the limit of the integrals of the powers of a smooth function that
is `1` exactly on this set. -/
private theorem tendsto_integral_pow {f : M → ℝ} (hf : Continuous f)
    (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) {C : Set M} (hC : IsClosed C)
    (hfC : ∀ x, x ∈ C ↔ f x = 1) (V : Measure (Plane n M))
    [IsFiniteMeasure V] :
    Tendsto (fun k : ℕ => ∫ P, f P.pt ^ k ∂V) atTop (𝓝 (V.real {P | P.pt ∈ C})) := by
  classical
  have hpt := continuous_plane_pt (n := n) (M := M)
  have hm : MeasurableSet {P : Plane n M | P.pt ∈ C} := (hC.preimage hpt).measurableSet
  have h1 : V.real {P | P.pt ∈ C} =
      ∫ P, ({P : Plane n M | P.pt ∈ C}.indicator (fun _ => (1 : ℝ)) P) ∂V := by
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  rw [h1]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun k => ((hf.comp hpt).pow k).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun P => ?_) (Eventually.of_forall fun P => ?_)
  · rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (hf01 P.pt).1]
    exact pow_le_one₀ (hf01 P.pt).1 (hf01 P.pt).2
  · by_cases hP : P.pt ∈ C
    · rw [indicator_of_mem (show P ∈ {P : Plane n M | P.pt ∈ C} from hP)]
      simp only [(hfC P.pt).1 hP, one_pow]
      exact tendsto_const_nhds
    · rw [indicator_of_notMem (show P ∉ {P : Plane n M | P.pt ∈ C} from hP)]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (hf01 P.pt).1
        (lt_of_le_of_ne (hf01 P.pt).2 fun h => hP ((hfC P.pt).2 h))

/-- **A relation for smooth functions is a relation for the weights.** If finitely many finite
measures on the space of planes satisfy `∑ b_a ∫ φ dV_a = 0` for all smooth functions `φ` on `M`,
then `∑ b_a ‖V_a‖ (A) = 0` for all Borel sets `A` of `M`. -/
theorem weight_relation_of_smooth {N : ℕ} (V : Fin N → Measure (Plane n M))
    [∀ a, IsFiniteMeasure (V a)] (b : Fin N → ℝ)
    (h : ∀ φ : SmoothFun n M, ∑ a, b a * ∫ P, φ P.pt ∂(V a) = 0) :
    ∀ A : Set M, MeasurableSet A → ∑ a, b a * (V a).real {P | P.pt ∈ A} = 0 := by
  have hpt := continuous_plane_pt (n := n) (M := M)
  have hpre : ∀ A : Set M, MeasurableSet A → MeasurableSet {P : Plane n M | P.pt ∈ A} :=
    fun A hA => hpt.measurable hA
  have hclosed : ∀ C : Set M, IsClosed C → ∑ a, b a * (V a).real {P | P.pt ∈ C} = 0 := by
    intro C hC
    obtain ⟨f, hf, hf01, -, hfC⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
      (n := (⊤ : ℕ∞)) (𝓡 n)
      isClosed_empty hC (empty_disjoint C)
    have h1 : Tendsto (fun k : ℕ => ∑ a, b a * ∫ P, f P.pt ^ k ∂(V a)) atTop
        (𝓝 (∑ a, b a * (V a).real {P | P.pt ∈ C})) :=
      tendsto_finsetSum _ fun a _ => (tendsto_integral_pow hf.continuous
        (fun x => hf01 (mem_range_self x)) hC hfC (V a)).const_mul (b a)
    have h2 : ∀ k : ℕ, ∑ a, b a * ∫ P, f P.pt ^ k ∂(V a) = 0 := fun k =>
      h ⟨fun x => f x ^ k, hf.pow k⟩
    simp only [h2] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  intro A hA
  induction A, hA using MeasurableSpace.induction_on_inter
    (borel_eq_generateFrom_isClosed (α := M)) isPiSystem_isClosed with
  | empty => simp
  | basic C hC => exact hclosed C hC
  | compl A hA ih =>
    have h1 := hclosed univ isClosed_univ
    have h2 : ∀ a, (V a).real {P | P.pt ∈ Aᶜ} =
        (V a).real {P | P.pt ∈ (univ : Set M)} - (V a).real {P | P.pt ∈ A} := fun a => by
      have h3 := measureReal_compl (μ := V a) (hpre A hA)
      exact h3
    simp only [h2, mul_sub, Finset.sum_sub_distrib, h1, ih, sub_zero]
  | iUnion f hd hf ih =>
    have h1 : ∀ a, HasSum (fun i => (V a).real {P | P.pt ∈ f i})
        ((V a).real {P | P.pt ∈ ⋃ i, f i}) := by
      intro a
      have h2 : {P : Plane n M | P.pt ∈ ⋃ i, f i} = ⋃ i, {P | P.pt ∈ f i} := by
        ext P
        simp
      have h3 : Pairwise (Function.onFun Disjoint fun i => {P : Plane n M | P.pt ∈ f i}) :=
        fun i j hij => (hd hij).preimage _
      rw [h2, measureReal_def, measure_iUnion h3 fun i => hpre _ (hf i)]
      rw [ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _]
      refine ENNReal.hasSum_toReal ?_
      rw [← measure_iUnion h3 fun i => hpre _ (hf i)]
      exact measure_ne_top _ _
    have h4 := hasSum_sum fun a (_ : a ∈ Finset.univ) => (h1 a).mul_left (b a)
    simp only [ih] at h4
    exact h4.unique hasSum_zero

end DistinctAreas
