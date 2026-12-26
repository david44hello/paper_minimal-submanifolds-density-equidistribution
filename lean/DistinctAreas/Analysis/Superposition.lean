/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# Superposition operators on spaces of bounded continuous functions

For a smooth map `G : V → W` with `V` finite-dimensional, the map `h ↦ G ∘ h` between the Banach
spaces of bounded continuous functions is smooth. This is the analytic heart of the smoothness of
the area functional and of its gradient.
-/

@[expose] public section

open scoped ContDiff Topology BoundedContinuousFunction
open Filter

universe u

namespace DistinctAreas

/-! ### Smoothness into a closed subspace -/

section Isometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `i ∘ f` is differentiable for a linear isometry `i` of a Banach space, so is `f`. -/
theorem hasFDerivAt_of_isometry {S T : Type u} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [CompleteSpace S] [NormedAddCommGroup T] [NormedSpace ℝ T] (i : S →ₗᵢ[ℝ] T) {f : E → S} {x : E}
    (hf : DifferentiableAt ℝ (fun y => i (f y)) x) :
    ∃ L : E →L[ℝ] S, i.toContinuousLinearMap ∘L L = fderiv ℝ (fun y => i (f y)) x ∧
      HasFDerivAt f L x := by
  set D := fderiv ℝ (fun y => i (f y)) x with hD
  have hclosed : IsClosed (Set.range i) := i.isometry.isClosedEmbedding.isClosed_range
  have hmem : ∀ v, D v ∈ Set.range i := by
    intro v
    have hlim := hf.hasFDerivAt.hasLineDerivAt v
    have h1 : Tendsto (fun t : ℝ => t⁻¹ • (i (f (x + t • v)) - i (f x))) (𝓝[≠] 0) (𝓝 (D v)) := by
      simpa using hlim.tendsto_slope_zero
    refine hclosed.mem_of_tendsto h1 (Eventually.of_forall fun t => ?_)
    exact ⟨t⁻¹ • (f (x + t • v) - f x), by simp⟩
  choose l hl using hmem
  let L : E →L[ℝ] S := LinearMap.mkContinuous
    { toFun := l
      map_add' := fun a b => i.injective (by simp [hl])
      map_smul' := fun c a => i.injective (by simp [hl]) } ‖D‖ (fun v => by
        change ‖l v‖ ≤ _
        rw [← i.norm_map, hl]; exact D.le_opNorm v)
  have hL : ∀ v, i (L v) = D v := hl
  refine ⟨L, ContinuousLinearMap.ext hL, ?_⟩
  have h2 := hf.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h2 ⊢
  refine Asymptotics.IsLittleO.of_norm_left ?_
  refine h2.norm_left.congr_left fun v => ?_
  rw [← i.norm_map (f (x + v) - f x - L v)]
  simp [hL, D]

/-- If `i ∘ f` is of class `C^n` for a linear isometry `i` of a Banach space, so is `f`. -/
theorem contDiff_nat_of_isometry (n : ℕ) :
    ∀ {S T : Type u} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
      [NormedAddCommGroup T] [NormedSpace ℝ T] (i : S →ₗᵢ[ℝ] T) {f : E → S},
      ContDiff ℝ n (fun y => i (f y)) → ContDiff ℝ n f := by
  induction n with
  | zero =>
    intro S T _ _ _ _ _ i f hf
    have h : ContDiff ℝ 0 (fun y => i (f y)) := by simpa using hf
    have h' : ContDiff ℝ 0 f := by
      rw [contDiff_zero] at h ⊢
      exact i.isometry.isEmbedding.continuous_iff.2 h
    simpa using h'
  | succ n ih =>
    intro S T _ _ _ _ _ i f hf
    have hf' : ContDiff ℝ (n + 1) (fun y => i (f y)) := by exact_mod_cast hf
    have hd : ∀ x, DifferentiableAt ℝ (fun y => i (f y)) x := fun x =>
      (hf'.differentiable (by simp)) x
    choose L hL1 hL2 using fun x => hasFDerivAt_of_isometry i (hd x)
    have : ContDiff ℝ (n + 1) f := by
      rw [contDiff_succ_iff_hasFDerivAt]
      refine ⟨L, ih (i.postcomp (E := E) (σ₁₂ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)) ?_, hL2⟩
      have h3 : ContDiff ℝ n (fderiv ℝ (fun y => i (f y))) := hf'.fderiv_right le_rfl
      convert h3 using 2 with x
      exact hL1 x
    exact_mod_cast this

/-- A map into a Banach space is smooth if its composition with a linear isometry is smooth. -/
theorem contDiff_of_isometry {S T : Type u} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [CompleteSpace S] [NormedAddCommGroup T] [NormedSpace ℝ T] (i : S →ₗᵢ[ℝ] T) {f : E → S}
    (hf : ContDiff ℝ ∞ (fun y => i (f y))) : ContDiff ℝ ∞ f :=
  contDiff_infty.2 fun n => contDiff_nat_of_isometry n i (contDiff_infty.1 hf n)

end Isometry

/-! ### Superposition operators -/

section Superposition

variable {Z : Type*} [TopologicalSpace Z]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A continuous map is bounded on bounded sets of a finite-dimensional space. -/
theorem exists_bound_comp {W : Type} [NormedAddCommGroup W] {G : V → W} (hG : Continuous G)
    (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : V, ‖v‖ ≤ R → ‖G v‖ ≤ C := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn hG.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun v hv => (hC v (by simpa using hv)).trans (le_max_left _ _)⟩

/-- The superposition operator `h ↦ G ∘ h` on bounded continuous functions. -/
noncomputable def superpose {W : Type} [NormedAddCommGroup W] {G : V → W} (hG : Continuous G)
    (h : Z →ᵇ V) : Z →ᵇ W :=
  .ofNormedAddCommGroup (fun z => G (h z)) (hG.comp h.continuous)
    (exists_bound_comp hG ‖h‖).choose
    fun z => (exists_bound_comp hG ‖h‖).choose_spec.2 _ (h.norm_coe_le_norm z)

@[simp] theorem superpose_apply {W : Type} [NormedAddCommGroup W] {G : V → W} (hG : Continuous G)
    (h : Z →ᵇ V) (z : Z) : superpose hG h z = G (h z) := rfl

/-- Pointwise application of a bounded family of linear maps to a bounded function. -/
noncomputable def applyBounded (Z : Type*) [TopologicalSpace Z] (V W : Type)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (Z →ᵇ (V →L[ℝ] W)) →L[ℝ] (Z →ᵇ V) →L[ℝ] (Z →ᵇ W) :=
  LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    { toFun := fun (T : Z →ᵇ (V →L[ℝ] W)) =>
        { toFun := fun (h : Z →ᵇ V) =>
            BoundedContinuousFunction.ofNormedAddCommGroup (fun z => T z (h z))
            (T.continuous.clm_apply h.continuous) (‖T‖ * ‖h‖) fun z =>
              (T z).le_of_opNorm_le_of_le (T.norm_coe_le_norm z) (h.norm_coe_le_norm z)
          map_add' := fun a b => by ext; simp
          map_smul' := fun c a => by ext; simp }
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp } 1 fun T h => by
        rw [one_mul]
        exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) fun z =>
          (T z).le_of_opNorm_le_of_le (T.norm_coe_le_norm z) (h.norm_coe_le_norm z)

omit [FiniteDimensional ℝ V] in
@[simp] theorem applyBounded_apply {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : Z →ᵇ (V →L[ℝ] W)) (h : Z →ᵇ V) (z : Z) : applyBounded Z V W T h z = T z (h z) := rfl

omit [FiniteDimensional ℝ V] in
/-- The pointwise application of a smooth family of linear maps to a smooth family of functions is
smooth. -/
theorem contDiff_applyBounded_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : E → Z →ᵇ (V →L[ℝ] W)}
    {h : E → Z →ᵇ V} (hT : ContDiff ℝ ∞ T) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun x => applyBounded Z V W (T x) (h x) := by
  have h0 : ContDiff ℝ ∞ (applyBounded Z V W) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Z →ᵇ (V →L[ℝ] W))
      (F := (Z →ᵇ V) →L[ℝ] (Z →ᵇ W)) (applyBounded Z V W)
  have h1 : ContDiff ℝ ∞ fun x => applyBounded Z V W (T x) := h0.comp hT
  exact h1.clm_apply hh

/-- The superposition operator of a continuous map is continuous. -/
theorem continuous_superpose {W : Type} [NormedAddCommGroup W] {G : V → W} (hG : Continuous G) :
    Continuous (superpose (Z := Z) hG) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  rw [continuous_iff_continuousAt]
  intro h
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have huc := (isCompact_closedBall (0 : V) (‖h‖ + 1)).uniformContinuousOn_of_continuous
    hG.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc (ε / 2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds h (lt_min hδ one_pos)] with k hk
  have hk1 : dist k h < δ := lt_of_lt_of_le hk (min_le_left _ _)
  have hk2 : dist k h < 1 := lt_of_lt_of_le hk (min_le_right _ _)
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun z => ?_)
    (half_lt_self hε)
  refine (hδ' (k z) ?_ (h z) ?_ ?_).le
  · have h1 : ‖k‖ ≤ ‖h‖ + 1 := by
      have := norm_le_norm_add_norm_sub' k h
      rw [dist_eq_norm] at hk2
      linarith
    simpa using (k.norm_coe_le_norm z).trans h1
  · simpa using (h.norm_coe_le_norm z).trans (by linarith)
  · exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist z) hk1

/-- The derivative of the superposition operator of a `C¹` map `G` at `h` is the pointwise
application of `DG ∘ h`. -/
theorem hasFDerivAt_superpose {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : V → W}
    (hG : ContDiff ℝ 1 G) (h : Z →ᵇ V) :
    HasFDerivAt (superpose (Z := Z) hG.continuous)
      (applyBounded Z V W (superpose (hG.continuous_fderiv one_ne_zero) h)) h := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have huc := (isCompact_closedBall (0 : V) (‖h‖ + 1)).uniformContinuousOn_of_continuous
    (hG.continuous_fderiv one_ne_zero).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Z →ᵇ V) (lt_min hδ one_pos)] with k hk
  have hk0 : ‖k‖ < min δ 1 := by simpa using hk
  have hk1 : ‖k‖ < δ := hk0.trans_le (min_le_left _ _)
  have hk2 : ‖k‖ < 1 := hk0.trans_le (min_le_right _ _)
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
  have hkz := k.norm_coe_le_norm z
  have hhz := h.norm_coe_le_norm z
  have hseg : ∀ v ∈ segment ℝ (h z) (h z + k z), ‖fderiv ℝ G v - fderiv ℝ G (h z)‖ ≤ ε := by
    intro v hv
    have hv1 : ‖v - h z‖ ≤ ‖k z‖ := by
      have := norm_sub_le_of_mem_segment hv
      simpa using this
    have hv2 : ‖v‖ ≤ ‖h‖ + 1 := by
      have := norm_le_norm_add_norm_sub' v (h z)
      linarith
    rw [← dist_eq_norm]
    refine (hδ' v (by simpa using hv2) (h z) (by simpa using hhz.trans (by linarith)) ?_).le
    rw [dist_eq_norm]; linarith
  have hmv := (convex_segment (𝕜 := ℝ) (h z) (h z + k z)).norm_image_sub_le_of_norm_fderiv_le'
    (f := G) (φ := fderiv ℝ G (h z)) (C := ε)
    (fun v _ => (hG.differentiable one_ne_zero) v) hseg
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have : ‖G (h z + k z) - G (h z) - fderiv ℝ G (h z) (k z)‖ ≤ ε * ‖k z‖ := by simpa using hmv
  exact this.trans (mul_le_mul_of_nonneg_left hkz hε.le)

/-- The superposition operator of a smooth map is of class `C^n` for every `n`. -/
theorem contDiff_nat_superpose (n : ℕ) : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : V → W} (hG : ContDiff ℝ ∞ G),
    ContDiff ℝ n (superpose (Z := Z) hG.continuous) := by
  induction n with
  | zero =>
    intro W _ _ G hG
    simpa using continuous_superpose (Z := Z) hG.continuous
  | succ n ih =>
    intro W _ _ G hG
    have : ContDiff ℝ (n + 1) (superpose (Z := Z) hG.continuous) := by
      rw [contDiff_succ_iff_hasFDerivAt]
      refine ⟨fun h => applyBounded Z V W (superpose (hG.continuous_fderiv (by simp)) h), ?_,
        fun h => hasFDerivAt_superpose (hG.of_le (by simp)) h⟩
      exact (applyBounded Z V W).contDiff.comp (ih (hG.fderiv_right (m := ∞) (by simp)))
    exact_mod_cast this

/-- **Superposition is smooth.** For a smooth map `G` on a finite-dimensional space, the map
`h ↦ G ∘ h` on bounded continuous functions is smooth. -/
theorem contDiff_superpose {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : V → W}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (superpose (Z := Z) hG.continuous) :=
  contDiff_infty.2 fun n => contDiff_nat_superpose n hG

end Superposition

end DistinctAreas
