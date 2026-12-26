/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.FredholmCompact

/-!
# Second derivatives with a compact part

Let `Q (x, u)` be a function on `X × U`, `U` a Hilbert space, and `ι : U → X` a compact linear map.
If the second derivative of `Q` in `u` alone is coercive up to a compact operator, then the second
derivative of `u ↦ Q (ι u, u)` is a Fredholm operator from `U` to its dual space.
-/

@[expose] public section

open scoped Topology
open Filter ContinuousLinearMap

namespace DistinctAreas

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The adjoint of a compact operator of a Hilbert space is compact. -/
theorem isCompactOperator_adjoint {T : U →L[ℝ] U} (hT : IsCompactOperator T) :
    IsCompactOperator (adjoint T) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (𝕜₁ := ℝ) (𝕜₂ := ℝ)
    ((adjoint T : U →L[ℝ] U) : U →ₗ[ℝ] U) one_pos).2 ?_
  apply IsSeqCompact.isCompact
  have key : ∀ x : ℕ → U, (∀ j, ‖x j‖ ≤ 1) → ∃ (y : U) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => adjoint T (x (φ j))) atTop (𝓝 y) := by
    intro x hx
    have h1 : IsCompactOperator (T ∘L adjoint T) := hT.comp_clm (adjoint T)
    obtain ⟨z, φ, hφ, hz⟩ := exists_subseq_of_isCompactOperator h1 hx
    have hc : CauchySeq fun j => adjoint T (x (φ j)) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := Metric.cauchySeq_iff'.1 hz.cauchySeq (ε ^ 2 / 2) (by positivity)
      refine ⟨n₀, fun j hj => ?_⟩
      have h2 := hn₀ j hj
      set w := x (φ j) - x (φ n₀) with hw
      have h3 : ‖w‖ ≤ 2 := by
        calc ‖w‖ ≤ ‖x (φ j)‖ + ‖x (φ n₀)‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith [hx (φ j), hx (φ n₀)]
      have h4 : ‖adjoint T w‖ ^ 2 ≤ ‖T (adjoint T w)‖ * ‖w‖ := by
        rw [← real_inner_self_eq_norm_sq, adjoint_inner_right]
        exact real_inner_le_norm _ _
      have h5 : ‖T (adjoint T w)‖ < ε ^ 2 / 2 := by
        rw [dist_eq_norm] at h2
        simpa [hw] using h2
      have h6 : ‖adjoint T w‖ ^ 2 < ε ^ 2 := by
        have : ‖T (adjoint T w)‖ * ‖w‖ ≤ ‖T (adjoint T w)‖ * 2 := by gcongr
        linarith
      rw [dist_eq_norm, ← map_sub]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le h6
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨y, φ, hφ, hy⟩
  intro a ha
  have h7 : ∀ j : ℕ, ∃ x : U, ‖x‖ ≤ 1 ∧ dist (a j) (adjoint T x) < 1 / ((j : ℝ) + 1) := by
    intro j
    obtain ⟨b, ⟨x, hx, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 (ha j) (1 / ((j : ℝ) + 1))
      (by positivity)
    exact ⟨x, by simpa using hx, hb⟩
  choose x hx hax using h7
  obtain ⟨y, φ, hφ, hy⟩ := key x hx
  have h8 : Tendsto (a ∘ φ) atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero] at hy ⊢
    have h9 : Tendsto (fun j => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have h10 := h9.add hy
    rw [add_zero] at h10
    exact squeeze_zero (fun _ => dist_nonneg) (fun j =>
      (dist_triangle _ (adjoint T (x (φ j))) _).trans (add_le_add (hax (φ j)).le le_rfl)) h10
  exact ⟨y, isClosed_closure.mem_of_tendsto h8 (Eventually.of_forall fun j => ha _), φ, hφ, h8⟩

/-- The Riesz isomorphism of a real Hilbert space with its dual space. -/
noncomputable def rieszEquiv (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] : U ≃L[ℝ] (U →L[ℝ] ℝ) :=
  LinearIsometryEquiv.toContinuousLinearEquiv
    { toFun := InnerProductSpace.toDual ℝ U
      invFun := (InnerProductSpace.toDual ℝ U).symm
      map_add' := map_add _
      map_smul' := fun c x => by
        ext w
        change inner ℝ (c • x) w = c * inner ℝ x w
        rw [real_inner_smul_left]
      left_inv := (InnerProductSpace.toDual ℝ U).left_inv
      right_inv := (InnerProductSpace.toDual ℝ U).right_inv
      norm_map' := (InnerProductSpace.toDual ℝ U).norm_map }

theorem rieszEquiv_apply (v w : U) : rieszEquiv U v w = inner ℝ v w := rfl

/-- The scalar product with the vector that represents a functional is the value of the
functional. -/
theorem inner_rieszEquiv_symm (f : U →L[ℝ] ℝ) (w : U) :
    inner ℝ ((rieszEquiv U).symm f) w = f w := by
  rw [← rieszEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- A bounded bilinear form that is compact as a map into the dual space has a compact transpose. -/
theorem isCompactOperator_flip {b : U →L[ℝ] U →L[ℝ] ℝ} (hb : IsCompactOperator b) :
    IsCompactOperator b.flip := by
  let R : (U →L[ℝ] ℝ) →L[ℝ] U := ((rieszEquiv U).symm : (U →L[ℝ] ℝ) →L[ℝ] U)
  let D : U →L[ℝ] (U →L[ℝ] ℝ) := (rieszEquiv U : U →L[ℝ] (U →L[ℝ] ℝ))
  have hR : ∀ (f : U →L[ℝ] ℝ) (w : U), inner ℝ (R f) w = f w := inner_rieszEquiv_symm
  have h1 : IsCompactOperator (R ∘L b) := hb.clm_comp R
  have h2 := (isCompactOperator_adjoint h1).clm_comp D
  convert h2 using 1
  ext v w
  change b w v = inner ℝ (adjoint (R ∘L b) v) w
  rw [adjoint_inner_left, real_inner_comm]
  exact (hR (b w) v).symm

/-- A coercive bounded bilinear form is an isomorphism onto the dual space, so it is a Fredholm
operator. -/
theorem isFredholm_of_isCoercive {b : U →L[ℝ] U →L[ℝ] ℝ} (hb : IsCoercive b) : b.IsFredholm := by
  have h2 : ((hb.continuousLinearEquivOfBilin).trans (rieszEquiv U) :
      U →L[ℝ] (U →L[ℝ] ℝ)) = b := by
    ext v w
    exact hb.continuousLinearEquivOfBilin_apply v w
  rw [← h2]
  exact ContinuousLinearEquiv.isFredholm _

/-- **Fredholm property of a second derivative.** Let `S` be a symmetric bounded bilinear form on
`X × U` and `ι : U → X` a compact linear map. If the restriction of `S` to `U` is the sum of a
coercive form and a compact form, then the form `(w, w') ↦ S ((ι w, w), (ι w', w'))` is a Fredholm
operator from `U` to its dual space. -/
theorem isFredholm_of_compact_part {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : X × U →L[ℝ] X × U →L[ℝ] ℝ) (hS : ∀ a b, S a b = S b a) {ι : U →L[ℝ] X}
    (hι : IsCompactOperator ι) {r k : U →L[ℝ] U →L[ℝ] ℝ} (hr : IsCoercive r)
    (hk : IsCompactOperator k)
    (hrk : ∀ w w' : U, S (0, w) (0, w') = r w w' + k w w') {b : U →L[ℝ] U →L[ℝ] ℝ}
    (hb : ∀ w w' : U, b w w' = S (ι w, w) (ι w', w')) : b.IsFredholm := by
  let P : X →L[ℝ] (U →L[ℝ] ℝ) :=
    ((compL ℝ U (X × U) ℝ).flip (inr ℝ X U)) ∘L S ∘L (inl ℝ X U)
  let P₂ : X →L[ℝ] (U →L[ℝ] ℝ) :=
    ((compL ℝ U (X × U) ℝ).flip ((inl ℝ X U) ∘L ι)) ∘L S ∘L (inl ℝ X U)
  have h1 : IsCompactOperator (P ∘L ι) := hι.clm_comp P
  have h2 : IsCompactOperator (P₂ ∘L ι) := hι.clm_comp P₂
  have h3 : IsCompactOperator (P ∘L ι).flip := isCompactOperator_flip h1
  have h4 : b = r + (k + (P ∘L ι) + (P ∘L ι).flip + (P₂ ∘L ι)) := by
    ext w w'
    have e : ∀ v : U, ((ι v, v) : X × U) = (ι v, 0) + (0, v) := fun v => by simp
    have h5 : S (ι w, w) (ι w', w') = S (ι w, 0) (ι w', 0) + S (ι w, 0) (0, w') +
        (S (0, w) (ι w', 0) + S (0, w) (0, w')) := by
      rw [e w, e w', map_add S, add_apply, map_add (S (ι w, 0)), map_add (S (0, w))]
    rw [hb, h5, hrk, hS (0, w) (ι w', 0)]
    simp only [add_apply, flip_apply, coe_comp, Function.comp_apply, P, P₂, compL_apply,
      inl_apply, inr_apply]
    ring
  rw [h4]
  refine isFredholm_add_compact (isFredholm_of_isCoercive hr) ?_
  exact ((hk.add h1).add h3).add h2

end DistinctAreas
