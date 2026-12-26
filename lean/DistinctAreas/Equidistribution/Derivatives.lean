/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# Derivatives of a convergent sequence of Lipschitz functions

If uniformly Lipschitz functions `h p` converge to a `C¹` function `f`, then for almost every `t`
the derivatives of the `h p` at `t` are not eventually larger than `f' t` by a fixed amount.
-/

@[expose] public section

open scoped Topology NNReal
open MeasureTheory Set Filter

namespace DistinctAreas

/-- Let `h p` be Lipschitz on the interval `(a, b)` with one constant and converge pointwise to `f`.
For almost every `t` in the interval the infimum of the derivatives of all `h p` at `t` is at most
`f' t`. The integral of this infimum over an interval is at most the increment of each `h p`, so it
is at most the increment of `f`, and Lebesgue's differentiation theorem gives the claim. -/
private theorem ae_iInf_deriv_le {a b : ℝ} {L : ℝ≥0} {h : ℕ → ℝ → ℝ} {f f' : ℝ → ℝ}
    (hL : ∀ p, LipschitzOnWith L (h p) (Ioo a b))
    (hlim : ∀ t ∈ Ioo a b, Tendsto (fun p => h p t) atTop (𝓝 (f t)))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) :
    ∀ᵐ t : ℝ, t ∈ Ioo a b → ⨅ p, deriv (h p) t ≤ f' t := by
  let D : ℝ → ℝ := fun t => ⨅ p, deriv (h p) t
  have hD : Measurable D := Measurable.iInf fun p => measurable_deriv (h p)
  have hb : ∀ p, ∀ t ∈ Ioo a b, |deriv (h p) t| ≤ L := fun p t ht =>
    norm_deriv_le_of_lipschitzOn (isOpen_Ioo.mem_nhds ht) (hL p)
  have hbdd : ∀ t ∈ Ioo a b, BddBelow (range fun p => deriv (h p) t) := fun t ht =>
    ⟨-L, by rintro _ ⟨p, rfl⟩; exact (abs_le.1 (hb p t ht)).1⟩
  have hDb : ∀ t ∈ Ioo a b, ‖D t‖ ≤ L := fun t ht => abs_le.2
    ⟨le_ciInf fun p => (abs_le.1 (hb p t ht)).1,
      (ciInf_le (hbdd t ht) 0).trans (abs_le.1 (hb 0 t ht)).2⟩
  have hint : Integrable ((Ioo a b).indicator D) := by
    refine (integrable_indicator_iff measurableSet_Ioo).2 ?_
    refine Measure.integrableOn_of_bounded (M := L) (by simp) hD.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hDb)
  -- the integral of the infimum is at most the increment of `f`
  have hle : ∀ c ∈ Ioo a b, ∀ d ∈ Ioo a b, c ≤ d →
      ∫ x in c..d, (Ioo a b).indicator D x ≤ f d - f c := by
    intro c hc d hd hcd
    refine ge_of_tendsto' ((hlim d hd).sub (hlim c hc)) fun p => ?_
    have hsub : Icc c d ⊆ Ioo a b := fun x hx => ⟨hc.1.trans_le hx.1, hx.2.trans_lt hd.2⟩
    have hac := ((hL p).mono ((uIcc_of_le hcd).subset.trans hsub)).absolutelyContinuousOnInterval
    rw [← hac.integral_deriv_eq_sub]
    refine intervalIntegral.integral_mono_on hcd hint.intervalIntegrable
      hac.intervalIntegrable_deriv fun x hx => ?_
    rw [indicator_of_mem (hsub hx)]
    exact ciInf_le (hbdd x (hsub hx)) p
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hint.locallyIntegrable]
    with t ht htI
  have h1 := (ht t).tendsto_slope_zero_right
  have h2 := (hf t htI).tendsto_slope_zero_right
  rw [indicator_of_mem htI] at h1
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, t + s ∈ Ioo a b := by
    have h4 : Tendsto (fun s : ℝ => t + s) (𝓝[>] 0) (𝓝 t) := by
      have h5 : Continuous fun s : ℝ => t + s := by fun_prop
      have h6 := h5.tendsto 0
      rw [add_zero] at h6
      exact h6.mono_left nhdsWithin_le_nhds
    exact h4 (isOpen_Ioo.mem_nhds htI)
  filter_upwards [h3, self_mem_nhdsWithin] with s hs hs0
  have hs0' : 0 < s := hs0
  rw [intervalIntegral.integral_same, sub_zero, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hle t htI _ hs (by linarith)) (inv_pos.2 hs0').le

/-- **Derivatives of a convergent sequence of Lipschitz functions.** Let `h p` be Lipschitz on the
interval `(a, b)` with one constant `L`, and let `h p` converge pointwise to a function `f` with the
continuous derivative `f'`. For almost every `t` in the interval, every `ε > 0` and every `j` there
is a `p ≥ j` such that `h p` is differentiable at `t` with a derivative smaller than `f' t + ε`. -/
theorem ae_exists_deriv_lt {a b : ℝ} {L : ℝ≥0} {h : ℕ → ℝ → ℝ} {f f' : ℝ → ℝ}
    (hL : ∀ p, LipschitzOnWith L (h p) (Ioo a b))
    (hlim : ∀ t ∈ Ioo a b, Tendsto (fun p => h p t) atTop (𝓝 (f t)))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Ioo a b)) :
    ∀ᵐ t : ℝ, t ∈ Ioo a b → ∀ ε > 0, ∀ j : ℕ, ∃ p, j ≤ p ∧ DifferentiableAt ℝ (h p) t ∧
      deriv (h p) t < f' t + ε := by
  have _ := hf' -- the continuity of the derivative is not needed
  have h1 : ∀ᵐ t : ℝ, ∀ p, t ∈ Ioo a b → DifferentiableWithinAt ℝ (h p) (Ioo a b) t :=
    ae_all_iff.2 fun p => (hL p).ae_differentiableWithinAt_of_mem_real
  have h2 : ∀ᵐ t : ℝ, ∀ j, t ∈ Ioo a b → ⨅ p, deriv (h (p + j)) t ≤ f' t :=
    ae_all_iff.2 fun j => ae_iInf_deriv_le (fun p => hL (p + j))
      (fun t ht => (hlim t ht).comp (tendsto_add_atTop_nat j)) hf
  filter_upwards [h1, h2] with t h1 h2 ht ε hε j
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt ((h2 j ht).trans_lt (lt_add_of_pos_right (f' t) hε))
  exact ⟨p + j, Nat.le_add_left j p, (h1 (p + j) ht).differentiableAt (isOpen_Ioo.mem_nhds ht), hp⟩

end DistinctAreas
