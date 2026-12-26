/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.Ambient
public import DistinctAreas.Geometry.CurveForm

/-!
# Curves near the image of the embedding

For a curve `c` near the image of `M` in the Euclidean space the field of a metric on the velocity
of `c` is the energy density of the retracted curve `ρ ∘ c` plus the square of the velocity of
`q ∘ c`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

namespace Ambient

variable (A : Ambient M)

/-- The retraction is smooth near the image of `M`. -/
theorem contMDiffAt_ρ {z : Eu A.N} (hz : z ∈ A.O₁) : ContMDiffAt (𝓡 A.N) (𝓡 n) ∞ A.ρ z :=
  A.smooth.contMDiffAt (A.isOpen.mem_nhds (A.subset_O hz))

/-- The difference between a point and its retraction is smooth near the image of `M`. -/
theorem contDiffAt_q {z : Eu A.N} (hz : z ∈ A.O₁) : ContDiffAt ℝ ∞ A.q z := by
  have h1 : ContMDiffAt (𝓡 A.N) (𝓡 A.N) ∞ (fun z => A.e.1 (A.ρ z)) z :=
    A.e.2.1.contMDiffAt.comp z (A.contMDiffAt_ρ hz)
  exact contDiffAt_id.sub h1.contDiffAt

/-- The points of `M` have no distance from their retractions. -/
theorem q_embedding (p : M) : A.q (A.e.1 p) = 0 := by
  rw [q, A.retract, sub_self]

/-- The velocity of the retraction of a curve. -/
theorem mfderiv_ρ_comp {c : ℝ → Eu A.N} {t : ℝ} (hc : DifferentiableAt ℝ c t) (hz : c t ∈ A.O₁) :
    mfderiv 𝓘(ℝ) (𝓡 n) (fun t => A.ρ (c t)) t (1 : ℝ) = A.dρ (c t) (deriv c t) := by
  have h1 : MDifferentiableAt (𝓡 A.N) (𝓡 n) A.ρ (c t) :=
    (A.contMDiffAt_ρ hz).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp_apply t h1 hc.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h2
  exact h2

/-- The field of a tensor on the velocity of a curve. -/
theorem bil_tensor_curve (k : SymTensor n M) {c : ℝ → Eu A.N} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hz : c t ∈ A.O₁) :
    BForm.bil (A.tensor k (c t)) (deriv c t) (deriv c t) =
      curveForm k (fun t => A.ρ (c t)) t := by
  rw [A.bil_tensor_of_mem k hz, curveForm, A.mfderiv_ρ_comp hc hz]

/-- The field of a metric on the velocity of a curve. -/
theorem bil_metric_curve (g : SymTensor n M) {c : ℝ → Eu A.N} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (hz : c t ∈ A.O₁) :
    BForm.bil (A.metric g (c t)) (deriv c t) (deriv c t) =
      curveForm g (fun t => A.ρ (c t)) t + ‖deriv (fun t => A.q (c t)) t‖ ^ 2 := by
  have h1 : deriv (fun t => A.q (c t)) t = fderiv ℝ A.q (c t) (deriv c t) :=
    fderiv_comp_deriv t ((A.contDiffAt_q hz).differentiableAt (by simp)) hc
  rw [A.bil_metric_of_mem g hz, curveForm, A.mfderiv_ρ_comp hc hz, h1, real_inner_self_eq_norm_sq]

/-- All points near the image of `M` are in the set where the cut-off function is one. -/
theorem exists_radius : ∃ δ : ℝ, 0 < δ ∧ ∀ (p : M) (v : Eu A.N), ‖v‖ < δ →
    A.e.1 p + v ∈ A.O₁ := by
  have h1 : IsCompact (range A.e.1) := isCompact_range A.e.2.1.continuous
  obtain ⟨δ, hδ, h2⟩ := h1.exists_thickening_subset_open A.isOpen_one A.range_subset
  refine ⟨δ, hδ, fun p v hv => h2 (mem_thickening_iff.2 ⟨A.e.1 p, mem_range_self p, ?_⟩)⟩
  rwa [dist_eq_norm, add_sub_cancel_left]

end Ambient

end DistinctAreas
