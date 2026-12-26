/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.Model
public import DistinctAreas.Geometry.NearestPoint
public import DistinctAreas.Network.Functional

/-!
# Tensors on a manifold as fields of bilinear forms on a Euclidean space

We embed `M` in `ℝ^N`, with a smooth retraction `ρ` of a neighbourhood `O` onto `M`. A tensor `k` on
`M` gives the field `k (dρ v, dρ w)` on `O`, and a metric `g` gives the field
`g (dρ v, dρ w) + ⟨dq v, dq w⟩`, where `q z = z - e (ρ z)`. With a cut-off function these fields are
defined and smooth on all of `ℝ^N`, and the second one is uniformly positive.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- An embedding of `M` in a Euclidean space with a smooth retraction of a neighbourhood and a
cut-off function. -/
structure Ambient (M : ClosedManifold n) where
  /-- The dimension of the Euclidean space. -/
  N : ℕ
  /-- The embedding. -/
  e : EuclideanEmbedding n M N
  /-- The neighbourhood. -/
  O : Set (Eu N)
  /-- The retraction. -/
  ρ : Eu N → M
  /-- The cut-off function. -/
  χ : Eu N → ℝ
  /-- A neighbourhood on which the cut-off function is `1`. -/
  O₁ : Set (Eu N)
  isOpen : IsOpen O
  smooth : ContMDiffOn (𝓡 N) (𝓡 n) ∞ ρ O
  retract : ∀ p, ρ (e.1 p) = p
  cutoff_smooth : ContDiff ℝ ∞ χ
  cutoff_compact : HasCompactSupport χ
  cutoff_support : tsupport χ ⊆ O
  cutoff_range : ∀ z, χ z ∈ Icc (0 : ℝ) 1
  isOpen_one : IsOpen O₁
  range_subset : range e.1 ⊆ O₁
  cutoff_one : ∀ z ∈ O₁, χ z = 1

namespace Ambient

variable (A : Ambient M)

/-- The derivative of the retraction. -/
noncomputable def dρ (z : Eu A.N) : Eu A.N →L[ℝ] Eu n := mfderiv (𝓡 A.N) (𝓡 n) A.ρ z

/-- The difference between a point and its retraction. -/
noncomputable def q (z : Eu A.N) : Eu A.N := z - A.e.1 (A.ρ z)

/-- The bilinear form `k (dρ v, dρ w)`. -/
noncomputable def pulled (k : SymTensor n M) (z : Eu A.N) : BForm (Eu A.N) :=
  let b : Eu n →L[ℝ] Eu n →L[ℝ] ℝ := k.1 (A.ρ z)
  b.bilinearComp (A.dρ z) (A.dρ z)

/-- The bilinear form `⟨dq v, dq w⟩`. -/
noncomputable def pulledNormal (z : Eu A.N) : BForm (Eu A.N) :=
  let b : Eu A.N →L[ℝ] Eu A.N →L[ℝ] ℝ := innerSL ℝ
  b.bilinearComp (fderiv ℝ A.q z) (fderiv ℝ A.q z)

/-- The scalar product of the Euclidean space. -/
noncomputable def euclid (N : ℕ) : BForm (Eu N) := innerSL ℝ (E := Eu N)

/-- The field of bilinear forms of a tensor. -/
noncomputable def tensor (k : SymTensor n M) (z : Eu A.N) : BForm (Eu A.N) := A.χ z • A.pulled k z

/-- The part of the field of a metric that does not depend on the metric. -/
noncomputable def normal (z : Eu A.N) : BForm (Eu A.N) :=
  A.χ z • A.pulledNormal z + (1 - A.χ z) • euclid A.N

/-- The field of bilinear forms of a metric. -/
noncomputable def metric (g : SymTensor n M) (z : Eu A.N) : BForm (Eu A.N) :=
  A.tensor g z + A.normal z

theorem bil_pulled (k : SymTensor n M) (z v w : Eu A.N) :
    BForm.bil (A.pulled k z) v w = k.1 (A.ρ z) (A.dρ z v) (A.dρ z w) := rfl

theorem bil_pulledNormal (z v w : Eu A.N) :
    BForm.bil (A.pulledNormal z) v w = inner ℝ (fderiv ℝ A.q z v) (fderiv ℝ A.q z w) := rfl

theorem bil_euclid {N : ℕ} (v w : Eu N) : BForm.bil (euclid N) v w = inner ℝ v w := rfl

/-- The formula for the field of a tensor. -/
theorem bil_tensor (k : SymTensor n M) (z v w : Eu A.N) :
    BForm.bil (A.tensor k z) v w = A.χ z * k.1 (A.ρ z) (A.dρ z v) (A.dρ z w) := by
  rw [tensor, map_smul]
  rfl

/-- The formula for the field of a metric. -/
theorem bil_metric (g : SymTensor n M) (z v w : Eu A.N) :
    BForm.bil (A.metric g z) v w = A.χ z * (g.1 (A.ρ z) (A.dρ z v) (A.dρ z w) +
      inner ℝ (fderiv ℝ A.q z v) (fderiv ℝ A.q z w)) + (1 - A.χ z) * inner ℝ v w := by
  have h1 : BForm.bil (A.normal z) v w = A.χ z * inner ℝ (fderiv ℝ A.q z v) (fderiv ℝ A.q z w) +
      (1 - A.χ z) * inner ℝ v w := by
    rw [normal, map_add, map_smul, map_smul]
    rfl
  have h2 : BForm.bil (A.metric g z) v w =
      BForm.bil (A.tensor g z) v w + BForm.bil (A.normal z) v w := by
    rw [metric, map_add]
    rfl
  rw [h2, bil_tensor, h1]
  ring

/-- The field of a metric is symmetric. -/
theorem bil_metric_symm (g : SymTensor n M) (z v w : Eu A.N) :
    BForm.bil (A.metric g z) v w = BForm.bil (A.metric g z) w v := by
  have h1 := g.2 (A.ρ z) (A.dρ z v) (A.dρ z w)
  rw [bil_metric, bil_metric, real_inner_comm v w,
    real_inner_comm (fderiv ℝ A.q z v) (fderiv ℝ A.q z w)]
  congr 2
  exact congrArg (· + _) h1

/-- Near the image of `M` the field of a metric has no cut-off. -/
theorem bil_metric_of_mem (g : SymTensor n M) {z : Eu A.N} (hz : z ∈ A.O₁) (v w : Eu A.N) :
    BForm.bil (A.metric g z) v w = g.1 (A.ρ z) (A.dρ z v) (A.dρ z w) +
      inner ℝ (fderiv ℝ A.q z v) (fderiv ℝ A.q z w) := by
  rw [bil_metric, A.cutoff_one z hz]
  ring

/-- Near the image of `M` the field of a tensor has no cut-off. -/
theorem bil_tensor_of_mem (k : SymTensor n M) {z : Eu A.N} (hz : z ∈ A.O₁) (v w : Eu A.N) :
    BForm.bil (A.tensor k z) v w = k.1 (A.ρ z) (A.dρ z v) (A.dρ z w) := by
  rw [bil_tensor, A.cutoff_one z hz, one_mul]

theorem subset_O : A.O₁ ⊆ A.O := fun z hz =>
  A.cutoff_support (subset_tsupport _ (by
    rw [Function.mem_support, A.cutoff_one z hz]; exact one_ne_zero))

end Ambient

end DistinctAreas
