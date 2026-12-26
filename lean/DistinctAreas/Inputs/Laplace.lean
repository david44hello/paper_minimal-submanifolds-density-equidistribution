/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Defs.All

/-!
# Published theorems that the proof of Theorem 1.1 uses: the Laplace equation

1. Solvability of the Laplace equation for smooth functions on a closed connected Riemannian
   manifold (T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Theorem 4.7).
2. The interior Schauder estimate for elliptic equations of second order in `ℝ^m` (D. Gilbarg,
   N. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Corollary 6.3; Aubin,
   Section 3.61).

They are stated as propositions about the real objects, and the theorems that use them have them as
hypotheses.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set

namespace DistinctAreas

/-- The scalar product of two covectors at `x` for the metric `h`: `∑ h^{ij} a_i b_j`. -/
noncomputable def covectorInner {m : ℕ} {S : ClosedManifold m} (h : SymTensor m S) (x : S)
    (a b : TangentSpace (𝓡 m) x →L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m,
    ((gram h x fun l : Fin m => (EuclideanSpace.single l (1 : ℝ) : Eu m))⁻¹ i j) *
      a (EuclideanSpace.single i (1 : ℝ) : Eu m) * b (EuclideanSpace.single j (1 : ℝ) : Eu m)

/-- **Solvability of the Laplace equation.** Let `(S, h)` be a closed connected Riemannian manifold
of dimension `m ≥ 1`. For every smooth function `f` with mean value zero there is a smooth function
`u` with `-Δ u = f`, that is `∫ ⟨du, dv⟩ = ∫ f v` for all smooth functions `v`. -/
def LaplaceSolvability : Prop :=
  ∀ (m : ℕ) (S : ClosedManifold m), 1 ≤ m → ConnectedSpace S → ∀ h ∈ Met m S,
    ∀ f : SmoothFun m S, ∫ x, f x ∂(areaMeasure h S id) = 0 →
      ∃ u : SmoothFun m S, ∀ v : SmoothFun m S,
        ∫ x, covectorInner h x (mfderiv (𝓡 m) 𝓘(ℝ) u x) (mfderiv (𝓡 m) 𝓘(ℝ) v x)
          ∂(areaMeasure h S id) = ∫ x, f x * v x ∂(areaMeasure h S id)

/-- The partial derivative of a differentiable function on `ℝ^m`. -/
noncomputable def partialDeriv {m : ℕ} (i : Fin m) (u : Eu m → ℝ) (y : Eu m) : ℝ :=
  fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))

/-- The operator `∑ a_{ij} ∂_i ∂_j u + ∑ b_i ∂_i u` for a twice differentiable function `u`. -/
noncomputable def ellipticOperator {m : ℕ} (a : Eu m → Fin m → Fin m → ℝ) (b : Eu m → Fin m → ℝ)
    (u : Eu m → ℝ) (y : Eu m) : ℝ :=
  ∑ i, ∑ j, a y i j * partialDeriv i (partialDeriv j u) y + ∑ i, b y i * partialDeriv i u y

/-- **The interior Schauder estimate** for elliptic operators with smooth coefficients and smooth
functions `u`, on two concentric balls and for a Hölder exponent `0 < β < 1`: if `u` and `L u` are
bounded by `Λ` on the larger ball and the Hölder constant of `L u` there is at most `Λ`, then the
derivatives of `u` of order one and two on the smaller ball are bounded by `C Λ`, and the Hölder
constants of the second derivatives are at most `C Λ`. The constant `C` does not depend on `u` or
`Λ`. -/
def SchauderEstimate : Prop :=
  ∀ (m : ℕ) (a : Eu m → Fin m → Fin m → ℝ) (b : Eu m → Fin m → ℝ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
    (∀ y i j, a y i j = a y j i) →
    (∀ (y : Eu m) (ξ : Fin m → ℝ), ξ ≠ 0 → 0 < ∑ i, ∑ j, a y i j * ξ i * ξ j) →
    ∀ β : ℝ, 0 < β → β < 1 → ∀ (p : Eu m) (r R : ℝ), 0 < r → r < R →
      ∃ C : ℝ, ∀ u : Eu m → ℝ, ContDiff ℝ ∞ u → ∀ Λ : ℝ,
        (∀ y ∈ Metric.ball p R, |u y| ≤ Λ ∧ |ellipticOperator a b u y| ≤ Λ) →
        (∀ y ∈ Metric.ball p R, ∀ z ∈ Metric.ball p R,
          |ellipticOperator a b u y - ellipticOperator a b u z| ≤ Λ * dist y z ^ β) →
        (∀ y ∈ Metric.closedBall p r, ∀ i j,
          |partialDeriv i u y| ≤ C * Λ ∧ |partialDeriv i (partialDeriv j u) y| ≤ C * Λ) ∧
        ∀ y ∈ Metric.closedBall p r, ∀ z ∈ Metric.closedBall p r, ∀ i j,
          |partialDeriv i (partialDeriv j u) y - partialDeriv i (partialDeriv j u) z| ≤
            C * Λ * dist y z ^ β

end DistinctAreas
