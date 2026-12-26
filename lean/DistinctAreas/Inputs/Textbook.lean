/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Defs.All

/-!
# A published theorem that the proof of Theorem 1.1 uses: the structure of stationary networks

A stationary integral 1-varifold on a closed Riemannian manifold consists of finitely many geodesic
segments with integer multiplicities (W. K. Allard, F. J. Almgren, *The structure of stationary one
dimensional varifolds with positive density*, Invent. Math. 34 (1976), 83-97).

It is stated as a proposition about the real objects, and the theorems that use it have it as a
hypothesis. The two facts on elliptic equations are in `Inputs/Laplace`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology NNReal
open MeasureTheory Set

namespace DistinctAreas

section Networks

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]

/-- The value `k (γ', γ')` of a tensor on the velocity of a differentiable curve. -/
noncomputable def curveForm (k : SymTensor n M) (γ : ℝ → M) (t : ℝ) : ℝ :=
  k.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ))

/-- `γ` is a **geodesic segment** on the unit interval: a smooth curve with constant positive speed
whose energy `∫_0^1 g (γ', γ')` is critical under all smooth variations with fixed end points. -/
structure IsGeodesicSegment (g : SymTensor n M) (γ : ℝ → M) : Prop where
  smooth : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ
  speed : ∃ l : ℝ, 0 < l ∧ ∀ t, curveForm g γ t = l ^ 2
  critical : ∀ Ψ : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ Ψ → (∀ t, Ψ (0, t) = γ t) →
    (∀ s, Ψ (s, 0) = γ 0 ∧ Ψ (s, 1) = γ 1) →
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, curveForm g (fun t => Ψ (s, t)) t) 0 0

/-- The varifold of a `C¹` curve on the unit interval. -/
noncomputable def curveVarifold (g : SymTensor n M) (γ : ℝ → M) : Measure (Plane n M) :=
  pieceVarifold g (fun y : Eu 1 => γ (y 0)) {y | y 0 ∈ Icc (0 : ℝ) 1}

end Networks

/-- **Structure of stationary integral 1-varifolds.** On a closed Riemannian manifold a stationary
integral 1-varifold is a finite sum of geodesic segments with positive integer multiplicities. -/
def StationaryNetworks : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n) (g : SymTensor n M), g ∈ Met n M →
    ∀ V : Measure (Plane n M), IsIntegralVarifold 1 g V → IsStationary g V →
      ∃ (r : ℕ) (q : Fin r → ℕ) (γ : Fin r → ℝ → M),
        (∀ e, 0 < q e ∧ IsGeodesicSegment g (γ e)) ∧ V = ∑ e, q e • curveVarifold g (γ e)

end DistinctAreas
