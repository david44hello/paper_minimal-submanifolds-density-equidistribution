/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Inputs.Textbook

/-!
# Closed geodesics

The objects of Corollary 1.2 (c): closed geodesics, primitive ones, their lengths, and equality up
to the choice of the starting point and the orientation.
-/

@[expose] public section

open scoped Manifold ContDiff
open MeasureTheory Set

namespace DistinctAreas

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]

/-- `γ : ℝ → M` is a **closed geodesic**, parametrized with period `1`: a smooth periodic curve of
constant positive speed whose energy `∫_0^1 g (γ', γ')` is critical under all smooth variations by
curves of period `1`. -/
structure IsClosedGeodesic (g : SymTensor n M) (γ : ℝ → M) : Prop where
  smooth : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ
  periodic : ∀ t, γ (t + 1) = γ t
  speed : ∃ l : ℝ, 0 < l ∧ ∀ t, curveForm g γ t = l ^ 2
  critical : ∀ Ψ : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ Ψ → (∀ t, Ψ (0, t) = γ t) →
    (∀ s t, Ψ (s, t + 1) = Ψ (s, t)) →
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, curveForm g (fun t => Ψ (s, t)) t) 0 0

/-- A closed geodesic is **primitive** if it runs through its image only once: `1` is its smallest
period. -/
structure IsPrimitiveGeodesic (g : SymTensor n M) (γ : ℝ → M) : Prop extends
    IsClosedGeodesic g γ where
  primitive : ∀ T : ℝ, 0 < T → T < 1 → ∃ t, γ (t + T) ≠ γ t

/-- Two curves of period `1` are the same **up to the starting point and the orientation**. -/
def SameUpToOrientation (γ δ : ℝ → M) : Prop :=
  ∃ t₀ : ℝ, (∀ t, δ t = γ (t₀ + t)) ∨ ∀ t, δ t = γ (t₀ - t)

/-- The length of a `C¹` curve on the unit interval. -/
noncomputable def curveLength (g : SymTensor n M) (γ : ℝ → M) : ℝ :=
  ∫ t in (0 : ℝ)..1, √(curveForm g γ t)

end DistinctAreas
