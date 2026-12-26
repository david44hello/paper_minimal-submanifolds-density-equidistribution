/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Inputs.Textbook

/-!
# The statements of Theorem 1.1, of the main sentence of the abstract, and the sets in Corollary 1.2

For a closed connected manifold of dimension at least two: the assertion of Theorem 1.1,
independence of the areas of embedded minimal submanifolds, and the space of geodesic nets of
bounded length.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set

namespace DistinctAreas

/-- **The assertion of Theorem 1.1** for a closed connected manifold `M` of dimension `n ≥ 2`. The
set `U` of all metrics with the property (1) is residual in `Met(M)`, and its complement in
`Met(M)` is shy. For every metric `g₀` the set of all smooth functions `u` with `e^{2u} g₀ ∈ U` is
residual, and its complement is shy. -/
def TheoremMain : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n), 2 ≤ n → ConnectedSpace M →
    {g : Met n M | HasIndependentMasses g.1} ∈ residual (Met n M) ∧
    IsShy {g : SymTensor n M | g ∈ Met n M ∧ ¬ HasIndependentMasses g} ∧
    ∀ g₀ ∈ Met n M,
      {u : SmoothFun n M | HasIndependentMasses (conformal u g₀)} ∈ residual (SmoothFun n M) ∧
      IsShy {u : SmoothFun n M | ¬ HasIndependentMasses (conformal u g₀)}

/-- **The areas of the connected closed embedded minimal submanifolds** of `(M, g)`, of all
dimensions from `1` to `n - 1` together, are linearly independent over the rational numbers. A
family of submanifolds `Σ_a` is given by injective minimal immersions `f a` of connected closed
manifolds `S a` of dimension `m a`, whose images `Σ_a` are different subsets of `M`. -/
def HasIndependentAreas {n : ℕ} {M : ClosedManifold n} (g : SymTensor n M) : Prop :=
  ∀ (ι : Type) (m : ι → ℕ) (S : ∀ a, ClosedManifold (m a)) (f : ∀ a, S a → M),
    (∀ a, 1 ≤ m a ∧ m a ≤ n - 1 ∧ ConnectedSpace (S a) ∧ IsMinimalImmersion g (S a) (f a) ∧
      Function.Injective (f a)) →
    (Function.Injective fun a => range (f a)) →
    LinearIndependent ℚ fun a => (areaMeasure g (S a) (f a)).real univ

/-- The geodesic nets of length at most `I`, together with `V = 0`, with the topology of weak
convergence of measures on the bundle of planes. Here `I ≥ 0`. For `I < 0` the set is empty. -/
def netsUpTo {n : ℕ} {M : ClosedManifold n} (g : SymTensor n M) (I : ℝ) :
    Set (FiniteMeasure (Plane n M)) :=
  {V | (V : Measure (Plane n M)).real univ ≤ I ∧
    ((V : Measure (Plane n M)) = 0 ∨ (V : Measure (Plane n M)) ∈ stationaryClass g 1)}

/-- **The main sentence of the abstract:** for almost every metric on a closed connected manifold of
dimension `n ≥ 2` the areas of the connected closed embedded minimal submanifolds, of all positive
dimensions and codimensions together, are linearly independent over the rational numbers, and the
same is true for a residual set of metrics. -/
def AbstractClaim : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n), 2 ≤ n → ConnectedSpace M →
    {g : Met n M | HasIndependentAreas g.1} ∈ residual (Met n M) ∧
    InShyBorel {g : SymTensor n M | g ∈ Met n M ∧ ¬ HasIndependentAreas g}

end DistinctAreas
