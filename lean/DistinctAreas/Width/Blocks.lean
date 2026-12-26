/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Inputs.Widths
public import DistinctAreas.Main.Assembly

/-!
# Classes of minimal objects that realize a width

For hypersurfaces the class consists of the varifolds of connected closed embedded minimal
hypersurfaces with an index bound, and for curves on surfaces of the varifolds of closed geodesics.
The proof of Theorem 1.3 uses only three properties of such a class: its elements belong to
`S_{n-1}(g)`, the width is the mass of a finite sum of elements, and bounded sequences of elements
for converging metrics have limits in the class, up to a multiplicity.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- The class `B g` of varifolds, for each metric `g`, **realizes the width** `ω_p`. -/
structure RealizesWidth (p : ℕ) (B : SymTensor n M → Set (Measure (Plane n M))) : Prop where
  mem : ∀ g ∈ Met n M, ∀ V ∈ B g, V ∈ stationaryClass g (n - 1)
  realized : ∀ g ∈ Met n M, ∃ (N : ℕ) (V : Fin N → Measure (Plane n M)), 1 ≤ N ∧
    (∀ a, V a ∈ B g) ∧ width g p = ∑ a, V a univ
  compact : ∀ (s : ℕ → SymTensor n M) (g : SymTensor n M), (∀ j, s j ∈ Met n M) → g ∈ Met n M →
    Tendsto s atTop (𝓝 g) → ∀ (V : ℕ → Measure (Plane n M)) (Λ : ℝ),
    (∀ j, V j ∈ B (s j) ∧ (V j).real univ ≤ Λ) →
    ∃ (φ : ℕ → ℕ) (W : Measure (Plane n M)) (q : ℕ), StrictMono φ ∧ 1 ≤ q ∧ W ∈ B g ∧
      VarifoldTendsto (fun j => V (φ j)) (q • W)

/-- The set `T_p(g)`: the finite sums of elements of the class whose mass is the width `ω_p(g)`. -/
def realizers (B : SymTensor n M → Set (Measure (Plane n M))) (p : ℕ) (g : SymTensor n M) :
    Set (Measure (Plane n M)) :=
  {V | (∃ (N : ℕ) (W : Fin N → Measure (Plane n M)), 1 ≤ N ∧ (∀ a, W a ∈ B g) ∧ V = ∑ a, W a) ∧
    V univ = width g p}

end DistinctAreas
