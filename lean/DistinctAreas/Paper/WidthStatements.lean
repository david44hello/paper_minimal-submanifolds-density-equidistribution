/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Inputs.Widths

/-!
# The statement of Theorem 1.4 in codimension one

It is stated for closed connected manifolds of dimension `2 ≤ n ≤ 7` and cycles of dimension
`n - 1`: hypersurfaces for `3 ≤ n ≤ 7` and curves on surfaces for `n = 2`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Bundle

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- The varifolds that realize the widths `ω_{P 0}(g), ω_{P 1}(g), ...` are **equidistributed on
average**: for every continuous symmetric 2-tensor `k` the quotient of `∑_{i < q} ∫ tr_S k dV_i` and
`∑_{i < q} ω_{P i}(g)` tends to `(m / n) (1 / vol M) ∫ tr_g k dvol` with `m = n - 1`. Here `V_i` is
any element of `S_{n-1}(g)` with the mass `ω_{P i}(g)`. The first condition says that there is such
an element for every `i`. If `g` has the property (1) and `n ≥ 2`, there is at most one, by
Corollary 1.2 (a). -/
def IsEquidistributed (g : SymTensor n M) (P : ℕ → ℕ) : Prop :=
  (∀ i, ∃ V ∈ stationaryClass g (n - 1), V univ = width g (P i)) ∧
  ∀ V : ℕ → Measure (Plane n M),
    (∀ i, V i ∈ stationaryClass g (n - 1) ∧ V i univ = width g (P i)) →
    ∀ k : ContinuousTensor M,
      Tendsto (fun q : ℕ => (∑ i ∈ Finset.range q, ∫ S, k.trace g S ∂V i) /
        ∑ i ∈ Finset.range q, (width g (P i)).toReal) atTop
        (𝓝 ((n - 1 : ℝ) / n * ((1 / totalVolume g) *
          ∫ x, k.trace g ⟨x, ⊤⟩ ∂(areaMeasure g M id))))

/-- **Theorem 1.4** in codimension one. There is a residual set `U'` of metrics with the property
(1) whose complement in the set of metrics is shy, such that for every `g ∈ U'` there are integers
`p_i → ∞` for which the varifolds that realize the widths `ω_{p_i}(g)` are equidistributed on
average. -/
def TheoremEquidistribution : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n), 2 ≤ n → n ≤ 7 → ConnectedSpace M →
    ∃ U' : Set (SymTensor n M), U' ⊆ {g | g ∈ Met n M ∧ HasIndependentMasses g} ∧
      {g : Met n M | g.1 ∈ U'} ∈ residual (Met n M) ∧
      IsShy {g : SymTensor n M | g ∈ Met n M ∧ g ∉ U'} ∧
      ∀ g ∈ U', ∃ P : ℕ → ℕ, (∀ i, 1 ≤ P i) ∧ Tendsto P atTop atTop ∧ IsEquidistributed g P

end DistinctAreas
