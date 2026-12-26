/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Width.Derivative
public import DistinctAreas.Equidistribution.Volume

/-!
# The trace defect of a varifold

For a metric `g`, a tensor `k` and a varifold `V` of dimension `n - 1` the trace defect is the
difference of the average of `tr_S k` over `V` and of `(n - 1) / n` times the average of `tr_g k`
over `M`. Theorem 1.4 says that averages of the defects over a sequence of widths tend to zero.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- `(n - 1) / n` times the average of the trace of `k` over `M`. -/
noncomputable def meanTrace (g k : SymTensor n M) : ℝ :=
  (n - 1 : ℝ) / n * ((1 / totalVolume g) * ∫ x, planeTrace g k ⟨x, ⊤⟩ ∂(areaMeasure g M id))

/-- The **trace defect** of the varifold `V` for the tensor `k`. -/
noncomputable def traceDefect (g k : SymTensor n M) (V : Measure (Plane n M)) : ℝ :=
  2 * massDerivative g k V / V.real univ - meanTrace g k

/-- The metrics for which every width `ω_p` with `p ≥ j` has a realizing varifold whose trace defect
for `k` is at least `1 / (I + 1)`. Here `B p` is a class that realizes the width `ω_p`. -/
def defectSet (B : ℕ → SymTensor n M → Set (Measure (Plane n M))) (k : SymTensor n M) (I j : ℕ) :
    Set (SymTensor n M) :=
  {g | g ∈ Met n M ∧ ∀ p, j ≤ p → 1 ≤ p → ∃ V ∈ realizers (B p) p g,
    1 / ((I : ℝ) + 1) ≤ traceDefect g k V}

end DistinctAreas
