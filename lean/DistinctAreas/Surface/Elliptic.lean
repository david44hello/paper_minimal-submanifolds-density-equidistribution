/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.Lagrangian
public import DistinctAreas.Analysis.HilbertFredholm
public import DistinctAreas.Inputs.Laplace
public import DistinctAreas.Surface.PrincipalPart

/-!
# Elliptic operators on the space of jets are Fredholm operators

The Laplace operator of a metric on `S` is a Fredholm operator from the space of jets to the space
of gradients. So is every operator whose quadratic form has the principal part of a metric.
-/

@[expose] public section

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open MeasureTheory Set Filter Metric

namespace DistinctAreas

variable {m N : ℕ} {S : ClosedManifold m} (B : Ambient S)

namespace Ambient

/-- The volume measure of a metric is finite. -/
theorem isFiniteMeasure_vol {h : SymTensor m S} (hh : h ∈ Met m S) :
    IsFiniteMeasure (B.vol h) := by
  have _ := hh -- the proof does not need that `h` is positive definite
  exact isFiniteMeasure_areaMeasure h

/-- The volume of every nonempty open set is positive. -/
theorem isOpenPosMeasure_vol {h : SymTensor m S} (hh : h ∈ Met m S) :
    (B.vol h).IsOpenPosMeasure :=
  isOpenPosMeasure_areaMeasure hh

/-- **Integration by parts** for the volume measure of a metric. -/
theorem exists_divergence {h : SymTensor m S} (hh : h ∈ Met m S) :
    ∃ d : Smth S (Fin B.N → ℝ), B.IsDivergence (B.vol h) d :=
  B.exists_divergence_vol hh

/-- The first jets, as a map from the space of jets to a Hölder space. -/
theorem exists_jet1Hol : ∃ J : B.JetSpace (Eu N) →L[ℝ] B.Hol (Jet1 B.N (Eu N)),
    (∀ u (x : B.Pt), (J u).1.1 x = B.jet1At u x) ∧ IsCompactOperator J :=
  B.exists_jet1_compact (Eu N)

/-- **The Laplace operator is a Fredholm operator** on functions with values in `ℝ^N`. The
solvability of the Laplace equation and the Schauder estimate are hypotheses, and `S` has dimension
`m ≥ 1`. -/
theorem exists_laplace (hL : LaplaceSolvability) (hE : SchauderEstimate) {h : SymTensor m S}
    (hm : 1 ≤ m) (hh : h ∈ Met m S) :
    ∃ Λ : B.JetSpace (Eu N) →L[ℝ] B.GradSpace (Eu N), Λ.IsFredholm ∧
      ∀ φ ψ : Smth S (Eu N),
        ∫ x : B.Pt, inner ℝ (B.gradAt (Λ (B.toJet (Eu N) φ)) x) (ψ x) ∂(B.vol h) =
        ∫ x : B.Pt, B.gradForm h x (euclid N) (B.D φ x) (B.D ψ x) ∂(B.vol h) :=
  B.exists_laplace_op hL hE hm hh N

/-- **Fredholm criterion.** Let the quadratic form of the operator `J` be the sum of the principal
form of a metric `h` on `S` and a smooth field `b` of scalar products, and of a smooth form `R` in
the first jets without a product of two derivatives. Then `J` is a Fredholm operator. The
solvability of the Laplace equation and the Schauder estimate are hypotheses, and `S` has dimension
`m ≥ 1`. -/
theorem isFredholm_of_principal (hL : LaplaceSolvability) (hE : SchauderEstimate)
    {h : SymTensor m S} (hm : 1 ≤ m) (hh : h ∈ Met m S) (b : Smth S (BForm (Eu N)))
    (hbs : ∀ x v w, BForm.bil (b x) v w = BForm.bil (b x) w v)
    (hbp : ∀ x v, v ≠ 0 → 0 < BForm.bil (b x) v v) (R : Smth S (BForm (Jet1 B.N (Eu N))))
    (hR : ∀ x C C', BForm.bil (R x) (0, C) (0, C') = 0)
    (J : B.JetSpace (Eu N) →L[ℝ] B.GradSpace (Eu N))
    (hJ : ∀ φ ψ : Smth S (Eu N),
      ∫ x : B.Pt, inner ℝ (B.gradAt (J (B.toJet (Eu N) φ)) x) (ψ x) ∂(B.vol h) =
        ∫ x : B.Pt, (B.gradForm h x (b x) (B.D φ x) (B.D ψ x) +
          BForm.bil (R x) (B.jet1 φ x) (B.jet1 ψ x)) ∂(B.vol h)) : J.IsFredholm :=
  B.isFredholm_of_principal_form hL hE hm hh b hbs hbp R hR J hJ

end Ambient

end DistinctAreas
