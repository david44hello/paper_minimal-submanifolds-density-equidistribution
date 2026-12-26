/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Defs.All
public import DistinctAreas.Paper.ClosedGeodesics

/-!
# Published theorems on widths and on minimal hypersurfaces with bounded index

1. K. Irie, F. C. Marques, A. Neves, *Density of minimal hypersurfaces for generic metrics*, Ann. of
   Math. 187 (2018), Proposition 2.2: the widths are sums of areas of minimal hypersurfaces with
   multiplicities and an index bound.
2. O. Chodosh, C. Mantoulidis, *The p-widths of a surface*, Publ. Math. IHES 137 (2023), Theorem
   1.2: on surfaces the widths are sums of lengths of closed geodesics with multiplicities.
3. B. Sharp, *Compactness of minimal hypersurfaces with bounded index*, J. Differential Geom. 106
   (2017), Theorem A.6 in the version arXiv:1501.02703: compactness for converging metrics.
4. Y. Liokumovich, F. C. Marques, A. Neves, *Weyl law for the volume spectrum*, Ann. of Math. 187
   (2018), Theorem 1.1.

They are stated as propositions about the real objects, and the theorems that use them have them as
hypotheses. The words "modulo 2 cycles" in the sources 2 and 4 mean boundaries here, that is, cycles
in the path component of zero.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-- The varifolds `V j` **converge** to `W`: the integrals of all bounded continuous functions on
the space of planes converge. The varifolds have finite mass wherever this is used. -/
def VarifoldTendsto (V : ℕ → Measure (Plane n M)) (W : Measure (Plane n M)) : Prop :=
  ∀ φ : Plane n M →ᵇ ℝ, Tendsto (fun j => ∫ P, φ P ∂V j) atTop (𝓝 (∫ P, φ P ∂W))

/-- `f : S → M` is an embedding of a connected closed manifold as a **connected closed embedded
minimal submanifold** of `(M, g)`. -/
structure IsEmbeddedMinimal (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) : Prop where
  connected : ConnectedSpace S
  minimal : IsMinimalImmersion g S f
  injective : Function.Injective f

/-- The **Morse index** of the closed minimal immersion `f : S → M` is at least `k`: there is a
smooth family `F a`, `a ∈ ℝ^k`, of maps with `F 0 = f`, for which the second derivative of the area
at `a = 0` is negative in every direction `v ≠ 0`. The normal parts of the `k` first derivatives of
such a family span a space of dimension `k` on which the second variation of the area is negative
definite, and every such space comes from a family. -/
def HasIndexAtLeast (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) (k : ℕ) : Prop :=
  ∃ F : Eu k × S → M, ContMDiff ((𝓡 k).prod (𝓡 m)) (𝓡 n) ∞ F ∧ (∀ x, F (0, x) = f x) ∧
    ∀ v : Eu k, v ≠ 0 →
      iteratedDeriv 2 (fun s : ℝ => (areaMeasure g S fun x => F (s • v, x)).real univ) 0 < 0

/-- The **Morse index** of a closed minimal immersion. -/
noncomputable def morseIndex (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) : ℕ∞ :=
  ⨆ (k : ℕ) (_ : HasIndexAtLeast g S f k), (k : ℕ∞)

/-- **The widths are realized by minimal hypersurfaces** (Irie, Marques, Neves, Proposition 2.2).
Let `M` be a closed connected manifold of dimension `3 ≤ n ≤ 7`. For every metric `g` and every
`p ≥ 1` there are finitely many disjoint connected closed embedded minimal hypersurfaces
`Σ_1, ..., Σ_N`, `N ≥ 1`, and integers `q_a ≥ 1` such that `ω_p(g) = ∑ q_a area (Σ_a)` and the sum
of the indices of the `Σ_a` is at most `p`. In the source the `Σ_a` need not be connected. Here they
are replaced by their components, areas and indices add. There is at least one, because
`ω_p(g) > 0`. -/
def WidthsRealizedByHypersurfaces : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n), 3 ≤ n → n ≤ 7 → ConnectedSpace M → ∀ g ∈ Met n M,
    ∀ p : ℕ, 1 ≤ p → ∃ (N : ℕ) (S : Fin N → ClosedManifold (n - 1)) (f : ∀ a, S a → M)
      (q : Fin N → ℕ), 1 ≤ N ∧ (∀ a, IsEmbeddedMinimal g (S a) (f a) ∧ 1 ≤ q a) ∧
      (∀ a b, a ≠ b → Disjoint (range (f a)) (range (f b))) ∧
      width g p = ∑ a, q a * areaMeasure g (S a) (f a) univ ∧
      ∑ a, morseIndex g (S a) (f a) ≤ p

/-- **The widths of a surface are realized by closed geodesics** (Chodosh, Mantoulidis, Theorem
1.2). Let `M` be a closed connected surface. For every metric `g` and every `p ≥ 1` there are
finitely many primitive closed geodesics `σ_1, ..., σ_N`, `N ≥ 1`, no two of them the same up to the
starting point and the orientation, and integers `q_a ≥ 1` such that `ω_p(g) = ∑ q_a length (σ_a)`.
There is at least one, because `ω_p(g) > 0`. -/
def WidthsRealizedByGeodesics : Prop :=
  ∀ M : ClosedManifold 2, ConnectedSpace M → ∀ g ∈ Met 2 M, ∀ p : ℕ, 1 ≤ p →
    ∃ (N : ℕ) (σ : Fin N → ℝ → M) (q : Fin N → ℕ), 1 ≤ N ∧
      (∀ a, IsPrimitiveGeodesic g (σ a) ∧ 1 ≤ q a) ∧
      (∀ a b, a ≠ b → ¬ SameUpToOrientation (σ a) (σ b)) ∧
      width g p = ∑ a, q a * ENNReal.ofReal (curveLength g (σ a))

/-- **Compactness of minimal hypersurfaces with bounded area and index** (Sharp, Theorem A.6). Let
`M` be a closed connected manifold of dimension `3 ≤ n ≤ 7`, and let the metrics `g_j` converge
smoothly to the metric `g`. Connected closed embedded minimal hypersurfaces `Σ_j` of `(M, g_j)` with
area at most `Λ` and index at most `I` have a subsequence that converges as varifolds to a connected
closed embedded minimal hypersurface `Σ` of `(M, g)` with a multiplicity `q ≥ 1`, and the index of
`Σ` is at most `I`. The multiplicity is the constant number of leaves in the source. The areas are
measured there with a fixed metric, which is the same up to a constant factor, since the metrics
converge. -/
def CompactnessBoundedIndex : Prop :=
  ∀ (n : ℕ) (M : ClosedManifold n), 3 ≤ n → n ≤ 7 → ConnectedSpace M →
    ∀ (s : ℕ → SymTensor n M) (g : SymTensor n M), (∀ j, s j ∈ Met n M) → g ∈ Met n M →
    Tendsto s atTop (𝓝 g) →
    ∀ (S : ℕ → ClosedManifold (n - 1)) (f : ∀ j, S j → M) (Λ : ℝ) (I : ℕ),
    (∀ j, IsEmbeddedMinimal (s j) (S j) (f j) ∧
      (areaMeasure (s j) (S j) (f j)).real univ ≤ Λ ∧ morseIndex (s j) (S j) (f j) ≤ I) →
    ∃ (φ : ℕ → ℕ) (T : ClosedManifold (n - 1)) (h : T → M) (q : ℕ), StrictMono φ ∧ 1 ≤ q ∧
      IsEmbeddedMinimal g T h ∧ morseIndex g T h ≤ I ∧
      VarifoldTendsto (fun j => immersedVarifold (s (φ j)) (S (φ j)) (f (φ j)))
        (q • immersedVarifold g T h)

/-- The volume of `M` for the metric `g`. -/
noncomputable def totalVolume (g : SymTensor n M) : ℝ := (areaMeasure g M id).real univ

/-- **The Weyl law for the widths** (Liokumovich, Marques, Neves, Theorem 1.1), for closed connected
manifolds: for every dimension `n ≥ 2` there is a constant `a > 0` such that
`ω_p(g) p^(-1/n) → a vol_g(M)^((n-1)/n)` as `p → ∞`, for every closed connected Riemannian manifold
`(M, g)` of dimension `n`. -/
def WeylLaw : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ a : ℝ, 0 < a ∧ ∀ M : ClosedManifold n, ConnectedSpace M → ∀ g ∈ Met n M,
    Tendsto (fun p : ℕ => (width g p).toReal * (p : ℝ) ^ (-(1 / n : ℝ))) atTop
      (𝓝 (a * totalVolume g ^ ((n - 1 : ℝ) / n)))

end DistinctAreas
