/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Defs.Cycles
public import MinimalEquidistribution.Defs.CubicalCohomology
public import DistinctAreas.Width.Continuity

/-!
# General `m`-cycle widths, admissible families, almost minimizing varifolds, and equidistribution

We define the real objects of Sections 1, 2, 4, and 5 of the paper:
* the path component of zero `\mathcal Z_m(M; \mathbb Z_2)_0`, mass-continuous and flat-continuous
  maps from cubical complexes, flat homotopies, no concentration of mass, `p`-sweepouts, and
  general `m`-cycle `p`-widths `\omega_p^m(g)` (`1 ≤ m ≤ n - 1`);
* finite `m`-varifolds (`IsMVarifold m V`, concentrated on `m`-dimensional tangent planes with
  finite mass), local stationarity (`IsStationaryIn g U V`), local stability (`IsStableIn g U V`
  with genuine second differentiability), and local optimal hypersurface regularity
  (`HasOptimalRegularityIn g U V` with topological embeddings `Topology.IsEmbedding`);
* geodesic balls `B(z, r)` and annuli `A(z; s, r)`, `b`-admissible families of `3^{2(n-m)b+1}`
  concentric annuli, `Definition 4.1` (`IsAlmostMinimizingIn`, `IsAlmostMinimizingInAnnuli`);
* `\mathcal{IV}_m(g)`, `\mathcal V_b^m(g)`, and `\mathcal S_p^m(g)`;
* the discrepancy `d(g, λ)` and Borel equidistribution set `\mathcal G` of Section 5.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace MinimalEquidistribution
open scoped RegistryInstances

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Path component of zero, continuity modes, homotopies, and no concentration of mass -/

section CycleTopology

/-- The zero mod-2 integral `m`-cycle. -/
theorem isMod2Cycle_zero (m : ℕ) (M : ClosedManifold n) : IsMod2Cycle (0 : RectChain m M) :=
  fun hm => by
    let A := canonicalAmbient M
    refine ⟨IntRectCurrent.zero A m, IntRectCurrent.zero A (m - 1), ?_, fun α => by
      simp [IntRectCurrent.eval, IntRectCurrent.zero]⟩
    refine ⟨RectRep.zero m M, rfl, fun g _ => ?_⟩
    have hcarrier : (RectRep.zero m M).carrier = ∅ := by simp [RectRep.carrier, RectRep.zero]
    have hodd : (IntRectCurrent.zero A m).oddCarrier = ∅ :=
      IntRectCurrent.oddCarrier_eq_empty_of_theta_zero _ fun _ => rfl
    rw [hcarrier, hodd, symmDiff_self]
    change hausdorffArea (riemDist g) m ∅ = 0
    unfold hausdorffArea
    suffices h0 : (⨆ (r : ℝ≥0∞) (_ : 0 < r),
        ⨅ (t : ℕ → Set M) (_ : (∅ : Set M) ⊆ ⋃ i, t i) (_ : ∀ i, setDiam (riemDist g) (t i) ≤ r),
          ∑' i, ⨆ _ : (t i).Nonempty, setDiam (riemDist g) (t i) ^ m) = 0 by
      rw [h0, mul_zero]
    refine le_antisymm (iSup₂_le fun r _ => ?_) (bot_le)
    refine iInf_le_of_le (fun _ => ∅) (iInf_le_of_le (empty_subset _) (iInf_le_of_le ?_ ?_))
    · intro i; simp [setDiam]
    · simp

noncomputable def zeroCycle (m : ℕ) (M : ClosedManifold n) : Mod2Cycle m M :=
  ⟨0, isMod2Cycle_zero m M⟩

/-- The path component `\mathcal Z_m(M; \mathbb Z_2)_0` of the zero cycle in the flat topology. -/
def ZeroCycleComp (m : ℕ) (M : ClosedManifold n) : Set (Mod2Cycle m M) :=
  pathComponent (zeroCycle m M)

/-- A map `Φ : X → Mod2Cycle m M` is **mass-continuous** (for `g ∈ Met n M`, hence for all
metrics on compact `M`) if `x ↦ \mathbf M_g(Φ(x) - Φ(x₀))` tends to `0` as `x → x₀`. -/
def IsMassContinuous {X : Type*} [TopologicalSpace X] (g : SymTensor n M) (hg : g ∈ Met n M)
    (Φ : X → Mod2Cycle m M) : Prop :=
  ∀ x₀ : X, Tendsto (fun x => ((Φ x).1 - (Φ x₀).1).mass g hg) (𝓝 x₀) (𝓝 0)

/-- A map `Φ : X → Mod2Cycle m M` is **`\mathbf F`-continuous** if it is flat-continuous and
`x ↦ |Φ(x)|_g` is continuous for Pitts' metric `\mathbf F`. -/
def IsFContinuous {X : Type*} [TopologicalSpace X] (g : SymTensor n M) (hg : g ∈ Met n M)
    (Φ : X → Mod2Cycle m M) : Prop :=
  Continuous Φ ∧ ∀ x₀ : X, Tendsto (fun x => pittsDist ((Φ x).varifold g hg)
    ((Φ x₀).varifold g hg)) (𝓝 x₀) (𝓝 0)

/-- Two flat-continuous maps `Φ₁, Φ₂ : X → Mod2Cycle m M` are **homotopic in the flat topology**. -/
def IsFlatHomotopic {X : Type*} [TopologicalSpace X] (Φ₁ Φ₂ : X → Mod2Cycle m M) : Prop :=
  ∃ H : C(unitInterval × X, Mod2Cycle m M),
    (∀ x, H (0, x) = Φ₁ x) ∧ (∀ x, H (1, x) = Φ₂ x)

/-- Mass of a cycle `T` inside an arbitrary set `B ⊆ M`, computed directly from the weight measure
of its associated integral varifold `|T|_g`: `\| |T|_g \|(B) = |T|_g(π⁻¹ B)`. -/
noncomputable def cycleWeight (g : SymTensor n M) (hg : g ∈ Met n M) (T : Mod2Cycle m M)
    (B : Set M) : ℝ≥0∞ :=
  (T.varifold g hg) (Plane.pt ⁻¹' B)

/-- Clean metric-independent no-concentration-of-mass predicate using `cycleWeight`:
`\sup_{x ∈ X, z ∈ M} \|Φ(x)\|_g(B_g(z, r)) → 0` as `r → 0⁺`. -/
def NoMassConcentration {X : Type*} (g : SymTensor n M) (hg : g ∈ Met n M)
    (Φ : X → Mod2Cycle m M) : Prop :=
  Tendsto (fun r : ℝ≥0∞ => ⨆ (x : X) (z : M), cycleWeight g hg (Φ x) {y : M | riemDist g z y < r})
    (𝓝[>] 0) (𝓝 0)

end CycleTopology

/-! ### `p`-sweepouts and general `m`-cycle `p`-widths `\omega_p^m(g)` -/

section GeneralWidths

/-- A flat-continuous map `Φ : |X| → \mathcal Z_m(M; \mathbb Z_2)_0` from a finite cubical complex
`X ⊆ [0, 1]^N` is a **`p`-sweepout** (for a cohomology generator `λ ∈ H^{n-m}(\mathcal Z_m(M; \mathbb Z_2)_0; \mathbb Z_2)`)
if `(Φ^* λ)^p ≠ 0`, `Φ` has bounded mass, and `Φ` has no concentration of mass. -/
def IsMSweepout (m p : ℕ) (lam : Cocycle (ZeroCycleComp m M) (n - m))
    (g : SymTensor n M) (hg : g ∈ Met n M) {N L : ℕ} (X : CubicalComplex N L)
    (Φ : C(X.carrier, ZeroCycleComp m M)) : Prop :=
  HasNonzeroCupPow (cochainPullback Φ lam.1) p ∧
  (⨆ x : X.carrier, (Φ x).1.mass g hg) ≠ ⊤ ∧
  NoMassConcentration g hg (fun x : X.carrier => (Φ x).1)

/-- The **`p`-width** `\omega_p^m(g)` of `(M, g)` for mod-2 integral `m`-cycles (`1 ≤ m ≤ n - 1`,
`p ≥ 1`), with respect to the cohomology class `lam ∈ H^{n-m}(\mathcal Z_m(M; \mathbb Z_2)_0; \mathbb Z_2)`. -/
noncomputable def mWidth (m : ℕ) (lam : Cocycle (ZeroCycleComp m M) (n - m))
    (g : SymTensor n M) (hg : g ∈ Met n M) (p : ℕ) : ℝ≥0∞ :=
  ⨅ (N : ℕ) (L : ℕ) (X : CubicalComplex N L) (Φ : C(X.carrier, ZeroCycleComp m M))
    (_ : IsMSweepout m p lam g hg X Φ), ⨆ x : X.carrier, (Φ x).1.mass g hg

end GeneralWidths

/-! ### Geodesic balls, annuli, admissible families, and almost minimizing varifolds -/

section AlmostMinimizing

/-- The open geodesic ball `B_g(z, r) = \{x \in M : \operatorname{dist}_g(z, x) < r\}`. -/
def geodesicBall (g : SymTensor n M) (z : M) (r : ℝ) : Set M :=
  {x : M | riemDist g z x < ENNReal.ofReal r}

/-- For `0 < s < r`, the open geodesic annulus `A_g(z; s, r) = \{x \in M : s < \operatorname{dist}_g(z, x) < r\}`. -/
def geodesicAnnulus (g : SymTensor n M) (z : M) (s r : ℝ) : Set M :=
  {x : M | ENNReal.ofReal s < riemDist g z x ∧ riemDist g z x < ENNReal.ofReal r}

/-- The cubical dimension `N_b = 2 (n - m) b + 1` in Section 2 and Proposition 4.2. -/
def admissibleDim (n m b : ℕ) : ℕ :=
  2 * (n - m) * b + 1

/-- The number `c_b = 3^{2(n-m)b + 1}` of annuli in a `b`-admissible family. -/
def admissibleCount (n m b : ℕ) : ℕ :=
  3 ^ (admissibleDim n m b)

/-- A **`b`-admissible family** of `c_b = 3^{2(n-m)b + 1}` concentric annuli `A_i = A_g(z; s_i, r_i)`
with common center `z ∈ M` and `r_{i+1} ≤ s_i / 5` for `1 ≤ i < c_b`. -/
def IsAdmissibleFamily (g : SymTensor n M) (m b : ℕ)
    (A : Fin (admissibleCount n m b) → Set M) : Prop :=
  ∃ (z : M) (s r : Fin (admissibleCount n m b) → ℝ),
    (∀ i, 0 < s i ∧ s i < r i ∧ A i = geodesicAnnulus g z (s i) (r i)) ∧
    ∀ (i : Fin (admissibleCount n m b)) (hi : i.1 + 1 < admissibleCount n m b),
      r ⟨i.1 + 1, hi⟩ ≤ s i / 5

/-- A measure `V` on `Plane n M` is a **finite `m`-varifold** if `V univ ≠ ⊤` and `V` is
concentrated on `m`-dimensional tangent planes (`Module.finrank ℝ P.dir = m`). -/
def IsMVarifold (m : ℕ) (V : Measure (Plane n M)) : Prop :=
  V univ ≠ ⊤ ∧ V {P : Plane n M | Module.finrank ℝ P.dir ≠ m} = 0

/-- **Definition 4.1 (`\mathfrak A(U; ε, δ)`):** a cycle `T ∈ \mathcal Z_m(M; \mathbb Z_2)` belongs
to `\mathfrak A(U; ε, δ)` if every finite sequence `T = T_0, T_1, …, T_q` in `\mathcal Z_m(M; \mathbb Z_2)`
with `\operatorname{spt}(T_i - T) ⊆ U`, `\mathbf M_g(T_i - T_{i-1}) ≤ δ`, and
`\mathbf M_g(T_i) ≤ \mathbf M_g(T) + δ` satisfies `\mathbf M_g(T_q) ≥ \mathbf M_g(T) - ε`. -/
def InAlmostMinClass (g : SymTensor n M) (hg : g ∈ Met n M) (U : Set M) (ε δ : ℝ)
    (T : Mod2Cycle m M) : Prop :=
  ∀ (q : ℕ) (seq : Fin (q + 1) → Mod2Cycle m M),
    seq 0 = T →
    (∀ i, ((seq i).1 - T.1).support ⊆ U) →
    (∀ (i : Fin q), (((seq i.succ).1 - (seq i.castSucc).1).mass g hg).toReal ≤ δ) →
    (∀ i, ((seq i).mass g hg).toReal ≤ (T.mass g hg).toReal + δ) →
    (T.mass g hg).toReal - ε ≤ ((seq ⟨q, Nat.lt_succ_self q⟩).mass g hg).toReal

/-- **Definition 4.1:** a finite `m`-varifold `V` is **almost minimizing in `U`** if for every
`ε > 0` there exist `δ > 0` and `T ∈ \mathfrak A(U; ε, δ)` with `\mathbf F(|T|_g, V) < ε`. -/
def IsAlmostMinimizingIn (m : ℕ) (g : SymTensor n M) (hg : g ∈ Met n M) (U : Set M)
    (V : Measure (Plane n M)) : Prop :=
  IsMVarifold m V ∧
  ∀ ε > 0, ∃ δ > 0, ∃ T : Mod2Cycle m M,
    InAlmostMinClass g hg U ε δ T ∧ pittsDist (T.varifold g hg) V < ε

/-- **Definition 4.1:** a finite `m`-varifold `V` is **almost minimizing in annuli** if for every
`z ∈ M` there exists `r(z) > 0` such that `V` is almost minimizing in `A_g(z; s, r)` for all
`0 < s < r < r(z)`. -/
def IsAlmostMinimizingInAnnuli (m : ℕ) (g : SymTensor n M) (hg : g ∈ Met n M)
    (V : Measure (Plane n M)) : Prop :=
  IsMVarifold m V ∧
  ∀ z : M, ∃ r₀ > 0, ∀ s r : ℝ, 0 < s → s < r → r < r₀ →
    IsAlmostMinimizingIn m g hg (geodesicAnnulus g z s r) V

end AlmostMinimizing

/-! ### Varifold weight, support, local stationarity, stability, optimal regularity, and classes -/

section VarifoldClasses

/-- The weight measure `\|V\|` of a varifold `V` on `M`: the pushforward of `V` along `Plane.pt`. -/
noncomputable def varifoldWeight (V : Measure (Plane n M)) : Measure M :=
  V.map Plane.pt

/-- The support `\operatorname{spt}\|V\| ⊆ M` of the weight of a varifold `V`. -/
def varifoldSupport (V : Measure (Plane n M)) : Set M :=
  {x : M | ∀ U : Set M, IsOpen U → x ∈ U → 0 < varifoldWeight V U}

/-- A varifold `V` is **stationary in an open set `U ⊆ M`** if its first variation vanishes for
every smooth `1`-parameter variation `Φ : ℝ × M → M` with `Φ(0, x) = x` and compact support
inside `U`. -/
def IsStationaryIn (g : SymTensor n M) (U : Set M) (V : Measure (Plane n M)) : Prop :=
  ∀ (Φ : ℝ × M → M) (K : Set M),
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ →
    (∀ x, Φ (0, x) = x) →
    IsCompact K → K ⊆ U → (∀ s x, x ∉ K → Φ (s, x) = x) →
    HasDerivAt (fun s => ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) 0 0

/-- A varifold `V` is **stable in an open set `U ⊆ M`** if it is stationary in `U` and for every
smooth `1`-parameter variation `Φ : ℝ × M → M` with `Φ(0, x) = x` and compact support inside `U`,
the second derivative of `s ↦ \int \operatorname{jac}_g \Phi(s, \cdot)\, dV` at `s = 0` exists
and is nonnegative. -/
def IsStableIn (g : SymTensor n M) (U : Set M) (V : Measure (Plane n M)) : Prop :=
  IsStationaryIn g U V ∧
  ∀ (Φ : ℝ × M → M) (K : Set M),
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ →
    (∀ x, Φ (0, x) = x) →
    IsCompact K → K ⊆ U → (∀ s x, x ∉ K → Φ (s, x) = x) →
    ∃ d₂ : ℝ, 0 ≤ d₂ ∧
      HasDerivAt (deriv fun s => ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) d₂ 0

/-- **Local optimal hypersurface regularity in an open set `U ⊆ M`** (`m = n - 1 ≥ 2`, Theorem 1.2
& Section 2): there exists a relatively closed singular set `Sing ⊆ U` such that `Sing = ∅` if
`n ≤ 7`, `\dim_{\mathcal H}(Sing) ≤ n - 8` if `n ≥ 8`, and every point of
`(\operatorname{spt}\|V\| ∩ U) \setminus Sing` has an open neighbourhood `W ⊆ U` in which
`\operatorname{spt}\|V\| ∩ W` is the image of a smooth **topological embedding** (`IsEmbedding`)
and immersion `φ : ℝ^{n-1} → M` with vanishing first variation. -/
def HasOptimalRegularityIn (g : SymTensor n M) (U : Set M) (V : Measure (Plane n M)) : Prop :=
  ∃ Sing : Set M, Sing ⊆ U ∧ (∃ Sclosed : Set M, IsClosed Sclosed ∧ Sing = Sclosed ∩ U) ∧
    (n ≤ 7 → Sing = ∅) ∧
    (8 ≤ n → dimH ((canonicalAmbient M).e.1 '' Sing) ≤ ((n - 8 : ℕ) : ℝ≥0∞)) ∧
    ∀ x ∈ (varifoldSupport V ∩ U) \ Sing,
      ∃ (W : Set M) (φ : Eu (n - 1) → M),
        IsOpen W ∧ W ⊆ U ∧ x ∈ W ∧
        ContMDiff (𝓡 (n - 1)) (𝓡 n) ∞ φ ∧
        Topology.IsEmbedding φ ∧
        (∀ y, Function.Injective (mfderiv (𝓡 (n - 1)) (𝓡 n) φ y)) ∧
        varifoldSupport V ∩ W = range φ ∧
        ∀ (F : ℝ × Eu (n - 1) → M) (K : Set (Eu (n - 1))),
          ContMDiff (𝓘(ℝ).prod (𝓡 (n - 1))) (𝓡 n) ∞ F →
          (∀ y, F (0, y) = φ y) →
          IsCompact K → (∀ s y, y ∉ K → F (s, y) = φ y) →
          HasDerivAt (fun s => ∫ y in K, areaDensity g (fun z => F (s, z)) y) 0 0

/-- Global optimal hypersurface regularity on all of `M`. -/
def HasOptimalRegularity (g : SymTensor n M) (V : Measure (Plane n M)) : Prop :=
  HasOptimalRegularityIn g univ V

/-- A subset `S ⊆ ℝ^n` (`n ≥ 3`) is a **classical triple-junction cone** if it is the union of
at least `3` distinct closed half-hyperplanes meeting along a common `(n - 2)`-dimensional linear
subspace `L ⊆ ℝ^n` (Wickramasekera 2014, §1 Theorem (e)). -/
def HasClassicalTripleJunction (n : ℕ) (S : Set (Eu n)) : Prop :=
  ∃ (L : Submodule ℝ (Eu n)) (k : ℕ) (v : Fin k → Eu n),
    Module.finrank ℝ L = n - 2 ∧ 3 ≤ k ∧
    (∀ i, v i ∉ L) ∧
    (∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → v i - t • v j ∉ L) ∧
    S = ⋃ i : Fin k, {z : Eu n | ∃ (w : Eu n) (t : ℝ), w ∈ L ∧ 0 ≤ t ∧ z = w + t • v i}

/-- Support of a nonzero locally finite limit of the rescaled weights at `x`, in the
ambient Euclidean space of the chosen embedding. Convergence is tested against continuous
compactly supported functions. The regularity criterion uses this at support points of a
stationary integral varifold. No homogeneity condition is imposed on a general weight. -/
def IsTangentConeSupportAt (m : ℕ) (_g : SymTensor n M) (x : M)
    (V : Measure (Plane n M)) (C : Set (Eu (canonicalAmbient M).N)) : Prop :=
  ∃ (ρ : ℕ → ℝ) (μ : Measure (Eu (canonicalAmbient M).N)),
    (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧ μ ≠ 0 ∧ (∀ R : ℝ, 0 < R → μ (Metric.closedBall 0 R) < ⊤) ∧
    (∀ (φ : C(Eu (canonicalAmbient M).N, ℝ)), HasCompactSupport φ →
      Tendsto (fun j => (ρ j)⁻¹ ^ m *
        ∫ y, φ (((ρ j)⁻¹ : ℝ) • ((canonicalAmbient M).e.1 y - (canonicalAmbient M).e.1 x))
          ∂(varifoldWeight V)) atTop (𝓝 (∫ z, φ z ∂μ))) ∧
    C = {z | ∀ U : Set (Eu (canonicalAmbient M).N), IsOpen U → z ∈ U → 0 < μ U}

/-- `\mathcal{IV}_m(g)`: the set of nonzero stationary integral `m`-varifolds of `(M, g)`. -/
def IV (m : ℕ) (g : SymTensor n M) : Set (Measure (Plane n M)) :=
  {V | V ≠ 0 ∧ IsIntegralVarifold m g V ∧ IsStationary g V}

/-- The class `\mathcal V_b^m(g) ⊆ \mathcal{IV}_m(g)` of Section 2 (in exact `b`-admissible form
for the main and companion results): equals `\mathcal{IV}_m(g)` if `m ≤ n - 2` or `n = 2`,
and for `m = n - 1 ≥ 2` consists of `V ∈ \mathcal{IV}_{n-1}(g)` with optimal regularity that are
stable in at least one annulus of every `b`-admissible family. -/
def admissibleVarifolds (m b : ℕ) (g : SymTensor n M) : Set (Measure (Plane n M)) :=
  if m = n - 1 ∧ 3 ≤ n then
    {V ∈ IV m g | HasOptimalRegularity g V ∧
      ∀ A : Fin (admissibleCount n m b) → Set M,
        IsAdmissibleFamily g m b A → ∃ i, IsStableIn g (A i) V}
  else
    IV m g

/-- `\mathcal S_p^m(g)`: the varifolds in `\mathcal V_p^m(g)` that realize the `p`-width
`\omega_p^m(g)`. -/
def widthRealizerSet (m : ℕ) (lam : Cocycle (ZeroCycleComp m M) (n - m)) (p : ℕ)
    (g : SymTensor n M) (hg : g ∈ Met n M) : Set (Measure (Plane n M)) :=
  {V ∈ admissibleVarifolds m p g | V univ = mWidth m lam g hg p}

/-- Predicate stating that `lam` is a genuine positive-width cohomology generator for `m`-cycles
on `M`: `lam` is not a coboundary, `0 < \omega_1^m(g)`, and `\omega_p^m(g) < \infty` for every
`g ∈ Met(M)` and `p ≥ 1`. -/
def IsWidthGenerator (n m : ℕ) (M : ClosedManifold n)
    (lam : Cocycle (ZeroCycleComp m M) (n - m)) : Prop :=
  ¬ IsCoboundary lam.1 ∧
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M),
    0 < mWidth m lam g hg 1 ∧ ∀ p : ℕ, 1 ≤ p → mWidth m lam g hg p ≠ ⊤

end VarifoldClasses

/-! ### Section 5: Discrepancy `d(g, λ)` and Borel equidistribution set `\mathcal G` -/

section EquidistributionDefs

/-- The trace discrepancy `\tau(g, k, \mu) = \int_G \tr_S k\, d\mu - \frac{m}{n} \vol_g(M)^{-1}
\int_M \tr_g k\, d\vol_g` for a dimension `m`, metric `g`, smooth symmetric `2`-tensor `k`, and
probability measure `\mu` on `Plane n M`. -/
noncomputable def traceDiscrepancy (m : ℕ) (g k : SymTensor n M)
    (μ : Measure (Plane n M)) : ℝ :=
  (∫ P, planeTrace g k P ∂μ) -
    (m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
      ∫ x, planeTrace g k ⟨x, ⊤⟩ ∂(areaMeasure g M id))

/-- The continuous discrepancy `d(g, \mu) = \sum_{i ≥ 0} 2^{-(i+1)} \min(1, |\tau_i(g, \mu)|)`
of Section 5, with respect to a dense sequence `κ : ℕ → SymTensor n M`. -/
noncomputable def discrepancy (m : ℕ) (κ : ℕ → SymTensor n M)
    (g : SymTensor n M) (μ : Measure (Plane n M)) : ℝ :=
  ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * min 1 |traceDiscrepancy m g (κ i) μ|

/-- The normalized varifold `V / \|V\|(M)` (a probability measure on `Plane n M` when
`0 < V univ < ⊤`). -/
noncomputable def normalizeVarifold (V : Measure (Plane n M)) : Measure (Plane n M) :=
  (V univ)⁻¹ • V

/-- The Borel set `\mathcal G` of Section 5 / Lemma 5.1: metrics `g ∈ Met(M)` such that for every
`j : ℕ` and `η > 0` there is a finite convex combination `\mu = \sum_{a < L} \theta_a V_a / \omega_{p_a}(g)`
with `p_a ≥ j`, `V_a ∈ \mathcal S_{p_a}^m(g)`, and `d(g, \mu) < η`. -/
def equidistGoodSet (m : ℕ) (lam : Cocycle (ZeroCycleComp m M) (n - m))
    (κ : ℕ → SymTensor n M) : Set (SymTensor n M) :=
  {g | ∃ hg : g ∈ Met n M, ∀ (j : ℕ) (η : ℝ), 0 < η →
    ∃ (L : ℕ) (p : Fin L → ℕ) (V : Fin L → Measure (Plane n M)) (θ : Fin L → ℝ),
      1 ≤ L ∧
      (∀ a, j ≤ p a ∧ 1 ≤ p a ∧ V a ∈ widthRealizerSet m lam (p a) g hg) ∧
      (∀ a, 0 ≤ θ a) ∧ (∑ a, θ a = 1) ∧
      discrepancy m κ g (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (V a)) < η}

/-- Averaged equidistribution `(1)` of the paper for a sequence `(p_i, V_i)` of varifolds
realizing `\omega_{p_i}^m(g)`. -/
def IsAveragedEquidistributed (m : ℕ) (g : SymTensor n M)
    (V : ℕ → Measure (Plane n M)) : Prop :=
  ∀ k : ContinuousTensor M,
    Tendsto (fun q : ℕ =>
      (∑ i ∈ Finset.range q, ∫ P, k.trace g P ∂(V i)) /
        (∑ i ∈ Finset.range q, (V i).real univ)) atTop
      (𝓝 ((m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
        ∫ x, k.trace g ⟨x, ⊤⟩ ∂(areaMeasure g M id))))

/-- Weak convergence of normalized average weights `\sum_{i < q} \|V_i\| / \sum_{i < q} \|V_i\|(M)`
to `\vol_g / \vol_g(M)` (the conclusion of Theorem 1.5 and the second sentence of Theorem 1.1). -/
def IsWeightEquidistributed (g : SymTensor n M) (V : ℕ → Measure (Plane n M)) : Prop :=
  ∀ φ : C(M, ℝ),
    Tendsto (fun q : ℕ =>
      (∑ i ∈ Finset.range q, ∫ x, φ x ∂(varifoldWeight (V i))) /
        (∑ i ∈ Finset.range q, (V i).real univ)) atTop
      (𝓝 ((1 / totalVolume g) * ∫ x, φ x ∂(areaMeasure g M id)))

end EquidistributionDefs

end MinimalEquidistribution
