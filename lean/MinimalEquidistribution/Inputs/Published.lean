/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Defs.WidthsAndClasses

/-!
# Cited results and intermediate statements

The public theorems take named mathematical hypotheses from the cited literature,
including preprints. The derived inputs are proved in InputDerivations.lean.
The chosen class is fixed in each dimension. Its identification with the pullback
under the degree-one collapse map is external.

* The local varying-metric stable compactness input allows integer multiplicities.
  We omit the auxiliary comparison of multiplicities with the regular part of weight one.
* The discrete pointwise estimate follows from cell control and oscillation.
  Pitts' convergence criterion and the extension and homotopy inputs give the
  continuous interpolation result in Proofs/Envelope.lean.
* Allard's compactness theorem is stated for a *fixed* metric only; converging metrics is proved in
  Lemma 2.1 (C) via a smooth metric on `M × S¹`, locally a product near the selected slices.
* Almost-minimizing integrality (Theorem 4.3), flow discretization (Lemma 4.4), stability
  (Lemma 4.5), replacement (Proposition 4.6), localized deformation (Proposition 4.2), optimal
  hypersurface regularity of almost-minimizing varifolds (Proposition 4.8), the envelope theorem
  (Theorem 1.6), gradient separation (Lemma 3.1), the local theorem (Theorem 1.4), Borelness and
  averaging (Lemma 5.1), equidistribution (Theorem 1.1), density (Corollary 1.3), conformal
  equidistribution (Theorem 1.5), and optimal regularity across all theorems (Theorem 1.2) are all
  proved from these cited inputs.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace MinimalEquidistribution
open scoped RegistryInstances

open DistinctAreas

/-! ### Widths and min-max sweepout tools (Section 2 & Section 4.1) -/

/-- **Almgren–Gromov–Guth–Wu width generator `(P)`** (F. J. Almgren, 1962; M. Gromov, 1988;
L. Guth, GAFA 2009; X. Wu, arXiv:2612.08553, Section 2.2): for every closed connected smooth
`n`-manifold `M` (`n ≥ 2`) and `1 ≤ m ≤ n - 1`, pulling back the generator of
`H^{n-m}(\mathcal Z_m(S^n; \mathbb Z_2)_0; \mathbb Z_2) ≅ \mathbb Z_2` along a degree-1 mod 2 ball
collapse `q : M → S^n` yields a non-coboundary cocycle `λ ∈ Z^{n-m}(\mathcal Z_m(M; \mathbb Z_2)_0; \mathbb Z_2)`
with `0 < \omega_1^m(g)` and `\omega_p^m(g) < \infty` for all `g ∈ Met(M)` and `p ≥ 1`.
The predicate only records existence with these properties. The collapse identification is external. -/
def ExistsWidthGenerator (n m : ℕ) (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
    ∃ lam : Cocycle (ZeroCycleComp m M) (n - m), IsWidthGenerator n m M lam

/-- **Weyl law for the `p`-widths in every codimension `(W)`** (X. Wu, arXiv:2612.08553,
Theorem 1.1; Y. Liokumovich, F. C. Marques, A. Neves, Ann. of Math. 187 (2018), Theorem 1.1 for
`m = n - 1`; L. Guth, Y. Liokumovich, Geom. Topol. 29 (2025) and B. Staffa, arXiv:2410.23192 for
`m = 1`). For the chosen ball-collapse class the asymptotic has a positive leading constant.
Here `M` and `lam` are fixed and the same constant must work for every metric on `M`.
This is an additional hypothesis on `lam`. It does not follow from `IsWidthGenerator`. -/
def WeylLawGeneral (n m : ℕ) (M : ClosedManifold n)
    (lam : Cocycle (ZeroCycleComp m M) (n - m)) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M → IsWidthGenerator n m M lam →
  ∃ a : ℝ, 0 < a ∧ ∀ (g : SymTensor n M) (hg : g ∈ Met n M),
    Tendsto (fun p : ℕ => (mWidth m lam g hg p).toReal * (p : ℝ) ^ (-(((n - m : ℕ) : ℝ) / (n : ℝ))))
      atTop (𝓝 (a * totalVolume g ^ ((m : ℝ) / (n : ℝ))))

/-- **Domain restriction `(D)`** (X. Wu, arXiv:2612.08553, Lemma 2.3): for `n ≥ 2`, `1 ≤ m ≤ n - 1`,
connected `M`, and the chosen class `lam`, in the definition of `\omega_p^m(g)` (`p ≥ 1`) it
suffices to take mass-continuous `p`-sweepouts defined on cubical complexes of dimension at most `(n - m) p`, as
subcomplexes of subdivisions of `[0, 1]^{2(n-m)p + 1}`. -/
def SweepoutDomainRestriction (n m : ℕ) (M : ClosedManifold n)
    (lam : Cocycle (ZeroCycleComp m M) (n - m)) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M → IsWidthGenerator n m M lam →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (p : ℕ), 1 ≤ p → ∀ ε : ℝ, 0 < ε →
    ∃ (L : ℕ) (X : CubicalComplex (admissibleDim n m p) L)
      (Φ : C(X.carrier, ZeroCycleComp m M)),
      X.DimLe ((n - m) * p) ∧
      IsMSweepout m p lam g hg X Φ ∧
      IsMassContinuous g hg (fun x : X.carrier => (Φ x).1) ∧
      ∀ x : X.carrier, (Φ x).1.mass g hg ≤ mWidth m lam g hg p + ENNReal.ofReal ε

/-- **Discrete cell-wise interpolation** (Y. Liokumovich, F. C. Marques, A. Neves, Ann. of Math.
187 (2018), Theorem 2.10 & Appendix A; F. C. Marques, A. Neves, Ann. of Math. 179 (2014),
Theorem 13.1(i); T. Zhang, Z. Zhu, arXiv:2611.36864, Appendix A): every `\mathbf F`-continuous map
`Φ : |X| → \mathcal Z_m(M; \mathbb Z_2)` from a finite cubical subcomplex `X ⊆ [0, 1]^N` admits
for every `δ > 0` a cubical subdivision `Y ⊆ [0, 1]^N` with `Y.carrier = X.carrier` and a vertex
map `φ : Y.vertices → \mathcal Z_m(M; \mathbb Z_2)` of fineness `≤ δ`, flat-close to `Φ` within
`δ`, and with `\mathbf M_g(φ(v)) ≤ \mathbf M_g(Φ(v)) + δ` at every vertex `v ∈ Y.vertices`.
This is the derived statement CellInterpolation.pointwise. See Section 4.1 and
Proofs/Envelope.lean for continuous interpolation. -/
def DiscreteInterpolation (n m : ℕ) (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (N L : ℕ) (X : CubicalComplex N L)
    (Φ : X.carrier → Mod2Cycle m M),
    IsFContinuous g hg Φ → ∀ δ : ℝ, 0 < δ →
      ∃ (L' : ℕ) (Y : CubicalComplex N L') (φ : Y.vertices → Mod2Cycle m M),
        Y.carrier = X.carrier ∧
        (∀ v w : Y.vertices, Y.AreNeighbours v.1 w.1 →
          (((φ v).1 - (φ w).1).mass g hg).toReal ≤ δ) ∧
        (∀ (v : Y.vertices) (hv : CubicalComplex.vertexPoint L' v.1 ∈ X.carrier),
          (Mod2Cycle.flatDist g hg (φ v) (Φ ⟨CubicalComplex.vertexPoint L' v.1, hv⟩)).toReal ≤ δ ∧
          ((φ v).mass g hg).toReal ≤ ((Φ ⟨CubicalComplex.vertexPoint L' v.1, hv⟩).mass g hg).toReal + δ) ∧
        (∀ α ∈ Y.cells, ∀ (x y : X.carrier), x.1 ∈ cubeCell α → y.1 ∈ cubeCell α →
          (Mod2Cycle.flatDist g hg (Φ x) (Φ y)).toReal ≤ δ ∧
          pittsDist ((Φ x).varifold g hg) ((Φ y).varifold g hg) ≤ δ)

/-- **Pitts varifold convergence criterion** (J. T. Pitts, *Existence and regularity of minimal
surfaces on Riemannian manifolds*, 1981, `2.1(20)`): if `T_j → T` in the flat topology and
`\lim \mathbf M_g(T_j) = \mathbf M_g(T)` (or `\limsup \mathbf M_g(T_j) ≤ \mathbf M_g(T)`), then
`\mathbf F(|T_j|_g, |T|_g) → 0`. -/
def PittsVarifoldConvergence (n m : ℕ) (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (T : ℕ → Mod2Cycle m M) (T₀ : Mod2Cycle m M),
    Tendsto (fun j => (Mod2Cycle.flatDist g hg (T j) T₀).toReal) atTop (𝓝 0) →
    (∀ ε > 0, ∀ᶠ (j : ℕ) in atTop, ((T j).mass g hg).toReal ≤ (T₀.mass g hg).toReal + ε) →
    Tendsto (fun j => pittsDist ((T j).varifold g hg) (T₀.varifold g hg)) atTop (𝓝 0)

/-- **Almgren extension `(T2)`** (Y. Liokumovich, F. C. Marques, A. Neves, Ann. of Math. 187 (2018),
Theorem 2.11; X. Wu, Lemma 2.4): for each dimension `N'` there exist `C_0, ν_0 > 0` such that any
map `φ` from the vertices of a cubical subcomplex `Y ⊆ [0, 1]^{N'}` to `\mathcal Z_m(M; \mathbb Z_2)`
with adjacent vertex mass jumps bounded by `ν` where `0 ≤ ν ≤ ν_0` extends to a mass-continuous map `φ̂ : |Y| → \mathcal Z_m`
whose mass oscillation on every cell is at most `C_0 ν`. -/
def AlmgrenExtension (n m : ℕ) (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (N' : ℕ),
    ∃ C₀ ν₀ : ℝ, 0 < C₀ ∧ 0 < ν₀ ∧
      ∀ (L : ℕ) (Y : CubicalComplex N' L) (φ : Y.vertices → Mod2Cycle m M) (ν : ℝ),
        0 ≤ ν → ν ≤ ν₀ →
        (∀ (v w : Y.vertices), Y.AreNeighbours v.1 w.1 →
          (((φ v).1 - (φ w).1).mass g hg).toReal ≤ ν) →
        ∃ Φ : Y.carrier → Mod2Cycle m M,
          IsMassContinuous g hg Φ ∧
          (∀ (v : Y.vertices) (hv : CubicalComplex.vertexPoint L v.1 ∈ Y.carrier),
            Φ ⟨CubicalComplex.vertexPoint L v.1, hv⟩ = φ v) ∧
          (∀ α ∈ Y.cells, ∀ (x y : Y.carrier), x.1 ∈ cubeCell α → y.1 ∈ cubeCell α →
            (((Φ x).1 - (Φ y).1).mass g hg).toReal ≤ C₀ * ν)

/-- **Flat homotopy threshold `(T3)`** (Y. Liokumovich, F. C. Marques, A. Neves, Proposition 2.12;
F. C. Marques, A. Neves, Invent. Math. 209 (2017), Proposition 3.5 & Appendix A; L. Guth,
Y. Liokumovich, Theorem 2.3): for each `N'` there is `η_0 > 0` (independent of `Y` and its
subdivision level `L`) such that any two flat-continuous maps `Φ_1, Φ_2 : |Y| → \mathcal Z_m` with
`\sup_Y \mathcal F_g(Φ_1 - Φ_2) < η_0` are flat-homotopic. -/
def FlatHomotopyThreshold (n m : ℕ) (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (N' : ℕ),
    ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ (L : ℕ) (Y : CubicalComplex N' L) (Φ₁ Φ₂ : C(Y.carrier, Mod2Cycle m M)),
        (∀ x : Y.carrier, (Mod2Cycle.flatDist g hg (Φ₁ x) (Φ₂ x)).toReal < η₀) →
        IsFlatHomotopic Φ₁ Φ₂

/-- **Pitts tightening `(T4)`** (J. T. Pitts, *Existence and regularity of minimal surfaces on
Riemannian manifolds*, 1981, Section 4.3; F. C. Marques, A. Neves, Ann. of Math. 179 (2014),
Section 15; Camb. J. Math. 4 (2016), Section 3.6): for every mass bound `A > 0` there exist
`\mathbf F`-continuous `h` on finite `m`-varifolds of mass `≤ A` and a compatible map on cycles.
Continuity and flat homotopy are required on bounded cubical families. We have `h(V) = V`
if `V` is stationary, and `\|h(V)\|(M) < \|V\|(M)` otherwise. -/
def PittsTightening (n m : ℕ) (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (A : ℝ), 0 < A →
    ∃ (h : Measure (Plane n M) → Measure (Plane n M)) (hhat : Mod2Cycle m M → Mod2Cycle m M),
      (∀ V, IsMVarifold m V → V.real univ ≤ A → IsMVarifold m (h V) ∧ (h V).real univ ≤ V.real univ) ∧
      (∀ V, IsMVarifold m V → V.real univ ≤ A →
        (IsStationary g V → h V = V) ∧ (¬ IsStationary g V → (h V).real univ < V.real univ)) ∧
      (∀ V, IsMVarifold m V → V.real univ ≤ A → ∀ ε > 0, ∃ δ > 0, ∀ W,
        IsMVarifold m W → W.real univ ≤ A → pittsDist W V < δ → pittsDist (h W) (h V) < ε) ∧
      (∀ T : Mod2Cycle m M, (T.mass g hg).toReal ≤ A →
        (hhat T).varifold g hg = h (T.varifold g hg)) ∧
      (∀ (N L : ℕ) (X : CubicalComplex N L) (Φ : X.carrier → Mod2Cycle m M),
        IsFContinuous g hg Φ → (∀ x, ((Φ x).mass g hg).toReal ≤ A) →
        IsFContinuous g hg (fun x => hhat (Φ x)) ∧ IsFlatHomotopic Φ (fun x => hhat (Φ x)))

/-! ### Varifold theory and Federer GMT foundations (Section 2 & Section 4.3) -/

/-- **Allard's compactness theorem for a fixed metric** (W. K. Allard, *On the first variation of a
varifold*, Ann. of Math. 95 (1972), Theorem 6.4; L. Simon, *Lectures on GMT*, Section 42): on any
closed connected smooth `k`-manifold `(M', g)` (`k ≥ 2`, `1 ≤ m ≤ k - 1`) with a *fixed* metric `g`
(applied in Lean to `M`, to `M × S¹` of dimension `n + 1` in Lemma 2.1 (C), and to rescaled
blowups in Theorem 4.3), a sequence of finite `m`-varifolds that are integral and stationary in an
open set `U ⊆ M'` with uniformly bounded mass has a subsequence converging weakly to a finite
`m`-varifold that is integral and stationary in `U`. -/
def AllardCompactnessFixed (m : ℕ) : Prop :=
  ∀ (k : ℕ) (M' : ClosedManifold k), 2 ≤ k → 1 ≤ m → m ≤ k - 1 → ConnectedSpace M' →
  ∀ (g : SymTensor k M'), g ∈ Met k M' →
    ∀ (U : Set M'), IsOpen U →
    ∀ (V : ℕ → Measure (Plane k M')) (Λ : ℝ),
      (∀ j, IsMVarifold m (V j) ∧ (V j).real univ ≤ Λ ∧
        IsIntegralVarifold m g ((V j).restrict (Plane.pt ⁻¹' U)) ∧
        IsStationaryIn g U (V j)) →
      ∃ (φ : ℕ → ℕ) (W : Measure (Plane k M')), StrictMono φ ∧ IsMVarifold m W ∧
        VarifoldTendsto (fun j => V (φ j)) W ∧
        IsIntegralVarifold m g (W.restrict (Plane.pt ⁻¹' U)) ∧
        IsStationaryIn g U W

/-- **Allard's rectifiability theorem** (W. K. Allard, Ann. of Math. 95 (1972); L. Simon, Theorem
42.4): if a finite `m`-varifold `V` is stationary in an open set `U ⊆ (M, g)` and has positive
lower `m`-density `\|V\|`-a.e. in `U`, then `V` is rectifiable in `U` (its `m`-density `θ(x) > 0`
exists almost everywhere and the rescaled spatial weights converge to plane measures),
and if `θ(x) ∈ \mathbb N_{\ge 1}` for `\|V\|`-a.e. `x ∈ U`, then `V` is an integral `m`-varifold
over `U`. -/
def AllardRectifiability (n m : ℕ) (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (_hg : g ∈ Met n M) (U : Set M), IsOpen U →
  ∀ (V : Measure (Plane n M)), IsMVarifold m V → IsStationaryIn g U V →
    (∀ᵐ x ∂((varifoldWeight V).restrict U),
      ∃ c > 0, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ →
        c * r ^ m ≤ (varifoldWeight V).real (geodesicBall g x r)) →
    -- Existence of positive real `m`-density `θ(x)` and flat-plane blowup a.e. in `U`,
    -- plus integrality when `θ(x) ∈ ℕ_{≥ 1}` a.e.:
    (∃ θ : M → ℝ,
      ∀ᵐ x ∂((varifoldWeight V).restrict U),
        0 < θ x ∧
        Tendsto (fun r : ℝ => (varifoldWeight V).real (geodesicBall g x r) /
          (ENNReal.toReal (volume (Metric.ball (0 : Eu m) 1)) * r ^ m)) (𝓝[>] 0) (𝓝 (θ x)) ∧
        ∀ (ψ : Eu n → M), ContMDiff (𝓡 n) (𝓡 n) ∞ ψ → Topology.IsOpenEmbedding ψ →
          ψ 0 = x →
          isOrthonormalChartAtZero g ψ →

          ∃ e_P : Eu m →ₗᵢ[ℝ] Eu n,
            ∀ φ : C(Eu n, ℝ), HasCompactSupport φ →
              Tendsto (fun ρ : ℝ => ρ⁻¹ ^ m *
                ∫ y, (range ψ).indicator (fun y => φ (ρ⁻¹ • Function.invFun ψ y)) y
                  ∂(varifoldWeight V))
                (𝓝[>] 0)
                (𝓝 (θ x * ∫ u : Eu m, φ (e_P u) ∂(volume : Measure (Eu m))))) ∧
    ((∀ᵐ x ∂((varifoldWeight V).restrict U), ∃ k : ℕ, 1 ≤ k ∧
        Tendsto (fun r : ℝ => (varifoldWeight V).real (geodesicBall g x r) /
          (ENNReal.toReal (volume (Metric.ball (0 : Eu m) 1)) * r ^ m)) (𝓝[>] 0) (𝓝 (k : ℝ))) →
      IsIntegralVarifold m g (V.restrict (Plane.pt ⁻¹' U)))

/-- **Stationary monotonicity formula** (L. Simon, *Lectures on GMT*, Section 17): on `(M, g)`
(`n ≥ 2`, `1 ≤ m ≤ n - 1`) there exist `Λ ≥ 0` and `ρ_0, c > 0` such that for every open `U ⊆ M`
and every finite `m`-varifold `W` stationary in `U`:
1. `ρ ↦ e^{Λ ρ} ρ^{-m} \|W\|(B_g(x, ρ))` is nondecreasing for `0 < ρ_1 ≤ ρ_2 < ρ_0` with
   `B_g(x, ρ_2) ⊆ U`;
2. `\|W\|(\{x\}) = 0` for every `x ∈ U` (no atoms since `m ≥ 1`);
3. if `W` is integral over `U`, then `\|W\|(B_g(x, r)) ≥ c r^m` for `x ∈ \operatorname{spt}\|W\| ∩ U`
   and `0 < r < ρ_0` with `B_g(x, r) ⊆ U`. -/
def StationaryMonotonicity (n m : ℕ) (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M), g ∈ Met n M →
    ∃ Λ ρ₀ c : ℝ, 0 ≤ Λ ∧ 0 < ρ₀ ∧ 0 < c ∧
      ∀ (U : Set M), IsOpen U →
      ∀ (W : Measure (Plane n M)), IsMVarifold m W → IsStationaryIn g U W →
        (∀ x ∈ U, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → r₂ < ρ₀ → geodesicBall g x r₂ ⊆ U →
          Real.exp (Λ * r₁) * r₁⁻¹ ^ m * (varifoldWeight W).real (geodesicBall g x r₁) ≤
            Real.exp (Λ * r₂) * r₂⁻¹ ^ m * (varifoldWeight W).real (geodesicBall g x r₂)) ∧
        (∀ x ∈ U, varifoldWeight W {x} = 0) ∧
        (IsIntegralVarifold m g (W.restrict (Plane.pt ⁻¹' U)) →
          ∀ x ∈ varifoldSupport W ∩ U, ∀ r : ℝ, 0 < r → r < ρ₀ → geodesicBall g x r ⊆ U →
            c * r ^ m ≤ (varifoldWeight W).real (geodesicBall g x r))

/-- **Federer compactness and isoperimetric filling for mod-2 integral `m`-cycles** (H. Federer,
*Geometric Measure Theory*, 1969): any sequence of cycles `S_l ∈ \mathcal Z_m(M; \mathbb Z_2)` of
uniformly bounded mass has a subsequence converging in the flat topology to `S_0 ∈ \mathcal Z_m`
with `S_0 - S_{φ(l)} = \partial Q_l` and `\mathbf M_g(Q_l) → 0`, and weight is lower semicontinuous
on open sets under flat convergence. -/
def FedererCycleCompactness (n m : ℕ) (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (S : ℕ → Mod2Cycle m M) (Λ : ℝ),
    (∀ l, ((S l).mass g hg).toReal ≤ Λ) →
    ∃ (φ : ℕ → ℕ) (S₀ : Mod2Cycle m M) (Q : ℕ → RectChain (m + 1) M),
      StrictMono φ ∧
      (∀ l, IsMod2Boundary (Q l) (S₀.1 - (S (φ l)).1)) ∧
      Tendsto (fun l => ((Q l).mass g hg).toReal) atTop (𝓝 0) ∧
      (∀ U : Set M, IsOpen U →
        (cycleWeight g hg S₀ U).toReal ≤ liminf (fun l => (cycleWeight g hg (S (φ l)) U).toReal) atTop)

/-- **Federer homotopy formula for diffeomorphism flows** (H. Federer, *Geometric Measure Theory*,
1969, 4.1.9 & 4.2.26): for a smooth `1`-parameter diffeomorphism flow `Φ : ℝ × M → M` with
`Φ(0, x) = x` and compact support `K ⊆ U` and a cycle `R ∈ \mathcal Z_m(M; \mathbb Z_2)`, the
the input specifies a family by the following properties of pushforwards. The cycles agree with `R` outside
`K`, satisfy `Φ(t, ·)_# R - Φ(s, ·)_# R = \partial Q(s, t)` with `\operatorname{spt}(Q(s, t)) ⊆ K`
and `\mathbf M_g(Q(s, t)) ≤ C |t - s|` for `|s|, |t| ≤ 1`, and have varifold mass
`\mathbf M_g(Φ(t, ·)_# R) = \int \operatorname{jac}_g Φ(t, \cdot)\, d|R|_g`. -/
def FedererHomotopyFormula (n m : ℕ) (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (Φ : ℝ × M → M) (K : Set M),
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ →
    (∀ x, Φ (0, x) = x) → IsCompact K → (∀ t x, x ∉ K → Φ (t, x) = x) →
    (∀ t, Function.Bijective (fun x => Φ (t, x))) →
    (∀ t x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) x)) →
    ∀ R : Mod2Cycle m M,
      ∃ (push : ℝ → Mod2Cycle m M) (Q : ℝ → ℝ → RectChain (m + 1) M) (C : ℝ),
        0 ≤ C ∧ push 0 = R ∧
        (∀ t, ((push t).1 - R.1).support ⊆ K) ∧
        (∀ s t, IsMod2Boundary (Q s t) ((push t).1 - (push s).1)) ∧
        (∀ s t, (Q s t).support ⊆ K) ∧
        (∀ s t, |s| ≤ 1 → |t| ≤ 1 → ((Q s t).mass g hg).toReal ≤ C * |t - s|) ∧
        (∀ t, ((push t).mass g hg).toReal =
          ∫ P, planeJacobian g (fun x => Φ (t, x)) P ∂(R.varifold g hg))

/-- **Federer coarea slicing across geodesic spheres** (H. Federer, *Geometric Measure Theory*,
1969, 4.2.1 & 4.3.2): for any `Q : RectChain (m + 1) M` with `IsMod2Boundary Q T`, any `x ∈ M`,
and `0 < a < b`, there exists `L : ℝ → RectChain m M` such that for Lebesgue-almost every
`s ∈ (a, b)`:
1. `\partial (Q ⌞ B_g(x, s)) = T ⌞ B_g(x, s) + L(s)` (mod 2);
2. `\operatorname{spt}(L(s)) ⊆ \{y \in M : \operatorname{dist}_g(x, y) = s\}`;
3. `\int^-_{s \in (a, b)} \mathbf M_g(L(s))\, ds ≤ \mathbf M_g(Q)` (as a Lebesgue `lintegral`,
   avoiding any integrability loophole). -/
def FedererCoareaSlicing (n m : ℕ) (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (Q : RectChain (m + 1) M) (T : RectChain m M),
    IsMod2Boundary Q T →
    ∀ (x : M) (a b : ℝ), 0 < a → a < b →
      ∃ L : ℝ → RectChain m M,
        (∀ᵐ s ∂(volume.restrict (Ioo a b)),
          (∀ hBs : MeasurableSet[borel M] (geodesicBall g x s),
            IsMod2Boundary (Q.restrict (geodesicBall g x s) hBs)
              (T.restrict (geodesicBall g x s) hBs + L s)) ∧
          (L s).support ⊆ {y : M | riemDist g x y = ENNReal.ofReal s}) ∧
        (∫⁻ s in Ioo a b, (L s).mass g hg) ≤ Q.mass g hg

/-! ### Optimal hypersurface regularity inputs (`m = n - 1 ≥ 2`, Section 2 & Section 4.4) -/

/-- **Regularity of locally perimeter-minimizing hypersurfaces** (L. Simon, *Lectures on GMT*,
Section 37; De Giorgi–Federer structure in a small geodesic ball): for `n ≥ 3`, if a mod-2
`(n - 1)`-cycle `S` is locally mass-minimizing inside an open set `U ⊆ (M, g)`, then `|S|_g` has
local optimal hypersurface regularity in `U`. -/
def SimonPerimeterRegularity (n : ℕ) (M : ClosedManifold n) : Prop :=
  3 ≤ n → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (U : Set M), IsOpen U →
    ∀ S : Mod2Cycle (n - 1) M,
      (∀ x ∈ U, ∃ r > 0, geodesicBall g x r ⊆ U ∧
        ∀ S' : Mod2Cycle (n - 1) M, (S'.1 - S.1).support ⊆ geodesicBall g x r →
          cycleWeight g hg S (geodesicBall g x r) ≤ cycleWeight g hg S' (geodesicBall g x r)) →
      HasOptimalRegularityIn g U (S.varifold g hg)

/-- Stable integral hypersurface compactness, with integer multiplicities. For Lemma 2.1(C)
use Li, Definition 2.3, Proposition 2.1 and Remark 2.2. For replacements and rescalings we
take the local form on open sets under smooth convergence of metrics as an explicit input,
using the estimates and compactness argument of Schoen–Simon, Theorem 2, and Wickramasekera,
§§17–18. Uniform mass and stability and optimal regularity on the open set give stability
and optimal regularity there for the varifold limit. -/
def SchoenSimonCompactness : Prop :=
  ∀ (k : ℕ) (M' : ClosedManifold k), 3 ≤ k → ConnectedSpace M' →
  ∀ (s : ℕ → SymTensor k M') (g : SymTensor k M'),
    (∀ j, s j ∈ Met k M') → g ∈ Met k M' → Tendsto s atTop (𝓝 g) →
    ∀ (U : Set M'), IsOpen U →
    ∀ (V : ℕ → Measure (Plane k M')) (W : Measure (Plane k M')) (Λ : ℝ),
      (∀ j, IsMVarifold (k - 1) (V j) ∧ (V j).real univ ≤ Λ ∧
        IsIntegralVarifold (k - 1) (s j) ((V j).restrict (Plane.pt ⁻¹' U)) ∧
        IsStableIn (s j) U (V j) ∧ HasOptimalRegularityIn (s j) U (V j)) →
      IsMVarifold (k - 1) W → VarifoldTendsto V W →
      IsStableIn g U W ∧ HasOptimalRegularityIn g U W

/-- **Wickramasekera's regularity theorem for stable codimension-1 integral varifolds**
(N. Wickramasekera, Ann. of Math. 179 (2014), Section 1, Theorem, (b), (c), (e)):
for `n ≥ 3`, a finite integral `(n - 1)`-varifold `V` stationary in an open set `U ⊆ M` has
local optimal regularity in `U` if:
1. *(Point singularity removal, (c)&(b)):* `V` is stable and has local optimal regularity in
   `U \ {z}` for some `z ∈ U` (so its singular set in `U` has `\mathcal H^{n-2}`-measure zero); OR
2. *(No classical triple-junction tangent cones, (e)&(b)):* `V` is stable in `U` and no tangent
   cone of `V` at any `x ∈ \operatorname{spt}\|V\| ∩ U` is a classical union of `≥ 3` distinct
   half-hyperplanes meeting along an `(n - 2)`-dimensional linear subspace. -/
def WickramasekeraRegularity (n : ℕ) (M : ClosedManifold n) : Prop :=
  3 ≤ n → ConnectedSpace M →
  ∀ (g : SymTensor n M), g ∈ Met n M →
    ∀ (U : Set M), IsOpen U →
    ∀ V : Measure (Plane n M),
      IsMVarifold (n - 1) V →
      IsIntegralVarifold (n - 1) g (V.restrict (Plane.pt ⁻¹' U)) →
      IsStationaryIn g U V →
      ((∃ z ∈ U, IsStableIn g (U \ {z}) V ∧ HasOptimalRegularityIn g (U \ {z}) V) →
        HasOptimalRegularityIn g U V) ∧
      (IsStableIn g U V →
        (∀ x ∈ varifoldSupport V ∩ U,
          ∀ (C : Set (Eu (canonicalAmbient M).N)),
            IsTangentConeSupportAt (n - 1) g x V C →
            ∀ (T : Eu n →ₗ[ℝ] Eu (canonicalAmbient M).N), Function.Injective T →
              ¬ HasClassicalTripleJunction n (T ⁻¹' C)) →
        HasOptimalRegularityIn g U V)

/-- **Codimension-1 width agreement with `DistinctAreas.width`** (De Giorgi–Federer structure of
finite-perimeter sets, as in the companion paper): for `m = n - 1` (`n ≥ 2`), connected `M`,
width generator `lam`, and every `p ≥ 1`, the general mod-2 `(n - 1)`-cycle `p`-width
`\omega_p^{n-1}(g)` agrees with the boundary `p`-width `width g p` of `DistinctAreas`. -/
def CodimOneWidthAgreement (n : ℕ) (M : ClosedManifold n)
    (lam : Cocycle (ZeroCycleComp (n - 1) M) (n - (n - 1))) : Prop :=
  2 ≤ n → ConnectedSpace M → IsWidthGenerator n (n - 1) M lam →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (p : ℕ), 1 ≤ p →
    mWidth (n - 1) lam g hg p = width g p

end MinimalEquidistribution
