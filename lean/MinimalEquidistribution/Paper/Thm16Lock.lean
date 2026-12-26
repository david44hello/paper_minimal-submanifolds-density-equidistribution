/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Inputs.Published

/-!
# Statement Lock: Theorem 1.6 (Envelope Theorem), Lemma 2.1 (C),(E), and Proposition 4.2

This file locks the exact statements of the first main theorem (`Theorem 1.6`, Envelope Theorem,
together with its constant-path realization corollary `\mathcal S_p^m(g) ≠ ∅`) and its two core
supporting results (`Lemma 2.1 (C),(E)` and `Proposition 4.2` in `b`-admissible form, matching the
corresponding companion statement).

The following conditions enter the statements.
* `Lemma_2_1_E_Stmt` requires `IsMVarifold m V`;
* `Proposition_4_2_Stmt` requires `IsMVarifold m V` on `K` and states proximity via
  `∃ W ∈ K, pittsDist (|Φ(x)|_g) W ≤ r` (handling `K = ∅` vacuously with zero contradiction);
* `Theorem_1_6_Stmt` explicitly guards `0 < mWidth` and `mWidth ≠ ⊤` (via `IsWidthGenerator` or
  direct finiteness/positivity), ruling out the `⊤.toReal = 0` / zero-cocycle counterexample.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

/-- **Lemma 2.1 (C) (Compactness of `\mathcal V_b^m` along converging metrics):**
Let `M` be a closed connected smooth `n`-manifold (`n ≥ 2`), `1 ≤ m ≤ n - 1`, `b ≥ 1`. If
`g_j → g` in `Met(M)` and `V_j ∈ \mathcal V_b^m(g_j)` have masses in a compact subset `[a, Λ]` of
`(0, ∞)`, then a subsequence converges weakly to some `V ∈ \mathcal V_b^m(g)`, and the masses
converge. -/
def Lemma_2_1_C_Stmt {n m : ℕ} (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (b : ℕ), 1 ≤ b →
  ∀ (s : ℕ → SymTensor n M) (g : SymTensor n M),
    (∀ j, s j ∈ Met n M) → g ∈ Met n M → Tendsto s atTop (𝓝 g) →
  ∀ (V : ℕ → Measure (Plane n M)) (a Λ : ℝ), 0 < a → a ≤ Λ →
    (∀ j, V j ∈ admissibleVarifolds m b (s j) ∧ (V j) univ ≠ ⊤ ∧
      a ≤ (V j).real univ ∧ (V j).real univ ≤ Λ) →
    ∃ (φ : ℕ → ℕ) (W : Measure (Plane n M)), StrictMono φ ∧
      W ∈ admissibleVarifolds m b g ∧ VarifoldTendsto (fun j => V (φ j)) W ∧
      Tendsto (fun j => (V (φ j)).real univ) atTop (𝓝 (W.real univ))

/-- **Lemma 2.1 (E) (Almost-minimizing criterion, `b`-admissible form):**
Let `M` be a closed connected smooth `n`-manifold (`n ≥ 2`), `1 ≤ m ≤ n - 1`, `b ≥ 1`, and
`g ∈ Met(M)`. If `V ≠ 0` is a stationary finite `m`-varifold of `(M, g)` such that every
`b`-admissible family of `3^{2(n-m)b + 1}` concentric annuli contains an annulus in which `V` is
almost minimizing (`Definition 4.1`), then `V ∈ \mathcal V_b^m(g)`. -/
def Lemma_2_1_E_Stmt {n m : ℕ} (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (b : ℕ), 1 ≤ b →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (V : Measure (Plane n M)),
    V ≠ 0 → IsMVarifold m V → IsStationary g V →
    (∀ A : Fin (admissibleCount n m b) → Set M,
      IsAdmissibleFamily g m b A → ∃ i, IsAlmostMinimizingIn m g hg (A i) V) →
    V ∈ admissibleVarifolds m b g

/-- **Proposition 4.2 (Localized deformation, `b`-admissible form):**
Let `M` be a closed connected smooth `n`-manifold (`n ≥ 2`), `1 ≤ m ≤ n - 1`, `b ≥ 1`, `g ∈ Met(M)`,
`N_b = 2(n - m)b + 1`, and `c_b = 3^{N_b}`. Let `\mathcal K` be a compact set (for Pitts' metric
`\mathbf F`) of finite `m`-varifolds such that every `V ∈ \mathcal K` admits a `b`-admissible
family of `c_b` annuli in none of which `V` is almost minimizing. Then there exist `r, κ > 0`
(independent of `ϱ > 0`, `X`, and `Φ`) such that for every `ϱ > 0`, every cubical subcomplex
`X ⊆ [0, 1]^{N_b}`, and every mass-continuous map `Φ : |X| → \mathcal Z_m(M; \mathbb Z_2)`, there
exists a mass-continuous map `Ψ : |X| → \mathcal Z_m(M; \mathbb Z_2)` flat-homotopic to `Φ` with
`\mathbf M_g(Ψ(x)) ≤ \mathbf M_g(Φ(x)) + ϱ` for all `x ∈ |X|`, and
`\mathbf M_g(Ψ(x)) ≤ \mathbf M_g(Φ(x)) - κ` whenever `∃ W ∈ \mathcal K, \mathbf F(|Φ(x)|_g, W) ≤ r`.
(Notice that when `\mathcal K = ∅`, the second condition is vacuous and `Ψ = Φ` succeeds.) -/
def Proposition_4_2_Stmt {n m : ℕ} (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (b : ℕ), 1 ≤ b →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (K : Set (Measure (Plane n M))),
    (∀ V ∈ K, IsMVarifold m V) →
    (∀ V : ℕ → Measure (Plane n M), (∀ j, V j ∈ K) →
      ∃ (φ : ℕ → ℕ) (W : Measure (Plane n M)), StrictMono φ ∧ W ∈ K ∧
        Tendsto (fun j => pittsDist (V (φ j)) W) atTop (𝓝 0)) →
    (∀ V ∈ K, ∃ A : Fin (admissibleCount n m b) → Set M,
      IsAdmissibleFamily g m b A ∧ ∀ i, ¬ IsAlmostMinimizingIn m g hg (A i) V) →
    ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧
      ∀ (ϱ : ℝ), 0 < ϱ →
      ∀ (L : ℕ) (X : CubicalComplex (admissibleDim n m b) L) (Φ : X.carrier → Mod2Cycle m M),
        IsMassContinuous g hg Φ →
        ∃ Ψ : X.carrier → Mod2Cycle m M,
          IsMassContinuous g hg Ψ ∧ IsFlatHomotopic Φ Ψ ∧
          (∀ x : X.carrier, ((Ψ x).mass g hg).toReal ≤ ((Φ x).mass g hg).toReal + ϱ) ∧
          (∀ x : X.carrier, (∃ W ∈ K, pittsDist ((Φ x).varifold g hg) W ≤ r) →
            ((Ψ x).mass g hg).toReal ≤ ((Φ x).mass g hg).toReal - κ)

open scoped Classical in
/-- **Theorem 1.6 (Envelope Theorem):**
Let `M` be a closed connected smooth `n`-manifold (`n ≥ 2`), `1 ≤ m ≤ n - 1`, `p ≥ 1`, `lam` a
width generator (`IsWidthGenerator n m M lam`), and let `(g_t)` be a smooth path of symmetric
`2`-tensors (`HasPathDeriv γ γ'`) with `γ(t_0) ∈ Met(M)` at an interior point `t_0` of an open
interval `I` on which `γ(t) ∈ Met(M)`. Suppose that `ω(t) = \omega_p^m(γ(t))` is differentiable at
`t_0` with derivative `b`. Put `k = γ'(t_0)`. Then there exist
`V^-, V^+ ∈ \mathcal S_p^m(γ(t_0)) ⊆ \mathcal{IV}_m(γ(t_0))` realizing `ω(t_0)` such that
`D_k(V^-) ≤ b ≤ D_k(V^+)`. -/
def Theorem_1_6_Stmt {n m : ℕ} (M : ClosedManifold n)
    (lam : Cocycle (ZeroCycleComp m M) (n - m)) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  IsWidthGenerator n m M lam →
  ∀ (p : ℕ), 1 ≤ p →
  ∀ (γ γ' : ℝ → SymTensor n M) (t₀ : ℝ) (I : Set ℝ),
    IsOpen I → t₀ ∈ I → (∀ t ∈ I, γ t ∈ Met n M) → HasPathDeriv γ γ' →
  ∀ (h0 : γ t₀ ∈ Met n M) (b : ℝ),
    HasDerivAt (fun t => if h : γ t ∈ Met n M then (mWidth m lam (γ t) h p).toReal else 0) b t₀ →
    ∃ Vminus Vplus : Measure (Plane n M),
      Vminus ∈ widthRealizerSet m lam p (γ t₀) h0 ∧
      Vplus ∈ widthRealizerSet m lam p (γ t₀) h0 ∧
      massDerivative (γ t₀) (γ' t₀) Vminus ≤ b ∧
      b ≤ massDerivative (γ t₀) (γ' t₀) Vplus

/-- **Theorem 1.6 Constant-Path Corollary:**
For every closed connected smooth `n`-manifold `M` (`n ≥ 2`), `1 ≤ m ≤ n - 1`, width generator
`lam`, `p ≥ 1`, and `g ∈ Met(M)`, the width-realizer set `\mathcal S_p^m(g)` is nonempty. -/
def Theorem_1_6_ConstPath_Stmt {n m : ℕ} (M : ClosedManifold n)
    (lam : Cocycle (ZeroCycleComp m M) (n - m)) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  IsWidthGenerator n m M lam →
  ∀ (p : ℕ), 1 ≤ p → ∀ (g : SymTensor n M) (hg : g ∈ Met n M),
    (widthRealizerSet m lam p g hg).Nonempty

end MinimalEquidistribution
