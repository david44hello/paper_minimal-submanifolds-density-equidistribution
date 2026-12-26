/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Width.Envelope
public import DistinctAreas.Width.Limits
public import DistinctAreas.Paper.WidthStatements
public import DistinctAreas.Main.Corollaries

/-!
# Theorem 1.3 (a) and (b) from a class that realizes the width

Let the metric `g` have the property (1), and let a class of minimal objects realize the width
`ω_p`. Then there is exactly one element of `S_{n-1}(g)` with the mass `ω_p(g)`, and along every
smooth path of metrics through `g` the width is differentiable at `g`, with the derivative of the
mass of this element.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

/-- A Lipschitz function whose derivatives near `0`, at almost all points, are close to `D`, is
differentiable at `0` with the derivative `D`. -/
theorem hasDerivAt_zero_of_ae_deriv {ζ : ℝ → ℝ} {ε K D : ℝ}
    (hL : ∀ t t', |t| < ε → |t'| < ε → |ζ t' - ζ t| ≤ K * |t' - t|)
    (h : ∀ η > 0, ∃ δ > 0, δ ≤ ε ∧ ∀ᵐ t : ℝ, |t| < δ → |deriv ζ t - D| ≤ η) :
    HasDerivAt ζ D 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  obtain ⟨δ, hδ, hδε, hae⟩ := h η hη
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have hmem : ∀ x ∈ uIcc 0 t, |x| < δ := by
    intro x hx
    have h1 := abs_sub_left_of_mem_uIcc hx
    rw [sub_zero, sub_zero] at h1
    exact h1.trans_lt ht
  have hLip : LipschitzOnWith K.toNNReal ζ (uIcc 0 t) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq]
    refine (hL y x ((hmem y hy).trans_le hδε) ((hmem x hx).trans_le hδε)).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (abs_nonneg _)
  have hac := hLip.absolutelyContinuousOnInterval
  have hint := hac.intervalIntegrable_deriv
  have h1 : ζ t - ζ 0 - (t - 0) • D = ∫ x in (0 : ℝ)..t, (deriv ζ x - D) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, hac.integral_deriv_eq_sub,
      intervalIntegral.integral_const]
  rw [h1, Real.norm_eq_abs (t - 0)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  filter_upwards [hae] with x hx hxt
  exact hx (hmem x (uIoc_subset_uIcc hxt))

variable {n : ℕ} {M : ClosedManifold n} {p : ℕ} {B : SymTensor n M → Set (Measure (Plane n M))}

/-- **Theorem 1.3 (a)** for one width that is realized by a class. -/
theorem RealizesWidth.existsUnique (hB : RealizesWidth p B) (hn : 2 ≤ n) {g : SymTensor n M}
    (hg : g ∈ Met n M) (hind : HasIndependentMasses g) :
    ∃! V : Measure (Plane n M), V ∈ stationaryClass g (n - 1) ∧ V univ = width g p := by
  obtain ⟨⟨V, hV⟩, hsub⟩ := hB.realizers_nonempty hn hg
  refine ⟨V, ⟨hsub V hV, hV.2⟩, fun W hW => ?_⟩
  exact eq_of_mass_eq hind ⟨n - 1, by omega, le_rfl, hW.1⟩ ⟨n - 1, by omega, le_rfl, hsub V hV⟩
    (hW.2.trans hV.2.symm)

/-- For almost all times near `0` the derivative of the width is close to the derivative of the mass
of the element that realizes the width at the time `0`. -/
theorem RealizesWidth.ae_deriv_near (hB : RealizesWidth p B) (hn : 2 ≤ n)
    (hmod : HasModels M (n - 1)) {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ')
    (hind : HasIndependentMasses (γ 0)) {ε K : ℝ} (hε : 0 < ε) (hmet : ∀ t, |t| < ε → γ t ∈ Met n M)
    (hL : ∀ t t', |t| < ε → |t'| < ε →
      |(width (γ t') p).toReal - (width (γ t) p).toReal| ≤ K * |t' - t|)
    {V : Measure (Plane n M)} (hV : V ∈ stationaryClass (γ 0) (n - 1))
    (hVm : V univ = width (γ 0) p) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ᵐ t : ℝ, |t| < δ →
      |deriv (fun t => (width (γ t) p).toReal) t - massDerivative (γ 0) (γ' 0) V| ≤ η := by
  set ζ : ℝ → ℝ := fun t => (width (γ t) p).toReal with hζ
  by_contra! hcon
  have h0 : γ 0 ∈ Met n M := hmet 0 (by simpa using hε)
  -- the times at which the derivative of the width is the derivative of the mass
  have hgood : ∀ᵐ t : ℝ, |t| < ε → ∀ W ∈ stationaryClass (γ t) (n - 1),
      W univ = width (γ t) p → massDerivative (γ t) (γ' t) W = deriv ζ t := by
    have hLip : LipschitzOnWith K.toNNReal ζ (Metric.ball 0 ε) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx hy
      rw [Real.dist_eq, Real.dist_eq]
      refine (hL y x hy hx).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (abs_nonneg _)
    filter_upwards [ae_massDerivative_eq hmod hγ ζ, hLip.ae_differentiableWithinAt_of_mem_real]
      with t h1 h2 ht W hW hWm
    have hball : t ∈ Metric.ball (0 : ℝ) ε := by rwa [Metric.mem_ball, Real.dist_eq, sub_zero]
    refine h1 (hmet t ht) ((h2 hball).differentiableAt (Metric.isOpen_ball.mem_nhds hball)) W hW ?_
    rw [measureReal_def, hWm]
  -- bad times that tend to zero
  have hbad : ∀ j : ℕ, ∃ t : ℝ, |t| < ε / (j + 1) ∧ |t| < ε ∧
      (∀ W ∈ stationaryClass (γ t) (n - 1), W univ = width (γ t) p →
        massDerivative (γ t) (γ' t) W = deriv ζ t) ∧
      η < |deriv ζ t - massDerivative (γ 0) (γ' 0) V| := by
    intro j
    have hj : ε / ((j : ℝ) + 1) ≤ ε := div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have h1 := hcon (ε / (j + 1)) (by positivity) hj
    obtain ⟨t, ht, ht'⟩ := (Filter.not_eventually.1 h1).and_eventually hgood |>.exists
    push Not at ht
    exact ⟨t, ht.1, ht.1.trans_le hj, ht' (ht.1.trans_le hj), ht.2⟩
  choose t ht htε hder hne using hbad
  have htlim : Tendsto t atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => (ht j).le) ?_
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε
  have hs : Tendsto (fun j => γ (t j)) atTop (𝓝 (γ 0)) := (hγ.continuous.tendsto 0).comp htlim
  have hs' : Tendsto (fun j => γ' (t j)) atTop (𝓝 (γ' 0)) :=
    (hγ.continuous_deriv.tendsto 0).comp htlim
  choose W hW using fun j => (hB.realizers_nonempty hn (hmet _ (htε j))).1
  have hWS : ∀ j, W j ∈ stationaryClass (γ (t j)) (n - 1) := fun j =>
    (hB.realizers_nonempty hn (hmet _ (htε j))).2 _ (hW j)
  obtain ⟨φ, U, hφ, hU, hlim⟩ := hB.exists_tendsto hn (fun j => hmet _ (htε j)) h0 hs hW
  have hUV : U = V := by
    refine eq_of_mass_eq hind ⟨n - 1, by omega, le_rfl, (hB.realizers_nonempty hn h0).2 U hU⟩
      ⟨n - 1, by omega, le_rfl, hV⟩ (hU.2.trans hVm.symm)
  subst hUV
  have hfin : ∀ (t : ℝ) (X : Measure (Plane n M)), X ∈ stationaryClass (γ t) (n - 1) →
      X univ ≠ ⊤ := fun t X hX => (isIntegralVarifold_of_mem hX).1
  have h2 := hlim.tendsto_massDerivative (fun j => hfin _ _ (hWS (φ j))) (hfin _ _ hV)
    (fun j => hmet _ (htε (φ j))) h0 (hs.comp hφ.tendsto_atTop) (hs'.comp hφ.tendsto_atTop)
  have h3 : ∀ j, η < |massDerivative (γ (t (φ j))) (γ' (t (φ j))) (W (φ j)) -
      massDerivative (γ 0) (γ' 0) U| := fun j => by
    rw [hder (φ j) _ (hWS (φ j)) (hW (φ j)).2]
    exact hne (φ j)
  have h4 := (h2.sub_const (massDerivative (γ 0) (γ' 0) U)).abs
  rw [sub_self, abs_zero] at h4
  exact absurd (ge_of_tendsto h4 (Eventually.of_forall fun j => (h3 j).le)) (not_le.2 hη)

/-- **Theorem 1.3 (b)** for one width that is realized by a class. -/
theorem RealizesWidth.hasDerivAt_width (hB : RealizesWidth p B) (hn : 2 ≤ n)
    (hmod : HasModels M (n - 1)) {g : SymTensor n M} (hg : g ∈ Met n M)
    (hind : HasIndependentMasses g) {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ')
    (h0 : γ 0 = g) {V : Measure (Plane n M)} (hV : V ∈ stationaryClass g (n - 1))
    (hVm : V univ = width g p) :
    HasDerivAt (fun t => (width (γ t) p).toReal) (massDerivative g (γ' 0) V) 0 := by
  subst h0
  obtain ⟨ε, hε, L, -, hmet, hL⟩ := exists_lipschitz_width hγ hg
  simp only [sub_zero] at hmet hL
  have hL' := (hL p (hB.width_pos hn hg).2).2
  exact hasDerivAt_zero_of_ae_deriv hL' fun η hη =>
    hB.ae_deriv_near hn hmod hγ hind hε hmet hL' hV hVm hη

end DistinctAreas
