/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Width.Blocks
public import DistinctAreas.Width.Comparison

/-!
# The widths along paths and sequences of metrics

The widths are continuous on the set of metrics, and locally Lipschitz along smooth paths, with a
constant that is proportional to the width itself.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-! ### Comparison of tensors near a given tensor -/

namespace Continuity

/-- A metric is nonnegative on all vectors. -/
theorem nonneg_of_mem {g : SymTensor n M} (hg : g ∈ Met n M) (x : M) (v : TangentSpace (𝓡 n) x) :
    0 ≤ g.1 x v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (hg x v hv).le

/-- The tensors `k` with `|k(v, v)| ≤ g(v, v)` for all `v` form a neighbourhood of zero. -/
theorem eventually_abs_le {g : SymTensor n M} (hg : g ∈ Met n M) :
    ∀ᶠ k in 𝓝 (0 : SymTensor n M), ∀ (x : M) (v : TangentSpace (𝓡 n) x),
      |k.1 x v v| ≤ g.1 x v v := by
  obtain ⟨I, K, hK, hI⟩ := exists_cover M
  choose δ hδ hδg using fun p => exists_pos_le_coord hg p (hK p).1 (hK p).2
  have h1 : ∀ p ∈ I, ∀ᶠ k in 𝓝 (0 : SymTensor n M), ∀ y ∈ K p,
      ‖SymTensor.coord k p y‖ < δ p := by
    intro p _
    have h2 := isRep_symTensor.tendsto_iff.1 (tendsto_id (α := SymTensor n M) (x := 𝓝 0)) p 0
      (K p) (hK p).2 (hK p).1 (δ p) (hδ p)
    simpa only [norm_iteratedFDeriv_zero, id, sub_zero] using h2
  filter_upwards [(Finset.eventually_all I).2 h1] with k hk x v
  obtain ⟨p, hpI, hxp, hxK⟩ := hI x
  obtain ⟨w, hw⟩ := (chartD_bijective p x hxp).2 v
  have hyK := interior_subset hxK
  have h3 : ∀ l : SymTensor n M,
      SymTensor.coord l p (chartAt (Eu n) p x) w w = form l x v v := by
    intro l
    rw [coord_eq, pull_apply, hw, (chartAt (Eu n) p).left_inv hxp]
  have h5 := hδg p _ hyK w
  have h6 := (SymTensor.coord k p (chartAt (Eu n) p x)).le_opNorm₂ w w
  rw [h3] at h5 h6
  have h7 : ‖SymTensor.coord k p (chartAt (Eu n) p x)‖ * ‖w‖ * ‖w‖ ≤ δ p * ‖w‖ ^ 2 := by
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (hk p hpI _ hyK).le (by positivity)
  exact h6.trans (h7.trans h5)

/-- For a metric `g` and `η > 0`, all tensors `k` near `k₀` satisfy `|k - k₀| ≤ η g`. -/
theorem eventually_abs_sub_le {g : SymTensor n M} (hg : g ∈ Met n M) (k₀ : SymTensor n M) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ k in 𝓝 k₀, ∀ (x : M) (v : TangentSpace (𝓡 n) x),
      |k.1 x v v - k₀.1 x v v| ≤ η * g.1 x v v := by
  have h1 : Tendsto (fun k : SymTensor n M => η⁻¹ • (k - k₀)) (𝓝 k₀) (𝓝 0) := by
    have hsub : ContinuousSub (SymTensor n M) := IsTopologicalAddGroup.to_continuousSub
    have h2 : Tendsto (fun k : SymTensor n M => k - k₀) (𝓝 k₀) (𝓝 (k₀ - k₀)) :=
      Tendsto.sub tendsto_id tendsto_const_nhds
    have h3 : Tendsto (fun k : SymTensor n M => η⁻¹ • (k - k₀)) (𝓝 k₀) (𝓝 (η⁻¹ • (k₀ - k₀))) :=
      Tendsto.smul tendsto_const_nhds h2
    rwa [sub_self, smul_zero] at h3
  filter_upwards [h1.eventually (eventually_abs_le hg)] with k hk x v
  have h3 : |η⁻¹ * (k.1 x v v - k₀.1 x v v)| ≤ g.1 x v v := hk x v
  rwa [abs_mul, abs_of_pos (inv_pos.2 hη), inv_mul_le_iff₀ hη] at h3

/-- Every tensor is bounded by a multiple of a given metric. -/
theorem exists_abs_le {g : SymTensor n M} (hg : g ∈ Met n M) (k : SymTensor n M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : M) (v : TangentSpace (𝓡 n) x), |k.1 x v v| ≤ B * g.1 x v v := by
  have h1 : Tendsto (fun c : ℝ => c • k) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun c : ℝ => c • k := continuous_id.smul continuous_const
    have h3 := h2.tendsto 0
    rw [zero_smul] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨c, hc, hc0⟩ :=
    ((h1.eventually (eventually_abs_le hg)).and self_mem_nhdsWithin).exists
  have hc0' : 0 < c := hc0
  refine ⟨c⁻¹, (inv_pos.2 hc0').le, fun x v => ?_⟩
  have h4 : |c * k.1 x v v| ≤ g.1 x v v := hc x v
  rw [abs_mul, abs_of_pos hc0'] at h4
  rwa [← div_eq_inv_mul, le_div_iff₀' hc0']

/-- For a metric `g` and `c > 1`, all tensors `k` near `g` satisfy `k ≤ c² g` and `g ≤ c² k`. -/
theorem eventually_comparable {g : SymTensor n M} (hg : g ∈ Met n M) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ k in 𝓝 g, ∀ (x : M) (v : TangentSpace (𝓡 n) x),
      k.1 x v v ≤ c ^ 2 * g.1 x v v ∧ g.1 x v v ≤ c ^ 2 * k.1 x v v := by
  have hc0 : 0 < c := one_pos.trans hc
  have hη : 0 < 1 - c⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hc)
  filter_upwards [eventually_abs_sub_le hg g hη] with k hk x v
  have h0 := nonneg_of_mem hg x v
  obtain ⟨h1, h2⟩ := abs_le.1 (hk x v)
  have h3 : c⁻¹ * g.1 x v v ≤ k.1 x v v := by linarith
  have h4 : 0 < c⁻¹ := inv_pos.2 hc0
  constructor
  · have h5 : 2 - c⁻¹ ≤ c ^ 2 := by
      have h6 : c⁻¹ * (c - 1) ^ 2 = c - 2 + c⁻¹ := by
        field_simp
        ring
      have h7 : 0 ≤ c⁻¹ * (c - 1) ^ 2 := by positivity
      have h8 : c ≤ c ^ 2 := le_self_pow₀ hc.le two_ne_zero
      linarith
    calc k.1 x v v ≤ (2 - c⁻¹) * g.1 x v v := by linarith
      _ ≤ c ^ 2 * g.1 x v v := mul_le_mul_of_nonneg_right h5 h0
  · calc g.1 x v v ≤ c * g.1 x v v := le_mul_of_one_le_left h0 hc.le
      _ = c ^ 2 * (c⁻¹ * g.1 x v v) := by field_simp
      _ ≤ c ^ 2 * k.1 x v v := mul_le_mul_of_nonneg_left h3 (by positivity)

/-! ### Elementary estimates -/

/-- `(1 + x)^m ≤ 1 + 2^m x` for `0 ≤ x ≤ 1`. -/
theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 + x) ^ m ≤ 1 + 2 ^ m * x := by
  have h1 : ∀ m : ℕ, (1 + x) ^ m ≤ 1 + (2 ^ m - 1) * x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
      calc (1 + x) ^ (m + 1) = (1 + x) ^ m * (1 + x) := pow_succ _ _
        _ ≤ (1 + (2 ^ m - 1) * x) * (1 + x) := by gcongr
        _ ≤ 1 + (2 ^ (m + 1) - 1) * x := by
          have h3 : 0 ≤ (2 ^ m - 1) * (x * (1 - x)) :=
            mul_nonneg (by linarith) (mul_nonneg hx (by linarith))
          rw [pow_succ]
          linarith
  refine (h1 m).trans ?_
  linarith

/-- An upper bound `a ≤ c^m b` for real numbers. -/
theorem toReal_le {a b : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) {m : ℕ} (hb : b ≠ ⊤)
    (h : a ≤ ENNReal.ofReal c ^ m * b) : a.toReal ≤ c ^ m * b.toReal := by
  have h1 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hb) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc] at h1

/-- If `a` is finite and `a < b`, then `c^m a < b` for some `c > 1`. -/
theorem exists_one_lt_mul_lt {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hab : a < b) (m : ℕ) :
    ∃ c : ℝ, 1 < c ∧ ENNReal.ofReal c ^ m * a < b := by
  have h1 : Tendsto (fun c : ℝ => ENNReal.ofReal c ^ m * a) (𝓝[>] 1) (𝓝 a) := by
    have h2 : Tendsto (fun c : ℝ => ENNReal.ofReal c ^ m) (𝓝[>] 1) (𝓝 1) := by
      have h3 := ((ENNReal.continuous_pow m).comp ENNReal.continuous_ofReal).tendsto (1 : ℝ)
      simp only [Function.comp_apply, ENNReal.ofReal_one, one_pow] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const h2 (Or.inr ha)
  obtain ⟨c, hc, hc1⟩ := ((h1.eventually (gt_mem_nhds hab)).and self_mem_nhdsWithin).exists
  exact ⟨c, hc1, hc⟩

end Continuity

/-! ### The widths along paths and sequences -/

/-- **Comparison along a smooth path.** Near a time `t₀` at which `γ t₀` is a metric, all `γ t` are
metrics and `γ t' ≤ (1 + L |t' - t|)² γ t`. -/
theorem exists_comparison_path {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') {t₀ : ℝ}
    (h₀ : γ t₀ ∈ Met n M) : ∃ ε > 0, ∃ L : ℝ, 0 ≤ L ∧ (∀ t, |t - t₀| < ε → γ t ∈ Met n M) ∧
      ∀ t t', |t - t₀| < ε → |t' - t₀| < ε → ∀ (x : M) (v : TangentSpace (𝓡 n) x),
        (γ t').1 x v v ≤ (1 + L * |t' - t|) ^ 2 * (γ t).1 x v v := by
  have hc : Continuous γ :=
    isRep_symTensor.continuous_path rfl ((isSmoothPath_iff γ).1 hγ.smooth)
  have hc' : Continuous γ' :=
    isRep_symTensor.continuous_path rfl ((isSmoothPath_iff γ').1 hγ.smooth_deriv)
  obtain ⟨B, hB, hBg⟩ := Continuity.exists_abs_le h₀ (γ' t₀)
  have h1 := (hc.tendsto t₀).eventually (isOpen_Met.mem_nhds h₀)
  have h2 := (hc.tendsto t₀).eventually
    (Continuity.eventually_abs_sub_le h₀ (γ t₀) (one_half_pos (α := ℝ)))
  have h3 := (hc'.tendsto t₀).eventually
    (Continuity.eventually_abs_sub_le h₀ (γ' t₀) (one_pos (α := ℝ)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  simp only [Real.dist_eq] at hball
  refine ⟨ε, hε, B + 1, by positivity, fun t ht => (hball ht).1, fun t t' ht ht' x v => ?_⟩
  -- the derivative is at most `(B + 1) γ t₀` on the interval
  have hder : ∀ s ∈ Metric.ball t₀ ε, ‖(γ' s).1 x v v‖ ≤ (B + 1) * (γ t₀).1 x v v := by
    intro s hs
    have h4 := (hball (Real.dist_eq s t₀ ▸ Metric.mem_ball.1 hs)).2.2 x v
    have h5 := hBg x v
    rw [Real.norm_eq_abs]
    have h6 := abs_add_le ((γ' s).1 x v v - (γ' t₀).1 x v v) ((γ' t₀).1 x v v)
    rw [sub_add_cancel] at h6
    linarith
  have hmv := (convex_ball t₀ ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => (γ s).1 x v v) (fun s _ => (hγ.hasDerivAt s x v v).hasDerivWithinAt) hder
    (Metric.mem_ball.2 (by rwa [Real.dist_eq]) : t ∈ Metric.ball t₀ ε)
    (Metric.mem_ball.2 (by rwa [Real.dist_eq]) : t' ∈ Metric.ball t₀ ε)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  -- the metric at the time `t` is at least half of the metric at the time `t₀`
  have h7 : (γ t₀).1 x v v ≤ 2 * (γ t).1 x v v := by
    have := (abs_le.1 ((hball ht).2.1 x v)).1
    linarith
  have h8 : 0 ≤ (γ t).1 x v v := Continuity.nonneg_of_mem (hball ht).1 x v
  have hs : 0 ≤ (B + 1) * |t' - t| := by positivity
  have h9 : (B + 1) * (γ t₀).1 x v v * |t' - t| ≤
      (B + 1) * |t' - t| * (2 * (γ t).1 x v v) := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left h7 hs
  have h10 := (le_abs_self _).trans hmv
  have h11 : 0 ≤ ((B + 1) * |t' - t|) ^ 2 * (γ t).1 x v v := by positivity
  linarith

/-- **The widths are locally Lipschitz along smooth paths,** with a constant that is proportional to
the width. The interval and the factor `L` do not depend on `p`. -/
theorem exists_lipschitz_width {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') {t₀ : ℝ}
    (h₀ : γ t₀ ∈ Met n M) : ∃ ε > 0, ∃ L : ℝ, 0 ≤ L ∧ (∀ t, |t - t₀| < ε → γ t ∈ Met n M) ∧
      ∀ p : ℕ, width (γ t₀) p ≠ ⊤ → (∀ t, |t - t₀| < ε → width (γ t) p ≠ ⊤) ∧
        ∀ t t', |t - t₀| < ε → |t' - t₀| < ε →
          |(width (γ t') p).toReal - (width (γ t) p).toReal| ≤
            L * (width (γ t₀) p).toReal * |t' - t| := by
  obtain ⟨ε₁, hε₁, L, hL, hmet, hcomp⟩ := exists_comparison_path hγ h₀
  obtain ⟨ε, hε, hεε₁, hεL⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ L * (2 * ε) ≤ 1 := by
    refine ⟨min ε₁ (1 / (2 * (L + 1))), by positivity, min_le_left _ _, ?_⟩
    calc L * (2 * min ε₁ (1 / (2 * (L + 1)))) ≤ L * (2 * (1 / (2 * (L + 1)))) := by
          gcongr
          exact min_le_right _ _
      _ = L / (L + 1) := by field_simp
      _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  -- the comparison of the widths at two times
  have hw : ∀ t t', |t - t₀| < ε → |t' - t₀| < ε → ∀ p, width (γ t') p ≤
      ENNReal.ofReal (1 + L * |t' - t|) ^ (n - 1) * width (γ t) p := by
    intro t t' ht ht' p
    have h1 : 0 < 1 + L * |t' - t| := by positivity
    refine width_le_mul h1 (hcomp t t' (ht.trans_le hεε₁) (ht'.trans_le hεε₁)) h1 ?_ p
    rw [abs_sub_comm t' t]
    exact hcomp t' t (ht'.trans_le hεε₁) (ht.trans_le hεε₁)
  have hsmall : ∀ t t', |t - t₀| < ε → |t' - t₀| < ε → L * |t' - t| ≤ 1 := by
    intro t t' ht ht'
    refine le_trans ?_ hεL
    gcongr
    have h1 := abs_sub_le t' t₀ t
    rw [abs_sub_comm t₀ t] at h1
    linarith
  have h00 : |t₀ - t₀| < ε := by simpa using hε
  refine ⟨ε, hε, 2 ^ (n - 1) * L * 2 ^ (n - 1), by positivity,
    fun t ht => hmet t (ht.trans_le hεε₁), fun p hp => ?_⟩
  have hfin : ∀ t, |t - t₀| < ε → width (γ t) p ≠ ⊤ := fun t ht =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hp)
      (hw t₀ t h00 ht p)
  -- all widths are at most `2^(n-1)` times the width at the time `t₀`
  have hbd : ∀ t, |t - t₀| < ε →
      (width (γ t) p).toReal ≤ 2 ^ (n - 1) * (width (γ t₀) p).toReal := by
    intro t ht
    refine (Continuity.toReal_le (by positivity) hp (hw t₀ t h00 ht p)).trans ?_
    gcongr
    linarith [hsmall t₀ t h00 ht]
  -- the estimate from above, for two times in any order
  have hup : ∀ t t', |t - t₀| < ε → |t' - t₀| < ε →
      (width (γ t') p).toReal - (width (γ t) p).toReal ≤
        2 ^ (n - 1) * L * 2 ^ (n - 1) * (width (γ t₀) p).toReal * |t' - t| := by
    intro t t' ht ht'
    have h1 := Continuity.toReal_le (by positivity) (hfin t ht) (hw t t' ht ht' p)
    have h2 := Continuity.one_add_pow_le (by positivity) (hsmall t t' ht ht') (n - 1)
    have h3 : (width (γ t') p).toReal ≤
        (1 + 2 ^ (n - 1) * (L * |t' - t|)) * (width (γ t) p).toReal := by
      refine h1.trans ?_
      gcongr
    have h4 : 2 ^ (n - 1) * (L * |t' - t|) * (width (γ t) p).toReal ≤
        2 ^ (n - 1) * (L * |t' - t|) * (2 ^ (n - 1) * (width (γ t₀) p).toReal) := by
      gcongr
      exact hbd t ht
    linarith
  refine ⟨hfin, fun t t' ht ht' => abs_le.2 ⟨?_, hup t t' ht ht'⟩⟩
  have h1 := hup t' t ht' ht
  rw [abs_sub_comm t t'] at h1
  linarith

/-- **The widths are continuous** along converging sequences of metrics. -/
theorem tendsto_width {s : ℕ → SymTensor n M} {g : SymTensor n M} (_ : ∀ j, s j ∈ Met n M)
    (hg : g ∈ Met n M) (hs : Tendsto s atTop (𝓝 g)) {p : ℕ} (hp : width g p ≠ ⊤) :
    Tendsto (fun j => width (s j) p) atTop (𝓝 (width g p)) := by
  have hcomp : ∀ c : ℝ, 1 < c → ∀ᶠ j in atTop,
      width (s j) p ≤ ENNReal.ofReal c ^ (n - 1) * width g p ∧
        width g p ≤ ENNReal.ofReal c ^ (n - 1) * width (s j) p := by
    intro c hc
    have hc0 : 0 < c := one_pos.trans hc
    filter_upwards [hs.eventually (Continuity.eventually_comparable hg hc)] with j hj
    exact ⟨width_le_mul hc0 (fun x v => (hj x v).1) hc0 (fun x v => (hj x v).2) p,
      width_le_mul hc0 (fun x v => (hj x v).2) hc0 (fun x v => (hj x v).1) p⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨c, hc, hca⟩ := Continuity.exists_one_lt_mul_lt ha.ne_top ha (n - 1)
    filter_upwards [hcomp c hc] with j hj
    by_contra hle
    refine absurd (hj.2.trans ?_) (not_le.2 hca)
    gcongr
    exact not_lt.1 hle
  · obtain ⟨c, hc, hca⟩ := Continuity.exists_one_lt_mul_lt hp ha (n - 1)
    filter_upwards [hcomp c hc] with j hj
    exact hj.1.trans_lt hca

end DistinctAreas
