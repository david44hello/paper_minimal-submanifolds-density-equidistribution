/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Defs.WidthsAndClasses
public import DistinctAreas.Width.Comparison
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Metric properties of `riemDist g` and Annulus Separation (eq. (7))

We prove:
* `riemDist_self`, `riemDist_symm`, `riemDist_triangle` (via the `C¹` monotone flat-end ramp
  `flatRamp t = hermiteRamp (3 * t - 1)`, which is constant `0` on `(-∞, 1/3]` and constant `1`
  on `[2/3, ∞)`, making concatenation `C¹` at `t = 1/2` by `contMDiffAt_const`!);
* `admissible_annulus_separation` (Prop 4.2 Step 1, eq. `(7)`) and
  `setDiam_admissible_ne_top`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Chain rule for `mfderiv 𝓘(ℝ) (𝓡 n) (γ ∘ f)` -/

private theorem symTensor_smul_smul (g : SymTensor n M) (x : M) (c : ℝ)
    (v : TangentSpace (𝓡 n) x) :
    g.1 x (c • v) (c • v) = c ^ 2 * g.1 x v v := by
  rw [map_smul, map_smul]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem symTensor_neg_neg (g : SymTensor n M) (x : M) (v : TangentSpace (𝓡 n) x) :
    g.1 x (-v) (-v) = g.1 x v v := by
  have h := symTensor_smul_smul g x (-1) v
  simp only [neg_one_smul, neg_sq, one_pow, one_mul] at h
  exact h

theorem mfderiv_comp_real {γ : ℝ → M} {f : ℝ → ℝ} {c t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 n) γ (f t)) (hf : HasDerivAt f c t) :
    mfderiv 𝓘(ℝ) (𝓡 n) (fun s : ℝ => γ (f s)) t 1 =
      c • mfderiv 𝓘(ℝ) (𝓡 n) γ (f t) 1 := by
  have hf_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) f t := hf.differentiableAt.mdifferentiableAt
  have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (I'' := 𝓡 n) t hγ hf_md
  change mfderiv 𝓘(ℝ) (𝓡 n) (γ ∘ f) t 1 = _
  rw [hcomp]
  change (mfderiv 𝓘(ℝ) (𝓡 n) γ (f t)) ((mfderiv 𝓘(ℝ) 𝓘(ℝ) f t) 1) = _
  have hd : (mfderiv 𝓘(ℝ) 𝓘(ℝ) f t) 1 = (c : TangentSpace 𝓘(ℝ) (f t)) := by
    have h1 : (mfderiv 𝓘(ℝ) 𝓘(ℝ) f t : ℝ →L[ℝ] ℝ) = fderiv ℝ f t := mfderiv_eq_fderiv
    have h2 : (mfderiv 𝓘(ℝ) 𝓘(ℝ) f t : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ c :=
      h1.trans hf.hasFDerivAt.fderiv
    have h3 := congrFun (congrArg DFunLike.coe h2) (1 : ℝ)
    have h4 : (ContinuousLinearMap.toSpanSingleton ℝ c : ℝ →L[ℝ] ℝ) (1 : ℝ) = c := by simp
    exact h3.trans h4
  rw [hd]
  have hc1 : (c : TangentSpace 𝓘(ℝ) (f t)) = c • (1 : TangentSpace 𝓘(ℝ) (f t)) := by
    change c = c * 1; ring
  conv_lhs => rw [hc1]
  exact map_smul (mfderiv 𝓘(ℝ) (𝓡 n) γ (f t)) c 1

/-! ### Reflexivity and symmetry of `riemDist g` -/

theorem riemDist_self (g : SymTensor n M) (x : M) : riemDist g x x = 0 := by
  unfold riemDist
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le (fun _ : ℝ => x) (iInf_le_of_le ⟨contMDiff_const, rfl, rfl⟩ ?_)
  unfold pathLength
  have h0 : ∀ t : ℝ, ENNReal.ofReal
      √(g.1 x (mfderiv 𝓘(ℝ) (𝓡 n) (fun _ : ℝ => x) t (1 : ℝ))
        (mfderiv 𝓘(ℝ) (𝓡 n) (fun _ : ℝ => x) t (1 : ℝ))) = 0 := fun t => by
    have hmc : mfderiv 𝓘(ℝ) (𝓡 n) (fun _ : ℝ => x) t = 0 := mfderiv_const
    rw [hmc]
    change ENNReal.ofReal √(g.1 x 0 0) = 0
    simp
  simp_rw [h0]
  simp

theorem pathLength_rev (g : SymTensor n M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) 1 γ) :
    pathLength g (fun t => γ (1 - t)) = pathLength g γ := by
  unfold pathLength
  have hderiv : ∀ t : ℝ, mfderiv 𝓘(ℝ) (𝓡 n) (fun s : ℝ => γ (1 - s)) t 1 =
      -(mfderiv 𝓘(ℝ) (𝓡 n) γ (1 - t) 1) := fun t => by
    have hd : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1 : ℝ) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1; ring
    rw [mfderiv_comp_real ((hγ (1 - t)).mdifferentiableAt (by simp)) hd, neg_one_smul]
  have hfun : ∀ t : ℝ, ENNReal.ofReal
      √(g.1 (γ (1 - t)) (mfderiv 𝓘(ℝ) (𝓡 n) (fun s => γ (1 - s)) t 1)
        (mfderiv 𝓘(ℝ) (𝓡 n) (fun s => γ (1 - s)) t 1)) =
      ENNReal.ofReal
      √(g.1 (γ (1 - t)) (mfderiv 𝓘(ℝ) (𝓡 n) γ (1 - t) 1)
        (mfderiv 𝓘(ℝ) (𝓡 n) γ (1 - t) 1)) := fun t => by
    rw [hderiv t, symTensor_neg_neg]
  refine (setLIntegral_congr_fun measurableSet_Icc (fun t _ => hfun t)).trans ?_
  have hmp : MeasurePreserving (fun t : ℝ => (1 : ℝ) - t) volume volume :=
    Measure.measurePreserving_sub_left volume 1
  have hemb : MeasurableEmbedding (fun t : ℝ => (1 : ℝ) - t) :=
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
  have himg : (fun t : ℝ => (1 : ℝ) - t) ⁻¹' Icc (0 : ℝ) 1 = Icc 0 1 := by
    ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have h1 := hmp.setLIntegral_comp_preimage_emb hemb
    (fun s : ℝ => ENNReal.ofReal √(g.1 (γ s) (mfderiv 𝓘(ℝ) (𝓡 n) γ s 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ s 1)))
    (Icc 0 1)
  rw [himg] at h1
  exact h1

theorem riemDist_symm (g : SymTensor n M) (x y : M) : riemDist g x y = riemDist g y x := by
  have hle : ∀ a b : M, riemDist g a b ≤ riemDist g b a := fun a b => by
    unfold riemDist
    refine le_iInf fun γ => le_iInf fun ⟨hγ, h0, h1⟩ => ?_
    refine iInf_le_of_le (fun t => γ (1 - t)) (iInf_le_of_le ?_ (pathLength_rev g hγ).le)
    exact ⟨hγ.comp (contDiff_const.sub contDiff_id).contMDiff, by simpa using h1, by simpa using h0⟩
  exact le_antisymm (hle x y) (hle y x)

/-! ### Triangle inequality via `C¹` monotone flat-end ramp `flatRamp t = hermiteRamp (3 t - 1)` -/

/-- The `C¹` monotone cubic Hermite ramp `0` on `(-∞, 0]`, `3t² - 2t³` on `[0, 1]`, `1` on `[1, ∞)`. -/
noncomputable def hermiteRamp (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3

/-- The continuous derivative of `hermiteRamp`: `6 t (1 - t)` on `[0, 1]` and `0` outside. -/
noncomputable def hermiteRampDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 6 * t * (1 - t)

theorem hermiteRamp_nonneg (t : ℝ) : 0 ≤ hermiteRamp t := by
  unfold hermiteRamp; split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · push Not at h1 h2; nlinarith

theorem hermiteRamp_le_one (t : ℝ) : hermiteRamp t ≤ 1 := by
  unfold hermiteRamp; split_ifs with h1 h2
  · exact zero_le_one
  · exact le_rfl
  · push Not at h1 h2; nlinarith [sq_nonneg (1 - t)]

theorem hermiteRamp_eq_zero {t : ℝ} (ht : t ≤ 0) : hermiteRamp t = 0 := ite_eq_left ht
theorem hermiteRamp_eq_one {t : ℝ} (ht : 1 ≤ t) : hermiteRamp t = 1 := by
  unfold hermiteRamp; rw [ite_eq_right (by linarith), ite_eq_left ht]

theorem continuous_hermiteRampDeriv : Continuous hermiteRampDeriv := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 0 with hlt0 | rfl | hgt0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt0] with t ht
    simp [hermiteRampDeriv, ht.le]
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / 6), lt_min zero_lt_one (by linarith), fun t ht => ?_⟩
    rw [Real.dist_eq, show hermiteRampDeriv 0 = 0 by simp [hermiteRampDeriv], sub_zero]
    rw [Real.dist_eq, sub_zero] at ht
    have hlt1 : |t| < 1 := ht.trans_le (min_le_left _ _)
    have hltε : |t| < ε / 6 := ht.trans_le (min_le_right _ _)
    unfold hermiteRampDeriv
    split_ifs with h1 h2
    · simpa using hε
    · simpa using hε
    · push Not at h1 h2
      rw [abs_of_pos (by nlinarith)]
      rw [abs_of_pos h1] at hltε
      nlinarith
  · rcases lt_trichotomy t₀ 1 with hlt1 | rfl | hgt1
    · have hcont : Continuous (fun t : ℝ => 6 * t * (1 - t)) := by fun_prop
      refine hcont.continuousAt.congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt0, hlt1⟩] with t ⟨ht0, ht1⟩
      simp [hermiteRampDeriv, not_le.2 ht0, not_le.2 ht1]
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min 1 (ε / 6), lt_min zero_lt_one (by linarith), fun t ht => ?_⟩
      rw [Real.dist_eq, show hermiteRampDeriv 1 = 0 by simp [hermiteRampDeriv], sub_zero]
      rw [Real.dist_eq] at ht
      have hltε : |t - 1| < ε / 6 := ht.trans_le (min_le_right _ _)
      unfold hermiteRampDeriv
      split_ifs with h1 h2
      · simpa using hε
      · simpa using hε
      · push Not at h1 h2
        rw [abs_of_pos (by nlinarith)]
        have h1t : 1 - t < ε / 6 := by rw [abs_sub_comm, abs_of_pos (by linarith)] at hltε; exact hltε
        nlinarith
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt1] with t ht
      simp [hermiteRampDeriv, not_le.2 (zero_lt_one.trans ht), ht.le]

theorem hasDerivAt_hermiteRamp (t₀ : ℝ) : HasDerivAt hermiteRamp (hermiteRampDeriv t₀) t₀ := by
  rcases lt_trichotomy t₀ 0 with hlt0 | rfl | hgt0
  · refine (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq ?_ |>.congr_deriv (by simp [hermiteRampDeriv, hlt0.le])
    filter_upwards [isOpen_Iio.mem_nhds hlt0] with t ht
    simp [hermiteRamp, ht.le]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : hermiteRampDeriv 0 = 0 := by simp [hermiteRampDeriv]
    rw [h0, Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.Eventually, mem_nhdsWithin]
    refine ⟨Metric.ball 0 (min 1 (ε / 3)), Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min zero_lt_one (by linarith)), fun t ⟨ht_ball, _⟩ => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
    have hlt1 : |t| < 1 := ht_ball.trans_le (min_le_left _ _)
    have hltε : |t| < ε / 3 := ht_ball.trans_le (min_le_right _ _)
    change dist (t⁻¹ • (hermiteRamp (0 + t) - hermiteRamp 0)) 0 < ε
    rw [Real.dist_eq, sub_zero, zero_add, hermiteRamp_eq_zero le_rfl, sub_zero, smul_eq_mul]
    unfold hermiteRamp
    split_ifs with h1 h2
    · simpa using hε
    · linarith [le_abs_self t]
    · push Not at h1 h2
      rw [abs_of_pos h1] at hltε
      have ht0 : t ≠ 0 := h1.ne'
      have hsimp : t⁻¹ * (3 * t ^ 2 - 2 * t ^ 3) = t * (3 - 2 * t) := by field_simp [ht0]
      rw [hsimp, abs_of_pos (by nlinarith)]
      nlinarith
  · rcases lt_trichotomy t₀ 1 with hlt1 | rfl | hgt1
    · have hp : HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) (6 * t₀ * (1 - t₀)) t₀ := by
        have h1 := ((hasDerivAt_pow 2 t₀).const_mul 3).sub ((hasDerivAt_pow 3 t₀).const_mul 2)
        convert h1 using 1; ring
      refine (hp.congr_of_eventuallyEq ?_).congr_deriv (by simp [hermiteRampDeriv, not_le.2 hgt0, not_le.2 hlt1])
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt0, hlt1⟩] with t ⟨ht0, ht1⟩
      simp [hermiteRamp, not_le.2 ht0, not_le.2 ht1]
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h1 : hermiteRampDeriv 1 = 0 := by simp [hermiteRampDeriv]
      rw [h1, Metric.tendsto_nhds]
      intro ε hε
      rw [Filter.Eventually, mem_nhdsWithin]
      refine ⟨Metric.ball 0 (min 1 (ε / 3)), Metric.isOpen_ball,
        Metric.mem_ball_self (lt_min zero_lt_one (by linarith)), fun t ⟨ht_ball, _⟩ => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
      have hlt1 : |t| < 1 := ht_ball.trans_le (min_le_left _ _)
      have hltε : |t| < ε / 3 := ht_ball.trans_le (min_le_right _ _)
      change dist (t⁻¹ • (hermiteRamp (1 + t) - hermiteRamp 1)) 0 < ε
      rw [Real.dist_eq, sub_zero, hermiteRamp_eq_one le_rfl, smul_eq_mul]
      unfold hermiteRamp
      split_ifs with h1' h2'
      · linarith [neg_abs_le t]
      · simpa using hε
      · push Not at h1' h2'
        have ht_neg : t < 0 := by linarith
        rw [abs_of_neg ht_neg] at hltε
        have ht0 : t ≠ 0 := ht_neg.ne
        have hsimp : t⁻¹ * (3 * (1 + t) ^ 2 - 2 * (1 + t) ^ 3 - 1) = (-t) * (3 + 2 * t) := by
          field_simp [ht0]; ring
        rw [hsimp, abs_of_pos (by nlinarith)]
        nlinarith
    · refine (hasDerivAt_const t₀ (1 : ℝ)).congr_of_eventuallyEq ?_ |>.congr_deriv
        (by simp [hermiteRampDeriv, not_le.2 (zero_lt_one.trans hgt1), hgt1.le])
      filter_upwards [isOpen_Ioi.mem_nhds hgt1] with t ht
      simp [hermiteRamp, not_le.2 (zero_lt_one.trans ht), ht.le]

theorem contDiff_hermiteRamp : ContDiff ℝ 1 hermiteRamp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_hermiteRamp t).differentiableAt, ?_⟩
  have hEq : deriv hermiteRamp = hermiteRampDeriv := funext fun t => (hasDerivAt_hermiteRamp t).deriv
  rw [hEq]
  exact continuous_hermiteRampDeriv

theorem strictMonoOn_hermiteRamp : StrictMonoOn hermiteRamp (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) contDiff_hermiteRamp.continuous.continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_hermiteRamp t).deriv]
  simp only [hermiteRampDeriv, not_le.2 ht.1, not_le.2 ht.2, ↓reduceIte]
  nlinarith [ht.1, ht.2]

/-- Flat-end `C¹` ramp: equals `0` on `(-∞, 1/3]` and `1` on `[2/3, ∞)`. -/
noncomputable def flatRamp (t : ℝ) : ℝ := hermiteRamp (3 * t - 1)

theorem contDiff_flatRamp : ContDiff ℝ 1 flatRamp :=
  contDiff_hermiteRamp.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem hasDerivAt_flatRamp (t : ℝ) : HasDerivAt flatRamp (3 * hermiteRampDeriv (3 * t - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ => 3 * s - 1) 3 t := by
    convert ((hasDerivAt_id' t).const_mul 3).sub_const 1 using 1; ring
  have hcomp := (hasDerivAt_hermiteRamp (3 * t - 1)).comp t hlin
  change HasDerivAt (hermiteRamp ∘ fun s : ℝ => 3 * s - 1) _ t
  convert hcomp using 1; ring

theorem flatRamp_eq_zero {t : ℝ} (ht : t ≤ 1 / 3) : flatRamp t = 0 :=
  hermiteRamp_eq_zero (by linarith)

theorem flatRamp_eq_one {t : ℝ} (ht : 2 / 3 ≤ t) : flatRamp t = 1 :=
  hermiteRamp_eq_one (by linarith)

/-- Reparametrizing a `C¹` curve by `flatRamp` preserves `pathLength` (since `flatRamp` is
constant outside `[1/3, 2/3]` and strictly increasing onto `[0, 1]` on `[1/3, 2/3]`). -/
theorem pathLength_comp_flatRamp (g : SymTensor n M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) 1 γ) :
    pathLength g (fun t => γ (flatRamp t)) = pathLength g γ := by
  unfold pathLength
  have hspeed : ∀ t : ℝ, ENNReal.ofReal
      √(g.1 (γ (flatRamp t)) (mfderiv 𝓘(ℝ) (𝓡 n) (fun s => γ (flatRamp s)) t 1)
        (mfderiv 𝓘(ℝ) (𝓡 n) (fun s => γ (flatRamp s)) t 1)) =
      ENNReal.ofReal |3 * hermiteRampDeriv (3 * t - 1)| *
        ENNReal.ofReal √(g.1 (γ (flatRamp t)) (mfderiv 𝓘(ℝ) (𝓡 n) γ (flatRamp t) 1)
          (mfderiv 𝓘(ℝ) (𝓡 n) γ (flatRamp t) 1)) := fun t => by
    have hmf := mfderiv_comp_real ((hγ (flatRamp t)).mdifferentiableAt (by simp)) (hasDerivAt_flatRamp t)
    rw [hmf, symTensor_smul_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      ENNReal.ofReal_mul (abs_nonneg _)]
  refine (setLIntegral_congr_fun measurableSet_Icc (fun t _ => hspeed t)).trans ?_
  -- Outside `Icc (1/3) (2/3)`, `hermiteRampDeriv (3 t - 1) = 0`, so the integral restricts to `Icc (1/3) (2/3)`.
  have hres : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal |3 * hermiteRampDeriv (3 * t - 1)| *
        ENNReal.ofReal √(g.1 (γ (flatRamp t)) (mfderiv 𝓘(ℝ) (𝓡 n) γ (flatRamp t) 1)
          (mfderiv 𝓘(ℝ) (𝓡 n) γ (flatRamp t) 1)) =
      ∫⁻ t in Icc (1 / 3 : ℝ) (2 / 3), ENNReal.ofReal |3 * hermiteRampDeriv (3 * t - 1)| *
        ENNReal.ofReal √(g.1 (γ (flatRamp t)) (mfderiv 𝓘(ℝ) (𝓡 n) γ (flatRamp t) 1)
          (mfderiv 𝓘(ℝ) (𝓡 n) γ (flatRamp t) 1)) := by
    have hsub : Icc (1 / 3 : ℝ) (2 / 3) ⊆ Icc 0 1 := fun t ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
    refine le_antisymm ?_ (lintegral_mono_set hsub)
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun t => ?_
    by_cases ht : t ∈ Icc (1 / 3 : ℝ) (2 / 3)
    · rw [Set.indicator_of_mem (hsub ht), Set.indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      by_cases ht01 : t ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem ht01]
        have h0 : hermiteRampDeriv (3 * t - 1) = 0 := by
          simp only [mem_Icc, not_and_or, not_le] at ht
          rcases ht with hlt | hgt
          · simp [hermiteRampDeriv, show 3 * t - 1 ≤ 0 by linarith]
          · simp [hermiteRampDeriv, show ¬ 3 * t - 1 ≤ 0 by linarith, show 1 ≤ 3 * t - 1 by linarith]
        simp [h0]
      · simp [ht01]
  rw [hres]
  have himg : flatRamp '' Icc (1 / 3 : ℝ) (2 / 3) = Icc 0 1 := by
    refine Subset.antisymm (fun _ ⟨t, _, ht⟩ => ht ▸ ⟨hermiteRamp_nonneg _, hermiteRamp_le_one _⟩) ?_
    intro y hy
    have h0 : flatRamp (1 / 3) ≤ y := by rw [flatRamp_eq_zero le_rfl]; exact hy.1
    have h1 : y ≤ flatRamp (2 / 3) := by rw [flatRamp_eq_one le_rfl]; exact hy.2
    exact intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)
      contDiff_flatRamp.continuous.continuousOn ⟨h0, h1⟩
  have hinj : InjOn flatRamp (Icc (1 / 3 : ℝ) (2 / 3)) := fun a ha b hb hab => by
    have h1 : 3 * a - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have h2 : 3 * b - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have h3 : 3 * a - 1 = 3 * b - 1 := strictMonoOn_hermiteRamp.injOn h1 h2 hab
    linarith
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
    (fun t _ => (hasDerivAt_flatRamp t).hasDerivWithinAt) hinj
    (fun s : ℝ => ENNReal.ofReal √(g.1 (γ s) (mfderiv 𝓘(ℝ) (𝓡 n) γ s 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ s 1)))
  rw [himg] at hchg
  exact hchg.symm

/-- **Triangle inequality for `riemDist g`:** `riemDist g x z ≤ riemDist g x y + riemDist g y z`. -/
theorem riemDist_triangle (g : SymTensor n M) (x y z : M) :
    riemDist g x z ≤ riemDist g x y + riemDist g y z := by
  unfold riemDist
  rw [ENNReal.iInf_add]
  refine le_iInf fun γ₁ => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun ⟨hγ₁, hγ₁0, hγ₁1⟩ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun γ₂ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun ⟨hγ₂, hγ₂0, hγ₂1⟩ => ?_
  -- Glue `γ₁ (flatRamp (2 * t))` on `t ≤ 1/2` and `γ₂ (flatRamp (2 * t - 1))` on `t ≥ 1/2`:
  -- on the open interval `(1/3, 2/3)` containing `1/2`, `γ t = y` is CONSTANT!
  let γ : ℝ → M := fun t =>
    if t ≤ 1 / 2 then γ₁ (flatRamp (2 * t)) else γ₂ (flatRamp (2 * t - 1))
  have hγ_left : ∀ t ≤ (1 / 2 : ℝ), γ t = γ₁ (flatRamp (2 * t)) := fun t ht => ite_eq_left ht
  have hγ_right : ∀ t ≥ (1 / 2 : ℝ), γ t = γ₂ (flatRamp (2 * t - 1)) := fun t ht => by
    unfold γ
    split_ifs with hle
    · have ht_eq : t = 1 / 2 := le_antisymm hle ht
      subst ht_eq
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self,
        flatRamp_eq_one (by norm_num), flatRamp_eq_zero (by norm_num), hγ₁1, hγ₂0]
    · rfl
  have hγ_c1 : ContMDiff 𝓘(ℝ) (𝓡 n) 1 γ := by
    intro t₀
    rcases lt_trichotomy t₀ (1 / 2 : ℝ) with hlt | rfl | hgt
    · have hc : ContMDiffAt 𝓘(ℝ) (𝓡 n) 1 (fun t => γ₁ (flatRamp (2 * t))) t₀ :=
        (hγ₁ _).comp t₀ ((contDiff_flatRamp.comp (contDiff_const.mul contDiff_id)).contMDiff t₀)
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      exact hγ_left t ht.le
    · -- Constant `y` on `Ioo (1/3) (2/3)`!
      refine (contMDiffAt_const (c := y)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Ioo (1 / 3) (2 / 3))] with t ⟨h1, h2⟩
      by_cases ht : t ≤ 1 / 2
      · rw [hγ_left t ht, flatRamp_eq_one (by linarith), hγ₁1]
      · rw [hγ_right t (le_of_not_ge ht), flatRamp_eq_zero (by linarith), hγ₂0]
    · have hc : ContMDiffAt 𝓘(ℝ) (𝓡 n) 1 (fun t => γ₂ (flatRamp (2 * t - 1))) t₀ :=
        (hγ₂ _).comp t₀ ((contDiff_flatRamp.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff t₀)
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      exact hγ_right t ht.le
  refine iInf_le_of_le γ (iInf_le_of_le ⟨hγ_c1,
    by rw [hγ_left 0 (by norm_num), show (2 : ℝ) * 0 = 0 by norm_num, flatRamp_eq_zero (by norm_num), hγ₁0],
    by rw [hγ_right 1 (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, flatRamp_eq_one (by norm_num), hγ₂1]⟩ ?_)
  -- Split `pathLength g γ` into `Ioo 0 (1/2)` and `Ioo (1/2) 1`, and rescale each by `2`!
  have hlen : pathLength g γ = pathLength g γ₁ + pathLength g γ₂ := by
    let S : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal
      √(g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1))
    have hsplit : ∫⁻ t in Icc (0 : ℝ) 1, S t =
        (∫⁻ t in Ioo (0 : ℝ) (1 / 2), S t) + (∫⁻ t in Ioo (1 / 2 : ℝ) 1, S t) := by
      rw [← lintegral_union measurableSet_Ioo (Set.disjoint_left.2 fun t h1 h2 => by linarith [h1.2, h2.1])]
      refine setLIntegral_congr ?_
      have hdiff : (Icc (0 : ℝ) 1 \ (Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1)) ⊆ ({0, 1 / 2, 1} : Set ℝ) := by
        intro t ⟨⟨h0, h1⟩, hnot⟩
        simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
        by_contra h3
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at h3
        have ht0 : 0 < t := lt_of_le_of_ne h0 (Ne.symm h3.1)
        have ht1 : t < 1 := lt_of_le_of_ne h1 h3.2.2
        rcases lt_or_gt_of_ne h3.2.1 with hlt | hgt
        · exact absurd hlt (not_lt.2 (hnot.1.resolve_left (not_le.2 ht0)))
        · exact absurd hgt (not_lt.2 (hnot.2.resolve_right (not_le.2 ht1)))
      have hsub : Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 ⊆ Icc 0 1 := by
        rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
      rw [ae_eq_set]
      refine ⟨measure_mono_null hdiff ((Set.toFinite _).measure_zero volume),
        by rw [Set.sdiff_eq_empty.2 hsub]; simp⟩
    have hleft_eq : ∫⁻ t in Ioo (0 : ℝ) (1 / 2), S t = pathLength g γ₁ := by
      have hagree : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), S t =
          ENNReal.ofReal 2 * ENNReal.ofReal
            √(g.1 (γ₁ (flatRamp (2 * t)))
              (mfderiv 𝓘(ℝ) (𝓡 n) (fun s => γ₁ (flatRamp s)) (2 * t) 1)
              (mfderiv 𝓘(ℝ) (𝓡 n) (fun s => γ₁ (flatRamp s)) (2 * t) 1)) := by
        intro t ht
        have hev : γ =ᶠ[𝓝 t] fun s => γ₁ (flatRamp (2 * s)) := by
          filter_upwards [isOpen_Iio.mem_nhds ht.2] with s hs
          exact hγ_left s hs.le
        have hEq_S : S t = ENNReal.ofReal √(g.1 (γ₁ (flatRamp (2 * t)))
            (mfderiv 𝓘(ℝ) (𝓡 n) (fun s => γ₁ (flatRamp (2 * s))) t 1)
            (mfderiv 𝓘(ℝ) (𝓡 n) (fun s => γ₁ (flatRamp (2 * s))) t 1)) := by
          have : ∀ (f₁ f₂ : ℝ → M) (hfe : f₁ =ᶠ[𝓝 t] f₂),
              g.1 (f₁ t) (mfderiv 𝓘(ℝ) (𝓡 n) f₁ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) f₁ t 1) =
              g.1 (f₂ t) (mfderiv 𝓘(ℝ) (𝓡 n) f₂ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) f₂ t 1) := by
            intro f₁ f₂ hfe
            have h1 := hfe.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓡 n)
            have h2 : f₁ t = f₂ t := hfe.self_of_nhds
            generalize mfderiv 𝓘(ℝ) (𝓡 n) f₁ t = D1 at h1
            generalize mfderiv 𝓘(ℝ) (𝓡 n) f₂ t = D2 at h1
            revert D1 h1; rw [h2]; intro D1 h1
            have hD : D1 = D2 := by rw [h1]; exact ContinuousLinearMap.ext fun _ => rfl
            rw [hD]
          dsimp only [S]
          rw [this γ (fun s => γ₁ (flatRamp (2 * s))) hev]
        rw [hEq_S]
        have h2 : MDifferentiableAt 𝓘(ℝ) (𝓡 n) (fun u => γ₁ (flatRamp u)) (2 * t) :=
          ((hγ₁ _).comp (2 * t) (contDiff_flatRamp.contMDiff (2 * t))).mdifferentiableAt (by simp)
        have hd2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
          convert (hasDerivAt_id' t).const_mul 2 using 1; ring
        have hmf := mfderiv_comp_real (γ := fun u => γ₁ (flatRamp u)) (f := fun s : ℝ => 2 * s) h2 hd2
        rw [hmf, symTensor_smul_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [setLIntegral_congr_fun measurableSet_Ioo hagree]
      have hderiv2 : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivWithinAt (fun s : ℝ => 2 * s) 2 (Ioo 0 (1 / 2)) t :=
        fun t _ => by
          have hd : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) 2 t := by
            simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
          exact hd.hasDerivWithinAt
      have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        hderiv2 (fun a _ b _ hab => by linarith)
        (fun s : ℝ => ENNReal.ofReal √(g.1 (γ₁ (flatRamp s))
          (mfderiv 𝓘(ℝ) (𝓡 n) (fun u => γ₁ (flatRamp u)) s 1)
          (mfderiv 𝓘(ℝ) (𝓡 n) (fun u => γ₁ (flatRamp u)) s 1)))
      have himg : (fun t : ℝ => 2 * t) '' Ioo (0 : ℝ) (1 / 2) = Ioo 0 1 := by
        ext s; simp only [mem_image, mem_Ioo]
        exact ⟨fun ⟨t, ⟨h1, h2⟩, hs⟩ => ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ => ⟨s / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rw [himg] at hchg
      have h2abs : |(2 : ℝ)| = 2 := by norm_num
      rw [h2abs] at hchg
      rw [← hchg, ← pathLength_comp_flatRamp g hγ₁]
      unfold pathLength
      exact setLIntegral_congr Ioo_ae_eq_Icc
    have hright_eq : ∫⁻ t in Ioo (1 / 2 : ℝ) 1, S t = pathLength g γ₂ := by
      have hagree : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, S t =
          ENNReal.ofReal 2 * ENNReal.ofReal
            √(g.1 (γ₂ (flatRamp (2 * t - 1)))
              (mfderiv 𝓘(ℝ) (𝓡 n) (fun s => γ₂ (flatRamp s)) (2 * t - 1) 1)
              (mfderiv 𝓘(ℝ) (𝓡 n) (fun s => γ₂ (flatRamp s)) (2 * t - 1) 1)) := by
        intro t ht
        have hev : γ =ᶠ[𝓝 t] fun s => γ₂ (flatRamp (2 * s - 1)) := by
          filter_upwards [isOpen_Ioi.mem_nhds ht.1] with s hs
          exact hγ_right s hs.le
        have hEq_S : S t = ENNReal.ofReal √(g.1 (γ₂ (flatRamp (2 * t - 1)))
            (mfderiv 𝓘(ℝ) (𝓡 n) (fun s => γ₂ (flatRamp (2 * s - 1))) t 1)
            (mfderiv 𝓘(ℝ) (𝓡 n) (fun s => γ₂ (flatRamp (2 * s - 1))) t 1)) := by
          have : ∀ (f₁ f₂ : ℝ → M) (hfe : f₁ =ᶠ[𝓝 t] f₂),
              g.1 (f₁ t) (mfderiv 𝓘(ℝ) (𝓡 n) f₁ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) f₁ t 1) =
              g.1 (f₂ t) (mfderiv 𝓘(ℝ) (𝓡 n) f₂ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) f₂ t 1) := by
            intro f₁ f₂ hfe
            have h1 := hfe.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓡 n)
            have h2 : f₁ t = f₂ t := hfe.self_of_nhds
            generalize mfderiv 𝓘(ℝ) (𝓡 n) f₁ t = D1 at h1
            generalize mfderiv 𝓘(ℝ) (𝓡 n) f₂ t = D2 at h1
            revert D1 h1; rw [h2]; intro D1 h1
            have hD : D1 = D2 := by rw [h1]; exact ContinuousLinearMap.ext fun _ => rfl
            rw [hD]
          dsimp only [S]
          rw [this γ (fun s => γ₂ (flatRamp (2 * s - 1))) hev]
        rw [hEq_S]
        have h2 : MDifferentiableAt 𝓘(ℝ) (𝓡 n) (fun u => γ₂ (flatRamp u)) (2 * t - 1) :=
          ((hγ₂ _).comp (2 * t - 1) (contDiff_flatRamp.contMDiff (2 * t - 1))).mdifferentiableAt (by simp)
        have hd2 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
          convert ((hasDerivAt_id' t).const_mul 2).sub_const 1 using 1; ring
        have hmf := mfderiv_comp_real (γ := fun u => γ₂ (flatRamp u)) (f := fun s : ℝ => 2 * s - 1) h2 hd2
        rw [hmf, symTensor_smul_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [setLIntegral_congr_fun measurableSet_Ioo hagree]
      have hderiv2 : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => 2 * s - 1) 2 (Ioo (1 / 2) 1) t :=
        fun t _ => by
          have hd : HasDerivAt (fun s : ℝ => (2 : ℝ) * s - 1) 2 t := by
            simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
          exact hd.hasDerivWithinAt
      have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        hderiv2 (fun a _ b _ hab => by linarith)
        (fun s : ℝ => ENNReal.ofReal √(g.1 (γ₂ (flatRamp s))
          (mfderiv 𝓘(ℝ) (𝓡 n) (fun u => γ₂ (flatRamp u)) s 1)
          (mfderiv 𝓘(ℝ) (𝓡 n) (fun u => γ₂ (flatRamp u)) s 1)))
      have himg : (fun t : ℝ => 2 * t - 1) '' Ioo (1 / 2 : ℝ) 1 = Ioo 0 1 := by
        ext s; simp only [mem_image, mem_Ioo]
        exact ⟨fun ⟨t, ⟨h1, h2⟩, hs⟩ => ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ => ⟨(s + 1) / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
      rw [himg] at hchg
      have h2abs : |(2 : ℝ)| = 2 := by norm_num
      rw [h2abs] at hchg
      rw [← hchg, ← pathLength_comp_flatRamp g hγ₂]
      unfold pathLength
      exact setLIntegral_congr Ioo_ae_eq_Icc
    exact hsplit.trans (by rw [hleft_eq, hright_eq])
  exact hlen.le

/-! ### Annulus separation (Proposition 4.2, Step 1, eq. `(7)`) -/

/-- **Proposition 4.2 Step 1 (Annulus separation, eq. `(7)`):**
In any `b`-admissible family `A` of `3^{2(n-m)b+1}` concentric annuli `A_i = A_g(z; s_i, r_i)`
(`r_{i+1} ≤ s_i / 5`), any set `E ⊆ M` with finite `g`-diameter satisfying
`diam_g(E) ≤ min(diam_g(A_i), diam_g(A_j))` (`i ≠ j`) cannot meet both `A_i` and `A_j`. -/
theorem admissible_annulus_separation {g : SymTensor n M} {b : ℕ}
    {A : Fin (admissibleCount n m b) → Set M} (hA : IsAdmissibleFamily g m b A)
    {i j : Fin (admissibleCount n m b)} (hij : i ≠ j)
    {E : Set M} (hE_fin : setDiam (riemDist g) E ≠ ⊤)
    (hEi : (setDiam (riemDist g) E).toReal ≤ (setDiam (riemDist g) (A i)).toReal)
    (hEj : (setDiam (riemDist g) E).toReal ≤ (setDiam (riemDist g) (A j)).toReal) :
    ¬ ((E ∩ A i).Nonempty ∧ (E ∩ A j).Nonempty) := by
  rcases hA with ⟨z, s, r, hsr, hratio⟩
  have hdec : ∀ (a c : Fin (admissibleCount n m b)), a.1 < c.1 → r c ≤ s a / 5 := by
    intro a c hac
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hac
    induction d generalizing c with
    | zero =>
      have hc : c = ⟨a.1 + 1, by omega⟩ := Fin.ext (by omega)
      rw [hc]
      exact hratio a (by omega)
    | succ d ih =>
      let prev : Fin (admissibleCount n m b) := ⟨a.1 + d + 1, by omega⟩
      have h1 : r c ≤ s prev / 5 := by
        have hc : c = ⟨prev.1 + 1, by dsimp only [prev]; omega⟩ := Fin.ext (by dsimp only [prev]; omega)
        rw [hc]
        exact hratio prev (by dsimp only [prev]; omega)
      have h2 : r prev ≤ s a / 5 := ih prev (by dsimp only [prev]; omega) (by dsimp only [prev])
      have h3 := (hsr prev).2.1
      have h4 := (hsr a).1
      linarith
  have hordered : ∀ (a c : Fin (admissibleCount n m b)), a.1 < c.1 →
      (setDiam (riemDist g) E).toReal ≤ (setDiam (riemDist g) (A c)).toReal →
      ¬ ((E ∩ A a).Nonempty ∧ (E ∩ A c).Nonempty) := by
    intro a c hac hEc ⟨⟨x, hxE, hxA⟩, ⟨y, hyE, hyC⟩⟩
    rw [(hsr a).2.2] at hxA
    rw [(hsr c).2.2] at hyC
    have hra : r c ≤ s a / 5 := hdec a c hac
    have hrc_pos : 0 < r c := lt_trans (hsr c).1 (hsr c).2.1
    have hdiam_c : setDiam (riemDist g) (A c) ≤ ENNReal.ofReal (2 * r c) := by
      unfold setDiam
      refine iSup₂_le fun u hu => iSup₂_le fun v hv => ?_
      rw [(hsr c).2.2] at hu hv
      calc riemDist g u v ≤ riemDist g u z + riemDist g z v := riemDist_triangle g u z v
        _ = riemDist g z u + riemDist g z v := by rw [riemDist_symm]
        _ ≤ ENNReal.ofReal (r c) + ENNReal.ofReal (r c) := add_le_add hu.2.le hv.2.le
        _ = ENNReal.ofReal (2 * r c) := by rw [← ENNReal.ofReal_add hrc_pos.le hrc_pos.le]; ring_nf
    have hdiam_c_real : (setDiam (riemDist g) (A c)).toReal ≤ 2 * r c := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiam_c
      rwa [ENNReal.toReal_ofReal (by linarith)] at h1
    have hlow : ENNReal.ofReal (4 * r c) ≤ riemDist g x y := by
      have htri : riemDist g z x ≤ riemDist g z y + riemDist g y x := riemDist_triangle g z y x
      rw [riemDist_symm g y x] at htri
      have hxy_fin : riemDist g x y ≠ ⊤ :=
        ne_top_of_le_ne_top hE_fin (le_iSup₂_of_le x hxE (le_iSup₂_of_le y hyE le_rfl))
      have hzy_fin : riemDist g z y ≠ ⊤ := ne_top_of_lt (hyC.2.trans ENNReal.ofReal_lt_top)
      have hzx_fin : riemDist g z x ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hzy_fin, hxy_fin⟩) htri
      have h1 : (riemDist g z x).toReal ≤ (riemDist g z y).toReal + (riemDist g x y).toReal := by
        have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hzy_fin, hxy_fin⟩) htri
        rwa [ENNReal.toReal_add hzy_fin hxy_fin] at h
      have h2 : s a < (riemDist g z x).toReal := by
        have h := ENNReal.toReal_strict_mono hzx_fin hxA.1
        rwa [ENNReal.toReal_ofReal (hsr a).1.le] at h
      have h3 : (riemDist g z y).toReal < r c := by
        have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hyC.2
        rwa [ENNReal.toReal_ofReal hrc_pos.le] at h
      have h4 : 4 * r c ≤ (riemDist g x y).toReal := by linarith
      rw [← ENNReal.ofReal_toReal hxy_fin]
      exact ENNReal.ofReal_le_ofReal h4
    have hxy_le_E : (riemDist g x y).toReal ≤ (setDiam (riemDist g) E).toReal :=
      ENNReal.toReal_mono hE_fin (le_iSup₂_of_le x hxE (le_iSup₂_of_le y hyE le_rfl))
    have h4_le : 4 * r c ≤ (riemDist g x y).toReal := by
      have hxy_fin : riemDist g x y ≠ ⊤ :=
        ne_top_of_le_ne_top hE_fin (le_iSup₂_of_le x hxE (le_iSup₂_of_le y hyE le_rfl))
      have h := ENNReal.toReal_mono hxy_fin hlow
      rwa [ENNReal.toReal_ofReal (by linarith)] at h
    linarith
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hordered i j hlt hEj
  · intro ⟨h1, h2⟩; exact hordered j i hgt hEi ⟨h2, h1⟩

/-- Every annulus in a `b`-admissible family has finite `g`-diameter (`≤ 2 r i < ⊤`). -/
theorem setDiam_admissible_ne_top {g : SymTensor n M} {b : ℕ}
    {A : Fin (admissibleCount n m b) → Set M} (hA : IsAdmissibleFamily g m b A)
    (i : Fin (admissibleCount n m b)) : setDiam (riemDist g) (A i) ≠ ⊤ := by
  rcases hA with ⟨z, s, r, hsr, _⟩
  have hrc_pos : 0 < r i := lt_trans (hsr i).1 (hsr i).2.1
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b := ENNReal.ofReal (2 * r i)) ?_
  unfold setDiam
  refine iSup₂_le fun u hu => iSup₂_le fun v hv => ?_
  rw [(hsr i).2.2] at hu hv
  calc riemDist g u v ≤ riemDist g u z + riemDist g z v := riemDist_triangle g u z v
    _ = riemDist g z u + riemDist g z v := by rw [riemDist_symm]
    _ ≤ ENNReal.ofReal (r i) + ENNReal.ofReal (r i) := add_le_add hu.2.le hv.2.le
    _ = ENNReal.ofReal (2 * r i) := by rw [← ENNReal.ofReal_add hrc_pos.le hrc_pos.le]; ring_nf

end MinimalEquidistribution
