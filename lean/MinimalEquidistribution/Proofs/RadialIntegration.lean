/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
Version 1
-/
module

public import MinimalEquidistribution.Proofs.AlmostMinIntegrality

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Classical
open MeasureTheory Set Filter Bundle

namespace MinimalEquidistribution

open DistinctAreas

/-- **1D radial layer-cake identity on `TorusN n`:** if a finite measure `μ` on `TorusN n`
satisfies `μ (torusExp n '' Metric.ball 0 σ) = ENNReal.ofReal (Θ₀ * σ ^ (n - 1))` for all
`σ ∈ Ioo a b` (`0 ≤ a < b < 4`, `3 ≤ n`, `0 ≤ Θ₀`), and when `a = 0` also `μ {torusExp n 0} = 0`,
then for every continuous function `h : ℝ → ℝ`:
`∫ p in torusExp n '' {z | a < ‖z‖ ∧ ‖z‖ < b}, h ‖torusLog n p‖ ∂μ =
  ∫ r in a..b, h r * (Θ₀ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2))`. -/
theorem radial_integral_eq_of_ball_power {n : ℕ} (hn : 3 ≤ n)
    (μ : Measure (TorusN.toClosedManifold n)) (hμ_fin : μ univ ≠ ⊤)
    {a b Θ₀ : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb4 : b < 4) (hΘ₀ : 0 ≤ Θ₀)
    (hball : ∀ σ : ℝ, a < σ → σ < b →
      μ (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) = ENNReal.ofReal (Θ₀ * σ ^ (n - 1)))
    (hzero : a = 0 → μ {TorusN.torusExp n 0} = 0)
    (h : ℝ → ℝ) (hh : Continuous h) :
    ∫ p in TorusN.torusExp n '' {z : Eu n | a < ‖z‖ ∧ ‖z‖ < b}, h ‖TorusN.torusLog n p‖ ∂μ =
      ∫ r in a..b, h r * (Θ₀ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2)) := by
  let TMan := TorusN.toClosedManifold n
  let A_e : Set (Eu n) := {z : Eu n | a < ‖z‖ ∧ ‖z‖ < b}
  let A_T : Set TMan := TorusN.torusExp n '' A_e
  have hAe_open : IsOpen A_e :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAe_6 : A_e ⊆ Metric.ball (0 : Eu n) 6 := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2]
  have hAT_open : IsOpen A_T := TorusN.isOpen_torusExp_image hAe_open hAe_6
  have hAT_sub_open : A_T ⊆ TorusN.torusOpen n := by
    rintro _ ⟨z, hz, rfl⟩; exact TorusN.torusExp_mem_torusOpen (hAe_6 hz)
  -- Define a globally measurable radius function `rad : TMan → ℝ` agreeing with `‖torusLog n p‖` on `A_T`:
  let rad : TMan → ℝ := fun p => if p ∈ A_T then ‖TorusN.torusLog n p‖ else -1
  have hrad_meas : Measurable rad := by
    have hcont : ContinuousOn (fun p => ‖TorusN.torusLog n p‖) A_T :=
      ((TorusN.contMDiffOn_torusLog n).continuousOn.mono hAT_sub_open).norm
    exact hcont.measurable_piecewise continuousOn_const hAT_open.measurableSet
  -- Push forward `μ.restrict A_T` along `rad` and compare with `ν₂ := (volume.restrict (Ioo a b)).withDensity ...`!
  let ν₁ : Measure ℝ := (μ.restrict A_T).map rad
  let dens : ℝ → ℝ := fun r => Θ₀ * ((n - 1 : ℕ) : ℝ) * r ^ (n - 2)
  let ν₂ : Measure ℝ := (volume.restrict (Ioo a b)).withDensity fun r => ENNReal.ofReal (dens r)
  have hIoo_sub : ∀ s : Set ℝ, (rad ⁻¹' s) ∩ A_T = TorusN.torusExp n '' {z : Eu n | a < ‖z‖ ∧ ‖z‖ < b ∧ ‖z‖ ∈ s} := by
    intro s; ext p; constructor
    · rintro ⟨hp_pre, ⟨z, hz, rfl⟩⟩
      refine ⟨z, ⟨hz.1, hz.2, ?_⟩, rfl⟩
      have h1 : rad (TorusN.torusExp n z) ∈ s := hp_pre
      simpa [rad, show TorusN.torusExp n z ∈ A_T from ⟨z, hz, rfl⟩, TorusN.torusLog_torusExp (hAe_6 hz)] using h1
    · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
      have hmem : TorusN.torusExp n z ∈ A_T := ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa [rad, hmem, TorusN.torusLog_torusExp (hAe_6 ⟨h1, h2⟩)] using h3, hmem⟩
  -- For every `t ∈ Ioo a b`, compute `μ (torusExp n '' Metric.closedBall 0 t) = ENNReal.ofReal (Θ₀ * t^(n-1))`
  -- by right-continuity `⋂ k, ball 0 (t + ε_k)`!
  have hcl_ball : ∀ t : ℝ, a < t → t < b →
      μ (TorusN.torusExp n '' Metric.closedBall (0 : Eu n) t) = ENNReal.ofReal (Θ₀ * t ^ (n - 1)) := by
    intro t ht1 ht2
    let r_k : ℕ → ℝ := fun k => t + (b - t) / ((k : ℝ) + 2)
    have hr_mem : ∀ k, a < r_k k ∧ r_k k < b := fun k => by
      have hpos : 0 < (b - t) / ((k : ℝ) + 2) := by positivity
      have hlt : (b - t) / ((k : ℝ) + 2) < b - t := div_lt_self (by linarith) (by linarith)
      exact ⟨by dsimp only [r_k]; linarith, by dsimp only [r_k]; linarith⟩
    have hanti : Antitone (fun k => TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k)) := by
      intro i j hij
      apply image_mono; apply Metric.ball_subset_ball
      dsimp only [r_k]
      have hle : (b - t) / ((j : ℝ) + 2) ≤ (b - t) / ((i : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)
      linarith
    have hinter : (⋂ k : ℕ, TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k)) =
        TorusN.torusExp n '' Metric.closedBall (0 : Eu n) t := by
      ext p; constructor
      · intro hp
        have h0 := mem_iInter.mp hp 0
        rcases h0 with ⟨z, hz0, rfl⟩
        have hz6 : z ∈ Metric.ball (0 : Eu n) 6 :=
          Metric.ball_subset_ball (by linarith [(hr_mem 0).2]) hz0
        refine ⟨z, ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt
        obtain ⟨k, hk⟩ := exists_nat_gt ((b - t) / (‖z‖ - t))
        have hmem_k := mem_iInter.mp hp k
        rcases hmem_k with ⟨z', hz'k, hz'eq⟩
        have hz'6 : z' ∈ Metric.ball (0 : Eu n) 6 :=
          Metric.ball_subset_ball (by linarith [(hr_mem k).2]) hz'k
        have hzz' : z' = z := by
          have := congrArg (TorusN.torusLog n) hz'eq
          rwa [TorusN.torusLog_torusExp hz'6, TorusN.torusLog_torusExp hz6] at this
        subst z'
        have hz_lt : ‖z‖ < r_k k := by simpa [Metric.mem_ball, dist_zero_right] using hz'k
        have h1 : (b - t) / ((k : ℝ) + 2) < ‖z‖ - t := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 : (b - t) / (‖z‖ - t) < (k : ℝ) + 2 := lt_trans hk (by linarith)
          rw [div_lt_iff₀ (by linarith)] at h2; linarith
        dsimp only [r_k] at hz_lt; linarith
      · rintro ⟨z, hz, rfl⟩
        refine mem_iInter.mpr fun k => ⟨z, ?_, rfl⟩
        rw [Metric.mem_ball, dist_zero_right]
        have hzn : ‖z‖ ≤ t := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        have hpos : 0 < (b - t) / ((k : ℝ) + 2) := by positivity
        dsimp only [r_k]; linarith
    have hmeas_k : ∀ k, NullMeasurableSet (TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k)) μ := fun k =>
      (TorusN.isOpen_torusExp_image Metric.isOpen_ball
        (Metric.ball_subset_ball (by linarith [(hr_mem k).2]))).measurableSet.nullMeasurableSet
    have hfin0 : μ (TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k 0)) ≠ ⊤ :=
      ne_top_of_le_ne_top hμ_fin (measure_mono (subset_univ _))
    have htend1 : Tendsto (fun k => μ (TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k))) atTop
        (𝓝 (μ (TorusN.torusExp n '' Metric.closedBall (0 : Eu n) t))) := by
      rw [← hinter]
      exact tendsto_measure_iInter_atTop hmeas_k hanti ⟨0, hfin0⟩
    have htend2 : Tendsto (fun k => μ (TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k))) atTop
        (𝓝 (ENNReal.ofReal (Θ₀ * t ^ (n - 1)))) := by
      simp_rw [fun k => hball (r_k k) (hr_mem k).1 (hr_mem k).2]
      have hr_tend : Tendsto r_k atTop (𝓝 t) := by
        have h0 : Tendsto (fun k : ℕ => (b - t) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          simpa only [Nat.cast_add, Nat.cast_ofNat] using
            (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat (b - t))
        simpa using tendsto_const_nhds.add h0
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_const.mul (continuous_pow (n - 1))).continuousAt.tendsto.comp hr_tend)
    exact tendsto_nhds_unique htend1 htend2
  -- Similarly compute `μ (torusExp n '' Metric.closedBall 0 a) = ENNReal.ofReal (Θ₀ * a^(n-1))`!
  have hcl_a : μ (TorusN.torusExp n '' Metric.closedBall (0 : Eu n) a) = ENNReal.ofReal (Θ₀ * a ^ (n - 1)) := by
    by_cases ha_eq0 : a = 0
    · subst ha_eq0
      have hcb0 : TorusN.torusExp n '' Metric.closedBall (0 : Eu n) 0 = {TorusN.torusExp n 0} := by
        ext p; simp [Metric.closedBall_zero]
      rw [hcb0, hzero rfl, zero_pow (by omega), mul_zero, ENNReal.ofReal_zero]
    · -- Same right-continuity argument at `a` (works for any `a < b`!):
      let r_k : ℕ → ℝ := fun k => a + (b - a) / ((k : ℝ) + 2)
      have hr_mem : ∀ k, a < r_k k ∧ r_k k < b := fun k => by
        have hpos : 0 < (b - a) / ((k : ℝ) + 2) := by positivity
        have hlt : (b - a) / ((k : ℝ) + 2) < b - a := div_lt_self (by linarith) (by linarith)
        exact ⟨by dsimp only [r_k]; linarith, by dsimp only [r_k]; linarith⟩
      have hanti : Antitone (fun k => TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k)) := by
        intro i j hij; apply image_mono; apply Metric.ball_subset_ball; dsimp only [r_k]
        have hle : (b - a) / ((j : ℝ) + 2) ≤ (b - a) / ((i : ℝ) + 2) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)
        linarith
      have hinter : (⋂ k : ℕ, TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k)) =
          TorusN.torusExp n '' Metric.closedBall (0 : Eu n) a := by
        ext p; constructor
        · intro hp
          rcases mem_iInter.mp hp 0 with ⟨z, hz0, rfl⟩
          have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by linarith [(hr_mem 0).2]) hz0
          refine ⟨z, ?_, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt; push Not at hgt
          obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / (‖z‖ - a))
          rcases mem_iInter.mp hp k with ⟨z', hz'k, hz'eq⟩
          have hz'6 : z' ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by linarith [(hr_mem k).2]) hz'k
          have hzz' : z' = z := by
            have := congrArg (TorusN.torusLog n) hz'eq
            rwa [TorusN.torusLog_torusExp hz'6, TorusN.torusLog_torusExp hz6] at this
          subst z'
          have hz_lt : ‖z‖ < r_k k := by simpa [Metric.mem_ball, dist_zero_right] using hz'k
          have h1 : (b - a) / ((k : ℝ) + 2) < ‖z‖ - a := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 : (b - a) / (‖z‖ - a) < (k : ℝ) + 2 := lt_trans hk (by linarith)
            rw [div_lt_iff₀ (by linarith)] at h2; linarith
          dsimp only [r_k] at hz_lt; linarith
        · rintro ⟨z, hz, rfl⟩
          refine mem_iInter.mpr fun k => ⟨z, ?_, rfl⟩
          rw [Metric.mem_ball, dist_zero_right]
          have hzn : ‖z‖ ≤ a := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
          have hpos : 0 < (b - a) / ((k : ℝ) + 2) := by positivity
          dsimp only [r_k]; linarith
      have hmeas_k : ∀ k, NullMeasurableSet (TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k)) μ := fun k =>
        (TorusN.isOpen_torusExp_image Metric.isOpen_ball
          (Metric.ball_subset_ball (by linarith [(hr_mem k).2]))).measurableSet.nullMeasurableSet
      have htend1 : Tendsto (fun k => μ (TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k))) atTop
          (𝓝 (μ (TorusN.torusExp n '' Metric.closedBall (0 : Eu n) a))) := by
        rw [← hinter]
        exact tendsto_measure_iInter_atTop hmeas_k hanti ⟨0, ne_top_of_le_ne_top hμ_fin (measure_mono (subset_univ _))⟩
      have htend2 : Tendsto (fun k => μ (TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k))) atTop
          (𝓝 (ENNReal.ofReal (Θ₀ * a ^ (n - 1)))) := by
        simp_rw [fun k => hball (r_k k) (hr_mem k).1 (hr_mem k).2]
        have hr_tend : Tendsto r_k atTop (𝓝 a) := by
          have h0 : Tendsto (fun k : ℕ => (b - a) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
            simpa only [Nat.cast_add, Nat.cast_ofNat] using
              (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat (b - a))
          simpa using tendsto_const_nhds.add h0
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((continuous_const.mul (continuous_pow (n - 1))).continuousAt.tendsto.comp hr_tend)
      exact tendsto_nhds_unique htend1 htend2
  -- Also `μ (torusExp n '' Metric.ball 0 b) = ENNReal.ofReal (Θ₀ * b^(n-1))` by left-continuity `⋃ k, ball 0 (b - ε_k)`!
  have hball_b : μ (TorusN.torusExp n '' Metric.ball (0 : Eu n) b) = ENNReal.ofReal (Θ₀ * b ^ (n - 1)) := by
    let r_k : ℕ → ℝ := fun k => b - (b - a) / ((k : ℝ) + 2)
    have hr_mem : ∀ k, a < r_k k ∧ r_k k < b := fun k => by
      have hpos : 0 < (b - a) / ((k : ℝ) + 2) := by positivity
      have hlt : (b - a) / ((k : ℝ) + 2) < b - a := div_lt_self (by linarith) (by linarith)
      exact ⟨by dsimp only [r_k]; linarith, by dsimp only [r_k]; linarith⟩
    have hmono : Monotone (fun k => TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k)) := by
      intro i j hij; apply image_mono; apply Metric.ball_subset_ball; dsimp only [r_k]
      have hle : (b - a) / ((j : ℝ) + 2) ≤ (b - a) / ((i : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)
      linarith
    have hunion : (⋃ k : ℕ, TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k)) =
        TorusN.torusExp n '' Metric.ball (0 : Eu n) b := by
      ext p; constructor
      · rintro h; rcases mem_iUnion.mp h with ⟨k, z, hz, rfl⟩
        exact ⟨z, Metric.ball_subset_ball (hr_mem k).2.le hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        have hzn : ‖z‖ < b := by simpa [Metric.mem_ball, dist_zero_right] using hz
        obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / (b - ‖z‖))
        refine mem_iUnion.mpr ⟨k, z, ?_, rfl⟩
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : (b - a) / ((k : ℝ) + 2) < b - ‖z‖ := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 : (b - a) / (b - ‖z‖) < (k : ℝ) + 2 := lt_trans hk (by linarith)
          rw [div_lt_iff₀ (by linarith)] at h2; linarith
        dsimp only [r_k]; linarith
    have htend1 : Tendsto (fun k => μ (TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k))) atTop
        (𝓝 (μ (TorusN.torusExp n '' Metric.ball (0 : Eu n) b))) := by
      rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
    have htend2 : Tendsto (fun k => μ (TorusN.torusExp n '' Metric.ball (0 : Eu n) (r_k k))) atTop
        (𝓝 (ENNReal.ofReal (Θ₀ * b ^ (n - 1)))) := by
      simp_rw [fun k => hball (r_k k) (hr_mem k).1 (hr_mem k).2]
      have hr_tend : Tendsto r_k atTop (𝓝 b) := by
        have h0 : Tendsto (fun k : ℕ => (b - a) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          simpa only [Nat.cast_add, Nat.cast_ofNat] using
            (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat (b - a))
        simpa using tendsto_const_nhds.sub h0
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_const.mul (continuous_pow (n - 1))).continuousAt.tendsto.comp hr_tend)
    exact tendsto_nhds_unique htend1 htend2
  -- Show `ν₁ = ν₂` via `Measure.ext_of_Iic`!
  have hν_eq : ν₁ = ν₂ := by
    have : IsFiniteMeasure ν₁ := ⟨by
      rw [Measure.map_apply hrad_meas MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact (ne_top_of_le_ne_top hμ_fin (measure_mono (subset_univ _))).lt_top⟩
    have : IsFiniteMeasure ν₂ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hint : IntegrableOn dens (Ioo a b) volume :=
        ((continuous_const.mul (continuous_pow (n - 2))).integrableOn_Icc).mono_set Ioo_subset_Icc_self
      have hnn : ∀ r ∈ Ioo a b, 0 ≤ dens r := fun r hr => by
        dsimp only [dens]; exact mul_nonneg (by positivity) (pow_nonneg (ha0.trans hr.1.le) _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_mem measurableSet_Ioo).mono hnn)]
      exact ENNReal.ofReal_lt_top⟩
    refine Measure.ext_of_Iic ν₁ ν₂ fun t => ?_
    rw [Measure.map_apply hrad_meas measurableSet_Iic, Measure.restrict_apply (measurableSet_Iic.preimage hrad_meas),
      hIoo_sub, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    by_cases ht_le : t ≤ a
    · have h1 : {z : Eu n | a < ‖z‖ ∧ ‖z‖ < b ∧ ‖z‖ ∈ Iic t} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_Iic, mem_empty_iff_false, iff_false]; rintro ⟨h1, _, h3⟩; linarith
      have h2 : Iic t ∩ Ioo a b = ∅ := by ext r; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, _⟩; linarith
      rw [h1, image_empty, measure_empty, h2, Measure.restrict_empty, lintegral_zero_measure]
    · push Not at ht_le
      have hftc : ∀ c : ℝ, a ≤ c → c ≤ b →
          ∫⁻ r in Ioo a c, ENNReal.ofReal (dens r) = ENNReal.ofReal (Θ₀ * c ^ (n - 1) - Θ₀ * a ^ (n - 1)) := fun c hc1 hc2 => by
        have hint : IntegrableOn dens (Ioo a c) volume :=
          ((continuous_const.mul (continuous_pow (n - 2))).integrableOn_Icc).mono_set Ioo_subset_Icc_self
        have hnn : ∀ r ∈ Ioo a c, 0 ≤ dens r := fun r hr => by
          dsimp only [dens]; exact mul_nonneg (by positivity) (pow_nonneg (ha0.trans hr.1.le) _)
        rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioo).mono hnn)]
        congr 1
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc1]
        have hd : ∀ r ∈ uIcc a c, HasDerivAt (fun s : ℝ => Θ₀ * s ^ (n - 1)) (dens r) r := fun r _ => by
          have h1 := (hasDerivAt_pow (n - 1) r).const_mul Θ₀
          have hsub : n - 1 - 1 = n - 2 := by omega
          simpa [dens, hsub, mul_assoc] using h1
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul (continuous_pow (n - 2))).intervalIntegrable a c)
      by_cases ht_lt : t < b
      · have hset1 : TorusN.torusExp n '' {z : Eu n | a < ‖z‖ ∧ ‖z‖ < b ∧ ‖z‖ ∈ Iic t} =
            (TorusN.torusExp n '' Metric.closedBall (0 : Eu n) t) \
              (TorusN.torusExp n '' Metric.closedBall (0 : Eu n) a) := by
          ext p; constructor
          · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
            refine ⟨⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using h3, rfl⟩, ?_⟩
            rintro ⟨z', hz', hz'eq⟩
            have hzz' : z' = z := by
              have := congrArg (TorusN.torusLog n) hz'eq
              rwa [TorusN.torusLog_torusExp (Metric.closedBall_subset_ball (show a < 6 by linarith) hz'),
                TorusN.torusLog_torusExp (hAe_6 ⟨h1, h2⟩)] at this
            subst z'
            have : ‖z‖ ≤ a := by simpa [Metric.mem_closedBall, dist_zero_right] using hz'
            linarith
          · rintro ⟨⟨z, hzt, rfl⟩, hnot⟩
            have hzn : ‖z‖ ≤ t := by simpa [Metric.mem_closedBall, dist_zero_right] using hzt
            have hgt : a < ‖z‖ := by
              by_contra hle; push Not at hle
              exact hnot ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
            exact ⟨z, ⟨hgt, hzn.trans_lt ht_lt, hzn⟩, rfl⟩
        have hsub_cl : TorusN.torusExp n '' Metric.closedBall (0 : Eu n) a ⊆
            TorusN.torusExp n '' Metric.closedBall (0 : Eu n) t :=
          image_mono (Metric.closedBall_subset_closedBall ht_le.le)
        have hmeas_a : NullMeasurableSet (TorusN.torusExp n '' Metric.closedBall (0 : Eu n) a) μ :=
          (((isCompact_closedBall (0 : Eu n) a).image (TorusN.contMDiff_torusExp n).continuous).isClosed).measurableSet.nullMeasurableSet
        have hset2 : Iic t ∩ Ioo a b = Ioc a t := by
          ext r; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]; constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans_lt ht_lt⟩
        rw [hset1, measure_sdiff hsub_cl hmeas_a (ne_top_of_le_ne_top hμ_fin (measure_mono (subset_univ _))),
          hcl_ball t ht_le ht_lt, hcl_a, hset2, MeasureTheory.setLIntegral_congr Ioo_ae_eq_Ioc.symm,
          hftc t ht_le.le ht_lt.le, ← ENNReal.ofReal_sub _ (mul_nonneg hΘ₀ (pow_nonneg ha0 _))]
      · push Not at ht_lt
        have hset1 : TorusN.torusExp n '' {z : Eu n | a < ‖z‖ ∧ ‖z‖ < b ∧ ‖z‖ ∈ Iic t} =
            (TorusN.torusExp n '' Metric.ball (0 : Eu n) b) \
              (TorusN.torusExp n '' Metric.closedBall (0 : Eu n) a) := by
          ext p; constructor
          · rintro ⟨z, ⟨h1, h2, _⟩, rfl⟩
            refine ⟨⟨z, by simpa [Metric.mem_ball, dist_zero_right] using h2, rfl⟩, ?_⟩
            rintro ⟨z', hz', hz'eq⟩
            have hzz' : z' = z := by
              have := congrArg (TorusN.torusLog n) hz'eq
              rwa [TorusN.torusLog_torusExp (Metric.closedBall_subset_ball (show a < 6 by linarith) hz'),
                TorusN.torusLog_torusExp (hAe_6 ⟨h1, h2⟩)] at this
            subst z'
            have : ‖z‖ ≤ a := by simpa [Metric.mem_closedBall, dist_zero_right] using hz'
            linarith
          · rintro ⟨⟨z, hzb, rfl⟩, hnot⟩
            have hzn : ‖z‖ < b := by simpa [Metric.mem_ball, dist_zero_right] using hzb
            have hgt : a < ‖z‖ := by
              by_contra hle; push Not at hle
              exact hnot ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
            exact ⟨z, ⟨hgt, hzn, hzn.le.trans ht_lt⟩, rfl⟩
        have hsub_cl : TorusN.torusExp n '' Metric.closedBall (0 : Eu n) a ⊆
            TorusN.torusExp n '' Metric.ball (0 : Eu n) b :=
          image_mono (Metric.closedBall_subset_ball hab)
        have hmeas_a : NullMeasurableSet (TorusN.torusExp n '' Metric.closedBall (0 : Eu n) a) μ :=
          (((isCompact_closedBall (0 : Eu n) a).image (TorusN.contMDiff_torusExp n).continuous).isClosed).measurableSet.nullMeasurableSet
        have hset2 : Iic t ∩ Ioo a b = Ioo a b := by
          ext r; simp only [mem_inter_iff, mem_Iic, mem_Ioo]; constructor
          · exact fun h => h.2
          · exact fun h => ⟨h.2.le.trans ht_lt, h⟩
        rw [hset1, measure_sdiff hsub_cl hmeas_a (ne_top_of_le_ne_top hμ_fin (measure_mono (subset_univ _))),
          hball_b, hcl_a, hset2, hftc b hab.le le_rfl,
          ← ENNReal.ofReal_sub _ (mul_nonneg hΘ₀ (pow_nonneg ha0 _))]
  -- Integrate `h` against `ν₁ = ν₂`!
  have hlhs : ∫ p in A_T, h ‖TorusN.torusLog n p‖ ∂μ = ∫ r, h r ∂ν₁ := by
    rw [integral_map (μ := μ.restrict A_T) hrad_meas.aemeasurable hh.aestronglyMeasurable]
    refine setIntegral_congr_fun hAT_open.measurableSet fun p hp => ?_
    simp [rad, hp]
  have hrhs : ∫ r, h r ∂ν₂ = ∫ r in a..b, h r * dens r := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have hnn : 0 ≤ dens r := mul_nonneg (by positivity) (pow_nonneg (ha0.trans hr.1.le) _)
    simp [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_comm]
  rw [hlhs, hν_eq, hrhs]

end MinimalEquidistribution
