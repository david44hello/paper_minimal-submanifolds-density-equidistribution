/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Defs.All

/-!
# The widths of two comparable metrics

If `g' ≤ c² g` and `g ≤ c₁² g'` with positive constants, then `ω_p(g') ≤ c^(n-1) ω_p(g)`. The curves
are longer by at most the factor `c`, so the distances and the diameters are larger by at most this
factor, and the Hausdorff measure of dimension `n - 1` by at most `c^(n-1)`. The essential boundary
of a set and the class of a family do not depend on the metric.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal symmDiff
open MeasureTheory Set

namespace DistinctAreas

/-! ### Hausdorff measures of comparable distances -/

section Hausdorff

variable {X : Type} {d d' : X → X → ℝ≥0∞} {C : ℝ≥0∞}

theorem setDiam_le (h : ∀ x y, d' x y ≤ C * d x y) (A : Set X) :
    setDiam d' A ≤ C * setDiam d A := by
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => (h x y).trans ?_
  gcongr
  exact (le_iSup₂ (f := fun y (_ : y ∈ A) => d x y) y hy).trans
    (le_iSup₂ (f := fun x (_ : x ∈ A) => ⨆ (y ∈ A), d x y) x hx)

/-- If `d' ≤ C d`, then the Hausdorff measure of dimension `m` for `d'` is at most `C^m` times the
one for `d`. -/
theorem hausdorffArea_le (h0 : C ≠ 0) (ht : C ≠ ⊤) (h : ∀ x y, d' x y ≤ C * d x y) (m : ℕ)
    (A : Set X) : hausdorffArea d' m A ≤ C ^ m * hausdorffArea d m A := by
  have hm0 : C ^ m ≠ 0 := pow_ne_zero _ h0
  have hmt : C ^ m ≠ ⊤ := ENNReal.pow_ne_top ht
  unfold hausdorffArea
  rw [mul_left_comm]
  gcongr
  refine iSup₂_le fun r hr => ?_
  have hr' : 0 < r / C := ENNReal.div_pos hr.ne' ht
  refine le_trans ?_ (mul_le_mul_right (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
    ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ i, t i) (_ : ∀ i, setDiam d (t i) ≤ r),
      ∑' i, ⨆ _ : (t i).Nonempty, setDiam d (t i) ^ m) (r / C) hr') _)
  simp_rw [ENNReal.mul_iInf_of_ne hm0 hmt]
  refine le_iInf fun t => le_iInf fun hA => le_iInf fun hd => ?_
  have hd' : ∀ i, setDiam d' (t i) ≤ r := fun i =>
    (setDiam_le h (t i)).trans ((mul_le_mul_right (hd i) C).trans ENNReal.mul_div_le)
  refine le_trans (iInf_le_of_le t (iInf_le_of_le hA (iInf_le _ hd'))) ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => iSup_le fun hi => ?_
  rw [iSup_pos hi, ← mul_pow]
  exact pow_le_pow_left₀ zero_le (setDiam_le h (t i)) m

theorem hausdorffArea_mono (d : X → X → ℝ≥0∞) (m : ℕ) {A B : Set X} (hAB : A ⊆ B) :
    hausdorffArea d m A ≤ hausdorffArea d m B := by
  unfold hausdorffArea
  gcongr with r hr t
  exact iInf_mono' fun hB => ⟨hAB.trans hB, le_rfl⟩

end Hausdorff

/-! ### Comparable metrics -/

section Metrics

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]
  {g g' : SymTensor n M} {c : ℝ}

theorem pathLength_le (hc : 0 < c) (h : ∀ (x : M) (v : TangentSpace (𝓡 n) x),
    g'.1 x v v ≤ c ^ 2 * g.1 x v v) (γ : ℝ → M) :
    pathLength g' γ ≤ ENNReal.ofReal c * pathLength g γ := by
  unfold pathLength
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  rw [← ENNReal.ofReal_mul hc.le]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (Real.sqrt_le_sqrt (h _ _)).trans ?_
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

theorem riemDist_le (hc : 0 < c) (h : ∀ (x : M) (v : TangentSpace (𝓡 n) x),
    g'.1 x v v ≤ c ^ 2 * g.1 x v v) (x y : M) :
    riemDist g' x y ≤ ENNReal.ofReal c * riemDist g x y := by
  have h0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  unfold riemDist
  simp_rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  exact iInf₂_mono fun γ _ => pathLength_le hc h γ

/-- The masses of the boundary of a set for two comparable metrics. -/
theorem boundaryMass_le (hc : 0 < c) (h : ∀ (x : M) (v : TangentSpace (𝓡 n) x),
    g'.1 x v v ≤ c ^ 2 * g.1 x v v) (U B : Set M) :
    boundaryMass g' U B ≤ ENNReal.ofReal c ^ (n - 1) * boundaryMass g U B :=
  hausdorffArea_le (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top (riemDist_le hc h) _ _

end Metrics

/-! ### Comparable metrics and families of cycles -/

section Families

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]
  {g g' : SymTensor n M} {c : ℝ} {N : ℕ} {K : PreAbstractSimplicialComplex (Fin N)}

theorem maxMass_le (hc : 0 < c) (h : ∀ (x : M) (v : TangentSpace (𝓡 n) x),
    g'.1 x v v ≤ c ^ 2 * g.1 x v v) (Φ : CycleFamily n M K) :
    Φ.maxMass g' ≤ ENNReal.ofReal c ^ (n - 1) * Φ.maxMass g := by
  refine iSup₂_le fun x hx => (boundaryMass_le hc h _ _).trans ?_
  gcongr
  exact le_iSup₂ (f := fun x (_ : x ∈ realization K) => boundaryMass g (Φ.region x) univ) x hx

/-- Whether a family has no concentration of mass is the same for two comparable metrics. -/
theorem noConcentration_of_le {c₁ : ℝ} (hc : 0 < c) (h : ∀ (x : M) (v : TangentSpace (𝓡 n) x),
    g'.1 x v v ≤ c ^ 2 * g.1 x v v) (hc₁ : 0 < c₁) (h₁ : ∀ (x : M) (v : TangentSpace (𝓡 n) x),
    g.1 x v v ≤ c₁ ^ 2 * g'.1 x v v) {Φ : CycleFamily n M K} (hΦ : Φ.NoConcentration g) :
    Φ.NoConcentration g' := by
  have e0 : ENNReal.ofReal c₁ ≠ 0 := (ENNReal.ofReal_pos.2 hc₁).ne'
  have et : ENNReal.ofReal c₁ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpow : ENNReal.ofReal c ^ (n - 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  -- the radius `c₁ r` tends to zero with `r`
  have hr : Filter.Tendsto (fun r : ℝ≥0∞ => ENNReal.ofReal c₁ * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c₁) (b := 0) (f := 𝓝[>] (0 : ℝ≥0∞))
        (m := fun r => r) (Filter.tendsto_id.mono_left nhdsWithin_le_nhds) (Or.inr et)
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ENNReal.mul_pos e0 (ne_of_gt hr)
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c ^ (n - 1)) (hΦ.comp hr)
    (Or.inr hpow)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun r => ?_
  refine iSup₂_le fun x hx => iSup_le fun q => (boundaryMass_le hc h _ _).trans ?_
  simp only [Function.comp_apply]
  gcongr
  -- the ball of radius `r` for `g'` lies in the ball of radius `c₁ r` for `g`
  have hball : {y | riemDist g' q y < r} ⊆ {y | riemDist g q y < ENNReal.ofReal c₁ * r} :=
    fun y hy => (riemDist_le hc₁ h₁ q y).trans_lt (ENNReal.mul_lt_mul_right e0 et hy)
  refine (hausdorffArea_mono _ _ (inter_subset_inter_right _ hball)).trans ?_
  exact (le_iSup (fun q => boundaryMass g (Φ.region x)
    {y | riemDist g q y < ENNReal.ofReal c₁ * r}) q).trans
    (le_iSup₂ (f := fun x (_ : x ∈ realization K) => ⨆ q, boundaryMass g (Φ.region x)
      {y | riemDist g q y < ENNReal.ofReal c₁ * r}) x hx)

/-- **The widths of comparable metrics.** If `g' ≤ c² g` and `g ≤ c₁² g'`, then
`ω_p(g') ≤ c^(n-1) ω_p(g)`. -/
theorem width_le_mul {c₁ : ℝ} (hc : 0 < c) (h : ∀ (x : M) (v : TangentSpace (𝓡 n) x),
    g'.1 x v v ≤ c ^ 2 * g.1 x v v) (hc₁ : 0 < c₁) (h₁ : ∀ (x : M) (v : TangentSpace (𝓡 n) x),
    g.1 x v v ≤ c₁ ^ 2 * g'.1 x v v) (p : ℕ) :
    width g' p ≤ ENNReal.ofReal c ^ (n - 1) * width g p := by
  have hp0 : ENNReal.ofReal c ^ (n - 1) ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hc).ne'
  have hpt : ENNReal.ofReal c ^ (n - 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  unfold width
  simp_rw [ENNReal.mul_iInf_of_ne hp0 hpt]
  refine iInf_mono fun N => iInf_mono fun K => iInf_mono fun Φ => ?_
  exact le_iInf fun hΦ => iInf_le_of_le ⟨hΦ.1, noConcentration_of_le hc h hc₁ h₁ hΦ.2⟩
    (maxMass_le hc h Φ)

/-- **Section 4 of the paper:** if `δ ≥ 0` and `g ≤ g' ≤ (1 + δ)² g`, then
`ω_p(g) ≤ ω_p(g') ≤ (1 + δ)^(n-1) ω_p(g)`. -/
theorem width_mono_and_le {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ (x : M) (v : TangentSpace (𝓡 n) x), g.1 x v v ≤ g'.1 x v v)
    (h' : ∀ (x : M) (v : TangentSpace (𝓡 n) x), g'.1 x v v ≤ (1 + δ) ^ 2 * g.1 x v v) (p : ℕ) :
    width g p ≤ width g' p ∧ width g' p ≤ ENNReal.ofReal (1 + δ) ^ (n - 1) * width g p := by
  have h1 : ∀ (x : M) (v : TangentSpace (𝓡 n) x), g.1 x v v ≤ (1 : ℝ) ^ 2 * g'.1 x v v :=
    fun x v => by simpa using h x v
  refine ⟨?_, width_le_mul (by positivity) h' one_pos h1 p⟩
  simpa using width_le_mul one_pos h1 (by positivity : (0 : ℝ) < 1 + δ) h' p

end Families

end DistinctAreas
