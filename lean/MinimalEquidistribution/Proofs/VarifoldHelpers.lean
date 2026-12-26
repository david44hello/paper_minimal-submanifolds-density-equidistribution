/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.FirstVariation
public import MinimalEquidistribution.Proofs.LocalizedDeformation
public import Mathlib.Analysis.Matrix.Normed

/-!
# Shared Varifold and Smooth-Flow Helpers for Sections 4.3, 4.4, and Lemma 2.1 (C)

We prove five clean, reusable building blocks:
1. **`exists_small_diffeo`:** for any smooth `1`-parameter variation `Φ : ℝ × M → M` with
   `Φ (0, x) = x` on a closed connected manifold `M`, there exists `t_d > 0` such that for every
   `|t| ≤ t_d`, `x ↦ Φ (t, x)` is a diffeomorphism (bijective with injective `mfderiv`).
2. **Portmanteau for `VarifoldTendsto`:** `liminf_varifoldWeight_isOpen`,
   `limsup_varifoldWeight_isClosed`, and `tendsto_varifoldWeight_of_frontier_zero`.
3. **Zero-measure geodesic spheres (`ae_geodesicSphere_zero`):** for any countable family of finite
   measures on `M` and any `x ∈ M`, `0 < a < b`, Lebesgue-a.e. `s ∈ (a, b)` has
   `μ k {y | riemDist g x y = ENNReal.ofReal s} = 0` for all `k`.
4. **Support helpers for `RectChain`:** `RectChain.support_add_subset`,
   `RectChain.support_restrict_subset`.
5. **Stability along converging metrics (`isStableIn_of_varifoldTendsto_varying`):** if `s_j → g`
   in `Met n M`, `V_j → W` weakly with bounded mass, and each `V_j` is stable in an open set `U_j`
   eventually containing every compact `K ⊆ U`, then `W` is stable in `U`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal Matrix Matrix.Norms.Elementwise
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Part 1: Small-time variations are diffeomorphisms on compact connected `M` -/

private theorem tendsto_clm_apply_helper {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℕ → E →L[ℝ] F} {L₀ : E →L[ℝ] F}
    {u : ℕ → E} {u₀ : E}
    (hL : Tendsto L atTop (𝓝 L₀)) (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun j => L j (u j)) atTop (𝓝 (L₀ u₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ j in atTop, ‖u j - u₀‖ < min 1 (ε / (2 * (‖L₀‖ + 1))) := by
    filter_upwards [Metric.tendsto_nhds.1 hu (min 1 (ε / (2 * (‖L₀‖ + 1))))
      (lt_min one_pos (by positivity))] with j hj
    rwa [dist_eq_norm] at hj
  have h2 : ∀ᶠ j in atTop, ‖L j - L₀‖ < ε / (2 * (‖u₀‖ + 2)) := by
    filter_upwards [Metric.tendsto_nhds.1 hL (ε / (2 * (‖u₀‖ + 2))) (by positivity)] with j hj
    rwa [dist_eq_norm] at hj
  filter_upwards [h1, h2] with j hj1 hj2
  rw [dist_eq_norm]
  have hu_bd : ‖u j‖ ≤ ‖u₀‖ + 1 := by
    have hlt1 : ‖u j - u₀‖ < 1 := lt_of_lt_of_le hj1 (min_le_left _ _)
    linarith [norm_sub_norm_le (u j) u₀]
  have hsplit : L j (u j) - L₀ u₀ = (L j - L₀) (u j) + L₀ (u j - u₀) := by
    simp [map_sub]
  rw [hsplit]
  have hterm1 : ‖(L j - L₀) (u j)‖ < ε / 2 := by
    calc ‖(L j - L₀) (u j)‖ ≤ ‖L j - L₀‖ * ‖u j‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖L j - L₀‖ * (‖u₀‖ + 1) := mul_le_mul_of_nonneg_left hu_bd (norm_nonneg _)
      _ < (ε / (2 * (‖u₀‖ + 2))) * (‖u₀‖ + 2) := by
          have hlt2 : ‖u₀‖ + 1 < ‖u₀‖ + 2 := by linarith
          calc ‖L j - L₀‖ * (‖u₀‖ + 1) ≤ ‖L j - L₀‖ * (‖u₀‖ + 2) :=
                mul_le_mul_of_nonneg_left hlt2.le (norm_nonneg _)
            _ < (ε / (2 * (‖u₀‖ + 2))) * (‖u₀‖ + 2) :=
                mul_lt_mul_of_pos_right hj2 (by positivity)
      _ = ε / 2 := by field_simp
  have hterm2 : ‖L₀ (u j - u₀)‖ < ε / 2 := by
    have hlt_u : ‖u j - u₀‖ < ε / (2 * (‖L₀‖ + 1)) := lt_of_lt_of_le hj1 (min_le_right _ _)
    calc ‖L₀ (u j - u₀)‖ ≤ ‖L₀‖ * ‖u j - u₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖L₀‖ + 1) * ‖u j - u₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖L₀‖ + 1) * (ε / (2 * (‖L₀‖ + 1))) := mul_lt_mul_of_pos_left hlt_u (by positivity)
      _ = ε / 2 := by field_simp
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- On a closed connected smooth manifold `M`, any smooth `1`-parameter variation `Φ : ℝ × M → M`
with `Φ (0, x) = x` is a global diffeomorphism for all sufficiently small `|t| ≤ t_d`. -/
theorem exists_small_diffeo [ConnectedSpace M]
    (Φ : ℝ × M → M) (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ) (hΦ0 : ∀ x, Φ (0, x) = x) :
    ∃ t_d > 0, ∀ t : ℝ, |t| ≤ t_d →
      Function.Bijective (fun x => Φ (t, x)) ∧
      ∀ x : M, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) x) := by
  let A := canonicalAmbient M
  -- Lift `Φ` to `Ψ (t, z) = A.e.1 (Φ (t, A.ρ z))` on `univ ×ˢ A.O`.
  let Ψ : ℝ × Eu A.N → Eu A.N := fun p => A.e.1 (Φ (p.1, A.ρ p.2))
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ (univ ×ˢ A.O) := by
    have hmd : ContMDiffOn (𝓘(ℝ).prod (𝓡 A.N)) (𝓡 A.N) ∞ Ψ (univ ×ˢ A.O) := by
      have h1 : ContMDiffOn (𝓘(ℝ).prod (𝓡 A.N)) (𝓘(ℝ).prod (𝓡 n)) ∞
          (fun p : ℝ × Eu A.N => (p.1, A.ρ p.2)) (univ ×ˢ A.O) :=
        contMDiffOn_fst.prodMk (A.smooth.comp contMDiffOn_snd fun _ hp => hp.2)
      exact A.e.2.1.comp_contMDiffOn (hΦ.comp_contMDiffOn h1)
    have hmd' : ContMDiffOn (𝓘(ℝ, ℝ × Eu A.N)) (𝓘(ℝ, Eu A.N)) ∞ Ψ (univ ×ˢ A.O) := by
      rw [contMDiffOn_iff] at hmd ⊢
      simpa using hmd
    exact (contMDiffOn_iff_contDiffOn (f := Ψ)).1 hmd'
  let D : ℝ × Eu A.N → (Eu A.N →L[ℝ] Eu A.N) :=
    fun p => (fderiv ℝ Ψ p).comp (ContinuousLinearMap.inr ℝ ℝ (Eu A.N))
  have hD_cd : ContDiffOn ℝ ∞ D (univ ×ˢ A.O) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) (univ ×ˢ A.O) :=
      (hΨ_cd.fderivWithin (isOpen_univ.prod A.isOpen).uniqueDiffOn (by simp)).congr
        fun p hp => (fderivWithin_of_isOpen (isOpen_univ.prod A.isOpen) hp).symm
    exact hfd.clm_comp contDiffOn_const
  -- Key identity: `D (t, A.e.1 x) (de_x u) = de_{Φ(t,x)} (dΦ_t u)`.
  have hD_apply : ∀ (t : ℝ) (x : M) (u : TangentSpace (𝓡 n) x),
      D (t, A.e.1 x) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u) =
        mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (Φ (t, x)) (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) x u) := by
    intro t x u
    have hxO : (t, A.e.1 x) ∈ univ ×ˢ A.O := ⟨trivial, A.subset_O (A.range_subset ⟨x, rfl⟩)⟩
    have hdiffΨ : DifferentiableAt ℝ Ψ (t, A.e.1 x) :=
      (hΨ_cd.contDiffAt ((isOpen_univ.prod A.isOpen).mem_nhds hxO)).differentiableAt (by simp)
    have hinr : HasFDerivAt (fun z : Eu A.N => (t, z)) (ContinuousLinearMap.inr ℝ ℝ (Eu A.N)) (A.e.1 x) :=
      (hasFDerivAt_const t (A.e.1 x)).prodMk (hasFDerivAt_id (A.e.1 x))
    have hslice : fderiv ℝ (fun z => Ψ (t, z)) (A.e.1 x) = D (t, A.e.1 x) :=
      (hdiffΨ.hasFDerivAt.comp (A.e.1 x) hinr).fderiv
    rw [← hslice]
    have hdiff_t : DifferentiableAt ℝ (fun z => Ψ (t, z)) (A.e.1 x) :=
      (hdiffΨ.hasFDerivAt.comp (A.e.1 x) hinr).differentiableAt
    rw [← mfderiv_eu hdiff_t]
    have hcomp_eq : (fun z => Ψ (t, z)) ∘ A.e.1 = A.e.1 ∘ (fun y => Φ (t, y)) := by
      funext y; simp [Ψ, A.retract]
    have h1 := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 A.N) (I'' := 𝓡 A.N) x
      hdiff_t.mdifferentiableAt (A.e.2.1.mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 n) (I'' := 𝓡 A.N) x
      (A.e.2.1.mdifferentiableAt (by simp))
      ((hΦ.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)).mdifferentiableAt (by simp))
    rw [hcomp_eq] at h1
    exact congrArg (fun L => L u) (h1.symm.trans h2)
  -- Step 1: Uniform injectivity of `mfderiv (Φ_t) x` for small `|t| ≤ t₁` by compactness of `M`
  -- and continuity of `D (t, A.e.1 x)` on `T_x M`!
  have hsmall_inj_deriv : ∃ t₁ > 0, ∀ t : ℝ, |t| ≤ t₁ → ∀ x : M,
      Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) x) := by
    by_contra hno
    push Not at hno
    have hseq : ∀ j : ℕ, ∃ (t : ℝ) (x : M), |t| ≤ 1 / ((j : ℝ) + 1) ∧
        ¬ Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) x) := fun j => by
      obtain ⟨t, ht, x, hnot⟩ := hno (1 / ((j : ℝ) + 1)) (by positivity)
      exact ⟨t, x, ht, hnot⟩
    choose t x ht hnot using hseq
    -- For each `j`, pick a unit tangent vector `u_j : Eu A.N` in `A.e.image ⟨x j, ⊤⟩` with `D(t j, e(x j)) u_j = 0`:
    have hvec : ∀ j : ℕ, ∃ u : Eu A.N, ‖u‖ = 1 ∧ D (t j, A.e.1 (x j)) u = 0 ∧
        D (0, A.e.1 (x j)) u = u := by
      intro j
      have hker : ∃ w : TangentSpace (𝓡 n) (x j), w ≠ 0 ∧
          mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t j, y)) (x j) w = 0 := by
        by_contra hall; push Not at hall
        apply hnot j
        intro a b hab
        have hsub : mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t j, y)) (x j) (a - b) = 0 := by
          rw [map_sub, hab, sub_self]
        by_contra hne
        exact hall (a - b) (sub_ne_zero.2 hne) hsub
      obtain ⟨w, hw_ne, hw0⟩ := hker
      let v : Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (x j) w
      have hv_ne : v ≠ 0 := fun h0 => hw_ne (A.e.2.2.2 (x j) (h0.trans (map_zero _).symm))
      let u : Eu A.N := ‖v‖⁻¹ • v
      refine ⟨u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv_ne)], ?_, ?_⟩
      · have hsm := (D (t j, A.e.1 (x j))).map_smul ‖v‖⁻¹ v
        change D (t j, A.e.1 (x j)) (‖v‖⁻¹ • v) = 0
        rw [hsm]
        have hv0 : D (t j, A.e.1 (x j)) v = 0 := by
          change D (t j, A.e.1 (x j)) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (x j) w) = 0
          rw [hD_apply (t j) (x j) w, hw0, map_zero]
          rfl
        rw [hv0, smul_zero]
      · have h0 : mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (0, y)) (x j) w = w := by
          have hEq : (fun y => Φ (0, y)) = id := funext hΦ0
          rw [hEq, mfderiv_id]; rfl
        have hsm := (D (0, A.e.1 (x j))).map_smul ‖v‖⁻¹ v
        change D (0, A.e.1 (x j)) (‖v‖⁻¹ • v) = ‖v‖⁻¹ • v
        rw [hsm]
        have hvid : D (0, A.e.1 (x j)) v = v := by
          have h1 := hD_apply 0 (x j) w
          rw [hΦ0] at h1
          change D (0, A.e.1 (x j)) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (x j) w) = mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (x j) w
          rw [h1]
          exact congrArg (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (x j)) h0
        rw [hvid]
    choose u hu_norm hu0 hu_id using hvec
    have hM_fc : FirstCountableTopology M :=
      (A.e.2.1.continuous.isClosedEmbedding A.e.2.2.1).isInducing.firstCountableTopology
    obtain ⟨x₀, _, φ, hφ, hx_lim⟩ := isCompact_univ.isSeqCompact (fun j => mem_univ (x j))
    obtain ⟨u₀, hu₀_mem, ψ, hψ, hu_lim⟩ :=
      (isCompact_sphere (0 : Eu A.N) 1).isSeqCompact (fun j => by
        rw [Metric.mem_sphere, dist_zero_right]; exact hu_norm (φ j))
    have ht_lim : Tendsto (fun j => t (φ (ψ j))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => (ht (φ (ψ j))))
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop)
    have hx_lim' : Tendsto (fun j => x (φ (ψ j))) atTop (𝓝 x₀) := hx_lim.comp hψ.tendsto_atTop
    have hD_cont_at : ContinuousAt D (0, A.e.1 x₀) :=
      hD_cd.continuousOn.continuousAt ((isOpen_univ.prod A.isOpen).mem_nhds
        ⟨trivial, A.subset_O (A.range_subset ⟨x₀, rfl⟩)⟩)
    have hD_op_lim : Tendsto (fun j => D (t (φ (ψ j)), A.e.1 (x (φ (ψ j))))) atTop (𝓝 (D (0, A.e.1 x₀))) :=
      hD_cont_at.tendsto.comp (ht_lim.prodMk_nhds ((A.e.2.1.continuous.tendsto x₀).comp hx_lim'))
    have hD_lim : Tendsto (fun j => D (t (φ (ψ j)), A.e.1 (x (φ (ψ j)))) (u (φ (ψ j))))
        atTop (𝓝 (D (0, A.e.1 x₀) u₀)) :=
      tendsto_clm_apply_helper hD_op_lim hu_lim
    have hD0_op_lim : Tendsto (fun j => D (0, A.e.1 (x (φ (ψ j))))) atTop (𝓝 (D (0, A.e.1 x₀))) :=
      hD_cont_at.tendsto.comp (tendsto_const_nhds.prodMk_nhds ((A.e.2.1.continuous.tendsto x₀).comp hx_lim'))
    have hD0_lim : Tendsto (fun j => D (0, A.e.1 (x (φ (ψ j)))) (u (φ (ψ j))))
        atTop (𝓝 (D (0, A.e.1 x₀) u₀)) :=
      tendsto_clm_apply_helper hD0_op_lim hu_lim
    have h1 : D (0, A.e.1 x₀) u₀ = 0 :=
      tendsto_nhds_unique hD_lim (by simp_rw [hu0]; exact tendsto_const_nhds)
    have h2 : D (0, A.e.1 x₀) u₀ = u₀ :=
      tendsto_nhds_unique hD0_lim (by simp_rw [hu_id]; exact hu_lim)
    rw [h1] at h2
    rw [Metric.mem_sphere, dist_zero_right, ← h2, norm_zero] at hu₀_mem
    exact zero_ne_one hu₀_mem
  obtain ⟨t₁, ht₁, hinj_d⟩ := hsmall_inj_deriv
  -- Step 2: Global injectivity of `x ↦ Φ (t, x)` for small `|t| ≤ t₂ ≤ t₁` by compactness of `M × M`!
  have hsmall_inj : ∃ t₂ > 0, t₂ ≤ t₁ ∧ ∀ t : ℝ, |t| ≤ t₂ → Function.Injective (fun x => Φ (t, x)) := by
    by_contra hno
    push Not at hno
    have hseq : ∀ j : ℕ, ∃ (t : ℝ) (x y : M), |t| ≤ min t₁ (1 / ((j : ℝ) + 1)) ∧
        x ≠ y ∧ Φ (t, x) = Φ (t, y) := fun j => by
      obtain ⟨t, ht, hni⟩ := hno (min t₁ (1 / ((j : ℝ) + 1))) (lt_min ht₁ (by positivity)) (min_le_left _ _)
      unfold Function.Injective at hni
      push Not at hni
      obtain ⟨x, y, hEq, hne⟩ := hni
      exact ⟨t, x, y, ht, hne, hEq⟩
    choose t x y ht hne hEq using hseq
    have hM_fc : FirstCountableTopology M :=
      (A.e.2.1.continuous.isClosedEmbedding A.e.2.2.1).isInducing.firstCountableTopology
    obtain ⟨p₀, _, φ, hφ, hp_lim⟩ :=
      (isCompact_univ : IsCompact (univ : Set (M × M))).isSeqCompact (fun j => mem_univ (x j, y j))
    have ht_lim : Tendsto (fun j => t (φ j)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => (ht (φ j)).trans (min_le_right _ _))
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    have hx_lim : Tendsto (fun j => x (φ j)) atTop (𝓝 p₀.1) := (continuous_fst.tendsto p₀).comp hp_lim
    have hy_lim : Tendsto (fun j => y (φ j)) atTop (𝓝 p₀.2) := (continuous_snd.tendsto p₀).comp hp_lim
    -- First `p₀.1 = p₀.2` by continuity of `Φ` at `(0, p₀.1)` and `(0, p₀.2)`:
    have hp_eq : p₀.1 = p₀.2 := by
      have h1 : Tendsto (fun j => Φ (t (φ j), x (φ j))) atTop (𝓝 (Φ (0, p₀.1))) :=
        (hΦ.continuous.tendsto (0, p₀.1)).comp (ht_lim.prodMk_nhds hx_lim)
      have h2 : Tendsto (fun j => Φ (t (φ j), y (φ j))) atTop (𝓝 (Φ (0, p₀.2))) :=
        (hΦ.continuous.tendsto (0, p₀.2)).comp (ht_lim.prodMk_nhds hy_lim)
      have hEq_lim : Φ (0, p₀.1) = Φ (0, p₀.2) :=
        tendsto_nhds_unique h1 (by simp_rw [hEq]; exact h2)
      simpa [hΦ0] using hEq_lim
    -- Mean value theorem on `A.e.1 ∘ Φ_t` near `z₀ = A.e.1 p₀.1`:
    let z₀ := A.e.1 p₀.1
    have hz₀O : z₀ ∈ A.O := A.subset_O (A.range_subset ⟨p₀.1, rfl⟩)
    obtain ⟨r, hr, hballO⟩ := Metric.isOpen_iff.1 A.isOpen z₀ hz₀O
    -- Use `Ψ(t, e(x)) = Ψ(t, e(y))` and `e(x) ≠ e(y)`!
    -- Since `Ψ(t, e(x)) - Ψ(t, e(y)) = ∫_0^1 D(t, (1-s) e(y) + s e(x)) (e(x) - e(y)) ds = 0`,
    -- dividing by `‖e(x) - e(y)‖` and passing to a unit subsequence `v_k → v₀ ∈ T_{z₀} M` gives `D(0, z₀) v₀ = 0`,
    -- while `e(x_k) - e(y_k) = d(e ∘ ρ)(z₀)(e(x_k) - e(y_k)) + o(‖e(x_k) - e(y_k)‖)` gives `D(0, z₀) v₀ = v₀`!
    have hzx_lim : Tendsto (fun j => A.e.1 (x (φ j))) atTop (𝓝 z₀) :=
      (A.e.2.1.continuous.tendsto p₀.1).comp hx_lim
    have hzy_lim : Tendsto (fun j => A.e.1 (y (φ j))) atTop (𝓝 z₀) := by
      rw [← hp_eq] at hy_lim; exact (A.e.2.1.continuous.tendsto p₀.1).comp hy_lim
    let dir : ℕ → Eu A.N := fun j =>
      ‖A.e.1 (x (φ j)) - A.e.1 (y (φ j))‖⁻¹ • (A.e.1 (x (φ j)) - A.e.1 (y (φ j)))
    have hdir_ne : ∀ j, A.e.1 (x (φ j)) - A.e.1 (y (φ j)) ≠ 0 := fun j h0 =>
      hne (φ j) (A.e.2.2.1 (sub_eq_zero.1 h0))
    have hdir_norm : ∀ j, ‖dir j‖ = 1 := fun j => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hdir_ne j))]
    obtain ⟨v₀, hv₀_mem, ψ, hψ, hv_lim⟩ :=
      (isCompact_sphere (0 : Eu A.N) 1).isSeqCompact (fun j => by
        rw [Metric.mem_sphere, dist_zero_right]; exact hdir_norm j)
    -- `D (0, z₀) v₀ = 0` (from `Ψ(t, e(x)) = Ψ(t, e(y))`) AND `D (0, z₀) v₀ = v₀` (from `Ψ(0, e(x)) = e(x)`):
    have hD_diff_zero : ∀ (f : ℝ × Eu A.N → Eu A.N), ContDiffOn ℝ ∞ f (univ ×ˢ A.O) →
        ∀ (a : ℕ → ℝ) (z₁ z₂ : ℕ → Eu A.N),
        Tendsto a atTop (𝓝 0) → Tendsto z₁ atTop (𝓝 z₀) → Tendsto z₂ atTop (𝓝 z₀) →
        (∀ k, z₁ k ≠ z₂ k) →
        Tendsto (fun k => ‖z₁ k - z₂ k‖⁻¹ • (z₁ k - z₂ k)) atTop (𝓝 v₀) →
        Tendsto (fun k => ‖z₁ k - z₂ k‖⁻¹ • (f (a k, z₁ k) - f (a k, z₂ k))) atTop
          (𝓝 ((fderiv ℝ f (0, z₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Eu A.N)) v₀)) := by
      intro f hf a z₁ z₂ ha hz₁ hz₂ hne' hdir'
      let Df : ℝ × Eu A.N → (Eu A.N →L[ℝ] Eu A.N) :=
        fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ (Eu A.N))
      have hDf_cont : ContinuousAt Df (0, z₀) := by
        have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) (univ ×ˢ A.O) :=
          (hf.fderivWithin (isOpen_univ.prod A.isOpen).uniqueDiffOn (by simp)).congr
            fun p hp => (fderivWithin_of_isOpen (isOpen_univ.prod A.isOpen) hp).symm
        exact (hfd.clm_comp contDiffOn_const).continuousOn.continuousAt
          ((isOpen_univ.prod A.isOpen).mem_nhds ⟨trivial, hz₀O⟩)
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hDf_ball⟩ := Metric.continuousAt_iff.1 hDf_cont (ε / 2) (half_pos hε)
      have hev : ∀ᶠ k in atTop, |a k| < min δ₁ r ∧ dist (z₁ k) z₀ < min δ₁ r ∧
          dist (z₂ k) z₀ < min δ₁ r ∧ ‖Df (0, z₀) (‖z₁ k - z₂ k‖⁻¹ • (z₁ k - z₂ k)) - Df (0, z₀) v₀‖ < ε / 2 := by
        have h1 : ∀ᶠ k in atTop, |a k| < min δ₁ r := by
          filter_upwards [ha.eventually (Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₁ hr))] with k hk
          simpa [Metric.mem_ball, Real.dist_eq] using hk
        have h2 : ∀ᶠ k in atTop, dist (z₁ k) z₀ < min δ₁ r :=
          hz₁.eventually (Metric.ball_mem_nhds z₀ (lt_min hδ₁ hr))
        have h3 : ∀ᶠ k in atTop, dist (z₂ k) z₀ < min δ₁ r :=
          hz₂.eventually (Metric.ball_mem_nhds z₀ (lt_min hδ₁ hr))
        have h4 : ∀ᶠ k in atTop, ‖Df (0, z₀) (‖z₁ k - z₂ k‖⁻¹ • (z₁ k - z₂ k)) - Df (0, z₀) v₀‖ < ε / 2 := by
          have hc := ((Df (0, z₀)).continuous.tendsto v₀).comp hdir'
          filter_upwards [hc.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with k hk
          simpa [Metric.mem_ball, dist_eq_norm] using hk
        exact h1.and (h2.and (h3.and h4))
      filter_upwards [hev] with k ⟨ha_k, hz₁_k, hz₂_k, hv_k⟩
      -- Apply MVT to `g(z) = f(a k, z) - Df(0, z₀) z` on `convex_ball z₀ (min δ₁ r)`:
      have hconv : Convex ℝ (Metric.ball z₀ (min δ₁ r)) := convex_ball z₀ (min δ₁ r)
      have hderiv_g : ∀ z ∈ Metric.ball z₀ (min δ₁ r),
          HasFDerivAt (fun w => f (a k, w) - Df (0, z₀) w) (Df (a k, z) - Df (0, z₀)) z := fun z hz => by
        have hzO : (a k, z) ∈ univ ×ˢ A.O := ⟨trivial, hballO (Metric.ball_subset_ball (min_le_right _ _) hz)⟩
        have hdiff_f : DifferentiableAt ℝ f (a k, z) :=
          (hf.contDiffAt ((isOpen_univ.prod A.isOpen).mem_nhds hzO)).differentiableAt (by simp)
        have hinr : HasFDerivAt (fun w : Eu A.N => (a k, w)) (ContinuousLinearMap.inr ℝ ℝ (Eu A.N)) z :=
          (hasFDerivAt_const (a k) z).prodMk (hasFDerivAt_id z)
        exact (hdiff_f.hasFDerivAt.comp z hinr).sub (Df (0, z₀)).hasFDerivAt
      have hnorm_g : ∀ z ∈ Metric.ball z₀ (min δ₁ r), ‖Df (a k, z) - Df (0, z₀)‖ ≤ ε / 2 := fun z hz => by
        rw [← dist_eq_norm]
        refine (hDf_ball (x := (a k, z)) ?_).le
        rw [Prod.dist_eq]
        exact max_lt (by simpa [Real.dist_eq] using lt_of_lt_of_le ha_k (min_le_left _ _))
          (lt_of_lt_of_le hz (min_le_left _ _))
      have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => (hderiv_g z hz).hasFDerivWithinAt) hnorm_g hz₂_k hz₁_k
      have hnn : 0 < ‖z₁ k - z₂ k‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne' k))
      have h1 : ‖‖z₁ k - z₂ k‖⁻¹ • (f (a k, z₁ k) - f (a k, z₂ k)) -
          Df (0, z₀) (‖z₁ k - z₂ k‖⁻¹ • (z₁ k - z₂ k))‖ ≤ ε / 2 := by
        have heq_sub : ‖z₁ k - z₂ k‖⁻¹ • (f (a k, z₁ k) - f (a k, z₂ k)) -
            Df (0, z₀) (‖z₁ k - z₂ k‖⁻¹ • (z₁ k - z₂ k)) =
            ‖z₁ k - z₂ k‖⁻¹ • ((f (a k, z₁ k) - Df (0, z₀) (z₁ k)) -
              (f (a k, z₂ k) - Df (0, z₀) (z₂ k))) := by
          rw [map_smul, map_sub, ← smul_sub]; congr 1; abel
        rw [heq_sub, norm_smul, norm_inv, norm_norm]
        calc ‖z₁ k - z₂ k‖⁻¹ * ‖(f (a k, z₁ k) - Df (0, z₀) (z₁ k)) - (f (a k, z₂ k) - Df (0, z₀) (z₂ k))‖
            ≤ ‖z₁ k - z₂ k‖⁻¹ * (ε / 2 * ‖z₁ k - z₂ k‖) :=
              mul_le_mul_of_nonneg_left hmvt (inv_nonneg.2 hnn.le)
          _ = ε / 2 := by field_simp [hnn.ne']
      rw [dist_eq_norm]
      calc ‖‖z₁ k - z₂ k‖⁻¹ • (f (a k, z₁ k) - f (a k, z₂ k)) - Df (0, z₀) v₀‖
          ≤ ‖‖z₁ k - z₂ k‖⁻¹ • (f (a k, z₁ k) - f (a k, z₂ k)) -
              Df (0, z₀) (‖z₁ k - z₂ k‖⁻¹ • (z₁ k - z₂ k))‖ +
            ‖Df (0, z₀) (‖z₁ k - z₂ k‖⁻¹ • (z₁ k - z₂ k)) - Df (0, z₀) v₀‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 hv_k
        _ = ε := add_halves ε
    have hlim_t := hD_diff_zero Ψ hΨ_cd (fun k => t (φ (ψ k))) (fun k => A.e.1 (x (φ (ψ k))))
      (fun k => A.e.1 (y (φ (ψ k)))) (ht_lim.comp hψ.tendsto_atTop) (hzx_lim.comp hψ.tendsto_atTop)
      (hzy_lim.comp hψ.tendsto_atTop) (fun k h => hne (φ (ψ k)) (A.e.2.2.1 h)) hv_lim
    have hlim_0 := hD_diff_zero Ψ hΨ_cd (fun _ => 0) (fun k => A.e.1 (x (φ (ψ k))))
      (fun k => A.e.1 (y (φ (ψ k)))) tendsto_const_nhds (hzx_lim.comp hψ.tendsto_atTop)
      (hzy_lim.comp hψ.tendsto_atTop) (fun k h => hne (φ (ψ k)) (A.e.2.2.1 h)) hv_lim
    have hzero_k : ∀ k, ‖A.e.1 (x (φ (ψ k))) - A.e.1 (y (φ (ψ k)))‖⁻¹ •
        (Ψ (t (φ (ψ k)), A.e.1 (x (φ (ψ k)))) - Ψ (t (φ (ψ k)), A.e.1 (y (φ (ψ k))))) = 0 := fun k => by
      simp [Ψ, A.retract, hEq (φ (ψ k))]
    have hid_k : ∀ k, ‖A.e.1 (x (φ (ψ k))) - A.e.1 (y (φ (ψ k)))‖⁻¹ •
        (Ψ (0, A.e.1 (x (φ (ψ k)))) - Ψ (0, A.e.1 (y (φ (ψ k))))) = dir (ψ k) := fun k => by
      simp [Ψ, A.retract, hΦ0, dir]
    have h1 : D (0, z₀) v₀ = 0 :=
      tendsto_nhds_unique hlim_t (by simp_rw [hzero_k]; exact tendsto_const_nhds)
    have h2 : D (0, z₀) v₀ = v₀ :=
      tendsto_nhds_unique hlim_0 (by simp_rw [hid_k]; exact hv_lim)
    rw [h1] at h2
    rw [Metric.mem_sphere, dist_zero_right, ← h2, norm_zero] at hv₀_mem
    exact zero_ne_one hv₀_mem
  obtain ⟨t₂, ht₂, ht₂_le, hinj⟩ := hsmall_inj
  -- Step 3: For every `|t| ≤ t₂`, `Φ_t` is an injective immersion on closed connected `M`, hence open
  -- (by inverse function theorem in charts), closed (compact `M`), and nonempty -> surjective!
  refine ⟨t₂, ht₂, fun t ht => ?_⟩
  have hderiv_inj := hinj_d t (ht.trans ht₂_le)
  have hmap_inj := hinj t ht
  have hΦt_smooth : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun y => Φ (t, y)) :=
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hsurj : Function.Surjective (fun y => Φ (t, y)) := by
    have hclosed : IsClosed (range (fun y => Φ (t, y))) := by
      rw [← image_univ]
      exact (isCompact_univ.image hΦt_smooth.continuous).isClosed
    have hopen : IsOpen (range (fun y => Φ (t, y))) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, rfl⟩
      -- Inverse function theorem in charts around `x` and `Φ (t, x)`:
      let c₁ := extChartAt (𝓡 n) x
      let c₂ := extChartAt (𝓡 n) (Φ (t, x))
      let f_loc : Eu n → Eu n := writtenInExtChartAt (𝓡 n) (𝓡 n) x (fun y => Φ (t, y))
      have hcd_loc : ContDiffAt ℝ ∞ f_loc (c₁ x) := by
        have h1 := ((contMDiffAt_iff (I := 𝓡 n) (I' := 𝓡 n)).1 (hΦt_smooth.contMDiffAt (x := x))).2
        have hr : range (𝓡 n) = univ := Set.range_id
        rw [hr] at h1
        exact contDiffWithinAt_univ.1 h1
      have hfd_inj : Function.Injective (fderiv ℝ f_loc (c₁ x)) := by
        have hmd := hΦt_smooth.mdifferentiableAt (x := x) (by simp)
        have hmf : mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) x =
            (tangentSpaceCastModel (𝓡 n) (Φ (t, x))).symm.toContinuousLinearMap.comp
              ((fderiv ℝ f_loc (c₁ x)).comp (tangentSpaceCastModel (𝓡 n) x).toContinuousLinearMap) := by
          rw [mfderiv, ite_eq_left hmd]
          have hr : range (𝓡 n) = univ := Set.range_id
          rw [hr, fderivWithin_univ]
        intro u v huv
        have h1 : mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) x ((tangentSpaceCastModel (𝓡 n) x).symm u) =
            mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) x ((tangentSpaceCastModel (𝓡 n) x).symm v) := by
          rw [hmf]; simp [huv]
        exact (tangentSpaceCastModel (𝓡 n) x).symm.injective (hderiv_inj x h1)
      have hfd_bij : Function.Bijective (fderiv ℝ f_loc (c₁ x)) :=
        ⟨hfd_inj, LinearMap.injective_iff_surjective.1 hfd_inj⟩
      let e_df : Eu n ≃L[ℝ] Eu n :=
        (LinearEquiv.ofBijective (fderiv ℝ f_loc (c₁ x)).toLinearMap hfd_bij).toContinuousLinearEquiv
      have hhas : HasStrictFDerivAt f_loc (e_df : Eu n →L[ℝ] Eu n) (c₁ x) := by
        have h1 := hcd_loc.hasStrictFDerivAt (by simp)
        have hEq_df : (e_df : Eu n →L[ℝ] Eu n) = fderiv ℝ f_loc (c₁ x) := by ext v; rfl
        rwa [hEq_df]
      let lf := hhas.toOpenPartialHomeomorph f_loc
      have hsrc : c₁ x ∈ lf.source := hhas.mem_toOpenPartialHomeomorph_source
      -- Choose an open neighborhood `W` of `x` in `M` with `W ⊆ c₁.source`, `Φ_t '' W ⊆ c₂.source`,
      -- and `c₁ '' W ⊆ lf.source`.
      let W : Set M := c₁.source ∩ (fun y => Φ (t, y)) ⁻¹' c₂.source ∩ c₁ ⁻¹' lf.source
      have hxW : x ∈ W :=
        ⟨⟨mem_extChartAt_source x, mem_extChartAt_source (Φ (t, x))⟩, hsrc⟩
      have hW_open : IsOpen W := by
        have h1 : IsOpen (c₁.source ∩ (fun y => Φ (t, y)) ⁻¹' c₂.source) :=
          (isOpen_extChartAt_source x).inter ((isOpen_extChartAt_source (Φ (t, x))).preimage hΦt_smooth.continuous)
        have h2 : IsOpen (c₁.source ∩ c₁ ⁻¹' lf.source) :=
          (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) lf.open_source
        have hEq : W = (c₁.source ∩ (fun y => Φ (t, y)) ⁻¹' c₂.source) ∩ (c₁.source ∩ c₁ ⁻¹' lf.source) := by
          ext y; simp [W]; tauto
        rw [hEq]; exact h1.inter h2
      have hc₁W_open : IsOpen (c₁ '' W) := by
        have hsub : W ⊆ c₁.source := fun y hy => hy.1.1
        have hEq : c₁ '' W = c₁.target ∩ c₁.symm ⁻¹' W := by
          ext z
          constructor
          · rintro ⟨y, hyW, rfl⟩
            exact ⟨c₁.map_source (hsub hyW), mem_preimage.2 (by rwa [c₁.left_inv (hsub hyW)])⟩
          · rintro ⟨hz, hsym⟩
            exact ⟨c₁.symm z, hsym, c₁.right_inv hz⟩
        rw [hEq]
        exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hW_open
      have hlf_img_open : IsOpen (f_loc '' (c₁ '' W)) := by
        have hsub_lf : c₁ '' W ⊆ lf.source := by rintro _ ⟨y, hyW, rfl⟩; exact hyW.2
        have hEq_lf : f_loc '' (c₁ '' W) = lf '' (c₁ '' W) := rfl
        rw [hEq_lf]
        have hEq2 : lf '' (c₁ '' W) = lf.target ∩ lf.symm ⁻¹' (c₁ '' W) := by
          ext z
          constructor
          · rintro ⟨u, hu, rfl⟩
            exact ⟨lf.map_source (hsub_lf hu), mem_preimage.2 (by rwa [lf.left_inv (hsub_lf hu)])⟩
          · rintro ⟨hz, hsym⟩
            exact ⟨lf.symm z, hsym, lf.right_inv hz⟩
        rw [hEq2]
        exact lf.continuousOn_invFun.isOpen_inter_preimage lf.open_target hc₁W_open
      have hΦW_eq : (fun y => Φ (t, y)) '' W = c₂.source ∩ c₂ ⁻¹' (f_loc '' (c₁ '' W)) := by
        ext p
        constructor
        · rintro ⟨y, hyW, rfl⟩
          refine ⟨hyW.1.2, ⟨c₁ y, ⟨y, hyW, rfl⟩, ?_⟩⟩
          simp only [f_loc, writtenInExtChartAt, Function.comp_apply, c₁, c₂,
            (extChartAt (𝓡 n) x).left_inv hyW.1.1]
        · rintro ⟨hp₂, ⟨_, ⟨y, hyW, rfl⟩, hfloc⟩⟩
          have hfloc' : c₂ (Φ (t, y)) = c₂ p := by
            simpa only [f_loc, writtenInExtChartAt, Function.comp_apply, c₁, c₂,
              (extChartAt (𝓡 n) x).left_inv hyW.1.1] using hfloc
          have hp_eq : Φ (t, y) = p := c₂.injOn hyW.1.2 hp₂ hfloc'
          exact ⟨y, hyW, hp_eq⟩
      have hΦW_open : IsOpen ((fun y => Φ (t, y)) '' W) := by
        rw [hΦW_eq]
        exact (continuousOn_extChartAt (Φ (t, x))).isOpen_inter_preimage
          (isOpen_extChartAt_source (Φ (t, x))) hlf_img_open
      exact Filter.mem_of_superset (hΦW_open.mem_nhds ⟨x, hxW, rfl⟩) (image_subset_range _ _)
    have hne : (range (fun y => Φ (t, y))).Nonempty := ⟨Φ (t, Classical.arbitrary M), ⟨_, rfl⟩⟩
    have huniv : range (fun y => Φ (t, y)) = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
    intro y
    have hy : y ∈ range (fun y => Φ (t, y)) := by rw [huniv]; exact mem_univ y
    exact hy
  exact ⟨⟨hmap_inj, hsurj⟩, hderiv_inj⟩

/-! ### Part 2: Portmanteau theorem for `VarifoldTendsto` -/

/-- `Plane.pt : Plane n M → M` is continuous. -/
theorem continuous_plane_pt : Continuous (Plane.pt : Plane n M → M) := by
  let A := canonicalAmbient M
  have h1 : Continuous (fun P : Plane n M => A.e.1 P.pt) :=
    continuous_fst.comp (continuous_planeEmbed A)
  have h3 : Continuous (fun P : Plane n M => A.ρ (A.e.1 P.pt)) :=
    A.smooth.continuousOn.comp_continuous h1 fun P => A.subset_O (A.range_subset ⟨P.pt, rfl⟩)
  simpa [A.retract] using h3

/-- For any open set `U ⊆ M`, `(varifoldWeight V).real U = V.real (Plane.pt ⁻¹' U)`. -/
theorem varifoldWeight_real_eq (V : Measure (Plane n M)) {B : Set M}
    (hB : MeasurableSet[borel M] B) :
    (varifoldWeight V).real B = V.real (Plane.pt ⁻¹' B) := by
  rw [measureReal_def, measureReal_def, varifoldWeight,
    Measure.map_apply continuous_plane_pt.measurable hB]

/-- **Portmanteau (open sets):** if `VarifoldTendsto V W` with `V_j univ ≠ ⊤` and `W univ ≠ ⊤`,
then for every open set `U ⊆ M`, `(varifoldWeight W).real U ≤ liminf_j (varifoldWeight (V j)).real U`. -/
theorem liminf_varifoldWeight_isOpen {V : ℕ → Measure (Plane n M)} {W : Measure (Plane n M)}
    (hlim : VarifoldTendsto V W) (hV_fin : ∀ j, (V j) univ ≠ ⊤) (hW_fin : W univ ≠ ⊤)
    {U : Set M} (hU : IsOpen U) :
    (varifoldWeight W).real U ≤ liminf (fun j => (varifoldWeight (V j)).real U) atTop := by
  have : IsFiniteMeasure W := ⟨hW_fin.lt_top⟩
  have : ∀ j, IsFiniteMeasure (V j) := fun j => ⟨(hV_fin j).lt_top⟩
  have : IsFiniteMeasure (varifoldWeight W) :=
    ⟨by rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ,
      preimage_univ]; exact hW_fin.lt_top⟩
  have htot : Tendsto (fun j => (V j).real univ) atTop (𝓝 (W.real univ)) := by
    have h1 := hlim (BoundedContinuousFunction.const (Plane n M) (1 : ℝ))
    simpa [measureReal_def] using h1
  obtain ⟨B, hB⟩ := htot.bddAbove_range
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (fun j => (varifoldWeight (V j)).real U) := by
    refine ⟨max B 0, eventually_map.2 (Eventually.of_forall fun j => ?_)⟩
    have : IsFiniteMeasure (varifoldWeight (V j)) :=
      ⟨by rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ,
        preimage_univ]; exact (hV_fin j).lt_top⟩
    have h1 : (varifoldWeight (V j)).real U ≤ (V j).real univ := by
      have h2 := measureReal_mono (μ := varifoldWeight (V j)) (subset_univ U)
      rwa [varifoldWeight_real_eq (V j) MeasurableSet.univ, preimage_univ] at h2
    exact h1.trans ((hB ⟨j, rfl⟩).trans (le_max_left _ _))
  -- For any continuous `φ : C(M, ℝ)` with `0 ≤ φ ≤ 1` and `φ = 0` outside `U`,
  -- `∫ φ d‖W‖ ≤ liminf_j ‖V_j‖(U)`.
  have hle_of_test : ∀ φ : C(M, ℝ), (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) → (∀ x, x ∉ U → φ x = 0) →
      ∫ x, φ x ∂(varifoldWeight W) ≤ liminf (fun j => (varifoldWeight (V j)).real U) atTop := by
    intro φ hφ0 hφ1 hφU
    let ψ : BoundedContinuousFunction (Plane n M) ℝ :=
      BoundedContinuousFunction.mkOfCompact (φ.comp ⟨Plane.pt, continuous_plane_pt⟩)
    have hlim_ψ := hlim ψ
    have hInt_W : ∫ P, ψ P ∂W = ∫ x, φ x ∂(varifoldWeight W) :=
      (integral_map continuous_plane_pt.aemeasurable φ.continuous.aestronglyMeasurable).symm
    have hInt_V : ∀ j, ∫ P, ψ P ∂(V j) = ∫ x, φ x ∂(varifoldWeight (V j)) := fun j =>
      (integral_map continuous_plane_pt.aemeasurable φ.continuous.aestronglyMeasurable).symm
    have hV_le : ∀ j, ∫ x, φ x ∂(varifoldWeight (V j)) ≤ (varifoldWeight (V j)).real U := fun j => by
      have : IsFiniteMeasure (varifoldWeight (V j)) :=
        ⟨by rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ,
          preimage_univ]; exact (hV_fin j).lt_top⟩
      have h1 : ∀ x, φ x ≤ U.indicator (fun _ => (1 : ℝ)) x := fun x => by
        by_cases hx : x ∈ U
        · simp [Set.indicator_of_mem hx, hφ1 x]
        · simp [Set.indicator_of_notMem hx, hφU x hx]
      have hint1 : Integrable (fun x => φ x) (varifoldWeight (V j)) :=
        φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (U.indicator fun _ => (1 : ℝ)) (varifoldWeight (V j)) :=
        (integrable_const (1 : ℝ)).indicator hU.measurableSet
      calc ∫ x, φ x ∂(varifoldWeight (V j))
          ≤ ∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂(varifoldWeight (V j)) :=
            integral_mono hint1 hint2 h1
        _ = (varifoldWeight (V j)).real U := by
            rw [integral_indicator hU.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    have hlim' : Tendsto (fun j => ∫ x, φ x ∂(varifoldWeight (V j))) atTop
        (𝓝 (∫ x, φ x ∂(varifoldWeight W))) := by
      simpa only [hInt_W, hInt_V] using hlim_ψ
    rw [← hlim'.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hV_le) hlim'.isBoundedUnder_ge hbdd_above.isCoboundedUnder_ge
  by_cases hUc : Uᶜ = ∅
  · have hUuniv : U = univ := compl_empty_iff.1 hUc
    subst hUuniv
    have h1 := hle_of_test (ContinuousMap.const M 1) (fun _ => zero_le_one) (fun _ => le_rfl)
      (fun x hx => (hx (mem_univ x)).elim)
    simpa [measureReal_def] using h1
  · let A := canonicalAmbient M
    have hUc_ne : (A.e.1 '' Uᶜ).Nonempty := (Set.nonempty_iff_ne_empty.2 hUc).image A.e.1
    have hUc_closed : IsClosed (A.e.1 '' Uᶜ) :=
      (hU.isClosed_compl.isCompact.image A.e.2.1.continuous).isClosed
    let φ_seq : ℕ → C(M, ℝ) := fun k =>
      ⟨fun x => min 1 (((k : ℝ) + 1) * Metric.infDist (A.e.1 x) (A.e.1 '' Uᶜ)),
        continuous_const.min (continuous_const.mul
          (Metric.continuous_infDist_pt (A.e.1 '' Uᶜ) |>.comp A.e.2.1.continuous))⟩
    have hφ_lim : ∀ x : M, Tendsto (fun k => φ_seq k x) atTop (𝓝 (U.indicator (fun _ => (1 : ℝ)) x)) := by
      intro x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        have hnot : A.e.1 x ∉ A.e.1 '' Uᶜ := by
          rintro ⟨y, hy, hEq⟩; exact hy (A.e.2.2.1 hEq ▸ hx)
        have hpos : 0 < Metric.infDist (A.e.1 x) (A.e.1 '' Uᶜ) :=
          (hUc_closed.notMem_iff_infDist_pos hUc_ne).1 hnot
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (Metric.infDist (A.e.1 x) (A.e.1 '' Uᶜ))⁻¹) ?_
        intro k hk
        have hge : 1 ≤ ((k : ℝ) + 1) * Metric.infDist (A.e.1 x) (A.e.1 '' Uᶜ) := by
          have h1 : (Metric.infDist (A.e.1 x) (A.e.1 '' Uᶜ))⁻¹ ≤ k := Nat.le_of_ceil_le hk
          have h2 : (Metric.infDist (A.e.1 x) (A.e.1 '' Uᶜ))⁻¹ ≤ (k : ℝ) + 1 := by linarith
          calc (1 : ℝ) = (Metric.infDist (A.e.1 x) (A.e.1 '' Uᶜ))⁻¹ * Metric.infDist (A.e.1 x) (A.e.1 '' Uᶜ) :=
                (inv_mul_cancel₀ hpos.ne').symm
            _ ≤ ((k : ℝ) + 1) * Metric.infDist (A.e.1 x) (A.e.1 '' Uᶜ) :=
                mul_le_mul_of_nonneg_right h2 hpos.le
        exact min_eq_left hge
      · rw [Set.indicator_of_notMem hx]
        have h0 : Metric.infDist (A.e.1 x) (A.e.1 '' Uᶜ) = 0 :=
          Metric.infDist_zero_of_mem ⟨x, hx, rfl⟩
        have hEq : (fun k => φ_seq k x) = fun _ => 0 := funext fun k => by
          simp [φ_seq, h0]
        rw [hEq]; exact tendsto_const_nhds
    have hdom : Tendsto (fun k => ∫ x, φ_seq k x ∂(varifoldWeight W)) atTop
        (𝓝 (∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂(varifoldWeight W))) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun k => (φ_seq k).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun k => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; dsimp only [φ_seq, ContinuousMap.coe_mk]
          rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg))]
          exact min_le_left _ _)
        (Eventually.of_forall hφ_lim)
    have hW_eq : ∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂(varifoldWeight W) = (varifoldWeight W).real U := by
      rw [integral_indicator hU.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    rw [hW_eq] at hdom
    refine le_of_tendsto hdom (Eventually.of_forall fun k => hle_of_test (φ_seq k)
      (fun x => le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg))
      (fun x => min_le_left _ _)
      (fun x hx => by
        have h0 : Metric.infDist (A.e.1 x) (A.e.1 '' Uᶜ) = 0 :=
          Metric.infDist_zero_of_mem ⟨x, hx, rfl⟩
        dsimp only [φ_seq, ContinuousMap.coe_mk]
        rw [h0, mul_zero, min_eq_right zero_le_one]))

/-- **Portmanteau (closed sets):** if `VarifoldTendsto V W` with `V_j univ ≠ ⊤` and `W univ ≠ ⊤`,
then for every closed set `F ⊆ M`, `limsup_j (varifoldWeight (V j)).real F ≤ (varifoldWeight W).real F`. -/
theorem limsup_varifoldWeight_isClosed {V : ℕ → Measure (Plane n M)} {W : Measure (Plane n M)}
    (hlim : VarifoldTendsto V W) (hV_fin : ∀ j, (V j) univ ≠ ⊤) (hW_fin : W univ ≠ ⊤)
    {F : Set M} (hF : IsClosed F) :
    limsup (fun j => (varifoldWeight (V j)).real F) atTop ≤ (varifoldWeight W).real F := by
  have htot : Tendsto (fun j => (V j).real univ) atTop (𝓝 (W.real univ)) := by
    have h1 := hlim (BoundedContinuousFunction.const (Plane n M) (1 : ℝ))
    simpa [measureReal_def] using h1
  have hcompl : ∀ (μ : Measure (Plane n M)), μ univ ≠ ⊤ →
      (varifoldWeight μ).real F + (varifoldWeight μ).real Fᶜ = μ.real univ := fun μ hμ => by
    have : IsFiniteMeasure (varifoldWeight μ) :=
      ⟨by rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ,
        preimage_univ]; exact hμ.lt_top⟩
    rw [← measureReal_union disjoint_compl_right hF.isOpen_compl.measurableSet, union_compl_self,
      varifoldWeight_real_eq μ MeasurableSet.univ, preimage_univ]
  have hopen := liminf_varifoldWeight_isOpen hlim hV_fin hW_fin hF.isOpen_compl
  have hle_real : ∀ j, (varifoldWeight (V j)).real F = (V j).real univ - (varifoldWeight (V j)).real Fᶜ := fun j => by
    linarith [hcompl (V j) (hV_fin j)]
  have hW_real : (varifoldWeight W).real F = W.real univ - (varifoldWeight W).real Fᶜ := by
    linarith [hcompl W hW_fin]
  have hbdd_top : IsBoundedUnder (· ≤ ·) atTop (fun j => (varifoldWeight (V j)).real Fᶜ) := by
    obtain ⟨B, hB⟩ := htot.bddAbove_range
    refine ⟨max B 0, eventually_map.2 (Eventually.of_forall fun j => ?_)⟩
    have h1 : (varifoldWeight (V j)).real Fᶜ ≤ (V j).real univ := by
      have h2 := hcompl (V j) (hV_fin j)
      have h3 : 0 ≤ (varifoldWeight (V j)).real F := ENNReal.toReal_nonneg
      linarith
    exact h1.trans ((hB ⟨j, rfl⟩).trans (le_max_left _ _))
  have hbdd_bot : IsBoundedUnder (· ≥ ·) atTop (fun j => (varifoldWeight (V j)).real Fᶜ) :=
    ⟨0, eventually_map.2 (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)⟩
  -- `limsup_j (a_j - b_j) ≤ lim a_j - liminf b_j` since `a_j → W.real univ`:
  have hsub_le : limsup (fun j => (V j).real univ - (varifoldWeight (V j)).real Fᶜ) atTop ≤
      W.real univ - liminf (fun j => (varifoldWeight (V j)).real Fᶜ) atTop := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev_a : ∀ᶠ j in atTop, (V j).real univ ≤ W.real univ + ε / 2 :=
      (htot.eventually (Iio_mem_nhds (by linarith : W.real univ < W.real univ + ε / 2))).mono fun _ h => h.le
    have hev_b : ∀ᶠ j in atTop, liminf (fun j => (varifoldWeight (V j)).real Fᶜ) atTop - ε / 2 <
        (varifoldWeight (V j)).real Fᶜ :=
      eventually_lt_of_lt_liminf (by linarith) hbdd_bot
    have hcob : IsCoboundedUnder (· ≤ ·) atTop
        (fun j => (V j).real univ - (varifoldWeight (V j)).real Fᶜ) := by
      have hge : IsBoundedUnder (· ≥ ·) atTop
          (fun j => (V j).real univ - (varifoldWeight (V j)).real Fᶜ) :=
        ⟨0, eventually_map.2 (Eventually.of_forall fun j => by
          rw [← hle_real j]; exact ENNReal.toReal_nonneg)⟩
      exact hge.isCoboundedUnder_le
    refine limsup_le_of_le hcob ?_
    filter_upwards [hev_a, hev_b] with j ha hb
    linarith
  simp_rw [hle_real]
  linarith

/-- **Portmanteau (continuity sets):** if `VarifoldTendsto V W` (`V_j univ ≠ ⊤`, `W univ ≠ ⊤`)
and `(varifoldWeight W) (frontier S) = 0`, then `(varifoldWeight (V j)).real S → (varifoldWeight W).real S`. -/
theorem tendsto_varifoldWeight_of_frontier_zero {V : ℕ → Measure (Plane n M)} {W : Measure (Plane n M)}
    (hlim : VarifoldTendsto V W) (hV_fin : ∀ j, (V j) univ ≠ ⊤) (hW_fin : W univ ≠ ⊤)
    {S : Set M} (hfront : varifoldWeight W (frontier S) = 0) :
    Tendsto (fun j => (varifoldWeight (V j)).real S) atTop (𝓝 ((varifoldWeight W).real S)) := by
  have : IsFiniteMeasure (varifoldWeight W) :=
    ⟨by rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ,
      preimage_univ]; exact hW_fin.lt_top⟩
  have htot : Tendsto (fun j => (V j).real univ) atTop (𝓝 (W.real univ)) := by
    have h1 := hlim (BoundedContinuousFunction.const (Plane n M) (1 : ℝ))
    simpa [measureReal_def] using h1
  obtain ⟨B, hB⟩ := htot.bddAbove_range
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun j => (varifoldWeight (V j)).real S) := by
    refine ⟨max B 0, eventually_map.2 (Eventually.of_forall fun j => ?_)⟩
    have : IsFiniteMeasure (varifoldWeight (V j)) :=
      ⟨by rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ,
        preimage_univ]; exact (hV_fin j).lt_top⟩
    have h1 : (varifoldWeight (V j)).real S ≤ (V j).real univ := by
      have h2 := measureReal_mono (μ := varifoldWeight (V j)) (subset_univ S)
      rwa [varifoldWeight_real_eq (V j) MeasurableSet.univ, preimage_univ] at h2
    exact h1.trans ((hB ⟨j, rfl⟩).trans (le_max_left _ _))
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun j => (varifoldWeight (V j)).real S) :=
    ⟨0, eventually_map.2 (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)⟩
  have hEq_int : (varifoldWeight W).real (interior S) = (varifoldWeight W).real S := by
    have hsub : S \ interior S ⊆ frontier S := fun x hx => ⟨subset_closure hx.1, hx.2⟩
    have hnull : varifoldWeight W (S \ interior S) = 0 := measure_mono_null hsub hfront
    have hun : interior S ∪ (S \ interior S) = S := union_sdiff_cancel interior_subset
    have h1 := measure_union_le (μ := varifoldWeight W) (interior S) (S \ interior S)
    rw [hun, hnull, add_zero] at h1
    have h2 : varifoldWeight W (interior S) = varifoldWeight W S :=
      le_antisymm (measure_mono interior_subset) h1
    rw [measureReal_def, measureReal_def, h2]
  have hEq_cl : (varifoldWeight W).real (closure S) = (varifoldWeight W).real S := by
    have hsub : closure S \ S ⊆ frontier S := fun x hx => ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩
    have hnull : varifoldWeight W (closure S \ S) = 0 := measure_mono_null hsub hfront
    have hun : S ∪ (closure S \ S) = closure S := union_sdiff_cancel subset_closure
    have h1 := measure_union_le (μ := varifoldWeight W) S (closure S \ S)
    rw [hun, hnull, add_zero] at h1
    have h2 : varifoldWeight W (closure S) = varifoldWeight W S :=
      le_antisymm h1 (measure_mono subset_closure)
    rw [measureReal_def, measureReal_def, h2]
  have hliminf : (varifoldWeight W).real S ≤ liminf (fun j => (varifoldWeight (V j)).real S) atTop := by
    rw [← hEq_int]
    refine (liminf_varifoldWeight_isOpen hlim hV_fin hW_fin isOpen_interior).trans ?_
    refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
      ⟨0, eventually_map.2 (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)⟩
      hbdd_le.isCoboundedUnder_ge
    have : IsFiniteMeasure (varifoldWeight (V j)) :=
      ⟨by rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ,
        preimage_univ]; exact (hV_fin j).lt_top⟩
    exact measureReal_mono interior_subset
  have hlimsup : limsup (fun j => (varifoldWeight (V j)).real S) atTop ≤ (varifoldWeight W).real S := by
    rw [← hEq_cl]
    refine le_trans ?_ (limsup_varifoldWeight_isClosed hlim hV_fin hW_fin isClosed_closure)
    refine limsup_le_limsup (Eventually.of_forall fun j => ?_)
      hbdd_ge.isCoboundedUnder_le
      (by
        refine ⟨max B 0, eventually_map.2 (Eventually.of_forall fun j => ?_)⟩
        have : IsFiniteMeasure (varifoldWeight (V j)) :=
          ⟨by rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ,
            preimage_univ]; exact (hV_fin j).lt_top⟩
        have h1 : (varifoldWeight (V j)).real (closure S) ≤ (V j).real univ := by
          have h2 := measureReal_mono (μ := varifoldWeight (V j)) (subset_univ (closure S))
          rwa [varifoldWeight_real_eq (V j) MeasurableSet.univ, preimage_univ] at h2
        exact h1.trans ((hB ⟨j, rfl⟩).trans (le_max_left _ _)))
    have : IsFiniteMeasure (varifoldWeight (V j)) :=
      ⟨by rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ,
        preimage_univ]; exact (hV_fin j).lt_top⟩
    exact measureReal_mono subset_closure
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup hbdd_le hbdd_ge

/-! ### Part 3: Countable family of finite measures has a.e. zero-measure geodesic spheres -/

/-- For any single finite measure `μ` on `M` and `x ∈ M`, only countably many radii `s > 0`
assign positive measure to the geodesic sphere `{y | riemDist g x y = ENNReal.ofReal s}`. -/
theorem countable_geodesicSphere_pos (g : SymTensor n M) (x : M) (μ : Measure M)
    (hμ : μ univ ≠ ⊤) :
    {s : ℝ | 0 < s ∧ 0 < μ {y : M | riemDist g x y = ENNReal.ofReal s}}.Countable := by
  have : IsFiniteMeasure μ := ⟨hμ.lt_top⟩
  have hsub : {s : ℝ | 0 < s ∧ 0 < μ {y : M | riemDist g x y = ENNReal.ofReal s}} ⊆
      ⋃ k : ℕ, {s : ℝ | 0 < s ∧ (1 : ℝ) / ((k : ℝ) + 1) ≤ (μ {y : M | riemDist g x y = ENNReal.ofReal s}).toReal} := by
    intro s ⟨hs, hpos⟩
    have hne_top : μ {y : M | riemDist g x y = ENNReal.ofReal s} ≠ ⊤ :=
      ne_top_of_le_ne_top hμ (measure_mono (subset_univ _))
    have hpos_r : 0 < (μ {y : M | riemDist g x y = ENNReal.ofReal s}).toReal :=
      ENNReal.toReal_pos hpos.ne' hne_top
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos_r
    exact mem_iUnion.2 ⟨k, hs, hk.le⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun k => Set.Finite.countable ?_)
  by_contra hinf
  have hinf' : {s : ℝ | 0 < s ∧ (1 : ℝ) / ((k : ℝ) + 1) ≤ (μ {y : M | riemDist g x y = ENNReal.ofReal s}).toReal}.Infinite := hinf
  let N : ℕ := Nat.floor (((k : ℝ) + 1) * (μ univ).toReal) + 1
  obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq N
  have hmeas : ∀ s : ℝ, MeasurableSet[borel M] {y : M | riemDist g x y = ENNReal.ofReal s} := fun s =>
    (isClosed_singleton.preimage (continuous_riemDist_left g x)).measurableSet
  have hdisj : Pairwise fun a b : F =>
      Disjoint {y : M | riemDist g x y = ENNReal.ofReal a.1}
        {y : M | riemDist g x y = ENNReal.ofReal b.1} := by
    intro a b hab
    rw [Set.disjoint_left]
    intro y hya hyb
    have hEq : ENNReal.ofReal a.1 = ENNReal.ofReal b.1 := hya.symm.trans hyb
    have ha0 : 0 ≤ a.1 := (hFsub a.2).1.le
    have hb0 : 0 ≤ b.1 := (hFsub b.2).1.le
    exact hab (Subtype.ext ((ENNReal.ofReal_eq_ofReal_iff ha0 hb0).1 hEq))
  have hsum_le : ∑ s ∈ F, (μ {y : M | riemDist g x y = ENNReal.ofReal s}).toReal ≤ (μ univ).toReal := by
    have hsum_enn : (∑ s ∈ F, μ {y : M | riemDist g x y = ENNReal.ofReal s}) ≤ μ univ := by
      have hdisj' : Set.PairwiseDisjoint (F : Set ℝ) (fun s => {y : M | riemDist g x y = ENNReal.ofReal s}) := by
        intro a ha b hb hab
        exact hdisj (show (⟨a, ha⟩ : F) ≠ ⟨b, hb⟩ from fun h => hab (congrArg Subtype.val h))
      rw [← measure_biUnion_finset hdisj' (fun s _ => hmeas s)]
      exact measure_mono (subset_univ _)
    have hto := ENNReal.toReal_mono hμ hsum_enn
    rwa [ENNReal.toReal_sum (fun s _ => ne_top_of_le_ne_top hμ (measure_mono (subset_univ _)))] at hto
  have hge : (N : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) ≤
      ∑ s ∈ F, (μ {y : M | riemDist g x y = ENNReal.ofReal s}).toReal := by
    have h1 : ∑ _s ∈ F, (1 : ℝ) / ((k : ℝ) + 1) ≤
        ∑ s ∈ F, (μ {y : M | riemDist g x y = ENNReal.ofReal s}).toReal :=
      Finset.sum_le_sum fun s hs => (hFsub hs).2
    simpa [Finset.sum_const, nsmul_eq_mul, hFcard] using h1
  have hN_gt : ((k : ℝ) + 1) * (μ univ).toReal < (N : ℝ) := by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
  have hbad : (μ univ).toReal < (N : ℝ) * ((1 : ℝ) / ((k : ℝ) + 1)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [mul_one_div, lt_div_iff₀ hk_pos]
    linarith
  linarith

/-- For any countable family of finite measures `μ : ℕ → Measure M`, any `x ∈ M`, and `0 < a < b`,
Lebesgue-a.e. `s ∈ Ioo a b` has `μ k {y | riemDist g x y = ENNReal.ofReal s} = 0` for all `k`. -/
theorem ae_geodesicSphere_zero (g : SymTensor n M) (x : M) (μ : ℕ → Measure M)
    (hμ : ∀ k, μ k univ ≠ ⊤) {a b : ℝ} (ha : 0 < a) :
    ∀ᵐ s ∂(volume.restrict (Ioo a b)),
      ∀ k : ℕ, μ k {y : M | riemDist g x y = ENNReal.ofReal s} = 0 := by
  let Bad : Set ℝ := ⋃ k : ℕ, {s : ℝ | 0 < s ∧ 0 < μ k {y : M | riemDist g x y = ENNReal.ofReal s}}
  have hBad_null : volume Bad = 0 :=
    (Set.countable_iUnion fun k => countable_geodesicSphere_pos g x (μ k) (hμ k)).measure_zero volume
  have hae_not : ∀ᵐ s ∂(volume.restrict (Ioo a b)), s ∉ Bad := by
    rw [ae_iff]
    refine measure_mono_null (t := Bad) (fun s hs => by simpa using hs) ?_
    exact Measure.restrict_le_self Bad |>.trans_eq hBad_null |>.antisymm bot_le
  filter_upwards [hae_not, ae_restrict_mem measurableSet_Ioo] with s hs_not hsI k
  by_contra hne
  apply hs_not
  exact mem_iUnion.2 ⟨k, ha.trans hsI.1, pos_iff_ne_zero.2 hne⟩

/-- The frontier of an open geodesic ball `geodesicBall g x s` is contained in the geodesic sphere
`{y | riemDist g x y = ENNReal.ofReal s}`. -/
theorem frontier_geodesicBall_subset_sphere (g : SymTensor n M) (x : M) (s : ℝ) :
    frontier (geodesicBall g x s) ⊆ {y : M | riemDist g x y = ENNReal.ofReal s} := by
  intro y hy
  have hle : riemDist g x y ≤ ENNReal.ofReal s := by
    have hcl : IsClosed {z : M | riemDist g x z ≤ ENNReal.ofReal s} :=
      isClosed_le (continuous_riemDist_left g x) continuous_const
    have hsub : geodesicBall g x s ⊆ {z : M | riemDist g x z ≤ ENNReal.ofReal s} :=
      fun z (hz : riemDist g x z < ENNReal.ofReal s) => le_of_lt hz
    exact closure_minimal hsub hcl hy.1
  have hge : ENNReal.ofReal s ≤ riemDist g x y := by
    by_contra hlt; push Not at hlt
    have hy_int : y ∈ interior (geodesicBall g x s) := by
      rw [(isOpen_geodesicBall g x s).interior_eq]; exact hlt
    exact hy.2 hy_int
  exact le_antisymm hle hge

/-! ### Part 4: Support helpers for `RectChain` -/

theorem RectChain.support_add_subset (S T : RectChain m M) :
    (S + T).support ⊆ S.support ∪ T.support := by
  intro x hx
  by_contra hnot
  rcases not_or.1 hnot with ⟨hS, hT⟩
  change ¬ ∀ (U : Set M) (hU : IsOpen U), x ∈ U →
    ∀ (g : SymTensor n M) (hg : g ∈ Met n M), 0 < (S.restrict U hU.measurableSet).mass g hg at hS
  change ¬ ∀ (U : Set M) (hU : IsOpen U), x ∈ U →
    ∀ (g : SymTensor n M) (hg : g ∈ Met n M), 0 < (T.restrict U hU.measurableSet).mass g hg at hT
  push Not at hS hT
  obtain ⟨U₁, hU₁, hxU₁, g₁, hg₁, h1⟩ := hS
  obtain ⟨U₂, hU₂, hxU₂, g₂, hg₂, h2⟩ := hT
  let U := U₁ ∩ U₂
  have hU : IsOpen U := hU₁.inter hU₂
  have hxU : x ∈ U := ⟨hxU₁, hxU₂⟩
  have hS0 : (S.restrict U hU.measurableSet).mass g₁ hg₁ = 0 := by
    refine le_antisymm ?_ bot_le
    rw [RectChain.mass_restrict_eq_varifold] at h1 ⊢
    exact (measure_mono (preimage_mono inter_subset_left)).trans h1
  have hT0_g2 : (T.restrict U hU.measurableSet).mass g₂ hg₂ = 0 := by
    refine le_antisymm ?_ bot_le
    rw [RectChain.mass_restrict_eq_varifold] at h2 ⊢
    exact (measure_mono (preimage_mono inter_subset_right)).trans h2
  have hT0 : (T.restrict U hU.measurableSet).mass g₁ hg₁ = 0 := by
    have hTeq : T.restrict U hU.measurableSet = 0 := RectChain.eq_zero_of_mass_eq_zero hg₂ hT0_g2
    rw [hTeq, RectChain.mass_zero]
  have hpos := hx U hU hxU g₁ hg₁
  have hle : ((S + T).restrict U hU.measurableSet).mass g₁ hg₁ ≤ 0 := by
    rw [RectChain.restrict_add]
    exact (RectChain.mass_add_le g₁ hg₁ _ _).trans (by rw [hS0, hT0, _root_.add_zero])
  exact not_lt_of_ge hle hpos

theorem RectChain.support_restrict_subset (S : RectChain m M) {B : Set M}
    (hB : MeasurableSet[borel M] B) :
    (S.restrict B hB).support ⊆ closure B := by
  intro x hx
  by_contra hnot
  have hopen : IsOpen (closure B)ᶜ := isClosed_closure.isOpen_compl
  have hpos := hx (closure B)ᶜ hopen hnot (canonicalAmbient M |> fun A => ambientMetric A)
    (ambientMetric_mem_Met (canonicalAmbient M))
  rw [RectChain.restrict_restrict] at hpos
  have hempty : B ∩ (closure B)ᶜ = ∅ := by
    ext y; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun hy => subset_closure hy
  have h0 : (S.restrict (B ∩ (closure B)ᶜ) (hB.inter hopen.measurableSet)).mass
      (ambientMetric (canonicalAmbient M)) (ambientMetric_mem_Met (canonicalAmbient M)) = 0 := by
    rw [RectChain.mass_restrict_eq_varifold, hempty, preimage_empty, measure_empty]
  exact hpos.ne' h0

theorem RectChain.support_restrict_subset_self (S : RectChain m M) {B : Set M}
    (hB : MeasurableSet[borel M] B) :
    (S.restrict B hB).support ⊆ S.support := by
  intro x hx U hU hxU g hg
  have hpos := hx U hU hxU g hg
  rw [RectChain.restrict_restrict, RectChain.mass_restrict_eq_varifold] at hpos
  rw [RectChain.mass_restrict_eq_varifold]
  exact lt_of_lt_of_le hpos (measure_mono (preimage_mono inter_subset_right))

theorem RectChain.support_zero_eq_empty : (0 : RectChain m M).support = ∅ := by
  ext x
  simp only [RectChain.support, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  push Not
  refine ⟨univ, isOpen_univ, mem_univ x, ambientMetric (canonicalAmbient M),
    ambientMetric_mem_Met (canonicalAmbient M), ?_⟩
  rw [RectChain.restrict_zero, RectChain.mass_zero]

/-! ### Part 5: Stationarity and stability along converging metrics (`g_j → g`) -/

private theorem contDiff_stdMat_vh {N' : ℕ} :
    ContDiff ℝ ∞ (stdMat (N := N')) := by
  let L : BForm (Eu N') →ₗ[ℝ] Matrix (Fin N') (Fin N') ℝ :=
    { toFun := stdMat
      map_add' := fun A B => by ext i j; simp [stdMat]
      map_smul' := fun c A => by ext i j; simp [stdMat] }
  exact L.toContinuousLinearMap.contDiff

private theorem contDiff_linMat_vh {N' : ℕ} :
    ContDiff ℝ ∞ (linMat (N := N')) := by
  let L : (Eu N' →L[ℝ] Eu N') →ₗ[ℝ] Matrix (Fin N') (Fin N') ℝ :=
    { toFun := linMat
      map_add' := fun A B => by ext i j; simp [linMat]
      map_smul' := fun c A => by ext i j; simp [linMat] }
  exact L.toContinuousLinearMap.contDiff

private noncomputable def matToPiCLE_vh {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ ≃L[ℝ] (ι → ι → ℝ) :=
  (LinearEquiv.ofBijective
    ({ toFun := fun M i j => M i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Matrix ι ι ℝ →ₗ[ℝ] (ι → ι → ℝ))
    ⟨fun _ _ h => by ext i j; exact congrFun (congrFun h i) j,
     fun f => ⟨Matrix.of f, rfl⟩⟩).toContinuousLinearEquiv

private theorem contDiff_matrix_entry_vh {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ContDiff ℝ ∞ (fun M : Matrix ι ι ℝ => M i j) := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff

private theorem contDiff_finset_prod_vh {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : ℝ))
  | @insert a s ha ih =>
    have hEq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem contDiff_matrix_det_vh {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContDiff ℝ ∞ (Matrix.det : Matrix ι ι ℝ → ℝ) := by
  have hEq : (Matrix.det : Matrix ι ι ℝ → ℝ) =
      fun M => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, M (σ i) i := by
    funext M; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  refine ContDiff.sum fun σ _ => ContDiff.mul contDiff_const <|
    contDiff_finset_prod_vh Finset.univ (fun i (M : Matrix ι ι ℝ) => M (σ i) i)
      fun i _ => contDiff_matrix_entry_vh (σ i) i

private theorem contDiff_matrix_mul_vh {N' : ℕ} :
    ContDiff ℝ ∞ (fun p : Matrix (Fin N') (Fin N') ℝ × Matrix (Fin N') (Fin N') ℝ => p.1 * p.2) := by
  have hpi : ContDiff ℝ ∞ (fun p : Matrix (Fin N') (Fin N') ℝ × Matrix (Fin N') (Fin N') ℝ =>
      matToPiCLE_vh (p.1 * p.2)) := by
    rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
    change ContDiff ℝ ∞ fun p : Matrix (Fin N') (Fin N') ℝ × Matrix (Fin N') (Fin N') ℝ =>
      ∑ k : Fin N', p.1 i k * p.2 k j
    exact ContDiff.sum fun k _ => ContDiff.mul
      ((contDiff_matrix_entry_vh i k).comp contDiff_fst)
      ((contDiff_matrix_entry_vh k j).comp contDiff_snd)
  have hEq : (fun p : Matrix (Fin N') (Fin N') ℝ × Matrix (Fin N') (Fin N') ℝ => p.1 * p.2) =
      fun p => matToPiCLE_vh.symm (matToPiCLE_vh (p.1 * p.2)) :=
    funext fun p => (matToPiCLE_vh.symm_apply_apply (p.1 * p.2)).symm
  rw [hEq]
  exact matToPiCLE_vh.symm.toContinuousLinearMap.contDiff.comp hpi

private theorem finrank_ambient_image_vh (A : Ambient M) (P : Plane n M) :
    Module.finrank ℝ (A.e.image P) = Module.finrank ℝ P.dir := by
  let L : P.dir →ₗ[ℝ] Eu A.N := (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt).toLinearMap.comp P.dir.subtype
  have hL_inj : Function.Injective L := (A.e.2.2.2 P.pt).comp Subtype.val_injective
  have hrange : LinearMap.range L = A.e.image P := by
    ext v; constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hL_inj]

private theorem exists_C2_partials_vh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} {U : Set (ℝ × E)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ∃ F₁ F₂ : ℝ × E → ℝ, ContDiffOn ℝ ∞ F₁ U ∧ ContDiffOn ℝ ∞ F₂ U ∧
      (∀ (s : ℝ) (x : E), (s, x) ∈ U → HasDerivAt (fun t => F (t, x)) (F₁ (s, x)) s) ∧
      (∀ (s : ℝ) (x : E), (s, x) ∈ U → HasDerivAt (fun t => F₁ (t, x)) (F₂ (s, x)) s) := by
  let e₁ : ℝ × E := (1, 0)
  let F₁ : ℝ × E → ℝ := fun p => fderiv ℝ F p e₁
  let F₂ : ℝ × E → ℝ := fun p => fderiv ℝ F₁ p e₁
  have hF₁_cd : ContDiffOn ℝ ∞ F₁ U := by
    have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ F U) U := hF.fderivWithin hU.uniqueDiffOn (by simp)
    have hfd' : ContDiffOn ℝ ∞ (fderiv ℝ F) U :=
      hfd.congr fun p hp => (fderivWithin_of_isOpen hU hp).symm
    exact (ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.comp_contDiffOn hfd'
  have hF₂_cd : ContDiffOn ℝ ∞ F₂ U := by
    have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ F₁ U) U := hF₁_cd.fderivWithin hU.uniqueDiffOn (by simp)
    have hfd' : ContDiffOn ℝ ∞ (fderiv ℝ F₁) U :=
      hfd.congr fun p hp => (fderivWithin_of_isOpen hU hp).symm
    exact (ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.comp_contDiffOn hfd'
  refine ⟨F₁, F₂, hF₁_cd, hF₂_cd, fun s x hp => ?_, fun s x hp => ?_⟩
  · have hdiff : DifferentiableAt ℝ F (s, x) := (hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t => (t, x)) e₁ s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt s hline
  · have hdiff : DifferentiableAt ℝ F₁ (s, x) := (hF₁_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t => (t, x)) e₁ s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt s hline

private theorem contDiff_matrix_transpose_vh {N' : ℕ} :
    ContDiff ℝ ∞ (Matrix.transpose : Matrix (Fin N') (Fin N') ℝ → Matrix (Fin N') (Fin N') ℝ) := by
  let L : Matrix (Fin N') (Fin N') ℝ →ₗ[ℝ] Matrix (Fin N') (Fin N') ℝ :=
    { toFun := Matrix.transpose
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 600000 in
/-- **Uniform convergence of `planeJacobian` derivatives along a smooth metric path `γ`:**
for `IsSmoothPath γ` with `γ 0 ∈ Met n M` and a smooth variation `Φ : ℝ × M → M` with
`Φ (0, x) = x`, there exist `r₀ > 0` and continuous functions `J₁ J₂ : ℝ × Plane n M → ℝ`
such that for every `r ∈ Icc 0 r₀` with `γ r ∈ Met n M` and every finite measure `V`,
`HasDerivAt (fun s => ∫ P, planeJacobian (γ r) (fun x => Φ (s, x)) P ∂V) (∫ P, J₁ (r, P) ∂V) 0` and
`HasDerivAt (deriv fun s => ∫ P, planeJacobian (γ r) (fun x => Φ (s, x)) P ∂V) (∫ P, J₂ (r, P) ∂V) 0`. -/
theorem planeJacobian_C2_along_metricPath
    {γ : ℝ → SymTensor n M} (hγ : IsSmoothPath γ) (hγ0 : γ 0 ∈ Met n M)
    (Φ : ℝ × M → M) (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ) (hΦ0 : ∀ x, Φ (0, x) = x) :
    ∃ (r₀ : ℝ) (J₁ J₂ : ℝ × Plane n M → ℝ),
      0 < r₀ ∧ ContinuousOn J₁ (Icc 0 r₀ ×ˢ univ) ∧ ContinuousOn J₂ (Icc 0 r₀ ×ˢ univ) ∧
      ∀ r ∈ Icc (0 : ℝ) r₀, γ r ∈ Met n M → ∀ V : Measure (Plane n M), V univ ≠ ⊤ →
        HasDerivAt (fun s => ∫ P, planeJacobian (γ r) (fun x => Φ (s, x)) P ∂V)
          (∫ P, J₁ (r, P) ∂V) 0 ∧
        HasDerivAt (deriv fun s => ∫ P, planeJacobian (γ r) (fun x => Φ (s, x)) P ∂V)
          (∫ P, J₂ (r, P) ∂V) 0 := by
  let A := canonicalAmbient M
  -- Choose `r₁ > 0` such that `γ r ∈ Met n M` for all `r ∈ Icc 0 r₁` by compactness.
  have hr₁_ex : ∃ r₁ > 0, ∀ r ∈ Icc (0 : ℝ) r₁, γ r ∈ Met n M := by
    by_contra hno; push Not at hno
    have hseq : ∀ k : ℕ, ∃ (r : ℝ) (x : M) (v : TangentSpace (𝓡 n) x),
        r ∈ Icc (0 : ℝ) (1 / ((k : ℝ) + 1)) ∧ v ≠ 0 ∧ (γ r).1 x v v ≤ 0 := fun k => by
      obtain ⟨r, hr, hnot⟩ := hno (1 / ((k : ℝ) + 1)) (by positivity)
      simp only [Met, mem_ofPred_eq, not_forall, not_lt] at hnot
      obtain ⟨x, v, hv, hle⟩ := hnot
      exact ⟨r, x, v, hr, hv, hle⟩
    choose r x v hr hv hle using hseq
    let u : ℕ → Eu A.N := fun k => ‖A.de (x k) (v k)‖⁻¹ • A.de (x k) (v k)
    have hde_ne : ∀ k, A.de (x k) (v k) ≠ 0 := fun k h0 =>
      hv k (A.e.2.2.2 (x k) (h0.trans (map_zero _).symm))
    have hu_norm : ∀ k, ‖u k‖ = 1 := fun k => by
      dsimp only [u]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hde_ne k))]
    have hM_fc : FirstCountableTopology M :=
      (A.e.2.1.continuous.isClosedEmbedding A.e.2.2.1).isInducing.firstCountableTopology
    obtain ⟨x₀, _, φ, hφ, hx_lim⟩ := isCompact_univ.isSeqCompact (fun k => mem_univ (x k))
    obtain ⟨u₀, hu₀_mem, ψ, hψ, hu_lim⟩ :=
      (isCompact_sphere (0 : Eu A.N) 1).isSeqCompact (fun k => by
        rw [Metric.mem_sphere, dist_zero_right]; exact hu_norm (φ k))
    have hr_lim : Tendsto (fun k => r (φ (ψ k))) atTop (𝓝 0) :=
      squeeze_zero (fun k => (hr (φ (ψ k))).1) (fun k => (hr (φ (ψ k))).2)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop)
    have hx_lim' : Tendsto (fun k => x (φ (ψ k))) atTop (𝓝 x₀) := hx_lim.comp hψ.tendsto_atTop
    -- `A.de (x₀) (A.dρ (A.e.1 x₀) u₀) = u₀` because `fderiv (A.e.1 ∘ A.ρ) (A.e.1 (x k)) (u k) = u k`:
    have heρ_cd : ContDiffOn ℝ ∞ (A.e.1 ∘ A.ρ) A.O :=
      (contMDiffOn_iff_contDiffOn (f := A.e.1 ∘ A.ρ)).1 (A.e.2.1.comp_contMDiffOn A.smooth)
    have hfd_eρ : ContDiffOn ℝ ∞ (fderiv ℝ (A.e.1 ∘ A.ρ)) A.O :=
      (heρ_cd.fderivWithin A.isOpen.uniqueDiffOn (by simp)).congr fun z hz =>
        (fderivWithin_of_isOpen A.isOpen hz).symm
    have hfd_apply : ∀ (y : M) (w : Eu A.N),
        fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 y) w = A.de y (A.dρ (A.e.1 y) w) := fun y w => by
      have hyO : A.e.1 y ∈ A.O := A.subset_O (A.range_subset ⟨y, rfl⟩)
      have hdiff : DifferentiableAt ℝ (A.e.1 ∘ A.ρ) (A.e.1 y) :=
        (heρ_cd.contDiffAt (A.isOpen.mem_nhds hyO)).differentiableAt (by simp)
      rw [← mfderiv_eu hdiff]
      have hcomp := mfderiv_comp (I := 𝓡 A.N) (I' := 𝓡 n) (I'' := 𝓡 A.N) (A.e.1 y)
        (A.e.2.1.mdifferentiableAt (by simp))
        ((A.smooth.contMDiffAt (A.isOpen.mem_nhds hyO)).mdifferentiableAt (by simp))
      rw [A.retract] at hcomp
      exact congrArg (fun L => L w) hcomp
    have hfd_fix : ∀ k, fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 (x k)) (u k) = u k := fun k => by
      rw [hfd_apply]
      dsimp only [u]
      rw [map_smul, map_smul]
      congr 1
      have h1 : A.dρ (A.e.1 (x k)) (A.de (x k) (v k)) = v k := by
        have hyO : A.e.1 (x k) ∈ A.O := A.subset_O (A.range_subset ⟨x k, rfl⟩)
        have hcomp := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 A.N) (I'' := 𝓡 n) (x k)
          ((A.smooth.contMDiffAt (A.isOpen.mem_nhds hyO)).mdifferentiableAt (by simp))
          (A.e.2.1.mdifferentiableAt (by simp))
        have hid : A.ρ ∘ A.e.1 = id := funext A.retract
        rw [hid, mfderiv_id] at hcomp
        exact congrArg (fun L => L (v k)) hcomp.symm
      rw [h1]
    have hfd_op_lim : Tendsto (fun k => fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 (x (φ (ψ k)))))
        atTop (𝓝 (fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 x₀))) :=
      (hfd_eρ.continuousOn.continuousAt (A.isOpen.mem_nhds (A.subset_O (A.range_subset ⟨x₀, rfl⟩)))).tendsto.comp
        ((A.e.2.1.continuous.tendsto x₀).comp hx_lim')
    have hfd_lim : Tendsto (fun k => fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 (x (φ (ψ k)))) (u (φ (ψ k))))
        atTop (𝓝 (fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 x₀) u₀)) :=
      tendsto_clm_apply_helper hfd_op_lim hu_lim
    have hu₀_fix : A.de x₀ (A.dρ (A.e.1 x₀) u₀) = u₀ := by
      rw [← hfd_apply]
      exact tendsto_nhds_unique hfd_lim (by simp_rw [hfd_fix]; exact hu_lim)
    let v₀ : TangentSpace (𝓡 n) x₀ := A.dρ (A.e.1 x₀) u₀
    have hv₀_ne : v₀ ≠ 0 := fun h0 => by
      have h0' : A.dρ (A.e.1 x₀) u₀ = 0 := h0
      rw [h0', map_zero] at hu₀_fix
      rw [Metric.mem_sphere, dist_zero_right, ← hu₀_fix, norm_zero] at hu₀_mem
      exact zero_ne_one hu₀_mem
    have hpos0 : 0 < (γ 0).1 x₀ v₀ v₀ := hγ0 x₀ v₀ hv₀_ne
    have hT_lim : Tendsto
        (fun k => BForm.bil (A.tensor (γ (r (φ (ψ k)))) (A.e.1 (x (φ (ψ k))))))
        atTop (𝓝 (BForm.bil (A.tensor (γ 0) (A.e.1 x₀)))) :=
      ((BForm.bil.continuous.comp (A.contDiff_tensor hγ).continuous).tendsto (0, A.e.1 x₀)).comp
        (hr_lim.prodMk_nhds ((A.e.2.1.continuous.tendsto x₀).comp hx_lim'))
    have hbil_lim : Tendsto
        (fun k => BForm.bil (A.tensor (γ (r (φ (ψ k)))) (A.e.1 (x (φ (ψ k))))) (u (φ (ψ k))) (u (φ (ψ k))))
        atTop (𝓝 (BForm.bil (A.tensor (γ 0) (A.e.1 x₀)) u₀ u₀)) :=
      tendsto_clm_apply_helper (tendsto_clm_apply_helper hT_lim hu_lim) hu_lim
    have hbil_le : ∀ k, BForm.bil (A.tensor (γ (r k)) (A.e.1 (x k))) (u k) (u k) ≤ 0 := fun k => by
      rw [A.bil_tensor_of_mem (γ (r k)) (A.range_subset ⟨x k, rfl⟩), A.retract]
      have h1 : A.dρ (A.e.1 (x k)) (u k) = ‖A.de (x k) (v k)‖⁻¹ • v k := by
        dsimp only [u]; rw [map_smul]; congr 1
        have hyO : A.e.1 (x k) ∈ A.O := A.subset_O (A.range_subset ⟨x k, rfl⟩)
        have hcomp := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 A.N) (I'' := 𝓡 n) (x k)
          ((A.smooth.contMDiffAt (A.isOpen.mem_nhds hyO)).mdifferentiableAt (by simp))
          (A.e.2.1.mdifferentiableAt (by simp))
        have hid : A.ρ ∘ A.e.1 = id := funext A.retract
        rw [hid, mfderiv_id] at hcomp
        exact congrArg (fun L => L (v k)) hcomp.symm
      have hsm1 : ((γ (r k)).1 (x k)) (‖A.de (x k) (v k)‖⁻¹ • v k) =
          ‖A.de (x k) (v k)‖⁻¹ • ((γ (r k)).1 (x k)) (v k) := map_smul _ _ _
      rw [h1, hsm1, FunLike.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hle k))
    have hbil_lim_le : BForm.bil (A.tensor (γ 0) (A.e.1 x₀)) u₀ u₀ ≤ 0 :=
      le_of_tendsto hbil_lim (Eventually.of_forall fun k => hbil_le (φ (ψ k)))
    rw [A.bil_tensor_of_mem (γ 0) (A.range_subset ⟨x₀, rfl⟩), A.retract] at hbil_lim_le
    linarith
  obtain ⟨r₁, hr₁, hIcc_met⟩ := hr₁_ex
  -- Compact parameter space `K_tot = Icc 0 r₁ × range emb` inside `ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)`.
  let emb : Plane n M → Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ :=
    fun P => (A.e.1 P.pt, linMat (A.e.image P).starProjection)
  have hemb_cont : Continuous emb :=
    (continuous_fst.comp (continuous_planeEmbed A)).prodMk
      (contDiff_linMat_vh.continuous.comp (continuous_snd.comp (continuous_planeEmbed A)))
  let K_tot : Set (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) := Icc (0 : ℝ) r₁ ×ˢ range emb
  have hK_tot : IsCompact K_tot := isCompact_Icc.prod (isCompact_range hemb_cont)
  -- Smooth ambient lift `Ψ (s, z) = A.e.1 (Φ (s, A.ρ z))` and `G_mat (r, z) = stdMat (A.metric (γ r) z)`:
  let Ψ : ℝ × Eu A.N → Eu A.N := fun p => A.e.1 (Φ (p.1, A.ρ p.2))
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ (univ ×ˢ A.O) := by
    have hmd : ContMDiffOn (𝓘(ℝ).prod (𝓡 A.N)) (𝓡 A.N) ∞ Ψ (univ ×ˢ A.O) := by
      have h1 : ContMDiffOn (𝓘(ℝ).prod (𝓡 A.N)) (𝓘(ℝ).prod (𝓡 n)) ∞
          (fun p : ℝ × Eu A.N => (p.1, A.ρ p.2)) (univ ×ˢ A.O) :=
        contMDiffOn_fst.prodMk (A.smooth.comp contMDiffOn_snd fun _ hp => hp.2)
      exact A.e.2.1.comp_contMDiffOn (hΦ.comp_contMDiffOn h1)
    have hmd' : ContMDiffOn (𝓘(ℝ, ℝ × Eu A.N)) (𝓘(ℝ, Eu A.N)) ∞ Ψ (univ ×ˢ A.O) := by
      rw [contMDiffOn_iff] at hmd ⊢
      simpa using hmd
    exact (contMDiffOn_iff_contDiffOn (f := Ψ)).1 hmd'
  have hlinMat_cd : ContDiff ℝ ∞ (linMat (N := A.N)) := contDiff_linMat_vh
  have hstdMat_cd : ContDiff ℝ ∞ (stdMat (N := A.N)) := contDiff_stdMat_vh
  have hmul_cd : ContDiff ℝ ∞ (fun p : Matrix (Fin A.N) (Fin A.N) ℝ × Matrix (Fin A.N) (Fin A.N) ℝ => p.1 * p.2) :=
    contDiff_matrix_mul_vh
  have htr_cd : ContDiff ℝ ∞ (Matrix.transpose : Matrix (Fin A.N) (Fin A.N) ℝ → Matrix (Fin A.N) (Fin A.N) ℝ) :=
    contDiff_matrix_transpose_vh
  have hdet_cd : ContDiff ℝ ∞ (Matrix.det : Matrix (Fin A.N) (Fin A.N) ℝ → ℝ) :=
    contDiff_matrix_det_vh
  let D : ℝ × Eu A.N → Matrix (Fin A.N) (Fin A.N) ℝ :=
    fun p => linMat ((fderiv ℝ Ψ p).comp (ContinuousLinearMap.inr ℝ ℝ (Eu A.N)))
  have hD_cd : ContDiffOn ℝ ∞ D (univ ×ˢ A.O) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) (univ ×ˢ A.O) :=
      (hΨ_cd.fderivWithin (isOpen_univ.prod A.isOpen).uniqueDiffOn (by simp)).congr
        fun p hp => (fderivWithin_of_isOpen (isOpen_univ.prod A.isOpen) hp).symm
    exact hlinMat_cd.comp_contDiffOn (hfd.clm_comp contDiffOn_const)
  let G_mat : ℝ × Eu A.N → Matrix (Fin A.N) (Fin A.N) ℝ :=
    fun p => stdMat (A.metric (γ p.1) p.2)
  have hG_cd : ContDiff ℝ ∞ G_mat :=
    hstdMat_cd.comp ((A.contDiff_tensor hγ).add (A.contDiff_normal.comp contDiff_snd))
  -- Ambient function `F(s, (r, (z, Q))) = √(num / den)`:
  let U₀ : Set (ℝ × (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ))) := {p | p.2.2.1 ∈ A.O}
  have hU₀_open : IsOpen U₀ := A.isOpen.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))
  let K_mat : ℝ × (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) → Matrix (Fin A.N) (Fin A.N) ℝ :=
    fun p => (D (p.1, p.2.2.1))ᵀ * G_mat (p.2.1, Ψ (p.1, p.2.2.1)) * D (p.1, p.2.2.1)
  have hK_cd : ContDiffOn ℝ ∞ K_mat U₀ := by
    have hsz : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) => (p.1, p.2.2.1)) U₀ :=
      (contDiff_fst.prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
    have hDp : ContDiffOn ℝ ∞ (fun p => D (p.1, p.2.2.1)) U₀ :=
      hD_cd.comp hsz fun p hp => ⟨trivial, hp⟩
    have hΨp : ContDiffOn ℝ ∞ (fun p => Ψ (p.1, p.2.2.1)) U₀ :=
      hΨ_cd.comp hsz fun p hp => ⟨trivial, hp⟩
    have hGp : ContDiffOn ℝ ∞ (fun p => G_mat (p.2.1, Ψ (p.1, p.2.2.1))) U₀ :=
      hG_cd.comp_contDiffOn ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk hΨp)
    exact hmul_cd.comp_contDiffOn ((hmul_cd.comp_contDiffOn ((htr_cd.comp_contDiffOn hDp).prodMk hGp)).prodMk hDp)
  let num : ℝ × (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) → ℝ := fun p =>
    (p.2.2.2 * K_mat p * p.2.2.2 + (1 - p.2.2.2) * G_mat (p.2.1, p.2.2.1) * (1 - p.2.2.2)).det
  let den : ℝ × (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) → ℝ := fun p =>
    (p.2.2.2 * G_mat (p.2.1, p.2.2.1) * p.2.2.2 + (1 - p.2.2.2) * G_mat (p.2.1, p.2.2.1) * (1 - p.2.2.2)).det
  have hnum_cd : ContDiffOn ℝ ∞ num U₀ := by
    have hQ : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) => p.2.2.2) U₀ :=
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    have h1Q : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) => 1 - p.2.2.2) U₀ :=
      contDiffOn_const.sub hQ
    have hGm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) => G_mat (p.2.1, p.2.2.1)) U₀ :=
      (hG_cd.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn
    have h1 := hmul_cd.comp_contDiffOn ((hmul_cd.comp_contDiffOn (hQ.prodMk hK_cd)).prodMk hQ)
    have h2 := hmul_cd.comp_contDiffOn ((hmul_cd.comp_contDiffOn (h1Q.prodMk hGm)).prodMk h1Q)
    exact hdet_cd.comp_contDiffOn (h1.add h2)
  have hden_cd : ContDiffOn ℝ ∞ den U₀ := by
    have hQ : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) => p.2.2.2) U₀ :=
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    have h1Q : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) => 1 - p.2.2.2) U₀ :=
      contDiffOn_const.sub hQ
    have hGm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) => G_mat (p.2.1, p.2.2.1)) U₀ :=
      (hG_cd.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn
    have h1 := hmul_cd.comp_contDiffOn ((hmul_cd.comp_contDiffOn (hQ.prodMk hGm)).prodMk hQ)
    have h2 := hmul_cd.comp_contDiffOn ((hmul_cd.comp_contDiffOn (h1Q.prodMk hGm)).prodMk h1Q)
    exact hdet_cd.comp_contDiffOn (h1.add h2)
  let U := U₀ ∩ {p | 0 < num p ∧ 0 < den p}
  have hU_open : IsOpen U := by
    have h1 : IsOpen (U₀ ∩ {p | 0 < num p}) := hnum_cd.continuousOn.isOpen_inter_preimage hU₀_open isOpen_Ioi
    have h2 : IsOpen (U₀ ∩ {p | 0 < den p}) := hden_cd.continuousOn.isOpen_inter_preimage hU₀_open isOpen_Ioi
    have hEq : U = (U₀ ∩ {p | 0 < num p}) ∩ (U₀ ∩ {p | 0 < den p}) := by ext p; simp [U]; tauto
    rw [hEq]; exact h1.inter h2
  let F : ℝ × (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) → ℝ := fun p => √(num p / den p)
  have hF_cd : ContDiffOn ℝ ∞ F U :=
    ContDiffOn.sqrt ((hnum_cd.mono inter_subset_left).div (hden_cd.mono inter_subset_left) fun p hp => hp.2.2.ne')
      fun p hp => (div_pos hp.2.1 hp.2.2).ne'
  -- Block-ratio identity for every `r ∈ Icc 0 r₁`, `s : ℝ`, `P : Plane n M`:
  have hratio : ∀ r ∈ Icc (0 : ℝ) r₁, ∀ (s : ℝ) (P : Plane n M),
      0 < den (s, (r, emb P)) ∧ F (s, (r, emb P)) = planeJacobian (γ r) (fun x => Φ (s, x)) P := by
    intro r hr s P
    have hgr := hIcc_met r hr
    let W := A.e.image P
    let d := Module.finrank ℝ P.dir
    let bP := Module.finBasis ℝ P.dir
    let v : Fin d → Eu A.N := fun i => mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt (bP i)
    have hv_mem : ∀ i, v i ∈ W := fun i => ⟨bP i, (bP i).2, rfl⟩
    have hv_li : LinearIndependent ℝ v :=
      (bP.linearIndependent.map' P.dir.subtype P.dir.ker_subtype).map'
        (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt).toLinearMap (LinearMap.ker_eq_bot.2 (A.e.2.2.2 P.pt))
    have hd : Module.finrank ℝ W = d := finrank_ambient_image_vh A P
    have hG_symm : (G_mat (r, A.e.1 P.pt))ᵀ = G_mat (r, A.e.1 P.pt) := by
      ext i j; exact A.bil_metric_symm (γ r) (A.e.1 P.pt) _ _
    have hG_pos : ∀ u : Fin A.N → ℝ, u ≠ 0 → 0 < dotProduct u ((G_mat (r, A.e.1 P.pt)).mulVec u) := by
      obtain ⟨c, hc, hpos⟩ := A.exists_metric_pos hgr
      intro u hu
      let w : Eu A.N := WithLp.toLp 2 u
      have hw_ne : w ≠ 0 := fun h0 => hu (funext fun i => congrArg (fun z : Eu A.N => z i) h0)
      have h1 : dotProduct u ((G_mat (r, A.e.1 P.pt)).mulVec u) = BForm.bil (A.metric (γ r) (A.e.1 P.pt)) w w := by
        let B := BForm.bil (A.metric (γ r) (A.e.1 P.pt))
        have hw := eu_eq_sum_single w
        change dotProduct u ((stdMat (A.metric (γ r) (A.e.1 P.pt))).mulVec u) = B w w
        have hB : B w w = ∑ i : Fin A.N, w i * ∑ j : Fin A.N, (stdMat (A.metric (γ r) (A.e.1 P.pt))) i j * w j := by
          conv_lhs => arg 1; rw [hw, map_sum]
          rw [FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          congr 1; conv_lhs => rw [hw, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]; rfl
        rw [hB]; rfl
      rw [h1]
      exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.2 hw_ne))) (hpos (A.e.1 P.pt) w)
    have hblk := det_block_proj_ratio W (G_mat (r, A.e.1 P.pt)) (K_mat (s, (r, emb P)))
      hG_symm hG_pos v hv_mem hv_li hd
    -- Identify `K_mat` and `G_mat` on `v i`:
    have hD_apply : ∀ (x : M) (u : TangentSpace (𝓡 n) x),
        (D (s, A.e.1 x)).mulVec (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u).ofLp =
          (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (Φ (s, x)) (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (s, y)) x u)).ofLp := by
      intro x u
      have hlin : ∀ (L : Eu A.N →L[ℝ] Eu A.N) (w : Eu A.N),
          (linMat L).mulVec w.ofLp = (L w).ofLp := fun L w => by
        ext a; simp only [linMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
        have hw := eu_eq_sum_single w
        conv_rhs => rw [hw, map_sum]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
      have hlin_s := hlin ((fderiv ℝ Ψ (s, A.e.1 x)).comp (ContinuousLinearMap.inr ℝ ℝ (Eu A.N)))
        (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u)
      change (linMat ((fderiv ℝ Ψ (s, A.e.1 x)).comp (ContinuousLinearMap.inr ℝ ℝ (Eu A.N)))).mulVec
        (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u).ofLp = _
      rw [hlin_s]
      have hxO : (s, A.e.1 x) ∈ univ ×ˢ A.O := ⟨trivial, A.subset_O (A.range_subset ⟨x, rfl⟩)⟩
      have hdiffΨ : DifferentiableAt ℝ Ψ (s, A.e.1 x) :=
        (hΨ_cd.contDiffAt ((isOpen_univ.prod A.isOpen).mem_nhds hxO)).differentiableAt (by simp)
      have hinr : HasFDerivAt (fun z : Eu A.N => (s, z)) (ContinuousLinearMap.inr ℝ ℝ (Eu A.N)) (A.e.1 x) :=
        (hasFDerivAt_const s (A.e.1 x)).prodMk (hasFDerivAt_id (A.e.1 x))
      have hslice : fderiv ℝ (fun z => Ψ (s, z)) (A.e.1 x) =
          (fderiv ℝ Ψ (s, A.e.1 x)).comp (ContinuousLinearMap.inr ℝ ℝ (Eu A.N)) :=
        (hdiffΨ.hasFDerivAt.comp (A.e.1 x) hinr).fderiv
      rw [← hslice]
      have hdiff_s : DifferentiableAt ℝ (fun z => Ψ (s, z)) (A.e.1 x) :=
        (hdiffΨ.hasFDerivAt.comp (A.e.1 x) hinr).differentiableAt
      rw [← mfderiv_eu hdiff_s]
      have hcomp_eq : (fun z => Ψ (s, z)) ∘ A.e.1 = A.e.1 ∘ (fun y => Φ (s, y)) := by
        funext y; simp [Ψ, A.retract]
      have h1 := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 A.N) (I'' := 𝓡 A.N) x
        hdiff_s.mdifferentiableAt (A.e.2.1.mdifferentiableAt (by simp))
      have h2 := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 n) (I'' := 𝓡 A.N) x
        (A.e.2.1.mdifferentiableAt (by simp))
        ((hΦ.comp ((contMDiff_const (c := s)).prodMk contMDiff_id)).mdifferentiableAt (by simp))
      rw [hcomp_eq] at h1
      exact congrArg WithLp.ofLp (congrArg (fun L => L u) (h1.symm.trans h2))
    have hbil_e : ∀ (x : M) (u₁ u₂ : TangentSpace (𝓡 n) x),
        dotProduct (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u₁).ofLp
          ((G_mat (r, A.e.1 x)).mulVec (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u₂).ofLp) = (γ r).1 x u₁ u₂ := by
      intro x u₁ u₂
      have hstd : ∀ (w₁ w₂ : Eu A.N), dotProduct w₁.ofLp ((G_mat (r, A.e.1 x)).mulVec w₂.ofLp) =
          BForm.bil (A.metric (γ r) (A.e.1 x)) w₁ w₂ := fun w₁ w₂ => by
        let B := BForm.bil (A.metric (γ r) (A.e.1 x))
        have hw₁ := eu_eq_sum_single w₁
        have hw₂ := eu_eq_sum_single w₂
        change dotProduct w₁.ofLp ((stdMat (A.metric (γ r) (A.e.1 x))).mulVec w₂.ofLp) = B w₁ w₂
        have hB : B w₁ w₂ = ∑ i : Fin A.N, w₁ i * ∑ j : Fin A.N, (stdMat (A.metric (γ r) (A.e.1 x))) i j * w₂ j := by
          conv_lhs => arg 1; rw [hw₁, map_sum]
          rw [FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          congr 1; conv_lhs => rw [hw₂, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]; rfl
        rw [hB]; rfl
      have hstd_u := hstd (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u₁) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u₂)
      have hbm := A.bil_metric_of_mem (γ r) (A.range_subset ⟨x, rfl⟩)
        (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u₁) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u₂)
      rw [A.retract x] at hbm
      rw [hstd_u, hbm]
      have hdρ : ∀ u : TangentSpace (𝓡 n) x, A.dρ (A.e.1 x) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u) = u := fun u => by
        have h1 := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 A.N) (I'' := 𝓡 n) x
          ((A.smooth.contMDiffAt (A.isOpen.mem_nhds (A.subset_O (A.range_subset ⟨x, rfl⟩)))).mdifferentiableAt (by simp))
          (A.e.2.1.mdifferentiableAt (by simp))
        have hcomp : A.ρ ∘ A.e.1 = id := funext A.retract
        rw [hcomp, mfderiv_id] at h1
        exact congrArg (fun L => L u) h1.symm
      have hq0 : ∀ u : TangentSpace (𝓡 n) x, fderiv ℝ A.q (A.e.1 x) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u) = 0 := fun u => by
        have hcd : ContDiffOn ℝ ∞ (A.e.1 ∘ A.ρ) A.O :=
          (contMDiffOn_iff_contDiffOn (f := A.e.1 ∘ A.ρ)).1 (A.e.2.1.comp_contMDiffOn A.smooth)
        have hdiff : DifferentiableAt ℝ (A.e.1 ∘ A.ρ) (A.e.1 x) :=
          (hcd.contDiffAt (A.isOpen.mem_nhds (A.subset_O (A.range_subset ⟨x, rfl⟩)))).differentiableAt (by simp)
        have hfq : fderiv ℝ A.q (A.e.1 x) = ContinuousLinearMap.id ℝ (Eu A.N) - fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 x) :=
          ((hasFDerivAt_id (A.e.1 x)).sub hdiff.hasFDerivAt).fderiv
        rw [hfq]
        have h1 := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 A.N) (I'' := 𝓡 A.N) x
          hdiff.mdifferentiableAt (A.e.2.1.mdifferentiableAt (by simp))
        have hcomp : (A.e.1 ∘ A.ρ) ∘ A.e.1 = A.e.1 := funext fun y => by simp [A.retract]
        rw [hcomp, mfderiv_eu hdiff] at h1
        have h2 := congrArg (fun L => L u) h1.symm
        let w : Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u
        change w - fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 x) w = 0
        rw [show fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 x) w = w from h2, sub_self]
      rw [hdρ, hdρ, hq0, inner_zero_left, add_zero]
    have hK_eq : (Matrix.of fun i j : Fin d => dotProduct (v i).ofLp ((K_mat (s, (r, emb P))).mulVec (v j).ofLp)) =
        gram (γ r) (Φ (s, P.pt)) fun i => mfderiv (𝓡 n) (𝓡 n) (fun x => Φ (s, x)) P.pt (bP i) := by
      ext i j
      simp only [Matrix.of_apply, gram, K_mat, emb]
      have hdot_left : ∀ (B : Matrix (Fin A.N) (Fin A.N) ℝ) (a b : Fin A.N → ℝ),
          dotProduct (B.mulVec a) b = dotProduct a (Bᵀ.mulVec b) := fun B a b => by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hdl := hdot_left (D (s, A.e.1 P.pt)) (v i).ofLp
        ((G_mat (r, Ψ (s, A.e.1 P.pt))).mulVec ((D (s, A.e.1 P.pt)).mulVec (v j).ofLp))
      rw [← hdl, hD_apply P.pt (bP i), hD_apply P.pt (bP j)]
      have hΨ_pt : Ψ (s, A.e.1 P.pt) = A.e.1 (Φ (s, P.pt)) := by simp [Ψ, A.retract]
      rw [hΨ_pt, hbil_e]
    have hG_eq : (Matrix.of fun i j : Fin d => dotProduct (v i).ofLp ((G_mat (r, A.e.1 P.pt)).mulVec (v j).ofLp)) =
        gram (γ r) P.pt fun i => (bP i : TangentSpace (𝓡 n) P.pt) := by
      ext i j; simp only [Matrix.of_apply, gram, v]; exact hbil_e P.pt (bP i) (bP j)
    rw [hK_eq, hG_eq] at hblk
    refine ⟨hblk.1, ?_⟩
    change √(num (s, (r, emb P)) / den (s, (r, emb P))) =
      √((gram (γ r) (Φ (s, P.pt)) fun i => mfderiv (𝓡 n) (𝓡 n) (fun x => Φ (s, x)) P.pt (bP i)).det /
        (gram (γ r) P.pt fun i => (bP i : TangentSpace (𝓡 n) P.pt)).det)
    exact congrArg Real.sqrt hblk.2
  -- Tube lemma on `{0} ×ˢ K_tot ⊆ U`:
  have hsub : ({0} : Set ℝ) ×ˢ K_tot ⊆ U := by
    rintro ⟨s, r, x⟩ ⟨hs, hr, ⟨P, rfl⟩⟩
    rw [mem_singleton_iff] at hs; subst hs
    have hden_pos := (hratio r hr 0 P).1
    have hJ0 : planeJacobian (γ r) (fun x => Φ (0, x)) P = 1 := by
      have hEq : (fun x => Φ (0, x)) = id := funext hΦ0
      rw [hEq]; simp only [planeJacobian, mfderiv_id, ContinuousLinearMap.id_apply, id_eq]
      have hpos := det_gram_pos (hIcc_met r hr) P.pt
        ((Module.finBasis ℝ P.dir).linearIndependent.map' P.dir.subtype P.dir.ker_subtype)
      have hpos' : (gram (γ r) P.pt fun i => ((Module.finBasis ℝ P.dir) i : TangentSpace (𝓡 n) P.pt)).det ≠ 0 :=
        hpos.ne'
      rw [div_self hpos', Real.sqrt_one]
    have hF0 : F (0, (r, emb P)) = 1 := (hratio r hr 0 P).2.trans hJ0
    have hnum_pos : 0 < num (0, (r, emb P)) := by
      have h1 : num (0, (r, emb P)) / den (0, (r, emb P)) = 1 := by
        have hsq := congrArg (fun y => y ^ 2) hF0
        have hnn : 0 ≤ num (0, (r, emb P)) / den (0, (r, emb P)) := by
          by_contra hlt; push Not at hlt
          have h0 : √(num (0, (r, emb P)) / den (0, (r, emb P))) = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
          change √(num (0, (r, emb P)) / den (0, (r, emb P))) = 1 at hF0; linarith
        simpa [F, Real.sq_sqrt hnn] using hsq
      exact ((div_eq_one_iff_eq hden_pos.ne').1 h1).symm ▸ hden_pos
    exact ⟨A.subset_O (A.range_subset ⟨P.pt, rfl⟩), hnum_pos, hden_pos⟩
  -- Find `δ > 0` with `Icc (-δ) δ ×ˢ K_tot ⊆ U` via `hK_tot.elim_nhds_subcover`:
  have htube : ∃ δ > 0, Icc (-δ) δ ×ˢ K_tot ⊆ U := by
    classical
    have hcov : ∀ q ∈ K_tot, ∃ ρ > 0, Metric.ball (0 : ℝ) ρ ×ˢ Metric.ball q ρ ⊆ U := fun q hq => by
      obtain ⟨ρ, hρ, hbr⟩ := Metric.isOpen_iff.1 hU_open (0, q) (hsub ⟨mem_singleton 0, hq⟩)
      refine ⟨ρ, hρ, fun p hp => hbr ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp.1 hp.2
    choose ρ hρ hbr using hcov
    obtain ⟨t, ht_sub, ht_cov⟩ := hK_tot.elim_nhds_subcover
      (fun q => if hq : q ∈ K_tot then Metric.ball q (ρ q hq) else univ)
      (fun q hq => by simp only [hq, ↓reduceDIte]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hρ q hq)))
    rcases t.eq_empty_or_nonempty with rfl | hne
    · refine ⟨1, one_pos, fun p hp => ?_⟩; have h1 := ht_cov hp.2; simp at h1
    · let ρmin := t.inf' hne fun q => if hq : q ∈ K_tot then ρ q hq else 1
      have hρmin : 0 < ρmin := by
        rw [Finset.lt_inf'_iff]; intro q hq; simp only [ht_sub q hq, ↓reduceDIte]; exact hρ q (ht_sub q hq)
      refine ⟨ρmin / 2, half_pos hρmin, fun p hp => ?_⟩
      obtain ⟨q, hqt, hpq⟩ := mem_iUnion₂.1 (ht_cov hp.2)
      have hqK : q ∈ K_tot := ht_sub q hqt
      simp only [hqK, ↓reduceDIte] at hpq
      have hρle : ρmin ≤ ρ q hqK := by
        have := Finset.inf'_le (f := fun y => if hy : y ∈ K_tot then ρ y hy else 1) hqt
        simpa [hqK] using this
      have hp1 : p.1 ∈ Metric.ball (0 : ℝ) (ρ q hqK) := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        have habs : |p.1| ≤ ρmin / 2 := abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        linarith
      exact hbr q hqK ⟨hp1, hpq⟩
  obtain ⟨δ, hδ, hIcc⟩ := htube
  obtain ⟨F₁, F₂, hF₁_cd, hF₂_cd, hderiv1, hderiv2⟩ := exists_C2_partials_vh hU_open hF_cd
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod hK_tot).exists_bound_of_continuousOn (hF₁_cd.continuousOn.mono hIcc)
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod hK_tot).exists_bound_of_continuousOn (hF₂_cd.continuousOn.mono hIcc)
  refine ⟨r₁, fun p => F₁ (0, (p.1, emb p.2)), fun p => F₂ (0, (p.1, emb p.2)), hr₁,
    hF₁_cd.continuousOn.comp (continuous_const.prodMk (continuous_fst.prodMk (hemb_cont.comp continuous_snd))).continuousOn
      (fun p hp => hsub ⟨mem_singleton 0, hp.1, ⟨p.2, rfl⟩⟩),
    hF₂_cd.continuousOn.comp (continuous_const.prodMk (continuous_fst.prodMk (hemb_cont.comp continuous_snd))).continuousOn
      (fun p hp => hsub ⟨mem_singleton 0, hp.1, ⟨p.2, rfl⟩⟩),
    fun r hr _ V hV_fin => ?_⟩
  have : IsFiniteMeasure V := ⟨hV_fin.lt_top⟩
  have hball_sub : Metric.ball (0 : ℝ) δ ⊆ Icc (-δ) δ := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    exact ⟨by linarith [(abs_le.1 hs.le).1], by linarith [(abs_le.1 hs.le).2]⟩
  have hderiv_all : ∀ s ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun t => ∫ P, planeJacobian (γ r) (fun x => Φ (t, x)) P ∂V)
        (∫ P, F₁ (s, (r, emb P)) ∂V) s := by
    intro s hs
    have hcont_t : ∀ t ∈ Metric.ball (0 : ℝ) δ, Continuous (fun P : Plane n M => F (t, (r, emb P))) := fun t ht =>
      (hF_cd.continuousOn.mono hIcc).comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk hemb_cont))
        fun P => ⟨hball_sub ht, hr, ⟨P, rfl⟩⟩
    have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := V)
      (F := fun t P => F (t, (r, emb P))) (F' := fun t P => F₁ (t, (r, emb P))) (bound := fun _ => max M₁ 0)
      (Metric.isOpen_ball.mem_nhds hs)
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hs) fun t ht => (hcont_t t ht).aestronglyMeasurable)
      ((hcont_t s hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((hF₁_cd.continuousOn.mono hIcc).comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk hemb_cont))
        fun P => ⟨hball_sub hs, hr, ⟨P, rfl⟩⟩).aestronglyMeasurable)
      (Eventually.of_forall fun P t ht => (hM₁ (t, (r, emb P)) ⟨hball_sub ht, hr, ⟨P, rfl⟩⟩).trans (le_max_left _ _))
      (integrable_const (max M₁ 0))
      (Eventually.of_forall fun P t ht => hderiv1 t (r, emb P) (hIcc ⟨hball_sub ht, hr, ⟨P, rfl⟩⟩))
    have hEq_fun : (fun t => ∫ P, F (t, (r, emb P)) ∂V) =
        fun t => ∫ P, planeJacobian (γ r) (fun x => Φ (t, x)) P ∂V :=
      funext fun t => integral_congr_ae (Eventually.of_forall fun P => (hratio r hr t P).2)
    have h1' := h1.2
    rwa [hEq_fun] at h1'
  have hderiv2_zero : HasDerivAt (deriv fun t => ∫ P, planeJacobian (γ r) (fun x => Φ (t, x)) P ∂V)
      (∫ P, F₂ (0, (r, emb P)) ∂V) 0 := by
    have hcont1_t : ∀ t ∈ Metric.ball (0 : ℝ) δ, Continuous (fun P : Plane n M => F₁ (t, (r, emb P))) := fun t ht =>
      (hF₁_cd.continuousOn.mono hIcc).comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk hemb_cont))
        fun P => ⟨hball_sub ht, hr, ⟨P, rfl⟩⟩
    have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := V)
      (F := fun t P => F₁ (t, (r, emb P))) (F' := fun t P => F₂ (t, (r, emb P))) (bound := fun _ => max M₂ 0)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        fun t ht => (hcont1_t t ht).aestronglyMeasurable)
      ((hcont1_t 0 (Metric.mem_ball_self hδ)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((hF₂_cd.continuousOn.mono hIcc).comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk hemb_cont))
        fun P => ⟨hball_sub (Metric.mem_ball_self hδ), hr, ⟨P, rfl⟩⟩).aestronglyMeasurable)
      (Eventually.of_forall fun P t ht => (hM₂ (t, (r, emb P)) ⟨hball_sub ht, hr, ⟨P, rfl⟩⟩).trans (le_max_left _ _))
      (integrable_const (max M₂ 0))
      (Eventually.of_forall fun P t ht => hderiv2 t (r, emb P) (hIcc ⟨hball_sub ht, hr, ⟨P, rfl⟩⟩))
    refine h2.2.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with s hs
    exact (hderiv_all s hs).deriv
  exact ⟨hderiv_all 0 (Metric.mem_ball_self hδ), hderiv2_zero⟩

/-- **Stability passes to limits along converging metrics `s_j → g`:**
if `s_j → g` in `Met n M`, `V_j → W` weakly with uniformly bounded mass, and for every compact
`K ⊆ U` eventually `V_j` is stable in some open `U_j ⊇ K` (e.g., `U_j = A_{s_j}(z; s_i, r_i)`),
then `W` is stable in `U` for `g`. -/
theorem isStableIn_of_varifoldTendsto_varying
    {s : ℕ → SymTensor n M} {g : SymTensor n M}
    (hs_met : ∀ j, s j ∈ Met n M) (hg : g ∈ Met n M) (hs : Tendsto s atTop (𝓝 g))
    {U : Set M} {U_j : ℕ → Set M}
    (hK_cov : ∀ K : Set M, IsCompact K → K ⊆ U → ∀ᶠ j in atTop, K ⊆ U_j j)
    {V : ℕ → Measure (Plane n M)} {W : Measure (Plane n M)}
    (hlim : VarifoldTendsto V W) (hW_fin : W univ ≠ ⊤)
    (hV_fin : ∀ j, (V j) univ ≠ ⊤) (hV_stab : ∀ j, IsStableIn (s j) (U_j j) (V j)) :
    IsStableIn g U W := by
  -- Helper: given a continuous `J : ℝ × Plane n M → ℝ` on `Icc 0 r₀ × univ`,
  -- `∫ P, J ((1/2)^j, P) ∂(V (ν j)) → ∫ P, J (0, P) ∂W`!
  have hlim_unif : ∀ (r₀ : ℝ) (hr₀ : 0 < r₀) (J : ℝ × Plane n M → ℝ)
      (hJ : ContinuousOn J (Icc 0 r₀ ×ˢ univ)) (ν : ℕ → ℕ) (hν : StrictMono ν),
      Tendsto (fun j => ∫ P, J ((1 / 2 : ℝ) ^ j, P) ∂(V (ν j))) atTop
        (𝓝 (∫ P, J (0, P) ∂W)) := by
    intro r₀ hr₀ J hJ ν hν
    have hV_lim' : VarifoldTendsto (fun j => V (ν j)) W := fun φ => (hlim φ).comp hν.tendsto_atTop
    have htot : Tendsto (fun j => (V (ν j)).real univ) atTop (𝓝 (W.real univ)) := by
      have h1 := hV_lim' (BoundedContinuousFunction.const (Plane n M) (1 : ℝ))
      simpa [measureReal_def] using h1
    obtain ⟨B, hB⟩ := htot.bddAbove_range
    have hB0 : 0 ≤ max B 1 := by positivity
    have hJ0_cont : Continuous (fun P : Plane n M => J (0, P)) :=
      hJ.comp_continuous (continuous_const.prodMk continuous_id) fun P => ⟨⟨le_rfl, hr₀.le⟩, mem_univ P⟩
    have hlim0 := hV_lim' (BoundedContinuousFunction.mkOfCompact ⟨fun P => J (0, P), hJ0_cont⟩)
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- Compactness of `Plane n M` gives `r_ε ∈ (0, r₀]` such that `|J(r, P) - J(0, P)| ≤ ε / (2 max B 1)` for `r ∈ [0, r_ε]`:
    have hunif : ∃ r_ε > 0, r_ε ≤ r₀ ∧ ∀ r ∈ Icc (0 : ℝ) r_ε, ∀ P : Plane n M,
        |J (r, P) - J (0, P)| ≤ ε / (2 * max B 1) := by
      by_contra hno; push Not at hno
      have hseq : ∀ k : ℕ, ∃ (r : ℝ) (P : Plane n M), r ∈ Icc (0 : ℝ) (min r₀ (1 / ((k : ℝ) + 1))) ∧
          ε / (2 * max B 1) < |J (r, P) - J (0, P)| := fun k => by
        obtain ⟨r, hr, P, hbad⟩ := hno (min r₀ (1 / ((k : ℝ) + 1))) (lt_min hr₀ (by positivity)) (min_le_left _ _)
        exact ⟨r, P, hr, hbad⟩
      choose r P hr hbad using hseq
      obtain ⟨P₀, _, ψ, hψ, hP_lim⟩ := isCompact_univ.isSeqCompact (fun k => mem_univ (P k))
      have hr_lim : Tendsto (fun k => r (ψ k)) atTop (𝓝 0) :=
        squeeze_zero (fun k => (hr (ψ k)).1) (fun k => (hr (ψ k)).2.trans (min_le_right _ _))
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
      have hJ_lim : Tendsto (fun k => J (r (ψ k), P (ψ k))) atTop (𝓝 (J (0, P₀))) :=
        (hJ.continuousWithinAt ⟨⟨le_rfl, hr₀.le⟩, mem_univ P₀⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hr_lim.prodMk_nhds hP_lim)
            (Eventually.of_forall fun k => ⟨⟨(hr (ψ k)).1, (hr (ψ k)).2.trans (min_le_left _ _)⟩, mem_univ _⟩))
      have hJ0_lim : Tendsto (fun k => J (0, P (ψ k))) atTop (𝓝 (J (0, P₀))) :=
        (hJ0_cont.tendsto P₀).comp hP_lim
      have hdiff_lim : Tendsto (fun k => |J (r (ψ k), P (ψ k)) - J (0, P (ψ k))|) atTop (𝓝 0) := by
        simpa using (hJ_lim.sub hJ0_lim).abs
      obtain ⟨k, hk⟩ := (hdiff_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / (2 * max B 1)))).exists
      linarith [hbad (ψ k)]
    obtain ⟨r_ε, hr_ε, hr_ε_le, hJ_unif⟩ := hunif
    have hpow_lim : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [hpow_lim.eventually (Iio_mem_nhds hr_ε),
      hlim0.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with j hj_pow hj_lim
    have : IsFiniteMeasure (V (ν j)) := ⟨(hV_fin (ν j)).lt_top⟩
    have hpow_mem : (1 / 2 : ℝ) ^ j ∈ Icc (0 : ℝ) r_ε := ⟨by positivity, hj_pow.le⟩
    have hJj_cont : Continuous (fun P : Plane n M => J ((1 / 2 : ℝ) ^ j, P)) :=
      hJ.comp_continuous (continuous_const.prodMk continuous_id)
        fun P => ⟨⟨hpow_mem.1, hpow_mem.2.trans hr_ε_le⟩, mem_univ P⟩
    have hsub_int : ‖∫ P, J ((1 / 2 : ℝ) ^ j, P) ∂(V (ν j)) - ∫ P, J (0, P) ∂(V (ν j))‖ ≤ ε / 2 := by
      rw [← integral_sub
        (hJj_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hJ0_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      have h1 := norm_integral_le_of_norm_le_const (μ := V (ν j)) (C := ε / (2 * max B 1))
        (Eventually.of_forall fun P => by rw [Real.norm_eq_abs]; exact hJ_unif _ hpow_mem P)
      have hVj_le : (V (ν j)).real univ ≤ max B 1 := (hB ⟨j, rfl⟩).trans (le_max_left _ _)
      have hpos : 0 < max B 1 := by positivity
      calc ‖∫ P, (J ((1 / 2 : ℝ) ^ j, P) - J (0, P)) ∂(V (ν j))‖
          ≤ ε / (2 * max B 1) * (V (ν j)).real univ := h1
        _ ≤ ε / (2 * max B 1) * max B 1 := mul_le_mul_of_nonneg_left hVj_le (by positivity)
        _ = ε / 2 := by field_simp
    rw [Real.dist_eq] at hj_lim ⊢
    change |∫ P, J (0, P) ∂(V (ν j)) - ∫ P, J (0, P) ∂W| < ε / 2 at hj_lim
    rw [Real.norm_eq_abs] at hsub_int
    have htri := abs_sub_le (∫ P, J ((1 / 2 : ℝ) ^ j, P) ∂(V (ν j)))
      (∫ P, J (0, P) ∂(V (ν j))) (∫ P, J (0, P) ∂W)
    linarith
  obtain ⟨ν₀, hν₀⟩ := exists_smoothPath hs
  let ν : ℕ → ℕ := Nat.rec (ν₀ 0) fun k prev => max (ν₀ (k + 1)) (prev + 1)
  have hν_ge : ∀ j, ν₀ j ≤ ν j := fun j => by
    cases j with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have hν_mono : StrictMono ν := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self (ν k)) (le_max_right _ _)
  obtain ⟨γ, hγ, hγj, hγ0⟩ := hν₀ ν hν_ge
  refine ⟨?_, ?_⟩
  · intro Φ K hΦ hΦ0 hK hKU hsupp
    obtain ⟨r₀, J₁, _, hr₀, hJ₁_cont, _, hderiv⟩ :=
      planeJacobian_C2_along_metricPath hγ (hγ0.symm ▸ hg) Φ hΦ hΦ0
    have hW_d := (hderiv 0 ⟨le_rfl, hr₀.le⟩ (hγ0.symm ▸ hg) W hW_fin).1
    rw [hγ0] at hW_d
    have hlim1 := hlim_unif r₀ hr₀ J₁ hJ₁_cont ν hν_mono
    have hpow_lim : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hev0 : ∀ᶠ j in atTop, ∫ P, J₁ ((1 / 2 : ℝ) ^ j, P) ∂(V (ν j)) = 0 := by
      filter_upwards [hpow_lim.eventually (Iio_mem_nhds hr₀),
        hν_mono.tendsto_atTop.eventually (hK_cov K hK hKU)] with j hj_pow hjK
      have hdj := (hderiv ((1 / 2 : ℝ) ^ j) ⟨by positivity, hj_pow.le⟩
        (by rw [hγj j]; exact hs_met (ν j)) (V (ν j)) (hV_fin (ν j))).1
      rw [hγj j] at hdj
      exact hdj.unique ((hV_stab (ν j)).1 Φ K hΦ hΦ0 hK hjK hsupp)
    have hW0 : ∫ P, J₁ (0, P) ∂W = 0 :=
      tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))
    rwa [hW0] at hW_d
  · intro Φ K hΦ hΦ0 hK hKU hsupp
    obtain ⟨r₀, _, J₂, hr₀, _, hJ₂_cont, hderiv⟩ :=
      planeJacobian_C2_along_metricPath hγ (hγ0.symm ▸ hg) Φ hΦ hΦ0
    have hW_d2 := (hderiv 0 ⟨le_rfl, hr₀.le⟩ (hγ0.symm ▸ hg) W hW_fin).2
    rw [hγ0] at hW_d2
    have hlim2 := hlim_unif r₀ hr₀ J₂ hJ₂_cont ν hν_mono
    have hpow_lim : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hev_nn : ∀ᶠ j in atTop, 0 ≤ ∫ P, J₂ ((1 / 2 : ℝ) ^ j, P) ∂(V (ν j)) := by
      filter_upwards [hpow_lim.eventually (Iio_mem_nhds hr₀),
        hν_mono.tendsto_atTop.eventually (hK_cov K hK hKU)] with j hj_pow hjK
      have hdj := (hderiv ((1 / 2 : ℝ) ^ j) ⟨by positivity, hj_pow.le⟩
        (by rw [hγj j]; exact hs_met (ν j)) (V (ν j)) (hV_fin (ν j))).2
      rw [hγj j] at hdj
      obtain ⟨d₂, hd₂0, hd₂⟩ := (hV_stab (ν j)).2 Φ K hΦ hΦ0 hK hjK hsupp
      linarith [hdj.unique hd₂]
    exact ⟨∫ P, J₂ (0, P) ∂W, ge_of_tendsto hlim2 hev_nn, hW_d2⟩

end MinimalEquidistribution
