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

/-! ### Main Theorem 2: `Proposition 4.8` (Optimal regularity of almost minimizing hypersurfaces) -/

/-- Elementary tangent-plane + Hausdorff dimension obstruction: on `(TorusN n, gFlat n)` (`n ≥ 3`),
a varifold `W` with local optimal hypersurface regularity on `A_T = torusExp n '' {3/4 < ‖z‖ < 3/2}`
cannot have support containing `torusExp n '' ({3/4 < ‖z‖ < 3/2} ∩ S_0)` where `S_0` is a union of
`≥ 3` distinct closed half-hyperplanes along an `(n - 2)`-dimensional linear subspace `L ≤ Eu n`. -/
theorem not_tripleJunction_subset_of_optimalRegularityIn {n : ℕ} (hn3 : 3 ≤ n)
    (W : Measure (Plane n (TorusN.toClosedManifold n)))
    (hreg : HasOptimalRegularityIn (TorusN.gFlat n)
      (TorusN.torusExp n '' {z : Eu n | (3 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 3 / 2}) W)
    (L : Submodule ℝ (Eu n)) (hL_dim : Module.finrank ℝ L = n - 2)
    (k : ℕ) (hk3 : 3 ≤ k) (v : Fin k → Eu n)
    (hv_notL : ∀ i, v i ∉ L)
    (hv_sep : ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → v i - t • v j ∉ L)
    (hsub : ∀ (i : Fin k) (w : Eu n) (t : ℝ), w ∈ L → 0 ≤ t →
      (3 / 4 : ℝ) < ‖w + t • v i‖ → ‖w + t • v i‖ < 3 / 2 →
      TorusN.torusExp n (w + t • v i) ∈ varifoldSupport W) :
    False := by
  let TMan := TorusN.toClosedManifold n
  let A_e : Set (Eu n) := {z : Eu n | (3 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 3 / 2}
  let A_T : Set TMan := TorusN.torusExp n '' A_e
  have hAT_open_t : A_T ⊆ TorusN.torusOpen n := by
    rintro _ ⟨z, hz, rfl⟩
    exact TorusN.torusExp_mem_torusOpen (by rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2])
  rcases hreg with ⟨Sing, hSing_sub, _, hSing_le7, hSing_ge8, hReg⟩
  -- **Claim A:** Every point `torusExp n w` with `w ∈ L ∩ A_e` MUST belong to `Sing`!
  have hL_in_Sing : ∀ w ∈ L, w ∈ A_e → TorusN.torusExp n w ∈ Sing := by
    intro w hwL hwA
    by_contra hnotS
    have hw_supp : TorusN.torusExp n w ∈ varifoldSupport W := by
      have h0 := hsub ⟨0, by omega⟩ w 0 hwL le_rfl (by simpa using hwA.1) (by simpa using hwA.2)
      simpa using h0
    obtain ⟨W_nb, φ, hWnb_open, hWnb_sub, hw_Wnb, hφ_sm, hφ_emb, hφ_imm, hsupp_eq, _⟩ :=
      hReg (TorusN.torusExp n w) ⟨⟨hw_supp, ⟨w, hwA, rfl⟩⟩, hnotS⟩
    have hw_rng : TorusN.torusExp n w ∈ range φ := by rw [← hsupp_eq]; exact ⟨hw_supp, hw_Wnb⟩
    rcases hw_rng with ⟨u₀, hu₀⟩
    -- Define `h := torusLog n ∘ φ : Eu (n - 1) → Eu n` (smooth near `u₀`, with `(n - 1)`-dim tangent plane `H`)!
    let h : Eu (n - 1) → Eu n := TorusN.torusLog n ∘ φ
    have hφ_in_AT : ∀ u, φ u ∈ A_T := fun u => by
      have h1 : φ u ∈ varifoldSupport W ∩ W_nb := by rw [hsupp_eq]; exact ⟨u, rfl⟩
      exact hWnb_sub h1.2
    have hh_md : MDifferentiableAt (𝓡 (n - 1)) (𝓡 n) h u₀ :=
      (((TorusN.contMDiffOn_torusLog n).contMDiffAt
        ((TorusN.isOpen_torusOpen n).mem_nhds (hAT_open_t (hφ_in_AT u₀)))).mdifferentiableAt (by simp)).comp
        u₀ (hφ_sm.mdifferentiable (by simp) u₀)
    have hh_diff : DifferentiableAt ℝ h u₀ := hh_md.differentiableAt
    let Dh : Eu (n - 1) →L[ℝ] Eu n := fderiv ℝ h u₀
    have hDh_inj : Function.Injective Dh := by
      have hc := mfderiv_comp u₀
        (((TorusN.contMDiffOn_torusLog n).contMDiffAt
          ((TorusN.isOpen_torusOpen n).mem_nhds (hAT_open_t (hφ_in_AT u₀)))).mdifferentiableAt (by simp))
        (hφ_sm.mdifferentiable (by simp) u₀)
      have hfe : mfderiv (𝓡 (n - 1)) (𝓡 n) h u₀ = Dh := mfderiv_eu hh_diff
      rw [← hfe, hc]
      have hlog_inj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (φ u₀)) := by
        intro a b hab
        have ha := TorusN.mfderiv_torusExp_comp_torusLog (hAT_open_t (hφ_in_AT u₀)) a
        have hb := TorusN.mfderiv_torusExp_comp_torusLog (hAT_open_t (hφ_in_AT u₀)) b
        change (a : Eu n) = (b : Eu n); rw [← ha, ← hb, hab]
      exact hlog_inj.comp (hφ_imm u₀)
    let H : Submodule ℝ (Eu n) := Dh.toLinearMap.range
    -- Coercivity of injective `Dh : Eu (n - 1) →L[ℝ] Eu n`: `∃ c > 0, ∀ u, c * ‖u‖ ≤ ‖Dh u‖`!
    have hex_c : ∃ c > 0, ∀ u : Eu (n - 1), c * ‖u‖ ≤ ‖Dh u‖ := by
      by_cases hdim0 : n - 1 = 0
      · omega
      · have hne : (Metric.sphere (0 : Eu (n - 1)) 1).Nonempty :=
          ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp [Metric.mem_sphere, PiLp.norm_single]⟩
        obtain ⟨u_m, hu_m, hmin⟩ := (isCompact_sphere (0 : Eu (n - 1)) 1).exists_isMinOn hne
          (Dh.continuous.norm.continuousOn)
        have hum_norm : ‖u_m‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_m
        have hc_pos : 0 < ‖Dh u_m‖ := norm_pos_iff.mpr fun h0 => by
          have : u_m = 0 := hDh_inj (by rw [h0, map_zero])
          rw [this, norm_zero] at hum_norm; norm_num at hum_norm
        refine ⟨‖Dh u_m‖, hc_pos, fun u => ?_⟩
        by_cases hu0 : u = 0
        · simp [hu0]
        · have h1 := hmin (show (‖u‖⁻¹ • u) ∈ Metric.sphere (0 : Eu (n - 1)) 1 by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu0)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)])
          change ‖Dh u_m‖ ≤ ‖Dh (‖u‖⁻¹ • u)‖ at h1
          have hu := norm_pos_iff.mpr hu0
          rwa [map_smul, norm_smul_of_nonneg (inv_pos.mpr hu).le, le_inv_mul_iff₀' hu] at h1
    rcases hex_c with ⟨c_dh, hc_dh, hDh_coerc⟩
    have hw6 : w ∈ Metric.ball (0 : Eu n) 6 := by rw [Metric.mem_ball, dist_zero_right]; linarith [hwA.2]
    have hhu₀ : h u₀ = w := by simp [h, hu₀, TorusN.torusLog_torusExp hw6]
    -- Key tangent lemma: any direction `d : Eu n` with `w + t • d ∈ range h` for all small `t > 0` lies in `H`!
    have hdir_in_H : ∀ d : Eu n, (∀ᶠ t : ℝ in 𝓝[>] 0, TorusN.torusExp n (w + t • d) ∈ varifoldSupport W) → d ∈ H := by
      intro d hd_ev
      have hnb_W : ∀ᶠ t : ℝ in 𝓝[>] 0, TorusN.torusExp n (w + t • d) ∈ W_nb := by
        have hc : ContinuousAt (fun t : ℝ => TorusN.torusExp n (w + t • d)) 0 :=
          ((TorusN.contMDiff_torusExp n).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
        have h0 : TorusN.torusExp n (w + (0 : ℝ) • d) = TorusN.torusExp n w := by simp
        exact (hc.eventually_mem (s := W_nb)
          (by simpa only [h0] using hWnb_open.mem_nhds hw_Wnb)).filter_mono nhdsWithin_le_nhds
      have hnb_6 : ∀ᶠ t : ℝ in 𝓝[>] 0, w + t • d ∈ Metric.ball (0 : Eu n) 6 := by
        have hc : ContinuousAt (fun t : ℝ => w + t • d) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        exact (hc.eventually_mem (s := Metric.ball (0 : Eu n) 6)
          (by simpa using Metric.isOpen_ball.mem_nhds hw6)).filter_mono nhdsWithin_le_nhds
      have hev_all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ u : Eu (n - 1), φ u = TorusN.torusExp n (w + t • d) ∧ h u = w + t • d := by
        filter_upwards [hd_ev, hnb_W, hnb_6] with t h1 h2 h3
        have hmem : TorusN.torusExp n (w + t • d) ∈ range φ := by rw [← hsupp_eq]; exact ⟨h1, h2⟩
        rcases hmem with ⟨u, hu⟩
        exact ⟨u, hu, by simp [h, hu, TorusN.torusLog_torusExp h3]⟩
      -- Pick a sequence `t_j → 0⁺` and `u_j` with `φ (u_j) = torusExp n (w + t_j • d)`!
      have ht_seq : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun j =>
            show 0 < (1 : ℝ) / ((j : ℝ) + 1) by positivity)
      obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (ht_seq.eventually hev_all)
      let t_s : ℕ → ℝ := fun j => 1 / (((j + J₀ : ℕ) : ℝ) + 1)
      have ht_pos : ∀ j, 0 < t_s j := fun j => by dsimp only [t_s]; positivity
      have ht_lim : Tendsto t_s atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat J₀)
      choose u_s hu_φ hu_h using fun j => hJ₀ (j + J₀) (Nat.le_add_left J₀ j)
      -- By `hφ_emb : Topology.IsEmbedding φ`, `φ (u_s j) → φ u₀` implies `u_s j → u₀`!
      have hφu_lim : Tendsto (fun j => φ (u_s j)) atTop (𝓝 (φ u₀)) := by
        simp_rw [hu_φ, hu₀]
        have hc : Continuous (fun t : ℝ => TorusN.torusExp n (w + t • d)) :=
          (TorusN.contMDiff_torusExp n).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
        simpa [Function.comp_def, t_s] using (hc.tendsto 0).comp ht_lim
      have hu_lim : Tendsto u_s atTop (𝓝 u₀) := hφ_emb.tendsto_nhds_iff.mpr hφu_lim
      -- Differentiability of `h` at `u₀` gives `‖h (u_s j) - h u₀ - Dh (u_s j - u₀)‖ = o(‖u_s j - u₀‖)`!
      have hlittle := hh_diff.hasFDerivAt.isLittleO
      have ho_c : ∀ᶠ j in atTop, ‖(t_s j) • d - Dh (u_s j - u₀)‖ ≤ (c_dh / 2) * ‖u_s j - u₀‖ := by
        have h1 := (hlittle.bound (by linarith : (0 : ℝ) < c_dh / 2))
        filter_upwards [hu_lim.eventually h1] with j hj
        have hsub_h : h (u_s j) - h u₀ = t_s j • d := by rw [hu_h j, hhu₀, add_sub_cancel_left]
        simpa [hsub_h] using hj
      -- Hence `‖u_s j - u₀‖ ≤ (2 / c_dh) * t_s j * ‖d‖` eventually, and `Dh ((t_s j)⁻¹ • (u_s j - u₀)) → d`!
      have hDh_lim : Tendsto (fun j => Dh ((t_s j)⁻¹ • (u_s j - u₀))) atTop (𝓝 d) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        let δ_o : ℝ := min (c_dh / 2) (ε * c_dh / (2 * (‖d‖ + 1)))
        have hδ_o : 0 < δ_o := lt_min (by positivity) (by positivity)
        filter_upwards [hu_lim.eventually (hlittle.bound hδ_o), ho_c] with j hj hco
        have hsub_h : h (u_s j) - h u₀ = t_s j • d := by rw [hu_h j, hhu₀, add_sub_cancel_left]
        have hj' : ‖t_s j • d - Dh (u_s j - u₀)‖ ≤ δ_o * ‖u_s j - u₀‖ := by simpa [hsub_h] using hj
        have htri : c_dh * ‖u_s j - u₀‖ - ‖t_s j • d‖ ≤ ‖t_s j • d - Dh (u_s j - u₀)‖ := by
          have h1 := norm_sub_norm_le (Dh (u_s j - u₀)) (t_s j • d)
          rw [norm_sub_rev] at h1
          linarith [hDh_coerc (u_s j - u₀)]
        have hu_bd : ‖u_s j - u₀‖ ≤ (2 / c_dh) * (t_s j * ‖d‖) := by
          have htn : ‖t_s j • d‖ = t_s j * ‖d‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos j)]
          rw [htn] at htri
          have h2 : (c_dh / 2) * ‖u_s j - u₀‖ ≤ t_s j * ‖d‖ := by linarith
          rw [div_mul_eq_mul_div, le_div_iff₀ hc_dh]; linarith
        rw [dist_eq_norm, norm_sub_rev, map_smul]
        have hdiv : ‖d - (t_s j)⁻¹ • Dh (u_s j - u₀)‖ = (t_s j)⁻¹ * ‖t_s j • d - Dh (u_s j - u₀)‖ := by
          rw [← norm_smul_of_nonneg (inv_pos.mpr (ht_pos j)).le, smul_sub,
            smul_smul, inv_mul_cancel₀ (ht_pos j).ne', one_smul]
        rw [hdiv]
        have hδ_le : δ_o ≤ ε * c_dh / (2 * (‖d‖ + 1)) := min_le_right _ _
        calc (t_s j)⁻¹ * ‖t_s j • d - Dh (u_s j - u₀)‖
            ≤ (t_s j)⁻¹ * (δ_o * ‖u_s j - u₀‖) := mul_le_mul_of_nonneg_left hj' (inv_pos.mpr (ht_pos j)).le
          _ ≤ (t_s j)⁻¹ * (δ_o * ((2 / c_dh) * (t_s j * ‖d‖))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_bd hδ_o.le) (inv_pos.mpr (ht_pos j)).le
          _ = δ_o * (2 / c_dh) * ‖d‖ := by field_simp [(ht_pos j).ne']
          _ ≤ (ε * c_dh / (2 * (‖d‖ + 1))) * (2 / c_dh) * ‖d‖ := by
              have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ_le (by positivity : 0 ≤ 2 / c_dh)) (norm_nonneg d)
              exact h1
          _ = ε * (‖d‖ / (‖d‖ + 1)) := by field_simp [hc_dh.ne', show ‖d‖ + 1 ≠ 0 by positivity]
          _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε
          _ = ε := mul_one _
      -- Since `H` is a finite-dimensional subspace of `Eu n`, it is closed!
      have hH_cl : IsClosed (H : Set (Eu n)) := Submodule.closed_of_finiteDimensional H
      exact hH_cl.mem_of_tendsto hDh_lim (Eventually.of_forall fun j => ⟨_, rfl⟩)
    -- Apply `hdir_in_H` to every `w' ∈ L` AND to every `v i` (`i : Fin k`)!
    have hL_le_H : L ≤ H := fun w' hw' => hdir_in_H w' (by
      have hnb_A : ∀ᶠ t : ℝ in 𝓝[>] 0, w + t • w' ∈ A_e := by
        have hc : ContinuousAt (fun t : ℝ => w + t • w') 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have hAe_open : IsOpen A_e :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        exact (hc.eventually_mem (s := A_e)
          (by simpa using hAe_open.mem_nhds hwA)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hnb_A] with t ht
      have h0 := hsub ⟨0, by omega⟩ (w + t • w') 0 (L.add_mem hwL (L.smul_mem t hw')) le_rfl
        (by simpa using ht.1) (by simpa using ht.2)
      simpa using h0)
    have hv_in_H : ∀ i : Fin k, v i ∈ H := fun i => hdir_in_H (v i) (by
      have hnb_A : ∀ᶠ t : ℝ in 𝓝[>] 0, w + t • v i ∈ A_e := by
        have hc : ContinuousAt (fun t : ℝ => w + t • v i) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        have hAe_open : IsOpen A_e :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        exact (hc.eventually_mem (s := A_e)
          (by simpa using hAe_open.mem_nhds hwA)).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hnb_A] with t ht_pos htA
      exact hsub i w t hwL ht_pos.le htA.1 htA.2)
    -- Now `L ≤ H`, `finrank L = n - 2`, `finrank H = n - 1`, so `H ∩ Lᗮ` has dimension `1`!
    -- Project `v 0, v 1, v 2` onto `H ∩ Lᗮ` and apply pigeonhole on sign!
    have hH_dim : Module.finrank ℝ H = n - 1 := by
      simpa [H] using LinearMap.finrank_range_of_inj (f := Dh.toLinearMap) hDh_inj
    have hproj_sub : ∀ x ∈ H, x - L.starProjection x ∈ H ⊓ Lᗮ := fun x hx =>
      ⟨H.sub_mem hx (hL_le_H (Submodule.coe_mem _)), Submodule.sub_starProjection_mem_orthogonal x⟩
    -- Since `L ≤ H`, `finrank (H ⊓ Lᗮ) = finrank H - finrank L = 1`!
    have hHL_dim : Module.finrank ℝ (H ⊓ Lᗮ : Submodule ℝ (Eu n)) = 1 := by
      have hsup : L ⊔ (H ⊓ Lᗮ) = H := by
        refine le_antisymm (sup_le hL_le_H inf_le_left) fun x hx => ?_
        have hsp : x = L.starProjection x + (x - L.starProjection x) := by abel
        rw [hsp]
        exact Submodule.add_mem_sup (Submodule.coe_mem _) (hproj_sub x hx)
      have hinf : L ⊓ (H ⊓ Lᗮ) = ⊥ := by
        rw [eq_bot_iff]; intro x ⟨hxL, _, hxO⟩
        have h0 : inner ℝ x x = 0 := (L.mem_orthogonal x).mp hxO x hxL
        exact inner_self_eq_zero.mp h0
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq L (H ⊓ Lᗮ)
      rw [hsup, hinf, finrank_bot, add_zero, hL_dim, hH_dim] at hadd
      omega
    -- Pick a basis vector `e_H` of the 1-dimensional space `H ⊓ Lᗮ`!
    let b1 := stdOrthonormalBasis ℝ (H ⊓ Lᗮ : Submodule ℝ (Eu n))
    let e_H : Eu n := (b1 ⟨0, by omega⟩ : Eu n)
    have heH_norm : ‖e_H‖ = 1 := by
      exact b1.norm_eq_one ⟨0, by omega⟩
    -- Every `v i` writes as `L.starProjection (v i) + c i • e_H` with `c i = inner e_H (v i - L.starProjection (v i)) ≠ 0`!
    let c_i : Fin k → ℝ := fun i => inner ℝ e_H (v i - L.starProjection (v i))
    have hv_decomp : ∀ i : Fin k, v i - L.starProjection (v i) = c_i i • e_H := fun i => by
      have hmem : v i - L.starProjection (v i) ∈ (H ⊓ Lᗮ : Submodule ℝ (Eu n)) := hproj_sub (v i) (hv_in_H i)
      have hsum := (b1.sum_repr ⟨v i - L.starProjection (v i), hmem⟩).symm
      have hval := congrArg Subtype.val hsum
      simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, OrthonormalBasis.repr_apply_apply] at hval
      -- Sum over `Fin (finrank (H ⊓ Lᗮ))` = single term at `⟨0, _⟩`!
      have huniq : ∀ j : Fin (Module.finrank ℝ (H ⊓ Lᗮ : Submodule ℝ (Eu n))), j = ⟨0, by omega⟩ := fun j =>
        Fin.ext (by omega)
      rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hne => (hne (huniq j)).elim) (fun h => (h (Finset.mem_univ _)).elim)] at hval
      exact hval
    have hc_ne : ∀ i : Fin k, c_i i ≠ 0 := fun i hc0 => hv_notL i (by
      have h1 := hv_decomp i
      rw [hc0, zero_smul, sub_eq_zero] at h1
      rw [h1]; exact Submodule.coe_mem _)
    -- Pigeonhole on the signs of `c_i 0, c_i 1, c_i 2`!
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    let i2 : Fin k := ⟨2, by omega⟩
    have hpair : ∃ i j : Fin k, i ≠ j ∧ 0 < c_i i / c_i j := by
      rcases lt_or_gt_of_ne (hc_ne i0) with h0 | h0 <;>
      rcases lt_or_gt_of_ne (hc_ne i1) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hc_ne i2) with h2 | h2
      · exact ⟨i0, i1, by simp [i0, i1], div_pos_of_neg_of_neg h0 h1⟩
      · exact ⟨i0, i1, by simp [i0, i1], div_pos_of_neg_of_neg h0 h1⟩
      · exact ⟨i0, i2, by simp [i0, i2], div_pos_of_neg_of_neg h0 h2⟩
      · exact ⟨i1, i2, by simp [i1, i2], div_pos h1 h2⟩
      · exact ⟨i1, i2, by simp [i1, i2], div_pos_of_neg_of_neg h1 h2⟩
      · exact ⟨i0, i2, by simp [i0, i2], div_pos h0 h2⟩
      · exact ⟨i0, i1, by simp [i0, i1], div_pos h0 h1⟩
      · exact ⟨i0, i1, by simp [i0, i1], div_pos h0 h1⟩
    rcases hpair with ⟨i, j, hij, ht_pos⟩
    apply hv_sep i j hij (c_i i / c_i j) ht_pos
    have heq : v i - (c_i i / c_i j) • v j =
        L.starProjection (v i) - (c_i i / c_i j) • L.starProjection (v j) := by
      have hi := hv_decomp i
      have hj := hv_decomp j
      have h1 : v i = L.starProjection (v i) + c_i i • e_H := eq_add_of_sub_eq' hi
      have h2 : v j = L.starProjection (v j) + c_i j • e_H := eq_add_of_sub_eq' hj
      conv_lhs => rw [h1, h2, smul_add, smul_smul, div_mul_cancel₀ _ (hc_ne j)]
      abel
    rw [heq]
    exact L.sub_mem (Submodule.coe_mem _) (L.smul_mem _ (Submodule.coe_mem _))
  -- **Claim B:** Derive contradiction with `n ≤ 7 → Sing = ∅` or `8 ≤ n → dimH (A_T.e '' Sing) ≤ n - 8`!
  let bL := stdOrthonormalBasis ℝ L
  let w₀ : Eu n := (bL ⟨0, by omega⟩ : Eu n)
  have hw₀_L : w₀ ∈ L := (bL ⟨0, by omega⟩).2
  have hw₀_norm : ‖w₀‖ = 1 := by
    exact bL.norm_eq_one ⟨0, by omega⟩
  have hw₀_A : w₀ ∈ A_e := ⟨by rw [hw₀_norm]; norm_num, by rw [hw₀_norm]; norm_num⟩
  by_cases hn7 : n ≤ 7
  · have hmem : TorusN.torusExp n w₀ ∈ Sing := hL_in_Sing w₀ hw₀_L hw₀_A
    rw [hSing_le7 hn7] at hmem
    exact hmem
  · have hn8 : 8 ≤ n := by omega
    -- Isometric embedding `ι_L : Eu (n - 2) →ₗᵢ[ℝ] Eu n` onto `L`!
    let ι_L : Eu (n - 2) →ₗᵢ[ℝ] Eu n :=
      { toLinearMap :=
          { toFun := fun u => ∑ i : Fin (n - 2), u.ofLp i • (bL (i.cast hL_dim.symm) : Eu n)
            map_add' := fun a b => by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              change (a.ofLp i + b.ofLp i) • _ = _; rw [add_smul]
            map_smul' := fun c a => by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              change (c * a.ofLp i) • _ = _; rw [mul_smul]; rfl }
        norm_map' := fun u => by
          have hsq : ‖∑ i : Fin (n - 2), u.ofLp i • (bL (i.cast hL_dim.symm) : Eu n)‖ ^ 2 = ‖u‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, sum_inner]
            simp_rw [inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
            have horth : ∀ i j : Fin (n - 2),
                inner ℝ (bL (i.cast hL_dim.symm) : Eu n) (bL (j.cast hL_dim.symm) : Eu n) =
                  if i = j then 1 else 0 := fun i j => by
              have h1 := orthonormal_iff_ite.mp bL.orthonormal (i.cast hL_dim.symm) (j.cast hL_dim.symm)
              simpa only [Submodule.coe_inner, Fin.cast_inj] using h1
            simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq]
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
    let u₀ : Eu (n - 2) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    let C_L : Set (Eu (n - 2)) := Metric.closedBall u₀ (1 / 16)
    have hCL_im_Sing : ∀ u ∈ C_L, TorusN.torusExp n (ι_L u) ∈ Sing := fun u hu => by
      have hu_n : ‖u - u₀‖ ≤ 1 / 16 := by simpa [C_L, Metric.mem_closedBall, dist_eq_norm] using hu
      have hu0_n : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
      have hι_n : ‖ι_L u‖ = ‖u‖ := ι_L.norm_map u
      have hlo : 1 - 1 / 16 ≤ ‖u‖ := by
        have := norm_sub_norm_le u₀ u; rw [norm_sub_rev] at this; linarith
      have hhi : ‖u‖ ≤ 1 + 1 / 16 := by linarith [norm_sub_norm_le u u₀]
      have hι_L : ι_L u ∈ L := by
        change (∑ i : Fin (n - 2), u.ofLp i • (bL (i.cast hL_dim.symm) : Eu n)) ∈ L
        exact L.sum_mem fun i _ => L.smul_mem _ (bL (i.cast hL_dim.symm)).2
      exact hL_in_Sing (ι_L u) hι_L ⟨by linarith, by linarith⟩
    -- Smooth left inverse `g_L := ι_L.adjoint ∘ torusLog n ∘ A_T.ρ : Eu A_T.N → Eu (n - 2)` on a neighborhood
    -- of the compact set `K_amb := A_T.e.1 '' (torusExp n '' (ι_L '' C_L))`!
    let A_T_amb := canonicalAmbient TMan
    let U_amb : Set (Eu A_T_amb.N) := A_T_amb.O ∩ A_T_amb.ρ ⁻¹' TorusN.torusOpen n
    have hUamb_open : IsOpen U_amb :=
      A_T_amb.smooth.continuousOn.isOpen_inter_preimage A_T_amb.isOpen (TorusN.isOpen_torusOpen n)
    let g_L : Eu A_T_amb.N → Eu (n - 2) := fun z =>
      ι_L.toContinuousLinearMap.adjoint (TorusN.torusLog n (A_T_amb.ρ z))
    have hgL_c1 : ContDiffOn ℝ 1 g_L U_amb := by
      have hmd : ContMDiffOn (𝓡 A_T_amb.N) (𝓡 (n - 2)) ∞ g_L U_amb :=
        ι_L.toContinuousLinearMap.adjoint.contDiff.contMDiff.comp_contMDiffOn
          ((TorusN.contMDiffOn_torusLog n).comp (A_T_amb.smooth.mono inter_subset_left) fun _ hz => hz.2)
      exact ((contMDiffOn_iff_contDiffOn (f := g_L)).1 hmd).of_le (by simp)
    let f_L : Eu (n - 2) → Eu A_T_amb.N := fun u => A_T_amb.e.1 (TorusN.torusExp n (ι_L u))
    have hgL_fL : ∀ u ∈ C_L, g_L (f_L u) = u := fun u hu => by
      have hu_n : ‖u - u₀‖ ≤ 1 / 16 := by simpa [C_L, Metric.mem_closedBall, dist_eq_norm] using hu
      have hu0_n : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
      have hι6 : ι_L u ∈ Metric.ball (0 : Eu n) 6 := by
        rw [Metric.mem_ball, dist_zero_right, ι_L.norm_map]; linarith [norm_sub_norm_le u u₀]
      simp only [g_L, f_L, A_T_amb.retract, TorusN.torusLog_torusExp hι6]
      apply ext_inner_right ℝ; intro v
      rw [ContinuousLinearMap.adjoint_inner_left]; exact ι_L.inner_map_map u v
    -- Cover the compact set `f_L '' C_L ⊆ U_amb` by finitely many balls on which `g_L` is Lipschitz!
    have hfL_comp : IsCompact (f_L '' C_L) :=
      (isCompact_closedBall u₀ (1 / 16)).image
        (A_T_amb.e.2.1.continuous.comp ((TorusN.contMDiff_torusExp n).continuous.comp ι_L.continuous))
    have hfL_sub_U : f_L '' C_L ⊆ U_amb := by
      rintro _ ⟨u, hu, rfl⟩
      have hu_n : ‖u - u₀‖ ≤ 1 / 16 := by simpa [C_L, Metric.mem_closedBall, dist_eq_norm] using hu
      have hu0_n : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
      have hι6 : ι_L u ∈ Metric.ball (0 : Eu n) 6 := by
        rw [Metric.mem_ball, dist_zero_right, ι_L.norm_map]; linarith [norm_sub_norm_le u u₀]
      exact ⟨A_T_amb.subset_O (A_T_amb.range_subset ⟨_, rfl⟩),
        by simpa [f_L, A_T_amb.retract] using TorusN.torusExp_mem_torusOpen hι6⟩
    have hloc_lip : ∀ z ∈ f_L '' C_L, ∃ r > 0, ∃ C : NNReal, LipschitzOnWith C g_L (Metric.ball z r) := by
      intro z hz
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUamb_open z (hfL_sub_U hz)
      have hder_cont : ContinuousOn (fun w => ‖fderiv ℝ g_L w‖) (Metric.closedBall z (r / 2)) := by
        exact ((hgL_c1.continuousOn_fderiv_of_isOpen hUamb_open le_rfl).mono
          ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)).norm
      obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall z (r / 2)).exists_bound_of_continuousOn hder_cont
      let C : NNReal := ⟨max C₀ 0, le_max_right _ _⟩
      refine ⟨r / 2, half_pos hr, C, Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
        (fun w hw => (hgL_c1.contDiffAt (hUamb_open.mem_nhds
          (hball (Metric.ball_subset_ball (by linarith) hw)))).differentiableAt one_ne_zero)
        (fun w hw => by
          have h1 := hC₀ w (Metric.ball_subset_closedBall hw)
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
          exact h1.trans (le_max_left C₀ 0))
        (convex_ball z (r / 2))⟩
    choose r hr C hlip using hloc_lip
    obtain ⟨F_fin, hF_cov⟩ := hfL_comp.elim_finite_subcover
      (fun p : f_L '' C_L => Metric.ball p.1 (r p.1 p.2))
      (fun _ => Metric.isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr z hz)⟩)
    have hCL_sub : C_L ⊆ ⋃ p ∈ F_fin, g_L '' ((f_L '' C_L) ∩ Metric.ball p.1 (r p.1 p.2)) := by
      intro u hu
      obtain ⟨p, hpF, hfp⟩ := mem_iUnion₂.mp (hF_cov ⟨u, hu, rfl⟩)
      exact mem_iUnion₂.mpr ⟨p, hpF, f_L u, ⟨⟨u, hu, rfl⟩, hfp⟩, hgL_fL u hu⟩
    have hdim_CL : dimH C_L = ((n - 2 : ℕ) : ℝ≥0∞) := by
      have hne_int : (interior C_L).Nonempty :=
        ⟨u₀, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))⟩
      simpa using Real.dimH_of_nonempty_interior hne_int
    have hdim_le : ((n - 2 : ℕ) : ℝ≥0∞) ≤ ((n - 8 : ℕ) : ℝ≥0∞) := by
      calc ((n - 2 : ℕ) : ℝ≥0∞) = dimH C_L := hdim_CL.symm
        _ ≤ dimH (⋃ p ∈ F_fin, g_L '' ((f_L '' C_L) ∩ Metric.ball p.1 (r p.1 p.2))) := dimH_mono hCL_sub
        _ = ⨆ p : F_fin, dimH (g_L '' ((f_L '' C_L) ∩ Metric.ball p.1.1 (r p.1.1 p.1.2))) := by
            have h1 : (⋃ p ∈ F_fin, g_L '' ((f_L '' C_L) ∩ Metric.ball p.1 (r p.1 p.2))) =
                ⋃ p : F_fin, g_L '' ((f_L '' C_L) ∩ Metric.ball p.1.1 (r p.1.1 p.1.2)) := by
              exact (Set.iUnion_subtype (fun p : f_L '' C_L => p ∈ F_fin)
                (fun p => g_L '' ((f_L '' C_L) ∩ Metric.ball p.1.1 (r p.1.1 p.1.2)))).symm
            rw [h1, dimH_iUnion]
        _ ≤ ((n - 8 : ℕ) : ℝ≥0∞) := iSup_le fun p => by
            calc dimH (g_L '' ((f_L '' C_L) ∩ Metric.ball p.1.1 (r p.1.1 p.1.2)))
                ≤ dimH ((f_L '' C_L) ∩ Metric.ball p.1.1 (r p.1.1 p.1.2)) :=
                  ((hlip p.1.1 p.1.2).mono (inter_subset_right (s := f_L '' C_L))).dimH_image_le
              _ ≤ dimH (A_T_amb.e.1 '' Sing) :=
                  dimH_mono (inter_subset_left.trans (by rintro _ ⟨u, hu, rfl⟩; exact ⟨_, hCL_im_Sing u hu, rfl⟩))
              _ ≤ ((n - 8 : ℕ) : ℝ≥0∞) := hSing_ge8 hn8
    have hnat : n - 2 ≤ n - 8 := by exact_mod_cast hdim_le
    omega

end MinimalEquidistribution
