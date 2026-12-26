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

/-! ### Part 3: Optimal Regularity of Almost-Minimizing Hypersurfaces (`Proposition 4.8`) and `Lemma 2.1 (E)` -/

set_option maxHeartbeats 800000 in
/-- Near `0`, any smooth open-embedding chart `ψ : Eu n → M` orthonormal at `0` (`ψ 0 = x`,
`g_x(dψ_0 u, dψ_0 v) = ⟨u, v⟩`) satisfies `(1 - ε) ‖w‖ ≤ d_g(x, ψ w) ≤ (1 + ε) ‖w‖` for
`‖w‖ < δ`, and `geodesicBall g x ((1 - ε) * σ) ⊆ ψ '' Metric.ball 0 σ ⊆ geodesicBall g x ((1 + ε) * σ)`
for every `0 < σ < δ`. -/
theorem riemDist_near_orthonormal_chart {n : ℕ} {M : ClosedManifold n} [ConnectedSpace M]
    (g : SymTensor n M) (hg : g ∈ Met n M) (x : M)
    {ψ : Eu n → M} (hψ_sm : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    (hψ_0 : ψ 0 = x)
    (hψ_iso : ∀ u v : Eu n,
      g.1 (ψ 0) (mfderiv (𝓡 n) (𝓡 n) ψ 0 u) (mfderiv (𝓡 n) (𝓡 n) ψ 0 v) = inner ℝ u v)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ δ > 0,
      (∀ w : Eu n, ‖w‖ < δ →
        (1 - ε) * ‖w‖ ≤ (riemDist g x (ψ w)).toReal ∧
        (riemDist g x (ψ w)).toReal ≤ (1 + ε) * ‖w‖) ∧
      (∀ σ : ℝ, 0 < σ → σ < δ →
        geodesicBall g x ((1 - ε) * σ) ⊆ ψ '' Metric.ball (0 : Eu n) σ ∧
        ψ '' Metric.ball (0 : Eu n) σ ⊆ geodesicBall g x ((1 + ε) * σ)) := by
  let c := chartAt (Eu n) x
  let ψ_c : Eu n → Eu n := c ∘ ψ
  have hψc_cd : ContDiffAt ℝ ∞ ψ_c 0 := by
    have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ ψ_c 0 :=
      (contMDiffOn_chart.contMDiffAt (by rw [hψ_0]; exact c.open_source.mem_nhds (mem_chart_source (Eu n) x))).comp
        0 hψ_sm.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.mp h1
  have hD_cont : ContinuousAt (fderiv ℝ ψ_c) 0 := (hψc_cd.fderiv_right (m := 0) (by simp)).continuousAt
  have hg_cont : ContinuousAt (fun w : Eu n => SymTensor.coord g x (ψ_c w)) 0 := by
    have h1 : ContinuousAt (SymTensor.coord g x) (c x) :=
      (((isRep_symTensor (n := n) (M := M)).smooth g x).contDiffAt
        (c.open_target.mem_nhds (c.map_source (mem_chart_source (Eu n) x)))).continuousAt
    exact h1.comp_of_eq hψc_cd.continuousAt (by simp [ψ_c, hψ_0])
  let H : Eu n → Bil n := fun w =>
    (SymTensor.coord g x (ψ_c w)).bilinearComp (fderiv ℝ ψ_c w) (fderiv ℝ ψ_c w)
  have hH_cont : ContinuousAt H 0 := by
    have h1 : ContinuousAt (fun w => (SymTensor.coord g x (ψ_c w)).comp (fderiv ℝ ψ_c w)) 0 :=
      hg_cont.clm_comp hD_cont
    let flipL := (ContinuousLinearMap.compL ℝ (Eu n) (Eu n) ℝ).flip
    have h2 : ContinuousAt (fun w => flipL (fderiv ℝ ψ_c w)) 0 :=
      flipL.continuous.continuousAt.comp hD_cont
    exact (h2.clm_comp h1).congr (Eventually.of_forall fun w => by ext u v; rfl)
  -- For `w` in an open ball `Metric.ball 0 δ₁` where `ψ w ∈ c.source`, `H w u v = g.1 (ψ w) (dψ_w u) (dψ_w v)`!
  obtain ⟨δ₁, hδ₁, hδ₁_src⟩ := Metric.mem_nhds_iff.mp
    ((hψ_sm.continuous.continuousAt (x := (0 : Eu n)))
      (by rw [hψ_0]; exact c.open_source.mem_nhds (mem_chart_source (Eu n) x)))
  have hH_apply : ∀ w : Eu n, ‖w‖ < δ₁ → ∀ u v : Eu n,
      H w u v = g.1 (ψ w) (mfderiv (𝓡 n) (𝓡 n) ψ w u) (mfderiv (𝓡 n) (𝓡 n) ψ w v) := by
    intro w hw u v
    have hw_src : ψ w ∈ c.source := hδ₁_src (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have hd_c : MDifferentiableAt (𝓡 n) (𝓡 n) c (ψ w) :=
      (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hw_src)).mdifferentiableAt
        (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    have hd_csym : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm (ψ_c w) :=
      (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hw_src))).mdifferentiableAt
        (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    have hd_ψ : MDifferentiableAt (𝓡 n) (𝓡 n) ψ w := hψ_sm.mdifferentiable (by simp) w
    have hfe : mfderiv (𝓡 n) (𝓡 n) ψ_c w = fderiv ℝ ψ_c w :=
      mfderiv_eu (hd_c.comp w hd_ψ).differentiableAt
    have hev : (c.symm ∘ ψ_c) =ᶠ[𝓝 w] ψ := by
      filter_upwards [(hψ_sm.continuous.continuousAt (x := w)) (c.open_source.mem_nhds hw_src)] with z hz
      exact c.left_inv hz
    have hcomp := mfderiv_comp w hd_csym (hd_c.comp w hd_ψ)
    rw [hev.mfderiv_eq] at hcomp
    have hcast : ∀ (y₁ y₂ : M) (h : y₁ = y₂) (a : TangentSpace (𝓡 n) y₁),
        (tangentSpaceCast (𝓡 n) y₁ y₂ a : Eu n) = (a : Eu n) := by rintro _ _ rfl _; rfl
    have hvec : ∀ a : Eu n,
        (mfderiv (𝓡 n) (𝓡 n) ψ w a : Eu n) = (chartD x (ψ_c w) (fderiv ℝ ψ_c w a) : Eu n) := fun a => by
      have h1 := congrArg (fun T : Eu n →L[ℝ] TangentSpace (𝓡 n) (c.symm (ψ_c w)) => (T a : Eu n)) hcomp
      change (tangentSpaceCast (𝓡 n) _ _ (mfderiv (𝓡 n) (𝓡 n) ψ w a) : Eu n) = _ at h1
      have h2 := (hcast (ψ w) (c.symm (ψ_c w)) (c.left_inv hw_src).symm
        (mfderiv (𝓡 n) (𝓡 n) ψ w a)).symm.trans h1
      change _ = (chartD x (ψ_c w)) ((mfderiv (𝓡 n) (𝓡 n) ψ_c w : Eu n →L[ℝ] Eu n) a) at h2
      exact h2.trans (congrArg (fun T : Eu n →L[ℝ] Eu n => (chartD x (ψ_c w) (T a) : Eu n)) hfe)
    have haux : ∀ (y : M) (hy : y = ψ w) (a b : TangentSpace (𝓡 n) y) (a' b' : TangentSpace (𝓡 n) (ψ w)),
        (a : Eu n) = (a' : Eu n) → (b : Eu n) = (b' : Eu n) →
        g.1 y a b = g.1 (ψ w) a' b' := by
      rintro _ rfl a b a' b' ha hb; have ha' : a = a' := ha; have hb' : b = b' := hb; rw [ha', hb']
    exact haux (c.symm (ψ_c w)) (c.left_inv hw_src) _ _ _ _ (hvec u).symm (hvec v).symm
  let I_eu : Bil n := innerSL ℝ (E := Eu n)
  have hH0 : H 0 = I_eu := by
    ext u v; rw [hH_apply 0 (by simpa using hδ₁), hψ_iso]; rfl
  obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.mp hH_cont ε hε0
  let δ₀ : ℝ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  have hbilip : ∀ w : Eu n, ‖w‖ < δ₀ → ∀ u : Eu n,
      (1 - ε) ^ 2 * ‖u‖ ^ 2 ≤ g.1 (ψ w) (mfderiv (𝓡 n) (𝓡 n) ψ w u) (mfderiv (𝓡 n) (𝓡 n) ψ w u) ∧
      g.1 (ψ w) (mfderiv (𝓡 n) (𝓡 n) ψ w u) (mfderiv (𝓡 n) (𝓡 n) ψ w u) ≤ (1 + ε) ^ 2 * ‖u‖ ^ 2 := by
    intro w hw u
    have hw1 : ‖w‖ < δ₁ := hw.trans_le (min_le_left _ _)
    have hw2 : ‖w‖ < δ₂ := hw.trans_le (min_le_right _ _)
    rw [← hH_apply w hw1 u u]
    have hdist : ‖H w - I_eu‖ < ε := by
      have h1 : dist (H w) (H 0) < ε := hδ₂_bd (by rw [dist_zero_right]; exact hw2)
      rwa [dist_eq_norm, hH0] at h1
    have hdiff : |H w u u - ‖u‖ ^ 2| ≤ ‖H w - I_eu‖ * ‖u‖ ^ 2 := by
      have h1 : H w u u - ‖u‖ ^ 2 = (H w - I_eu) u u := by
        change H w u u - ‖u‖ ^ 2 = H w u u - inner ℝ u u
        rw [real_inner_self_eq_norm_sq]
      rw [h1, ← Real.norm_eq_abs]
      calc ‖(H w - I_eu) u u‖ ≤ ‖H w - I_eu‖ * ‖u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm₂ _ u u
        _ = ‖H w - I_eu‖ * ‖u‖ ^ 2 := by ring
    have habs := abs_le.mp (hdiff.trans (mul_le_mul_of_nonneg_right hdist.le (sq_nonneg _)))
    constructor <;> nlinarith [sq_nonneg ‖u‖, sq_nonneg ε]
  -- Core segment lower bound: for any `C^1` curve `γ` from `x` with `γ([0, t₁]) ⊆ ψ '' B(0, δ₀)`,
  -- `(1 - ε) * ‖invFun ψ (γ t₁)‖ ≤ pathLength g γ`!
  let ψInv : M → Eu n := Function.invFun ψ
  have hψInv_eq : ∀ z : Eu n, ψInv (ψ z) = z := fun z => Function.leftInverse_invFun hψ_emb.injective z
  have hψInv_on : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψInv (range ψ) :=
    contMDiffOn_invFun_of_openEmbedding hψ_sm hψ_emb hψ_inj
  have hseg : ∀ (γ : ℝ → M), ContMDiff 𝓘(ℝ) (𝓡 n) 1 γ → γ 0 = x →
      ∀ t₁ ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc (0 : ℝ) t₁, γ t ∈ ψ '' Metric.ball (0 : Eu n) δ₀) →
        ENNReal.ofReal ((1 - ε) * ‖ψInv (γ t₁)‖) ≤ pathLength g γ := by
    intro γ hγ hγ0 t₁ ht₁ hsub
    let η : ℝ → Eu n := ψInv ∘ γ
    let O_t : Set ℝ := γ ⁻¹' (ψ '' Metric.ball (0 : Eu n) δ₀)
    have hOt_open : IsOpen O_t := (hψ_emb.isOpenMap _ Metric.isOpen_ball).preimage hγ.continuous
    have hIcc_Ot : Icc (0 : ℝ) t₁ ⊆ O_t := hsub
    have hη_c1 : ContDiffOn ℝ 1 η O_t := by
      have h1 : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 η O_t :=
        (hψInv_on.of_le (by simp)).comp hγ.contMDiffOn fun t ht => by
          rcases ht with ⟨z, _, hz⟩; exact ⟨z, hz⟩
      exact (contMDiffOn_iff_contDiffOn (f := η)).1 h1
    have hη_deriv : ∀ t ∈ Icc (0 : ℝ) t₁, HasDerivAt η (deriv η t) t := fun t ht =>
      ((hη_c1.contDiffAt (hOt_open.mem_nhds (hIcc_Ot ht))).differentiableAt (by simp)).hasDerivAt
    have hη_cont_d : ContinuousOn (deriv η) (Icc (0 : ℝ) t₁) := by
      have h1 := (hη_c1.continuousOn_derivWithin hOt_open.uniqueDiffOn le_rfl).mono hIcc_Ot
      exact h1.congr fun t ht => (derivWithin_of_isOpen hOt_open (hIcc_Ot ht)).symm
    have hspd_lb : ∀ t ∈ Icc (0 : ℝ) t₁,
        (1 - ε) * ‖deriv η t‖ ≤
          Real.sqrt (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)) := by
      intro t ht
      rcases hsub t ht with ⟨z, hz_ball, hγz⟩
      have hz_norm : ‖z‖ < δ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
      have hηt : η t = z := by simp [η, ← hγz, hψInv_eq]
      have hγ_eq : γ =ᶠ[𝓝 t] ψ ∘ η := by
        filter_upwards [hOt_open.mem_nhds (hIcc_Ot ht)] with s hs
        rcases hs with ⟨zs, _, hzs⟩
        simp [η, ← hzs, hψInv_eq]
      have hd_η : MDifferentiableAt 𝓘(ℝ) (𝓡 n) η t := (hη_deriv t ht).differentiableAt.mdifferentiableAt
      have hchain : mfderiv 𝓘(ℝ) (𝓡 n) γ t 1 = mfderiv (𝓡 n) (𝓡 n) ψ (η t) (deriv η t) := by
        rw [hγ_eq.mfderiv_eq, mfderiv_comp t (hψ_sm.mdifferentiable (by simp) (η t)) hd_η]
        have h1 : mfderiv 𝓘(ℝ) (𝓡 n) η t (1 : ℝ) = deriv η t := by
          have hmfd := (hη_deriv t ht).hasFDerivAt.hasMFDerivAt.mfderiv
          rw [hmfd]
          exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ (deriv η t)
        change mfderiv (𝓡 n) (𝓡 n) ψ (η t) (mfderiv 𝓘(ℝ) (𝓡 n) η t 1) = _
        exact congrArg (mfderiv (𝓡 n) (𝓡 n) ψ (η t)) h1
      have hpt : γ t = ψ (η t) := by rw [← hγz, hηt]
      have hbil := (hbilip (η t) (by rwa [hηt]) (deriv η t)).1
      have hgeq : g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) =
          g.1 (ψ (η t)) (mfderiv (𝓡 n) (𝓡 n) ψ (η t) (deriv η t))
            (mfderiv (𝓡 n) (𝓡 n) ψ (η t) (deriv η t)) := by
        have haux : ∀ (q : M) (hq : q = ψ (η t)) (a : TangentSpace (𝓡 n) q),
            (a : Eu n) = (mfderiv (𝓡 n) (𝓡 n) ψ (η t) (deriv η t) : Eu n) →
            g.1 q a a = g.1 (ψ (η t)) (mfderiv (𝓡 n) (𝓡 n) ψ (η t) (deriv η t))
              (mfderiv (𝓡 n) (𝓡 n) ψ (η t) (deriv η t)) := by
          rintro _ rfl a ha; have ha' : a = _ := ha; rw [ha']
        exact haux (γ t) hpt (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (by rw [hchain])
      rw [hgeq]
      have hsq := Real.sqrt_le_sqrt hbil
      rwa [← mul_pow, Real.sqrt_sq (by nlinarith [norm_nonneg (deriv η t)])] at hsq
    have hftc : ∫ t in (0 : ℝ)..t₁, deriv η t = η t₁ - η 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hη_deriv t (by rwa [uIcc_of_le ht₁.1] at ht))
        (hη_cont_d.intervalIntegrable_of_Icc ht₁.1)
    have hη0 : η 0 = 0 := by simp [η, hγ0, ← hψ_0, hψInv_eq]
    have hnorm_le : ‖η t₁‖ ≤ ∫ t in (0 : ℝ)..t₁, ‖deriv η t‖ := by
      calc ‖η t₁‖ = ‖η t₁ - η 0‖ := by rw [hη0, sub_zero]
        _ = ‖∫ t in (0 : ℝ)..t₁, deriv η t‖ := by rw [hftc]
        _ ≤ ∫ t in (0 : ℝ)..t₁, ‖deriv η t‖ := intervalIntegral.norm_integral_le_integral_norm ht₁.1
    have hlint : ENNReal.ofReal ((1 - ε) * ∫ t in (0 : ℝ)..t₁, ‖deriv η t‖) ≤
        ∫⁻ t in Icc (0 : ℝ) t₁, ENNReal.ofReal (Real.sqrt
          (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1))) := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le ht₁.1,
        ofReal_integral_eq_lintegral_ofReal
          (((hη_cont_d.norm.const_mul (1 - ε)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall fun t => mul_nonneg (by linarith) (norm_nonneg _))]
      rw [← MeasureTheory.setLIntegral_congr Ioc_ae_eq_Icc]
      exact setLIntegral_mono' measurableSet_Ioc fun t ht =>
        ENNReal.ofReal_le_ofReal (hspd_lb t (Ioc_subset_Icc_self ht))
    unfold pathLength
    calc ENNReal.ofReal ((1 - ε) * ‖η t₁‖)
        ≤ ENNReal.ofReal ((1 - ε) * ∫ t in (0 : ℝ)..t₁, ‖deriv η t‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnorm_le (by linarith))
      _ ≤ ∫⁻ t in Icc (0 : ℝ) t₁, ENNReal.ofReal (Real.sqrt
            (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1))) := hlint
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
            (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1))) :=
          lintegral_mono_set (Icc_subset_Icc_right ht₁.2)
  -- Exit-time lemma: if a `C^1` path `γ` from `x` exits `ψ '' Metric.ball 0 R` (`0 < R < δ₀`),
  -- then `ENNReal.ofReal ((1 - ε) * R) ≤ pathLength g γ`!
  have hexit : ∀ (R : ℝ), 0 < R → R < δ₀ → ∀ (γ : ℝ → M), ContMDiff 𝓘(ℝ) (𝓡 n) 1 γ → γ 0 = x →
      (∃ t ∈ Icc (0 : ℝ) 1, γ t ∉ ψ '' Metric.ball (0 : Eu n) R) →
        ENNReal.ofReal ((1 - ε) * R) ≤ pathLength g γ := by
    intro R hR_pos hR_lt γ hγ hγ0 hex
    let U_R : Set M := ψ '' Metric.ball (0 : Eu n) R
    have hU_R_open : IsOpen U_R := hψ_emb.isOpenMap _ Metric.isOpen_ball
    let S_exit : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ U_R}
    have hS_ne : S_exit.Nonempty := hex
    have hS_bdd : BddBelow S_exit := ⟨0, fun _ ht => ht.1.1⟩
    let t₁ : ℝ := sInf S_exit
    have ht₁_mem : t₁ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨le_csInf hS_ne fun _ ht => ht.1.1, ?_⟩
      rcases hS_ne with ⟨t', ht'⟩
      exact (csInf_le hS_bdd ht').trans ht'.1.2
    have hS_closed : IsClosed S_exit :=
      isClosed_Icc.inter (hU_R_open.isClosed_compl.preimage hγ.continuous)
    have ht₁_in : t₁ ∈ S_exit := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₁_pos : 0 < t₁ := by
      rcases ht₁_mem.1.eq_or_lt with h0 | hpos
      · exfalso; exact ht₁_in.2 (h0 ▸ ⟨0, by simp [Metric.mem_ball, hR_pos], by rw [hψ_0, hγ0]⟩)
      · exact hpos
    have hpre_in : ∀ t ∈ Ico (0 : ℝ) t₁, γ t ∈ U_R := fun t ht => by
      by_contra hnot
      exact not_lt.mpr (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.2⟩, hnot⟩) ht.2
    have hγt₁_cl : γ t₁ ∈ ψ '' Metric.closedBall (0 : Eu n) R := by
      have hcl : IsClosed (ψ '' Metric.closedBall (0 : Eu n) R) :=
        ((isCompact_closedBall (0 : Eu n) R).image hψ_sm.continuous).isClosed
      have htend : Tendsto (fun k : ℕ => γ (t₁ - t₁ / ((k : ℝ) + 2))) atTop (𝓝 (γ t₁)) := by
        have ht : Tendsto (fun k : ℕ => t₁ - t₁ / ((k : ℝ) + 2)) atTop (𝓝 t₁) := by
          have h0 : Tendsto (fun k : ℕ => t₁ / ((k : ℝ) + 2)) atTop (𝓝 0) := by
            have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul t₁
            rw [mul_zero] at h1
            refine h1.congr fun k => ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]; ring_nf
          simpa using tendsto_const_nhds.sub h0
        exact (hγ.continuous.tendsto t₁).comp ht
      refine hcl.mem_of_tendsto htend (Eventually.of_forall fun k => ?_)
      have hdiv_pos : 0 < t₁ / ((k : ℝ) + 2) := by positivity
      have hdiv_le : t₁ / ((k : ℝ) + 2) ≤ t₁ := div_le_self ht₁_pos.le (by linarith)
      rcases hpre_in (t₁ - t₁ / ((k : ℝ) + 2)) ⟨sub_nonneg.mpr hdiv_le, sub_lt_self _ hdiv_pos⟩ with ⟨z, hz, hz_eq⟩
      exact ⟨z, Metric.ball_subset_closedBall hz, hz_eq⟩
    rcases hγt₁_cl with ⟨z₁, hz₁_cl, hγt₁_eq⟩
    have hz₁_norm : ‖z₁‖ = R := by
      have hle : ‖z₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₁_cl
      have hge : R ≤ ‖z₁‖ := by
        by_contra hlt; push Not at hlt
        exact ht₁_in.2 ⟨z₁, by simpa [Metric.mem_ball, dist_zero_right] using hlt, hγt₁_eq⟩
      exact le_antisymm hle hge
    have hsub_t₁ : ∀ t ∈ Icc (0 : ℝ) t₁, γ t ∈ ψ '' Metric.ball (0 : Eu n) δ₀ := fun t ht => by
      rcases ht.2.eq_or_lt with rfl | hlt
      · exact ⟨z₁, by simpa [Metric.mem_ball, dist_zero_right, hz₁_norm] using hR_lt, hγt₁_eq⟩
      · rcases hpre_in t ⟨ht.1, hlt⟩ with ⟨z, hz, hz_eq⟩
        exact ⟨z, Metric.ball_subset_ball hR_lt.le hz, hz_eq⟩
    have h1 := hseg γ hγ hγ0 t₁ ht₁_mem hsub_t₁
    have hηt₁ : ‖ψInv (γ t₁)‖ = R := by rw [← hγt₁_eq, hψInv_eq, hz₁_norm]
    rwa [hηt₁] at h1
  -- Assemble both conclusions for `δ := δ₀ / 2`!
  refine ⟨δ₀ / 2, half_pos hδ₀, ?_, ?_⟩
  · intro w hw
    have hw0 : ‖w‖ < δ₀ := by linarith
    have hne_top : riemDist g x (ψ w) ≠ ⊤ := riemDist_ne_top g x (ψ w)
    constructor
    · rw [← ENNReal.ofReal_le_iff_le_toReal hne_top]
      unfold riemDist
      refine le_iInf fun γ => le_iInf fun ⟨hγ, hγ0, hγ1⟩ => ?_
      let R : ℝ := 3 * δ₀ / 4
      by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ψ '' Metric.ball (0 : Eu n) R
      · have h1 := hseg γ hγ hγ0 1 ⟨zero_le_one, le_rfl⟩ fun t ht => by
          rcases hall t ht with ⟨z, hz, hze⟩
          exact ⟨z, Metric.ball_subset_ball (by dsimp only [R]; linarith) hz, hze⟩
        rwa [hγ1, hψInv_eq] at h1
      · push Not at hall
        exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by dsimp only [R]; linarith) (by linarith))).trans
          (hexit R (by dsimp only [R]; linarith) (by dsimp only [R]; linarith) γ hγ hγ0 hall)
    · let γ : ℝ → M := fun t => ψ (t • w)
      have hγ : ContMDiff 𝓘(ℝ) (𝓡 n) 1 γ :=
        (hψ_sm.of_le (by simp)).comp (contDiff_id.smul contDiff_const).contMDiff
      have hle_len : riemDist g x (ψ w) ≤ pathLength g γ :=
        iInf_le_of_le γ (iInf_le_of_le ⟨hγ, by simp [γ, hψ_0], by simp [γ]⟩ le_rfl)
      have hlen_le : pathLength g γ ≤ ENNReal.ofReal ((1 + ε) * ‖w‖) := by
        unfold pathLength
        have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
            ENNReal.ofReal (Real.sqrt (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1))) ≤
              ENNReal.ofReal ((1 + ε) * ‖w‖) := fun t ht => by
          have htw : ‖t • w‖ < δ₀ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt hw0
          have hchain : mfderiv 𝓘(ℝ) (𝓡 n) γ t 1 = mfderiv (𝓡 n) (𝓡 n) ψ (t • w) w := by
            have hd : HasDerivAt (fun s : ℝ => s • w) w t := by simpa using (hasDerivAt_id t).smul_const w
            have h1 := mfderiv_comp t (hψ_sm.mdifferentiable (by simp) (t • w)) hd.differentiableAt.mdifferentiableAt
            have h2 : mfderiv 𝓘(ℝ) (𝓡 n) (fun s : ℝ => s • w) t (1 : ℝ) = w := by
              have hmfd := hd.hasFDerivAt.hasMFDerivAt.mfderiv
              rw [hmfd]
              exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ w
            have h3 := congrArg (fun T : ℝ →L[ℝ] TangentSpace (𝓡 n) (γ t) => T (1 : ℝ)) h1
            change mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) = mfderiv (𝓡 n) (𝓡 n) ψ (t • w) (mfderiv 𝓘(ℝ) (𝓡 n) (fun s : ℝ => s • w) t 1) at h3
            exact h3.trans (congrArg (mfderiv (𝓡 n) (𝓡 n) ψ (t • w)) h2)
          rw [hchain]
          apply ENNReal.ofReal_le_ofReal
          have hsq := Real.sqrt_le_sqrt (hbilip (t • w) htw w).2
          rwa [← mul_pow, Real.sqrt_sq (by nlinarith [norm_nonneg w])] at hsq
        calc ∫⁻ t in Icc (0 : ℝ) 1,
                ENNReal.ofReal (Real.sqrt (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)))
            ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 + ε) * ‖w‖) := setLIntegral_mono' measurableSet_Icc hbd
          _ = ENNReal.ofReal ((1 + ε) * ‖w‖) := by simp [Real.volume_Icc]
      simpa [ENNReal.toReal_ofReal (by nlinarith [norm_nonneg w] : 0 ≤ (1 + ε) * ‖w‖)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_len.trans hlen_le)
  · intro σ hσ0 hσ_lt
    constructor
    · intro y hy
      by_contra hnot
      have hge : ENNReal.ofReal ((1 - ε) * σ) ≤ riemDist g x y := by
        unfold riemDist
        refine le_iInf fun γ => le_iInf fun ⟨hγ, hγ0, hγ1⟩ => ?_
        exact hexit σ hσ0 (by linarith) γ hγ hγ0 ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1.symm ▸ hnot⟩
      exact not_lt_of_ge hge hy
    · rintro _ ⟨w, hw, rfl⟩
      have hwn : ‖w‖ < σ := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hne_top : riemDist g x (ψ w) ≠ ⊤ := riemDist_ne_top g x (ψ w)
      -- Reuse the straight-line upper bound for `‖w‖ < σ < δ₀ / 2`!
      have hup : (riemDist g x (ψ w)).toReal ≤ (1 + ε) * ‖w‖ := by
        let γ : ℝ → M := fun t => ψ (t • w)
        have hγ : ContMDiff 𝓘(ℝ) (𝓡 n) 1 γ :=
          (hψ_sm.of_le (by simp)).comp (contDiff_id.smul contDiff_const).contMDiff
        have hle_len : riemDist g x (ψ w) ≤ pathLength g γ :=
          iInf_le_of_le γ (iInf_le_of_le ⟨hγ, by simp [γ, hψ_0], by simp [γ]⟩ le_rfl)
        have hlen_le : pathLength g γ ≤ ENNReal.ofReal ((1 + ε) * ‖w‖) := by
          unfold pathLength
          have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
              ENNReal.ofReal (Real.sqrt (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1))) ≤
                ENNReal.ofReal ((1 + ε) * ‖w‖) := fun t ht => by
            have htw : ‖t • w‖ < δ₀ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
              exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt (by linarith)
            have hchain : mfderiv 𝓘(ℝ) (𝓡 n) γ t 1 = mfderiv (𝓡 n) (𝓡 n) ψ (t • w) w := by
              have hd : HasDerivAt (fun s : ℝ => s • w) w t := by simpa using (hasDerivAt_id t).smul_const w
              have h1 := mfderiv_comp t (hψ_sm.mdifferentiable (by simp) (t • w)) hd.differentiableAt.mdifferentiableAt
              have h2 : mfderiv 𝓘(ℝ) (𝓡 n) (fun s : ℝ => s • w) t (1 : ℝ) = w := by
                have hmfd := hd.hasFDerivAt.hasMFDerivAt.mfderiv
                rw [hmfd]
                exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ w
              have h3 := congrArg (fun T : ℝ →L[ℝ] TangentSpace (𝓡 n) (γ t) => T (1 : ℝ)) h1
              change mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) = mfderiv (𝓡 n) (𝓡 n) ψ (t • w) (mfderiv 𝓘(ℝ) (𝓡 n) (fun s : ℝ => s • w) t 1) at h3
              exact h3.trans (congrArg (mfderiv (𝓡 n) (𝓡 n) ψ (t • w)) h2)
            rw [hchain]
            apply ENNReal.ofReal_le_ofReal
            have hsq := Real.sqrt_le_sqrt (hbilip (t • w) htw w).2
            rwa [← mul_pow, Real.sqrt_sq (by nlinarith [norm_nonneg w])] at hsq
          calc ∫⁻ t in Icc (0 : ℝ) 1,
                  ENNReal.ofReal (Real.sqrt (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)))
              ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 + ε) * ‖w‖) := setLIntegral_mono' measurableSet_Icc hbd
            _ = ENNReal.ofReal ((1 + ε) * ‖w‖) := by simp [Real.volume_Icc]
        simpa [ENNReal.toReal_ofReal (by nlinarith [norm_nonneg w] : 0 ≤ (1 + ε) * ‖w‖)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_len.trans hlen_le)
      change riemDist g x (ψ w) < ENNReal.ofReal ((1 + ε) * σ)
      rw [← ENNReal.ofReal_toReal hne_top]
      exact ENNReal.ofReal_lt_ofReal_iff (by nlinarith) |>.mpr (hup.trans_lt (mul_lt_mul_of_pos_left hwn (by linarith)))

end MinimalEquidistribution
