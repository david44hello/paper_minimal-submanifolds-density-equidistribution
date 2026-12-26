/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
Version 1
-/
module

public import MinimalEquidistribution.Proofs.ClassLimit
public import MinimalEquidistribution.Proofs.TripleJunction
public import MinimalEquidistribution.Proofs.TangentJunction
public import MinimalEquidistribution.Proofs.TangentSupport
public import MinimalEquidistribution.Proofs.BlowupBallMass
public import MinimalEquidistribution.Proofs.ConicalScaling

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Classical
open MeasureTheory Set Filter Bundle

namespace MinimalEquidistribution

open DistinctAreas

/-- If two varifolds agree over an open set `U`, then local optimal regularity in `U` transfers. -/
private theorem hasOptimalRegularityIn_of_restrict_eq {n : ℕ} {M : ClosedManifold n}
    (g : SymTensor n M) {U : Set M} (hU : IsOpen U)
    {V₁ V₂ : Measure (Plane n M)}
    (heq : V₁.restrict (Plane.pt ⁻¹' U) = V₂.restrict (Plane.pt ⁻¹' U))
    (hreg : HasOptimalRegularityIn g U V₁) :
    HasOptimalRegularityIn g U V₂ := by
  have hsupp_iff : ∀ x ∈ U, x ∈ varifoldSupport V₁ ↔ x ∈ varifoldSupport V₂ := by
    intro x hxU
    have hw : ∀ O : Set M, IsOpen O → O ⊆ U → varifoldWeight V₁ O = varifoldWeight V₂ O := fun O hO hOU => by
      rw [varifoldWeight, varifoldWeight,
        Measure.map_apply continuous_plane_pt.measurable hO.measurableSet,
        Measure.map_apply continuous_plane_pt.measurable hO.measurableSet]
      have h1 := congrArg (fun μ : Measure (Plane n M) => μ (Plane.pt ⁻¹' O)) heq
      rw [Measure.restrict_apply (hO.preimage continuous_plane_pt).measurableSet,
        Measure.restrict_apply (hO.preimage continuous_plane_pt).measurableSet,
        inter_eq_left.mpr (preimage_mono hOU)] at h1
      exact h1
    constructor
    · intro h1 O hO hxO
      have hpos := h1 (O ∩ U) (hO.inter hU) ⟨hxO, hxU⟩
      rw [hw (O ∩ U) (hO.inter hU) inter_subset_right] at hpos
      exact lt_of_lt_of_le hpos (measure_mono inter_subset_left)
    · intro h2 O hO hxO
      have hpos := h2 (O ∩ U) (hO.inter hU) ⟨hxO, hxU⟩
      rw [← hw (O ∩ U) (hO.inter hU) inter_subset_right] at hpos
      exact lt_of_lt_of_le hpos (measure_mono inter_subset_left)
  rcases hreg with ⟨Sing, hSing_sub, hSing_rel, hle7, hge8, hReg⟩
  refine ⟨Sing, hSing_sub, hSing_rel, hle7, hge8, fun x ⟨⟨hx_s, hxU⟩, hx_nS⟩ => ?_⟩
  obtain ⟨W, φ, hW_open, hW_sub, hxW, hφ_sm, hφ_emb, hφ_imm, hsupp_eq, hstat⟩ :=
    hReg x ⟨⟨(hsupp_iff x hxU).mpr hx_s, hxU⟩, hx_nS⟩
  refine ⟨W, φ, hW_open, hW_sub, hxW, hφ_sm, hφ_emb, hφ_imm, ?_, hstat⟩
  rw [← hsupp_eq]
  ext y; exact ⟨fun ⟨h1, h2⟩ => ⟨(hsupp_iff y (hW_sub h2)).mpr h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨(hsupp_iff y (hW_sub h2)).mp h1, h2⟩⟩

/-- Power growth of the masses of centered balls excludes a central atom. -/
private theorem zero_atom_of_torus_ball_mass {n : ℕ} (hn : 3 ≤ n)
    {W : Measure (Plane n (TorusN.toClosedManifold n))} {Θ : ℝ}
    (h : ∀ r : ℝ, 0 < r → r < 1 / 3 →
      varifoldWeight W (TorusN.torusExp n '' Metric.ball (0 : Eu n) r) =
        ENNReal.ofReal (Θ * r ^ (n - 1))) :
    varifoldWeight W {TorusN.torusExp n 0} = 0 := by
  have hlim : Tendsto (fun r : ℝ => Θ * r ^ (n - 1)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => Θ * r ^ (n - 1)) (𝓝[>] 0) (𝓝 (Θ * 0 ^ (n - 1))) :=
      (show Continuous (fun r : ℝ => Θ * r ^ (n - 1)) by fun_prop).continuousWithinAt
    rwa [zero_pow (show n - 1 ≠ 0 by omega), mul_zero] at ht
  have hzero := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at hzero
  refine le_antisymm (ge_of_tendsto hzero ?_) bot_le
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with r hr
  rw [← h r hr.1 hr.2]
  exact measure_mono (singleton_subset_iff.mpr ⟨0, Metric.mem_ball_self hr.1, rfl⟩)

set_option maxHeartbeats 3800000 in
/-- **Proposition 4.8 (`codimone`):**
For `n ≥ 3` (`m = n - 1`), every finite stationary `(n - 1)`-varifold `V` on a closed connected
Riemannian `n`-manifold `(M, g)` that is almost minimizing in annuli is integral and has global
optimal hypersurface regularity (`HasOptimalRegularity g V`). -/
theorem proposition_4_8_codimone {n : ℕ} {M : ClosedManifold n}
    (hn : 3 ≤ n) [ConnectedSpace M]
    (hAllard : AllardCompactnessFixed (n - 1))
    (hRect : AllardRectifiability n (n - 1) M)
    (hMono : StationaryMonotonicity n (n - 1) M)
    (hFedC : FedererCycleCompactness n (n - 1) M)
    (hFedH : FedererHomotopyFormula n (n - 1) M)
    (hFedS : FedererCoareaSlicing n (n - 1) M)
    (hPitts : PittsVarifoldConvergence n (n - 1) M)
    (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness)
    (hWick : WickramasekeraRegularity n M)
    (g : SymTensor n M) (hg : g ∈ Met n M)
    (V : Measure (Plane n M))
    (hstat : IsStationary g V)
    (ham : IsAlmostMinimizingInAnnuli (n - 1) g hg V) :
    IsIntegralVarifold (n - 1) g V ∧ HasOptimalRegularity g V := by
  have hn2 : 2 ≤ n := by omega
  have hm1 : 1 ≤ n - 1 := by omega
  have hmn : n - 1 ≤ n - 1 := le_rfl
  have hVm : IsMVarifold (n - 1) V := ham.1
  -- **Step 0:** `V` is integral on `M` by `theorem_4_3_amint`!
  have hV_int : IsIntegralVarifold (n - 1) g V :=
    theorem_4_3_amint hn2 hm1 hmn hAllard hRect hMono hFedC hFedH hFedS hPitts g hg V hstat ham
  refine ⟨hV_int, ?_⟩
  -- **Step 1 (Replacement optimal regularity):** for any open `U ⊆ M` where `V` is almost
  -- minimizing and any compact `K ⊆ U`, `proposition_4_6_replace` + `SimonPerimeterRegularity` +
  -- `SchoenSimonCompactness` gives a replacement `V_star` with `HasOptimalRegularityIn g (interior K) V_star`!
  have hstep1 : ∀ (U K : Set M), IsOpen U → IsCompact K → K ⊆ U →
      IsAlmostMinimizingIn (n - 1) g hg U V →
      ∃ V_star : Measure (Plane n M),
        IsMVarifold (n - 1) V_star ∧
        IsStationary g V_star ∧
        V_star.restrict (Plane.pt ⁻¹' Kᶜ) = V.restrict (Plane.pt ⁻¹' Kᶜ) ∧
        V_star.real univ = V.real univ ∧
        IsIntegralVarifold (n - 1) g (V_star.restrict (Plane.pt ⁻¹' interior K)) ∧
        IsStableIn g (interior K) V_star ∧
        HasOptimalRegularityIn g (interior K) V_star := by
    intro U K hU hK hKU hamU
    obtain ⟨V_star, V_seq, S_seq, hVs_m, hVs_stat, hVs_out, hVs_mass, hVs_int, hVs_stab, hVs_tend, hSeq⟩ :=
      proposition_4_6_replace hn2 hm1 hmn hAllard hMono hFedC hFedH hFedS hPitts g hg U K hU hK hKU V hVm hstat hamU
    have hSS_res := hSS n M hn inferInstance (fun _ => g) g (fun _ => hg) hg tendsto_const_nhds
      (interior K) isOpen_interior V_seq V_star (V.real univ + 1)
      (fun i => by
        rcases hSeq i with ⟨hVim, hVimass, hVieq, _, hVistab, hSimin⟩
        have hSi_int : IsIntegralVarifold (n - 1) g (((S_seq i).varifold g hg).restrict (Plane.pt ⁻¹' interior K)) :=
          isIntegralVarifold_rectChain_restrict g hg (S_seq i).1 isOpen_interior.measurableSet
        have hVi_int : IsIntegralVarifold (n - 1) g ((V_seq i).restrict (Plane.pt ⁻¹' interior K)) := by
          rwa [hVieq]
        have hSi_reg : HasOptimalRegularityIn g (interior K) ((S_seq i).varifold g hg) :=
          hSimonP hn inferInstance g hg (interior K) isOpen_interior (S_seq i) hSimin
        have hVi_reg : HasOptimalRegularityIn g (interior K) (V_seq i) :=
          hasOptimalRegularityIn_of_restrict_eq g isOpen_interior hVieq.symm hSi_reg
        exact ⟨hVim, hVimass, hVi_int, hVistab, hVi_reg⟩)
      hVs_m hVs_tend
    exact ⟨V_star, hVs_m, hVs_stat, hVs_out, hVs_mass, hVs_int, hVs_stab, hSS_res.2⟩
  -- **Step 2 (No classical triple-junction tangent cones -> optimal regularity on every small annulus):**
  -- Show: for every `z ∈ M`, `0 < s < r < r(z)`, `HasOptimalRegularityIn g (geodesicAnnulus g z s r) V`!
  have hstep2 : ∀ (U : Set M), IsOpen U → IsAlmostMinimizingIn (n - 1) g hg U V →
      HasOptimalRegularityIn g U V := by
    intro U hU hamU
    have hV_int_U : IsIntegralVarifold (n - 1) g (V.restrict (Plane.pt ⁻¹' U)) :=
      isIntegralVarifold_restrict_isOpen g hV_int hU
    have hV_stat_U : IsStationaryIn g U V :=
      fun Φ K hΦ hΦ0 _ _ _ => hstat.2 Φ hΦ hΦ0
    have hV_stab_U : IsStableIn g U V :=
      lemma_4_5_amstable hn2 hm1 hmn hFedH hFedS hPitts g hg U hU V hamU
    refine (hWick hn inferInstance g hg U hU V hVm hV_int_U hV_stat_U).2 hV_stab_U ?_
    -- Suppose for contradiction that `V` has a classical triple-junction tangent cone at `x ∈ spt\|V\| ∩ U`!
    intro x ⟨hx_supp, hxU⟩ C hTC T hT_inj hTJ
    rcases hTC with ⟨ρ_raw, μ, hρ_raw_pos, hρ_raw_lim, _, _, hμ_tend, hC_eq⟩
    -- Build an orthonormal chart `ψ : Eu n → M` at `x`!
    obtain ⟨ψ, δ_ψ, hδ_ψ, hψ_sm, hψ_emb, hψ_inj, hψ_0, hψ_iso, hψ_bilip⟩ :=
      exists_orthonormal_global_chart g hg x
    let A_M := canonicalAmbient M
    let A_e : Eu n →L[ℝ] Eu A_M.N := mfderiv (𝓡 n) (𝓡 A_M.N) (A_M.e.1 ∘ ψ) 0
    have hAe_inj : Function.Injective A_e := by
      have hc := mfderiv_comp (0 : Eu n) (A_M.e.2.1.mdifferentiable (by simp) (ψ 0))
        (hψ_sm.mdifferentiable (by simp) 0)
      change Function.Injective (mfderiv (𝓡 n) (𝓡 A_M.N) (A_M.e.1 ∘ ψ) 0)
      rw [hc]
      exact (A_M.e.2.2.2 (ψ 0)).comp (hψ_inj 0)
    obtain ⟨hμ_fin_ball, hTJ_Ae⟩ := tangent_junction_in_chart hn hMono g hg V hVm hU
      hV_stat_U hV_int_U hx_supp hxU hδ_ψ hψ_sm hψ_emb hψ_inj hψ_0 hψ_iso
      hρ_raw_pos hρ_raw_lim hμ_tend hC_eq T hT_inj hTJ
    -- Step 2c: Blow up `V` and its Step-1 replacements `V_j^*` along a tail subsequence of `ρ_raw`!
    obtain ⟨Λ_m, ρ₀_m, _, hΛm_nn, hρ₀m_pos, _, hMono_M⟩ := hMono hn2 hm1 hmn inferInstance g hg
    obtain ⟨δ_r, hδr_pos, _, hδr_balls⟩ :=
      riemDist_near_orthonormal_chart g hg x hψ_sm hψ_emb hψ_inj hψ_0 hψ_iso (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num)
    obtain ⟨r_in, hrin_pos, hrin_sub⟩ := exists_geodesicBall_subset_of_isOpen g hg hU hxU
    let r_lim : ℝ := min (min (ρ₀_m / 12) (r_in / 12)) (min (δ_ψ / 12) (δ_r / 12))
    have hrlim_pos : 0 < r_lim := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hρ_raw_lim (Iio_mem_nhds hrlim_pos))
    let ρ : ℕ → ℝ := fun j => ρ_raw (j + J₀)
    have hρ_pos : ∀ j, 0 < ρ j := fun j => hρ_raw_pos (j + J₀)
    have hρ_lt : ∀ j, ρ j < r_lim := fun j => hJ₀ (j + J₀) (Nat.le_add_left J₀ j)
    have hρ_lim : Tendsto ρ atTop (𝓝 0) := hρ_raw_lim.comp (tendsto_add_atTop_nat J₀)
    -- For each `j`, build the replacement `V_star j` on `K_j = {ρ j / 2 ≤ d_g ≤ 2 * ρ j} ⊆ U_j = A_g(x; 2/5 ρ j, 11/5 ρ j)`!
    let K_j : ℕ → Set M := fun j =>
      {y : M | ENNReal.ofReal (ρ j / 2) ≤ riemDist g x y ∧ riemDist g x y ≤ ENNReal.ofReal (2 * ρ j)}
    let U_j : ℕ → Set M := fun j => geodesicAnnulus g x ((2 / 5 : ℝ) * ρ j) ((11 / 5 : ℝ) * ρ j)
    have hKj_comp : ∀ j, IsCompact (K_j j) := fun j =>
      ((isClosed_le continuous_const (continuous_riemDist_left g x)).inter
        (isClosed_le (continuous_riemDist_left g x) continuous_const)).isCompact
    have hUj_open : ∀ j, IsOpen (U_j j) := fun j => isOpen_geodesicAnnulus g x _ _
    have hKj_sub_Uj : ∀ j, K_j j ⊆ U_j j := fun j y hy =>
      have hρj := hρ_pos j
      ⟨lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith [hρ_pos j])) hy.1,
       lt_of_le_of_lt hy.2 (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith [hρ_pos j]))⟩
    have hUj_sub_U : ∀ j, U_j j ⊆ U := fun j y hy =>
      hrin_sub (lt_trans hy.2 (ENNReal.ofReal_lt_ofReal_iff hrin_pos |>.mpr (by
        have h1 : ρ j < r_in / 12 := lt_of_lt_of_le (hρ_lt j) ((min_le_left _ _).trans (min_le_right _ _))
        linarith)))
    have ham_Uj : ∀ j, IsAlmostMinimizingIn (n - 1) g hg (U_j j) V := fun j =>
      ⟨hVm, fun ε hε => by
        obtain ⟨δ, hδ, T_c, hTam, hTp⟩ := hamU.2 ε hε
        exact ⟨δ, hδ, T_c, fun q seq h0 hsupp hstep hmass =>
          hTam q seq h0 (fun i => (hsupp i).trans (hUj_sub_U j)) hstep hmass, hTp⟩⟩
    have hex_Vs : ∀ j, ∃ V_star : Measure (Plane n M),
        IsMVarifold (n - 1) V_star ∧ IsStationary g V_star ∧
        V_star.restrict (Plane.pt ⁻¹' (K_j j)ᶜ) = V.restrict (Plane.pt ⁻¹' (K_j j)ᶜ) ∧
        V_star.real univ = V.real univ ∧
        IsIntegralVarifold (n - 1) g (V_star.restrict (Plane.pt ⁻¹' interior (K_j j))) ∧
        IsStableIn g (interior (K_j j)) V_star ∧
        HasOptimalRegularityIn g (interior (K_j j)) V_star :=
      fun j => hstep1 (U_j j) (K_j j) (hUj_open j) (hKj_comp j) (hKj_sub_Uj j) (ham_Uj j)
    choose Vs hVs_m hVs_stat hVs_out hVs_mass hVs_int hVs_stab hVs_reg using hex_Vs
    -- Geometric inclusions in torus coordinates!
    let TMan := TorusN.toClosedManifold n
    let U_T : Set TMan := TorusN.torusExp n '' Metric.ball (0 : Eu n) 4
    let A_T : Set TMan := TorusN.torusExp n '' {z : Eu n | 3 / 4 < ‖z‖ ∧ ‖z‖ < 3 / 2}
    let B_in_T : Set TMan := TorusN.torusExp n '' Metric.ball (0 : Eu n) (1 / 3)
    have hUT_open : IsOpen U_T :=
      TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
    have hAT_open : IsOpen A_T :=
      TorusN.isOpen_torusExp_image
        ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
        fun z hz => by rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2]
    have hBin_open : IsOpen B_in_T :=
      TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
    have hUT_sub_BT : U_T ⊆ blowupBallT n := image_mono (Metric.ball_subset_ball (by norm_num))
    have hAT_sub_BT : A_T ⊆ blowupBallT n := image_mono fun z hz => by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2]
    have hAT_in_intKj : ∀ j, blowupInv ψ (ρ j) '' A_T ⊆ interior (K_j j) := by
      intro j
      have hsub : blowupInv ψ (ρ j) '' A_T ⊆ geodesicAnnulus g x ((11 / 20 : ℝ) * ρ j) ((19 / 10 : ℝ) * ρ j) := by
        rintro _ ⟨_, ⟨z, ⟨hz1, hz2⟩, rfl⟩, rfl⟩
        have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := by rw [Metric.mem_ball, dist_zero_right]; linarith
        have hpt : blowupInv ψ (ρ j) (TorusN.torusExp n z) = ψ (ρ j • z) := by
          simp [blowupInv, TorusN.torusLog_torusExp hz6]
        rw [hpt]
        have hρz_lt : ‖ρ j • z‖ < δ_ψ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos j)]
          have h1 : ρ j < δ_ψ / 12 := lt_of_lt_of_le (hρ_lt j) ((min_le_right _ _).trans (min_le_left _ _))
          nlinarith
        have hbil := hψ_bilip (ρ j • z) hρz_lt
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos j)] at hbil
        have hne_top : riemDist g x (ψ (ρ j • z)) ≠ ⊤ := riemDist_ne_top g x _
        constructor
        · rw [← ENNReal.ofReal_toReal hne_top]
          exact ENNReal.ofReal_lt_ofReal_iff (by nlinarith [hρ_pos j]) |>.mpr (by nlinarith [hρ_pos j, hbil.1])
        · rw [← ENNReal.ofReal_toReal hne_top]
          exact ENNReal.ofReal_lt_ofReal_iff (by linarith [hρ_pos j]) |>.mpr (by nlinarith [hρ_pos j, hbil.2])
      have hann_sub_K : geodesicAnnulus g x ((11 / 20 : ℝ) * ρ j) ((19 / 10 : ℝ) * ρ j) ⊆ K_j j := fun y ⟨h1, h2⟩ =>
        ⟨(ENNReal.ofReal_le_ofReal (by linarith [hρ_pos j])).trans h1.le,
         h2.le.trans (ENNReal.ofReal_le_ofReal (by linarith [hρ_pos j]))⟩
      exact hsub.trans (interior_maximal hann_sub_K (isOpen_geodesicAnnulus g x _ _))
    have hBin_in_Kjc : ∀ j, blowupInv ψ (ρ j) '' B_in_T ⊆ (K_j j)ᶜ := by
      rintro j _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hmem
      have hρj := hρ_pos j
      have hzn : ‖z‖ < 1 / 3 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := by rw [Metric.mem_ball, dist_zero_right]; linarith
      have hpt : blowupInv ψ (ρ j) (TorusN.torusExp n z) = ψ (ρ j • z) := by
        simp [blowupInv, TorusN.torusLog_torusExp hz6]
      rw [hpt] at hmem
      have hρz_lt : ‖ρ j • z‖ < δ_ψ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos j)]
        have h1 : ρ j < δ_ψ / 12 := lt_of_lt_of_le (hρ_lt j) ((min_le_right _ _).trans (min_le_left _ _))
        nlinarith
      have hbil := (hψ_bilip (ρ j • z) hρz_lt).2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos j)] at hbil
      have hle := ENNReal.toReal_mono (riemDist_ne_top g x _) hmem.1
      rw [ENNReal.toReal_ofReal (by positivity)] at hle
      nlinarith [hρ_pos j]
    have hKj_in_BM : ∀ j, K_j j ⊆ blowupBallM ψ (ρ j) := by
      intro j y hy
      have hρj := hρ_pos j
      have hlt : riemDist g x y < ENNReal.ofReal ((4 / 5 : ℝ) * ((9 / 2 : ℝ) * ρ j)) :=
        lt_of_le_of_lt hy.2 (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith [hρ_pos j]))
      have hσ_lt : (9 / 2 : ℝ) * ρ j < δ_r := by
        have h1 : ρ j < δ_r / 12 := lt_of_lt_of_le (hρ_lt j) ((min_le_right _ _).trans (min_le_right _ _))
        linarith
      have hsub := (hδr_balls ((9 / 2 : ℝ) * ρ j) (by positivity) hσ_lt).1
      rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at hsub
      exact hsub hlt
    -- Blow up both `V` and `Vs j` on `TorusN n`!
    let W0_seq : ℕ → Measure (Plane n TMan) := fun j => blowupVarifold (n - 1) ψ (ρ j) V
    let Wi_seq : ℕ → Measure (Plane n TMan) := fun j => blowupVarifold (n - 1) ψ (ρ j) (Vs j)
    let g_T : ℕ → SymTensor n TMan := fun j => rescaledTorusMetric g ψ hψ_sm (ρ j)
    have hgT_met : ∀ j, g_T j ∈ Met n TMan := fun j => rescaledTorusMetric_mem_Met g hg ψ hψ_sm hψ_inj (ρ j)
    have hgT_lim : Tendsto g_T atTop (𝓝 (TorusN.gFlat n)) := by
      have h0 : rescaledTorusMetric g ψ hψ_sm 0 = TorusN.gFlat n := rescaledTorusMetric_zero g ψ hψ_sm hψ_iso
      rw [← h0]
      exact ((continuous_rescaledTorusMetric g ψ hψ_sm).tendsto 0).comp hρ_lim
    -- Uniform mass bound for `W0_seq j` and `Wi_seq j` via `StationaryMonotonicity`!
    have hmass_eq : ∀ j, (Wi_seq j).real univ = (W0_seq j).real univ := fun j => by
      rw [blowupVarifold_real_univ hψ_sm hψ_emb hψ_inj (hρ_pos j),
        blowupVarifold_real_univ hψ_sm hψ_emb hψ_inj (hρ_pos j)]
      congr 1
      have hopenM : IsOpen (blowupBallM ψ (ρ j)) := hψ_emb.isOpenMap _ Metric.isOpen_ball
      have hcompl_eq : (varifoldWeight (Vs j)).real (blowupBallM ψ (ρ j))ᶜ =
          (varifoldWeight V).real (blowupBallM ψ (ρ j))ᶜ := by
        have hsub_c : (blowupBallM ψ (ρ j))ᶜ ⊆ (K_j j)ᶜ := compl_subset_compl.mpr (hKj_in_BM j)
        have h1 := congrArg (fun μ : Measure (Plane n M) => μ (Plane.pt ⁻¹' (blowupBallM ψ (ρ j))ᶜ)) (hVs_out j)
        rw [Measure.restrict_apply (hopenM.isClosed_compl.preimage continuous_plane_pt).measurableSet,
          Measure.restrict_apply (hopenM.isClosed_compl.preimage continuous_plane_pt).measurableSet,
          inter_eq_left.mpr (preimage_mono hsub_c)] at h1
        simp only [Measure.real, varifoldWeight, Measure.map_apply continuous_plane_pt.measurable hopenM.isClosed_compl.measurableSet]
        rw [h1]
      have htot_eq : (varifoldWeight (Vs j)).real univ = (varifoldWeight V).real univ := by
        simpa [Measure.real, varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
          using hVs_mass j
      have : IsFiniteMeasure (varifoldWeight (Vs j)) := ⟨by
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
        exact (hVs_m j).1.lt_top⟩
      have : IsFiniteMeasure (varifoldWeight V) := ⟨by
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
        exact hVm.1.lt_top⟩
      have hadd1 := measureReal_add_measureReal_compl (μ := varifoldWeight (Vs j)) hopenM.measurableSet
      have hadd2 := measureReal_add_measureReal_compl (μ := varifoldWeight V) hopenM.measurableSet
      linarith
    -- Upper bound `∃ Λ_b, ∀ j, (W0_seq j).real univ ≤ Λ_b`!
    let r_ref : ℝ := min (ρ₀_m / 2) (r_in / 2)
    have hrref_pos : 0 < r_ref := lt_min (by positivity) (by positivity)
    let Λ_b : ℝ := (6 : ℝ) ^ (n - 1) * (Real.exp (Λ_m * r_ref) * r_ref⁻¹ ^ (n - 1) *
      (varifoldWeight V).real (geodesicBall g x r_ref))
    have hW0_mass : ∀ j, (W0_seq j).real univ ≤ Λ_b := fun j => by
      have hρj := hρ_pos j
      rw [blowupVarifold_real_univ hψ_sm hψ_emb hψ_inj hρj]
      have hBM_sub : blowupBallM ψ (ρ j) ⊆ geodesicBall g x (6 * ρ j) := by
        rintro _ ⟨w, hw, rfl⟩
        have hwn : ‖w‖ < (9 / 2 : ℝ) * ρ j := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have h1 : ρ j < δ_ψ / 12 := lt_of_lt_of_le (hρ_lt j) ((min_le_right _ _).trans (min_le_left _ _))
        have hbil := (hψ_bilip w (by linarith)).2
        change riemDist g x (ψ w) < ENNReal.ofReal (6 * ρ j)
        rw [← ENNReal.ofReal_toReal (riemDist_ne_top g x (ψ w))]
        exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
      have hmono_j := (hMono_M U hU V hVm hV_stat_U).1 x hxU (6 * ρ j) r_ref (by positivity)
        (by
          have h1 : ρ j < ρ₀_m / 12 := lt_of_lt_of_le (hρ_lt j) ((min_le_left _ _).trans (min_le_left _ _))
          have h2 : ρ j < r_in / 12 := lt_of_lt_of_le (hρ_lt j) ((min_le_left _ _).trans (min_le_right _ _))
          exact le_min (by linarith) (by linarith))
        (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        (fun y hy => hrin_sub (lt_trans hy ((ENNReal.ofReal_lt_ofReal_iff hrin_pos).mpr
          (lt_of_le_of_lt (min_le_right (ρ₀_m / 2) (r_in / 2)) (half_lt_self hrin_pos)))))
      have hexp_ge : 1 ≤ Real.exp (Λ_m * (6 * ρ j)) := Real.one_le_exp (by positivity)
      have : IsFiniteMeasure (varifoldWeight V) := ⟨by
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
        exact hVm.1.lt_top⟩
      have hmeas_le : (varifoldWeight V).real (blowupBallM ψ (ρ j)) ≤
          (varifoldWeight V).real (geodesicBall g x (6 * ρ j)) := measureReal_mono hBM_sub
      calc (ρ j)⁻¹ ^ (n - 1) * (varifoldWeight V).real (blowupBallM ψ (ρ j))
          ≤ (ρ j)⁻¹ ^ (n - 1) * (varifoldWeight V).real (geodesicBall g x (6 * ρ j)) :=
            mul_le_mul_of_nonneg_left hmeas_le (by positivity)
        _ = (6 : ℝ) ^ (n - 1) * ((6 * ρ j)⁻¹ ^ (n - 1) * (varifoldWeight V).real (geodesicBall g x (6 * ρ j))) := by
            rw [← mul_assoc, ← mul_pow, mul_inv, mul_inv_cancel_left₀ (by norm_num : (6 : ℝ) ≠ 0)]
        _ ≤ (6 : ℝ) ^ (n - 1) * (Real.exp (Λ_m * (6 * ρ j)) * (6 * ρ j)⁻¹ ^ (n - 1) *
              (varifoldWeight V).real (geodesicBall g x (6 * ρ j))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (6 * ρ j)⁻¹ ^ (n - 1) * (varifoldWeight V).real (geodesicBall g x (6 * ρ j))
                = 1 * ((6 * ρ j)⁻¹ ^ (n - 1) * (varifoldWeight V).real (geodesicBall g x (6 * ρ j))) := (one_mul _).symm
              _ ≤ Real.exp (Λ_m * (6 * ρ j)) * ((6 * ρ j)⁻¹ ^ (n - 1) * (varifoldWeight V).real (geodesicBall g x (6 * ρ j))) :=
                  mul_le_mul_of_nonneg_right hexp_ge (by positivity)
              _ = _ := by ring
        _ ≤ Λ_b := mul_le_mul_of_nonneg_left hmono_j (by positivity)
    -- Extract a common convergent subsequence `φ_sub : ℕ → ℕ` for BOTH `W0_seq` and `Wi_seq`!
    have hW0_seq_m : ∀ j, IsMVarifold (n - 1) (W0_seq j) := fun j =>
      isMVarifold_blowupVarifold hψ_sm hψ_emb hψ_inj (hρ_pos j) hVm
    have hWi_seq_m : ∀ j, IsMVarifold (n - 1) (Wi_seq j) := fun j =>
      isMVarifold_blowupVarifold hψ_sm hψ_emb hψ_inj (hρ_pos j) (hVs_m j)
    obtain ⟨φ₁, W₀, hφ₁_mono, hW0_fin, _, hW0_tend⟩ :=
      varifold_seqCompact_of_mass_le (V := W0_seq) (A := Λ_b)
        (fun j => (hW0_seq_m j).1) hW0_mass
    have hW0_m : IsMVarifold (n - 1) W₀ :=
      isMVarifold_of_varifoldTendsto hW0_tend hW0_fin (fun j => hW0_seq_m (φ₁ j))
    obtain ⟨φ₂, W_inf, hφ₂_mono, hWinf_fin, _, hWinf_tend⟩ :=
      varifold_seqCompact_of_mass_le (V := fun j => Wi_seq (φ₁ j)) (A := Λ_b)
        (fun j => (hWi_seq_m (φ₁ j)).1)
        (fun j => (hmass_eq (φ₁ j)).le.trans (hW0_mass (φ₁ j)))
    have hWinf_m : IsMVarifold (n - 1) W_inf :=
      isMVarifold_of_varifoldTendsto hWinf_tend hWinf_fin (fun j => hWi_seq_m (φ₁ (φ₂ j)))
    let φ_sub : ℕ → ℕ := φ₁ ∘ φ₂
    have hφ_mono : StrictMono φ_sub := hφ₁_mono.comp hφ₂_mono
    have hW0_tend' : VarifoldTendsto (fun j => W0_seq (φ_sub j)) W₀ :=
      fun f => (hW0_tend f).comp hφ₂_mono.tendsto_atTop
    have hWinf_tend' : VarifoldTendsto (fun j => Wi_seq (φ_sub j)) W_inf := hWinf_tend
    have hgT_sub_lim : Tendsto (fun j => g_T (φ_sub j)) atTop (𝓝 (TorusN.gFlat n)) :=
      hgT_lim.comp hφ_mono.tendsto_atTop
    -- Stationarity of `W₀` and `W_inf` in `U_T` under `gFlat n`!
    have hW0_stat : IsStationaryIn (TorusN.gFlat n) U_T W₀ :=
      isStationaryIn_of_varifoldTendsto_varying (s := fun j => g_T (φ_sub j)) (U := U_T)
        (fun j => hgT_met (φ_sub j)) (TorusN.gFlat_mem_Met n) hgT_sub_lim
        hW0_tend' hW0_m.1 (fun j => (hW0_seq_m (φ_sub j)).1)
        (fun j => isStationaryIn_blowupVarifold (m := n - 1) g hg hψ_sm hψ_emb hψ_inj (hρ_pos (φ_sub j)) hUT_sub_BT hVm.1
          (fun Φ K hΦ hΦ0 _ _ _ => hstat.2 Φ hΦ hΦ0))

    have hWinf_stat : IsStationaryIn (TorusN.gFlat n) U_T W_inf :=
      isStationaryIn_of_varifoldTendsto_varying (s := fun j => g_T (φ_sub j)) (U := U_T)
        (fun j => hgT_met (φ_sub j)) (TorusN.gFlat_mem_Met n) hgT_sub_lim
        hWinf_tend' hWinf_m.1 (fun j => (hWi_seq_m (φ_sub j)).1)
        (fun j => isStationaryIn_blowupVarifold (m := n - 1) g hg hψ_sm hψ_emb hψ_inj (hρ_pos (φ_sub j)) hUT_sub_BT (hVs_m (φ_sub j)).1
          (fun Φ K hΦ hΦ0 _ _ _ => (hVs_stat (φ_sub j)).2 Φ hΦ hΦ0))

    -- Optimal regularity of `W_inf` in `A_T` under `gFlat n` by `SchoenSimonCompactness`!
    have hWinf_reg_A : HasOptimalRegularityIn (TorusN.gFlat n) A_T W_inf := by
      exact (hSS n TMan hn inferInstance (fun j => g_T (φ_sub j)) (TorusN.gFlat n)
        (fun j => hgT_met (φ_sub j)) (TorusN.gFlat_mem_Met n) hgT_sub_lim
        A_T hAT_open (fun j => Wi_seq (φ_sub j)) W_inf Λ_b
        (fun j => by
          have hsub_int : blowupInv ψ (ρ (φ_sub j)) '' A_T ⊆ interior (K_j (φ_sub j)) := hAT_in_intKj (φ_sub j)
          have hAT_M_open : IsOpen (blowupInv ψ (ρ (φ_sub j)) '' A_T) := by
            have heq : blowupInv ψ (ρ (φ_sub j)) '' A_T = blowupBallM ψ (ρ (φ_sub j)) ∩ blowupMap ψ (ρ (φ_sub j)) ⁻¹' A_T := by
              ext y; constructor
              · rintro ⟨p, hp, rfl⟩
                exact ⟨blowupInv_mem_blowupBallM (hρ_pos _) (hAT_sub_BT hp),
                  by rw [mem_preimage, blowupMap_blowupInv hψ_emb.injective (hρ_pos _)
                    (by rcases hAT_sub_BT hp with ⟨z, hz, rfl⟩; exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz))]; exact hp⟩
              · rintro ⟨hyB, hyA⟩; exact ⟨blowupMap ψ (ρ (φ_sub j)) y, hyA, blowupInv_blowupMap hψ_emb.injective (hρ_pos _) hyB⟩
            rw [heq]
            have hsubR : blowupBallM ψ (ρ (φ_sub j)) ⊆ range ψ := by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
            exact ((contMDiffOn_blowupMap hψ_sm hψ_emb hψ_inj (ρ (φ_sub j))).continuousOn.mono hsubR).isOpen_inter_preimage
              (hψ_emb.isOpenMap _ Metric.isOpen_ball) hAT_open
          have hint_A : IsIntegralVarifold (n - 1) g ((Vs (φ_sub j)).restrict (Plane.pt ⁻¹' (blowupInv ψ (ρ (φ_sub j)) '' A_T))) := by
            have h1 := isIntegralVarifold_restrict_isOpen g (hVs_int (φ_sub j)) hAT_M_open
            rwa [Measure.restrict_restrict (hAT_M_open.preimage continuous_plane_pt).measurableSet,
              inter_eq_left.mpr (preimage_mono hsub_int)] at h1
          have hstab_A : IsStableIn g (blowupInv ψ (ρ (φ_sub j)) '' A_T) (Vs (φ_sub j)) :=
            ⟨fun Φ K hΦ hΦ0 hK hKA hΦout => (hVs_stab (φ_sub j)).1 Φ K hΦ hΦ0 hK (hKA.trans hsub_int) hΦout,
             fun Φ K hΦ hΦ0 hK hKA hΦout => (hVs_stab (φ_sub j)).2 Φ K hΦ hΦ0 hK (hKA.trans hsub_int) hΦout⟩
          have hreg_A : HasOptimalRegularityIn g (blowupInv ψ (ρ (φ_sub j)) '' A_T) (Vs (φ_sub j)) :=
            hasOptimalRegularityIn_mono hAT_M_open hsub_int (hVs_reg (φ_sub j))
          exact ⟨isMVarifold_blowupVarifold hψ_sm hψ_emb hψ_inj (hρ_pos (φ_sub j)) (hVs_m (φ_sub j)),
            (hmass_eq (φ_sub j)).le.trans (hW0_mass (φ_sub j)),
            isIntegralVarifold_blowupVarifold g hg hψ_sm hψ_emb hψ_inj (hρ_pos (φ_sub j)) hAT_open hAT_sub_BT hint_A,
            isStableIn_blowupVarifold g hg hψ_sm hψ_emb hψ_inj (hρ_pos (φ_sub j)) hAT_sub_BT (hVs_m (φ_sub j)).1 hstab_A,
            hasOptimalRegularityIn_blowupVarifold g hg hψ_sm hψ_emb hψ_inj (hρ_pos (φ_sub j)) hAT_open hAT_sub_BT hreg_A⟩)
        hWinf_m hWinf_tend').2
    -- Step 2d: Compute exact ball masses `\|W₀\|(B(0, σ)) = Θ₀ * σ^(n-1)` on `(0, 4)` and
    -- `\|W_inf\|(B(0, σ)) = Θ₀ * σ^(n-1)` on `(0, 1/3) ∪ (11/4, 19/5)`!
    -- First, density `Θ₀ := lim_{r → 0⁺} r^{-(n-1)} \|V\|(B_g(x, r))` exists by `StationaryMonotonicity`!
    have hex_Θ₀ : ∃ Θ₀ : ℝ, 0 ≤ Θ₀ ∧
        Tendsto (fun r : ℝ => r⁻¹ ^ (n - 1) * (varifoldWeight V).real (geodesicBall g x r)) (𝓝[>] 0) (𝓝 Θ₀) := by
      let f_m : ℝ → ℝ := fun r => Real.exp (Λ_m * r) * r⁻¹ ^ (n - 1) * (varifoldWeight V).real (geodesicBall g x r)
      have hfm_mono : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → r₂ < r_ref → f_m r₁ ≤ f_m r₂ := fun r₁ r₂ h1 h12 h2 =>
        (hMono_M U hU V hVm hV_stat_U).1 x hxU r₁ r₂ h1 h12
          (h2.trans_le (min_le_left _ _) |>.trans (by linarith))
          (fun y hy => hrin_sub (lt_trans hy ((ENNReal.ofReal_lt_ofReal_iff hrin_pos).mpr
            ((h2.trans_le (min_le_right _ _)).trans (half_lt_self hrin_pos)))))
      let Θ₀ : ℝ := sInf (f_m '' Ioo 0 r_ref)
      have hne : (f_m '' Ioo 0 r_ref).Nonempty := ⟨f_m (r_ref / 2), r_ref / 2, ⟨half_pos hrref_pos, half_lt_self hrref_pos⟩, rfl⟩
      have hbdd : BddBelow (f_m '' Ioo 0 r_ref) := ⟨0, by rintro _ ⟨r, hr, rfl⟩; have := hr.1; dsimp only [f_m]; positivity⟩
      have hΘ₀_nn : 0 ≤ Θ₀ := le_csInf hne (by rintro _ ⟨r, hr, rfl⟩; have := hr.1; dsimp only [f_m]; positivity)
      have hfm_lim : Tendsto f_m (𝓝[>] 0) (𝓝 Θ₀) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : Θ₀ < Θ₀ + ε)
        have hmem : Ioo (0 : ℝ) r₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hr₀.1
        filter_upwards [hmem] with r hr
        have hle1 : Θ₀ ≤ f_m r := csInf_le hbdd ⟨r, ⟨hr.1, hr.2.trans hr₀.2⟩, rfl⟩
        have hle2 : f_m r ≤ f_m r₀ := hfm_mono r r₀ hr.1 hr.2.le hr₀.2
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      refine ⟨Θ₀, hΘ₀_nn, ?_⟩
      have hexp_lim : Tendsto (fun r : ℝ => Real.exp (-(Λ_m * r))) (𝓝[>] 0) (𝓝 1) := by
        have h1 : Tendsto (fun r : ℝ => Real.exp (-(Λ_m * r))) (𝓝 0) (𝓝 (Real.exp (-(Λ_m * 0)))) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt.tendsto
        simpa using h1.mono_left nhdsWithin_le_nhds
      have hprod := hexp_lim.mul hfm_lim
      rw [one_mul] at hprod
      refine hprod.congr' (Eventually.of_forall fun r => ?_)
      dsimp only [f_m]
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rcases hex_Θ₀ with ⟨Θ₀, hΘ₀_nn, hΘ₀_lim⟩
    have hball_from_seq := blowup_ball_mass_limit g hg x hψ_sm hψ_emb hψ_inj hψ_0 hψ_iso
      hρ_pos hρ_lim hφ_mono V hΘ₀_lim
    -- Apply `hball_from_seq` to `W₀` and `W_inf`!
    have hW0_ball : ∀ σ : ℝ, 0 < σ → σ < 4 →
        varifoldWeight W₀ (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) = ENNReal.ofReal (Θ₀ * σ ^ (n - 1)) :=
      hball_from_seq (fun _ => V) W₀ (fun _ => hVm.1) hW0_m hW0_tend' 0 4 le_rfl (by norm_num)
        (fun _ _ _ => Eventually.of_forall fun _ => rfl)
    have hWinf_ball_in : ∀ σ : ℝ, 0 < σ → σ < 1 / 3 →
        varifoldWeight W_inf (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) = ENNReal.ofReal (Θ₀ * σ ^ (n - 1)) :=
      hball_from_seq (fun j => Vs (φ_sub j)) W_inf (fun j => (hVs_m (φ_sub j)).1) hWinf_m hWinf_tend'
        0 (1 / 3) le_rfl (by norm_num) (fun r_sc hr1 hr2 => Eventually.of_forall fun j => by
          have hρj := hρ_pos (φ_sub j)
          have hsub : geodesicBall g x (r_sc * ρ (φ_sub j)) ⊆ (K_j (φ_sub j))ᶜ := fun y hy hK =>
            not_le_of_gt (lt_trans hy (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by nlinarith [hρ_pos (φ_sub j)]))) hK.1
          have h1 := congrArg (fun μ : Measure (Plane n M) => μ (Plane.pt ⁻¹' geodesicBall g x (r_sc * ρ (φ_sub j)))) (hVs_out (φ_sub j))
          rw [Measure.restrict_apply ((isOpen_geodesicBall g x _).preimage continuous_plane_pt).measurableSet,
            Measure.restrict_apply ((isOpen_geodesicBall g x _).preimage continuous_plane_pt).measurableSet,
            inter_eq_left.mpr (preimage_mono hsub)] at h1
          simp only [Measure.real, varifoldWeight, Measure.map_apply continuous_plane_pt.measurable (isOpen_geodesicBall g x _).measurableSet]
          rw [h1])
    have hWinf_ball_out : ∀ σ : ℝ, 11 / 4 < σ → σ < 19 / 5 →
        varifoldWeight W_inf (TorusN.torusExp n '' Metric.ball (0 : Eu n) σ) = ENNReal.ofReal (Θ₀ * σ ^ (n - 1)) :=
      hball_from_seq (fun j => Vs (φ_sub j)) W_inf (fun j => (hVs_m (φ_sub j)).1) hWinf_m hWinf_tend'
        (11 / 4) (19 / 5) (by norm_num) (by norm_num) (fun r_sc hr1 _ => Eventually.of_forall fun j => by
          have hρj := hρ_pos (φ_sub j)
          have hrsc : 0 < r_sc := by linarith only [hr1]
          have hK_sub : K_j (φ_sub j) ⊆ geodesicBall g x (r_sc * ρ (φ_sub j)) := fun y hy =>
            lt_of_le_of_lt hy.2 (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by nlinarith [hρ_pos (φ_sub j)]))
          have hsub_c : (geodesicBall g x (r_sc * ρ (φ_sub j)))ᶜ ⊆ (K_j (φ_sub j))ᶜ := compl_subset_compl.mpr hK_sub
          have h1 := congrArg (fun μ : Measure (Plane n M) => μ (Plane.pt ⁻¹' (geodesicBall g x (r_sc * ρ (φ_sub j)))ᶜ)) (hVs_out (φ_sub j))
          rw [Measure.restrict_apply (((isOpen_geodesicBall g x _).isClosed_compl).preimage continuous_plane_pt).measurableSet,
            Measure.restrict_apply (((isOpen_geodesicBall g x _).isClosed_compl).preimage continuous_plane_pt).measurableSet,
            inter_eq_left.mpr (preimage_mono hsub_c)] at h1
          have hcompl_eq : (varifoldWeight (Vs (φ_sub j))).real (geodesicBall g x (r_sc * ρ (φ_sub j)))ᶜ =
              (varifoldWeight V).real (geodesicBall g x (r_sc * ρ (φ_sub j)))ᶜ := by
            simp only [Measure.real, varifoldWeight, Measure.map_apply continuous_plane_pt.measurable (isOpen_geodesicBall g x _).isClosed_compl.measurableSet]
            rw [h1]
          have htot_eq : (varifoldWeight (Vs (φ_sub j))).real univ = (varifoldWeight V).real univ := by
            simpa [Measure.real, varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
              using hVs_mass (φ_sub j)
          have : IsFiniteMeasure (varifoldWeight (Vs (φ_sub j))) := ⟨by
            rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
            exact (hVs_m (φ_sub j)).1.lt_top⟩
          have : IsFiniteMeasure (varifoldWeight V) := ⟨by
            rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
            exact hVm.1.lt_top⟩
          have hadd1 := measureReal_add_measureReal_compl (μ := varifoldWeight (Vs (φ_sub j))) (isOpen_geodesicBall g x (r_sc * ρ (φ_sub j))).measurableSet
          have hadd2 := measureReal_add_measureReal_compl (μ := varifoldWeight V) (isOpen_geodesicBall g x (r_sc * ρ (φ_sub j))).measurableSet
          linarith only [hadd1, hadd2, htot_eq, hcompl_eq])
    have hW0_zero := zero_atom_of_torus_ball_mass (W := W₀) (Θ := Θ₀) hn
      (fun r hr hr' => hW0_ball r hr (by linarith only [hr']))
    have hWinf_zero := zero_atom_of_torus_ball_mass hn hWinf_ball_in
    -- `W_inf` and `W₀` have EQUAL weight integrals on smooth compactly supported functions in `B(0, 1/3)`!
    have hWin_eq_W0_in : ∀ (ψ_in : Eu n → ℝ), ContDiff ℝ ∞ ψ_in →
        tsupport ψ_in ⊆ Metric.ball (0 : Eu n) (1 / 3) →
        ∫ p in U_T, ψ_in (TorusN.torusLog n p) ∂(varifoldWeight W_inf) =
          ∫ p in U_T, ψ_in (TorusN.torusLog n p) ∂(varifoldWeight W₀) := by
      intro ψ_in hψin_cd hψin_supp
      let φ_T : TMan → ℝ := fun p => if p ∈ B_in_T then ψ_in (TorusN.torusLog n p) else 0
      have hφT_cont : Continuous φ_T := by
        rw [continuous_iff_continuousAt]; intro p₀
        by_cases hp₀ : p₀ ∈ B_in_T
        · have hc : ContinuousAt (fun p => ψ_in (TorusN.torusLog n p)) p₀ :=
            hψin_cd.continuous.continuousAt.comp
              ((TorusN.contMDiffOn_torusLog n).continuousOn.continuousAt
                ((TorusN.isOpen_torusOpen n).mem_nhds
                  (by rcases hp₀ with ⟨z, hz, rfl⟩; exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz))))
          refine hc.congr ?_
          filter_upwards [hBin_open.mem_nhds hp₀] with p hp; simp [φ_T, hp]
        · have hsupp_comp : IsCompact (tsupport ψ_in) :=
            (isCompact_closedBall (0 : Eu n) (1 / 3)).of_isClosed_subset (isClosed_tsupport ψ_in)
              (hψin_supp.trans Metric.ball_subset_closedBall)
          have hcl : IsClosed (TorusN.torusExp n '' tsupport ψ_in) :=
            (hsupp_comp.image (TorusN.contMDiff_torusExp n).continuous).isClosed
          have hnot : p₀ ∉ TorusN.torusExp n '' tsupport ψ_in := fun ⟨z, hz, hze⟩ =>
            hp₀ ⟨z, hψin_supp hz, hze⟩
          refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with p hp
          dsimp only [φ_T]; split_ifs with hpB
          · rcases hpB with ⟨z, hz, rfl⟩
            have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz
            rw [TorusN.torusLog_torusExp hz6]
            exact (image_eq_zero_of_notMem_tsupport fun h => hp ⟨z, h, rfl⟩).symm
          · rfl
      let f_T : BoundedContinuousFunction (Plane n TMan) ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨fun Q => φ_T Q.pt, hφT_cont.comp continuous_plane_pt⟩
      have heq_j : ∀ j, ∫ Q, f_T Q ∂(Wi_seq (φ_sub j)) = ∫ Q, f_T Q ∂(W0_seq (φ_sub j)) := fun j => by
        change ∫ Q, φ_T Q.pt ∂(Wi_seq (φ_sub j)) = ∫ Q, φ_T Q.pt ∂(W0_seq (φ_sub j))
        rw [← integral_map continuous_plane_pt.measurable.aemeasurable hφT_cont.aestronglyMeasurable,
          ← integral_map continuous_plane_pt.measurable.aemeasurable hφT_cont.aestronglyMeasurable]
        change ∫ p, φ_T p ∂(varifoldWeight (Wi_seq (φ_sub j))) = ∫ p, φ_T p ∂(varifoldWeight (W0_seq (φ_sub j)))
        rw [integral_varifoldWeight_blowupVarifold hψ_sm hψ_emb hψ_inj (hρ_pos (φ_sub j)) φ_T hφT_cont,
          integral_varifoldWeight_blowupVarifold hψ_sm hψ_emb hψ_inj (hρ_pos (φ_sub j)) φ_T hφT_cont]
        congr 1
        have hopenM : IsOpen (blowupBallM ψ (ρ (φ_sub j))) := hψ_emb.isOpenMap _ Metric.isOpen_ball
        have hind : (blowupBallM ψ (ρ (φ_sub j))).indicator (fun y => φ_T (blowupMap ψ (ρ (φ_sub j)) y)) =
            (K_j (φ_sub j))ᶜ.indicator ((blowupBallM ψ (ρ (φ_sub j))).indicator (fun y => φ_T (blowupMap ψ (ρ (φ_sub j)) y))) := by
          funext y
          by_cases hyK : y ∈ (K_j (φ_sub j))ᶜ
          · rw [Set.indicator_of_mem hyK]
          · rw [Set.indicator_of_notMem hyK]
            by_cases hyB : y ∈ blowupBallM ψ (ρ (φ_sub j))
            · rw [Set.indicator_of_mem hyB]
              have hnotBin : blowupMap ψ (ρ (φ_sub j)) y ∉ B_in_T := fun hm =>
                hyK (hBin_in_Kjc (φ_sub j) ⟨_, hm, blowupInv_blowupMap hψ_emb.injective (hρ_pos _) hyB⟩)
              simp [φ_T, hnotBin]
            · rw [Set.indicator_of_notMem hyB]
        rw [← integral_indicator hopenM.measurableSet, ← integral_indicator hopenM.measurableSet,
          hind, integral_indicator (hKj_comp (φ_sub j)).isClosed.isOpen_compl.measurableSet,
          integral_indicator (hKj_comp (φ_sub j)).isClosed.isOpen_compl.measurableSet]
        have hVs_w : (varifoldWeight (Vs (φ_sub j))).restrict (K_j (φ_sub j))ᶜ =
            (varifoldWeight V).restrict (K_j (φ_sub j))ᶜ := by
          rw [varifoldWeight, varifoldWeight,
            Measure.restrict_map continuous_plane_pt.measurable (hKj_comp (φ_sub j)).isClosed.isOpen_compl.measurableSet,
            Measure.restrict_map continuous_plane_pt.measurable (hKj_comp (φ_sub j)).isClosed.isOpen_compl.measurableSet,
            hVs_out (φ_sub j)]
        rw [hVs_w]
      have htot_eq : ∫ Q, f_T Q ∂W_inf = ∫ Q, f_T Q ∂W₀ :=
        tendsto_nhds_unique (hWinf_tend' f_T) ((hW0_tend' f_T).congr fun j => (heq_j j).symm)
      have hrew : ∀ W : Measure (Plane n TMan),
          ∫ Q, f_T Q ∂W = ∫ p in U_T, ψ_in (TorusN.torusLog n p) ∂(varifoldWeight W) := fun W => by
        change ∫ Q, φ_T Q.pt ∂W = _
        rw [← integral_map continuous_plane_pt.measurable.aemeasurable hφT_cont.aestronglyMeasurable]
        change ∫ p, φ_T p ∂(varifoldWeight W) = _
        have h1 : φ_T = U_T.indicator (fun p => ψ_in (TorusN.torusLog n p)) := by
          funext p
          by_cases hpB : p ∈ B_in_T
          · have hpU : p ∈ U_T := by rcases hpB with ⟨z, hz, rfl⟩; exact ⟨z, Metric.ball_subset_ball (by norm_num) hz, rfl⟩
            simp [φ_T, hpB, hpU]
          · by_cases hpU : p ∈ U_T
            · rcases hpU with ⟨z, hz, rfl⟩
              have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz
              have hnot_s : z ∉ tsupport ψ_in := fun h => hpB ⟨z, hψin_supp h, rfl⟩
              simp [φ_T, hpB, show TorusN.torusExp n z ∈ U_T from ⟨z, hz, rfl⟩,
                TorusN.torusLog_torusExp hz6, image_eq_zero_of_notMem_tsupport hnot_s]
            · simp [φ_T, hpB, hpU]
        rw [h1, integral_indicator hUT_open.measurableSet]
      rw [← hrew W_inf, ← hrew W₀, htot_eq]
    -- Step 2e: Combine `conical_scaling_eq_of_stationary_ball_mass` on `W_inf` and `W₀`!
    -- For every smooth `φ_a` with `tsupport φ_a ⊆ {3/4 < ‖z‖ < 3/2}`:
    -- `∫ p in U_T, φ_a (torusLog n p) ∂\|W_inf\| = ∫ p in U_T, φ_a (torusLog n p) ∂\|W₀\|`!
    have hWin_eq_W0_A : ∀ (φ_a : Eu n → ℝ), ContDiff ℝ ∞ φ_a →
        tsupport φ_a ⊆ {z : Eu n | 3 / 4 < ‖z‖ ∧ ‖z‖ < 3 / 2} →
        ∫ p in U_T, φ_a (TorusN.torusLog n p) ∂(varifoldWeight W_inf) =
          ∫ p in U_T, φ_a (TorusN.torusLog n p) ∂(varifoldWeight W₀) := by
      intro φ_a hφa_cd hφa_supp
      rw [conical_scaling_eq_of_stationary_ball_mass hn W_inf hWinf_m hWinf_stat hWinf_zero hΘ₀_nn
          hWinf_ball_in hWinf_ball_out φ_a hφa_cd hφa_supp,
        conical_scaling_eq_of_stationary_ball_mass hn W₀ hW0_m hW0_stat hW0_zero hΘ₀_nn
          (fun σ h1 h2 => hW0_ball σ h1 (by linarith))
          (fun σ h1 h2 => hW0_ball σ (by linarith) (by linarith)) φ_a hφa_cd hφa_supp]
      congr 1
      refine hWin_eq_W0_in (fun z => φ_a ((5 : ℝ) • z)) (hφa_cd.comp (contDiff_id.const_smul 5)) ?_
      intro z hz
      have hcl : IsClosed ((fun w : Eu n => (5 : ℝ) • w) ⁻¹' tsupport φ_a) :=
        (isClosed_tsupport φ_a).preimage (continuous_const_smul (5 : ℝ))
      have h5z : (5 : ℝ) • z ∈ tsupport φ_a := by
        have hsub : Function.support (fun w : Eu n => φ_a ((5 : ℝ) • w)) ⊆
            (fun w : Eu n => (5 : ℝ) • w) ⁻¹' tsupport φ_a := fun w hw => subset_tsupport φ_a hw
        exact closure_minimal hsub hcl hz
      have h1 := (hφa_supp h5z).2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h1
      rw [Metric.mem_ball, dist_zero_right]; linarith
    -- Step 2f: Show `∀ w ∈ A_e ∩ (A_e_lin ⁻¹' C)`, `torusExp n w ∈ varifoldSupport W_inf`!
    rcases hTJ_Ae with ⟨L_e, k_e, v_e, hLe_dim, hke3, hve_notL, hve_sep, hAeC_eq⟩
    refine not_tripleJunction_subset_of_optimalRegularityIn hn W_inf hWinf_reg_A
      L_e hLe_dim k_e hke3 v_e hve_notL hve_sep ?_
    intro i w t hwL ht0 hlo hhi
    let z₀ : Eu n := w + t • v_e i
    change 3 / 4 < ‖z₀‖ at hlo
    change ‖z₀‖ < 3 / 2 at hhi
    have hz₀_in_C : A_e z₀ ∈ C := by
      change z₀ ∈ A_e ⁻¹' C
      rw [hAeC_eq]; exact mem_iUnion.mpr ⟨i, w, t, hwL, ht0, rfl⟩
    -- Prove `torusExp n z₀ ∈ varifoldSupport W_inf`!
    intro O hO hz₀O
    -- Choose `ε > 0` so `Metric.ball z₀ ε ⊆ {3/4 < ‖z‖ < 3/2}` and `torusExp n '' Metric.ball z₀ ε ⊆ O`!
    have hcont_exp : ContinuousAt (TorusN.torusExp n) z₀ := (TorusN.contMDiff_torusExp n).continuous.continuousAt
    obtain ⟨r_O, hrO_pos, hrO_sub⟩ := Metric.mem_nhds_iff.mp (hcont_exp (hO.mem_nhds hz₀O))
    let ε : ℝ := min (min (r_O / 2) ((‖z₀‖ - 3 / 4) / 2)) ((3 / 2 - ‖z₀‖) / 2)
    have hε_pos : 0 < ε := lt_min (lt_min (by positivity) (by linarith)) (by linarith)
    let b_z₀ : ContDiffBump z₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
    have hbz₀_supp : tsupport b_z₀ ⊆ {z : Eu n | 3 / 4 < ‖z‖ ∧ ‖z‖ < 3 / 2} := by
      intro z hz
      have h1 : ‖z - z₀‖ ≤ ε / 2 := by simpa [b_z₀.tsupport_eq, Metric.mem_closedBall, dist_eq_norm] using hz
      have hε1 : ε ≤ (‖z₀‖ - 3 / 4) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hε2 : ε ≤ (3 / 2 - ‖z₀‖) / 2 := min_le_right _ _
      have htri1 := norm_sub_norm_le z₀ z; rw [norm_sub_rev] at htri1
      have htri2 := norm_sub_norm_le z z₀
      exact ⟨by linarith, by linarith⟩
    -- Show `∫ p in U_T, b_z₀ (torusLog n p) ∂\|W₀\| > 0` using `A_e z₀ ∈ C = spt μ`!
    have hW0_pos : 0 < ∫ p in U_T, b_z₀ (TorusN.torusLog n p) ∂(varifoldWeight W₀) := by
      have hz₀_in_C_aux := hz₀_in_C
      rw [hC_eq] at hz₀_in_C_aux
      change ∀ U : Set (Eu A_M.N), IsOpen U → A_e z₀ ∈ U → 0 < μ U at hz₀_in_C_aux
      exact positive_blowup_of_tangent_support hn hψ_sm hψ_emb hψ_inj hψ_0 hVm
        (ρ := fun j => ρ (φ_sub j)) (fun j => hρ_pos _) (hρ_lim.comp hφ_mono.tendsto_atTop)
        hμ_fin_ball (fun f hf => (hμ_tend f hf).comp
          ((tendsto_add_atTop_nat J₀).comp hφ_mono.tendsto_atTop))
        hW0_tend' z₀ hhi hε_pos (min_le_right _ _) hAe_inj hz₀_in_C_aux hbz₀_supp
    have hWinf_pos : 0 < ∫ p in U_T, b_z₀ (TorusN.torusLog n p) ∂(varifoldWeight W_inf) := by
      rw [hWin_eq_W0_A b_z₀ b_z₀.contDiff hbz₀_supp]; exact hW0_pos
    have : IsFiniteMeasure (varifoldWeight W_inf) := ⟨by
      rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
      exact hWinf_m.1.lt_top⟩
    have hle_O : ∫ p in U_T, b_z₀ (TorusN.torusLog n p) ∂(varifoldWeight W_inf) ≤
        (varifoldWeight W_inf).real O := by
      have hint_l : IntegrableOn (fun p => b_z₀ (TorusN.torusLog n p)) U_T (varifoldWeight W_inf) :=
        Integrable.mono' (integrable_const (1 : ℝ))
          ((b_z₀.continuous.comp_continuousOn ((TorusN.contMDiffOn_torusLog n).continuousOn.mono
            (by rintro _ ⟨z, hz, rfl⟩; exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)))).aestronglyMeasurable
            hUT_open.measurableSet)
          (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs, abs_of_nonneg b_z₀.nonneg]; exact b_z₀.le_one)
      have hint_r : Integrable (O.indicator (fun _ => (1 : ℝ))) (varifoldWeight W_inf) :=
        (integrable_const (1 : ℝ)).indicator hO.measurableSet
      calc ∫ p in U_T, b_z₀ (TorusN.torusLog n p) ∂(varifoldWeight W_inf)
          ≤ ∫ p in U_T, O.indicator (fun _ => (1 : ℝ)) p ∂(varifoldWeight W_inf) := by
            refine setIntegral_mono_on hint_l hint_r.integrableOn hUT_open.measurableSet fun p ⟨z, hz, hze⟩ => ?_
            rw [← hze, TorusN.torusLog_torusExp (Metric.ball_subset_ball (by norm_num) hz)]
            by_cases hz_b : z ∈ Metric.ball z₀ (ε / 2)
            · have hzO : TorusN.torusExp n z ∈ O :=
                hrO_sub (Metric.ball_subset_ball (by
                  have h1 : ε ≤ r_O / 2 := (min_le_left _ _).trans (min_le_left _ _)
                  linarith) hz_b)
              rw [Set.indicator_of_mem hzO]; exact b_z₀.le_one
            · rw [b_z₀.zero_of_le_dist (by rw [Metric.mem_ball, not_lt] at hz_b; exact hz_b)]
              exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
        _ ≤ ∫ p, O.indicator (fun _ => (1 : ℝ)) p ∂(varifoldWeight W_inf) :=
            setIntegral_le_integral hint_r (Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        _ = (varifoldWeight W_inf).real O := by rw [integral_indicator hO.measurableSet]; simp
    have hO_real_pos : 0 < (varifoldWeight W_inf).real O := lt_of_lt_of_le hWinf_pos hle_O
    by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
    simp [Measure.real, h0] at hO_real_pos
  -- **Step 3:** Point singularity removal at every `z ∈ M` (`WickramasekeraRegularity` clause 1) + global open cover!
  have hloc_reg : ∀ z : M, ∃ r > 0, HasOptimalRegularityIn g (geodesicBall g z r) V := by
    intro z
    obtain ⟨r_z, hrz_pos, hrz_am⟩ := ham.2 z
    let r₁ : ℝ := r_z / 2
    have hr₁_pos : 0 < r₁ := half_pos hrz_pos
    let B_z : Set M := geodesicBall g z r₁
    have hBz_open : IsOpen B_z := isOpen_geodesicBall g z r₁
    -- Cover `B_z \ {z} = ⋃ k : ℕ, geodesicAnnulus g z (r₁ / (k + 2)) r₁`!
    let U_cov : ℕ → Set M := fun k => geodesicAnnulus g z (r₁ / ((k : ℝ) + 2)) r₁
    have hUcov_open : ∀ k, IsOpen (U_cov k) := fun k => isOpen_geodesicAnnulus g z _ _
    have hUcov_eq : B_z \ {z} = ⋃ k : ℕ, U_cov k := by
      ext y; simp only [Set.mem_sdiff, mem_singleton_iff, mem_iUnion, B_z, U_cov, geodesicBall, geodesicAnnulus, mem_ofPred_eq]
      constructor
      · rintro ⟨hy_lt, hy_ne⟩
        have hd_pos : 0 < (riemDist g z y).toReal :=
          ENNReal.toReal_pos (riemDist_pos_of_ne hg (Ne.symm hy_ne)).ne' (riemDist_ne_top g z y)
        obtain ⟨k, hk⟩ := exists_nat_gt (r₁ / (riemDist g z y).toReal)
        refine ⟨k, ?_, hy_lt⟩
        rw [← ENNReal.ofReal_toReal (riemDist_ne_top g z y)]
        refine (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr ?_
        rw [div_lt_iff₀ (by positivity)]
        have h1 : r₁ / (riemDist g z y).toReal < (k : ℝ) + 2 := lt_trans hk (by linarith)
        rw [div_lt_iff₀ hd_pos] at h1; linarith
      · rintro ⟨k, hy_gt, hy_lt⟩
        refine ⟨hy_lt, fun h => ?_⟩
        subst h; rw [riemDist_self] at hy_gt
        exact not_lt_of_ge bot_le (lt_of_le_of_lt (ENNReal.ofReal_pos.mpr (by positivity)).le hy_gt)
    have hUcov_reg : ∀ k, HasOptimalRegularityIn g (U_cov k) V := fun k =>
      hstep2 (U_cov k) (hUcov_open k) (hrz_am (r₁ / ((k : ℝ) + 2)) r₁ (by positivity)
        (div_lt_self hr₁_pos (by linarith)) (by dsimp only [r₁]; linarith))
    have hBz_punct_reg : HasOptimalRegularityIn g (B_z \ {z}) V := by
      rw [hUcov_eq]
      refine hasOptimalRegularityIn_of_open_cover (isOpen_iUnion hUcov_open) ?_
      intro x hx
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
      exact ⟨U_cov k, hUcov_open k, hxk, subset_iUnion U_cov k, hUcov_reg k⟩
    have hBz_punct_stab : IsStableIn g (B_z \ {z}) V := by
      refine ⟨fun Φ K hΦ hΦ0 _ _ _ => hstat.2 Φ hΦ hΦ0, fun Φ K hΦ hΦ0 hK hKsub hΦout => ?_⟩
      by_cases hKne : K.Nonempty
      · -- Since `K` is compact and `z ∉ K`, `min_{y ∈ K} d_g(z, y) > 0`, so `K ⊆ U_cov k` for some `k`!
        obtain ⟨y₀, hy₀K, hy₀_min⟩ := hK.exists_isMinOn hKne (continuous_riemDist_left g z).continuousOn
        have hy₀_ne : y₀ ≠ z := (hKsub hy₀K).2
        have hd_pos : 0 < (riemDist g z y₀).toReal :=
          ENNReal.toReal_pos (riemDist_pos_of_ne hg hy₀_ne.symm).ne' (riemDist_ne_top g z y₀)
        obtain ⟨k, hk⟩ := exists_nat_gt (r₁ / (riemDist g z y₀).toReal)
        have hK_in_Uk : K ⊆ U_cov k := fun y hy => by
          refine ⟨?_, (hKsub hy).1⟩
          have hle : riemDist g z y₀ ≤ riemDist g z y := hy₀_min hy
          refine lt_of_lt_of_le ?_ hle
          rw [← ENNReal.ofReal_toReal (riemDist_ne_top g z y₀)]
          refine (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr ?_
          rw [div_lt_iff₀ (by positivity)]
          have h1 : r₁ / (riemDist g z y₀).toReal < (k : ℝ) + 2 := lt_trans hk (by linarith)
          rw [div_lt_iff₀ hd_pos] at h1; linarith
        have hUk_stab : IsStableIn g (U_cov k) V :=
          lemma_4_5_amstable hn2 hm1 hmn hFedH hFedS hPitts g hg (U_cov k) (hUcov_open k) V
            (hrz_am (r₁ / ((k : ℝ) + 2)) r₁ (by positivity) (div_lt_self hr₁_pos (by linarith)) (by dsimp only [r₁]; linarith))
        exact hUk_stab.2 Φ K hΦ hΦ0 hK hK_in_Uk hΦout
      · -- `K = ∅`, so `Φ (s, y) = y` everywhere and `d₂ = 0`!
        rw [not_nonempty_iff_eq_empty] at hKne
        have hUk_stab : IsStableIn g (U_cov 0) V :=
          lemma_4_5_amstable hn2 hm1 hmn hFedH hFedS hPitts g hg (U_cov 0) (hUcov_open 0) V
            (by
              simpa only [U_cov, Nat.cast_zero, zero_add] using
                hrz_am (r₁ / 2) r₁ (half_pos hr₁_pos) (half_lt_self hr₁_pos) (half_lt_self hrz_pos))
        exact hUk_stab.2 Φ K hΦ hΦ0 hK (by rw [hKne]; exact empty_subset _) hΦout
    have hBz_int : IsIntegralVarifold (n - 1) g (V.restrict (Plane.pt ⁻¹' B_z)) :=
      isIntegralVarifold_restrict_isOpen g hV_int hBz_open
    have hBz_stat : IsStationaryIn g B_z V := fun Φ K hΦ hΦ0 _ _ _ => hstat.2 Φ hΦ hΦ0
    have hBz_reg : HasOptimalRegularityIn g B_z V :=
      (hWick hn inferInstance g hg B_z hBz_open V hVm hBz_int hBz_stat).1
        ⟨z, by simp [B_z, geodesicBall, riemDist_self, ENNReal.ofReal_pos.mpr hr₁_pos],
          hBz_punct_stab, hBz_punct_reg⟩
    exact ⟨r₁, hr₁_pos, hBz_reg⟩
  choose r_loc hr_loc hreg_loc using hloc_reg
  obtain ⟨F_fin, hF_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun z : M => geodesicBall g z (r_loc z)) (fun z => isOpen_geodesicBall g z (r_loc z))
    (fun z _ => mem_iUnion.mpr ⟨z, by simp [geodesicBall, riemDist_self, ENNReal.ofReal_pos.mpr (hr_loc z)]⟩)
  have huniv_eq : (univ : Set M) = ⋃ z : F_fin, geodesicBall g z.1 (r_loc z.1) := by
    ext x; simp only [mem_univ, mem_iUnion, true_iff]
    obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hF_cov (mem_univ x))
    exact ⟨⟨z, hzF⟩, hxz⟩
  unfold HasOptimalRegularity
  rw [huniv_eq]
  refine hasOptimalRegularityIn_of_open_cover (isOpen_iUnion fun z : F_fin =>
    isOpen_geodesicBall g z.1 (r_loc z.1)) ?_
  intro x hx
  obtain ⟨z, hxz⟩ := mem_iUnion.mp hx
  exact ⟨geodesicBall g z.1 (r_loc z.1), isOpen_geodesicBall g z.1 (r_loc z.1), hxz,
    subset_iUnion (fun w : F_fin => geodesicBall g w.1 (r_loc w.1)) z, hreg_loc z.1⟩

/-- **Lemma 2.1 (E) (exact `b`-admissible form matching `Lemma_2_1_E_Stmt`):**
If `V ≠ 0` is a finite stationary `m`-varifold on `(M, g)` (`2 ≤ n`, `1 ≤ m ≤ n - 1`) such that
every `b`-admissible family of `3^{2(n-m)b + 1}` concentric annuli contains an annulus in which `V`
is almost minimizing, then `V ∈ admissibleVarifolds m b g`. -/
theorem lemma_2_1_E {n m b : ℕ} {M : ClosedManifold n}
    (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) [ConnectedSpace M]
    (hAllard : AllardCompactnessFixed m)
    (hRect : AllardRectifiability n m M)
    (hMono : StationaryMonotonicity n m M)
    (hFedC : FedererCycleCompactness n m M)
    (hFedH : FedererHomotopyFormula n m M)
    (hFedS : FedererCoareaSlicing n m M)
    (hPitts : PittsVarifoldConvergence n m M)
    (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness)
    (hWick : WickramasekeraRegularity n M)
    (g : SymTensor n M) (hg : g ∈ Met n M)
    (V : Measure (Plane n M)) (hV0 : V ≠ 0) (hVm : IsMVarifold m V)
    (hstat : IsStationary g V)
    (hbadm : ∀ A : Fin (admissibleCount n m b) → Set M, IsAdmissibleFamily g m b A →
      ∃ i, IsAlmostMinimizingIn m g hg (A i) V) :
    V ∈ admissibleVarifolds m b g := by
  -- Step 1: Deduce `IsAlmostMinimizingInAnnuli m g hg V` from `hbadm` by constructing a nested
  -- `b`-admissible family of bad annuli around any counterexample center `z : M`!
  have ham : IsAlmostMinimizingInAnnuli m g hg V := by
    refine ⟨hVm, fun z => ?_⟩
    by_contra hno
    push Not at hno
    -- For every `r₀ > 0`, `∃ s r, 0 < s ∧ s < r ∧ r < r₀ ∧ ¬ IsAlmostMinimizingIn m g hg (geodesicAnnulus g z s r) V`!
    let recBad : ℕ → {p : ℝ × ℝ // 0 < p.1 ∧ p.1 < p.2 ∧ ¬ IsAlmostMinimizingIn m g hg (geodesicAnnulus g z p.1 p.2) V} :=
      Nat.rec
        (let h0 := hno 1 one_pos;
          ⟨(h0.choose, h0.choose_spec.choose),
            h0.choose_spec.choose_spec.1, h0.choose_spec.choose_spec.2.1,
            h0.choose_spec.choose_spec.2.2.2⟩)
        (fun _ prev =>
          let hnext := hno (prev.1.1 / 5) (by linarith [prev.2.1]);
          ⟨(hnext.choose, hnext.choose_spec.choose),
            hnext.choose_spec.choose_spec.1, hnext.choose_spec.choose_spec.2.1,
            hnext.choose_spec.choose_spec.2.2.2⟩)
    let s_bad : Fin (admissibleCount n m b) → ℝ := fun i => (recBad i.1).1.1
    let r_bad : Fin (admissibleCount n m b) → ℝ := fun i => (recBad i.1).1.2
    let A_bad : Fin (admissibleCount n m b) → Set M := fun i => geodesicAnnulus g z (s_bad i) (r_bad i)
    have hA_adm : IsAdmissibleFamily g m b A_bad := by
      refine ⟨z, s_bad, r_bad, fun i => ⟨(recBad i.1).2.1, (recBad i.1).2.2.1, rfl⟩, fun i hi => ?_⟩
      change (recBad (i.1 + 1)).1.2 ≤ (recBad i.1).1.1 / 5
      exact (Classical.choose_spec (Classical.choose_spec (hno ((recBad i.1).1.1 / 5)
        (by linarith [(recBad i.1).2.1])))).2.2.1.le
    obtain ⟨i, hi_am⟩ := hbadm A_bad hA_adm
    exact (recBad i.1).2.2.2 hi_am
  -- Step 2: Apply `theorem_4_3_amint`, `proposition_4_8_codimone`, and `lemma_4_5_amstable`!
  have hV_int : IsIntegralVarifold m g V :=
    theorem_4_3_amint hn hm1 hmn hAllard hRect hMono hFedC hFedH hFedS hPitts g hg V hstat ham
  have hIV : V ∈ IV m g := ⟨hV0, hV_int, hstat⟩
  unfold admissibleVarifolds
  split_ifs with hcodim
  · rcases hcodim with ⟨rfl, hn3⟩
    refine ⟨hIV, ?_, ?_⟩
    · exact (proposition_4_8_codimone hn3 hAllard hRect hMono hFedC hFedH hFedS hPitts
        hSimonP hSS hWick g hg V hstat ham).2
    · intro A hA
      obtain ⟨i, hi_am⟩ := hbadm A hA
      rcases hA with ⟨z, s, r, hAsr, _⟩
      have hAi_open : IsOpen (A i) := by
        rw [(hAsr i).2.2]; exact isOpen_geodesicAnnulus g z (s i) (r i)
      exact ⟨i, lemma_4_5_amstable hn hm1 hmn hFedH hFedS hPitts g hg (A i) hAi_open V hi_am⟩
  · exact hIV

end MinimalEquidistribution
