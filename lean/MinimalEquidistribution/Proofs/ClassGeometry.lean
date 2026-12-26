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

section Helpers

variable {n m : ℕ} {M : ClosedManifold n}

/-- Uniform comparison of Riemannian metrics along a convergent sequence `s j → g` in `Met n M`:
for every `ε ∈ (0, 1)`, eventually `(1 - ε)² * g_x(v, v) ≤ (s j)_x(v, v) ≤ (1 + ε)² * g_x(v, v)`
uniformly for all `x ∈ M` and all `v ∈ T_x M`. -/
theorem metric_bilip_of_tendsto {s : ℕ → SymTensor n M} {g : SymTensor n M}
    (hg : g ∈ Met n M) (hs : Tendsto s atTop (𝓝 g)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ j in atTop, ∀ (x : M) (v : TangentSpace (𝓡 n) x),
      (1 - ε) ^ 2 * g.1 x v v ≤ (s j).1 x v v ∧
      (s j).1 x v v ≤ (1 + ε) ^ 2 * g.1 x v v := by
  have hpos : 0 < 1 - ε := sub_pos.mpr hε1
  have hlo : 1 < (1 - ε)⁻¹ := (one_lt_inv₀ hpos).2 (sub_lt_self _ hε0)
  have hhi : 1 < 1 + ε := lt_add_of_pos_right _ hε0
  filter_upwards [hs.eventually (Continuity.eventually_comparable hg hlo),
    hs.eventually (Continuity.eventually_comparable hg hhi)] with j hjlo hjhi x v
  refine ⟨?_, (hjhi x v).1⟩
  have h := (hjlo x v).2
  rwa [inv_pow, le_inv_mul_iff₀ (sq_pos_of_pos hpos)] at h

/-- Uniform comparison of Riemannian distances along `s j → g` in `Met n M`. -/
theorem riemDist_bilip_of_tendsto {s : ℕ → SymTensor n M} {g : SymTensor n M}
    (hg : g ∈ Met n M) (hs : Tendsto s atTop (𝓝 g)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ j in atTop, ∀ x y : M,
      ENNReal.ofReal (1 - ε) * riemDist g x y ≤ riemDist (s j) x y ∧
      riemDist (s j) x y ≤ ENNReal.ofReal (1 + ε) * riemDist g x y := by
  filter_upwards [metric_bilip_of_tendsto hg hs hε0 hε1] with j hj x y
  have hlen : ∀ (γ : ℝ → M),
      ENNReal.ofReal (1 - ε) * pathLength g γ ≤ pathLength (s j) γ ∧
      pathLength (s j) γ ≤ ENNReal.ofReal (1 + ε) * pathLength g γ := fun γ => by
    unfold pathLength
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    constructor <;> refine setLIntegral_mono' measurableSet_Icc fun t _ => ?_
    · rw [← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := Real.sqrt_le_sqrt (hj (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)).1
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at h1
    · rw [← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := Real.sqrt_le_sqrt (hj (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)).2
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at h1
  constructor
  · unfold riemDist
    refine le_iInf fun γ => le_iInf fun hγ => ?_
    refine le_trans ?_ (hlen γ).1
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    exact iInf_le_of_le γ (iInf_le_of_le hγ le_rfl)
  · unfold riemDist
    have hmul : ENNReal.ofReal (1 + ε) * ⨅ γ, ⨅ (_ : ContMDiff 𝓘(ℝ) (𝓡 n) 1 γ ∧ γ 0 = x ∧ γ 1 = y), pathLength g γ =
        ⨅ γ, ⨅ (_ : ContMDiff 𝓘(ℝ) (𝓡 n) 1 γ ∧ γ 0 = x ∧ γ 1 = y), ENNReal.ofReal (1 + ε) * pathLength g γ := by
      simp_rw [ENNReal.mul_iInf_of_ne (by positivity : ENNReal.ofReal (1 + ε) ≠ 0)
        ENNReal.ofReal_ne_top]
    rw [hmul]
    exact iInf_mono fun γ => iInf_mono fun _ => (hlen γ).2

/-- Gluing local optimal hypersurface regularity across an arbitrary open cover of an open set `O`. -/
theorem hasOptimalRegularityIn_of_open_cover {g : SymTensor n M} {V : Measure (Plane n M)}
    {O : Set M} (hO : IsOpen O)
    (hcov : ∀ x ∈ O, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ HasOptimalRegularityIn g U V) :
    HasOptimalRegularityIn g O V := by
  by_cases hO_emp : O = ∅
  · subst hO_emp
    exact ⟨∅, subset_rfl, ⟨∅, isClosed_empty, by simp⟩, fun _ => rfl, fun _ => by simp,
      fun _ ⟨⟨_, h⟩, _⟩ => h.elim⟩
  have : SecondCountableTopology M :=
    ((canonicalAmbient M).e.2.1.continuous.isClosedEmbedding
      (canonicalAmbient M).e.2.2.1).isInducing.secondCountableTopology
  choose U hU_open hxU hUO hU_reg using fun x : O => hcov x.1 x.2
  have hO_eq : (⋃ x : O, U x) = O := by
    ext y; constructor
    · rintro h; rcases mem_iUnion.mp h with ⟨x, hx⟩; exact hUO x hx
    · intro hy; exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩
  obtain ⟨t, ht_cnt, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  have ht_O : (⋃ x ∈ t, U x) = O := by rw [ht_cov, hO_eq]
  -- Extract `(Sing_x, Scl_x)` on each `U x`!
  choose Sing hSing_sub hSing_rel hSing_le7 hSing_ge8 hReg using hU_reg
  let RegAll : Set M := ⋃ x ∈ t, (U x \ Sing x)
  have hRegAll_open : IsOpen RegAll := by
    refine isOpen_biUnion fun x _ => ?_
    rcases hSing_rel x with ⟨Scl, hScl, hEq⟩
    have heq : U x \ Sing x = U x ∩ Sclᶜ := by
      ext y; rw [hEq]; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
      exact ⟨fun ⟨a, b⟩ => ⟨a, fun h => b ⟨h, a⟩⟩, fun ⟨a, b⟩ => ⟨a, fun h => b h.1⟩⟩
    rw [heq]; exact (hU_open x).inter hScl.isOpen_compl
  let SingAll : Set M := O \ RegAll
  have hSing_sub_biUnion : SingAll ⊆ ⋃ x ∈ t, Sing x := by
    intro y ⟨hyO, hy_not⟩
    rw [← ht_O] at hyO
    rcases mem_iUnion₂.mp hyO with ⟨x, hxt, hyU⟩
    refine mem_iUnion₂.mpr ⟨x, hxt, ?_⟩
    by_contra hnot
    exact hy_not (mem_iUnion₂.mpr ⟨x, hxt, hyU, hnot⟩)
  refine ⟨SingAll, Set.sdiff_subset, ⟨RegAllᶜ, hRegAll_open.isClosed_compl, by ext y; simp [SingAll, Set.sdiff_eq, inter_comm]⟩,
    ?_, ?_, ?_⟩
  · intro hn7
    refine eq_empty_of_subset_empty (hSing_sub_biUnion.trans ?_)
    intro y hy; rcases mem_iUnion₂.mp hy with ⟨x, _, hyS⟩; rwa [hSing_le7 x hn7] at hyS
  · intro hn8
    have him : (canonicalAmbient M).e.1 '' SingAll ⊆ ⋃ x ∈ t, (canonicalAmbient M).e.1 '' Sing x := by
      rintro _ ⟨y, hy, rfl⟩
      rcases mem_iUnion₂.mp (hSing_sub_biUnion hy) with ⟨x, hxt, hyS⟩
      exact mem_iUnion₂.mpr ⟨x, hxt, y, hyS, rfl⟩
    calc dimH ((canonicalAmbient M).e.1 '' SingAll)
        ≤ dimH (⋃ x ∈ t, (canonicalAmbient M).e.1 '' Sing x) := dimH_mono him
      _ = ⨆ x : t, dimH ((canonicalAmbient M).e.1 '' Sing x.1) := by
          have h1 : (⋃ x ∈ t, (canonicalAmbient M).e.1 '' Sing x) = ⋃ x : t, (canonicalAmbient M).e.1 '' Sing x.1 := by
            ext z; simp
          have : Countable t := ht_cnt.to_subtype
          rw [h1, dimH_iUnion]
      _ ≤ ((n - 8 : ℕ) : ℝ≥0∞) := iSup_le fun x => hSing_ge8 x.1 hn8
  · rintro y ⟨⟨hy_supp, hyO⟩, hy_notS⟩
    have hyR : y ∈ RegAll := by by_contra h; exact hy_notS ⟨hyO, h⟩
    rcases mem_iUnion₂.mp hyR with ⟨x, _, hyU, hy_notSx⟩
    obtain ⟨W, φ, hW_open, hWU, hyW, hφ_sm, hφ_emb, hφ_imm, hsupp, hstat⟩ :=
      hReg x y ⟨⟨hy_supp, hyU⟩, hy_notSx⟩
    exact ⟨W, φ, hW_open, hWU.trans (hUO x), hyW, hφ_sm, hφ_emb, hφ_imm, hsupp, hstat⟩

/-- Monotonicity of `HasOptimalRegularityIn` under shrinking to an open subset. -/
theorem hasOptimalRegularityIn_mono {g : SymTensor n M} {V : Measure (Plane n M)}
    {U₁ U₂ : Set M} (hU₁ : IsOpen U₁) (hsub : U₁ ⊆ U₂) (hreg : HasOptimalRegularityIn g U₂ V) :
    HasOptimalRegularityIn g U₁ V := by
  rcases hreg with ⟨Sing, hSing_sub, ⟨Scl, hScl, hEq⟩, hle7, hge8, hReg⟩
  refine ⟨Sing ∩ U₁, inter_subset_right, ⟨Scl, hScl, by rw [hEq, inter_assoc, inter_eq_right.mpr hsub]⟩,
    fun hn7 => by simp [hle7 hn7],
    fun hn8 => (dimH_mono (image_mono inter_subset_left)).trans (hge8 hn8), ?_⟩
  rintro x ⟨⟨hx_supp, hx1⟩, hx_notS⟩
  have hx_notS2 : x ∉ Sing := fun h => hx_notS ⟨h, hx1⟩
  obtain ⟨W, φ, hW_open, hWU₂, hxW, hφ_sm, hφ_emb, hφ_imm, hsupp, hstat⟩ :=
    hReg x ⟨⟨hx_supp, hsub hx1⟩, hx_notS2⟩
  -- Shrink `φ` to an open Euclidean ball around `u₀` with `φ u₀ = x` mapped inside `W ∩ U₁`!
  have hx_rng : x ∈ range φ := by rw [← hsupp]; exact ⟨hx_supp, hxW⟩
  rcases hx_rng with ⟨u₀, hu₀⟩
  have hpre_open : IsOpen (φ ⁻¹' (W ∩ U₁)) := (hW_open.inter hU₁).preimage hφ_sm.continuous
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hpre_open u₀ (by rw [mem_preimage, hu₀]; exact ⟨hxW, hx1⟩)
  -- Radial diffeomorphism `τ : Eu (n - 1) → Metric.ball u₀ r`, `τ u = u₀ + (r / √(1 + ‖u‖²)) • u`!
  let sqD : Eu (n - 1) → ℝ := fun u => Real.sqrt (1 + ‖u‖ ^ 2)
  have hsqD_pos : ∀ u, 0 < sqD u := fun u => Real.sqrt_pos.mpr (by positivity)
  let τ : Eu (n - 1) → Eu (n - 1) := fun u => u₀ + (r / sqD u) • u
  have hτ_cd : ContDiff ℝ ∞ τ :=
    contDiff_const.add ((contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt
      fun u => by positivity) fun u => (hsqD_pos u).ne').smul contDiff_id)
  have hτ_mem : ∀ u, τ u ∈ Metric.ball u₀ r := fun u => by
    rw [Metric.mem_ball, dist_eq_norm]; simp only [τ, add_sub_cancel_left]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (hsqD_pos u)), div_mul_eq_mul_div,
      div_lt_iff₀ (hsqD_pos u)]
    have h1 : ‖u‖ < sqD u := by
      have hsq : ‖u‖ ^ 2 < 1 + ‖u‖ ^ 2 := by linarith
      have := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq (norm_nonneg u)] at this
    nlinarith
  let τInv : Eu (n - 1) → Eu (n - 1) := fun v =>
    (Real.sqrt (1 - ‖v - u₀‖ ^ 2 / r ^ 2))⁻¹ • (r⁻¹ • (v - u₀))
  have hτInv_cd : ContDiffOn ℝ ∞ τInv (Metric.ball u₀ r) := by
    have hpos : ∀ v ∈ Metric.ball u₀ r, 0 < 1 - ‖v - u₀‖ ^ 2 / r ^ 2 := fun v hv => by
      have h1 : ‖v - u₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      have h2 : ‖v - u₀‖ ^ 2 / r ^ 2 < 1 := by rw [div_lt_one (sq_pos_of_pos hr)]; nlinarith [norm_nonneg (v - u₀)]
      linarith
    have hden : ContDiffOn ℝ ∞ (fun v : Eu (n - 1) => Real.sqrt (1 - ‖v - u₀‖ ^ 2 / r ^ 2)) (Metric.ball u₀ r) :=
      ((contDiff_const.sub (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const (r ^ 2))).contDiffOn).sqrt
        fun v hv => (hpos v hv).ne'
    exact (hden.inv fun v hv => (Real.sqrt_pos.mpr (hpos v hv)).ne').smul
      ((contDiff_id.sub contDiff_const).const_smul r⁻¹).contDiffOn
  have hτInv_τ : ∀ u, τInv (τ u) = u := fun u => by
    have hsub : τ u - u₀ = (r / sqD u) • u := by simp [τ]
    have h1 : 1 - ‖τ u - u₀‖ ^ 2 / r ^ 2 = (1 + ‖u‖ ^ 2)⁻¹ := by
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (hsqD_pos u)), mul_pow,
        div_pow, Real.sq_sqrt (by positivity)]
      have hp : (0 : ℝ) < 1 + ‖u‖ ^ 2 := by positivity
      field_simp [hr.ne', hp.ne']; ring
    dsimp only [τInv]
    rw [h1, Real.sqrt_inv, inv_inv, hsub]
    simp only [smul_smul]
    have hEq : sqD u * (r⁻¹ * (r / sqD u)) = 1 := by field_simp [hr.ne', (hsqD_pos u).ne']
    rw [hEq, one_smul]
  have hτ_τInv : ∀ v ∈ Metric.ball u₀ r, τ (τInv v) = v := fun v hv => by
    have hvn : ‖v - u₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hpos : 0 < 1 - ‖v - u₀‖ ^ 2 / r ^ 2 := by
      have : ‖v - u₀‖ ^ 2 / r ^ 2 < 1 := by rw [div_lt_one (sq_pos_of_pos hr)]; nlinarith [norm_nonneg (v - u₀)]
      linarith
    have h1 : 1 + ‖τInv v‖ ^ 2 = (1 - ‖v - u₀‖ ^ 2 / r ^ 2)⁻¹ := by
      simp only [τInv, smul_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)) (inv_pos.mpr hr)),
        mul_pow, inv_pow, Real.sq_sqrt hpos.le]
      have hinv := mul_inv_cancel₀ hpos.ne'
      simp only [div_eq_mul_inv] at hinv ⊢
      linear_combination -hinv
    dsimp only [τ, sqD]
    rw [h1, Real.sqrt_inv]
    simp only [τInv, smul_smul]
    have hEq : r / (Real.sqrt (1 - ‖v - u₀‖ ^ 2 / r ^ 2))⁻¹ *
        ((Real.sqrt (1 - ‖v - u₀‖ ^ 2 / r ^ 2))⁻¹ * r⁻¹) = 1 := by
      rw [← mul_assoc, div_mul_cancel₀ _ (inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'),
        mul_inv_cancel₀ hr.ne']
    rw [hEq, one_smul, add_comm, sub_add_cancel]
  have hτ_emb : Topology.IsOpenEmbedding τ := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hτ_cd.continuous
      (fun a b hab => by simpa [hτInv_τ] using congrArg τInv hab) fun O hO => ?_
    have him : τ '' O = Metric.ball u₀ r ∩ τInv ⁻¹' O := by
      ext v; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨hτ_mem u, by rwa [mem_preimage, hτInv_τ]⟩
      · rintro ⟨hv, hpre⟩; exact ⟨τInv v, hpre, hτ_τInv v hv⟩
    rw [him]; exact hτInv_cd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hO
  have hτ_rng : range τ = Metric.ball u₀ r := by
    ext v; exact ⟨fun ⟨u, hu⟩ => hu ▸ hτ_mem u, fun hv => ⟨τInv v, hτ_τInv v hv⟩⟩
  -- Open neighborhood `W' ⊆ W ∩ U₁` such that `W' ∩ range φ = φ '' Metric.ball u₀ r`!
  have hopen_sub : IsOpen (φ '' Metric.ball u₀ r : Set M) → True := fun _ => trivial
  obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := hφ_emb.isInducing.isOpen_iff.mp (Metric.isOpen_ball (x := u₀) (ε := r))
  let W' : Set M := W ∩ U₁ ∩ W₀
  have hW'_open : IsOpen W' := (hW_open.inter hU₁).inter hW₀_open
  have hxW' : x ∈ W' := ⟨⟨hxW, hx1⟩, by
    have : u₀ ∈ φ ⁻¹' W₀ := by rw [hW₀_eq]; exact Metric.mem_ball_self hr
    rwa [mem_preimage, hu₀] at this⟩
  have hsupp' : varifoldSupport V ∩ W' = range (φ ∘ τ) := by
    ext y; constructor
    · rintro ⟨hy_supp, ⟨hyW, _⟩, hyW₀⟩
      have hy_r : y ∈ range φ := by rw [← hsupp]; exact ⟨hy_supp, hyW⟩
      rcases hy_r with ⟨v, rfl⟩
      have hv_ball : v ∈ Metric.ball u₀ r := by rwa [← hW₀_eq]
      exact ⟨τInv v, by simp [hτ_τInv v hv_ball]⟩
    · rintro ⟨u, rfl⟩
      have htu : τ u ∈ Metric.ball u₀ r := hτ_mem u
      have h1 : φ (τ u) ∈ W ∩ U₁ := hr_ball htu
      have h2 : φ (τ u) ∈ W₀ := by
        have : τ u ∈ φ ⁻¹' W₀ := by rw [hW₀_eq]; exact htu
        exact this
      have h3 : φ (τ u) ∈ varifoldSupport V := by
        have : φ (τ u) ∈ varifoldSupport V ∩ W := by rw [hsupp]; exact ⟨τ u, rfl⟩
        exact this.1
      exact ⟨h3, h1, h2⟩
  refine ⟨W', φ ∘ τ, hW'_open, fun _ h => h.1.2, hxW',
    hφ_sm.comp hτ_cd.contMDiff, hφ_emb.comp hτ_emb.isEmbedding, ?_, hsupp', ?_⟩
  · intro u
    rw [mfderiv_comp u (hφ_sm.mdifferentiable (by simp) (τ u)) (hτ_cd.contMDiff.mdifferentiable (by simp) u)]
    have hτ_inj : Function.Injective (mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) τ u) := by
      have hd1 : MDifferentiableAt (𝓡 (n - 1)) (𝓡 (n - 1)) τInv (τ u) :=
        ((hτInv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hτ_mem u))).differentiableAt (by simp)).mdifferentiableAt
      have hc := mfderiv_comp u hd1 (hτ_cd.contMDiff.mdifferentiable (by simp) u)
      have heq : τInv ∘ τ = id := funext hτInv_τ
      rw [heq, mfderiv_id] at hc
      intro a b hab
      have h1 := congrArg (fun T : Eu (n - 1) →L[ℝ] Eu (n - 1) => T a) hc
      have h2 := congrArg (fun T : Eu (n - 1) →L[ℝ] Eu (n - 1) => T b) hc
      have h := congrArg (mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) τInv (τ u)) hab
      exact h1.trans (h.trans h2.symm)
    exact (hφ_imm (τ u)).comp hτ_inj
  · -- Vanishing first variation of `φ ∘ τ` follows by change of variables `v = τ u` (`lintegral_image_eq_lintegral_abs_det_fderiv_mul` / `integral_image_eq_integral_abs_det_fderiv_smul`)!
    intro F K_u hF_sm hF0 hKu hF_out
    let K_v : Set (Eu (n - 1)) := τ '' K_u
    have hKv_comp : IsCompact K_v := hKu.image hτ_cd.continuous
    have hKv_sub : K_v ⊆ Metric.ball u₀ r := by rintro _ ⟨u, _, rfl⟩; exact hτ_mem u
    let F_v : ℝ × Eu (n - 1) → M := fun sv =>
      if sv.2 ∈ Metric.ball u₀ r then F (sv.1, τInv sv.2) else φ sv.2
    have hFv0 : ∀ v, F_v (0, v) = φ v := fun v => by
      dsimp only [F_v]; split_ifs with hv; rw [hF0]; simp [hτ_τInv v hv]; rfl
    have hFv_out : ∀ s v, v ∉ K_v → F_v (s, v) = φ v := fun s v hv => by
      dsimp only [F_v]; split_ifs with hvB
      · have hnot : τInv v ∉ K_u := fun h => hv ⟨τInv v, h, hτ_τInv v hvB⟩
        rw [hF_out s _ hnot]; simp [hτ_τInv v hvB]
      · rfl
    have hFv_sm : ContMDiff (𝓘(ℝ).prod (𝓡 (n - 1))) (𝓡 n) ∞ F_v := by
      intro ⟨s₀, v₀⟩
      by_cases hv₀ : v₀ ∈ Metric.ball u₀ r
      · have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 (n - 1))) (𝓘(ℝ).prod (𝓡 (n - 1))) ∞
            (fun sv : ℝ × Eu (n - 1) => (sv.1, τInv sv.2)) (s₀, v₀) :=
          contMDiffAt_fst.prodMk
            ((hτInv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hv₀)).contMDiffAt.comp
              (f := Prod.snd) (g := τInv) (s₀, v₀) contMDiffAt_snd)
        refine (hF_sm.contMDiffAt.comp (s₀, v₀) h1).congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_snd (Metric.isOpen_ball.mem_nhds hv₀)] with sv hsv
        simp only [F_v, ite_eq_left (show sv.2 ∈ Metric.ball u₀ r from hsv), Function.comp_apply]
      · have hnotK : v₀ ∉ K_v := fun h => hv₀ (hKv_sub h)
        refine (hφ_sm.contMDiffAt.comp (s₀, v₀) contMDiffAt_snd).congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_snd (hKv_comp.isClosed.isOpen_compl.mem_nhds hnotK)] with sv hsv
        exact hFv_out sv.1 sv.2 hsv
    have hd_v := hstat F_v K_v hFv_sm hFv0 hKv_comp hFv_out
    -- For EVERY `s : ℝ`, `∫ u in K_u, areaDensity g (F s) u = ∫ v in K_v, areaDensity g (F_v s) v`!
    have hint_eq : ∀ s : ℝ,
        ∫ u in K_u, areaDensity g (fun z => F (s, z)) u =
          ∫ v in K_v, areaDensity g (fun z => F_v (s, z)) v := by
      intro s
      have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume hKu.measurableSet
        (fun u _ => (hτ_cd.differentiable (by simp) u).hasFDerivAt.hasFDerivWithinAt)
        hτ_emb.injective.injOn (fun v => areaDensity g (fun z => F_v (s, z)) v)
      rw [hcov]
      refine setIntegral_congr_fun hKu.measurableSet fun u _ => ?_
      simp only [smul_eq_mul]
      -- `F (s, z) = F_v (s, τ z)` for all `z`, so `areaDensity g (F s) u = |(fderiv ℝ τ u).det| * areaDensity g (F_v s) (τ u)`!
      have hF_eq : (fun z => F (s, z)) = (fun v => F_v (s, v)) ∘ τ := by
        funext z
        dsimp only [Function.comp_apply, F_v]
        rw [ite_eq_left (hτ_mem z), hτInv_τ]
      have hd_Fv : MDifferentiableAt (𝓡 (n - 1)) (𝓡 n) (fun v => F_v (s, v)) (τ u) :=
        (hFv_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) (τ u)
      rw [hF_eq]
      exact areaDensity_comp g hd_Fv (hτ_cd.differentiable (by simp) u)
    simpa only [hint_eq] using hd_v

end Helpers

end MinimalEquidistribution
