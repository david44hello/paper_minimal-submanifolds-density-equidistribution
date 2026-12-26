/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.TorusBlowup

/-!
# Integrality of Almost Minimizing Varifolds (`Theorem 4.3`)

We prove **`theorem_4_3_amint`** (`Theorem 4.3` of the paper): if `V` is a finite `m`-varifold
(`2 ≤ n`, `1 ≤ m ≤ n - 1`) on a closed connected Riemannian `n`-manifold `(M, g)` that is
stationary on `M` and almost minimizing in annuli, then `V` is an integral `m`-varifold
(`IsIntegralVarifold m g V`).

## Proof of integrality
1. **Radial dilation lemma (`stationary_not_supported_in_small_ball`):** no nonzero stationary
   `m`-varifold on `M` can be supported inside a sufficiently small geodesic ball `B_g(x, r_rad)`.
2. **Positive lower `m`-density:** for every
   `x ∈ varifoldSupport V` and small `r > 0`, apply `proposition_4_6_replace` on the compact
   annulus `K = {r/3 ≤ d_g(x, ·) ≤ 2r/3} ⊆ A_g(x; r/4, r)` to obtain an integral replacement
   `V_star`. By the radial dilation lemma, `spt\|V_star\|` meets `A_g(x; 2r/5, 3r/5)` at some `y`;
   `StationaryMonotonicity` on `B_g(y, r/15) ⊆ interior K` gives `\|V\|(B_g(x, r)) ≥ c r^m`.
   Applying `AllardRectifiability` clause 1 yields positive real density `θ(x) > 0` and flat-plane
   weight blowups `e_P : Eu m →ₗᵢ[ℝ] Eu n` for `\|V\|`-a.e. `x ∈ M`.
3. **Integer multiplicity a.e. (2-variation blowup on `TorusN n`):** at a good point `x`, blow up
   replacements `V*_j` on `K_j = {ρ_j/2 ≤ d_g(x, ·) ≤ 2ρ_j}` via `TorusBlowup` and pass to a weak
   limit `W_∞` on `(TorusN n, gFlat n)` using `allard_compactness_varying` +
   `isStationaryIn_of_varifoldTendsto_varying`.
   * *Variation 1 (`X_perp(z) = b₁(z) • P_⊥(z)`):* on `{3 ≤ ‖z‖ ≤ 7/2}`, `\|W_∞\|`-a.e. `z ∈ P` so
     `P_⊥(z) = 0`, killing the `∇b₁` term; stationarity forces `Q = P` for `W_∞`-a.e. `(z, Q)` in
     `B(0, 3)`.
   * *Variation 2 (`X_trans(z) = φ(z) • e₁`, unit `e₁ ∈ P`):* since `Q = P` a.e. in `B(0, 3)`,
     `div_Q X_trans = D_{e₁} φ`, so `\|W_∞\|` is translation-invariant along `e₁`, shifting the flat
     weight measure from `B(0, 1/5)` into `B(e₁, 1/5) ⊆ A_T` where `W_∞` is integral!
   * *Orthogonal projection onto `Eu m`:* pushing the integral pieces of `W_∞` on `B(e₁, 1/5)` to
     `Eu m` via `e_P.adjoint ∘ torusLog n` and `lintegral_image_eq_lintegral_abs_det_fderiv_mul`
     yields `ENNReal.ofReal (θ x) = ∑'_k (E_k.indicator 1 u)` a.e. on an open ball, forcing
     `θ x = (k : ℝ)` with `1 ≤ k`.
   Applying `AllardRectifiability` clause 2 concludes `IsIntegralVarifold m g V`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Classical
open MeasureTheory Set Filter Bundle

namespace MinimalEquidistribution

open DistinctAreas

section Helpers

variable {n m : ℕ} {M : ClosedManifold n}

/-- Pure elementary Jacobi formula at the identity: for an orthonormal family `e : Fin m → Eu n`
and any `L : Eu n →L[ℝ] Eu n`,
`d/ds|_{s=0} √(det ⟨e_i + s L e_i, e_j + s L e_j⟩) = ∑ i, ⟨e_i, L e_i⟩`. -/
theorem hasDerivAt_sqrt_det_gram_eu {m n : ℕ} (e : Fin m → Eu n)
    (he : Orthonormal ℝ e) (L : Eu n →L[ℝ] Eu n) :
    HasDerivAt
      (fun s : ℝ => Real.sqrt
        (Matrix.of fun i j : Fin m => inner ℝ (e i + s • L (e i)) (e j + s • L (e j))).det)
      (∑ i : Fin m, inner ℝ (e i) (L (e i))) 0 := by
  let a : Fin m → Fin m → ℝ := fun i j => if i = j then 1 else 0
  let b : Fin m → Fin m → ℝ := fun i j => inner ℝ (e i) (L (e j)) + inner ℝ (L (e i)) (e j)
  let c : Fin m → Fin m → ℝ := fun i j => inner ℝ (L (e i)) (L (e j))
  let entry : Fin m → Fin m → ℝ → ℝ := fun i j s =>
    inner ℝ (e i + s • L (e i)) (e j + s • L (e j))
  have hentry_eq : ∀ i j s, entry i j s = a i j + s * b i j + s ^ 2 * c i j := fun i j s => by
    simp only [entry, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, a, b, c, orthonormal_iff_ite.mp he i j]
    ring
  have hentry_d : ∀ i j, HasDerivAt (entry i j) (b i j) 0 := fun i j => by
    have h1 : HasDerivAt (fun s : ℝ => a i j + s * b i j + s ^ 2 * c i j) (b i j) 0 := by
      have ha := hasDerivAt_const (0 : ℝ) (a i j)
      have hb := (hasDerivAt_id (0 : ℝ)).mul_const (b i j)
      have hc := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (c i j))
      have habc : HasDerivAt (fun s : ℝ => a i j + s * b i j + s ^ 2 * c i j)
          (0 + 1 * b i j + (↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * c i j) 0 :=
        ((ha.add hb).add hc).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      exact habc.congr_deriv (by norm_num)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => hentry_eq i j s)
  have hentry0 : ∀ i j, entry i j 0 = if i = j then 1 else 0 := fun i j => by
    simp [hentry_eq, a]
  -- Derivative of each permutation term `∏ i, entry (σ i) i s` at `s = 0`:
  have hterm_d : ∀ σ : Equiv.Perm (Fin m),
      HasDerivAt (fun s : ℝ => ∏ i : Fin m, entry (σ i) i s)
        (if σ = 1 then ∑ i : Fin m, b i i else 0) 0 := by
    intro σ
    have hp : HasDerivAt (fun s : ℝ => ∏ i : Fin m, entry (σ i) i s)
        (∑ i ∈ Finset.univ, (∏ j ∈ Finset.univ.erase i, entry (σ j) j 0) * b (σ i) i) 0 :=
      (HasDerivAt.finset_prod (u := Finset.univ)
        (f := fun i s => entry (σ i) i s) (f' := fun i => b (σ i) i) (x := (0 : ℝ))
        (fun i _ => hentry_d (σ i) i)).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)
    refine hp.congr_deriv ?_
    by_cases hσ : σ = 1
    · subst hσ
      simp only [↓reduceIte, Equiv.Perm.coe_one, id_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hprod : ∏ j ∈ Finset.univ.erase i, entry j j 0 = 1 :=
        Finset.prod_eq_one fun j _ => by simp [hentry0]
      rw [hprod, one_mul]
    · simp only [hσ, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      -- Since `σ ≠ 1`, there exists `j ≠ i` with `σ j ≠ j` (a permutation cannot move just 1 element)!
      have hex : ∃ j : Fin m, j ≠ i ∧ σ j ≠ j := by
        by_contra hall; push Not at hall
        apply hσ; apply Equiv.ext; intro k; simp only [Equiv.Perm.coe_one, id_eq]
        by_cases hki : k = i
        · subst hki
          by_contra hne
          have h1 := hall (σ k) hne
          exact hne (σ.injective h1)
        · exact hall k hki
      rcases hex with ⟨j, hji, hσj⟩
      have hprod0 : ∏ k ∈ Finset.univ.erase i, entry (σ k) k 0 = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (by simp [hentry0, hσj])
      rw [hprod0, zero_mul]
  -- Sum over `σ : Equiv.Perm (Fin m)` to get `HasDerivAt (det M) (2 * ∑ i, inner (e i) (L (e i))) 0`:
  have hdet_d : HasDerivAt
      (fun s : ℝ => (Matrix.of fun i j : Fin m => entry i j s).det)
      (2 * ∑ i : Fin m, inner ℝ (e i) (L (e i))) 0 := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (A := fun σ s => (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, entry (σ i) i s)
      (A' := fun σ => (Equiv.Perm.sign σ : ℝ) * (if σ = 1 then ∑ i : Fin m, b i i else 0))
      (x := (0 : ℝ))
      (fun σ _ => (hterm_d σ).const_mul _)
    have hval : (∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℝ) * (if σ = 1 then ∑ i : Fin m, b i i else 0)) =
        2 * ∑ i : Fin m, inner ℝ (e i) (L (e i)) := by
      have h1 : ∀ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℝ) * (if σ = 1 then ∑ i : Fin m, b i i else 0) =
          if σ = 1 then ∑ i : Fin m, b i i else 0 := fun σ => by
        by_cases h : σ = 1
        · subst h; simp
        · simp [h]
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [b, real_inner_comm (L (e i)) (e i)]; ring
    rw [hval] at hsum
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  have hdet0 : (Matrix.of fun i j : Fin m => entry i j 0).det = 1 := by
    have hI : (Matrix.of fun i j : Fin m => entry i j 0) = (1 : Matrix (Fin m) (Fin m) ℝ) := by
      ext i j; simp [hentry0, Matrix.one_apply]
    rw [hI, Matrix.det_one]
  have hsqrt := (Real.hasDerivAt_sqrt (by rw [hdet0]; exact one_ne_zero)).comp 0 hdet_d
  rw [hdet0, Real.sqrt_one] at hsqrt
  exact hsqrt.congr_deriv (by simp only [mul_one]; ring)

/-- `varifoldWeight V` puts zero measure on the complement of `varifoldSupport V`. -/
theorem varifoldWeight_compl_support_eq_zero (V : Measure (Plane n M)) :
    varifoldWeight V (varifoldSupport V)ᶜ = 0 := by
  haveI : SecondCountableTopology M :=
    ((canonicalAmbient M).e.2.1.continuous.isClosedEmbedding
      (canonicalAmbient M).e.2.2.1).isInducing.secondCountableTopology
  let U_null : Set (Set M) := {O : Set M | IsOpen O ∧ varifoldWeight V O = 0}
  have hcov : (varifoldSupport V)ᶜ = ⋃ O ∈ U_null, O := by
    ext x; simp only [mem_compl_iff, varifoldSupport, mem_setOf_eq, not_forall, not_lt,
      nonpos_iff_eq_zero, mem_iUnion, exists_prop, U_null]
    exact ⟨fun ⟨O, hO, hx, h0⟩ => ⟨O, ⟨hO, h0⟩, hx⟩, fun ⟨O, ⟨hO, h0⟩, hx⟩ => ⟨O, hO, hx, h0⟩⟩
  obtain ⟨S, hS_cnt, hS_sub, hS_eq⟩ := TopologicalSpace.isOpen_sUnion_countable U_null (fun _ h => h.1)
  have hcov2 : (varifoldSupport V)ᶜ = ⋃ O ∈ S, O := by
    rw [hcov, ← sUnion_eq_biUnion, ← hS_eq, sUnion_eq_biUnion]
  rw [hcov2]
  exact measure_biUnion_null_iff hS_cnt |>.mpr fun O hO => (hS_sub hO).2

/-- If `varifoldWeight V O > 0` for an open set `O`, then `varifoldSupport V ∩ O` is nonempty. -/
theorem nonempty_varifoldSupport_inter_of_pos {V : Measure (Plane n M)} {O : Set M}
    (hpos : 0 < varifoldWeight V O) : (varifoldSupport V ∩ O).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : O ⊆ (varifoldSupport V)ᶜ := fun x hx hxs => by
    have : x ∈ varifoldSupport V ∩ O := ⟨hxs, hx⟩
    rw [hemp] at this; exact this
  have h0 : varifoldWeight V O = 0 :=
    measure_mono_null hsub (varifoldWeight_compl_support_eq_zero V)
  exact hpos.ne' h0

/-- **Radial dilation lemma:** around any point `x ∈ M`, there exists `r_rad > 0` such that NO
nonzero finite `m`-varifold (`m ≥ 1`) stationary on `M` can be supported inside `B_g(x, r_rad)`. -/
theorem stationary_not_supported_in_small_ball [ConnectedSpace M]
    (hm1 : 1 ≤ m) (g : SymTensor n M) (hg : g ∈ Met n M) (x : M) :
    ∃ r_rad > 0, ∀ W : Measure (Plane n M),
      IsMVarifold m W → IsStationary g W →
      varifoldWeight W (geodesicBall g x r_rad)ᶜ = 0 → W = 0 := by
  obtain ⟨ψ, δ_ψ, hδ_ψ, hψ_sm, hψ_emb, hψ_inj, hψ_0, _, _⟩ :=
    exists_orthonormal_global_chart g hg x
  -- Smooth radial bump `b` on `Eu n` equal to `1` on `closedBall 0 (δ_ψ / 4)` and `0` outside `ball 0 (δ_ψ / 2)`.
  let b : ContDiffBump (0 : Eu n) := ⟨δ_ψ / 4, δ_ψ / 2, by linarith, by linarith⟩
  let Φ_euc : ℝ × Eu n → Eu n := fun sw => (1 + sw.1 * b sw.2) • sw.2
  have hΦ_euc_cd : ContDiff ℝ ∞ Φ_euc :=
    (contDiff_const.add (contDiff_fst.mul (b.contDiff.comp contDiff_snd))).smul contDiff_snd
  let K : Set M := ψ '' Metric.closedBall (0 : Eu n) (δ_ψ / 2)
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).image hψ_sm.continuous
  have hψ_inv : ∀ w : Eu n, Function.invFun ψ (ψ w) = w :=
    Function.leftInverse_invFun hψ_emb.injective
  let Φ : ℝ × M → M := fun sy =>
    if sy.2 ∈ range ψ then ψ (Φ_euc (sy.1, Function.invFun ψ sy.2)) else sy.2
  have hΦ0 : ∀ y, Φ (0, y) = y := fun y => by
    dsimp only [Φ]; split_ifs with hy
    · rcases hy with ⟨w, rfl⟩
      simp [Φ_euc, hψ_inv]
    · rfl
  have hΦ_out : ∀ s y, y ∉ K → Φ (s, y) = y := fun s y hy => by
    dsimp only [Φ]; split_ifs with hyR
    · rcases hyR with ⟨w, rfl⟩
      have hw : w ∉ Metric.closedBall (0 : Eu n) (δ_ψ / 2) := fun h => hy ⟨w, h, rfl⟩
      have hge : δ_ψ / 2 ≤ dist w 0 := le_of_not_ge (by simpa [Metric.mem_closedBall] using hw)
      have hb0 : b w = 0 := b.zero_of_le_dist hge
      simp [Φ_euc, hψ_inv, hb0]
    · rfl
  have hΦ_sm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ := by
    intro ⟨s₀, y₀⟩
    by_cases hy₀ : y₀ ∈ range ψ
    · have hinv := contMDiffOn_invFun_of_openEmbedding hψ_sm hψ_emb hψ_inj
      have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
          (fun sy : ℝ × M => Function.invFun ψ sy.2) (s₀, y₀) :=
        (hinv.contMDiffAt (hψ_emb.isOpen_range.mem_nhds hy₀)).comp (s₀, y₀) contMDiffAt_snd
      have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
          (fun sy : ℝ × M => ψ ((1 + sy.1 * b (Function.invFun ψ sy.2)) • Function.invFun ψ sy.2)) (s₀, y₀) :=
        hψ_sm.contMDiffAt.comp (s₀, y₀)
          ((contMDiffAt_const.add (contMDiffAt_fst.mul (b.contDiff.contMDiff.contMDiffAt.comp (s₀, y₀) h1))).smul h1)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd (hψ_emb.isOpen_range.mem_nhds hy₀)] with sy hsy
      dsimp only [Φ, Φ_euc]; rw [if_pos (show sy.2 ∈ range ψ from hsy)]
    · have hy₀K : y₀ ∉ K := fun h => hy₀ (by rcases h with ⟨w, _, rfl⟩; exact ⟨w, rfl⟩)
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd (hK_comp.isClosed.isOpen_compl.mem_nhds hy₀K)] with sy hsy
      exact hΦ_out sy.1 sy.2 hsy
  -- Extract `J₁` from `planeJacobian_C2_expansion` and evaluate `J₁ P = m` for every `m`-plane `P` at `x`!
  obtain ⟨_, _, J₁, _, _, _, hJ₁_cont, _, hExp⟩ := planeJacobian_C2_expansion g hg Φ hΦ_sm hΦ0
  have hJ₁_at_x : ∀ P : Plane n M, P.pt = x → Module.finrank ℝ P.dir = m → J₁ P = (m : ℝ) := by
    intro P hPx hPm
    -- For `y ∈ ψ '' ball 0 (δ_ψ / 4)`, `Φ (s, y) = ψ ((1 + s) • invFun ψ y)`, so `d(Φ s)_x = (1 + s) • id`!
    have hd_s : ∀ s : ℝ, mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (s, y)) x =
        (1 + s) • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x) := fun s => by
      have hopen : IsOpen (ψ '' Metric.ball (0 : Eu n) (δ_ψ / 4)) :=
        hψ_emb.isOpenMap _ Metric.isOpen_ball
      have hx_in : x ∈ ψ '' Metric.ball (0 : Eu n) (δ_ψ / 4) :=
        ⟨0, Metric.mem_ball_self (by linarith), hψ_0⟩
      have hev : (fun y => Φ (s, y)) =ᶠ[𝓝 x] (fun y => ψ ((1 + s) • Function.invFun ψ y)) := by
        filter_upwards [hopen.mem_nhds hx_in] with y hy
        rcases hy with ⟨w, hw, rfl⟩
        have hb1 : b w = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
        simp only [Φ, Φ_euc, show ψ w ∈ range ψ from ⟨w, rfl⟩, ↓reduceIte, hψ_inv, hb1, mul_one]
      have hinv_md : MDifferentiableAt (𝓡 n) (𝓡 n) (Function.invFun ψ) x :=
        ((contMDiffOn_invFun_of_openEmbedding hψ_sm hψ_emb hψ_inj).contMDiffAt
          (hψ_emb.isOpen_range.mem_nhds ⟨0, hψ_0⟩)).mdifferentiableAt (by simp)
      have hinv0 : Function.invFun ψ x = 0 := by rw [← hψ_0]; exact hψ_inv 0
      have hsmul_md : MDifferentiableAt (𝓡 n) (𝓡 n) (fun w : Eu n => (1 + s) • w) 0 :=
        ((contDiff_id.const_smul (1 + s) : ContDiff ℝ ∞ _).contMDiff).mdifferentiable (by simp) 0
      have hψ_md : MDifferentiableAt (𝓡 n) (𝓡 n) ψ 0 := hψ_sm.mdifferentiable (by simp) 0
      have hc1 : mfderiv (𝓡 n) (𝓡 n) (fun y => ψ ((1 + s) • Function.invFun ψ y)) x =
          (mfderiv (𝓡 n) (𝓡 n) ψ 0).comp
            (((1 + s) • ContinuousLinearMap.id ℝ (Eu n)).comp (mfderiv (𝓡 n) (𝓡 n) (Function.invFun ψ) x)) := by
        have hψ_md0 : MDifferentiableAt (𝓡 n) (𝓡 n) ψ ((1 + s) • (0 : Eu n)) := by simpa using hψ_md
        have h1 := mfderiv_comp x (f := Function.invFun ψ) (g := ψ ∘ fun w : Eu n => (1 + s) • w)
          (by rw [hinv0]; exact hψ_md0.comp 0 hsmul_md) hinv_md
        have h2 := mfderiv_comp (0 : Eu n) (f := fun w : Eu n => (1 + s) • w) (g := ψ)
          hψ_md0 hsmul_md
        have hsmul_d : mfderiv (𝓡 n) (𝓡 n) (fun w : Eu n => (1 + s) • w) 0 =
            (1 + s) • ContinuousLinearMap.id ℝ (Eu n) := by
          have hf : HasFDerivAt (fun w : Eu n => (1 + s) • w) ((1 + s) • ContinuousLinearMap.id ℝ (Eu n)) 0 :=
            (hasFDerivAt_id 0).const_smul (1 + s)
          rw [mfderiv_eu hf.differentiableAt, hf.fderiv]
        change mfderiv (𝓡 n) (𝓡 n) ((ψ ∘ fun w : Eu n => (1 + s) • w) ∘ Function.invFun ψ) x = _
        rw [h1, hinv0, h2, hsmul_d]
        ext v
        simp only [ContinuousLinearMap.comp_apply]
        have haux : ∀ (z : Eu n) (_ : z = 0) (w : Eu n),
            (mfderiv (𝓡 n) (𝓡 n) ψ z w : Eu n) = (mfderiv (𝓡 n) (𝓡 n) ψ 0 w : Eu n) := by
          rintro _ rfl _; rfl
        exact haux _ (smul_zero _) _
      have hcast_M : ∀ (y₁ y₂ : M) (h : y₁ = y₂) (v : TangentSpace (𝓡 n) y₁),
          ((tangentSpaceCast (𝓡 n) y₁ y₂ : TangentSpace (𝓡 n) y₁ →L[ℝ] TangentSpace (𝓡 n) y₂) v : Eu n) = (v : Eu n) := by
        rintro _ _ rfl _; rfl
      have hcomp_id : ∀ u : TangentSpace (𝓡 n) x,
          (mfderiv (𝓡 n) (𝓡 n) ψ 0 (mfderiv (𝓡 n) (𝓡 n) (Function.invFun ψ) x u) : Eu n) = (u : Eu n) := by
        intro u
        have hc := mfderiv_comp x (by rw [hinv0]; exact hψ_md) hinv_md
        have hev_id : (ψ ∘ Function.invFun ψ) =ᶠ[𝓝 x] id := by
          filter_upwards [hψ_emb.isOpen_range.mem_nhds ⟨0, hψ_0⟩] with y hy
          rcases hy with ⟨w, rfl⟩
          simp [hψ_inv]
        have hmf := congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) (ψ (Function.invFun ψ x)) =>
          (L u : Eu n)) hev_id.mfderiv_eq
        have hpt_id : (ψ ∘ Function.invFun ψ) x = id x := by simp [Function.comp_apply, hinv0, hψ_0]
        dsimp only [ContinuousLinearMap.comp_apply] at hmf
        rw [hcast_M (id x) ((ψ ∘ Function.invFun ψ) x) hpt_id.symm, mfderiv_id, ContinuousLinearMap.id_apply] at hmf
        have h1 := congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) (ψ (Function.invFun ψ x)) =>
          (L u : Eu n)) hc
        dsimp only [ContinuousLinearMap.comp_apply] at h1
        rw [hmf] at h1
        have h2 : (mfderiv (𝓡 n) (𝓡 n) ψ (Function.invFun ψ x) (mfderiv (𝓡 n) (𝓡 n) (Function.invFun ψ) x u) : Eu n) =
            (mfderiv (𝓡 n) (𝓡 n) ψ 0 (mfderiv (𝓡 n) (𝓡 n) (Function.invFun ψ) x u) : Eu n) := by
          rw [hinv0]
        rw [← h2]; exact h1.symm
      ext u
      have hmf := congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) (Φ (s, x)) =>
        (L u : Eu n)) hev.mfderiv_eq
      dsimp only [ContinuousLinearMap.comp_apply] at hmf
      have hΦx_eq : ψ ((1 + s) • Function.invFun ψ x) = Φ (s, x) := by
        rw [hinv0, smul_zero, hψ_0]; rw [← hψ_0]
        simp only [Φ, Φ_euc, show ψ 0 ∈ range ψ from ⟨0, rfl⟩, ↓reduceIte, hψ_inv, smul_zero]
      rw [hcast_M _ _ hΦx_eq] at hmf
      change (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (s, y)) x u : Eu n) =
        (((1 + s) • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x)) u : Eu n)
      rw [hmf, hc1]
      change (mfderiv (𝓡 n) (𝓡 n) ψ 0 ((1 + s) • mfderiv (𝓡 n) (𝓡 n) (Function.invFun ψ) x u) : Eu n) =
        (1 + s) • (u : Eu n)
      have hsm : mfderiv (𝓡 n) (𝓡 n) ψ 0 ((1 + s) • mfderiv (𝓡 n) (𝓡 n) (Function.invFun ψ) x u) =
          (1 + s) • mfderiv (𝓡 n) (𝓡 n) ψ 0 (mfderiv (𝓡 n) (𝓡 n) (Function.invFun ψ) x u) :=
        map_smul _ _ _
      exact (congrArg (fun v : TangentSpace (𝓡 n) (ψ 0) => (v : Eu n)) hsm).trans
        (congrArg (fun v : Eu n => (1 + s) • v) (hcomp_id u))
    -- Hence `planeJacobian g (Φ s) P = (1 + s)^m` for `|s| < 1/2`!
    have hpj : ∀ s : ℝ, |s| < 1 / 2 → planeJacobian g (fun y => Φ (s, y)) P = (1 + s) ^ m := by
      intro s hs
      have h1s : 0 < 1 + s := by linarith [(abs_lt.mp hs).1]
      have hΦx : Φ (s, x) = x := by
        rw [← hψ_0]
        simp only [Φ, Φ_euc, show ψ 0 ∈ range ψ from ⟨0, rfl⟩, ↓reduceIte, hψ_inv, smul_zero]
      have hgram : gram g (Φ (s, P.pt)) (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (s, y)) P.pt (Module.finBasis ℝ P.dir i).1) =
          ((1 + s) ^ 2) • gram g P.pt (fun i => (Module.finBasis ℝ P.dir i).1) := by
        rcases P with ⟨pt, dir⟩
        dsimp only at hPx
        subst hPx
        ext i j
        simp only [gram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        have haux : ∀ (y : M) (hy : y = pt) (u v : TangentSpace (𝓡 n) y) (u' v' : TangentSpace (𝓡 n) pt),
            (u : Eu n) = (u' : Eu n) → (v : Eu n) = (v' : Eu n) → g.1 y u v = g.1 pt u' v' := by
          rintro _ rfl u v u' v' hu hv; have hu' : u = u' := hu; have hv' : v = v' := hv; rw [hu', hv']
        rw [haux (Φ (s, pt)) hΦx _ _
          ((1 + s) • (Module.finBasis ℝ dir i).1) ((1 + s) • (Module.finBasis ℝ dir j).1)
          (by rw [hd_s s]; rfl) (by rw [hd_s s]; rfl)]
        simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
      unfold planeJacobian
      rw [hgram, Matrix.det_smul, Fintype.card_fin]
      have hpos : 0 < (gram g P.pt fun i => (Module.finBasis ℝ P.dir i).1).det :=
        det_gram_pos hg P.pt
          ((Module.finBasis ℝ P.dir).linearIndependent.map' P.dir.subtype (Submodule.ker_subtype P.dir))
      rw [mul_div_cancel_right₀ _ hpos.ne', hPm, ← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
    have hd1 : HasDerivAt (fun s => planeJacobian g (fun y => Φ (s, y)) P) (J₁ P) 0 := by
      simpa using (hExp (Measure.dirac P) (by simp)).1
    have hd2 : HasDerivAt (fun s : ℝ => (1 + s) ^ m) (m : ℝ) 0 := by
      have h := (hasDerivAt_pow m (1 + (0 : ℝ))).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ))
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp)
    exact hd1.unique (hd2.congr_of_eventuallyEq (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      exact hpj s (by simpa [Metric.mem_ball, Real.dist_eq] using hs)))
  -- By compactness of the fiber `{P | P.pt = x ∧ finrank P.dir = m}` and continuity of `J₁`,
  -- there is `r_rad > 0` such that `(m : ℝ) / 2 ≤ J₁ P` whenever `P.pt ∈ B_g(x, r_rad)` and `finrank P.dir = m`!
  have hex_r : ∃ r_rad > 0, ∀ P : Plane n M, P.pt ∈ geodesicBall g x r_rad →
      Module.finrank ℝ P.dir = m → (m : ℝ) / 2 ≤ J₁ P := by
    by_contra hno; push Not at hno
    have hseq : ∀ k : ℕ, ∃ P : Plane n M, P.pt ∈ geodesicBall g x (1 / ((k : ℝ) + 1)) ∧
        Module.finrank ℝ P.dir = m ∧ J₁ P < (m : ℝ) / 2 :=
      fun k => hno (1 / ((k : ℝ) + 1)) (by positivity)
    choose P hPb hPm hPJ using hseq
    obtain ⟨P₀, _, φ, hφ, hP_lim⟩ := isCompact_univ.isSeqCompact (fun k => mem_univ (P k))
    have hpt_lim : Tendsto (fun k => (P (φ k)).pt) atTop (𝓝 P₀.pt) :=
      (continuous_plane_pt.tendsto P₀).comp hP_lim
    have hdist_lim : Tendsto (fun k => riemDist g x (P (φ k)).pt) atTop (𝓝 (riemDist g x P₀.pt)) :=
      ((continuous_riemDist_left g x).tendsto P₀.pt).comp hpt_lim
    have hr0 : Tendsto (fun k => ENNReal.ofReal (1 / (((φ k : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
    have hdist0' : riemDist g x P₀.pt = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto hdist_lim hr0 (Eventually.of_forall fun k => (hPb (φ k)).le)) bot_le
    have hP₀x : P₀.pt = x := by
      by_contra hne
      -- `riemDist g x P₀.pt = 0 → P₀.pt = x`! Use `exists_geodesicBall_subset_of_isOpen` on `{x}ᶜ`?
      -- Even simpler: `P₀.pt ∉ {x}` is open, so `exists_geodesicBall_subset_of_isOpen` gives `r > 0` with `B_g(P₀.pt, r) ⊆ {x}ᶜ`,
      -- contradicting `riemDist g P₀.pt x = riemDist g x P₀.pt = 0 < ENNReal.ofReal r`!
      obtain ⟨r, hr, hsub⟩ := exists_geodesicBall_subset_of_isOpen g hg isClosed_singleton.isOpen_compl hne
      have hx_in : x ∈ geodesicBall g P₀.pt r := by
        change riemDist g P₀.pt x < ENNReal.ofReal r
        rw [riemDist_symm, hdist0']
        exact ENNReal.ofReal_pos.mpr hr
      exact hsub hx_in rfl
    have hP₀m : Module.finrank ℝ P₀.dir = m :=
      (isClosed_finrank_eq M m).mem_of_tendsto hP_lim (Eventually.of_forall fun k => hPm (φ k))
    have hJ_lim : Tendsto (fun k => J₁ (P (φ k))) atTop (𝓝 (J₁ P₀)) :=
      (hJ₁_cont.tendsto P₀).comp hP_lim
    have hle : J₁ P₀ ≤ (m : ℝ) / 2 := le_of_tendsto hJ_lim (Eventually.of_forall fun k => (hPJ (φ k)).le)
    rw [hJ₁_at_x P₀ hP₀x hP₀m] at hle
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    linarith
  rcases hex_r with ⟨r_rad, hr_rad, hJ₁_lb⟩
  refine ⟨r_rad, hr_rad, fun W hWm hWstat hWsupp => ?_⟩
  haveI : IsFiniteMeasure W := ⟨hWm.1.lt_top⟩
  have hJ₁_zero : ∫ P, J₁ P ∂W = 0 := (hExp W hWm.1).1.unique (hWstat.2 Φ hΦ_sm hΦ0)
  have hBm : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' geodesicBall g x r_rad) :=
    ((isOpen_geodesicBall g x r_rad).preimage continuous_plane_pt).measurableSet
  have hW_compl : W (Plane.pt ⁻¹' geodesicBall g x r_rad)ᶜ = 0 := by
    have h1 := hWsupp
    rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable (isOpen_geodesicBall g x r_rad).measurableSet.compl] at h1
    exact h1
  have hae_ball : ∀ᵐ P ∂W, P.pt ∈ geodesicBall g x r_rad := ae_iff.mpr hW_compl
  have hae_rank : ∀ᵐ P ∂W, Module.finrank ℝ P.dir = m := ae_iff.mpr hWm.2
  have hae_lb : ∀ᵐ P ∂W, (m : ℝ) / 2 ≤ J₁ P := by
    filter_upwards [hae_ball, hae_rank] with P hPb hPm
    exact hJ₁_lb P hPb hPm
  have hint_le : ((m : ℝ) / 2) * W.real univ ≤ ∫ P, J₁ P ∂W := by
    have h1 := integral_mono_ae (integrable_const (μ := W) ((m : ℝ) / 2))
      (hJ₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hae_lb
    simpa [Measure.real, smul_eq_mul, mul_comm] using h1
  rw [hJ₁_zero] at hint_le
  have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hW_real_le : W.real univ ≤ 0 := nonpos_of_mul_nonpos_right hint_le hm_pos
  have hW_real0 : W.real univ = 0 := le_antisymm hW_real_le ENNReal.toReal_nonneg
  have hW_univ0 : W univ = 0 := (ENNReal.toReal_eq_zero_iff (W univ)).mp hW_real0 |>.resolve_right hWm.1
  exact Measure.measure_univ_eq_zero.mp hW_univ0

/-- Two finite Borel measures on `TorusN n` whose restrictions to an open set `O` agree on all
smooth functions compactly supported in `O` have equal restrictions to `O`! -/
theorem measure_restrict_eq_of_forall_contMDiff_integral_eq
    {μ ν : Measure (TorusN.toClosedManifold n)} (hμ : μ univ ≠ ⊤) (hν : ν univ ≠ ⊤)
    {O : Set (TorusN.toClosedManifold n)} (hO : IsOpen O)
    (heq : ∀ φ : TorusN.toClosedManifold n → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ →
      (∀ p, p ∉ O → φ p = 0) → (∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ p, p ∉ K → φ p = 0) →
      ∫ p, φ p ∂μ = ∫ p, φ p ∂ν) :
    μ.restrict O = ν.restrict O := by
  haveI : IsFiniteMeasure μ := ⟨hμ.lt_top⟩
  haveI : IsFiniteMeasure ν := ⟨hν.lt_top⟩
  -- First show `μ U = ν U` for every open `U ⊆ O` by compact exhaustion + `exists_contMDiff_cutoff`!
  have hopen_eq : ∀ U : Set (TorusN.toClosedManifold n), IsOpen U → U ⊆ O → μ U = ν U := by
    intro U hU hUO
    let g0 := TorusN.gFlat n
    have hg0 : g0 ∈ Met n (TorusN.toClosedManifold n) := TorusN.gFlat_mem_Met n
    -- Exhaust `U` by compact sets `C k := {p | (1 / (k + 1)) ≤ dist_emb(p, Uᶜ)}` using `canonicalAmbient`!
    let A := canonicalAmbient (TorusN.toClosedManifold n)
    let C : ℕ → Set (TorusN.toClosedManifold n) := fun k =>
      if hUc : Uᶜ.Nonempty then
        {p | (1 : ℝ) / ((k : ℝ) + 1) ≤ Metric.infDist (A.e.1 p) (A.e.1 '' Uᶜ)}
      else univ
    have hC_sub : ∀ k, C k ⊆ U := fun k p hp => by
      dsimp only [C] at hp
      split_ifs at hp with hUc
      · by_contra hpU
        simp only [mem_setOf_eq] at hp
        have h0 : Metric.infDist (A.e.1 p) (A.e.1 '' Uᶜ) = 0 :=
          Metric.infDist_zero_of_mem ⟨p, hpU, rfl⟩
        rw [h0] at hp
        exact not_lt.mpr hp (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
      · by_contra hpU; exact hUc ⟨p, hpU⟩
    have hC_comp : ∀ k, IsCompact (C k) := fun k => by
      dsimp only [C]; split_ifs with hUc
      · exact (isClosed_le continuous_const
          ((Metric.continuous_infDist_pt _).comp A.e.2.1.continuous)).isCompact
      · exact isCompact_univ
    have hC_union : (⋃ k : ℕ, C k) = U := by
      ext p; constructor
      · rintro h; rcases mem_iUnion.mp h with ⟨k, hk⟩; exact hC_sub k hk
      · intro hpU
        by_cases hUc : Uᶜ.Nonempty
        · have hcl : IsClosed (A.e.1 '' Uᶜ) := (hU.isClosed_compl.isCompact.image A.e.2.1.continuous).isClosed
          have hnot : A.e.1 p ∉ A.e.1 '' Uᶜ := by
            rintro ⟨q, hq, hqe⟩; exact hq (A.e.2.2.1 hqe ▸ hpU)
          have hpos : 0 < Metric.infDist (A.e.1 p) (A.e.1 '' Uᶜ) :=
            (hcl.notMem_iff_infDist_pos (hUc.image A.e.1)).mp hnot
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / Metric.infDist (A.e.1 p) (A.e.1 '' Uᶜ))
          refine mem_iUnion.mpr ⟨k, ?_⟩
          simp only [C, hUc, ↓reduceDIte, mem_setOf_eq]
          have hlt : 1 / ((k : ℝ) + 1) < Metric.infDist (A.e.1 p) (A.e.1 '' Uᶜ) := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : 1 / Metric.infDist (A.e.1 p) (A.e.1 '' Uᶜ) < (k : ℝ) + 1 := lt_trans hk (by linarith)
            rw [div_lt_iff₀ hpos] at h1; linarith
          exact hlt.le
        · exact mem_iUnion.mpr ⟨0, by simp [C, hUc]⟩
    -- For each `k`, choose smooth `φ k` with `1_{C k} ≤ φ k ≤ 1_U` and compact support inside `U`!
    have hex_φ : ∀ k : ℕ, ∃ φ : TorusN.toClosedManifold n → ℝ,
        ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ ∧ (∀ p, 0 ≤ φ p) ∧ (∀ p, φ p ≤ 1) ∧
        (∀ p ∈ C k, φ p = 1) ∧ (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ p, p ∉ K → φ p = 0) := fun k => by
      obtain ⟨χ, hχ_sm, ⟨W, _, hCW, hχW⟩, hχ_tsupp⟩ :=
        exists_contMDiff_cutoff (M := TorusN.toClosedManifold n) (hC_comp k) hU (hC_sub k)
      refine ⟨Real.smoothTransition ∘ χ, Real.smoothTransition.contDiff.contMDiff.comp hχ_sm,
        fun p => Real.smoothTransition.nonneg _, fun p => Real.smoothTransition.le_one _,
        fun p hp => by simp [hχW p (hCW hp), Real.smoothTransition.one_of_one_le le_rfl],
        tsupport χ, (isClosed_tsupport χ).isCompact, hχ_tsupp, fun p hp => by
          simp [image_eq_zero_of_notMem_tsupport hp, Real.smoothTransition.zero_of_nonpos le_rfl]⟩
    choose φ hφ_sm hφ0 hφ1 hφC K_φ hK_comp hK_sub hφ_out using hex_φ
    -- `φ k p → U.indicator 1 p` pointwise!
    have hpt : ∀ p, Tendsto (fun k => φ k p) atTop (𝓝 (U.indicator (fun _ => (1 : ℝ)) p)) := fun p => by
      by_cases hp : p ∈ U
      · rw [Set.indicator_of_mem hp]
        rw [← hC_union] at hp
        rcases mem_iUnion.mp hp with ⟨k₀, hk₀⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop k₀] with k hk
        have hmono : C k₀ ⊆ C k := fun q hq => by
          dsimp only [C] at hq ⊢; split_ifs at hq ⊢ with hUc
          · have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
            exact hle.trans hq
          · trivial
        exact (hφC k p (hmono hk₀)).symm
      · rw [Set.indicator_of_notMem hp]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
        exact (hφ_out k p fun h => hp (hK_sub k h)).symm
    have hlim_μ : Tendsto (fun k => ∫ p, φ k p ∂μ) atTop (𝓝 (μ.real U)) := by
      have h1 := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
        (fun k => (hφ_sm k).continuous.aestronglyMeasurable)
        (integrable_const (μ := μ) (1 : ℝ))
        (fun k => Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 k p)]; exact hφ1 k p)
        (Eventually.of_forall hpt)
      simpa [integral_indicator hU.measurableSet, setIntegral_const, smul_eq_mul, mul_one] using h1
    have hlim_ν : Tendsto (fun k => ∫ p, φ k p ∂ν) atTop (𝓝 (ν.real U)) := by
      have h1 := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
        (fun k => (hφ_sm k).continuous.aestronglyMeasurable)
        (integrable_const (μ := ν) (1 : ℝ))
        (fun k => Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 k p)]; exact hφ1 k p)
        (Eventually.of_forall hpt)
      simpa [integral_indicator hU.measurableSet, setIntegral_const, smul_eq_mul, mul_one] using h1
    have hint_eq : ∀ k, ∫ p, φ k p ∂μ = ∫ p, φ k p ∂ν := fun k =>
      heq (φ k) (hφ_sm k) (fun p hp => hφ_out k p fun h => hp (hUO (hK_sub k h)))
        ⟨K_φ k, hK_comp k, (hK_sub k).trans hUO, hφ_out k⟩
    simp_rw [hint_eq] at hlim_μ
    have hreal_eq : μ.real U = ν.real U := tendsto_nhds_unique hlim_μ hlim_ν
    exact (ENNReal.toReal_eq_toReal_iff'
      (ne_top_of_le_ne_top hμ (measure_mono (subset_univ _)))
      (ne_top_of_le_ne_top hν (measure_mono (subset_univ _)))).mp hreal_eq
  -- By `Measure.ext_of_generateFrom_of_iUnion` / `MeasurableSet.induction_on_open` on `μ.restrict O` and `ν.restrict O`!
  have hmu_O : μ.restrict O univ = ν.restrict O univ := by
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact hopen_eq O hO subset_rfl
  ext s hs
  refine MeasurableSet.induction_on_open
    (C := fun t _ => μ.restrict O t = ν.restrict O t)
    (fun U hU => by
      rw [Measure.restrict_apply hU.measurableSet, Measure.restrict_apply hU.measurableSet]
      exact hopen_eq (U ∩ O) (hU.inter hO) inter_subset_right)
    (fun t ht ih => by
      have hfin1 : μ.restrict O t ≠ ⊤ := by
        rw [Measure.restrict_apply ht]; exact ne_top_of_le_ne_top hμ (measure_mono (subset_univ _))
      have hfin2 : ν.restrict O t ≠ ⊤ := by
        rw [Measure.restrict_apply ht]; exact ne_top_of_le_ne_top hν (measure_mono (subset_univ _))
      rw [measure_compl ht hfin1, measure_compl ht hfin2, hmu_O, ih])
    (fun f hdisj hf ih => by
      rw [measure_iUnion hdisj hf, measure_iUnion hdisj hf]
      congr 1; funext i; exact ih i)
    s hs

/-- A countable sum of `{0, 1}` in `ℝ≥0∞` that is finite (`< ⊤`) equals a natural number `(k : ℝ≥0∞)`. -/
theorem exists_nat_of_tsum_indicator_one_lt_top {α : Type*} (E : ℕ → Set α) (x : α)
    (hfin : (∑' k : ℕ, (E k).indicator (fun _ => (1 : ℝ≥0∞)) x) < ⊤) :
    ∃ k : ℕ, (∑' j : ℕ, (E j).indicator (fun _ => (1 : ℝ≥0∞)) x) = (k : ℝ≥0∞) := by
  let S : Set ℕ := {j : ℕ | x ∈ E j}
  have hS_fin : S.Finite := by
    by_contra hinf
    have hge : ∀ N : ℕ, (N : ℝ≥0∞) ≤ ∑' j : ℕ, (E j).indicator (fun _ => (1 : ℝ≥0∞)) x := fun N => by
      obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
      calc (N : ℝ≥0∞) = ∑ j ∈ F, (1 : ℝ≥0∞) := by simp [hFcard]
        _ = ∑ j ∈ F, (E j).indicator (fun _ => (1 : ℝ≥0∞)) x :=
            Finset.sum_congr rfl fun j hj =>
              (Set.indicator_of_mem (show x ∈ E j from hFS hj) (fun _ => (1 : ℝ≥0∞))).symm
        _ ≤ ∑' j : ℕ, (E j).indicator (fun _ => (1 : ℝ≥0∞)) x := ENNReal.sum_le_tsum F
    have htop : (∑' j : ℕ, (E j).indicator (fun _ => (1 : ℝ≥0∞)) x) = ⊤ :=
      top_unique (le_of_forall_lt fun c hc => by
        obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hc.ne
        exact hN.trans_le (hge N))
    exact hfin.ne htop
  refine ⟨hS_fin.toFinset.card, ?_⟩
  rw [tsum_eq_sum (s := hS_fin.toFinset) fun j hj => by
    have : x ∉ E j := fun h => hj (hS_fin.mem_toFinset.mpr h)
    exact Set.indicator_of_notMem this _]
  calc ∑ j ∈ hS_fin.toFinset, (E j).indicator (fun _ => (1 : ℝ≥0∞)) x
      = ∑ j ∈ hS_fin.toFinset, (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun j hj => Set.indicator_of_mem (show x ∈ E j from hS_fin.mem_toFinset.mp hj) _
    _ = (hS_fin.toFinset.card : ℝ≥0∞) := by simp

/-- **Stationarity passes to limits along converging metrics `s_j → g`:**
if `s_j → g` in `Met k M'`, `V_j → W` weakly with finite mass, and each `V_j` is stationary for
`s_j` in an open set `U`, then `W` is stationary for `g` in `U`. -/
theorem isStationaryIn_of_varifoldTendsto_varying {k : ℕ} {M' : ClosedManifold k}
    {s : ℕ → SymTensor k M'} {g : SymTensor k M'}
    (hs_met : ∀ j, s j ∈ Met k M') (hg : g ∈ Met k M') (hs : Tendsto s atTop (𝓝 g))
    {U : Set M'} {V : ℕ → Measure (Plane k M')} {W : Measure (Plane k M')}
    (hlim : VarifoldTendsto V W) (hW_fin : W univ ≠ ⊤)
    (hV_fin : ∀ j, (V j) univ ≠ ⊤) (hV_stat : ∀ j, IsStationaryIn (s j) U (V j)) :
    IsStationaryIn g U W := by
  -- Identical to the first-variation half of `isStableIn_of_varifoldTendsto_varying`!
  have hlim_unif : ∀ (r₀ : ℝ) (hr₀ : 0 < r₀) (J : ℝ × Plane k M' → ℝ)
      (hJ : ContinuousOn J (Icc 0 r₀ ×ˢ univ)) (ν : ℕ → ℕ) (hν : StrictMono ν),
      Tendsto (fun j => ∫ P, J ((1 / 2 : ℝ) ^ j, P) ∂(V (ν j))) atTop
        (𝓝 (∫ P, J (0, P) ∂W)) := by
    intro r₀ hr₀ J hJ ν hν
    have hV_lim' : VarifoldTendsto (fun j => V (ν j)) W := fun φ => (hlim φ).comp hν.tendsto_atTop
    have htot : Tendsto (fun j => (V (ν j)).real univ) atTop (𝓝 (W.real univ)) := by
      have h1 := hV_lim' (BoundedContinuousFunction.const (Plane k M') (1 : ℝ))
      simpa [measureReal_def] using h1
    obtain ⟨B, hB⟩ := htot.bddAbove_range
    have hJ0_cont : Continuous (fun P : Plane k M' => J (0, P)) :=
      hJ.comp_continuous (continuous_const.prodMk continuous_id) fun P => ⟨⟨le_rfl, hr₀.le⟩, mem_univ P⟩
    have hlim0 := hV_lim' (BoundedContinuousFunction.mkOfCompact ⟨fun P => J (0, P), hJ0_cont⟩)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hunif : ∃ r_ε > 0, r_ε ≤ r₀ ∧ ∀ r ∈ Icc (0 : ℝ) r_ε, ∀ P : Plane k M',
        |J (r, P) - J (0, P)| ≤ ε / (2 * max B 1) := by
      by_contra hno; push Not at hno
      have hseq : ∀ l : ℕ, ∃ (r : ℝ) (P : Plane k M'), r ∈ Icc (0 : ℝ) (min r₀ (1 / ((l : ℝ) + 1))) ∧
          ε / (2 * max B 1) < |J (r, P) - J (0, P)| := fun l => by
        obtain ⟨r, hr, P, hbad⟩ := hno (min r₀ (1 / ((l : ℝ) + 1))) (lt_min hr₀ (by positivity)) (min_le_left _ _)
        exact ⟨r, P, hr, hbad⟩
      choose r P hr hbad using hseq
      obtain ⟨P₀, _, ψ, hψ, hP_lim⟩ := isCompact_univ.isSeqCompact (fun l => mem_univ (P l))
      have hr_lim : Tendsto (fun l => r (ψ l)) atTop (𝓝 0) :=
        squeeze_zero (fun l => (hr (ψ l)).1) (fun l => (hr (ψ l)).2.trans (min_le_right _ _))
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
      have hJ_lim : Tendsto (fun l => J (r (ψ l), P (ψ l))) atTop (𝓝 (J (0, P₀))) :=
        (hJ.continuousWithinAt ⟨⟨le_rfl, hr₀.le⟩, mem_univ P₀⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hr_lim.prodMk_nhds hP_lim)
            (Eventually.of_forall fun l => ⟨⟨(hr (ψ l)).1, (hr (ψ l)).2.trans (min_le_left _ _)⟩, mem_univ _⟩))
      have hJ0_lim : Tendsto (fun l => J (0, P (ψ l))) atTop (𝓝 (J (0, P₀))) :=
        (hJ0_cont.tendsto P₀).comp hP_lim
      have hdiff_lim : Tendsto (fun l => |J (r (ψ l), P (ψ l)) - J (0, P (ψ l))|) atTop (𝓝 0) := by
        simpa using (hJ_lim.sub hJ0_lim).abs
      obtain ⟨l, hl⟩ := (hdiff_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / (2 * max B 1)))).exists
      linarith [hbad (ψ l)]
    obtain ⟨r_ε, hr_ε, hr_ε_le, hJ_unif⟩ := hunif
    have hpow_lim : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [hpow_lim.eventually (Iio_mem_nhds hr_ε),
      hlim0.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with j hj_pow hj_lim
    have : IsFiniteMeasure (V (ν j)) := ⟨(hV_fin (ν j)).lt_top⟩
    have hpow_mem : (1 / 2 : ℝ) ^ j ∈ Icc (0 : ℝ) r_ε := ⟨by positivity, hj_pow.le⟩
    have hJj_cont : Continuous (fun P : Plane k M' => J ((1 / 2 : ℝ) ^ j, P)) :=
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
  let ν : ℕ → ℕ := Nat.rec (ν₀ 0) fun l prev => max (ν₀ (l + 1)) (prev + 1)
  have hν_ge : ∀ j, ν₀ j ≤ ν j := fun j => by cases j with | zero => exact le_rfl | succ l => exact le_max_left _ _
  have hν_mono : StrictMono ν := strictMono_nat_of_lt_succ fun l =>
    lt_of_lt_of_le (Nat.lt_succ_self (ν l)) (le_max_right _ _)
  obtain ⟨γ, hγ, hγj, hγ0⟩ := hν₀ ν hν_ge
  intro Φ K hΦ hΦ0 hK hKU hsupp
  obtain ⟨r₀, J₁, _, hr₀, hJ₁_cont, _, hderiv⟩ :=
    planeJacobian_C2_along_metricPath hγ (hγ0.symm ▸ hg) Φ hΦ hΦ0
  have hW_d := (hderiv 0 ⟨le_rfl, hr₀.le⟩ (hγ0.symm ▸ hg) W hW_fin).1
  rw [hγ0] at hW_d
  have hlim1 := hlim_unif r₀ hr₀ J₁ hJ₁_cont ν hν_mono
  have hpow_lim : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hev0 : ∀ᶠ j in atTop, ∫ P, J₁ ((1 / 2 : ℝ) ^ j, P) ∂(V (ν j)) = 0 := by
    filter_upwards [hpow_lim.eventually (Iio_mem_nhds hr₀)] with j hj_pow
    have hdj := (hderiv ((1 / 2 : ℝ) ^ j) ⟨by positivity, hj_pow.le⟩
      (by rw [hγj j]; exact hs_met (ν j)) (V (ν j)) (hV_fin (ν j))).1
    rw [hγj j] at hdj
    exact hdj.unique (hV_stat (ν j) Φ K hΦ hΦ0 hK hKU hsupp)
  have hW0 : ∫ P, J₁ (0, P) ∂W = 0 :=
    tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))
  rwa [hW0] at hW_d

/-- Restricting an integral `m`-varifold to the preimage of an open set `O ⊆ M` preserves
`IsIntegralVarifold m g` (by compact inner exhaustion of each piece domain intersected with `F_l⁻¹ O`). -/
theorem isIntegralVarifold_restrict_isOpen {k m : ℕ} {M' : ClosedManifold k}
    (g : SymTensor k M') {V : Measure (Plane k M')} (hV : IsIntegralVarifold m g V)
    {O : Set M'} (hO : IsOpen O) :
    IsIntegralVarifold m g (V.restrict (Plane.pt ⁻¹' O)) := by
  classical
  rcases hV with ⟨hfin, F, K, hFK, hV_eq⟩
  have hOm : MeasurableSet (Plane.pt (n := k) (M := M') ⁻¹' O) :=
    (hO.preimage continuous_plane_pt).measurableSet
  have hdecomp : ∀ l : ℕ, ∃ C : ℕ → Set (Eu m),
      (∀ r, IsCompact (C r) ∧ C r ⊆ K l ∩ F l ⁻¹' O) ∧
      Pairwise (Function.onFun Disjoint C) ∧
      volume ((K l ∩ F l ⁻¹' O) \ ⋃ r, C r) = 0 := by
    intro l
    rcases hFK l with ⟨hKl, _, U, hU, hKU, hC1, _⟩
    let D : Set (Eu m) := K l ∩ F l ⁻¹' O
    have hDm : MeasurableSet D := by
      have h1 : D = K l ∩ (U ∩ F l ⁻¹' O) := by
        ext y; exact ⟨fun ⟨a, b⟩ => ⟨a, hKU a, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
      rw [h1]
      exact hKl.measurableSet.inter (hC1.continuousOn.isOpen_inter_preimage hU hO).measurableSet
    have hD_fin : volume D ≠ ⊤ :=
      ne_top_of_le_ne_top hKl.measure_lt_top.ne (measure_mono inter_subset_left)
    let recBuild : ℕ → {p : Set (Eu m) × Set (Eu m) // IsCompact p.1 ∧ p.1 ⊆ D ∧ MeasurableSet p.2 ∧ p.2 ⊆ D} :=
      Nat.rec
        (let h0 := hDm.exists_isCompact_diff_lt hD_fin
            (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / ((0 : ℝ) + 1))).ne';
          ⟨(h0.choose, D \ h0.choose), h0.choose_spec.2.1, h0.choose_spec.1,
            hDm.diff h0.choose_spec.2.1.measurableSet, diff_subset⟩)
        (fun r prev =>
          let hr := prev.2.2.2.1.exists_isCompact_diff_lt
            (ne_top_of_le_ne_top hD_fin (measure_mono prev.2.2.2.2))
            (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (((r + 1 : ℕ) : ℝ) + 1))).ne';
          ⟨(hr.choose, prev.1.2 \ hr.choose), hr.choose_spec.2.1, hr.choose_spec.1.trans prev.2.2.2.2,
            prev.2.2.2.1.diff hr.choose_spec.2.1.measurableSet, diff_subset.trans prev.2.2.2.2⟩)
    let C : ℕ → Set (Eu m) := fun r => (recBuild r).1.1
    let rem : ℕ → Set (Eu m) := fun r => (recBuild r).1.2
    have hrem_step : ∀ r, rem (r + 1) = rem r \ C (r + 1) := fun _ => rfl
    have hrem_anti : Antitone rem := antitone_nat_of_succ_le fun r => by rw [hrem_step]; exact diff_subset
    have hC_sub_rem : ∀ r, C (r + 1) ⊆ rem r := fun r =>
      (Classical.choose_spec ((recBuild r).2.2.2.1.exists_isCompact_diff_lt
        (ne_top_of_le_ne_top hD_fin (measure_mono (recBuild r).2.2.2.2))
        (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (((r + 1 : ℕ) : ℝ) + 1))).ne')).1
    have hrem_disj : ∀ r, Disjoint (C r) (rem r) := fun r => by cases r <;> exact disjoint_sdiff_self_right
    have hrem_vol : ∀ r, volume (rem r) < ENNReal.ofReal (1 / ((r : ℝ) + 1)) := fun r => by
      cases r with
      | zero =>
        convert (Classical.choose_spec (hDm.exists_isCompact_diff_lt hD_fin
          (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / ((0 : ℝ) + 1))).ne')).2.2 using 2
        simp
      | succ r =>
        exact (Classical.choose_spec ((recBuild r).2.2.2.1.exists_isCompact_diff_lt
          (ne_top_of_le_ne_top hD_fin (measure_mono (recBuild r).2.2.2.2))
          (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (((r + 1 : ℕ) : ℝ) + 1))).ne')).2.2
    have hrem_eq : ∀ r, D \ ⋃ i ≤ r, C i ⊆ rem r := fun r => by
      induction r with
      | zero => intro y ⟨hy1, hy2⟩; exact ⟨hy1, fun h => hy2 (mem_iUnion₂.mpr ⟨0, le_rfl, h⟩)⟩
      | succ r ih =>
        intro y ⟨hy1, hy2⟩; rw [hrem_step]
        refine ⟨ih ⟨hy1, fun h => hy2 ?_⟩, fun h => hy2 (mem_iUnion₂.mpr ⟨r + 1, le_rfl, h⟩)⟩
        rcases mem_iUnion₂.mp h with ⟨i, hi, hyi⟩
        exact mem_iUnion₂.mpr ⟨i, hi.trans (Nat.le_succ r), hyi⟩
    refine ⟨C, fun r => ⟨(recBuild r).2.1, (recBuild r).2.2.1⟩, ?_, ?_⟩
    · intro r₁ r₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hlt
        have hstep : C (j + r₁.succ) ⊆ rem (r₁ + j) := by
          rw [show j + r₁.succ = (r₁ + j) + 1 by omega]; exact hC_sub_rem (r₁ + j)
        exact (hrem_disj r₁).mono_right (hstep.trans (hrem_anti (Nat.le_add_right r₁ j)))
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hgt
        have hstep : C (j + r₂.succ) ⊆ rem (r₂ + j) := by
          rw [show j + r₂.succ = (r₂ + j) + 1 by omega]; exact hC_sub_rem (r₂ + j)
        exact ((hrem_disj r₂).mono_right (hstep.trans (hrem_anti (Nat.le_add_right r₂ j)))).symm
    · refine le_antisymm ?_ bot_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      rw [zero_add]
      obtain ⟨r, hr⟩ := exists_nat_gt (1 / (ε : ℝ))
      have hsub : D \ ⋃ i, C i ⊆ rem r := fun y ⟨hy1, hy2⟩ =>
        hrem_eq r ⟨hy1, fun h => hy2 (by rcases mem_iUnion₂.mp h with ⟨i, _, hyi⟩; exact mem_iUnion.mpr ⟨i, hyi⟩)⟩
      calc volume (D \ ⋃ i, C i) ≤ volume (rem r) := measure_mono hsub
        _ ≤ ENNReal.ofReal (1 / ((r : ℝ) + 1)) := (hrem_vol r).le
        _ ≤ (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]
          have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
          have hlt : 1 / (ε : ℝ) < (r : ℝ) + 1 := lt_trans hr (by linarith)
          rw [div_lt_iff₀ hε_pos] at hlt
          rw [div_le_iff₀ (by positivity)]
          simpa [ENNReal.coe_toReal, mul_comm] using hlt.le
  choose C hC_prop hC_disj hC_null using hdecomp
  refine ⟨ne_top_of_le_ne_top hfin (Measure.restrict_apply_le _ _),
    fun j => F (Nat.unpair j).1, fun j => C (Nat.unpair j).1 (Nat.unpair j).2, fun j => ?_, ?_⟩
  · let l := (Nat.unpair j).1; let r := (Nat.unpair j).2
    rcases hFK l with ⟨hKl, hInjl, U, hU, hKU, hC1, hdF⟩
    have hsub : C l r ⊆ K l := (hC_prop l r).2.trans inter_subset_left
    exact ⟨(hC_prop l r).1, hInjl.mono hsub, U, hU, hsub.trans hKU, hC1, fun y hy => hdF y (hsub hy)⟩
  · have hpiece_split : ∀ l : ℕ,
        (pieceVarifold g (F l) (K l)).restrict (Plane.pt ⁻¹' O) =
          Measure.sum fun r => pieceVarifold g (F l) (C l r) := fun l => by
      rcases hFK l with ⟨hKl, hInjl, U, hU, hKU, hC1, hdF⟩
      have hC1p : IsC1Piece m M' (F l) (K l) :=
        ⟨hKl.measurableSet, (hKl.image_of_continuousOn (hC1.continuousOn.mono hKU)).isClosed.measurableSet,
          hInjl, U, hU, by rwa [hKl.isClosed.closure_eq], by rwa [hKl.isClosed.closure_eq],
          hC1, by rwa [hKl.isClosed.closure_eq]⟩
      rw [pieceVarifold_restrict_pt g hC1p hO.measurableSet]
      let D := K l ∩ F l ⁻¹' O
      have hC1_D : IsC1Piece m M' (F l) D := hC1p.inter_preimage hO.measurableSet
      have hvol : volume.restrict D = Measure.sum fun r => volume.restrict (C l r) := by
        ext s hs
        rw [Measure.restrict_apply hs, Measure.sum_apply _ hs]
        simp_rw [Measure.restrict_apply hs]
        rw [← measure_iUnion (fun a b hab => (hC_disj l hab).mono inter_subset_right inter_subset_right)
          (fun r => hs.inter (hC_prop l r).1.measurableSet), ← inter_iUnion]
        have hsp : s ∩ D = (s ∩ ⋃ r, C l r) ∪ (s ∩ (D \ ⋃ r, C l r)) := by
          ext y; constructor
          · rintro ⟨a, b⟩; by_cases h : y ∈ ⋃ r, C l r; exact Or.inl ⟨a, h⟩; exact Or.inr ⟨a, b, h⟩
          · rintro (⟨a, h⟩ | ⟨a, b, _⟩)
            · rcases mem_iUnion.mp h with ⟨r, hr⟩; exact ⟨a, (hC_prop l r).2 hr⟩
            · exact ⟨a, b⟩
        rw [hsp]
        have h0 : volume (s ∩ (D \ ⋃ r, C l r)) = 0 := measure_mono_null inter_subset_right (hC_null l)
        exact le_antisymm ((measure_union_le _ _).trans (by rw [h0, add_zero])) (measure_mono subset_union_left)
      let f_d : Eu m → ℝ≥0∞ := fun y => ENNReal.ofReal (areaDensity g (F l) y)
      have hwd : (volume.restrict D).withDensity f_d = Measure.sum fun r => (volume.restrict (C l r)).withDensity f_d := by
        ext s hs; rw [withDensity_apply _ hs, hvol, Measure.sum_apply _ hs]
        simp_rw [withDensity_apply _ hs]; rw [Measure.restrict_sum_of_countable, lintegral_sum_measure]
      let P₀ : Plane k M' := ⟨Classical.arbitrary M', ⊥⟩
      let tp : Eu m → Plane k M' := fun y => if y ∈ D then tangentPlaneMap (F l) y else P₀
      have hDm : MeasurableSet D := hC1_D.1
      have htp_meas : Measurable tp := by
        have hcont_on := hC1_D.continuousOn_tangentPlaneMap
        intro s hs
        refine MeasurableSet.induction_on_open (C := fun t _ => MeasurableSet (tp ⁻¹' t))
          (fun U₁ hU₁ => ?_) (fun t _ ht => by simpa [preimage_compl] using ht.compl)
          (fun f _ _ hf => by simpa [preimage_iUnion] using MeasurableSet.iUnion hf) s hs
        obtain ⟨V_u, hVu_open, hVu⟩ := continuousOn_iff'.mp hcont_on U₁ hU₁
        have hpre : tp ⁻¹' U₁ = (V_u ∩ D) ∪ (if P₀ ∈ U₁ then Dᶜ else ∅) := by
          ext y; by_cases hy : y ∈ D
          · simp only [mem_preimage, tp, hy, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff]
            constructor
            · intro h1; left
              have h2 : y ∈ D ∩ tangentPlaneMap (F l) ⁻¹' U₁ := ⟨hy, h1⟩
              rw [inter_comm, hVu] at h2; exact ⟨h2.1, trivial⟩
            · rintro (⟨hV, _⟩ | h2)
              · have h2 : y ∈ V_u ∩ D := ⟨hV, hy⟩; rw [← hVu] at h2; exact h2.1
              · split_ifs at h2 <;> simp [hy] at h2
          · simp only [mem_preimage, tp, hy, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff]
            constructor
            · intro hP; right; simp [hP, hy]
            · rintro (⟨_, hyD⟩ | h2); exact hyD.elim; split_ifs at h2 with hP; exact hP; exact h2.elim
        rw [hpre]
        split_ifs
        · exact (hVu_open.measurableSet.inter hDm).union hDm.compl
        · exact (hVu_open.measurableSet.inter hDm).union MeasurableSet.empty
      have hae_D : tangentPlaneMap (F l) =ᵐ[(volume.restrict D).withDensity f_d] tp := by
        filter_upwards [(withDensity_absolutelyContinuous (volume.restrict D) f_d).ae_le
          (ae_restrict_mem hDm)] with y hy; simp only [tp, hy, ↓reduceIte]
      have hae_r : ∀ r, tangentPlaneMap (F l) =ᵐ[(volume.restrict (C l r)).withDensity f_d] tp := fun r => by
        filter_upwards [(withDensity_absolutelyContinuous (volume.restrict (C l r)) f_d).ae_le
          (ae_restrict_mem (hC_prop l r).1.measurableSet)] with y hy
        have hyD : y ∈ D := (hC_prop l r).2 hy
        simp only [tp, hyD, ↓reduceIte]
      unfold pieceVarifold
      change Measure.map (tangentPlaneMap (F l)) ((volume.restrict D).withDensity f_d) =
        Measure.sum fun r => Measure.map (tangentPlaneMap (F l)) ((volume.restrict (C l r)).withDensity f_d)
      rw [Measure.map_congr hae_D, hwd, Measure.map_sum htp_meas.aemeasurable]
      congr 1; funext r
      exact (Measure.map_congr (hae_r r)).symm
    ext s hs
    rw [hV_eq, Measure.restrict_apply hs, Measure.sum_apply _ (hs.inter hOm), Measure.sum_apply _ hs]
    have h_unpair : ∀ c : ℕ × ℕ, Nat.unpair (Nat.pairEquiv c) = c := fun ⟨a, b⟩ => Nat.unpair_pair a b
    conv_rhs =>
      rw [← Nat.pairEquiv.tsum_eq]
      simp only [h_unpair]
      rw [ENNReal.tsum_prod (f := fun l r => pieceVarifold g (F l) (C l r) s)]
    congr 1; funext l
    have h1 := congrArg (fun μ : Measure (Plane k M') => μ s) (hpiece_split l)
    rw [Measure.restrict_apply hs, Measure.sum_apply _ hs] at h1
    simpa [Nat.pairEquiv] using h1

end Helpers

/-! ### Main Theorem: `Theorem 4.3` (Integrality of almost minimizing varifolds) -/

set_option maxHeartbeats 2400000 in
/-- **Theorem 4.3 (Integrality of almost minimizing varifolds):**
on a closed connected Riemannian `n`-manifold `(M, g)` (`2 ≤ n`, `1 ≤ m ≤ n - 1`), every finite
`m`-varifold `V` that is stationary on `M` and almost minimizing in annuli is an integral
`m`-varifold (`IsIntegralVarifold m g V`). -/
theorem theorem_4_3_amint {n m : ℕ} {M : ClosedManifold n}
    (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) [ConnectedSpace M]
    (hAllard : AllardCompactnessFixed m)
    (hRect : AllardRectifiability n m M)
    (hMono : StationaryMonotonicity n m M)
    (hComp : FedererCycleCompactness n m M)
    (hHom : FedererHomotopyFormula n m M)
    (hSlice : FedererCoareaSlicing n m M)
    (hPitts : PittsVarifoldConvergence n m M)
    (g : SymTensor n M) (hg : g ∈ Met n M)
    (V : Measure (Plane n M))
    (hstat : IsStationary g V)
    (ham : IsAlmostMinimizingInAnnuli m g hg V) :
    IsIntegralVarifold m g V := by
  have hVm : IsMVarifold m V := ham.1
  have hstat_univ : IsStationaryIn g univ V := (isStationary_iff_isStationaryIn_univ g V).mp hstat |>.2
  -- Extract monotonicity constants once:
  obtain ⟨Λ_m, ρ₀_m, c_mono, hΛ_nn, hρ₀_pos, hc_mono_pos, hMono_all⟩ :=
    hMono hn hm1 hmn inferInstance g hg
  -- **Step 1: Positive lower `m`-density at every `x ∈ varifoldSupport V`!**
  have hlower_supp : ∀ x ∈ varifoldSupport V, ∃ c > 0, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ →
      c * r ^ m ≤ (varifoldWeight V).real (geodesicBall g x r) := by
    intro x hx
    obtain ⟨r_am, hr_am, hV_am⟩ := ham.2 x
    obtain ⟨r_rad, hr_rad, hrad_zero⟩ := stationary_not_supported_in_small_ball hm1 g hg x
    let r₀ : ℝ := min r_am (min ρ₀_m r_rad) / 2
    have hr₀ : 0 < r₀ := by positivity
    refine ⟨c_mono / (15 : ℝ) ^ m, by positivity, r₀, hr₀, fun r hr hrr₀ => ?_⟩
    dsimp only [r₀] at hrr₀
    have hr_am' : r < r_am := lt_of_lt_of_le hrr₀ (by linarith [min_le_left r_am (min ρ₀_m r_rad)])
    have hr_ρ₀ : r < ρ₀_m := lt_of_lt_of_le hrr₀ (by
      linarith [min_le_right r_am (min ρ₀_m r_rad), min_le_left ρ₀_m r_rad])
    have hr_rad' : r < r_rad := lt_of_lt_of_le hrr₀ (by
      linarith [min_le_right r_am (min ρ₀_m r_rad), min_le_right ρ₀_m r_rad])
    -- Apply `proposition_4_6_replace` on `K = {r/3 ≤ d_g(x, ·) ≤ 2r/3} ⊆ U = A_g(x; r/4, r)`!
    let U : Set M := geodesicAnnulus g x (r / 4) r
    let K : Set M := {y : M | ENNReal.ofReal (r / 3) ≤ riemDist g x y ∧ riemDist g x y ≤ ENNReal.ofReal (2 * r / 3)}
    have hU_open : IsOpen U := isOpen_geodesicAnnulus g x (r / 4) r
    have hK_closed : IsClosed K :=
      (isClosed_le continuous_const (continuous_riemDist_left g x)).inter
        (isClosed_le (continuous_riemDist_left g x) continuous_const)
    have hK_comp : IsCompact K := hK_closed.isCompact
    have hKU : K ⊆ U := fun y ⟨h1, h2⟩ =>
      ⟨(ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith) |>.trans_le h1,
       h2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))⟩
    obtain ⟨V_star, _, _, hVs_m, hVs_stat, hVs_out, hVs_mass, hVs_int, _, _, _⟩ :=
      proposition_4_6_replace hn hm1 hmn hAllard hMono hComp hHom hSlice hPitts
        g hg U K hU_open hK_comp hKU V hVm hstat (hV_am (r / 4) r (by positivity) (by linarith) hr_am')
    -- Claim: `0 < varifoldWeight V_star (geodesicAnnulus g x (2 * r / 5) (3 * r / 5))`!
    have hann_pos : 0 < varifoldWeight V_star (geodesicAnnulus g x (2 * r / 5) (3 * r / 5)) := by
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero] at h0
      -- Restrict `V_star` to `B_g(x, r / 2)`: it is stationary on ALL of `M`, supported in `B_g(x, r_rad)`, and nonzero!
      let B_half : Set M := geodesicBall g x (r / 2)
      let W₁ : Measure (Plane n M) := V_star.restrict (Plane.pt ⁻¹' B_half)
      have hBhalf_open : IsOpen B_half := isOpen_geodesicBall g x (r / 2)
      have hW₁_m : IsMVarifold m W₁ :=
        ⟨ne_top_of_le_ne_top hVs_m.1 (Measure.restrict_apply_le _ _),
         measure_mono_null subset_rfl (le_antisymm ((Measure.restrict_apply_le _ _).trans hVs_m.2.le) bot_le)⟩
      -- Show `W₁` agrees with `V_star` on `B_g(x, 3 * r / 5)` and with `0` on `{d_g > 2 * r / 5}`!
      let O₁ : Set M := geodesicBall g x (3 * r / 5)
      let O₂ : Set M := {y : M | ENNReal.ofReal (2 * r / 5) < riemDist g x y}
      have hO₁_open : IsOpen O₁ := isOpen_geodesicBall g x (3 * r / 5)
      have hO₂_open : IsOpen O₂ := isOpen_lt continuous_const (continuous_riemDist_left g x)
      have hcov : O₁ ∪ O₂ = univ := by
        ext y; simp only [mem_union, mem_univ, iff_true, O₁, O₂, geodesicBall, mem_setOf_eq]
        rcases lt_or_ge (riemDist g x y) (ENNReal.ofReal (3 * r / 5)) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)).trans_le h2)
      have hW₁_eq_O₁ : W₁.restrict (Plane.pt ⁻¹' O₁) = V_star.restrict (Plane.pt ⁻¹' O₁) := by
        rw [Measure.restrict_restrict (hO₁_open.preimage continuous_plane_pt).measurableSet]
        ext s hs
        rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
        have hsub : (s ∩ (Plane.pt ⁻¹' O₁ ∩ Plane.pt ⁻¹' B_half)) ⊆ s ∩ Plane.pt ⁻¹' O₁ :=
          inter_subset_inter_right s inter_subset_left
        have hdiff : (s ∩ Plane.pt ⁻¹' O₁) \ (s ∩ (Plane.pt ⁻¹' O₁ ∩ Plane.pt ⁻¹' B_half)) ⊆
            Plane.pt ⁻¹' geodesicAnnulus g x (2 * r / 5) (3 * r / 5) := by
          rintro P ⟨⟨_, hP1⟩, hnot⟩
          have hPnotB : ¬ riemDist g x P.pt < ENNReal.ofReal (r / 2) := fun h => hnot ⟨‹_›, hP1, h⟩
          push Not at hPnotB
          exact ⟨((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)).trans_le hPnotB, hP1⟩
        have hnull : V_star ((s ∩ Plane.pt ⁻¹' O₁) \ (s ∩ (Plane.pt ⁻¹' O₁ ∩ Plane.pt ⁻¹' B_half))) = 0 := by
          refine measure_mono_null hdiff ?_
          rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable
            (isOpen_geodesicAnnulus g x (2 * r / 5) (3 * r / 5)).measurableSet] at h0
          exact h0
        refine le_antisymm (measure_mono hsub) ?_
        calc V_star (s ∩ Plane.pt ⁻¹' O₁)
            ≤ V_star ((s ∩ (Plane.pt ⁻¹' O₁ ∩ Plane.pt ⁻¹' B_half)) ∪
                ((s ∩ Plane.pt ⁻¹' O₁) \ (s ∩ (Plane.pt ⁻¹' O₁ ∩ Plane.pt ⁻¹' B_half)))) :=
              measure_mono fun P hP => by by_cases h : P ∈ s ∩ (Plane.pt ⁻¹' O₁ ∩ Plane.pt ⁻¹' B_half); exact Or.inl h; exact Or.inr ⟨hP, h⟩
          _ ≤ V_star (s ∩ (Plane.pt ⁻¹' O₁ ∩ Plane.pt ⁻¹' B_half)) + 0 :=
              (measure_union_le _ _).trans (by rw [hnull])
          _ = _ := add_zero _
      have hW₁_eq_O₂ : W₁.restrict (Plane.pt ⁻¹' O₂) = 0 := by
        rw [Measure.restrict_restrict (hO₂_open.preimage (continuous_plane_pt (n := n) (M := M))).measurableSet]
        refine Measure.measure_univ_eq_zero.mp ?_
        rw [Measure.restrict_apply_univ]
        have hsub : Plane.pt (n := n) (M := M) ⁻¹' O₂ ∩ Plane.pt (n := n) (M := M) ⁻¹' B_half ⊆
            Plane.pt (n := n) (M := M) ⁻¹' geodesicAnnulus g x (2 * r / 5) (3 * r / 5) := by
          rintro P ⟨h1, h2⟩
          exact ⟨h1, h2.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))⟩
        refine measure_mono_null hsub ?_
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable
          (isOpen_geodesicAnnulus g x (2 * r / 5) (3 * r / 5)).measurableSet] at h0
        exact h0
      have hW₁_stat_O₁ : IsStationaryIn g O₁ W₁ := by
        intro Φ C hΦ hΦ0 hC hCO₁ hΦout
        obtain ⟨_, _, J₁, _, _, _, hJ₁_cont, _, hExp⟩ := planeJacobian_C2_expansion g hg Φ hΦ hΦ0
        have hJ₁_out : ∀ P : Plane n M, P.pt ∉ O₁ → J₁ P = 0 := fun P hP => by
          have hnotC : P.pt ∉ C := fun h => hP (hCO₁ h)
          have h1 : ∀ s : ℝ, planeJacobian g (fun y => Φ (s, y)) P = 1 := fun s => by
            have hev : (fun y => Φ (s, y)) =ᶠ[𝓝 P.pt] id := by
              filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hnotC] with y hy; exact hΦout s y hy
            have hpt : Φ (s, P.pt) = P.pt := hΦout s P.pt hnotC
            have hd_f : MDifferentiableAt (𝓡 n) (𝓡 n) (fun y => Φ (s, y)) P.pt :=
              (hΦ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) P.pt
            have hwr : writtenInExtChartAt (𝓡 n) (𝓡 n) P.pt (fun y => Φ (s, y)) =ᶠ[𝓝 (extChartAt (𝓡 n) P.pt P.pt)] id := by
              let c := extChartAt (𝓡 n) P.pt
              have hcont : ContinuousAt c.symm (c P.pt) :=
                (continuousOn_extChartAt_symm P.pt).continuousAt (extChartAt_target_mem_nhds P.pt)
              have hmap : c.symm (c P.pt) = P.pt := c.left_inv (mem_extChartAt_source P.pt)
              filter_upwards [hcont.tendsto.eventually (by rw [hmap]; exact hev),
                extChartAt_target_mem_nhds P.pt] with z hz hzt
              simp only [writtenInExtChartAt, Function.comp_apply, c, hz, hpt]
              exact (extChartAt (𝓡 n) P.pt).right_inv hzt
            have h1_d : ∀ u : TangentSpace (𝓡 n) P.pt,
                (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (s, y)) P.pt u : Eu n) = (u : Eu n) := fun u => by
              rw [mfderiv, ite_eq_left hd_f, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hwr.fderiv_eq, fderiv_id]; rfl
            have haux : ∀ (y : M) (hy : y = P.pt) (L : TangentSpace (𝓡 n) P.pt →L[ℝ] TangentSpace (𝓡 n) y),
                (∀ u, (L u : Eu n) = (u : Eu n)) →
                (gram g y fun i => L (Module.finBasis ℝ P.dir i).1) = gram g P.pt fun i => (Module.finBasis ℝ P.dir i).1 := by
              rintro _ rfl L hL; ext a b; simp only [gram, Matrix.of_apply]
              have ha : L (Module.finBasis ℝ P.dir a).1 = (Module.finBasis ℝ P.dir a).1 := hL _
              have hb : L (Module.finBasis ℝ P.dir b).1 = (Module.finBasis ℝ P.dir b).1 := hL _
              rw [ha, hb]
            unfold planeJacobian; rw [haux _ hpt _ h1_d]
            have hpos : 0 < (gram g P.pt fun i => (Module.finBasis ℝ P.dir i).1).det :=
              det_gram_pos hg P.pt
                ((Module.finBasis ℝ P.dir).linearIndependent.map' P.dir.subtype (Submodule.ker_subtype P.dir))
            rw [div_self hpos.ne', Real.sqrt_one]
          have hd := (hExp (Measure.dirac P) (by simp)).1
          simp_rw [integral_dirac] at hd
          exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (h1 s).symm)).unique (hasDerivAt_const 0 1)
        have hO₁m := (hO₁_open.preimage continuous_plane_pt).measurableSet
        have hJ₁_ind : J₁ = (Plane.pt ⁻¹' O₁).indicator J₁ := by
          funext P; by_cases h : P.pt ∈ O₁
          · rw [Set.indicator_of_mem (show P ∈ Plane.pt ⁻¹' O₁ from h)]
          · rw [Set.indicator_of_notMem (show P ∉ Plane.pt ⁻¹' O₁ from h)]; exact hJ₁_out P h
        have hint : ∫ P, J₁ P ∂W₁ = ∫ P, J₁ P ∂V_star := by
          conv_lhs => rw [hJ₁_ind]
          conv_rhs => rw [hJ₁_ind]
          rw [integral_indicator hO₁m, integral_indicator hO₁m, hW₁_eq_O₁]
        have h0' : ∫ P, J₁ P ∂V_star = 0 := (hExp V_star hVs_m.1).1.unique (hVs_stat.2 Φ hΦ hΦ0)
        have hd := (hExp W₁ hW₁_m.1).1
        rwa [hint, h0'] at hd
      have hW₁_stat_O₂ : IsStationaryIn g O₂ W₁ := by
        intro Φ C hΦ hΦ0 hC hCO₂ hΦout
        obtain ⟨_, _, J₁, _, _, _, _, _, hExp⟩ := planeJacobian_C2_expansion g hg Φ hΦ hΦ0
        have hJ₁_out : ∀ P : Plane n M, P.pt ∉ O₂ → J₁ P = 0 := fun P hP => by
          have hnotC : P.pt ∉ C := fun h => hP (hCO₂ h)
          have h1 : ∀ s : ℝ, planeJacobian g (fun y => Φ (s, y)) P = 1 := fun s => by
            have hev : (fun y => Φ (s, y)) =ᶠ[𝓝 P.pt] id := by
              filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hnotC] with y hy; exact hΦout s y hy
            have hpt : Φ (s, P.pt) = P.pt := hΦout s P.pt hnotC
            have hd_f : MDifferentiableAt (𝓡 n) (𝓡 n) (fun y => Φ (s, y)) P.pt :=
              (hΦ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) P.pt
            have hwr : writtenInExtChartAt (𝓡 n) (𝓡 n) P.pt (fun y => Φ (s, y)) =ᶠ[𝓝 (extChartAt (𝓡 n) P.pt P.pt)] id := by
              let c := extChartAt (𝓡 n) P.pt
              have hcont : ContinuousAt c.symm (c P.pt) :=
                (continuousOn_extChartAt_symm P.pt).continuousAt (extChartAt_target_mem_nhds P.pt)
              have hmap : c.symm (c P.pt) = P.pt := c.left_inv (mem_extChartAt_source P.pt)
              filter_upwards [hcont.tendsto.eventually (by rw [hmap]; exact hev),
                extChartAt_target_mem_nhds P.pt] with z hz hzt
              simp only [writtenInExtChartAt, Function.comp_apply, c, hz, hpt]
              exact (extChartAt (𝓡 n) P.pt).right_inv hzt
            have h1_d : ∀ u : TangentSpace (𝓡 n) P.pt,
                (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (s, y)) P.pt u : Eu n) = (u : Eu n) := fun u => by
              rw [mfderiv, ite_eq_left hd_f, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hwr.fderiv_eq, fderiv_id]; rfl
            have haux : ∀ (y : M) (hy : y = P.pt) (L : TangentSpace (𝓡 n) P.pt →L[ℝ] TangentSpace (𝓡 n) y),
                (∀ u, (L u : Eu n) = (u : Eu n)) →
                (gram g y fun i => L (Module.finBasis ℝ P.dir i).1) = gram g P.pt fun i => (Module.finBasis ℝ P.dir i).1 := by
              rintro _ rfl L hL; ext a b; simp only [gram, Matrix.of_apply]
              have ha : L (Module.finBasis ℝ P.dir a).1 = (Module.finBasis ℝ P.dir a).1 := hL _
              have hb : L (Module.finBasis ℝ P.dir b).1 = (Module.finBasis ℝ P.dir b).1 := hL _
              rw [ha, hb]
            unfold planeJacobian; rw [haux _ hpt _ h1_d]
            have hpos : 0 < (gram g P.pt fun i => (Module.finBasis ℝ P.dir i).1).det :=
              det_gram_pos hg P.pt
                ((Module.finBasis ℝ P.dir).linearIndependent.map' P.dir.subtype (Submodule.ker_subtype P.dir))
            rw [div_self hpos.ne', Real.sqrt_one]
          have hd := (hExp (Measure.dirac P) (by simp)).1
          simp_rw [integral_dirac] at hd
          exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (h1 s).symm)).unique (hasDerivAt_const 0 1)
        have hO₂m := (hO₂_open.preimage continuous_plane_pt).measurableSet
        have hJ₁_ind : J₁ = (Plane.pt ⁻¹' O₂).indicator J₁ := by
          funext P; by_cases h : P.pt ∈ O₂
          · rw [Set.indicator_of_mem (show P ∈ Plane.pt ⁻¹' O₂ from h)]
          · rw [Set.indicator_of_notMem (show P ∉ Plane.pt ⁻¹' O₂ from h)]; exact hJ₁_out P h
        have hint : ∫ P, J₁ P ∂W₁ = 0 := by
          conv_lhs => rw [hJ₁_ind]
          rw [integral_indicator hO₂m, hW₁_eq_O₂, integral_zero_measure]
        have hd := (hExp W₁ hW₁_m.1).1
        rwa [hint] at hd
      have hW₁_stat : DistinctAreas.IsStationary g W₁ := by
        refine (isStationary_iff_isStationaryIn_univ g W₁).mpr ⟨hW₁_m.1, ?_⟩
        rw [← hcov]
        exact isStationaryIn_union_of_isOpen g hg hO₁_open hO₂_open W₁ hW₁_m.1 hW₁_stat_O₁ hW₁_stat_O₂
      have hW₁_supp : varifoldWeight W₁ (geodesicBall g x r_rad)ᶜ = 0 := by
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable (isOpen_geodesicBall g x r_rad).measurableSet.compl,
          Measure.restrict_apply ((isOpen_geodesicBall g x r_rad).measurableSet.compl.preimage continuous_plane_pt.measurable)]
        have hemp : Plane.pt (n := n) (M := M) ⁻¹' (geodesicBall g x r_rad)ᶜ ∩
            Plane.pt (n := n) (M := M) ⁻¹' B_half = ∅ := by
          ext P; simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2
          exact h1 (h2.trans ((ENNReal.ofReal_lt_ofReal_iff hr_rad).mpr (by linarith)))
        rw [hemp, measure_empty]
      have hW₁_zero : W₁ = 0 := hrad_zero W₁ hW₁_m hW₁_stat hW₁_supp
      -- Contradiction: `0 < \|V\|(B_g(x, r/3)) = \|V_star\|(B_g(x, r/3)) ≤ \|W₁\|(B_g(x, r/3)) = 0`!
      have hposV : 0 < varifoldWeight V (geodesicBall g x (r / 3)) :=
        hx (geodesicBall g x (r / 3)) (isOpen_geodesicBall g x (r / 3))
          (by simp [geodesicBall, riemDist_self, ENNReal.ofReal_pos.mpr (by positivity : 0 < r / 3)])
      have hB3_sub_Kc : geodesicBall g x (r / 3) ⊆ Kᶜ := fun y hy hK => not_lt.mpr hK.1 hy
      have hB3_sub_half : geodesicBall g x (r / 3) ⊆ B_half := fun y hy =>
        hy.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
      have hB3m := (isOpen_geodesicBall g x (r / 3)).preimage continuous_plane_pt |>.measurableSet
      have hV_eq_Vs : varifoldWeight V (geodesicBall g x (r / 3)) =
          varifoldWeight V_star (geodesicBall g x (r / 3)) := by
        rw [varifoldWeight, varifoldWeight,
          Measure.map_apply continuous_plane_pt.measurable (isOpen_geodesicBall g x (r / 3)).measurableSet,
          Measure.map_apply continuous_plane_pt.measurable (isOpen_geodesicBall g x (r / 3)).measurableSet]
        have h1 := congrArg (fun μ : Measure (Plane n M) => μ (Plane.pt ⁻¹' geodesicBall g x (r / 3))) hVs_out
        rw [Measure.restrict_apply hB3m, Measure.restrict_apply hB3m,
          inter_eq_left.mpr (preimage_mono hB3_sub_Kc)] at h1
        exact h1.symm
      have hVs_eq_W₁ : varifoldWeight V_star (geodesicBall g x (r / 3)) =
          varifoldWeight W₁ (geodesicBall g x (r / 3)) := by
        rw [varifoldWeight, varifoldWeight,
          Measure.map_apply continuous_plane_pt.measurable (isOpen_geodesicBall g x (r / 3)).measurableSet,
          Measure.map_apply continuous_plane_pt.measurable (isOpen_geodesicBall g x (r / 3)).measurableSet,
          Measure.restrict_apply hB3m, inter_eq_left.mpr (preimage_mono hB3_sub_half)]
      rw [hV_eq_Vs, hVs_eq_W₁, hW₁_zero, varifoldWeight, Measure.map_zero] at hposV
      exact lt_irrefl 0 hposV
    -- Pick `y ∈ varifoldSupport V_star ∩ geodesicAnnulus g x (2 * r / 5) (3 * r / 5)`!
    obtain ⟨y, hy_supp, hy_lo, hy_hi⟩ := nonempty_varifoldSupport_inter_of_pos hann_pos
    -- Show `geodesicBall g y (r / 15) ⊆ interior K`!
    have hBy_sub_int : geodesicBall g y (r / 15) ⊆ interior K := by
      have hA_sub : geodesicAnnulus g x (r / 3) (2 * r / 3) ⊆ interior K :=
        interior_maximal (fun z ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩) (isOpen_geodesicAnnulus g x (r / 3) (2 * r / 3))
      refine Subset.trans ?_ hA_sub
      intro z hz
      have htri1 : riemDist g x y ≤ riemDist g x z + riemDist g z y := riemDist_triangle g x z y
      have htri2 : riemDist g x z ≤ riemDist g x y + riemDist g y z := riemDist_triangle g x y z
      have hzy : riemDist g z y < ENNReal.ofReal (r / 15) := by rwa [riemDist_symm]
      constructor
      · -- `r/3 < d(x, z)` because `2r/5 < d(x, y) ≤ d(x, z) + d(z, y) < d(x, z) + r/15`!
        by_contra hle; push Not at hle
        have hsum : riemDist g x z + riemDist g z y < ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 15) :=
          ENNReal.add_lt_add_of_le_of_lt (riemDist_ne_top g x z) hle hzy
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
        have heq : r / 3 + r / 15 = 2 * r / 5 := by ring
        rw [heq] at hsum
        exact not_lt.mpr (htri1.trans hsum.le) (lt_of_lt_of_le hy_lo le_rfl)
      · -- `d(x, z) < 2r/3` because `d(x, z) ≤ d(x, y) + d(y, z) < 3r/5 + r/15 = 2r/3`!
        have hsum : riemDist g x y + riemDist g y z < ENNReal.ofReal (3 * r / 5) + ENNReal.ofReal (r / 15) :=
          ENNReal.add_lt_add hy_hi hz
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
        have heq : 3 * r / 5 + r / 15 = 2 * r / 3 := by ring
        rw [heq] at hsum
        exact htri2.trans_lt hsum
    have hy_int : y ∈ interior K := hBy_sub_int (by
      simp [geodesicBall, riemDist_self, ENNReal.ofReal_pos.mpr (by positivity : 0 < r / 15)])
    -- Apply `StationaryMonotonicity` clause (3) to `V_star` on `interior K`!
    have hVs_stat_int : IsStationaryIn g (interior K) V_star :=
      fun Φ C hΦ hΦ0 hC _ _ => hVs_stat.2 Φ hΦ hΦ0
    have hmono_lb := (hMono_all (interior K) isOpen_interior V_star hVs_m hVs_stat_int).2.2 hVs_int
      y ⟨hy_supp, hy_int⟩ (r / 15) (by positivity) (by linarith) hBy_sub_int
    -- Compare `(varifoldWeight V_star).real (B_g(y, r/15)) ≤ (varifoldWeight V_star).real (B_g(x, r)) = (varifoldWeight V).real (B_g(x, r))`!
    have hBy_sub_Bx : geodesicBall g y (r / 15) ⊆ geodesicBall g x r :=
      hBy_sub_int.trans (interior_subset.trans (hKU.trans fun z hz => hz.2))
    have hBx_eq : (varifoldWeight V_star).real (geodesicBall g x r) =
        (varifoldWeight V).real (geodesicBall g x r) := by
      haveI : IsFiniteMeasure V := ⟨hVm.1.lt_top⟩
      haveI : IsFiniteMeasure V_star := ⟨hVs_m.1.lt_top⟩
      have hBxm := (isOpen_geodesicBall g x r).preimage continuous_plane_pt |>.measurableSet
      have hBxc_sub : (geodesicBall g x r)ᶜ ⊆ Kᶜ := fun z hz hK =>
        hz (hK.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith)))
      have hcompl_eq : V_star (Plane.pt ⁻¹' geodesicBall g x r)ᶜ = V (Plane.pt ⁻¹' geodesicBall g x r)ᶜ := by
        have h1 := congrArg (fun μ : Measure (Plane n M) => μ (Plane.pt ⁻¹' geodesicBall g x r)ᶜ) hVs_out
        rw [Measure.restrict_apply hBxm.compl, Measure.restrict_apply hBxm.compl,
          inter_eq_left.mpr (by intro P hP; exact hBxc_sub hP)] at h1
        exact h1
      have hsplit_Vs : V_star.real (Plane.pt ⁻¹' geodesicBall g x r) +
          V_star.real (Plane.pt ⁻¹' geodesicBall g x r)ᶜ = V_star.real univ := by
        rw [← measureReal_union disjoint_compl_right hBxm.compl, union_compl_self]
      have hsplit_V : V.real (Plane.pt ⁻¹' geodesicBall g x r) +
          V.real (Plane.pt ⁻¹' geodesicBall g x r)ᶜ = V.real univ := by
        rw [← measureReal_union disjoint_compl_right hBxm.compl, union_compl_self]
      rw [varifoldWeight_real_eq V_star (isOpen_geodesicBall g x r).measurableSet,
        varifoldWeight_real_eq V (isOpen_geodesicBall g x r).measurableSet]
      have hc_r : V_star.real (Plane.pt ⁻¹' geodesicBall g x r)ᶜ = V.real (Plane.pt ⁻¹' geodesicBall g x r)ᶜ := by
        simp [Measure.real, hcompl_eq]
      linarith
    have hle_Bx : (varifoldWeight V_star).real (geodesicBall g y (r / 15)) ≤
        (varifoldWeight V_star).real (geodesicBall g x r) := by
      haveI : IsFiniteMeasure (varifoldWeight V_star) :=
        ⟨by rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]; exact hVs_m.1.lt_top⟩
      exact measureReal_mono hBy_sub_Bx
    rw [hBx_eq] at hle_Bx
    calc c_mono / (15 : ℝ) ^ m * r ^ m = c_mono * (r / 15) ^ m := by rw [div_pow]; ring
      _ ≤ (varifoldWeight V_star).real (geodesicBall g y (r / 15)) := hmono_lb
      _ ≤ (varifoldWeight V).real (geodesicBall g x r) := hle_Bx
  have hlower_ae : ∀ᵐ x ∂((varifoldWeight V).restrict univ),
      ∃ c > 0, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ →
        c * r ^ m ≤ (varifoldWeight V).real (geodesicBall g x r) := by
    rw [Measure.restrict_univ]
    filter_upwards [ae_iff.mpr (varifoldWeight_compl_support_eq_zero V)] with x hx
    exact hlower_supp x hx
  -- Apply `AllardRectifiability` clause 1 on `U = univ`!
  obtain ⟨⟨θ, hθ_ae⟩, hRect_int⟩ :=
    hRect hn hm1 hmn inferInstance g hg univ isOpen_univ V hVm hstat_univ hlower_ae
  -- **Step 2: Prove `θ x ∈ ℕ_{≥ 1}` for every good point `x` via 2-variation torus blowup!**
  have hint_ae : ∀ᵐ x ∂((varifoldWeight V).restrict univ), ∃ k : ℕ, 1 ≤ k ∧
      Tendsto (fun r : ℝ => (varifoldWeight V).real (geodesicBall g x r) /
        (ENNReal.toReal (volume (Metric.ball (0 : Eu m) 1)) * r ^ m)) (𝓝[>] 0) (𝓝 (k : ℝ)) := by
    filter_upwards [hθ_ae] with x ⟨hθ_pos, hθ_lim, hθ_blow⟩
    -- Fix the global orthonormal chart `ψ : Eu n → M` at `x` with bi-Lipschitz distance comparison!
    obtain ⟨ψ, δ_ψ, hδ_ψ, hψ_sm, hψ_emb, hψ_inj, hψ_0, hψ_orth, hψ_bilip⟩ :=
      exists_orthonormal_global_chart g hg x
    obtain ⟨e_P, he_P_lim⟩ := hθ_blow ψ hψ_sm hψ_emb hψ_0 hψ_orth
    obtain ⟨r_am, hr_am, hV_am⟩ := ham.2 x
    -- Choose sequence `ρ j → 0⁺` small enough for BOTH `hψ_bilip` (on `B(0, 6)`) AND `hV_am` (on `A_g(x; ρ/3, 3ρ)`)!
    let ρ_top : ℝ := min (δ_ψ / 12) (min (r_am / 6) (ρ₀_m / 12))
    have hρ_top : 0 < ρ_top := by positivity
    let ρ : ℕ → ℝ := fun j => ρ_top / ((j : ℝ) + 1)
    have hρ_pos : ∀ j, 0 < ρ j := fun j => by dsimp only [ρ]; positivity
    have hρ_tend : Tendsto ρ atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ_top
      simpa [ρ, div_eq_mul_inv] using h1
    have hρ_bilip : ∀ j, ∀ z : Eu n, ‖z‖ ≤ 6 →
        (4 / 5 : ℝ) * ρ j * ‖z‖ ≤ (riemDist g x (ψ (ρ j • z))).toReal ∧
        (riemDist g x (ψ (ρ j • z))).toReal ≤ (6 / 5 : ℝ) * ρ j * ‖z‖ := fun j z hz => by
      have hnorm : ‖ρ j • z‖ < δ_ψ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos j)]
        have hρ_le : ρ j ≤ δ_ψ / 12 := by
          have h1 : ρ j ≤ ρ_top := div_le_self hρ_top.le (by linarith)
          exact h1.trans (min_le_left _ _)
        nlinarith [norm_nonneg z]
      have h1 := hψ_bilip (ρ j • z) hnorm
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos j)] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    -- For each `j`, apply `proposition_4_6_replace` on `K_j = {ρ j / 2 ≤ d_g(x, ·) ≤ 2 * ρ j} ⊆ A_g(x; ρ j / 3, 3 * ρ j)`!
    have hex_Vs : ∀ j : ℕ, ∃ V_star : Measure (Plane n M),
        IsMVarifold m V_star ∧ IsStationary g V_star ∧
        V_star.restrict (Plane.pt ⁻¹' {y | ENNReal.ofReal (ρ j / 2) ≤ riemDist g x y ∧
          riemDist g x y ≤ ENNReal.ofReal (2 * ρ j)}ᶜ) =
          V.restrict (Plane.pt ⁻¹' {y | ENNReal.ofReal (ρ j / 2) ≤ riemDist g x y ∧
          riemDist g x y ≤ ENNReal.ofReal (2 * ρ j)}ᶜ) ∧
        V_star.real univ = V.real univ ∧
        IsIntegralVarifold m g (V_star.restrict (Plane.pt ⁻¹'
          interior {y | ENNReal.ofReal (ρ j / 2) ≤ riemDist g x y ∧
          riemDist g x y ≤ ENNReal.ofReal (2 * ρ j)})) := fun j => by
      let U_j := geodesicAnnulus g x (ρ j / 3) (3 * ρ j)
      let K_j := {y : M | ENNReal.ofReal (ρ j / 2) ≤ riemDist g x y ∧ riemDist g x y ≤ ENNReal.ofReal (2 * ρ j)}
      have hKj_cl : IsClosed K_j :=
        (isClosed_le continuous_const (continuous_riemDist_left g x)).inter
          (isClosed_le (continuous_riemDist_left g x) continuous_const)
      have h3ρ : 3 * ρ j < r_am := by
        have h1 : ρ j ≤ ρ_top := div_le_self hρ_top.le (by linarith)
        have h2 : ρ_top ≤ r_am / 6 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      obtain ⟨Vs, _, _, h1, h2, h3, h4, h5, _, _, _⟩ :=
        proposition_4_6_replace hn hm1 hmn hAllard hMono hComp hHom hSlice hPitts
          g hg U_j K_j (isOpen_geodesicAnnulus g x _ _) hKj_cl.isCompact
          (fun y ⟨ha, hb⟩ => ⟨((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [hρ_pos j])).trans_le ha,
            hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [hρ_pos j]))⟩)
          V hVm hstat (hV_am (ρ j / 3) (3 * ρ j) (by positivity) (by linarith [hρ_pos j]) h3ρ)
      exact ⟨Vs, h1, h2, h3, h4, h5⟩
    choose Vs hVs_m hVs_stat hVs_out hVs_mass hVs_int using hex_Vs
    -- Blow up `Vs j` to `W j := blowupVarifold m ψ (ρ j) (Vs j)` on `(TorusN n, gT j)`!
    let TMan := TorusN.toClosedManifold n
    let gT : ℕ → SymTensor n TMan := fun j => rescaledTorusMetric g ψ hψ_sm (ρ j)
    have hgT_mem : ∀ j, gT j ∈ Met n TMan := fun j =>
      rescaledTorusMetric_mem_Met g hg ψ hψ_sm hψ_inj (ρ j)
    have hgT_tend : Tendsto gT atTop (𝓝 (TorusN.gFlat n)) := by
      have h1 := ((continuous_rescaledTorusMetric g ψ hψ_sm).tendsto 0).comp hρ_tend
      rwa [rescaledTorusMetric_zero g ψ hψ_sm hψ_orth] at h1
    let W : ℕ → Measure (Plane n TMan) := fun j => blowupVarifold m ψ (ρ j) (Vs j)
    have hW_m : ∀ j, IsMVarifold m (W j) := fun j =>
      isMVarifold_blowupVarifold hψ_sm hψ_emb hψ_inj (hρ_pos j) (hVs_m j)
    -- Uniform mass bound on `W j`: `blowupBallM ψ (ρ j) ⊆ B_g(x, 6 * ρ j)` and `Vs j = V` outside `K_j`,
    -- so `\|Vs j\|(B_g(x, 6 * ρ j)) = \|V\|(B_g(x, 6 * ρ j)) = O(ρ_j^m)` by `hθ_lim`!
    have hW_bdd : ∃ Λ : ℝ, ∀ j, (W j).real univ ≤ Λ := by
      -- For every `j`, `(W j).real univ = (ρ j)⁻¹^m * \|Vs j\|(blowupBallM ψ (ρ j)) ≤ (ρ j)⁻¹^m * \|V\|(B_g(x, 6 * ρ j))`!
      have hle_j : ∀ j, (W j).real univ ≤ (ρ j)⁻¹ ^ m * (varifoldWeight V).real (geodesicBall g x (6 * ρ j)) := by
        intro j
        rw [blowupVarifold_real_univ hψ_sm hψ_emb hψ_inj (hρ_pos j) (Vs j)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub : blowupBallM ψ (ρ j) ⊆ geodesicBall g x (6 * ρ j) := by
          rintro _ ⟨w, hw, rfl⟩
          have hw_n : ‖w‖ < (9 / 2 : ℝ) * ρ j := by simpa [Metric.mem_ball, dist_zero_right] using hw
          let z := (ρ j)⁻¹ • w
          have hz_n : ‖z‖ ≤ 6 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hρ_pos j))]
            calc (ρ j)⁻¹ * ‖w‖ ≤ (ρ j)⁻¹ * ((9 / 2 : ℝ) * ρ j) := mul_le_mul_of_nonneg_left hw_n.le (by positivity)
              _ = 9 / 2 := by field_simp [(hρ_pos j).ne']
              _ ≤ 6 := by norm_num
          have h1 := (hρ_bilip j z hz_n).2
          have hρz : ρ j • z = w := by simp [z, smul_smul, mul_inv_cancel₀ (hρ_pos j).ne']
          rw [hρz] at h1
          have h2 : (riemDist g x (ψ w)).toReal < 6 * ρ j := by
            have hzn_lt : ‖z‖ < 9 / 2 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hρ_pos j))]
              calc (ρ j)⁻¹ * ‖w‖ < (ρ j)⁻¹ * ((9 / 2 : ℝ) * ρ j) := mul_lt_mul_of_pos_left hw_n (inv_pos.mpr (hρ_pos j))
                _ = 9 / 2 := by field_simp [(hρ_pos j).ne']
            nlinarith [hρ_pos j]
          change riemDist g x (ψ w) < ENNReal.ofReal (6 * ρ j)
          rw [← ENNReal.ofReal_toReal (riemDist_ne_top g x (ψ w))]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h2
        haveI : IsFiniteMeasure (varifoldWeight (Vs j)) :=
          ⟨by rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]; exact (hVs_m j).1.lt_top⟩
        have hstep1 : (varifoldWeight (Vs j)).real (blowupBallM ψ (ρ j)) ≤
            (varifoldWeight (Vs j)).real (geodesicBall g x (6 * ρ j)) := measureReal_mono hsub
        -- `\|Vs j\|(B_g(x, 6 ρ j)) = \|V\|(B_g(x, 6 ρ j))` because `K_j ⊆ B_g(x, 6 ρ j)` and `Vs j = V` on `K_jᶜ`!
        have hstep2 : (varifoldWeight (Vs j)).real (geodesicBall g x (6 * ρ j)) =
            (varifoldWeight V).real (geodesicBall g x (6 * ρ j)) := by
          haveI : IsFiniteMeasure V := ⟨hVm.1.lt_top⟩
          haveI : IsFiniteMeasure (Vs j) := ⟨(hVs_m j).1.lt_top⟩
          have hB6m := (isOpen_geodesicBall g x (6 * ρ j)).preimage continuous_plane_pt |>.measurableSet
          have hcompl_sub : (geodesicBall g x (6 * ρ j))ᶜ ⊆
              {y | ENNReal.ofReal (ρ j / 2) ≤ riemDist g x y ∧ riemDist g x y ≤ ENNReal.ofReal (2 * ρ j)}ᶜ :=
            fun y hy hK => hy (hK.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [hρ_pos j])))
          have hc_eq : (Vs j) (Plane.pt ⁻¹' geodesicBall g x (6 * ρ j))ᶜ =
              V (Plane.pt ⁻¹' geodesicBall g x (6 * ρ j))ᶜ := by
            have h1 := congrArg (fun μ : Measure (Plane n M) => μ (Plane.pt ⁻¹' geodesicBall g x (6 * ρ j))ᶜ) (hVs_out j)
            rw [Measure.restrict_apply hB6m.compl, Measure.restrict_apply hB6m.compl,
              ← preimage_compl, ← preimage_inter, inter_eq_left.mpr hcompl_sub] at h1
            exact h1
          have hsp1 : (Vs j).real (Plane.pt ⁻¹' geodesicBall g x (6 * ρ j)) +
              (Vs j).real (Plane.pt ⁻¹' geodesicBall g x (6 * ρ j))ᶜ = (Vs j).real univ := by
            rw [← measureReal_union disjoint_compl_right hB6m.compl, union_compl_self]
          have hsp2 : V.real (Plane.pt ⁻¹' geodesicBall g x (6 * ρ j)) +
              V.real (Plane.pt ⁻¹' geodesicBall g x (6 * ρ j))ᶜ = V.real univ := by
            rw [← measureReal_union disjoint_compl_right hB6m.compl, union_compl_self]
          rw [varifoldWeight_real_eq (Vs j) (isOpen_geodesicBall g x (6 * ρ j)).measurableSet,
            varifoldWeight_real_eq V (isOpen_geodesicBall g x (6 * ρ j)).measurableSet]
          have hcr : (Vs j).real (Plane.pt ⁻¹' geodesicBall g x (6 * ρ j))ᶜ =
              V.real (Plane.pt ⁻¹' geodesicBall g x (6 * ρ j))ᶜ := by simp [Measure.real, hc_eq]
          linarith [hVs_mass j]
        exact hstep1.trans_eq hstep2
      -- `(ρ j)⁻¹ ^ m * \|V\|(B_g(x, 6 * ρ j)) → 6^m * ω_m * θ x`, hence bounded above!
      have hseq_tend : Tendsto (fun j => (ρ j)⁻¹ ^ m * (varifoldWeight V).real (geodesicBall g x (6 * ρ j)))
          atTop (𝓝 (6 ^ m * ENNReal.toReal (volume (Metric.ball (0 : Eu m) 1)) * θ x)) := by
        have h6ρ : Tendsto (fun j => 6 * ρ j) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using hρ_tend.const_mul 6) (Eventually.of_forall fun j => mul_pos (by norm_num) (hρ_pos j))
        have h1 := (hθ_lim.comp h6ρ).const_mul (6 ^ m * ENNReal.toReal (volume (Metric.ball (0 : Eu m) 1)))
        refine h1.congr' (Eventually.of_forall fun j => ?_)
        have hvol_pos : (0 : ℝ) < ENNReal.toReal (volume (Metric.ball (0 : Eu m) 1)) :=
          ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Eu m) one_pos).ne'
            (measure_ball_lt_top.ne)
        have hρm_ne : (ρ j) ^ m ≠ 0 := pow_ne_zero m (hρ_pos j).ne'
        have h6m_ne : (6 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        dsimp only [Function.comp_apply]
        rw [mul_pow, inv_pow]
        field_simp [hvol_pos.ne', hρm_ne, h6m_ne]
      obtain ⟨Λ, hΛ⟩ := hseq_tend.bddAbove_range
      exact ⟨Λ, fun j => (hle_j j).trans (hΛ ⟨j, rfl⟩)⟩
    rcases hW_bdd with ⟨Λ_W, hW_mass⟩
    -- Define the open sets in `TMan`:
    -- `U_T = torusExp n '' B(0, 4)` (stationary), `A_T = torusExp n '' {3/4 < ‖z‖ < 3/2}` (integral)!
    let U_T : Set TMan := TorusN.torusExp n '' Metric.ball (0 : Eu n) 4
    let A_T : Set TMan := TorusN.torusExp n '' {z : Eu n | (3 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 3 / 2}
    have hUT_open : IsOpen U_T :=
      TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
    have hUT_sub : U_T ⊆ blowupBallT n := image_mono (Metric.ball_subset_ball (by norm_num))
    have hAT_euc_open : IsOpen {z : Eu n | (3 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 3 / 2} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hAT_open : IsOpen A_T :=
      TorusN.isOpen_torusExp_image hAT_euc_open (fun z hz => by
        rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2])
    have hAT_sub : A_T ⊆ blowupBallT n := image_mono fun z hz => by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2]
    -- Verify `W j` is `gT j`-stationary on `U_T` and `gT j`-integral on `A_T`!
    have hW_stat : ∀ j, IsStationaryIn (gT j) U_T (W j) := fun j =>
      isStationaryIn_blowupVarifold g hg hψ_sm hψ_emb hψ_inj (hρ_pos j) hUT_sub (hVs_m j).1
        (fun Φ C hΦ hΦ0 _ _ _ => (hVs_stat j).2 Φ hΦ hΦ0)
    have hW_int : ∀ j, IsIntegralVarifold m (gT j) ((W j).restrict (Plane.pt ⁻¹' A_T)) := fun j => by
      refine isIntegralVarifold_blowupVarifold g hg hψ_sm hψ_emb hψ_inj (hρ_pos j) hAT_open hAT_sub ?_
      -- Show `blowupInv ψ (ρ j) '' A_T ⊆ interior K_j`!
      have hsub_int : blowupInv ψ (ρ j) '' A_T ⊆
          interior {y | ENNReal.ofReal (ρ j / 2) ≤ riemDist g x y ∧ riemDist g x y ≤ ENNReal.ofReal (2 * ρ j)} := by
        have hopen_im : IsOpen (blowupInv ψ (ρ j) '' A_T) := by
          have heq : blowupInv ψ (ρ j) '' A_T = ψ '' {w : Eu n | (3 / 4 : ℝ) * ρ j < ‖w‖ ∧ ‖w‖ < (3 / 2 : ℝ) * ρ j} := by
            ext y; constructor
            · rintro ⟨_, ⟨z, ⟨h1, h2⟩, rfl⟩, rfl⟩
              have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := by
                rw [Metric.mem_ball, dist_zero_right]; linarith
              refine ⟨ρ j • z, ⟨?_, ?_⟩, by simp [blowupInv, TorusN.torusLog_torusExp hz6]⟩
              · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos j)]; nlinarith [hρ_pos j]
              · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos j)]; nlinarith [hρ_pos j]
            · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
              let z := (ρ j)⁻¹ • w
              have hzn1 : (3 / 4 : ℝ) < ‖z‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hρ_pos j))]
                calc (3 / 4 : ℝ) = (ρ j)⁻¹ * ((3 / 4 : ℝ) * ρ j) := by field_simp [(hρ_pos j).ne']
                  _ < (ρ j)⁻¹ * ‖w‖ := mul_lt_mul_of_pos_left h1 (inv_pos.mpr (hρ_pos j))
              have hzn2 : ‖z‖ < 3 / 2 := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hρ_pos j))]
                calc (ρ j)⁻¹ * ‖w‖ < (ρ j)⁻¹ * ((3 / 2 : ℝ) * ρ j) := mul_lt_mul_of_pos_left h2 (inv_pos.mpr (hρ_pos j))
                  _ = 3 / 2 := by field_simp [(hρ_pos j).ne']
              have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := by rw [Metric.mem_ball, dist_zero_right]; linarith
              exact ⟨TorusN.torusExp n z, ⟨z, ⟨hzn1, hzn2⟩, rfl⟩, by
                simp [blowupInv, TorusN.torusLog_torusExp hz6, z, smul_smul, mul_inv_cancel₀ (hρ_pos j).ne']⟩
          rw [heq]
          exact hψ_emb.isOpenMap _ ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
        refine interior_maximal ?_ hopen_im
        rintro _ ⟨_, ⟨z, ⟨h1, h2⟩, rfl⟩, rfl⟩
        have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := by rw [Metric.mem_ball, dist_zero_right]; linarith
        have hbil := hρ_bilip j z (by linarith)
        simp only [blowupInv, TorusN.torusLog_torusExp hz6, mem_setOf_eq]
        constructor
        · rw [← ENNReal.ofReal_toReal (riemDist_ne_top g x _)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [hbil.1, hρ_pos j])
        · rw [← ENNReal.ofReal_toReal (riemDist_ne_top g x _)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [hbil.2, hρ_pos j])
      -- Restrict `hVs_int j` from `interior K_j` to `blowupInv ψ (ρ j) '' A_T` via `isIntegralVarifold_restrict_isOpen`!
      have hAT_M_open : IsOpen (blowupInv ψ (ρ j) '' A_T) := by
        have heq : blowupInv ψ (ρ j) '' A_T = blowupBallM ψ (ρ j) ∩ blowupMap ψ (ρ j) ⁻¹' A_T := by
          ext y; constructor
          · rintro ⟨p, hp, rfl⟩
            have hBT : blowupBallT n ⊆ TorusN.torusOpen n := fun _ ⟨z, hz, hz_eq⟩ =>
              hz_eq ▸ TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
            exact ⟨blowupInv_mem_blowupBallM (hρ_pos j) (hAT_sub hp),
              by rw [mem_preimage, blowupMap_blowupInv hψ_emb.injective (hρ_pos j) (hBT (hAT_sub hp))]; exact hp⟩
          · rintro ⟨hyB, hyA⟩
            exact ⟨blowupMap ψ (ρ j) y, hyA, blowupInv_blowupMap hψ_emb.injective (hρ_pos j) hyB⟩
        rw [heq]
        exact ((contMDiffOn_blowupMap hψ_sm hψ_emb hψ_inj (ρ j)).continuousOn.mono
          (by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩)).isOpen_inter_preimage (hψ_emb.isOpenMap _ Metric.isOpen_ball) hAT_open
      have hrestr := isIntegralVarifold_restrict_isOpen g (hVs_int j) hAT_M_open
      rw [Measure.restrict_restrict (hAT_M_open.preimage continuous_plane_pt).measurableSet,
        inter_eq_left.mpr (preimage_mono hsub_int)] at hrestr
      exact hrestr
    -- Pass to a weakly convergent subsequence `W (φ j) → W_∞` via `allard_compactness_varying` on `A_T`!
    obtain ⟨φ, W_inf, hφ_mono, hWinf_m, hWinf_tend, hWinf_int, _⟩ :=
      allard_compactness_varying TMan hn hm1 hmn hAllard gT (TorusN.gFlat n) hgT_mem
        (TorusN.gFlat_mem_Met n) hgT_tend A_T hAT_open W Λ_W
        (fun j => ⟨hW_m j, hW_mass j, hW_int j,
          fun Φ C hΦ hΦ0 hC hCA hΦout => hW_stat j Φ C hΦ hΦ0 hC (hCA.trans (image_mono fun z hz => by
            rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2])) hΦout⟩)
    -- `W_inf` is `gFlat n`-stationary on ALL of `U_T`!
    have hWinf_stat : IsStationaryIn (TorusN.gFlat n) U_T W_inf :=
      isStationaryIn_of_varifoldTendsto_varying (fun j => hgT_mem (φ j)) (TorusN.gFlat_mem_Met n)
        (hgT_tend.comp hφ_mono.tendsto_atTop) hWinf_tend hWinf_m.1
        (fun j => (hW_m (φ j)).1) (fun j => hW_stat (φ j))
    -- Define the flat limit weight measure `μ_flat := ENNReal.ofReal (θ x) • (volume.map (torusExp n ∘ e_P))`
    -- (restricted to `Metric.ball 0 5` so `μ_flat` is finite on `TMan`!).
    let μ_flat : Measure TMan :=
      ENNReal.ofReal (θ x) • ((volume.restrict (Metric.ball (0 : Eu m) 5)).map (TorusN.torusExp n ∘ e_P))
    have hμ_flat_fin : μ_flat univ ≠ ⊤ := by
      rw [Measure.smul_apply, smul_eq_mul,
        Measure.map_apply ((TorusN.contMDiff_torusExp n).continuous.comp e_P.continuous).measurable MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    have hWinf_wfin : varifoldWeight W_inf univ ≠ ⊤ := by
      rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
      exact hWinf_m.1
    -- Helper: if an open set `O_e ⊆ Metric.ball (0 : Eu n) 4` has `blowupInv ψ (ρ j) '' (torusExp n '' O_e) ⊆ K_jᶜ`
    -- for all `j`, then `(varifoldWeight W_inf).restrict (torusExp n '' O_e) = μ_flat.restrict (torusExp n '' O_e)`!
    have hweight_flat_on : ∀ O_e : Set (Eu n), IsOpen O_e → O_e ⊆ Metric.ball (0 : Eu n) 4 →
        (∀ j, ∀ z ∈ O_e, ψ (ρ j • z) ∉ {y | ENNReal.ofReal (ρ j / 2) ≤ riemDist g x y ∧
          riemDist g x y ≤ ENNReal.ofReal (2 * ρ j)}) →
        (varifoldWeight W_inf).restrict (TorusN.torusExp n '' O_e) =
          μ_flat.restrict (TorusN.torusExp n '' O_e) := by
      intro O_e hOe_open hOe4 hOe_out
      have hOe6 : O_e ⊆ Metric.ball (0 : Eu n) 6 := hOe4.trans (Metric.ball_subset_ball (by norm_num))
      have hO_open : IsOpen (TorusN.torusExp n '' O_e) := TorusN.isOpen_torusExp_image hOe_open hOe6
      refine measure_restrict_eq_of_forall_contMDiff_integral_eq hWinf_wfin hμ_flat_fin hO_open ?_
      intro f hf_sm hf_out ⟨K_f, hKf_comp, hKf_sub, hf_Kout⟩
      -- Lift `f` to `f_euc : C(Eu n, ℝ)` with compact support inside `O_e ⊆ B(0, 4)`:
      let K_e : Set (Eu n) := TorusN.torusLog n '' K_f
      have hBT : TorusN.torusExp n '' O_e ⊆ TorusN.torusOpen n := by
        rintro _ ⟨z, hz, rfl⟩; exact TorusN.torusExp_mem_torusOpen (hOe6 hz)
      have hKe_comp : IsCompact K_e :=
        hKf_comp.image_of_continuousOn ((TorusN.contMDiffOn_torusLog n).continuousOn.mono (hKf_sub.trans hBT))
      have hKe_sub : K_e ⊆ O_e := by
        rintro _ ⟨p, hp, rfl⟩
        rcases hKf_sub hp with ⟨z, hz, rfl⟩
        rwa [TorusN.torusLog_torusExp (hOe6 hz)]
      let f_euc_fn : Eu n → ℝ := fun z => if z ∈ Metric.ball (0 : Eu n) 6 then f (TorusN.torusExp n z) else 0
      have hf_euc_out : ∀ z, z ∉ K_e → f_euc_fn z = 0 := fun z hz => by
        dsimp only [f_euc_fn]; split_ifs with hz6
        · refine hf_Kout (TorusN.torusExp n z) fun hK => hz ?_
          exact ⟨TorusN.torusExp n z, hK, TorusN.torusLog_torusExp hz6⟩
        · rfl
      have hf_euc_cont : Continuous f_euc_fn := by
        rw [continuous_iff_continuousAt]
        intro z₀
        by_cases hz₀ : z₀ ∈ Metric.ball (0 : Eu n) 5
        · refine (hf_sm.continuous.comp (TorusN.contMDiff_torusExp n).continuous).continuousAt.congr ?_
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num : (5 : ℝ) ≤ 6) hz₀)] with z hz
          dsimp only [Function.comp_apply, f_euc_fn]; rw [if_pos hz]
        · have hnot : z₀ ∉ K_e := fun h => hz₀ (Metric.ball_subset_ball (by norm_num : (4 : ℝ) ≤ 5) (hOe4 (hKe_sub h)))
          refine continuousAt_const (y := (0 : ℝ)).congr ?_
          filter_upwards [hKe_comp.isClosed.isOpen_compl.mem_nhds hnot] with z hz
          exact (hf_euc_out z hz).symm
      let f_euc : C(Eu n, ℝ) := ⟨f_euc_fn, hf_euc_cont⟩
      have hf_euc_cs : HasCompactSupport f_euc := HasCompactSupport.of_support_subset_isCompact hKe_comp fun z hz => by
        by_contra hnot; exact hz (hf_euc_out z hnot)
      -- 1) `∫ p, f p ∂(varifoldWeight (W (φ j))) → ∫ p, f p ∂(varifoldWeight W_inf)` by `hWinf_tend`!
      have hlim_L : Tendsto (fun j => ∫ p, f p ∂(varifoldWeight (W (φ j)))) atTop
          (𝓝 (∫ p, f p ∂(varifoldWeight W_inf))) := by
        let fb : BoundedContinuousFunction (Plane n TMan) ℝ :=
          BoundedContinuousFunction.mkOfCompact ⟨fun Q => f Q.pt, hf_sm.continuous.comp continuous_plane_pt⟩
        have h1 := hWinf_tend fb
        have heq_w : ∀ μ : Measure (Plane n TMan), ∫ p, f p ∂(varifoldWeight μ) = ∫ Q, fb Q ∂μ := fun μ => by
          rw [varifoldWeight, integral_map continuous_plane_pt.measurable.aemeasurable hf_sm.continuous.aestronglyMeasurable]
          rfl
        simpa only [heq_w] using h1
      -- 2) For every `j`, `∫ p, f p ∂(varifoldWeight (W j)) = (ρ j)⁻¹^m * ∫ y, (range ψ).indicator (fun y => f_euc ((ρ j)⁻¹ • invFun ψ y)) y ∂(varifoldWeight V)`!
      have hterm_eq : ∀ j, ∫ p, f p ∂(varifoldWeight (W j)) =
          (ρ j)⁻¹ ^ m * ∫ y, (range ψ).indicator (fun y => f_euc ((ρ j)⁻¹ • Function.invFun ψ y)) y ∂(varifoldWeight V) := by
        intro j
        rw [integral_varifoldWeight_blowupVarifold hψ_sm hψ_emb hψ_inj (hρ_pos j) f hf_sm.continuous]
        congr 1
        -- On `blowupBallM ψ (ρ j)`, `f (blowupMap ψ (ρ j) y) = 0` outside `ψ '' ((ρ j • ·) '' K_e) ⊆ K_jᶜ`, where `Vs j = V`!
        let K_j : Set M := {y | ENNReal.ofReal (ρ j / 2) ≤ riemDist g x y ∧ riemDist g x y ≤ ENNReal.ofReal (2 * ρ j)}
        have hKj_cl : IsClosed K_j :=
          (isClosed_le continuous_const (continuous_riemDist_left g x)).inter
            (isClosed_le (continuous_riemDist_left g x) continuous_const)
        have hVs_w_eq : (varifoldWeight (Vs j)).restrict K_jᶜ = (varifoldWeight V).restrict K_jᶜ := by
          rw [varifoldWeight, varifoldWeight,
            Measure.restrict_map continuous_plane_pt.measurable hKj_cl.isOpen_compl.measurableSet,
            Measure.restrict_map continuous_plane_pt.measurable hKj_cl.isOpen_compl.measurableSet,
            hVs_out j]
        have hopenM : IsOpen (blowupBallM ψ (ρ j)) := hψ_emb.isOpenMap _ Metric.isOpen_ball
        have hind_eq : (blowupBallM ψ (ρ j)).indicator (fun y => f (blowupMap ψ (ρ j) y)) =
            K_jᶜ.indicator ((range ψ).indicator (fun y => f_euc ((ρ j)⁻¹ • Function.invFun ψ y))) := by
          funext y
          by_cases hyR : y ∈ range ψ
          · rcases hyR with ⟨w, rfl⟩
            have hinv : Function.invFun ψ (ψ w) = w := Function.leftInverse_invFun hψ_emb.injective w
            let z := (ρ j)⁻¹ • w
            have hρz : ρ j • z = w := by simp [z, smul_smul, mul_inv_cancel₀ (hρ_pos j).ne']
            by_cases hzKe : z ∈ K_e
            · have hz4 : z ∈ Metric.ball (0 : Eu n) 4 := hOe4 (hKe_sub hzKe)
              have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz4
              have hwB : ψ w ∈ blowupBallM ψ (ρ j) := by
                refine ⟨w, ?_, rfl⟩
                rw [Metric.mem_ball, dist_zero_right]
                have h1 : ‖z‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz4
                have h2 : ‖w‖ = ρ j * ‖z‖ := by
                  rw [← hρz, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos j)]
                nlinarith [hρ_pos j]
              have hwKc : ψ w ∈ K_jᶜ := by rw [← hρz]; exact hOe_out j z (hKe_sub hzKe)
              rw [Set.indicator_of_mem hwB, Set.indicator_of_mem hwKc,
                Set.indicator_of_mem (show ψ w ∈ range ψ from ⟨w, rfl⟩)]
              simp only [blowupMap, ContinuousMap.coe_mk, f_euc, f_euc_fn, hinv]
              change f (TorusN.torusExp n z) = if z ∈ Metric.ball 0 6 then f (TorusN.torusExp n z) else 0
              rw [if_pos hz6]
            · have hf0 : f_euc z = 0 := hf_euc_out z hzKe
              have hL0 : (blowupBallM ψ (ρ j)).indicator (fun y => f (blowupMap ψ (ρ j) y)) (ψ w) = 0 := by
                by_cases hwB : ψ w ∈ blowupBallM ψ (ρ j)
                · rw [Set.indicator_of_mem hwB]
                  have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := by
                    rcases hwB with ⟨w', hw', hww'⟩
                    rcases hψ_emb.injective hww' with rfl
                    have hwn : ‖w'‖ < (9 / 2 : ℝ) * ρ j := by simpa [Metric.mem_ball, dist_zero_right] using hw'
                    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hρ_pos j))]
                    calc (ρ j)⁻¹ * ‖w'‖ < (ρ j)⁻¹ * ((9 / 2 : ℝ) * ρ j) := mul_lt_mul_of_pos_left hwn (inv_pos.mpr (hρ_pos j))
                      _ = 9 / 2 := by field_simp [(hρ_pos j).ne']
                      _ < 6 := by norm_num
                  have h1 : f_euc_fn z = f (TorusN.torusExp n z) := by simp only [f_euc_fn, hz6, ↓reduceIte]
                  change f (TorusN.torusExp n ((ρ j)⁻¹ • Function.invFun ψ (ψ w))) = 0
                  rw [hinv]; change f (TorusN.torusExp n z) = 0; rw [← h1]; exact hf0
                · rw [Set.indicator_of_notMem hwB]
              have hR0 : K_jᶜ.indicator ((range ψ).indicator (fun y => f_euc ((ρ j)⁻¹ • Function.invFun ψ y))) (ψ w) = 0 := by
                by_cases hwKc : ψ w ∈ K_jᶜ
                · rw [Set.indicator_of_mem hwKc, Set.indicator_of_mem (show ψ w ∈ range ψ from ⟨w, rfl⟩), hinv]; exact hf0
                · rw [Set.indicator_of_notMem hwKc]
              rw [hL0, hR0]
          · have hnotB : y ∉ blowupBallM ψ (ρ j) := fun ⟨w, _, h⟩ => hyR ⟨w, h⟩
            rw [Set.indicator_of_notMem hnotB]
            by_cases hyKc : y ∈ K_jᶜ
            · rw [Set.indicator_of_mem hyKc, Set.indicator_of_notMem hyR]
            · rw [Set.indicator_of_notMem hyKc]
        have hind_eq2 : K_jᶜ.indicator ((range ψ).indicator (fun y => f_euc ((ρ j)⁻¹ • Function.invFun ψ y))) =
            (range ψ).indicator (fun y => f_euc ((ρ j)⁻¹ • Function.invFun ψ y)) := by
          funext y
          by_cases hyKc : y ∈ K_jᶜ
          · rw [Set.indicator_of_mem hyKc]
          · rw [Set.indicator_of_notMem hyKc]
            symm
            by_cases hyR : y ∈ range ψ
            · rw [Set.indicator_of_mem hyR]
              rcases hyR with ⟨w, rfl⟩
              have hinv : Function.invFun ψ (ψ w) = w := Function.leftInverse_invFun hψ_emb.injective w
              rw [hinv]
              refine hf_euc_out _ fun hzKe => hyKc ?_
              have hρz : ρ j • ((ρ j)⁻¹ • w) = w := by simp [smul_smul, mul_inv_cancel₀ (hρ_pos j).ne']
              rw [← hρz]; exact hOe_out j _ (hKe_sub hzKe)
            · rw [Set.indicator_of_notMem hyR]
        rw [← integral_indicator hopenM.measurableSet, hind_eq,
          integral_indicator hKj_cl.isOpen_compl.measurableSet, hVs_w_eq,
          ← integral_indicator hKj_cl.isOpen_compl.measurableSet, hind_eq2]
      -- 3) Apply `he_P_lim f_euc hf_euc_cs` to get `∫ p, f p ∂(varifoldWeight W_inf) = θ x * ∫ u, f_euc (e_P u) ∂volume = ∫ p, f p ∂μ_flat`!
      have hlim_R : Tendsto (fun j => ∫ p, f p ∂(varifoldWeight (W (φ j)))) atTop
          (𝓝 (θ x * ∫ u : Eu m, f_euc (e_P u) ∂(volume : Measure (Eu m)))) := by
        simp_rw [hterm_eq]
        have hρ_nhds : Tendsto (fun j => ρ (φ j)) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hρ_tend.comp hφ_mono.tendsto_atTop) (Eventually.of_forall fun j => hρ_pos (φ j))
        exact (he_P_lim f_euc hf_euc_cs).comp hρ_nhds
      have hflat_eq : ∫ p, f p ∂μ_flat = θ x * ∫ u : Eu m, f_euc (e_P u) ∂(volume : Measure (Eu m)) := by
        unfold μ_flat
        rw [integral_smul_measure, ENNReal.toReal_ofReal hθ_pos.le, smul_eq_mul,
          integral_map ((TorusN.contMDiff_torusExp n).continuous.comp e_P.continuous).measurable.aemeasurable
            hf_sm.continuous.aestronglyMeasurable]
        congr 1
        rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        by_cases hu : u ∈ Metric.ball (0 : Eu m) 5
        · rw [Set.indicator_of_mem hu]
          have heu : ‖e_P u‖ < 5 := by rw [e_P.norm_map]; simpa [Metric.mem_ball, dist_zero_right] using hu
          have heu6 : e_P u ∈ Metric.ball (0 : Eu n) 6 := by rw [Metric.mem_ball, dist_zero_right]; linarith
          simp only [Function.comp_apply, ContinuousMap.coe_mk, f_euc, f_euc_fn, heu6, ↓reduceIte]
        · rw [Set.indicator_of_notMem hu]
          have hnot : e_P u ∉ K_e := fun h => by
            have h4 : ‖e_P u‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hOe4 (hKe_sub h)
            rw [e_P.norm_map] at h4
            exact hu (by rw [Metric.mem_ball, dist_zero_right]; linarith)
          exact (hf_euc_out (e_P u) hnot).symm
      rw [hflat_eq]
      exact tendsto_nhds_unique hlim_L hlim_R
    -- Apply `hweight_flat_on` to `O_in = B(0, 1/3)` and `O_out = {11/4 < ‖z‖ < 19/5}`!
    let O_in : Set (Eu n) := Metric.ball (0 : Eu n) (1 / 3)
    let O_out : Set (Eu n) := {z : Eu n | (11 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 19 / 5}
    have hOin_flat : (varifoldWeight W_inf).restrict (TorusN.torusExp n '' O_in) =
        μ_flat.restrict (TorusN.torusExp n '' O_in) := by
      refine hweight_flat_on O_in Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num)) fun j z hz hK => ?_
      have hzn : ‖z‖ < 1 / 3 := by simpa [O_in, Metric.mem_ball, dist_zero_right] using hz
      have hbil := (hρ_bilip j z (by linarith)).2
      have hlo := ENNReal.toReal_mono (riemDist_ne_top g x _) hK.1
      rw [ENNReal.toReal_ofReal (by positivity)] at hlo
      nlinarith [hρ_pos j]
    have hOout_flat : (varifoldWeight W_inf).restrict (TorusN.torusExp n '' O_out) =
        μ_flat.restrict (TorusN.torusExp n '' O_out) := by
      refine hweight_flat_on O_out
        ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
        (fun z hz => by rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2])
        fun j z hz hK => ?_
      have hbil := (hρ_bilip j z (by linarith [hz.2])).1
      have hhi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK.2
      rw [ENNReal.toReal_ofReal (by positivity)] at hhi
      nlinarith [hρ_pos j, hz.1]
    -- **Variation 1 (`X_perp`):** force `Q_euc = range e_P` for `W_inf`-a.e. `Q` with `Q.pt ∈ torusExp n '' B(0, 3)`!
    let P_sub : Submodule ℝ (Eu n) := e_P.toLinearMap.range
    let P_orth : Eu n →L[ℝ] Eu n := P_subᗮ.starProjection
    have hP_orth_zero_iff : ∀ v : Eu n, P_orth v = 0 ↔ v ∈ P_sub := fun v => by
      constructor
      · intro h0
        have hv : v ∈ P_subᗮᗮ := by
          rw [Submodule.mem_orthogonal]
          intro w hw
          have h1 := Submodule.inner_starProjection_left_eq_right P_subᗮ w v
          have h2 : P_orth w = w := Submodule.starProjection_eq_self_iff.mpr hw
          change inner ℝ (P_orth w) v = inner ℝ w (P_orth v) at h1
          rw [h2, h0, inner_zero_right] at h1
          exact h1
        rwa [Submodule.orthogonal_orthogonal] at hv
      · intro hv
        rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
        have h1 := Submodule.inner_starProjection_left_eq_right P_subᗮ v (P_orth v)
        have h2 : P_orth (P_orth v) = P_orth v := Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)
        have h3 : inner ℝ v (P_orth v) = 0 :=
          Submodule.inner_right_of_mem_orthogonal hv (Submodule.coe_mem _)
        change inner ℝ (P_orth v) (P_orth v) = inner ℝ v (P_orth (P_orth v)) at h1
        rw [h1, h2, h3]
    let b₁ : ContDiffBump (0 : Eu n) := ⟨31 / 10, 7 / 2, by norm_num, by norm_num⟩
    let F_perp : ℝ × Eu n → Eu n := fun sz => sz.2 + sz.1 • (b₁ sz.2 • P_orth sz.2)
    have hF_perp_cd : ContDiff ℝ ∞ F_perp :=
      contDiff_snd.add (contDiff_fst.smul ((b₁.contDiff.comp contDiff_snd).smul (P_orth.contDiff.comp contDiff_snd)))
    let K₁ : Set TMan := TorusN.torusExp n '' Metric.closedBall (0 : Eu n) (7 / 2)
    have hK₁_comp : IsCompact K₁ :=
      (isCompact_closedBall (0 : Eu n) (7 / 2)).image (TorusN.contMDiff_torusExp n).continuous
    have hK₁_sub : K₁ ⊆ U_T := image_mono (Metric.closedBall_subset_ball (by norm_num))
    let Φ₁ : ℝ × TMan → TMan := fun sp =>
      if sp.2 ∈ TorusN.torusOpen n then TorusN.torusExp n (F_perp (sp.1, TorusN.torusLog n sp.2)) else sp.2
    have hΦ₁0 : ∀ p, Φ₁ (0, p) = p := fun p => by
      dsimp only [Φ₁]; split_ifs with hp
      · simp [F_perp, TorusN.torusExp_torusLog hp]
      · rfl
    have hΦ₁_out : ∀ s p, p ∉ K₁ → Φ₁ (s, p) = p := fun s p hp => by
      dsimp only [Φ₁]; split_ifs with hpO
      · have hnot : TorusN.torusLog n p ∉ Metric.closedBall (0 : Eu n) (7 / 2) := fun h =>
          hp ⟨TorusN.torusLog n p, h, TorusN.torusExp_torusLog hpO⟩
        have hb0 : b₁ (TorusN.torusLog n p) = 0 := b₁.zero_of_le_dist
          (le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot))
        simp [F_perp, hb0, TorusN.torusExp_torusLog hpO]
      · rfl
    have hΦ₁_sm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ₁ := by
      intro ⟨s₀, p₀⟩
      by_cases hp₀ : p₀ ∈ TorusN.torusOpen n
      · have hlog : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
            (fun sp : ℝ × TMan => TorusN.torusLog n sp.2) (s₀, p₀) := by
          change ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ (TorusN.torusLog n ∘ Prod.snd) (s₀, p₀)
          exact ((TorusN.contMDiffOn_torusLog n).contMDiffAt ((TorusN.isOpen_torusOpen n).mem_nhds hp₀)).comp
            (s₀, p₀) contMDiffAt_snd
        have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
            (fun sp : ℝ × TMan => TorusN.torusExp n
              (TorusN.torusLog n sp.2 + sp.1 • (b₁ (TorusN.torusLog n sp.2) • P_orth (TorusN.torusLog n sp.2)))) (s₀, p₀) :=
          (TorusN.contMDiff_torusExp n).contMDiffAt.comp (s₀, p₀)
            (hlog.add (contMDiffAt_fst.smul
              ((b₁.contDiff.contMDiff.contMDiffAt.comp (s₀, p₀) hlog).smul
                (P_orth.contDiff.contMDiff.contMDiffAt.comp (s₀, p₀) hlog))))
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_snd ((TorusN.isOpen_torusOpen n).mem_nhds hp₀)] with sp hsp
        dsimp only [Φ₁, F_perp]; rw [if_pos (show sp.2 ∈ TorusN.torusOpen n from hsp)]
      · have hnotK : p₀ ∉ K₁ := fun ⟨z, hz, hze⟩ => hp₀ (hze ▸ TorusN.torusExp_mem_torusOpen
          (Metric.closedBall_subset_ball (by norm_num) hz))
        refine contMDiffAt_snd.congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_snd (hK₁_comp.isClosed.isOpen_compl.mem_nhds hnotK)] with sp hsp
        exact hΦ₁_out sp.1 sp.2 hsp
    -- Extract `J₁_perp` and compute it explicitly for `Q` with `Q.pt ∈ U_T` and `finrank Q.dir = m`!
    obtain ⟨_, _, J₁_p, _, _, _, hJ₁p_cont, _, hExp₁⟩ :=
      planeJacobian_C2_expansion (TorusN.gFlat n) (TorusN.gFlat_mem_Met n) Φ₁ hΦ₁_sm hΦ₁0
    have hJ₁p_zero_out : ∀ Q : Plane n TMan, Q.pt ∉ K₁ → J₁_p Q = 0 := fun Q hQ => by
      have h1 : ∀ s : ℝ, planeJacobian (TorusN.gFlat n) (fun p => Φ₁ (s, p)) Q = 1 := fun s => by
        have hev : (fun p => Φ₁ (s, p)) =ᶠ[𝓝 Q.pt] id := by
          filter_upwards [hK₁_comp.isClosed.isOpen_compl.mem_nhds hQ] with p hp; exact hΦ₁_out s p hp
        have hpt : Φ₁ (s, Q.pt) = Q.pt := hΦ₁_out s Q.pt hQ
        have hd_f : MDifferentiableAt (𝓡 n) (𝓡 n) (fun p => Φ₁ (s, p)) Q.pt :=
          (hΦ₁_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) Q.pt
        have hwr : writtenInExtChartAt (𝓡 n) (𝓡 n) Q.pt (fun p => Φ₁ (s, p)) =ᶠ[𝓝 (extChartAt (𝓡 n) Q.pt Q.pt)] id := by
          let c := extChartAt (𝓡 n) Q.pt
          have hcont : ContinuousAt c.symm (c Q.pt) :=
            (continuousOn_extChartAt_symm Q.pt).continuousAt (extChartAt_target_mem_nhds Q.pt)
          have hmap : c.symm (c Q.pt) = Q.pt := c.left_inv (mem_extChartAt_source Q.pt)
          filter_upwards [hcont.tendsto.eventually (by rw [hmap]; exact hev),
            extChartAt_target_mem_nhds Q.pt] with z hz hzt
          simp only [writtenInExtChartAt, Function.comp_apply, c, hz, hpt]
          exact (extChartAt (𝓡 n) Q.pt).right_inv hzt
        have h1_d : ∀ u : TangentSpace (𝓡 n) Q.pt,
            (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ₁ (s, p)) Q.pt u : Eu n) = (u : Eu n) := fun u => by
          rw [mfderiv, ite_eq_left hd_f, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hwr.fderiv_eq, fderiv_id]; rfl
        have haux : ∀ (y : TMan) (hy : y = Q.pt) (L : TangentSpace (𝓡 n) Q.pt →L[ℝ] TangentSpace (𝓡 n) y),
            (∀ u, (L u : Eu n) = (u : Eu n)) →
            (gram (TorusN.gFlat n) y fun i => L (Module.finBasis ℝ Q.dir i).1) =
              gram (TorusN.gFlat n) Q.pt fun i => (Module.finBasis ℝ Q.dir i).1 := by
          rintro _ rfl L hL; ext a b; simp only [gram, Matrix.of_apply]
          have ha : L (Module.finBasis ℝ Q.dir a).1 = (Module.finBasis ℝ Q.dir a).1 := hL _
          have hb : L (Module.finBasis ℝ Q.dir b).1 = (Module.finBasis ℝ Q.dir b).1 := hL _
          rw [ha, hb]
        unfold planeJacobian; rw [haux _ hpt _ h1_d]
        have hpos : 0 < (gram (TorusN.gFlat n) Q.pt fun i => (Module.finBasis ℝ Q.dir i).1).det :=
          det_gram_pos (TorusN.gFlat_mem_Met n) Q.pt
            ((Module.finBasis ℝ Q.dir).linearIndependent.map' Q.dir.subtype (Submodule.ker_subtype Q.dir))
        rw [div_self hpos.ne', Real.sqrt_one]
      have hd := (hExp₁ (Measure.dirac Q) (by simp)).1
      simp_rw [integral_dirac] at hd
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (h1 s).symm)).unique (hasDerivAt_const 0 1)
    -- General flat divergence formula for ANY smooth vector field `X : Eu n → Eu n` on `U_T`!
    -- For `Q` with `Q.pt = torusExp n z` (`z ∈ B(0, 4)`), let `Q_euc := Q.dir.map (mfderiv (torusLog n) Q.pt)`
    -- with orthonormal basis `e_Q := stdOrthonormalBasis ℝ Q_euc`; then for `F(s, z) = z + s • X z`:
    -- `HasDerivAt (fun s => planeJacobian (gFlat n) (Φ_X s) Q) (∑ i, inner ℝ (e_Q i) (fderiv ℝ X z (e_Q i))) 0`!
    have hdiv_formula : ∀ (X : Eu n → Eu n) (hX : ContDiff ℝ ∞ X)
        (Φ_X : ℝ × TMan → TMan)
        (hΦX_eq : ∀ s, ∀ p ∈ TorusN.torusOpen n, Φ_X (s, p) = TorusN.torusExp n (TorusN.torusLog n p + s • X (TorusN.torusLog n p)))
        (Q : Plane n TMan) (z : Eu n) (hz : z ∈ Metric.ball (0 : Eu n) 4) (hQz : Q.pt = TorusN.torusExp n z),
        let Q_euc : Submodule ℝ (Eu n) := Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
        let e_Q := stdOrthonormalBasis ℝ Q_euc
        HasDerivAt (fun s : ℝ => planeJacobian (TorusN.gFlat n) (fun p => Φ_X (s, p)) Q)
          (∑ i : Fin (Module.finrank ℝ Q_euc), inner ℝ (e_Q i : Eu n) (fderiv ℝ X z (e_Q i : Eu n))) 0 := by
      intro X hX Φ_X hΦX_eq Q z hz hQz Q_euc e_Q
      have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz
      have hQopen : Q.pt ∈ TorusN.torusOpen n := hQz ▸ TorusN.torusExp_mem_torusOpen hz6
      have hQlog : TorusN.torusLog n Q.pt = z := by rw [hQz, TorusN.torusLog_torusExp hz6]
      have hlog_inj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt) := by
        intro a b hab
        have ha := TorusN.mfderiv_torusExp_comp_torusLog hQopen a
        have hb := TorusN.mfderiv_torusExp_comp_torusLog hQopen b
        change (a : Eu n) = (b : Eu n); rw [← ha, ← hb, hab]
      let e_dir : Q.dir ≃ₗ[ℝ] Q_euc :=
        LinearEquiv.ofInjective ((mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap.domRestrict Q.dir)
          (fun a b hab => Subtype.ext (hlog_inj (by simpa using hab)))
        |>.trans (LinearEquiv.ofEq _ _ (by
          ext w; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Q_euc, Submodule.mem_map]
          exact ⟨fun ⟨⟨a, ha⟩, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩))
      let b_Q : Module.Basis (Fin (Module.finrank ℝ Q_euc)) ℝ Q.dir := e_Q.toBasis.map e_dir.symm
      have hbQ_log : ∀ i, mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt (b_Q i).1 = (e_Q i : Eu n) := fun i => by
        have h1 : e_dir (b_Q i) = e_Q i := by simp [b_Q]
        exact congrArg Subtype.val h1
      -- For EVERY `s : ℝ`, `planeJacobian (gFlat n) (Φ_X s) Q = √(det ⟨e_Q i + s • dX_z (e_Q i), e_Q j + s • dX_z (e_Q j)⟩)`!
      have hpj_eq : ∀ s : ℝ, planeJacobian (TorusN.gFlat n) (fun p => Φ_X (s, p)) Q =
          Real.sqrt (Matrix.of fun i j : Fin (Module.finrank ℝ Q_euc) =>
            inner ℝ ((e_Q i : Eu n) + s • fderiv ℝ X z (e_Q i : Eu n))
              ((e_Q j : Eu n) + s • fderiv ℝ X z (e_Q j : Eu n))).det := by
        intro s
        let β₁ : LinearMap.BilinForm ℝ Q.dir :=
          LinearMap.mk₂ ℝ
            (fun a b => (TorusN.gFlat n).1 (Φ_X (s, Q.pt))
              (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_X (s, p)) Q.pt a.1)
              (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_X (s, p)) Q.pt b.1))
            (fun a b c => by change (TorusN.gFlat n).1 _ (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_X (s, p)) _ (a.1 + b.1)) _ = _; rw [map_add, map_add]; rfl)
            (fun c a b => by change (TorusN.gFlat n).1 _ (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_X (s, p)) _ (c • a.1)) _ = _; rw [map_smul, map_smul]; rfl)
            (fun a b c => by change (TorusN.gFlat n).1 _ _ (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_X (s, p)) _ (b.1 + c.1)) = _; rw [map_add, map_add])
            (fun c a b => by change (TorusN.gFlat n).1 _ _ (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_X (s, p)) _ (c • b.1)) = _; rw [map_smul, map_smul])
        let β₂ : LinearMap.BilinForm ℝ Q.dir :=
          LinearMap.mk₂ ℝ (fun a b => (TorusN.gFlat n).1 Q.pt a.1 b.1)
            (fun a b c => by change (TorusN.gFlat n).1 _ (a.1 + b.1) c.1 = _; rw [map_add]; rfl)
            (fun c a b => by change (TorusN.gFlat n).1 _ (c • a.1) b.1 = _; rw [map_smul]; rfl)
            (fun a b c => by change (TorusN.gFlat n).1 _ a.1 (b.1 + c.1) = _; rw [map_add])
            (fun c a b => by change (TorusN.gFlat n).1 _ a.1 (c • b.1) = _; rw [map_smul])
        unfold planeJacobian
        congr 1
        have hrat := gram_det_div_eq b_Q (Module.finBasis ℝ Q.dir) β₁ β₂
        change (Matrix.of fun i j => β₁ (Module.finBasis ℝ Q.dir i) (Module.finBasis ℝ Q.dir j)).det /
          (Matrix.of fun i j => β₂ (Module.finBasis ℝ Q.dir i) (Module.finBasis ℝ Q.dir j)).det = _
        rw [hrat]
        have hden : (Matrix.of fun i j => β₂ (b_Q i) (b_Q j)) = 1 := by
          ext i j
          simp only [Matrix.of_apply, β₂, LinearMap.mk₂_apply, Matrix.one_apply]
          rw [← TorusN.inner_mfderiv_torusLog hQopen, hbQ_log i, hbQ_log j]
          exact orthonormal_iff_ite.mp e_Q.orthonormal i j
        rw [hden, Matrix.det_one, div_one]
        congr 1; ext i j
        simp only [Matrix.of_apply, β₁, LinearMap.mk₂_apply]
        -- Compute `mfderiv (Φ_X s) Q.pt = d(torusExp n)_{z + s X z} ∘ (id + s dX_z) ∘ d(torusLog n)_{Q.pt}`!
        let G_s : Eu n → Eu n := fun w => w + s • X w
        have hev : (fun p => Φ_X (s, p)) =ᶠ[𝓝 Q.pt]
            ((TorusN.torusExp n ∘ G_s) ∘ TorusN.torusLog n) := by
          filter_upwards [(TorusN.isOpen_torusOpen n).mem_nhds hQopen] with p hp
          exact hΦX_eq s p hp
        have hGs_has : HasFDerivAt G_s (ContinuousLinearMap.id ℝ (Eu n) + s • fderiv ℝ X z) z :=
          (hasFDerivAt_id z).add ((hX.differentiable (by simp) z).hasFDerivAt.const_smul s)
        have hd_log : MDifferentiableAt (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt :=
          ((TorusN.contMDiffOn_torusLog n).contMDiffAt ((TorusN.isOpen_torusOpen n).mem_nhds hQopen)).mdifferentiableAt (by simp)
        have hd_Gs : MDifferentiableAt (𝓡 n) (𝓡 n) G_s z := hGs_has.differentiableAt.mdifferentiableAt
        have hd_exp : MDifferentiableAt (𝓡 n) (𝓡 n) (TorusN.torusExp n) (G_s z) :=
          (TorusN.contMDiff_torusExp n).mdifferentiable (by simp) _
        have h1 := mfderiv_comp Q.pt (by rw [hQlog]; exact hd_exp.comp z hd_Gs) hd_log
        have h2 := mfderiv_comp z hd_exp hd_Gs
        have hfe : mfderiv (𝓡 n) (𝓡 n) G_s z = ContinuousLinearMap.id ℝ (Eu n) + s • fderiv ℝ X z := by
          rw [mfderiv_eu hGs_has.differentiableAt, hGs_has.fderiv]
        have hpt_s : Φ_X (s, Q.pt) = TorusN.torusExp n (G_s z) := by rw [hΦX_eq s Q.pt hQopen, hQlog]
        have haux : ∀ (q : TMan) (hq : q = TorusN.torusExp n (G_s z))
            (a b : TangentSpace (𝓡 n) q) (a' b' : TangentSpace (𝓡 n) (TorusN.torusExp n (G_s z))),
            (a : Eu n) = (a' : Eu n) → (b : Eu n) = (b' : Eu n) →
            (TorusN.gFlat n).1 q a b = (TorusN.gFlat n).1 (TorusN.torusExp n (G_s z)) a' b' := by
          rintro _ rfl a b a' b' ha hb; have ha' : a = a' := ha; have hb' : b = b' := hb; rw [ha', hb']
        have hcast : ∀ (y₁ y₂ : TMan) (h : y₁ = y₂) (v : TangentSpace (𝓡 n) y₁),
            ((tangentSpaceCast (𝓡 n) y₁ y₂ : TangentSpace (𝓡 n) y₁ →L[ℝ] TangentSpace (𝓡 n) y₂) v : Eu n) = (v : Eu n) := by
          rintro _ _ rfl _; rfl
        have hval : ∀ k : Fin (Module.finrank ℝ Q_euc),
            (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_X (s, p)) Q.pt (b_Q k).1 : Eu n) =
            (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n) (G_s z)
              ((e_Q k : Eu n) + s • fderiv ℝ X z (e_Q k : Eu n)) : Eu n) := fun k => by
          have hmf := congrArg (fun L : TangentSpace (𝓡 n) Q.pt →L[ℝ] TangentSpace (𝓡 n) (Φ_X (s, Q.pt)) =>
            (L (b_Q k).1 : Eu n)) hev.mfderiv_eq
          dsimp only [ContinuousLinearMap.comp_apply] at hmf
          rw [hcast _ _ (by simp [Function.comp_apply, hQlog, hpt_s]) _] at hmf
          rw [hmf, h1, hQlog, h2, hfe]
          change (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n) (G_s z)
            ((ContinuousLinearMap.id ℝ (Eu n) + s • fderiv ℝ X z)
              (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt (b_Q k).1)) : Eu n) = _
          rw [hbQ_log k]
          rfl
        rw [haux _ hpt_s _ _ _ _ (hval i) (hval j), TorusN.gFlat_torusExp]
      simp_rw [hpj_eq]
      exact hasDerivAt_sqrt_det_gram_eu (fun i => (e_Q i : Eu n))
        (by
          rw [orthonormal_iff_ite]; intro i j
          exact orthonormal_iff_ite.mp e_Q.orthonormal i j)
        (fderiv ℝ X z)
    -- Apply `hdiv_formula` to `X_perp(z) = b₁ z • P_orth z`!
    let X_perp : Eu n → Eu n := fun z => b₁ z • P_orth z
    have hXp_cd : ContDiff ℝ ∞ X_perp := b₁.contDiff.smul P_orth.contDiff
    have hXp_deriv : ∀ z u : Eu n,
        fderiv ℝ X_perp z u = b₁ z • P_orth u + (fderiv ℝ b₁ z u) • P_orth z := fun z u => by
      have h1 : HasFDerivAt X_perp
          (b₁ z • P_orth + (fderiv ℝ b₁ z).smulRight (P_orth z)) z :=
        ((b₁.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) z).hasFDerivAt.smul P_orth.hasFDerivAt
      rw [h1.fderiv]
      rfl
    -- Show `P_orth (torusLog n p) = 0` for `(varifoldWeight W_inf)`-a.e. `p ∈ torusExp n '' O_out`!
    have hOout_in_P : ∀ᵐ Q ∂W_inf, Q.pt ∈ TorusN.torusExp n '' O_out →
        P_orth (TorusN.torusLog n Q.pt) = 0 := by
      have hOout_open : IsOpen (TorusN.torusExp n '' O_out) :=
        TorusN.isOpen_torusExp_image
          ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
          (fun z hz => by rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2])
      have hbad_zero : varifoldWeight W_inf ((TorusN.torusExp n '' O_out) ∩ {p | P_orth (TorusN.torusLog n p) ≠ 0}) = 0 := by
        have hmeas_bad : MeasurableSet ((TorusN.torusExp n '' O_out) ∩ {p | P_orth (TorusN.torusLog n p) ≠ 0}) := by
          have hsub : TorusN.torusExp n '' O_out ⊆ TorusN.torusOpen n := by
            rintro _ ⟨z, hz, rfl⟩
            exact TorusN.torusExp_mem_torusOpen (by rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2])
          have hcont : ContinuousOn (fun p => P_orth (TorusN.torusLog n p)) (TorusN.torusExp n '' O_out) :=
            P_orth.continuous.comp_continuousOn ((TorusN.contMDiffOn_torusLog n).continuousOn.mono hsub)
          exact (hcont.isOpen_inter_preimage hOout_open isClosed_singleton.isOpen_compl).measurableSet
        have h1 := congrArg (fun μ : Measure TMan => μ ((TorusN.torusExp n '' O_out) ∩ {p | P_orth (TorusN.torusLog n p) ≠ 0})) hOout_flat
        rw [Measure.restrict_apply hmeas_bad, Measure.restrict_apply hmeas_bad,
          inter_assoc, inter_comm {p | P_orth (TorusN.torusLog n p) ≠ 0}, ← inter_assoc, inter_self] at h1
        rw [h1]
        unfold μ_flat
        rw [Measure.smul_apply, smul_eq_mul,
          Measure.map_apply ((TorusN.contMDiff_torusExp n).continuous.comp e_P.continuous).measurable hmeas_bad,
          Measure.restrict_apply (((TorusN.contMDiff_torusExp n).continuous.comp e_P.continuous).measurable hmeas_bad)]
        have hemp : ((TorusN.torusExp n ∘ e_P) ⁻¹' ((TorusN.torusExp n '' O_out) ∩ {p | P_orth (TorusN.torusLog n p) ≠ 0})) ∩
            Metric.ball (0 : Eu m) 5 = ∅ := by
          ext u; simp only [mem_inter_iff, mem_preimage, Function.comp_apply, mem_setOf_eq,
            mem_empty_iff_false, iff_false, not_and]
          rintro ⟨_, hne⟩ hu5
          have heu6 : e_P u ∈ Metric.ball (0 : Eu n) 6 := by
            rw [Metric.mem_ball, dist_zero_right, e_P.norm_map]
            have h5 : ‖u‖ < 5 := by simpa [Metric.mem_ball, dist_zero_right] using hu5
            linarith
          rw [TorusN.torusLog_torusExp heu6] at hne
          exact hne ((hP_orth_zero_iff (e_P u)).mpr ⟨u, rfl⟩)
        rw [hemp, measure_empty, mul_zero]
      rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable (by
        have hsub : TorusN.torusExp n '' O_out ⊆ TorusN.torusOpen n := by
          rintro _ ⟨z, hz, rfl⟩
          exact TorusN.torusExp_mem_torusOpen (by rw [Metric.mem_ball, dist_zero_right]; linarith [hz.2])
        have hcont : ContinuousOn (fun p => P_orth (TorusN.torusLog n p)) (TorusN.torusExp n '' O_out) :=
          P_orth.continuous.comp_continuousOn ((TorusN.contMDiffOn_torusLog n).continuousOn.mono hsub)
        exact (hcont.isOpen_inter_preimage hOout_open isClosed_singleton.isOpen_compl).measurableSet)] at hbad_zero
      rw [ae_iff]
      refine measure_mono_null (fun Q hQ => ?_) hbad_zero
      push Not at hQ
      exact hQ
    -- Hence `0 ≤ J₁_p Q` for `W_inf`-a.e. `Q`, AND on `B(0, 3)` we have `J₁_p Q = ∑ i, ‖P_orth (e_Q i)‖²`!
    have hJ₁p_ae_nn : ∀ᵐ Q ∂W_inf, 0 ≤ J₁_p Q := by
      filter_upwards [hOout_in_P] with Q hQ_out
      by_cases hQK : Q.pt ∈ K₁
      · rcases hQK with ⟨z, hz, hQz⟩
        have hz4 : z ∈ Metric.ball (0 : Eu n) 4 := Metric.closedBall_subset_ball (by norm_num) hz
        have hd1 : HasDerivAt (fun s => planeJacobian (TorusN.gFlat n) (fun p => Φ₁ (s, p)) Q) (J₁_p Q) 0 := by
          simpa using (hExp₁ (Measure.dirac Q) (by simp)).1
        have hd2 := hdiv_formula X_perp hXp_cd Φ₁ (fun s p hp => by simp [Φ₁, hp, F_perp, X_perp]) Q z hz4 hQz.symm
        have hJ_eq := hd1.unique hd2
        rw [hJ_eq]
        let Q_euc : Submodule ℝ (Eu n) := Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
        let e_Q := stdOrthonormalBasis ℝ Q_euc
        simp_rw [hXp_deriv]
        have hterm2_zero : ∀ i : Fin (Module.finrank ℝ Q_euc),
            fderiv ℝ b₁ z (e_Q i : Eu n) * inner ℝ (e_Q i : Eu n) (P_orth z) = 0 := fun i => by
          by_cases hz3 : ‖z‖ < 31 / 10
          · have hb_const : b₁ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : Eu n) (31 / 10) by
                simpa [Metric.mem_ball, dist_zero_right] using hz3)] with w hw
              exact b₁.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
            rw [hb_const.fderiv_eq, (hasFDerivAt_const (1 : ℝ) z).fderiv]; simp
          · push Not at hz3
            have hz_out : z ∈ O_out := ⟨by linarith, by
              have hle : ‖z‖ ≤ 7 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
              linarith⟩
            have hP0 := hQ_out ⟨z, hz_out, hQz⟩
            rw [← hQz, TorusN.torusLog_torusExp (Metric.ball_subset_ball (by norm_num) hz4)] at hP0
            rw [hP0, inner_zero_right, mul_zero]
        refine Finset.sum_nonneg fun i _ => ?_
        rw [inner_add_right, inner_smul_right, inner_smul_right, hterm2_zero i, add_zero]
        have hP_nn : 0 ≤ inner ℝ (e_Q i : Eu n) (P_orth (e_Q i : Eu n)) := by
          have hself : inner ℝ (e_Q i : Eu n) (P_orth (e_Q i : Eu n)) = ‖P_orth (e_Q i : Eu n)‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq]
            have h1 := Submodule.inner_starProjection_left_eq_right P_subᗮ (e_Q i : Eu n) (P_orth (e_Q i : Eu n))
            have h2 : P_orth (P_orth (e_Q i : Eu n)) = P_orth (e_Q i : Eu n) :=
              Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)
            change inner ℝ (P_orth (e_Q i : Eu n)) (P_orth (e_Q i : Eu n)) =
              inner ℝ (e_Q i : Eu n) (P_orth (P_orth (e_Q i : Eu n))) at h1
            rw [h2] at h1; exact h1.symm
          rw [hself]; positivity
        exact mul_nonneg b₁.nonneg hP_nn
      · rw [hJ₁p_zero_out Q hQK]
    -- Since `∫ J₁_p ∂W_inf = 0` and `0 ≤ J₁_p` a.e., `J₁_p = 0` a.e.!
    have hJ₁p_int0 : ∫ Q, J₁_p Q ∂W_inf = 0 :=
      (hExp₁ W_inf hWinf_m.1).1.unique (hWinf_stat Φ₁ K₁ hΦ₁_sm hΦ₁0 hK₁_comp hK₁_sub hΦ₁_out)
    haveI : IsFiniteMeasure W_inf := ⟨hWinf_m.1.lt_top⟩
    have hJ₁p_ae_zero : ∀ᵐ Q ∂W_inf, J₁_p Q = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hJ₁p_ae_nn
        (hJ₁p_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hJ₁p_int0
    -- Conclude: for `W_inf`-a.e. `Q` with `Q.pt ∈ torusExp n '' B(0, 3)`, `Q_euc = P_sub`!
    have hQ_eq_P_ae : ∀ᵐ Q ∂W_inf, Q.pt ∈ TorusN.torusExp n '' Metric.ball (0 : Eu n) 3 →
        Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap = P_sub := by
      filter_upwards [hJ₁p_ae_zero, ae_iff.mpr hWinf_m.2] with Q hJQ hQrank hQB3
      rcases hQB3 with ⟨z, hz3, hQz⟩
      have hz4 : z ∈ Metric.ball (0 : Eu n) 4 := Metric.ball_subset_ball (by norm_num) hz3
      have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz3
      have hd1 : HasDerivAt (fun s => planeJacobian (TorusN.gFlat n) (fun p => Φ₁ (s, p)) Q) (J₁_p Q) 0 := by
        simpa using (hExp₁ (Measure.dirac Q) (by simp)).1
      have hd2 := hdiv_formula X_perp hXp_cd Φ₁ (fun s p hp => by simp [Φ₁, hp, F_perp, X_perp]) Q z hz4 hQz.symm
      have hJ_eq := hd1.unique hd2
      rw [hJQ] at hJ_eq
      let Q_euc : Submodule ℝ (Eu n) := Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
      let e_Q := stdOrthonormalBasis ℝ Q_euc
      have hzn : ‖z‖ < 3 := by simpa [Metric.mem_ball, dist_zero_right] using hz3
      have hb1 : b₁ z = 1 := b₁.one_of_mem_closedBall (by
        dsimp only [b₁]; rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      have hdb0 : fderiv ℝ b₁ z = 0 := by
        have hb_const : b₁ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : Eu n) (31 / 10) by
            rw [Metric.mem_ball, dist_zero_right]; linarith)] with w hw
          exact b₁.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
        rw [hb_const.fderiv_eq, (hasFDerivAt_const (1 : ℝ) z).fderiv]
      have hsum_zero : ∑ i : Fin (Module.finrank ℝ Q_euc), ‖P_orth (e_Q i : Eu n)‖ ^ 2 = 0 := by
        rw [hJ_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hXp_deriv, hb1, hdb0, one_smul, zero_apply, zero_smul, add_zero]
        rw [← real_inner_self_eq_norm_sq]
        have h1 := Submodule.inner_starProjection_left_eq_right P_subᗮ (e_Q i : Eu n) (P_orth (e_Q i : Eu n))
        have h2 : P_orth (P_orth (e_Q i : Eu n)) = P_orth (e_Q i : Eu n) :=
          Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)
        change inner ℝ (P_orth (e_Q i : Eu n)) (P_orth (e_Q i : Eu n)) =
          inner ℝ (e_Q i : Eu n) (P_orth (P_orth (e_Q i : Eu n))) at h1
        rw [h2] at h1; exact h1
      have hP0_i : ∀ i : Fin (Module.finrank ℝ Q_euc), P_orth (e_Q i : Eu n) = 0 := fun i => by
        have hsq0 : ‖P_orth (e_Q i : Eu n)‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hsum_zero i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hle : Q_euc ≤ P_sub := by
        intro v hv
        have hv_eq : (⟨v, hv⟩ : Q_euc) = ∑ i, e_Q.repr ⟨v, hv⟩ i • e_Q i := (e_Q.sum_repr ⟨v, hv⟩).symm
        have hv_val : v = ∑ i, e_Q.repr ⟨v, hv⟩ i • (e_Q i : Eu n) := by
          simpa using congrArg Subtype.val hv_eq
        rw [hv_val]
        refine Submodule.sum_mem P_sub fun i _ => Submodule.smul_mem P_sub _ ?_
        exact (hP_orth_zero_iff (e_Q i : Eu n)).mp (hP0_i i)
      have hfin_Q : Module.finrank ℝ Q_euc = m := by
        have hlog_inj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt) := by
          intro a b hab
          have hQopen : Q.pt ∈ TorusN.torusOpen n := hQz ▸ TorusN.torusExp_mem_torusOpen hz6
          have ha := TorusN.mfderiv_torusExp_comp_torusLog hQopen a
          have hb := TorusN.mfderiv_torusExp_comp_torusLog hQopen b
          change (a : Eu n) = (b : Eu n); rw [← ha, ← hb, hab]
        have hrg : Q_euc = LinearMap.range ((mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap.domRestrict Q.dir) := by
          ext w; simp only [Q_euc, Submodule.mem_map, LinearMap.mem_range, LinearMap.domRestrict_apply]
          exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩, fun ⟨⟨a, ha⟩, h⟩ => ⟨a, ha, h⟩⟩
        have h1 : Module.finrank ℝ Q_euc = Module.finrank ℝ Q.dir := by
          rw [hrg]
          exact LinearMap.finrank_range_of_inj
            (f := (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap.domRestrict Q.dir)
            (fun a b hab => Subtype.ext (hlog_inj (by simpa using hab)))
        rw [h1]; exact hQrank
      have hfin_P : Module.finrank ℝ P_sub = m := by
        have h1 := LinearMap.finrank_range_of_inj (f := e_P.toLinearMap) e_P.injective
        simpa [P_sub] using h1
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_Q, hfin_P])
    -- **Variation 2 (`X_trans`):** shift the flat weight measure from `B(0, 1/5)` to `B(e₁, 1/5) ⊆ A_T`!
    let e₁_m : Eu m := EuclideanSpace.single ⟨0, hm1⟩ (1 : ℝ)
    let e₁ : Eu n := e_P e₁_m
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [e_P.norm_map]; simp [e₁_m, PiLp.norm_single]
    -- Step 2a: For EVERY smooth `η : Eu n → ℝ` compactly supported in `B(0, 3)`,
    -- `∫ p in torusExp n '' B(0, 3), fderiv ℝ η (torusLog n p) e₁ ∂(varifoldWeight W_inf) = 0`!
    have hdiv_trans : ∀ (η : Eu n → ℝ) (K_η : Set (Eu n)),
        ContDiff ℝ ∞ η → IsCompact K_η → K_η ⊆ Metric.ball (0 : Eu n) 3 →
        (∀ z, z ∉ K_η → η z = 0) →
        ∫ p in TorusN.torusExp n '' Metric.ball (0 : Eu n) 3,
          fderiv ℝ η (TorusN.torusLog n p) e₁ ∂(varifoldWeight W_inf) = 0 := by
      intro η K_η hη_cd hKη_comp hKη_sub hη_out
      let X_tr : Eu n → Eu n := fun z => η z • e₁
      have hXtr_cd : ContDiff ℝ ∞ X_tr := hη_cd.smul contDiff_const
      let K₂ : Set TMan := TorusN.torusExp n '' K_η
      have hK₂_comp : IsCompact K₂ := hKη_comp.image (TorusN.contMDiff_torusExp n).continuous
      have hK₂_sub : K₂ ⊆ U_T := image_mono (hKη_sub.trans (Metric.ball_subset_ball (by norm_num)))
      let Φ₂ : ℝ × TMan → TMan := fun sp =>
        if sp.2 ∈ TorusN.torusOpen n then
          TorusN.torusExp n (TorusN.torusLog n sp.2 + sp.1 • X_tr (TorusN.torusLog n sp.2))
        else sp.2
      have hΦ₂0 : ∀ p, Φ₂ (0, p) = p := fun p => by
        dsimp only [Φ₂]; split_ifs with hp; simp [TorusN.torusExp_torusLog hp]; rfl
      have hΦ₂_out : ∀ s p, p ∉ K₂ → Φ₂ (s, p) = p := fun s p hp => by
        dsimp only [Φ₂]; split_ifs with hpO
        · have hnot : TorusN.torusLog n p ∉ K_η := fun h => hp ⟨TorusN.torusLog n p, h, TorusN.torusExp_torusLog hpO⟩
          simp [X_tr, hη_out _ hnot, TorusN.torusExp_torusLog hpO]
        · rfl
      have hΦ₂_sm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ₂ := by
        intro ⟨s₀, p₀⟩
        by_cases hp₀ : p₀ ∈ TorusN.torusOpen n
        · have hlog : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
              (fun sp : ℝ × TMan => TorusN.torusLog n sp.2) (s₀, p₀) := by
            change ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ (TorusN.torusLog n ∘ Prod.snd) (s₀, p₀)
            exact ((TorusN.contMDiffOn_torusLog n).contMDiffAt ((TorusN.isOpen_torusOpen n).mem_nhds hp₀)).comp
              (s₀, p₀) contMDiffAt_snd
          have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
              (fun sp : ℝ × TMan => TorusN.torusExp n
                (TorusN.torusLog n sp.2 + sp.1 • X_tr (TorusN.torusLog n sp.2))) (s₀, p₀) :=
            (TorusN.contMDiff_torusExp n).contMDiffAt.comp (s₀, p₀)
              (hlog.add (contMDiffAt_fst.smul (hXtr_cd.contMDiff.contMDiffAt.comp (s₀, p₀) hlog)))
          refine h2.congr_of_eventuallyEq ?_
          filter_upwards [continuousAt_snd ((TorusN.isOpen_torusOpen n).mem_nhds hp₀)] with sp hsp
          dsimp only [Φ₂]; rw [if_pos (show sp.2 ∈ TorusN.torusOpen n from hsp)]
        · have hnotK : p₀ ∉ K₂ := fun ⟨z, hz, hze⟩ => hp₀ (hze ▸ TorusN.torusExp_mem_torusOpen
            (Metric.ball_subset_ball (by norm_num) (hKη_sub hz)))
          refine contMDiffAt_snd.congr_of_eventuallyEq ?_
          filter_upwards [continuousAt_snd (hK₂_comp.isClosed.isOpen_compl.mem_nhds hnotK)] with sp hsp
          exact hΦ₂_out sp.1 sp.2 hsp
      obtain ⟨_, _, J₁_t, _, _, _, _, _, hExp₂⟩ :=
        planeJacobian_C2_expansion (TorusN.gFlat n) (TorusN.gFlat_mem_Met n) Φ₂ hΦ₂_sm hΦ₂0
      have hJ₁t_int0 : ∫ Q, J₁_t Q ∂W_inf = 0 :=
        (hExp₂ W_inf hWinf_m.1).1.unique (hWinf_stat Φ₂ K₂ hΦ₂_sm hΦ₂0 hK₂_comp hK₂_sub hΦ₂_out)
      have hB3_open : IsOpen (TorusN.torusExp n '' Metric.ball (0 : Eu n) 3) :=
        TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
      -- Show `J₁_t Q = (Plane.pt ⁻¹' torusExp n '' B(0, 3)).indicator (fun Q => fderiv ℝ η (torusLog n Q.pt) e₁) Q` a.e.!
      have hJ₁t_ae : J₁_t =ᵐ[W_inf] (Plane.pt ⁻¹' (TorusN.torusExp n '' Metric.ball (0 : Eu n) 3)).indicator
          (fun Q => fderiv ℝ η (TorusN.torusLog n Q.pt) e₁) := by
        filter_upwards [hQ_eq_P_ae] with Q hQP
        by_cases hQB3 : Q.pt ∈ TorusN.torusExp n '' Metric.ball (0 : Eu n) 3
        · rw [Set.indicator_of_mem (show Q ∈ Plane.pt ⁻¹' (TorusN.torusExp n '' Metric.ball (0 : Eu n) 3) from hQB3)]
          rcases hQB3 with ⟨z, hz3, hQz⟩
          have hz4 : z ∈ Metric.ball (0 : Eu n) 4 := Metric.ball_subset_ball (by norm_num) hz3
          have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz3
          have hd1 : HasDerivAt (fun s => planeJacobian (TorusN.gFlat n) (fun p => Φ₂ (s, p)) Q) (J₁_t Q) 0 := by
            simpa using (hExp₂ (Measure.dirac Q) (by simp)).1
          have hd2 := hdiv_formula X_tr hXtr_cd Φ₂ (fun s p hp => by simp [Φ₂, hp]) Q z hz4 hQz.symm
          have hlogz : TorusN.torusLog n Q.pt = z := by rw [← hQz, TorusN.torusLog_torusExp hz6]
          rw [hd1.unique hd2, hlogz]
          let Q_euc : Submodule ℝ (Eu n) := Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap
          have hQ_P : Q_euc = P_sub := hQP ⟨z, hz3, hQz⟩
          let e_Q := stdOrthonormalBasis ℝ Q_euc
          have hXtr_fd : ∀ u : Eu n, fderiv ℝ X_tr z u = (fderiv ℝ η z u) • e₁ := fun u => by
            have h1 : HasFDerivAt X_tr ((fderiv ℝ η z).smulRight e₁) z :=
              (hη_cd.differentiable (by simp) z).hasFDerivAt.smul_const e₁
            rw [h1.fderiv]; rfl
          simp_rw [hXtr_fd, inner_smul_right]
          -- Since `e₁ ∈ P_sub = Q_euc`, `e₁ = ∑ i, ⟨e_Q i, e₁⟩ • e_Q i`, so `∑ i, fderiv η z (e_Q i) * ⟨e_Q i, e₁⟩ = fderiv η z e₁`!
          have he₁_mem : e₁ ∈ Q_euc := by rw [hQ_P]; exact ⟨e₁_m, rfl⟩
          have hdecomp : e₁ = ∑ i : Fin (Module.finrank ℝ Q_euc),
              inner ℝ (e_Q i : Eu n) e₁ • (e_Q i : Eu n) := by
            have h1 := (e_Q.sum_repr ⟨e₁, he₁_mem⟩).symm
            have h2 : e₁ = ∑ i : Fin (Module.finrank ℝ Q_euc),
                (e_Q.repr ⟨e₁, he₁_mem⟩ i) • (e_Q i : Eu n) := by
              simpa only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] using congrArg Subtype.val h1
            conv_lhs => rw [h2]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [OrthonormalBasis.repr_apply_apply]
            rfl
          conv_rhs => rw [hdecomp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        · rw [Set.indicator_of_notMem (show Q ∉ Plane.pt ⁻¹' (TorusN.torusExp n '' Metric.ball (0 : Eu n) 3) from hQB3)]
          have hnotK2 : Q.pt ∉ K₂ := fun ⟨z, hz, hze⟩ => hQB3 ⟨z, hKη_sub hz, hze⟩
          -- Outside `K₂`, `Φ₂ (s, p) = p` on a neighborhood of `Q.pt`, so `J₁_t Q = 0`!
          have h1 : ∀ s : ℝ, planeJacobian (TorusN.gFlat n) (fun p => Φ₂ (s, p)) Q = 1 := fun s => by
            have hev : (fun p => Φ₂ (s, p)) =ᶠ[𝓝 Q.pt] id := by
              filter_upwards [hK₂_comp.isClosed.isOpen_compl.mem_nhds hnotK2] with p hp; exact hΦ₂_out s p hp
            have hpt : Φ₂ (s, Q.pt) = Q.pt := hΦ₂_out s Q.pt hnotK2
            have hd_f : MDifferentiableAt (𝓡 n) (𝓡 n) (fun p => Φ₂ (s, p)) Q.pt :=
              (hΦ₂_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) Q.pt
            have hwr : writtenInExtChartAt (𝓡 n) (𝓡 n) Q.pt (fun p => Φ₂ (s, p)) =ᶠ[𝓝 (extChartAt (𝓡 n) Q.pt Q.pt)] id := by
              let c := extChartAt (𝓡 n) Q.pt
              have hcont : ContinuousAt c.symm (c Q.pt) :=
                (continuousOn_extChartAt_symm Q.pt).continuousAt (extChartAt_target_mem_nhds Q.pt)
              have hmap : c.symm (c Q.pt) = Q.pt := c.left_inv (mem_extChartAt_source Q.pt)
              filter_upwards [hcont.tendsto.eventually (by rw [hmap]; exact hev),
                extChartAt_target_mem_nhds Q.pt] with z hz hzt
              simp only [writtenInExtChartAt, Function.comp_apply, c, hz, hpt]
              exact (extChartAt (𝓡 n) Q.pt).right_inv hzt
            have h1_d : ∀ u : TangentSpace (𝓡 n) Q.pt,
                (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ₂ (s, p)) Q.pt u : Eu n) = (u : Eu n) := fun u => by
              rw [mfderiv, ite_eq_left hd_f, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hwr.fderiv_eq, fderiv_id]; rfl
            have haux : ∀ (y : TMan) (hy : y = Q.pt) (L : TangentSpace (𝓡 n) Q.pt →L[ℝ] TangentSpace (𝓡 n) y),
                (∀ u, (L u : Eu n) = (u : Eu n)) →
                (gram (TorusN.gFlat n) y fun i => L (Module.finBasis ℝ Q.dir i).1) =
                  gram (TorusN.gFlat n) Q.pt fun i => (Module.finBasis ℝ Q.dir i).1 := by
              rintro _ rfl L hL; ext a b; simp only [gram, Matrix.of_apply]
              have ha : L (Module.finBasis ℝ Q.dir a).1 = (Module.finBasis ℝ Q.dir a).1 := hL _
              have hb : L (Module.finBasis ℝ Q.dir b).1 = (Module.finBasis ℝ Q.dir b).1 := hL _
              rw [ha, hb]
            unfold planeJacobian; rw [haux _ hpt _ h1_d]
            have hpos : 0 < (gram (TorusN.gFlat n) Q.pt fun i => (Module.finBasis ℝ Q.dir i).1).det :=
              det_gram_pos (TorusN.gFlat_mem_Met n) Q.pt
                ((Module.finBasis ℝ Q.dir).linearIndependent.map' Q.dir.subtype (Submodule.ker_subtype Q.dir))
            rw [div_self hpos.ne', Real.sqrt_one]
          have hd := (hExp₂ (Measure.dirac Q) (by simp)).1
          simp_rw [integral_dirac] at hd
          exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (h1 s).symm)).unique (hasDerivAt_const 0 1)
      rw [← hJ₁t_int0, integral_congr_ae hJ₁t_ae,
        integral_indicator (hB3_open.preimage continuous_plane_pt).measurableSet]
      rw [varifoldWeight, Measure.restrict_map continuous_plane_pt.measurable hB3_open.measurableSet]
      have hfd_ae : AEStronglyMeasurable (fun p => fderiv ℝ η (TorusN.torusLog n p) e₁)
          ((W_inf.restrict (Plane.pt ⁻¹' (TorusN.torusExp n '' Metric.ball (0 : Eu n) 3))).map Plane.pt) := by
        rw [← Measure.restrict_map continuous_plane_pt.measurable hB3_open.measurableSet]
        have hsub : TorusN.torusExp n '' Metric.ball (0 : Eu n) 3 ⊆ TorusN.torusOpen n := by
          rintro _ ⟨z, hz, rfl⟩
          exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
        exact (((ContinuousLinearMap.apply ℝ ℝ e₁).continuous.comp (hη_cd.continuous_fderiv (by simp))).comp_continuousOn
          ((TorusN.contMDiffOn_torusLog n).continuousOn.mono hsub)).aestronglyMeasurable hB3_open.measurableSet
      exact integral_map continuous_plane_pt.measurable.aemeasurable hfd_ae
    -- Step 2b: Conclude `(varifoldWeight W_inf).restrict B_shift = μ_flat.restrict B_shift`
    -- where `B_shift := torusExp n '' Metric.ball e₁ (1 / 5) ⊆ A_T`!
    let B_shift : Set TMan := TorusN.torusExp n '' Metric.ball e₁ (1 / 5)
    have hBshift_sub_A : B_shift ⊆ A_T := image_mono fun z hz => by
      have h1 : ‖z - e₁‖ < 1 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hlo : ‖e₁‖ - ‖z‖ ≤ ‖z - e₁‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le e₁ z
      have hhi : ‖z‖ - ‖e₁‖ ≤ ‖z - e₁‖ := norm_sub_norm_le z e₁
      exact ⟨by linarith [he₁_norm], by linarith [he₁_norm]⟩
    have hBshift_open : IsOpen B_shift :=
      TorusN.isOpen_torusExp_image Metric.isOpen_ball fun z hz => by
        have h1 : ‖z - e₁‖ < 1 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hhi : ‖z‖ - ‖e₁‖ ≤ ‖z - e₁‖ := norm_sub_norm_le z e₁
        rw [Metric.mem_ball, dist_zero_right]; linarith [he₁_norm]
    have hBshift_flat : (varifoldWeight W_inf).restrict B_shift = μ_flat.restrict B_shift := by
      refine measure_restrict_eq_of_forall_contMDiff_integral_eq hWinf_wfin hμ_flat_fin hBshift_open ?_
      intro f hf_sm hf_out ⟨K_f, hKf_comp, hKf_sub, hf_Kout⟩
      have hBT : B_shift ⊆ TorusN.torusOpen n := by
        rintro _ ⟨z, hz, rfl⟩
        exact TorusN.torusExp_mem_torusOpen (by
          have h1 : ‖z - e₁‖ < 1 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have hhi : ‖z‖ - ‖e₁‖ ≤ ‖z - e₁‖ := norm_sub_norm_le z e₁
          rw [Metric.mem_ball, dist_zero_right]; linarith [he₁_norm])
      let K_e : Set (Eu n) := TorusN.torusLog n '' K_f
      have hKe_comp : IsCompact K_e :=
        hKf_comp.image_of_continuousOn ((TorusN.contMDiffOn_torusLog n).continuousOn.mono (hKf_sub.trans hBT))
      have hKe_sub : K_e ⊆ Metric.ball e₁ (1 / 5) := by
        rintro _ ⟨p, hp, rfl⟩; rcases hKf_sub hp with ⟨z, hz, rfl⟩
        have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := by
          have h1 : ‖z - e₁‖ < 1 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          rw [Metric.mem_ball, dist_zero_right]; linarith [norm_sub_norm_le z e₁, he₁_norm]
        rwa [TorusN.torusLog_torusExp hz6]
      let f_euc : Eu n → ℝ := fun z => if z ∈ Metric.ball (0 : Eu n) 6 then f (TorusN.torusExp n z) else 0
      have hf_euc_out : ∀ z, z ∉ K_e → f_euc z = 0 := fun z hz => by
        dsimp only [f_euc]; split_ifs with hz6
        · exact hf_Kout _ fun hK => hz ⟨_, hK, TorusN.torusLog_torusExp hz6⟩
        · rfl
      have hf_euc_cd : ContDiff ℝ ∞ f_euc := by
        rw [contDiff_iff_contDiffAt]; intro z₀
        by_cases hz₀ : z₀ ∈ Metric.ball (0 : Eu n) 5
        · have h1 : ContDiffAt ℝ ∞ (f ∘ TorusN.torusExp n) z₀ :=
            contMDiffAt_iff_contDiffAt.mp (hf_sm.comp (TorusN.contMDiff_torusExp n)).contMDiffAt
          refine h1.congr_of_eventuallyEq ?_
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num : (5 : ℝ) ≤ 6) hz₀)] with z hz
          simp only [Function.comp_apply, f_euc, hz, ↓reduceIte]
        · have hnot : z₀ ∉ K_e := fun h => by
            have h1 : ‖z₀ - e₁‖ < 1 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hKe_sub h
            exact hz₀ (by rw [Metric.mem_ball, dist_zero_right]; linarith [norm_sub_norm_le z₀ e₁, he₁_norm])
          refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [hKe_comp.isClosed.isOpen_compl.mem_nhds hnot] with z hz
          exact hf_euc_out z hz
      -- Define `h(t) := ∫ p in torusExp n '' B(0, 3), f_euc (torusLog n p + (1 - t) • e₁) ∂(varifoldWeight W_inf)` for `t ∈ [0, 1]`!
      -- At `t = 1`: `h(1) = ∫ p, f p ∂(varifoldWeight W_inf)`.
      -- At `t = 0`: `f_euc (z + e₁)` is supported in `B(0, 1/5) ⊆ O_in` where `varifoldWeight W_inf = μ_flat`!
      let B₃ : Set TMan := TorusN.torusExp n '' Metric.ball (0 : Eu n) 3
      have hB₃_open : IsOpen B₃ :=
        TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
      have hB₃_sub_open : B₃ ⊆ TorusN.torusOpen n := by
        rintro _ ⟨z, hz, rfl⟩
        exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
      let h : ℝ → ℝ := fun t =>
        ∫ p in B₃, f_euc (TorusN.torusLog n p + (1 - t) • e₁) ∂(varifoldWeight W_inf)
      have hh_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h 0 t := by
        intro t ht
        let η_t : Eu n → ℝ := fun z => f_euc (z + (1 - t) • e₁)
        have hηt_cd : ContDiff ℝ ∞ η_t :=
          hf_euc_cd.comp (contDiff_id.add contDiff_const)
        let K_ηt : Set (Eu n) := (fun z : Eu n => z - (1 - t) • e₁) '' K_e
        have hKηt_comp : IsCompact K_ηt := hKe_comp.image (continuous_id.sub continuous_const)
        have hKηt_sub : K_ηt ⊆ Metric.ball (0 : Eu n) 3 := by
          rintro _ ⟨z, hz, rfl⟩
          have h1 : ‖z - e₁‖ < 1 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hKe_sub hz
          rw [Metric.mem_ball, dist_zero_right]
          dsimp only
          have hsp : z - (1 - t) • e₁ = (z - e₁) + t • e₁ := by rw [sub_smul, one_smul]; abel
          rw [hsp]
          calc ‖(z - e₁) + t • e₁‖ ≤ ‖z - e₁‖ + ‖t • e₁‖ := norm_add_le _ _
            _ = ‖z - e₁‖ + |t| * ‖e₁‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ 1 / 5 + 1 * 1 := by rw [he₁_norm, abs_of_nonneg ht.1]; linarith [ht.2]
            _ < 3 := by norm_num
        have hηt_out : ∀ z, z ∉ K_ηt → η_t z = 0 := fun z hz =>
          hf_euc_out (z + (1 - t) • e₁) fun hmem => hz ⟨z + (1 - t) • e₁, hmem, by abel⟩
        have hzero := hdiv_trans η_t K_ηt hηt_cd hKηt_comp hKηt_sub hηt_out
        -- Differentiate `h` under the integral sign using boundedness of `‖fderiv ℝ f_euc‖` on compact `K_e`!
        obtain ⟨C_d, hCd⟩ := hKe_comp.exists_bound_of_continuousOn
          (hf_euc_cd.continuous_fderiv (by simp)).continuousOn
        have hCd_all : ∀ z : Eu n, ‖fderiv ℝ f_euc z‖ ≤ max C_d 0 := fun z => by
          by_cases hz : z ∈ K_e
          · exact (hCd z hz).trans (le_max_left _ _)
          · have h0 : fderiv ℝ f_euc z = 0 := by
              have hev : f_euc =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
                filter_upwards [hKe_comp.isClosed.isOpen_compl.mem_nhds hz] with w hw; exact hf_euc_out w hw
              rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv]
            rw [h0, norm_zero]; exact le_max_right _ _
        let μB := (varifoldWeight W_inf).restrict B₃
        haveI : IsFiniteMeasure μB :=
          ⟨lt_of_le_of_lt (Measure.restrict_apply_le _ _) hWinf_wfin.lt_top⟩
        have hdiff_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μB)
          (F := fun s p => f_euc (TorusN.torusLog n p + (1 - s) • e₁))
          (F' := fun s p => -(fderiv ℝ f_euc (TorusN.torusLog n p + (1 - s) • e₁) e₁))
          (bound := fun _ => max C_d 0) (s := Metric.ball t 1) (Metric.ball_mem_nhds t one_pos)
          (Eventually.of_forall fun s => by
            have hcont : ContinuousOn (fun p => f_euc (TorusN.torusLog n p + (1 - s) • e₁)) B₃ :=
              (hf_euc_cd.continuous.comp (continuous_id.add continuous_const)).comp_continuousOn
                ((TorusN.contMDiffOn_torusLog n).continuousOn.mono hB₃_sub_open)
            exact hcont.aestronglyMeasurable hB₃_open.measurableSet)
          (by
            have hcont : ContinuousOn (fun p => f_euc (TorusN.torusLog n p + (1 - t) • e₁)) B₃ :=
              (hf_euc_cd.continuous.comp (continuous_id.add continuous_const)).comp_continuousOn
                ((TorusN.contMDiffOn_torusLog n).continuousOn.mono hB₃_sub_open)
            obtain ⟨C₀, hC₀⟩ := hKe_comp.exists_bound_of_continuousOn hf_euc_cd.continuous.continuousOn
            refine Integrable.mono' (integrable_const (μ := μB) (max C₀ 0))
              (hcont.aestronglyMeasurable hB₃_open.measurableSet) (Eventually.of_forall fun p => ?_)
            by_cases hm : TorusN.torusLog n p + (1 - t) • e₁ ∈ K_e
            · exact (hC₀ _ hm).trans (le_max_left _ _)
            · rw [hf_euc_out _ hm, norm_zero]; exact le_max_right _ _)
          (by
            have hcont : ContinuousOn (fun p => -(fderiv ℝ f_euc (TorusN.torusLog n p + (1 - t) • e₁) e₁)) B₃ :=
              (((ContinuousLinearMap.apply ℝ ℝ e₁).continuous.comp
                (hf_euc_cd.continuous_fderiv (by simp))).comp (continuous_id.add continuous_const)).neg.comp_continuousOn
                ((TorusN.contMDiffOn_torusLog n).continuousOn.mono hB₃_sub_open)
            exact hcont.aestronglyMeasurable hB₃_open.measurableSet)
          (Eventually.of_forall fun p s _ => by
            rw [norm_neg]
            calc ‖fderiv ℝ f_euc (TorusN.torusLog n p + (1 - s) • e₁) e₁‖
                ≤ ‖fderiv ℝ f_euc (TorusN.torusLog n p + (1 - s) • e₁)‖ * ‖e₁‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ max C_d 0 * 1 := by rw [he₁_norm]; exact mul_le_mul_of_nonneg_right (hCd_all _) zero_le_one
              _ = max C_d 0 := mul_one _)
          (integrable_const (μ := μB) (max C_d 0))
          (Eventually.of_forall fun p s _ => by
            have hlin : HasDerivAt (fun r : ℝ => TorusN.torusLog n p + (1 - r) • e₁) (-e₁) s := by
              have h1 : HasDerivAt (fun r : ℝ => 1 - r) (-1 : ℝ) s := by
                simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
              have h2 := h1.smul_const e₁
              simpa using h2.const_add (TorusN.torusLog n p)
            have hcomp := (hf_euc_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hlin
            exact (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp [map_neg]))
        have hderiv_eq : ∫ p, -(fderiv ℝ f_euc (TorusN.torusLog n p + (1 - t) • e₁) e₁) ∂μB = 0 := by
          rw [integral_neg]
          have hfd_η : ∀ z : Eu n, fderiv ℝ η_t z e₁ = fderiv ℝ f_euc (z + (1 - t) • e₁) e₁ := fun z => by
            have h1 : HasFDerivAt η_t ((fderiv ℝ f_euc (z + (1 - t) • e₁)).comp (ContinuousLinearMap.id ℝ (Eu n))) z :=
              (hf_euc_cd.differentiable (by simp) _).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const _)
            rw [h1.fderiv]; rfl
          simp_rw [← hfd_η]
          rw [show ∫ p, fderiv ℝ η_t (TorusN.torusLog n p) e₁ ∂μB = 0 from hzero, neg_zero]
        rw [hderiv_eq] at hdiff_int
        exact hdiff_int.2
      -- Hence `h 1 = h 0` by Mean Value Theorem (`is_const_of_deriv_eq_zero`)!
      have hh_eq : h 1 = h 0 := by
        obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ => (0 : ℝ)) (by norm_num : (0 : ℝ) < 1)
          (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht => hh_deriv t (Ioo_subset_Icc_self ht))
        linarith
      -- Evaluate `h 1 = ∫ p, f p ∂(varifoldWeight W_inf)` and `h 0 = ∫ p, f p ∂μ_flat`!
      have hh1 : h 1 = ∫ p, f p ∂(varifoldWeight W_inf) := by
        dsimp only [h]
        simp only [sub_self, zero_smul, add_zero]
        rw [← integral_indicator hB₃_open.measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        by_cases hp : p ∈ B₃
        · rw [Set.indicator_of_mem hp]
          rcases hp with ⟨z, hz3, rfl⟩
          have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz3
          simp only [f_euc, TorusN.torusLog_torusExp hz6, hz6, ↓reduceIte]
        · rw [Set.indicator_of_notMem hp]
          exact (hf_Kout p fun hK => hp (by
            rcases hKf_sub hK with ⟨z, hz, rfl⟩
            have h1 : ‖z - e₁‖ < 1 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            exact ⟨z, by rw [Metric.mem_ball, dist_zero_right]; linarith [norm_sub_norm_le z e₁, he₁_norm], rfl⟩)).symm
      have hh0 : h 0 = ∫ p, f p ∂μ_flat := by
        dsimp only [h]
        simp only [sub_zero, one_smul]
        have hOin_open : IsOpen (TorusN.torusExp n '' O_in) :=
          TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
        have hOin_sub_B3 : TorusN.torusExp n '' O_in ⊆ B₃ := image_mono (Metric.ball_subset_ball (by norm_num))
        have hind_Oin : B₃.indicator (fun p => f_euc (TorusN.torusLog n p + e₁)) =
            (TorusN.torusExp n '' O_in).indicator (fun p => f_euc (TorusN.torusLog n p + e₁)) := by
          funext p
          by_cases hp : p ∈ TorusN.torusExp n '' O_in
          · rw [Set.indicator_of_mem (hOin_sub_B3 hp), Set.indicator_of_mem hp]
          · rw [Set.indicator_of_notMem hp]
            by_cases hp3 : p ∈ B₃
            · rw [Set.indicator_of_mem hp3]
              rcases hp3 with ⟨z, hz3, rfl⟩
              have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz3
              rw [TorusN.torusLog_torusExp hz6]
              refine hf_euc_out (z + e₁) fun hKe => hp ⟨z, ?_, rfl⟩
              have h1 : ‖(z + e₁) - e₁‖ < 1 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hKe_sub hKe
              rw [add_sub_cancel_right] at h1
              dsimp only [O_in]; rw [Metric.mem_ball, dist_zero_right]; linarith
            · rw [Set.indicator_of_notMem hp3]
        rw [← integral_indicator hB₃_open.measurableSet, hind_Oin,
          integral_indicator hOin_open.measurableSet, hOin_flat,
          ← integral_indicator hOin_open.measurableSet]
        unfold μ_flat
        rw [integral_smul_measure, ENNReal.toReal_ofReal hθ_pos.le, smul_eq_mul,
          integral_smul_measure, ENNReal.toReal_ofReal hθ_pos.le, smul_eq_mul]
        congr 1
        have hmeas_m := ((TorusN.contMDiff_torusExp n).continuous.comp e_P.continuous).measurable
        rw [integral_map hmeas_m.aemeasurable (by
            have hsub : TorusN.torusExp n '' O_in ⊆ TorusN.torusOpen n := by
              rintro _ ⟨z, hz, rfl⟩
              exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
            have hcont : ContinuousOn (fun p => f_euc (TorusN.torusLog n p + e₁)) (TorusN.torusExp n '' O_in) :=
              (hf_euc_cd.continuous.comp (continuous_id.add continuous_const)).comp_continuousOn
                ((TorusN.contMDiffOn_torusLog n).continuousOn.mono hsub)
            exact (aestronglyMeasurable_indicator_iff hOin_open.measurableSet).mpr
              (hcont.aestronglyMeasurable hOin_open.measurableSet)),
          integral_map hmeas_m.aemeasurable hf_sm.continuous.aestronglyMeasurable]
        -- Both sides are integrals over `Eu m` differing by translation `u ↦ u + e₁_m`!
        rw [← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_indicator Metric.isOpen_ball.measurableSet]
        have hL_eq : (Metric.ball (0 : Eu m) 5).indicator
            (fun u => (TorusN.torusExp n '' O_in).indicator (fun p => f_euc (TorusN.torusLog n p + e₁)) (TorusN.torusExp n (e_P u))) =
            fun u => f_euc (e_P (u + e₁_m)) := by
          funext u
          by_cases hu : u ∈ Metric.ball (0 : Eu m) (1 / 3)
          · have hu5 : u ∈ Metric.ball (0 : Eu m) 5 := Metric.ball_subset_ball (by norm_num) hu
            have heu_in : e_P u ∈ O_in := by
              dsimp only [O_in]; rw [Metric.mem_ball, dist_zero_right, e_P.norm_map]; simpa [Metric.mem_ball, dist_zero_right] using hu
            have heu6 : e_P u ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) heu_in
            rw [Set.indicator_of_mem hu5,
              Set.indicator_of_mem (show TorusN.torusExp n (e_P u) ∈ TorusN.torusExp n '' O_in from ⟨e_P u, heu_in, rfl⟩),
              TorusN.torusLog_torusExp heu6, map_add]
          · have hnot : e_P (u + e₁_m) ∉ K_e := fun hKe => hu (by
              have h1 : ‖e_P (u + e₁_m) - e₁‖ < 1 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hKe_sub hKe
              rw [map_add, add_sub_cancel_right, e_P.norm_map] at h1
              rw [Metric.mem_ball, dist_zero_right]; linarith)
            rw [hf_euc_out _ hnot]
            by_cases hu5 : u ∈ Metric.ball (0 : Eu m) 5
            · rw [Set.indicator_of_mem hu5]
              have hnot_Oin : TorusN.torusExp n (e_P u) ∉ TorusN.torusExp n '' O_in := by
                rintro ⟨z, hz, hze⟩
                have heu6 : e_P u ∈ Metric.ball (0 : Eu n) 6 := by
                  rw [Metric.mem_ball, dist_zero_right, e_P.norm_map]
                  have h5 : ‖u‖ < 5 := by simpa [Metric.mem_ball, dist_zero_right] using hu5
                  linarith
                have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz
                have hEq : z = e_P u := by
                  have := congrArg (TorusN.torusLog n) hze
                  rwa [TorusN.torusLog_torusExp hz6, TorusN.torusLog_torusExp heu6] at this
                dsimp only [O_in] at hz
                rw [hEq, Metric.mem_ball, dist_zero_right, e_P.norm_map] at hz
                exact hu (by simpa [Metric.mem_ball, dist_zero_right] using hz)
              rw [Set.indicator_of_notMem hnot_Oin]
            · rw [Set.indicator_of_notMem hu5]
        have hR_eq : (Metric.ball (0 : Eu m) 5).indicator (fun u => f (TorusN.torusExp n (e_P u))) =
            fun u => f_euc (e_P u) := by
          funext u
          by_cases hu5 : u ∈ Metric.ball (0 : Eu m) 5
          · rw [Set.indicator_of_mem hu5]
            have heu6 : e_P u ∈ Metric.ball (0 : Eu n) 6 := by
              rw [Metric.mem_ball, dist_zero_right, e_P.norm_map]
              have h5 : ‖u‖ < 5 := by simpa [Metric.mem_ball, dist_zero_right] using hu5
              linarith
            simp only [f_euc, heu6, ↓reduceIte]
          · rw [Set.indicator_of_notMem hu5]
            have hnot : e_P u ∉ K_e := fun hKe => hu5 (by
              have h1 : ‖e_P u - e₁‖ < 1 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hKe_sub hKe
              have h2 : ‖e_P u‖ < 5 := by linarith [norm_sub_norm_le (e_P u) e₁, he₁_norm]
              rw [e_P.norm_map] at h2; simpa [Metric.mem_ball, dist_zero_right] using h2)
            exact (hf_euc_out _ hnot).symm
        simp only [Function.comp_apply]
        rw [hL_eq, hR_eq]
        exact MeasureTheory.integral_add_right_eq_self (fun u : Eu m => f_euc (e_P u)) e₁_m
      rw [← hh1, hh_eq, hh0]
    -- **Step 2c: Integer multiplicity `θ x ∈ ℕ_{≥ 1}` on `B_shift ⊆ A_T`!**
    have hWinf_int_B : IsIntegralVarifold m (TorusN.gFlat n) (W_inf.restrict (Plane.pt ⁻¹' B_shift)) := by
      have h1 := isIntegralVarifold_restrict_isOpen (TorusN.gFlat n) hWinf_int hBshift_open
      rwa [Measure.restrict_restrict (hBshift_open.preimage continuous_plane_pt).measurableSet,
        inter_eq_left.mpr (preimage_mono hBshift_sub_A)] at h1
    rcases hWinf_int_B with ⟨_, F_p, K_p, hFp_prop, hWinf_B_eq⟩
    let π_P : Eu n →L[ℝ] Eu m := e_P.toContinuousLinearMap.adjoint
    have hπP_eP : ∀ u : Eu m, π_P (e_P u) = u := fun u => by
      apply ext_inner_right ℝ; intro v
      change inner ℝ (e_P.toContinuousLinearMap.adjoint (e_P u)) v = inner ℝ u v
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact e_P.inner_map_map u v
    have heP_πP : ∀ z ∈ P_sub, e_P (π_P z) = z := by
      rintro _ ⟨u, rfl⟩; change e_P (π_P (e_P u)) = e_P u; rw [hπP_eP]
    let U_m : Set (Eu m) := Metric.ball e₁_m (1 / 5)
    have hUm_sub5 : U_m ⊆ Metric.ball (0 : Eu m) 5 := fun u hu => by
      have h1 : ‖u - e₁_m‖ < 1 / 5 := by simpa [U_m, Metric.mem_ball, dist_eq_norm] using hu
      have he1m : ‖e₁_m‖ = 1 := by simp [e₁_m, PiLp.norm_single]
      rw [Metric.mem_ball, dist_zero_right]; linarith [norm_sub_norm_le u e₁_m]
    have hUm_pos : 0 < volume U_m := Metric.measure_ball_pos volume e₁_m (by norm_num)
    -- Define `B_P := B_shift ∩ {p | P_orth (torusLog n p) = 0}` (measurable, and carries full mass of `W_inf ⌞ B_shift`!)
    have hB_open_t : B_shift ⊆ TorusN.torusOpen n := by
      rintro _ ⟨z, hz, rfl⟩
      exact TorusN.torusExp_mem_torusOpen (by
        have h1 : ‖z - e₁‖ < 1 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        rw [Metric.mem_ball, dist_zero_right]; linarith [norm_sub_norm_le z e₁, he₁_norm])
    have hB_sub_B3 : B_shift ⊆ TorusN.torusExp n '' Metric.ball (0 : Eu n) 3 := image_mono fun z hz => by
      have h1 : ‖z - e₁‖ < 1 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      rw [Metric.mem_ball, dist_zero_right]; linarith [norm_sub_norm_le z e₁, he₁_norm]
    let B_P : Set TMan := B_shift ∩ {p | P_orth (TorusN.torusLog n p) = 0}
    have hBP_meas : MeasurableSet[borel TMan] B_P := by
      have hcont : ContinuousOn (fun p => P_orth (TorusN.torusLog n p)) B_shift :=
        P_orth.continuous.comp_continuousOn ((TorusN.contMDiffOn_torusLog n).continuousOn.mono hB_open_t)
      have hopen_diff : IsOpen (B_shift ∩ {p | P_orth (TorusN.torusLog n p) ≠ 0}) :=
        hcont.isOpen_inter_preimage hBshift_open isClosed_singleton.isOpen_compl
      have heq : B_P = B_shift \ (B_shift ∩ {p | P_orth (TorusN.torusLog n p) ≠ 0}) := by
        ext p; simp only [B_P, mem_inter_iff, mem_diff, mem_setOf_eq, not_and, not_not]
        exact ⟨fun ⟨a, b⟩ => ⟨a, fun _ => b⟩, fun ⟨a, b⟩ => ⟨a, b a⟩⟩
      rw [heq]; exact hBshift_open.measurableSet.diff hopen_diff.measurableSet
    -- Show `varifoldWeight W_inf (B_shift \ B_P) = 0`!
    have hBshift_compl_BP : varifoldWeight W_inf (B_shift \ B_P) = 0 := by
      have hdiff_m : MeasurableSet (B_shift \ B_P) := hBshift_open.measurableSet.diff hBP_meas
      have h1 := congrArg (fun μ : Measure TMan => μ (B_shift \ B_P)) hBshift_flat
      rw [Measure.restrict_apply hdiff_m, Measure.restrict_apply hdiff_m,
        inter_eq_left.mpr diff_subset] at h1
      rw [h1]
      unfold μ_flat
      rw [Measure.smul_apply, smul_eq_mul,
        Measure.map_apply ((TorusN.contMDiff_torusExp n).continuous.comp e_P.continuous).measurable hdiff_m,
        Measure.restrict_apply (((TorusN.contMDiff_torusExp n).continuous.comp e_P.continuous).measurable hdiff_m)]
      have hemp : ((TorusN.torusExp n ∘ e_P) ⁻¹' (B_shift \ B_P)) ∩ Metric.ball (0 : Eu m) 5 = ∅ := by
        ext u; simp only [mem_inter_iff, mem_preimage, Function.comp_apply, mem_diff,
          mem_empty_iff_false, iff_false, not_and]
        rintro ⟨huB, hu_not⟩ hu5
        apply hu_not
        refine ⟨huB, ?_⟩
        have heu6 : e_P u ∈ Metric.ball (0 : Eu n) 6 := by
          rw [Metric.mem_ball, dist_zero_right, e_P.norm_map]
          have h5 : ‖u‖ < 5 := by simpa [Metric.mem_ball, dist_zero_right] using hu5
          linarith
        change P_orth (TorusN.torusLog n (TorusN.torusExp n (e_P u))) = 0
        rw [TorusN.torusLog_torusExp heu6]
        exact (hP_orth_zero_iff (e_P u)).mpr ⟨u, rfl⟩
      rw [hemp, measure_empty, mul_zero]
    -- For each piece `k`, let `K'' k := K_p k ∩ F_p k ⁻¹' B_P` and `q k := π_P ∘ TorusN.torusLog n ∘ F_p k`!
    let K'' : ℕ → Set (Eu m) := fun k => K_p k ∩ F_p k ⁻¹' B_P
    let q_p : ℕ → Eu m → Eu m := fun k y => π_P (TorusN.torusLog n (F_p k y))
    -- Key per-piece calculation: for every `k` and every measurable `E ⊆ U_m`:
    -- `(varifoldWeight (pieceVarifold (gFlat n) (F_p k) (K_p k))) ((torusExp n ∘ e_P) '' E) = ∫⁻ u in E, (q_p k '' K'' k).indicator 1 u ∂volume`!
    have hpiece_proj : ∀ (k : ℕ) (E : Set (Eu m)), MeasurableSet E → E ⊆ U_m →
        varifoldWeight (pieceVarifold (TorusN.gFlat n) (F_p k) (K_p k)) ((TorusN.torusExp n ∘ e_P) '' E) =
          ∫⁻ u in E, (q_p k '' K'' k).indicator (fun _ => (1 : ℝ≥0∞)) u ∂volume := by
      intro k E hEm hEU
      rcases hFp_prop k with ⟨hKk, hInjk, O_k, hOk_open, hKO_k, hC1_k, hdFk⟩
      have hC1p : IsC1Piece m TMan (F_p k) (K_p k) :=
        ⟨hKk.measurableSet, (hKk.image_of_continuousOn (hC1_k.continuousOn.mono hKO_k)).isClosed.measurableSet,
          hInjk, O_k, hOk_open, by rwa [hKk.isClosed.closure_eq], by rwa [hKk.isClosed.closure_eq],
          hC1_k, by rwa [hKk.isClosed.closure_eq]⟩
      have hK''m : MeasurableSet (K'' k) := (hC1p.inter_preimage hBP_meas).1
      -- Show `F_p k '' K_p k ∩ (torusExp n ∘ e_P) '' E = F_p k '' (K'' k ∩ q_p k ⁻¹' E)`!
      have hE_im_sub_BP : (TorusN.torusExp n ∘ e_P) '' E ⊆ B_P := by
        rintro _ ⟨u, huE, rfl⟩
        have huU : u ∈ U_m := hEU huE
        have heuB : e_P u ∈ Metric.ball e₁ (1 / 5) := by
          rw [Metric.mem_ball, dist_eq_norm, ← map_sub, e_P.norm_map]
          simpa [U_m, Metric.mem_ball, dist_eq_norm] using huU
        have heu6 : e_P u ∈ Metric.ball (0 : Eu n) 6 := by
          have h1 : ‖e_P u - e₁‖ < 1 / 5 := by simpa [Metric.mem_ball, dist_eq_norm] using heuB
          rw [Metric.mem_ball, dist_zero_right]; linarith [norm_sub_norm_le (e_P u) e₁, he₁_norm]
        refine ⟨⟨e_P u, heuB, rfl⟩, ?_⟩
        change P_orth (TorusN.torusLog n (TorusN.torusExp n (e_P u))) = 0
        rw [TorusN.torusLog_torusExp heu6]
        exact (hP_orth_zero_iff (e_P u)).mpr ⟨u, rfl⟩
      have hpre_eq : K_p k ∩ F_p k ⁻¹' ((TorusN.torusExp n ∘ e_P) '' E) = K'' k ∩ q_p k ⁻¹' E := by
        ext y; constructor
        · rintro ⟨hyK, ⟨u, huE, hFu⟩⟩
          refine ⟨⟨hyK, show F_p k y ∈ B_P from hFu ▸ hE_im_sub_BP ⟨u, huE, rfl⟩⟩, ?_⟩
          have heu6 : e_P u ∈ Metric.ball (0 : Eu n) 6 := by
            have h1 : ‖u - e₁_m‖ < 1 / 5 := by simpa [U_m, Metric.mem_ball, dist_eq_norm] using hEU huE
            have he1m : ‖e₁_m‖ = 1 := by simp [e₁_m, PiLp.norm_single]
            rw [Metric.mem_ball, dist_zero_right, e_P.norm_map]; linarith [norm_sub_norm_le u e₁_m]
          change π_P (TorusN.torusLog n (F_p k y)) ∈ E
          rw [← hFu, Function.comp_apply, TorusN.torusLog_torusExp heu6, hπP_eP]
          exact huE
        · rintro ⟨⟨hyK, hyB, hyP⟩, hyq⟩
          refine ⟨hyK, q_p k y, hyq, ?_⟩
          have hlog_in_P : TorusN.torusLog n (F_p k y) ∈ P_sub := (hP_orth_zero_iff _).mp hyP
          change TorusN.torusExp n (e_P (π_P (TorusN.torusLog n (F_p k y)))) = F_p k y
          rw [heP_πP _ hlog_in_P, TorusN.torusExp_torusLog (hB_open_t hyB)]
      -- Measurability of `(torusExp n ∘ e_P) '' E`!
      have hE_im_meas : MeasurableSet[borel TMan] ((TorusN.torusExp n ∘ e_P) '' E) := by
        have heq : (TorusN.torusExp n ∘ e_P) '' E = B_P ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' E := by
          ext p; constructor
          · rintro ⟨u, huE, rfl⟩
            have heu6 : e_P u ∈ Metric.ball (0 : Eu n) 6 := by
              have h1 : ‖u - e₁_m‖ < 1 / 5 := by simpa [U_m, Metric.mem_ball, dist_eq_norm] using hEU huE
              have he1m : ‖e₁_m‖ = 1 := by simp [e₁_m, PiLp.norm_single]
              rw [Metric.mem_ball, dist_zero_right, e_P.norm_map]; linarith [norm_sub_norm_le u e₁_m]
            exact ⟨hE_im_sub_BP ⟨u, huE, rfl⟩, by simpa [TorusN.torusLog_torusExp heu6, hπP_eP] using huE⟩
          · rintro ⟨⟨hpB, hpP⟩, hpE⟩
            refine ⟨π_P (TorusN.torusLog n p), hpE, ?_⟩
            have hlog_in_P : TorusN.torusLog n p ∈ P_sub := (hP_orth_zero_iff _).mp hpP
            change TorusN.torusExp n (e_P (π_P (TorusN.torusLog n p))) = p
            rw [heP_πP _ hlog_in_P, TorusN.torusExp_torusLog (hB_open_t hpB)]
        rw [heq]
        have hcont : ContinuousOn (fun p => π_P (TorusN.torusLog n p)) B_shift :=
          π_P.continuous.comp_continuousOn ((TorusN.contMDiffOn_torusLog n).continuousOn.mono hB_open_t)
        -- `B_shift ∩ (π_P ∘ torusLog) ⁻¹' E` is Borel measurable by induction on `hEm`!
        have hBm_E : MeasurableSet[borel TMan] (B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' E) := by
          refine MeasurableSet.induction_on_open
            (C := fun t _ => MeasurableSet[borel TMan] (B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' t))
            (fun U hU => (hcont.isOpen_inter_preimage hBshift_open hU).measurableSet)
            (fun t _ ih => by
              have h1 : B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' tᶜ =
                  B_shift \ (B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' t) := by ext p; simp
              rw [h1]; exact hBshift_open.measurableSet.diff ih)
            (fun f _ _ ih => by
              have h1 : B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' (⋃ i, f i) =
                  ⋃ i, (B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' f i) := by ext p; simp
              rw [h1]; exact MeasurableSet.iUnion ih) E hEm
        have h2 : B_P ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' E =
            B_P ∩ (B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' E) := by
          ext p; exact ⟨fun ⟨a, b⟩ => ⟨a, a.1, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
        rw [h2]; exact hBP_meas.inter hBm_E
      -- Compute LHS as `∫⁻ y in K'' k ∩ q_p k ⁻¹' E, ENNReal.ofReal (areaDensity (gFlat n) (F_p k) y) ∂volume`:
      have hLHS : varifoldWeight (pieceVarifold (TorusN.gFlat n) (F_p k) (K_p k)) ((TorusN.torusExp n ∘ e_P) '' E) =
          ∫⁻ y in K'' k ∩ q_p k ⁻¹' E, ENNReal.ofReal (areaDensity (TorusN.gFlat n) (F_p k) y) ∂volume := by
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable hE_im_meas]
        have hrestr := congrArg (fun μ : Measure (Plane n TMan) => μ univ)
          (pieceVarifold_restrict_pt (TorusN.gFlat n) hC1p hE_im_meas)
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hrestr
        rw [hrestr, hpre_eq]
        unfold pieceVarifold
        change (Measure.map (tangentPlaneMap (F_p k))
          ((volume.restrict (K'' k ∩ q_p k ⁻¹' E)).withDensity
            (fun y => ENNReal.ofReal (areaDensity (TorusN.gFlat n) (F_p k) y)))) univ = _
        have hae_m' : AEMeasurable (tangentPlaneMap (F_p k))
            ((volume.restrict (K'' k ∩ q_p k ⁻¹' E)).withDensity
              (fun y => ENNReal.ofReal (areaDensity (TorusN.gFlat n) (F_p k) y))) := by
          rw [← hpre_eq]
          exact (hC1p.inter_preimage hE_im_meas).aemeasurable_tangentPlaneMap (TorusN.gFlat n)
        rw [Measure.map_apply_of_aemeasurable hae_m' MeasurableSet.univ,
          preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      -- Now show: (a) `InjOn (q_p k) (K'' k)`, (b) `q_p k` is `C¹` on open `O'_k := O_k ∩ F_p k ⁻¹' B_shift`,
      -- and (c) for `volume`-a.e. `y ∈ K'' k`, `areaDensity (gFlat n) (F_p k) y = |(fderiv ℝ (q_p k) y).det|`!
      have hq_inj : InjOn (q_p k) (K'' k) := by
        intro a ha b hb hab
        have haP : TorusN.torusLog n (F_p k a) ∈ P_sub := (hP_orth_zero_iff _).mp ha.2.2
        have hbP : TorusN.torusLog n (F_p k b) ∈ P_sub := (hP_orth_zero_iff _).mp hb.2.2
        have hlog_eq : TorusN.torusLog n (F_p k a) = TorusN.torusLog n (F_p k b) := by
          rw [← heP_πP _ haP, ← heP_πP _ hbP]
          exact congrArg e_P hab
        have hF_eq : F_p k a = F_p k b := by
          rw [← TorusN.torusExp_torusLog (hB_open_t ha.2.1), ← TorusN.torusExp_torusLog (hB_open_t hb.2.1), hlog_eq]
        exact hInjk ha.1 hb.1 hF_eq
      let O'_k : Set (Eu m) := O_k ∩ F_p k ⁻¹' B_shift
      have hO'k_open : IsOpen O'_k := hC1_k.continuousOn.isOpen_inter_preimage hOk_open hBshift_open
      have hK''_sub_O' : K'' k ⊆ O'_k := fun y hy => ⟨hKO_k hy.1, hy.2.1⟩
      have hlogF_c1 : ContDiffOn ℝ 1 (fun y => TorusN.torusLog n (F_p k y)) O'_k := by
        have hmd : ContMDiffOn (𝓡 m) (𝓡 n) 1 (TorusN.torusLog n ∘ F_p k) O'_k :=
          ((TorusN.contMDiffOn_torusLog n).of_le (by simp)).comp (hC1_k.mono inter_subset_left)
            fun y hy => hB_open_t hy.2
        exact (contMDiffOn_iff_contDiffOn (f := TorusN.torusLog n ∘ F_p k)).1 hmd
      have hq_c1 : ContDiffOn ℝ 1 (q_p k) O'_k :=
        (π_P.contDiff.of_le le_top).comp_contDiffOn hlogF_c1
      have hq_fderiv : ∀ y ∈ K'' k, HasFDerivWithinAt (q_p k) (fderiv ℝ (q_p k) y) (K'' k) y := fun y hy =>
        ((hq_c1.contDiffAt (hO'k_open.mem_nhds (hK''_sub_O' hy))).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
      -- (c) For `volume`-a.e. `y ∈ K'' k`, `range (fderiv ℝ (torusLog n ∘ F_p k) y) = P_sub` (from `hQ_eq_P_ae`!),
      -- hence `areaDensity (gFlat n) (F_p k) y = |(fderiv ℝ (q_p k) y).det|`!
      have hdens_ae : ∀ᵐ y ∂(volume.restrict (K'' k)),
          areaDensity (TorusN.gFlat n) (F_p k) y = |(fderiv ℝ (q_p k) y).det| := by
        -- From `pieceVarifold (gFlat n) (F_p k) (K_p k) ≤ W_inf.restrict (Plane.pt ⁻¹' B_shift)` and `hQ_eq_P_ae`,
        -- for `volume.restrict (K'' k)`-a.e. `y`, `tangentPlaneMap (F_p k) y` maps to `P_sub` under `mfderiv (torusLog n)`!
        have hle_W : pieceVarifold (TorusN.gFlat n) (F_p k) (K'' k) ≤ W_inf := by
          have h1 : pieceVarifold (TorusN.gFlat n) (F_p k) (K'' k) ≤ pieceVarifold (TorusN.gFlat n) (F_p k) (K_p k) := by
            rw [← pieceVarifold_restrict_pt (TorusN.gFlat n) hC1p hBP_meas]
            exact Measure.restrict_le_self
          have h2 : pieceVarifold (TorusN.gFlat n) (F_p k) (K_p k) ≤ W_inf.restrict (Plane.pt ⁻¹' B_shift) := by
            rw [hWinf_B_eq]; exact Measure.le_sum (fun j => pieceVarifold (TorusN.gFlat n) (F_p j) (K_p j)) k
          exact h1.trans (h2.trans Measure.restrict_le_self)
        have hQ_ae_piece : ∀ᵐ Q ∂(pieceVarifold (TorusN.gFlat n) (F_p k) (K'' k)),
            Q.pt ∈ TorusN.torusExp n '' Metric.ball (0 : Eu n) 3 →
            Q.dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) Q.pt).toLinearMap = P_sub :=
          MeasureTheory.ae_mono hle_W hQ_eq_P_ae
        have hae_tp : ∀ᵐ y ∂((volume.restrict (K'' k)).withDensity fun y => ENNReal.ofReal (areaDensity (TorusN.gFlat n) (F_p k) y)),
            (tangentPlaneMap (F_p k) y).pt ∈ TorusN.torusExp n '' Metric.ball (0 : Eu n) 3 →
            (tangentPlaneMap (F_p k) y).dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y)).toLinearMap = P_sub := by
          have hae_m := (hC1p.inter_preimage hBP_meas).aemeasurable_tangentPlaneMap (TorusN.gFlat n)
          exact ae_of_ae_map hae_m hQ_ae_piece
        -- Since `areaDensity (gFlat n) (F_p k) y > 0` for EVERY `y ∈ K'' k`, `volume.restrict (K'' k)` is
        -- absolutely continuous with respect to `(volume.restrict (K'' k)).withDensity (ofReal ∘ areaDensity)`!
        have hdens_pos : ∀ y ∈ K'' k, 0 < areaDensity (TorusN.gFlat n) (F_p k) y := fun y hy => by
          unfold areaDensity
          refine Real.sqrt_pos.mpr (det_gram_pos (TorusN.gFlat_mem_Met n) (F_p k y) ?_)
          have hli : LinearIndependent ℝ (fun i : Fin m => (EuclideanSpace.single i (1 : ℝ) : Eu m)) := by
            convert (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.linearIndependent
            simp [EuclideanSpace.basisFun_apply]
          exact hli.map' (mfderiv (𝓡 m) (𝓡 n) (F_p k) y).toLinearMap (LinearMap.ker_eq_bot.mpr (hdFk y hy.1))
        have hQ_ae_vol : ∀ᵐ y ∂(volume.restrict (K'' k)),
            (tangentPlaneMap (F_p k) y).dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y)).toLinearMap = P_sub := by
          have hnull_wd : ((volume.restrict (K'' k)).withDensity fun y => ENNReal.ofReal (areaDensity (TorusN.gFlat n) (F_p k) y))
              {y | ¬ ((tangentPlaneMap (F_p k) y).pt ∈ TorusN.torusExp n '' Metric.ball (0 : Eu n) 3 →
                (tangentPlaneMap (F_p k) y).dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y)).toLinearMap = P_sub)} = 0 :=
            ae_iff.mp hae_tp
          -- use `ae_iff` via `lintegral_eq_zero_iff'`? Even simpler: `withDensity` has positive density on `K'' k`,
          -- so any `S ⊆ K'' k` with `∫⁻ y in S, ofReal(areaDensity y) = 0` has `volume S = 0`!
          have hbad_zero : volume.restrict (K'' k)
              {y | (tangentPlaneMap (F_p k) y).dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y)).toLinearMap ≠ P_sub} = 0 := by
            let B_bad : Set (Eu m) :=
              {y | (tangentPlaneMap (F_p k) y).dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y)).toLinearMap ≠ P_sub}
            -- Measure zero of `B_bad ∩ K'' k` follows from `withDensity (B_bad ∩ K'' k) = 0`!
            have hsub_null : B_bad ∩ K'' k ⊆ {y | ¬ ((tangentPlaneMap (F_p k) y).pt ∈ TorusN.torusExp n '' Metric.ball (0 : Eu n) 3 →
                (tangentPlaneMap (F_p k) y).dir.map (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y)).toLinearMap = P_sub)} := by
              rintro y ⟨h1, h2⟩ h_imp
              exact h1 (h_imp (hB_sub_B3 h2.2.1))
            have hwd0 : ((volume.restrict (K'' k)).withDensity fun y => ENNReal.ofReal (areaDensity (TorusN.gFlat n) (F_p k) y))
                (B_bad ∩ K'' k) = 0 := measure_mono_null hsub_null hnull_wd
            -- Replace by a measurable superset `S` of `B_bad ∩ K'' k` with `withDensity S = 0` via `toMeasurable`!
            let S := toMeasurable ((volume.restrict (K'' k)).withDensity fun y => ENNReal.ofReal (areaDensity (TorusN.gFlat n) (F_p k) y))
              (B_bad ∩ K'' k)
            have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
            have hS_wd0 : ((volume.restrict (K'' k)).withDensity fun y => ENNReal.ofReal (areaDensity (TorusN.gFlat n) (F_p k) y)) S = 0 := by
              rw [measure_toMeasurable]; exact hwd0
            rw [withDensity_apply _ hSm, Measure.restrict_restrict hSm] at hS_wd0
            have hvol_S0 : volume (S ∩ K'' k) = 0 := by
              have hae0 : (fun y => ENNReal.ofReal (areaDensity (TorusN.gFlat n) (F_p k) y)) =ᵐ[volume.restrict (S ∩ K'' k)] 0 := by
                refine (lintegral_eq_zero_iff' ?_).mp hS_wd0
                -- `areaDensity` is continuous on `O_k`, hence `AEMeasurable` on `S ∩ K'' k ⊆ K'' k ⊆ O_k`!
                have hcont_ad : ContinuousOn (fun y => areaDensity (TorusN.gFlat n) (F_p k) y) O'_k := by
                  -- Even simpler: `areaDensity (gFlat n) (F_p k) y = √(det gram_inner (fderiv (torusLog n ∘ F_p k) y e_i))` on `O'_k`!
                  have heq_ad : EqOn (fun y => areaDensity (TorusN.gFlat n) (F_p k) y)
                      (fun y => Real.sqrt (Matrix.of fun i j : Fin m =>
                        inner ℝ (fderiv ℝ (TorusN.torusLog n ∘ F_p k) y (EuclideanSpace.single i 1))
                          (fderiv ℝ (TorusN.torusLog n ∘ F_p k) y (EuclideanSpace.single j 1))).det) O'_k := by
                    intro y hy
                    unfold areaDensity
                    apply congrArg Real.sqrt
                    apply congrArg Matrix.det
                    ext i j
                    simp only [gram, Matrix.of_apply]
                    rw [← TorusN.inner_mfderiv_torusLog (hB_open_t hy.2)]
                    have hd1 : MDifferentiableAt (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y) :=
                      ((TorusN.contMDiffOn_torusLog n).contMDiffAt ((TorusN.isOpen_torusOpen n).mem_nhds (hB_open_t hy.2))).mdifferentiableAt (by simp)
                    have hd2 : MDifferentiableAt (𝓡 m) (𝓡 n) (F_p k) y :=
                      (hC1_k.contMDiffAt (hOk_open.mem_nhds hy.1)).mdifferentiableAt one_ne_zero
                    have hc := mfderiv_comp y hd1 hd2
                    have hfe : mfderiv (𝓡 m) (𝓡 n) (TorusN.torusLog n ∘ F_p k) y = fderiv ℝ (TorusN.torusLog n ∘ F_p k) y :=
                      mfderiv_eu ((hlogF_c1.contDiffAt (hO'k_open.mem_nhds hy)).differentiableAt one_ne_zero)
                    have hval : ∀ r : Fin m,
                        (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y)
                          (mfderiv (𝓡 m) (𝓡 n) (F_p k) y (EuclideanSpace.single r 1)) : Eu n) =
                        fderiv ℝ (TorusN.torusLog n ∘ F_p k) y (EuclideanSpace.single r 1) := fun r =>
                      congrArg (fun T : Eu m →L[ℝ] Eu n => T (EuclideanSpace.single r 1)) (hc.symm.trans hfe)
                    change @inner ℝ (Eu n) _
                      (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y)
                        (mfderiv (𝓡 m) (𝓡 n) (F_p k) y (EuclideanSpace.single i 1)) : Eu n)
                      (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y)
                        (mfderiv (𝓡 m) (𝓡 n) (F_p k) y (EuclideanSpace.single j 1)) : Eu n) = _
                    rw [hval i, hval j]
                  refine ContinuousOn.congr ?_ heq_ad
                  have hlogF_c1' : ContDiffOn ℝ 1 (TorusN.torusLog n ∘ F_p k) O'_k := hlogF_c1
                  have hfd_c : ContinuousOn (fderiv ℝ (TorusN.torusLog n ∘ F_p k)) O'_k :=
                    (hlogF_c1'.continuousOn_fderivWithin hO'k_open.uniqueDiffOn le_rfl).congr
                      fun y hy => (fderivWithin_of_isOpen hO'k_open hy).symm
                  refine Real.continuous_sqrt.comp_continuousOn ?_
                  have hmat : ContinuousOn (fun y => Matrix.of fun i j : Fin m =>
                      inner ℝ (fderiv ℝ (TorusN.torusLog n ∘ F_p k) y (EuclideanSpace.single i 1))
                        (fderiv ℝ (TorusN.torusLog n ∘ F_p k) y (EuclideanSpace.single j 1))) O'_k :=
                    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
                      (((ContinuousLinearMap.apply ℝ (Eu n) (EuclideanSpace.single i 1)).continuous.comp_continuousOn hfd_c).inner
                        ((ContinuousLinearMap.apply ℝ (Eu n) (EuclideanSpace.single j 1)).continuous.comp_continuousOn hfd_c))
                  have hdet_cont : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ => A.det) := by
                    simp_rw [Matrix.det_apply]
                    exact continuous_finsetSum _ fun σ _ =>
                      (continuous_finsetProd _ fun i _ =>
                        (continuous_apply i).comp (continuous_apply (σ i))).const_smul _
                  exact hdet_cont.comp_continuousOn hmat
                exact (ENNReal.continuous_ofReal.comp_continuousOn
                  (hcont_ad.mono (inter_subset_right.trans hK''_sub_O'))).aemeasurable (hSm.inter hK''m)
              have hne0 : ∀ᵐ y ∂(volume.restrict (S ∩ K'' k)),
                  ENNReal.ofReal (areaDensity (TorusN.gFlat n) (F_p k) y) ≠ 0 := by
                filter_upwards [ae_restrict_mem (hSm.inter hK''m)] with y hy
                exact (ENNReal.ofReal_pos.mpr (hdens_pos y hy.2)).ne'
              have hfalse : ∀ᵐ _y ∂(volume.restrict (S ∩ K'' k)), False := by
                filter_upwards [hae0, hne0] with y h1 h2; exact h2 h1
              have h0 : volume.restrict (S ∩ K'' k) univ = 0 := by
                rw [ae_iff] at hfalse; simpa using hfalse
              rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter] at h0
            rw [Measure.restrict_apply' hK''m]
            have hsub_SK : B_bad ∩ K'' k ⊆ S ∩ K'' k := fun y hy => ⟨subset_toMeasurable _ _ hy, hy.2⟩
            exact measure_mono_null hsub_SK hvol_S0
          exact ae_iff.mpr hbad_zero
        filter_upwards [ae_restrict_mem hK''m, hQ_ae_vol] with y hy hQ_P
        -- At `y ∈ K'' k` with `d(torusLog n ∘ F_p k)_y (Eu m) = P_sub`, `e_P ∘ dq_p = d(torusLog n ∘ F_p k)`!
        have hd1 : MDifferentiableAt (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y) :=
          ((TorusN.contMDiffOn_torusLog n).contMDiffAt ((TorusN.isOpen_torusOpen n).mem_nhds (hB_open_t hy.2.1))).mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt (𝓡 m) (𝓡 n) (F_p k) y :=
          (hC1_k.contMDiffAt (hOk_open.mem_nhds (hKO_k hy.1))).mdifferentiableAt one_ne_zero
        have hc := mfderiv_comp y hd1 hd2
        have hfe : mfderiv (𝓡 m) (𝓡 n) (TorusN.torusLog n ∘ F_p k) y = fderiv ℝ (TorusN.torusLog n ∘ F_p k) y :=
          mfderiv_eu ((hlogF_c1.contDiffAt (hO'k_open.mem_nhds (hK''_sub_O' hy))).differentiableAt one_ne_zero)
        have hfq : fderiv ℝ (q_p k) y = π_P.comp (fderiv ℝ (TorusN.torusLog n ∘ F_p k) y) := by
          have h1 : HasFDerivAt (q_p k) (π_P.comp (fderiv ℝ (TorusN.torusLog n ∘ F_p k) y)) y :=
            π_P.hasFDerivAt.comp y (((hlogF_c1.contDiffAt (hO'k_open.mem_nhds (hK''_sub_O' hy))).differentiableAt one_ne_zero).hasFDerivAt)
          exact h1.fderiv
        have hmem_P : ∀ u : Eu m, fderiv ℝ (TorusN.torusLog n ∘ F_p k) y u ∈ P_sub := fun u => by
          rw [← hQ_P]
          have h1 : fderiv ℝ (TorusN.torusLog n ∘ F_p k) y u =
              mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y) (mfderiv (𝓡 m) (𝓡 n) (F_p k) y u) :=
            congrArg (fun T : Eu m →L[ℝ] Eu n => T u) (hfe.symm.trans hc)
          rw [h1]
          exact ⟨mfderiv (𝓡 m) (𝓡 n) (F_p k) y u, ⟨u, rfl⟩, rfl⟩
        -- Hence `gram (gFlat n) (F_p k y) (dF e_i) = (M_q)ᵀ * M_q` where `M_q` is the matrix of `fderiv ℝ (q_p k) y`!
        let M_q : Matrix (Fin m) (Fin m) ℝ :=
          LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (fderiv ℝ (q_p k) y).toLinearMap
        have hgram_q : gram (TorusN.gFlat n) (F_p k y)
            (fun i => mfderiv (𝓡 m) (𝓡 n) (F_p k) y (EuclideanSpace.single i 1)) =
            M_q.transpose * M_q := by
          ext i j
          simp only [gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
          rw [← TorusN.inner_mfderiv_torusLog (hB_open_t hy.2.1)]
          have hval : ∀ r : Fin m,
              (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y)
                (mfderiv (𝓡 m) (𝓡 n) (F_p k) y (EuclideanSpace.single r 1)) : Eu n) =
              e_P (fderiv ℝ (q_p k) y (EuclideanSpace.single r 1)) := fun r => by
            have h1 : (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y)
                (mfderiv (𝓡 m) (𝓡 n) (F_p k) y (EuclideanSpace.single r 1)) : Eu n) =
                fderiv ℝ (TorusN.torusLog n ∘ F_p k) y (EuclideanSpace.single r 1) :=
              congrArg (fun T : Eu m →L[ℝ] Eu n => T (EuclideanSpace.single r 1)) (hc.symm.trans hfe)
            rw [h1, hfq, ContinuousLinearMap.comp_apply, heP_πP _ (hmem_P _)]
          change @inner ℝ (Eu n) _
            (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y)
              (mfderiv (𝓡 m) (𝓡 n) (F_p k) y (EuclideanSpace.single i 1)) : Eu n)
            (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (F_p k y)
              (mfderiv (𝓡 m) (𝓡 n) (F_p k) y (EuclideanSpace.single j 1)) : Eu n) = _
          rw [hval i, hval j, e_P.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [M_q, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
            EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
            EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, star_trivial]
          exact mul_comm _ _
        have hdet_q : M_q.det = (fderiv ℝ (q_p k) y).det := by
          exact LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (fderiv ℝ (q_p k) y).toLinearMap
        unfold areaDensity
        rw [hgram_q, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs, hdet_q]
      -- Apply `lintegral_image_eq_lintegral_abs_det_fderiv_mul` on `K'' k ∩ q_p k ⁻¹' E`!
      have hK''E_m : MeasurableSet (K'' k ∩ q_p k ⁻¹' E) := by
        have hpre_m : MeasurableSet (O'_k ∩ q_p k ⁻¹' E) := by
          refine MeasurableSet.induction_on_open
            (C := fun t _ => MeasurableSet (O'_k ∩ q_p k ⁻¹' t))
            (fun U hU => (hq_c1.continuousOn.isOpen_inter_preimage hO'k_open hU).measurableSet)
            (fun t _ ih => by
              have h1 : O'_k ∩ q_p k ⁻¹' tᶜ = O'_k \ (O'_k ∩ q_p k ⁻¹' t) := by ext y; simp
              rw [h1]; exact hO'k_open.measurableSet.diff ih)
            (fun f _ _ ih => by
              have h1 : O'_k ∩ q_p k ⁻¹' (⋃ i, f i) = ⋃ i, (O'_k ∩ q_p k ⁻¹' f i) := by ext y; simp
              rw [h1]; exact MeasurableSet.iUnion ih) E hEm
        have h2 : K'' k ∩ q_p k ⁻¹' E = K'' k ∩ (O'_k ∩ q_p k ⁻¹' E) := by
          ext y; exact ⟨fun ⟨a, b⟩ => ⟨a, hK''_sub_O' a, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
        rw [h2]; exact hK''m.inter hpre_m
      have hcov_var := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK''E_m
        (fun y hy => (hq_fderiv y hy.1).mono inter_subset_left) (hq_inj.mono inter_subset_left) (fun _ => (1 : ℝ≥0∞))
      simp only [mul_one] at hcov_var
      have him_eq : q_p k '' (K'' k ∩ q_p k ⁻¹' E) = E ∩ q_p k '' K'' k := by
        rw [image_inter_preimage, inter_comm]
      have hqK_m : MeasurableSet (q_p k '' K'' k) :=
        measurable_image_of_fderivWithin hK''m hq_fderiv hq_inj
      rw [hLHS]
      have hcongr_l : ∫⁻ y in K'' k ∩ q_p k ⁻¹' E, ENNReal.ofReal (areaDensity (TorusN.gFlat n) (F_p k) y) ∂volume =
          ∫⁻ y in K'' k ∩ q_p k ⁻¹' E, ENNReal.ofReal |(fderiv ℝ (q_p k) y).det| ∂volume := by
        refine setLIntegral_congr_fun_ae hK''E_m ?_
        have h1 : ∀ᵐ y ∂(volume.restrict (K'' k)), y ∈ K'' k ∩ q_p k ⁻¹' E →
            ENNReal.ofReal (areaDensity (TorusN.gFlat n) (F_p k) y) = ENNReal.ofReal |(fderiv ℝ (q_p k) y).det| := by
          filter_upwards [hdens_ae] with y hy _
          rw [hy]
        rw [ae_restrict_iff' hK''m] at h1
        filter_upwards [h1] with y hy hyE
        exact hy hyE.1 hyE
      rw [hcongr_l, ← hcov_var, him_eq, lintegral_indicator hqK_m,
        Measure.restrict_restrict hqK_m, inter_comm]
    -- Sum `hpiece_proj` over `k : ℕ` and compare with `μ_flat` on `U_m`!
    have hsum_eq : ∀ E : Set (Eu m), MeasurableSet E → E ⊆ U_m →
        ∫⁻ u in E, ENNReal.ofReal (θ x) ∂volume =
          ∫⁻ u in E, (∑' k : ℕ, (q_p k '' K'' k).indicator (fun _ => (1 : ℝ≥0∞)) u) ∂volume := by
      intro E hEm hEU
      have hE_im_sub_B : (TorusN.torusExp n ∘ e_P) '' E ⊆ B_shift := by
        rintro _ ⟨u, huE, rfl⟩
        refine ⟨e_P u, ?_, rfl⟩
        rw [Metric.mem_ball, dist_eq_norm, ← map_sub, e_P.norm_map]
        simpa [U_m, Metric.mem_ball, dist_eq_norm] using hEU huE
      have hE_im_meas : MeasurableSet[borel TMan] ((TorusN.torusExp n ∘ e_P) '' E) := by
        have heq : (TorusN.torusExp n ∘ e_P) '' E = B_P ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' E := by
          ext p; constructor
          · rintro ⟨u, huE, rfl⟩
            have heu6 : e_P u ∈ Metric.ball (0 : Eu n) 6 := by
              have h1 : ‖u - e₁_m‖ < 1 / 5 := by simpa [U_m, Metric.mem_ball, dist_eq_norm] using hEU huE
              have he1m : ‖e₁_m‖ = 1 := by simp [e₁_m, PiLp.norm_single]
              rw [Metric.mem_ball, dist_zero_right, e_P.norm_map]; linarith [norm_sub_norm_le u e₁_m]
            have hmemP : P_orth (TorusN.torusLog n (TorusN.torusExp n (e_P u))) = 0 := by
              rw [TorusN.torusLog_torusExp heu6]
              exact (hP_orth_zero_iff (e_P u)).mpr ⟨u, rfl⟩
            exact ⟨⟨hE_im_sub_B ⟨u, huE, rfl⟩, hmemP⟩, by simpa [TorusN.torusLog_torusExp heu6, hπP_eP] using huE⟩
          · rintro ⟨⟨hpB, hpP⟩, hpE⟩
            refine ⟨π_P (TorusN.torusLog n p), hpE, ?_⟩
            have hlog_in_P : TorusN.torusLog n p ∈ P_sub := (hP_orth_zero_iff _).mp hpP
            change TorusN.torusExp n (e_P (π_P (TorusN.torusLog n p))) = p
            rw [heP_πP _ hlog_in_P, TorusN.torusExp_torusLog (hB_open_t hpB)]
        rw [heq]
        have hcont : ContinuousOn (fun p => π_P (TorusN.torusLog n p)) B_shift :=
          π_P.continuous.comp_continuousOn ((TorusN.contMDiffOn_torusLog n).continuousOn.mono hB_open_t)
        have hBm_E : MeasurableSet[borel TMan] (B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' E) := by
          refine MeasurableSet.induction_on_open
            (C := fun t _ => MeasurableSet[borel TMan] (B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' t))
            (fun U hU => (hcont.isOpen_inter_preimage hBshift_open hU).measurableSet)
            (fun t _ ih => by
              have h1 : B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' tᶜ =
                  B_shift \ (B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' t) := by ext p; simp
              rw [h1]; exact hBshift_open.measurableSet.diff ih)
            (fun f _ _ ih => by
              have h1 : B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' (⋃ i, f i) =
                  ⋃ i, (B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' f i) := by ext p; simp
              rw [h1]; exact MeasurableSet.iUnion ih) E hEm
        have h2 : B_P ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' E =
            B_P ∩ (B_shift ∩ (fun p => π_P (TorusN.torusLog n p)) ⁻¹' E) := by
          ext p; exact ⟨fun ⟨a, b⟩ => ⟨a, a.1, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
        rw [h2]; exact hBP_meas.inter hBm_E
      -- LHS = `μ_flat ((torusExp n ∘ e_P) '' E)` = `varifoldWeight W_inf ((torusExp n ∘ e_P) '' E)`!
      have hLHS_flat : ∫⁻ u in E, ENNReal.ofReal (θ x) ∂volume =
          varifoldWeight W_inf ((TorusN.torusExp n ∘ e_P) '' E) := by
        have h1 := congrArg (fun μ : Measure TMan => μ ((TorusN.torusExp n ∘ e_P) '' E)) hBshift_flat
        rw [Measure.restrict_apply hE_im_meas, Measure.restrict_apply hE_im_meas,
          inter_eq_left.mpr hE_im_sub_B] at h1
        rw [h1]
        unfold μ_flat
        rw [Measure.smul_apply, smul_eq_mul,
          Measure.map_apply ((TorusN.contMDiff_torusExp n).continuous.comp e_P.continuous).measurable hE_im_meas,
          Measure.restrict_apply (((TorusN.contMDiff_torusExp n).continuous.comp e_P.continuous).measurable hE_im_meas)]
        have hpre : ((TorusN.torusExp n ∘ e_P) ⁻¹' ((TorusN.torusExp n ∘ e_P) '' E)) ∩ Metric.ball (0 : Eu m) 5 = E := by
          ext u; constructor
          · rintro ⟨⟨v, hvE, hvu⟩, hu5⟩
            have hu6 : e_P u ∈ Metric.ball (0 : Eu n) 6 := by
              rw [Metric.mem_ball, dist_zero_right, e_P.norm_map]
              have h5 : ‖u‖ < 5 := by simpa [Metric.mem_ball, dist_zero_right] using hu5
              linarith
            have hv6 : e_P v ∈ Metric.ball (0 : Eu n) 6 := by
              have h5 : ‖v‖ < 5 := by simpa [Metric.mem_ball, dist_zero_right] using hUm_sub5 (hEU hvE)
              rw [Metric.mem_ball, dist_zero_right, e_P.norm_map]; linarith
            have heq : e_P v = e_P u := by
              have := congrArg (TorusN.torusLog n) hvu
              dsimp only [Function.comp_apply] at this
              rwa [TorusN.torusLog_torusExp hv6, TorusN.torusLog_torusExp hu6] at this
            exact e_P.injective heq ▸ hvE
          · intro huE; exact ⟨⟨u, huE, rfl⟩, hUm_sub5 (hEU huE)⟩
        rw [hpre, setLIntegral_const]
      -- RHS = `∑' k, varifoldWeight (pieceVarifold (gFlat n) (F_p k) (K_p k)) ((torusExp n ∘ e_P) '' E)`!
      have hRHS_sum : varifoldWeight W_inf ((TorusN.torusExp n ∘ e_P) '' E) =
          ∑' k : ℕ, varifoldWeight (pieceVarifold (TorusN.gFlat n) (F_p k) (K_p k)) ((TorusN.torusExp n ∘ e_P) '' E) := by
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable hE_im_meas]
        have h1 := congrArg (fun μ : Measure (Plane n TMan) => μ (Plane.pt ⁻¹' ((TorusN.torusExp n ∘ e_P) '' E))) hWinf_B_eq
        rw [Measure.restrict_apply (continuous_plane_pt.measurable hE_im_meas),
          inter_eq_left.mpr (preimage_mono hE_im_sub_B),
          Measure.sum_apply _ (continuous_plane_pt.measurable hE_im_meas)] at h1
        rw [h1]
        congr 1; funext k
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable hE_im_meas]
      have hqK_meas : ∀ k, MeasurableSet (q_p k '' K'' k) := fun k => by
        rcases hFp_prop k with ⟨hKk, hInjk, O_k, hOk_open, hKO_k, hC1_k, hdFk⟩
        have hC1p : IsC1Piece m TMan (F_p k) (K_p k) :=
          ⟨hKk.measurableSet, (hKk.image_of_continuousOn (hC1_k.continuousOn.mono hKO_k)).isClosed.measurableSet,
            hInjk, O_k, hOk_open, by rwa [hKk.isClosed.closure_eq], by rwa [hKk.isClosed.closure_eq],
            hC1_k, by rwa [hKk.isClosed.closure_eq]⟩
        let O'_k := O_k ∩ F_p k ⁻¹' B_shift
        have hO'k_open : IsOpen O'_k := hC1_k.continuousOn.isOpen_inter_preimage hOk_open hBshift_open
        have hlogF_c1 : ContDiffOn ℝ 1 (fun y => TorusN.torusLog n (F_p k y)) O'_k := by
          have hmd : ContMDiffOn (𝓡 m) (𝓡 n) 1 (TorusN.torusLog n ∘ F_p k) O'_k :=
            ((TorusN.contMDiffOn_torusLog n).of_le (by simp)).comp (hC1_k.mono inter_subset_left)
              fun y hy => hB_open_t hy.2
          exact (contMDiffOn_iff_contDiffOn (f := TorusN.torusLog n ∘ F_p k)).1 hmd
        have hq_c1 : ContDiffOn ℝ 1 (q_p k) O'_k := (π_P.contDiff.of_le le_top).comp_contDiffOn hlogF_c1
        have hq_inj : InjOn (q_p k) (K'' k) := fun a ha b hb hab => by
          have haP : TorusN.torusLog n (F_p k a) ∈ P_sub := (hP_orth_zero_iff _).mp ha.2.2
          have hbP : TorusN.torusLog n (F_p k b) ∈ P_sub := (hP_orth_zero_iff _).mp hb.2.2
          have hlog_eq : TorusN.torusLog n (F_p k a) = TorusN.torusLog n (F_p k b) := by
            rw [← heP_πP _ haP, ← heP_πP _ hbP]; exact congrArg e_P hab
          exact hInjk ha.1 hb.1 (by
            rw [← TorusN.torusExp_torusLog (hB_open_t ha.2.1),
              ← TorusN.torusExp_torusLog (hB_open_t hb.2.1), hlog_eq])
        exact measurable_image_of_fderivWithin (hC1p.inter_preimage hBP_meas).1 (fun y hy =>
          ((hq_c1.contDiffAt (hO'k_open.mem_nhds ⟨hKO_k hy.1, hy.2.1⟩)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
          hq_inj
      rw [hLHS_flat, hRHS_sum]
      simp_rw [hpiece_proj _ E hEm hEU]
      rw [lintegral_tsum fun k => (measurable_const.indicator (hqK_meas k)).aemeasurable]
    -- From `hsum_eq` on `U_m`, `ENNReal.ofReal (θ x) = ∑' k, (q_p k '' K'' k).indicator 1 u` a.e. on `U_m`!
    let S_mult : Eu m → ℝ≥0∞ := fun u => ∑' k : ℕ, (q_p k '' K'' k).indicator (fun _ => (1 : ℝ≥0∞)) u
    have hS_meas : Measurable S_mult := Measurable.ennreal_tsum fun k => by
      rcases hFp_prop k with ⟨hKk, hInjk, O_k, hOk_open, hKO_k, hC1_k, hdFk⟩
      have hC1p : IsC1Piece m TMan (F_p k) (K_p k) :=
        ⟨hKk.measurableSet, (hKk.image_of_continuousOn (hC1_k.continuousOn.mono hKO_k)).isClosed.measurableSet,
          hInjk, O_k, hOk_open, by rwa [hKk.isClosed.closure_eq], by rwa [hKk.isClosed.closure_eq],
          hC1_k, by rwa [hKk.isClosed.closure_eq]⟩
      let O'_k := O_k ∩ F_p k ⁻¹' B_shift
      have hO'k_open : IsOpen O'_k := hC1_k.continuousOn.isOpen_inter_preimage hOk_open hBshift_open
      have hlogF_c1 : ContDiffOn ℝ 1 (fun y => TorusN.torusLog n (F_p k y)) O'_k := by
        have hmd : ContMDiffOn (𝓡 m) (𝓡 n) 1 (TorusN.torusLog n ∘ F_p k) O'_k :=
          ((TorusN.contMDiffOn_torusLog n).of_le (by simp)).comp (hC1_k.mono inter_subset_left)
            fun y hy => hB_open_t hy.2
        exact (contMDiffOn_iff_contDiffOn (f := TorusN.torusLog n ∘ F_p k)).1 hmd
      have hq_c1 : ContDiffOn ℝ 1 (q_p k) O'_k := (π_P.contDiff.of_le le_top).comp_contDiffOn hlogF_c1
      have hq_inj : InjOn (q_p k) (K'' k) := fun a ha b hb hab => by
        have haP : TorusN.torusLog n (F_p k a) ∈ P_sub := (hP_orth_zero_iff _).mp ha.2.2
        have hbP : TorusN.torusLog n (F_p k b) ∈ P_sub := (hP_orth_zero_iff _).mp hb.2.2
        have hlog_eq : TorusN.torusLog n (F_p k a) = TorusN.torusLog n (F_p k b) := by
          rw [← heP_πP _ haP, ← heP_πP _ hbP]; exact congrArg e_P hab
        exact hInjk ha.1 hb.1 (by
          rw [← TorusN.torusExp_torusLog (hB_open_t ha.2.1),
            ← TorusN.torusExp_torusLog (hB_open_t hb.2.1), hlog_eq])
      exact measurable_const.indicator (measurable_image_of_fderivWithin (hC1p.inter_preimage hBP_meas).1 (fun y hy =>
        ((hq_c1.contDiffAt (hO'k_open.mem_nhds ⟨hKO_k hy.1, hy.2.1⟩)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
        hq_inj)
    have hwd_eq : (volume.restrict U_m).withDensity (fun _ => ENNReal.ofReal (θ x)) =
        (volume.restrict U_m).withDensity S_mult := by
      ext E hEm
      rw [withDensity_apply _ hEm, withDensity_apply _ hEm, Measure.restrict_restrict hEm]
      exact hsum_eq (E ∩ U_m) (hEm.inter Metric.isOpen_ball.measurableSet) inter_subset_right
    have hae_eq : (fun _ : Eu m => ENNReal.ofReal (θ x)) =ᵐ[volume.restrict U_m] S_mult := by
      haveI : SigmaFinite ((volume.restrict U_m).withDensity (fun _ => ENNReal.ofReal (θ x))) := by
        haveI : IsFiniteMeasure ((volume.restrict U_m).withDensity (fun _ => ENNReal.ofReal (θ x))) :=
          ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, setLIntegral_const]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top⟩
        infer_instance
      exact (withDensity_eq_iff_of_sigmaFinite measurable_const.aemeasurable hS_meas.aemeasurable).mp hwd_eq
    -- Pick a single `u ∈ U_m` where `ENNReal.ofReal (θ x) = S_mult u`!
    have hex_u : ∃ u ∈ U_m, ENNReal.ofReal (θ x) = S_mult u := by
      by_contra hno; push Not at hno
      have h0 : volume.restrict U_m U_m = 0 := by
        have hae_false : ∀ᵐ u ∂(volume.restrict U_m), False := by
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hae_eq] with u hu heq
          exact hno u hu heq
        have h1 : volume.restrict U_m univ = 0 := by rw [ae_iff] at hae_false; simpa using hae_false
        exact le_antisymm ((measure_mono (subset_univ _)).trans h1.le) bot_le
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_self] at h0
      exact hUm_pos.ne' h0
    rcases hex_u with ⟨u₀, _, hu₀⟩
    obtain ⟨k, hk_eq⟩ := exists_nat_of_tsum_indicator_one_lt_top (fun j => q_p j '' K'' j) u₀
      (by change S_mult u₀ < ⊤; rw [← hu₀]; exact ENNReal.ofReal_lt_top)
    have hθ_eq_k : θ x = (k : ℝ) := by
      have h1 : ENNReal.ofReal (θ x) = ENNReal.ofReal (k : ℝ) := by
        dsimp only [S_mult] at hu₀
        rw [hu₀, hk_eq, ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_eq_ofReal_iff hθ_pos.le (Nat.cast_nonneg k)).mp h1
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this; simp at hθ_eq_k; linarith
    exact ⟨k, hk1, hθ_eq_k ▸ hθ_lim⟩
  -- Apply `AllardRectifiability` clause 2!
  have hV_int_univ := hRect_int hint_ae
  simpa using hV_int_univ

end MinimalEquidistribution
