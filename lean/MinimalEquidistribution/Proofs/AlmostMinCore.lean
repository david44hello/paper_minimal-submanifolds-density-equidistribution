/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Inputs.Published
public import MinimalEquidistribution.Proofs.VarifoldHelpers
public import MinimalEquidistribution.Proofs.HomotopyInvariance
public import MinimalEquidistribution.Proofs.Envelope

/-!
# Almost Minimizing Core: Flow Discretization, Stability, and Replacements

We prove the following results of Section 4.3 from the stated geometric inputs.
1. **`lemma_4_4_flowsteps` (Lemma 4.4):** For smooth variation data with pushforwards and
   connecting fillings supported as in the homotopy formula, the bound `M(push t) ≤ M(R) + δ / 2`
   on `[0, t₀]` gives a chain `R = T_0, …, T_q = push t₀` with changes supported in the same
   compact set `K`, `M(T_i - T_{i-1}) ≤ δ`, and `M(T_i) ≤ M(R) + δ`.
2. **`lemma_4_5_amstable` (Lemma 4.5):** Every finite `m`-varifold `V` that is almost minimizing
   in an open set `U ⊆ M` is stationary and stable in `U` (`IsStableIn g U V`).
3. **`proposition_4_6_replace` (Proposition 4.6):** Every finite stationary `m`-varifold `V` almost
   minimizing in an open set `U ⊆ M` admits for any compact `K ⊆ U` a replacement `V^*`
   agreeing with `V` outside `K`, of equal total mass, stationary in `U`, and integral & stable in
   `interior K` (realized as a varifold limit of locally mass-minimizing cycles in `interior K`,
   used directly in Proposition 4.8 Step 1).
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Part 0: Continuity of `t ↦ ∫ planeJacobian g (Φ t) P ∂V` along a diffeo flow -/

set_option maxHeartbeats 600000 in
/-- Along any smooth `1`-parameter diffeomorphism flow `Φ : ℝ × M → M`, the Jacobian
`(t, P) ↦ planeJacobian g (Φ t) P` is jointly continuous on `ℝ × Plane n M`, hence
`t ↦ ∫ P, planeJacobian g (Φ t) P ∂V` is continuous on `ℝ` for every finite varifold `V`. -/
theorem continuous_integral_planeJacobian_flow (g : SymTensor n M) (hg : g ∈ Met n M)
    (Φ : ℝ × M → M) (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ)
    (hΦ_imm : ∀ t x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) x))
    (V : Measure (Plane n M)) (hV : V univ ≠ ⊤) :
    Continuous (fun t : ℝ => ∫ P, planeJacobian g (fun x => Φ (t, x)) P ∂V) := by
  let A := canonicalAmbient M
  -- Lift `Φ` to `Ψ (t, z) = A.e.1 (Φ (t, A.ρ z))` on `univ ×ˢ A.O`, and express `planeJacobian`
  -- via `det_block_proj_ratio` (continuous on `ℝ × Plane n M`!).
  let Ψ : ℝ × Eu A.N → Eu A.N := fun p => A.e.1 (Φ (p.1, A.ρ p.2))
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ (univ ×ˢ A.O) := by
    have hmd : ContMDiffOn (𝓘(ℝ).prod (𝓡 A.N)) (𝓡 A.N) ∞ Ψ (univ ×ˢ A.O) := by
      have h1 : ContMDiffOn (𝓘(ℝ).prod (𝓡 A.N)) (𝓘(ℝ).prod (𝓡 n)) ∞
          (fun p : ℝ × Eu A.N => (p.1, A.ρ p.2)) (univ ×ˢ A.O) :=
        contMDiffOn_fst.prodMk (A.smooth.comp contMDiffOn_snd fun _ hp => hp.2)
      exact A.e.2.1.comp_contMDiffOn (hΦ.comp_contMDiffOn h1)
    have hmd' : ContMDiffOn 𝓘(ℝ, ℝ × Eu A.N) 𝓘(ℝ, Eu A.N) ∞ Ψ (univ ×ˢ A.O) := by
      rw [contMDiffOn_iff] at hmd ⊢; simpa using hmd
    exact (contMDiffOn_iff_contDiffOn (f := Ψ)).1 hmd'
  let D : ℝ × Eu A.N → (Eu A.N →L[ℝ] Eu A.N) :=
    fun p => (fderiv ℝ Ψ p).comp (ContinuousLinearMap.inr ℝ ℝ (Eu A.N))
  have hD_cd : ContDiffOn ℝ ∞ D (univ ×ˢ A.O) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) (univ ×ˢ A.O) :=
      (hΨ_cd.fderivWithin (isOpen_univ.prod A.isOpen).uniqueDiffOn (by simp)).congr
        fun p hp => (fderivWithin_of_isOpen (isOpen_univ.prod A.isOpen) hp).symm
    exact hfd.clm_comp contDiffOn_const
  -- Metric matrix `Gmat z` for `A.metric g z` (positive definite everywhere on `Eu A.N`)
  let Gmat : Eu A.N → Matrix (Fin A.N) (Fin A.N) ℝ := fun z =>
    Matrix.of fun i j => BForm.bil (A.metric g z) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hGmat_cont : Continuous Gmat := by
    have hconst : IsSmoothPath (fun _ : ℝ => g) := by
      have h1 := isSmoothPath_line g (0 : SymTensor n M); simpa using h1
    have hmet_cont : Continuous (A.metric g) :=
      ((A.contDiff_tensor hconst).continuous.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).add
        A.contDiff_normal.continuous
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have h1 : Continuous (fun z => BForm.bil (A.metric g z)) :=
      (BForm.bil (V := Eu A.N)).continuous.comp hmet_cont
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (Eu A.N →L[ℝ] ℝ) (EuclideanSpace.single i 1)).continuous.comp h1))
  let Dmat : ℝ × M → Matrix (Fin A.N) (Fin A.N) ℝ := fun p =>
    linMat (D (p.1, A.e.1 p.2))
  have hDmat_cont : Continuous Dmat := by
    have hA_mem : ∀ x : M, A.e.1 x ∈ A.O := fun x =>
      A.cutoff_support (subset_tsupport _ (by
        rw [Function.mem_support]
        have h1 : A.χ (A.e.1 x) = 1 := A.cutoff_one _ (A.range_subset ⟨x, rfl⟩)
        rw [h1]; exact one_ne_zero))
    have hD_cont : Continuous (fun p : ℝ × M => D (p.1, A.e.1 p.2)) := by
      rw [continuous_iff_continuousAt]
      intro ⟨t, x⟩
      have hmem_tx : (t, A.e.1 x) ∈ univ ×ˢ A.O := ⟨mem_univ t, hA_mem x⟩
      have h1 := (hD_cd.contDiffAt ((isOpen_univ.prod A.isOpen).mem_nhds hmem_tx)).continuousAt
      have h12 : ContinuousAt (fun p : ℝ × M => (p.1, A.e.1 p.2)) (t, x) :=
        continuousAt_fst.prodMk (A.e.2.1.continuous.continuousAt.comp continuousAt_snd)
      exact h1.comp (f := fun p : ℝ × M => (p.1, A.e.1 p.2)) h12
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (EuclideanSpace.proj i).continuous.comp
      ((ContinuousLinearMap.apply ℝ (Eu A.N) (EuclideanSpace.single j 1)).continuous.comp hD_cont)
  -- Express `planeJacobian g (Φ t) P` via `det_block_proj_ratio`!
  let Kmat : ℝ × M → Matrix (Fin A.N) (Fin A.N) ℝ := fun p =>
    (Dmat p)ᵀ * Gmat (A.e.1 (Φ p)) * Dmat p
  let Qmat : Plane n M → Matrix (Fin A.N) (Fin A.N) ℝ := fun P =>
    linMat (A.e.image P).starProjection
  have hQmat_cont : Continuous Qmat := by
    have hproj : Continuous (fun P : Plane n M => (A.e.image P).starProjection) :=
      continuous_snd.comp (continuous_planeEmbed A)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (EuclideanSpace.proj i).continuous.comp
      ((ContinuousLinearMap.apply ℝ (Eu A.N) (EuclideanSpace.single j 1)).continuous.comp hproj)
  have hKmat_cont : Continuous Kmat := by
    have hGΦ : Continuous (fun p : ℝ × M => Gmat (A.e.1 (Φ p))) :=
      hGmat_cont.comp (A.e.2.1.continuous.comp hΦ.continuous)
    have hDt : Continuous (fun p : ℝ × M => (Dmat p)ᵀ) :=
      continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply i).comp ((continuous_apply j).comp hDmat_cont)
    exact (hDt.mul hGΦ).mul hDmat_cont
  let num : ℝ × Plane n M → ℝ := fun p =>
    (Qmat p.2 * Kmat (p.1, p.2.pt) * Qmat p.2 +
      (1 - Qmat p.2) * Gmat (A.e.1 p.2.pt) * (1 - Qmat p.2)).det
  let den : Plane n M → ℝ := fun P =>
    (Qmat P * Gmat (A.e.1 P.pt) * Qmat P +
      (1 - Qmat P) * Gmat (A.e.1 P.pt) * (1 - Qmat P)).det
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin A.N) (Fin A.N) ℝ → ℝ) := by
    have h : (Matrix.det : Matrix (Fin A.N) (Fin A.N) ℝ → ℝ) =
        fun M => ∑ σ : Equiv.Perm (Fin A.N), (Equiv.Perm.sign σ : ℝ) * ∏ i, M (σ i) i := by
      funext M; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
    rw [h]
    exact continuous_finset_sum _ fun σ _ => continuous_const.mul
      (continuous_finset_prod _ fun i _ => (continuous_apply i).comp (continuous_apply (σ i)))
  have hnum_cont : Continuous num := by
    have hQ : Continuous (fun p : ℝ × Plane n M => Qmat p.2) := hQmat_cont.comp continuous_snd
    have h1Q : Continuous (fun p : ℝ × Plane n M => (1 : Matrix (Fin A.N) (Fin A.N) ℝ) - Qmat p.2) :=
      continuous_const.sub hQ
    have hK : Continuous (fun p : ℝ × Plane n M => Kmat (p.1, p.2.pt)) :=
      hKmat_cont.comp (continuous_fst.prodMk (continuous_plane_pt.comp continuous_snd))
    have hG : Continuous (fun p : ℝ × Plane n M => Gmat (A.e.1 p.2.pt)) :=
      hGmat_cont.comp (A.e.2.1.continuous.comp (continuous_plane_pt.comp continuous_snd))
    exact hdet_cont.comp (((hQ.mul hK).mul hQ).add ((h1Q.mul hG).mul h1Q))
  have hden_cont : Continuous den := by
    have h1Q : Continuous (fun P : Plane n M => (1 : Matrix (Fin A.N) (Fin A.N) ℝ) - Qmat P) :=
      continuous_const.sub hQmat_cont
    have hG : Continuous (fun P : Plane n M => Gmat (A.e.1 P.pt)) :=
      hGmat_cont.comp (A.e.2.1.continuous.comp continuous_plane_pt)
    exact hdet_cont.comp (((hQmat_cont.mul hG).mul hQmat_cont).add ((h1Q.mul hG).mul h1Q))
  -- Verify `den P > 0` and `planeJacobian g (Φ t) P = √(num (t, P) / den P)`!
  have hD_apply : ∀ (t : ℝ) (x : M) (u : TangentSpace (𝓡 n) x),
      D (t, A.e.1 x) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u) =
        mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (Φ (t, x)) (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) x u) := by
    intro t x u
    have hxO : (t, A.e.1 x) ∈ univ ×ˢ A.O := ⟨mem_univ _,
      A.cutoff_support (subset_tsupport _ (by
        rw [Function.mem_support]
        have h1 : A.χ (A.e.1 x) = 1 := A.cutoff_one _ (A.range_subset ⟨x, rfl⟩)
        rw [h1]; exact one_ne_zero))⟩
    have hdiffΨ : DifferentiableAt ℝ Ψ (t, A.e.1 x) :=
      (hΨ_cd.contDiffAt ((isOpen_univ.prod A.isOpen).mem_nhds hxO)).differentiableAt (by simp)
    have hslice : fderiv ℝ (fun z => Ψ (t, z)) (A.e.1 x) = D (t, A.e.1 x) := by
      have hinr : HasFDerivAt (fun z : Eu A.N => (t, z))
          (ContinuousLinearMap.inr ℝ ℝ (Eu A.N)) (A.e.1 x) := by
        have h := (hasFDerivAt_const (𝕜 := ℝ) t (A.e.1 x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (A.e.1 x))
        simpa [ContinuousLinearMap.inr] using h
      exact (hdiffΨ.hasFDerivAt.comp (A.e.1 x) hinr).fderiv
    have hd1 : MDifferentiableAt (𝓡 A.N) (𝓡 A.N) (fun z => Ψ (t, z)) (A.e.1 x) :=
      ((hΨ_cd.contDiffAt ((isOpen_univ.prod A.isOpen).mem_nhds hxO)).comp (A.e.1 x)
        ((contDiffAt_const (c := t)).prodMk contDiffAt_id)).contMDiffAt.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp x hd1 (A.e.2.1.mdifferentiable (by simp) x)
    have hfn : (fun z => Ψ (t, z)) ∘ A.e.1 = A.e.1 ∘ fun y => Φ (t, y) := by
      funext y; simp [Ψ, A.retract]
    have hmf1 : mfderiv (𝓡 A.N) (𝓡 A.N) (fun z => Ψ (t, z)) (A.e.1 x) = fderiv ℝ (fun z => Ψ (t, z)) (A.e.1 x) :=
      mfderiv_eq_fderiv
    have hdΦ : MDifferentiableAt (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) x :=
      (hΦ.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)).mdifferentiable (by simp) x
    rw [hfn, mfderiv_comp x (A.e.2.1.mdifferentiable (by simp) _) hdΦ, hmf1, hslice] at hcomp
    exact (congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] Eu A.N => L u) hcomp).symm
  have hG_symm : ∀ z, (Gmat z)ᵀ = Gmat z := fun z => by
    ext i j; simp [Gmat, A.bil_metric_symm]
  have hG_pos : ∀ z (u : Fin A.N → ℝ), u ≠ 0 → 0 < dotProduct u ((Gmat z).mulVec u) := by
    intro z u hu
    obtain ⟨c, hc, hpos⟩ := A.exists_metric_pos hg
    let v : Eu A.N := WithLp.toLp 2 u
    have hv_ne : v ≠ 0 := fun h => hu (by ext i; simpa [v] using congrArg (fun w : Eu A.N => w.ofLp i) h)
    have hdot : dotProduct u ((Gmat z).mulVec u) = BForm.bil (A.metric g z) v v := by
      have hv_sum : v = ∑ i : Fin A.N, u i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [v, EuclideanSpace.single, Pi.single_apply]
      have hstep : BForm.bil (A.metric g z) v v =
          ∑ i : Fin A.N, ∑ j : Fin A.N, u i * u j *
            BForm.bil (A.metric g z) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        calc BForm.bil (A.metric g z) v v
            = BForm.bil (A.metric g z) (∑ i : Fin A.N, u i • EuclideanSpace.single i 1) v := by rw [← hv_sum]
          _ = ∑ i : Fin A.N, u i * BForm.bil (A.metric g z) (EuclideanSpace.single i 1) v := by
              rw [map_sum, ContinuousLinearMap.sum_apply]
              exact Finset.sum_congr rfl fun i _ => by simp [map_smul]
          _ = ∑ i : Fin A.N, u i * BForm.bil (A.metric g z) (EuclideanSpace.single i 1)
                (∑ j : Fin A.N, u j • EuclideanSpace.single j 1) := by
              exact Finset.sum_congr rfl fun i _ => by rw [← hv_sum]
          _ = ∑ i : Fin A.N, ∑ j : Fin A.N, u i * u j *
                BForm.bil (A.metric g z) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by simp [map_smul]; ring
      rw [hstep]
      simp only [dotProduct, Matrix.mulVec, Gmat, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hdot]
    exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))) (hpos z v)
  have hden_pos_and_eq : ∀ (t : ℝ) (P : Plane n M),
      0 < den P ∧ planeJacobian g (fun x => Φ (t, x)) P = Real.sqrt (num (t, P) / den P) := by
    intro t P
    let b := Module.finBasis ℝ P.dir
    let d := Module.finrank ℝ P.dir
    let v : Fin d → Eu A.N := fun i => mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt (b i).1
    have hv_mem : ∀ i, v i ∈ A.e.image P := fun i => ⟨(b i).1, (b i).2, rfl⟩
    have hv_li : LinearIndependent ℝ v := by
      have hli : LinearIndependent ℝ (fun i => (b i).1) :=
        b.linearIndependent.map' P.dir.subtype (Submodule.ker_subtype P.dir)
      exact hli.map' (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt).toLinearMap
        (LinearMap.ker_eq_bot.mpr (A.e.2.2.2 P.pt))
    have hfin : Module.finrank ℝ (A.e.image P) = d := by
      let e_img : P.dir ≃ₗ[ℝ] A.e.image P :=
        (LinearEquiv.ofInjective ((mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt).toLinearMap.domRestrict P.dir)
          (fun a b hab => Subtype.ext (A.e.2.2.2 P.pt (by simpa using hab)))).trans
        (LinearEquiv.ofEq _ _ (by
          ext w
          simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, EuclideanEmbedding.image,
            Submodule.mem_map]
          constructor
          · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩))
      exact e_img.finrank_eq.symm
    obtain ⟨hpos, hratio⟩ := det_block_proj_ratio (A.e.image P) (Gmat (A.e.1 P.pt))
      (Kmat (t, P.pt)) (hG_symm _) (hG_pos _) v hv_mem hv_li hfin
    refine ⟨hpos, ?_⟩
    -- Compare the two Gram matrices!
    have hG_eval : ∀ (z : Eu A.N) (u₁ u₂ : Eu A.N),
        dotProduct u₁.ofLp ((Gmat z).mulVec u₂.ofLp) = BForm.bil (A.metric g z) u₁ u₂ := by
      intro z u₁ u₂
      have hu₁ : u₁ = ∑ i : Fin A.N, u₁.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [EuclideanSpace.single, Pi.single_apply]
      have hu₂ : u₂ = ∑ j : Fin A.N, u₂.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
        ext j; simp [EuclideanSpace.single, Pi.single_apply]
      have hstep : BForm.bil (A.metric g z) u₁ u₂ =
          ∑ i : Fin A.N, ∑ j : Fin A.N, u₁.ofLp i * u₂.ofLp j *
            BForm.bil (A.metric g z) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        calc BForm.bil (A.metric g z) u₁ u₂
            = BForm.bil (A.metric g z) (∑ i : Fin A.N, u₁.ofLp i • EuclideanSpace.single i 1) u₂ := by rw [← hu₁]
          _ = ∑ i : Fin A.N, u₁.ofLp i * BForm.bil (A.metric g z) (EuclideanSpace.single i 1) u₂ := by
              rw [map_sum, ContinuousLinearMap.sum_apply]
              exact Finset.sum_congr rfl fun i _ => by simp [map_smul]
          _ = ∑ i : Fin A.N, u₁.ofLp i * BForm.bil (A.metric g z) (EuclideanSpace.single i 1)
                (∑ j : Fin A.N, u₂.ofLp j • EuclideanSpace.single j 1) := by
              exact Finset.sum_congr rfl fun i _ => by rw [← hu₂]
          _ = ∑ i : Fin A.N, ∑ j : Fin A.N, u₁.ofLp i * u₂.ofLp j *
                BForm.bil (A.metric g z) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by simp [map_smul]; ring
      rw [hstep]
      simp only [dotProduct, Matrix.mulVec, Gmat, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hD_mulVec : ∀ (u : Eu A.N), (Dmat (t, P.pt)).mulVec u.ofLp = (D (t, A.e.1 P.pt) u).ofLp := by
      intro u
      ext r
      simp only [Dmat, linMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hu : u = ∑ j : Fin A.N, u.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
        ext i; simp [EuclideanSpace.single, Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      simp [map_smul, mul_comm]
    have hmet_e : ∀ (x : M) (w₁ w₂ : TangentSpace (𝓡 n) x),
        BForm.bil (A.metric g (A.e.1 x))
          (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x w₁) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x w₂) = g.1 x w₁ w₂ := by
      intro x w₁ w₂
      have hxO : A.e.1 x ∈ A.O := A.cutoff_support (subset_tsupport _ (by
        rw [Function.mem_support]
        have h1 : A.χ (A.e.1 x) = 1 := A.cutoff_one _ (A.range_subset ⟨x, rfl⟩)
        rw [h1]; exact one_ne_zero))
      have hdρ : MDifferentiableAt (𝓡 A.N) (𝓡 n) A.ρ (A.e.1 x) :=
        (A.smooth.contMDiffAt (A.isOpen.mem_nhds hxO)).mdifferentiableAt (by simp)
      have hret_d : ∀ w : Eu n, A.dρ (A.e.1 x) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x w) = w := fun w => by
        have hc := mfderiv_comp x hdρ (A.e.2.1.mdifferentiable (by simp) x)
        have hid : A.ρ ∘ A.e.1 = id := funext A.retract
        rw [hid, mfderiv_id] at hc
        exact (congrArg (fun L : Eu n →L[ℝ] Eu n => L w) hc).symm
      have hq_d : ∀ w : Eu n, fderiv ℝ A.q (A.e.1 x) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x w) = 0 := fun w => by
        have hq_def : A.q = id - A.e.1 ∘ A.ρ := by funext z; rfl
        have hd_eρ : DifferentiableAt ℝ (A.e.1 ∘ A.ρ) (A.e.1 x) :=
          ((A.e.2.1.comp_contMDiffOn A.smooth).contMDiffAt
            (A.isOpen.mem_nhds hxO)).mdifferentiableAt (by simp) |>.differentiableAt
        rw [hq_def, fderiv_sub differentiableAt_id hd_eρ]
        have hc : fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 x) =
            (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x).comp (A.dρ (A.e.1 x)) := by
          have hmf : mfderiv (𝓡 A.N) (𝓡 A.N) (A.e.1 ∘ A.ρ) (A.e.1 x) =
              fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 x) := mfderiv_eq_fderiv
          rw [← hmf, mfderiv_comp (A.e.1 x)
            (by rw [A.retract]; exact A.e.2.1.mdifferentiable (by simp) x) hdρ]
          rw [A.retract]; rfl
        let v_amb : Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x w
        change fderiv ℝ id (A.e.1 x) v_amb - fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 x) v_amb = 0
        rw [fderiv_id, ContinuousLinearMap.id_apply, hc]
        exact sub_eq_zero.mpr (by
          change v_amb = mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x (A.dρ (A.e.1 x) v_amb)
          rw [hret_d w])
      have hbil := A.bil_metric g (A.e.1 x)
        (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x w₁) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x w₂)
      rw [hbil, A.cutoff_one _ (A.range_subset ⟨x, rfl⟩), A.retract, hret_d w₁, hret_d w₂,
        hq_d w₁, hq_d w₂]
      simp
    have hnum_mat : (Matrix.of fun i j : Fin d => dotProduct (v i).ofLp ((Kmat (t, P.pt)).mulVec (v j).ofLp)) =
        gram g (Φ (t, P.pt)) fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) P.pt (b i).1 := by
      ext i j
      simp only [Matrix.of_apply, gram, Kmat]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hT : ∀ (u w : Fin A.N → ℝ),
          dotProduct u ((Dmat (t, P.pt))ᵀ.mulVec w) = dotProduct ((Dmat (t, P.pt)).mulVec u) w := by
        intro u w
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
      rw [hT, hD_mulVec (v i), hD_mulVec (v j), hG_eval, hD_apply t P.pt (b i).1,
        hD_apply t P.pt (b j).1, hmet_e]
    have hden_mat : (Matrix.of fun i j : Fin d => dotProduct (v i).ofLp ((Gmat (A.e.1 P.pt)).mulVec (v j).ofLp)) =
        gram g P.pt fun i => (b i).1 := by
      ext i j
      simp only [Matrix.of_apply, gram]
      rw [hG_eval, hmet_e]
    unfold planeJacobian
    rw [← hnum_mat, ← hden_mat]
    exact congrArg Real.sqrt hratio.symm
  -- Joint continuity of `(t, P) ↦ planeJacobian g (Φ t) P` on `ℝ × Plane n M`!
  have hjoint : Continuous (fun p : ℝ × Plane n M => planeJacobian g (fun x => Φ (p.1, x)) p.2) := by
    have hquot : Continuous (fun p : ℝ × Plane n M => Real.sqrt (num p / den p.2)) :=
      Real.continuous_sqrt.comp (hnum_cont.div (hden_cont.comp continuous_snd)
        fun p => (hden_pos_and_eq p.1 p.2).1.ne')
    refine hquot.congr fun ⟨t, P⟩ => (hden_pos_and_eq t P).2.symm
  -- Continuous integral over compact `Plane n M` with finite measure `V`!
  haveI : IsFiniteMeasure V := ⟨hV.lt_top⟩
  rw [continuous_iff_continuousAt]
  intro t₀
  have hbdd : ∃ B : ℝ, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ P : Plane n M,
      ‖planeJacobian g (fun x => Φ (t, x)) P‖ ≤ B := by
    have hcomp : IsCompact ((Icc (t₀ - 1) (t₀ + 1)) ×ˢ (univ : Set (Plane n M))) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨B, hB⟩ := (hcomp.image_of_continuousOn hjoint.norm.continuousOn).isBounded.subset_closedBall 0
    refine ⟨max B 0, fun t ht P => ?_⟩
    have hmem := hB ⟨(t, P), ⟨ht, mem_univ _⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_norm] at hmem
    exact hmem.trans (le_max_left _ _)
  rcases hbdd with ⟨B, hB⟩
  refine continuousAt_of_dominated
    (F := fun t P => planeJacobian g (fun x => Φ (t, x)) P)
    (bound := fun _ => B) ?_ ?_ (integrable_const B) ?_
  · exact Filter.Eventually.of_forall fun t =>
      (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)] with t ht
    exact Filter.Eventually.of_forall fun P => hB t ht P
  · exact Filter.Eventually.of_forall fun P =>
      (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt

/-! ### Part 0b: Core metric / varifold / chain helpers -/

/-- On a connected closed manifold, `riemDist g x y ≠ ⊤` for all `x, y : M`. -/
theorem riemDist_ne_top [ConnectedSpace M] (g : SymTensor n M) (x y : M) :
    riemDist g x y ≠ ⊤ := by
  let S : Set M := {z : M | riemDist g x z < ⊤}
  have hS_ne : S.Nonempty := ⟨x, by simp [S, riemDist_self]⟩
  have hS_open : IsOpen S := isOpen_Iio.preimage (continuous_riemDist_left g x)
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    have hball_open : IsOpen (geodesicBall g z 1) := isOpen_geodesicBall g z 1
    have hz_mem : z ∈ geodesicBall g z 1 := by simp [geodesicBall, riemDist_self]
    refine Filter.mem_of_superset (hball_open.mem_nhds hz_mem) fun w hw hlt => hz ?_
    have htri : riemDist g x z ≤ riemDist g x w + riemDist g w z := riemDist_triangle g x w z
    rw [riemDist_symm g w z] at htri
    exact lt_of_le_of_lt htri (ENNReal.add_lt_top.mpr ⟨hlt, lt_trans hw ENNReal.ofReal_lt_top⟩)
  have hS_univ : S = univ := isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left hS_ne.ne_empty
  have hy : y ∈ S := hS_univ ▸ mem_univ y
  exact hy.ne

/-- Every open neighborhood of `x` contains a geodesic ball `geodesicBall g x r` (`r > 0`). -/
theorem exists_geodesicBall_subset_of_isOpen [ConnectedSpace M]
    (g : SymTensor n M) (hg : g ∈ Met n M) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ r > 0, geodesicBall g x r ⊆ U := by
  by_cases hUc : Uᶜ.Nonempty
  · have hcl : IsCompact Uᶜ := hU.isClosed_compl.isCompact
    obtain ⟨y₀, hy₀, hmin⟩ := hcl.exists_isMinOn hUc (continuous_riemDist_left g x).continuousOn
    have hne : x ≠ y₀ := fun h => hy₀ (h ▸ hx)
    have hpos : 0 < riemDist g x y₀ := riemDist_pos_of_ne hg hne
    have hfin : riemDist g x y₀ ≠ ⊤ := riemDist_ne_top g x y₀
    refine ⟨(riemDist g x y₀).toReal, ENNReal.toReal_pos hpos.ne' hfin, fun y hy => ?_⟩
    by_contra hyU
    have hle := hmin hyU
    rw [geodesicBall, mem_setOf_eq, ENNReal.ofReal_toReal hfin] at hy
    exact not_lt_of_ge hle hy
  · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hUc
    exact ⟨1, one_pos, fun _ _ => hUc ▸ mem_univ _⟩

/-- If `pittsDist V W = 0` for finite varifolds `V, W`, then `V = W`. -/
theorem eq_of_pittsDist_eq_zero {V W : Measure (Plane n M)}
    (hV : V univ ≠ ⊤) (hW : W univ ≠ ⊤) (h0 : pittsDist V W = 0) : V = W := by
  have : IsFiniteMeasure V := ⟨hV.lt_top⟩
  have : IsFiniteMeasure W := ⟨hW.lt_top⟩
  let A := canonicalAmbient M
  have hopen : ∀ O : Set (Plane n M), IsOpen O → V O = W O := by
    intro O hO
    by_cases hOc : Oᶜ = ∅
    · have hOu : O = univ := compl_empty_iff.mp hOc
      rw [hOu]
      have hsub := abs_mass_sub_le_pittsDist hV hW
      rw [h0] at hsub
      have hreal : V.real univ = W.real univ := sub_eq_zero.mp (abs_nonpos_iff.mp hsub)
      exact (ENNReal.toReal_eq_toReal_iff' hV hW).mp hreal
    · have hne : (planeEmbed A '' Oᶜ).Nonempty := (Set.nonempty_iff_ne_empty.mpr hOc).image _
      have hcl : IsClosed (planeEmbed A '' Oᶜ) :=
        (hO.isClosed_compl.isCompact.image (continuous_planeEmbed A)).isClosed
      let φ : ℕ → C(Plane n M, ℝ) := fun k =>
        ⟨fun P => min 1 (((k : ℝ) + 1) * Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ)),
          continuous_const.min (continuous_const.mul
            ((Metric.continuous_infDist_pt _).comp (continuous_planeEmbed A)))⟩
      have htest : ∀ k : ℕ, IsPittsTest M (fun P => φ k P / ((k : ℝ) + 1)) := by
        intro k
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        refine ⟨fun P => ?_, fun P Q => ?_⟩
        · rw [abs_div, abs_of_pos hk]
          have hnn : 0 ≤ φ k P := le_min zero_le_one (mul_nonneg hk.le Metric.infDist_nonneg)
          rw [abs_of_nonneg hnn, div_le_one hk]
          exact (min_le_left _ _).trans (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
        · rw [← sub_div, abs_div, abs_of_pos hk, div_le_iff₀ hk]
          have hlip : |φ k P - φ k Q| ≤ ((k : ℝ) + 1) * dist (planeEmbed A P) (planeEmbed A Q) := by
            have h1 : |min (1 : ℝ) (((k : ℝ) + 1) * Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ)) -
                min (1 : ℝ) (((k : ℝ) + 1) * Metric.infDist (planeEmbed A Q) (planeEmbed A '' Oᶜ))| ≤
                |((k : ℝ) + 1) * Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ) -
                 ((k : ℝ) + 1) * Metric.infDist (planeEmbed A Q) (planeEmbed A '' Oᶜ)| :=
              abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
            rw [← mul_sub, abs_mul, abs_of_pos hk] at h1
            have h2 : |Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ) -
                Metric.infDist (planeEmbed A Q) (planeEmbed A '' Oᶜ)| ≤
                dist (planeEmbed A P) (planeEmbed A Q) := by
              simpa [Real.dist_eq] using
                (Metric.lipschitz_infDist_pt (planeEmbed A '' Oᶜ)).dist_le_mul
                  (planeEmbed A P) (planeEmbed A Q)
            exact h1.trans (mul_le_mul_of_nonneg_left h2 hk.le)
          have hdist_le : dist (planeEmbed A P) (planeEmbed A Q) ≤ planeDist0 M P Q := by
            rw [Prod.dist_eq]
            exact max_le_add_of_nonneg dist_nonneg dist_nonneg
          calc |φ k P - φ k Q|
              ≤ ((k : ℝ) + 1) * dist (planeEmbed A P) (planeEmbed A Q) := hlip
            _ ≤ ((k : ℝ) + 1) * planeDist0 M P Q := mul_le_mul_of_nonneg_left hdist_le hk.le
            _ = planeDist0 M P Q * ((k : ℝ) + 1) := mul_comm _ _
      have heq_k : ∀ k : ℕ, ∫ P, φ k P ∂V = ∫ P, φ k P ∂W := fun k => by
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1 := abs_integral_sub_le_pittsDist hV hW (htest k)
        rw [h0] at h1
        have h2 : ∫ P, (φ k P / ((k : ℝ) + 1)) ∂V = ∫ P, (φ k P / ((k : ℝ) + 1)) ∂W :=
          sub_eq_zero.mp (abs_nonpos_iff.mp h1)
        simp_rw [div_eq_mul_inv, integral_mul_const] at h2
        exact mul_right_cancel₀ (inv_ne_zero hk.ne') h2
      have hlim_pt : ∀ P : Plane n M, Tendsto (fun k => φ k P) atTop
          (𝓝 (O.indicator (fun _ => (1 : ℝ)) P)) := by
        intro P
        by_cases hP : P ∈ O
        · rw [Set.indicator_of_mem hP]
          have hnot : planeEmbed A P ∉ planeEmbed A '' Oᶜ := by
            rintro ⟨Q, hQ, hPQ⟩; exact hQ (planeEmbed_injective A hPQ ▸ hP)
          have hd_pos : 0 < Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ) :=
            (hcl.notMem_iff_infDist_pos hne).mp hnot
          have hev : ∀ᶠ k : ℕ in atTop, φ k P = 1 := by
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ))
            refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
            have h1 : 1 / Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ) < (k : ℝ) + 1 :=
              lt_of_lt_of_le hN (by exact_mod_cast (Nat.le_succ_of_le hk))
            rw [div_lt_iff₀ hd_pos] at h1
            exact min_eq_left (by linarith)
          exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
        · rw [Set.indicator_of_notMem hP]
          have h0d : Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ) = 0 :=
            Metric.infDist_zero_of_mem ⟨P, hP, rfl⟩
          have hev : ∀ k, φ k P = 0 := fun k => by
            change min 1 (((k : ℝ) + 1) * Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ)) = 0
            rw [h0d, mul_zero, min_eq_right zero_le_one]
          simp_rw [hev]; exact tendsto_const_nhds
      have hbd : ∀ k P, ‖φ k P‖ ≤ 1 := fun k P => by
        rw [Real.norm_eq_abs]
        change |min 1 (((k : ℝ) + 1) * Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ))| ≤ 1
        rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg))]
        exact min_le_left _ _
      have hV_lim : Tendsto (fun k => ∫ P, φ k P ∂V) atTop (𝓝 (V.real O)) := by
        have h := tendsto_integral_of_dominated_convergence (μ := V) (fun _ => (1 : ℝ))
          (fun k => (φ k).continuous.aestronglyMeasurable) (integrable_const (μ := V) 1)
          (fun k => Eventually.of_forall (hbd k)) (Eventually.of_forall hlim_pt)
        simpa [integral_indicator_const _ hO.measurableSet] using h
      have hW_lim : Tendsto (fun k => ∫ P, φ k P ∂W) atTop (𝓝 (W.real O)) := by
        have h := tendsto_integral_of_dominated_convergence (μ := W) (fun _ => (1 : ℝ))
          (fun k => (φ k).continuous.aestronglyMeasurable) (integrable_const (μ := W) 1)
          (fun k => Eventually.of_forall (hbd k)) (Eventually.of_forall hlim_pt)
        simpa [integral_indicator_const _ hO.measurableSet] using h
      have hreal : V.real O = W.real O := by
        simp_rw [heq_k] at hV_lim
        exact tendsto_nhds_unique hV_lim hW_lim
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top V O) (measure_ne_top W O)).mp hreal
  exact MeasureTheory.ext_of_generate_finite {O : Set (Plane n M) | IsOpen O}
    BorelSpace.measurable_eq isPiSystem_isOpen hopen (hopen univ isOpen_univ)

/-- Convergence in `pittsDist` implies weak-* varifold convergence (`VarifoldTendsto`). -/
theorem varifoldTendsto_of_pittsDist_tendsto {V : ℕ → Measure (Plane n M)} {W : Measure (Plane n M)}
    (hVfin : ∀ j, V j univ ≠ ⊤) (hWfin : W univ ≠ ⊤)
    (hpitts : Tendsto (fun j => pittsDist (V j) W) atTop (𝓝 0)) :
    VarifoldTendsto V W := by
  -- First, masses are uniformly bounded (since `|(V j).real univ - W.real univ| ≤ pittsDist (V j) W → 0`):
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpitts (Iio_mem_nhds one_pos))
  let A : ℝ := max (W.real univ + 1) (Finset.sup' (Finset.range (N₀ + 1)) ⟨0, by simp⟩ fun j => (V j).real univ)
  have hVle : ∀ j, (V j).real univ ≤ A := fun j => by
    by_cases hj : j < N₀ + 1
    · exact (Finset.le_sup' (f := fun k => (V k).real univ) (Finset.mem_range.mpr hj)).trans (le_max_right _ _)
    · have hge : N₀ ≤ j := by omega
      have h1 := (abs_mass_sub_le_pittsDist (hVfin j) hWfin).trans_lt (hN₀ j hge)
      have h2 := (le_abs_self _).trans h1.le
      linarith [le_max_left (W.real univ + 1)
        (Finset.sup' (Finset.range (N₀ + 1)) ⟨0, by simp⟩ fun j => (V j).real univ)]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hex : ∀ k : ℕ, ∃ j ≥ k, ε ≤ dist (∫ P, f P ∂(V j)) (∫ P, f P ∂W) := fun k => by
    have := (Filter.frequently_atTop.mp hnot) k
    rcases this with ⟨j, hjk, hj⟩
    exact ⟨j, hjk, not_lt.mp hj⟩
  -- Build a strictly increasing subsequence `φ` with `dist ≥ ε`:
  let next : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev => (hex (prev + 1)).choose
  have hnext_mono : StrictMono next := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (hex (next k + 1)).choose_spec.1
  have hnext_ge : ∀ k, ε ≤ dist (∫ P, f P ∂(V (next k))) (∫ P, f P ∂W) := fun k => by
    cases k with
    | zero => exact (hex 0).choose_spec.2
    | succ k => exact (hex (next k + 1)).choose_spec.2
  obtain ⟨ψ, W', hψ_mono, hW'fin, _, hW'tend⟩ :=
    varifold_seqCompact_of_mass_le (V := fun k => V (next k)) (A := A)
      (fun k => hVfin (next k)) (fun k => hVle (next k))
  have hp1 := tendsto_pittsDist_of_varifoldTendsto (fun k => hVfin (next (ψ k))) hW'fin hW'tend
  have hp2 := hpitts.comp (hnext_mono.comp hψ_mono).tendsto_atTop
  have hW'_eq : W' = W := by
    refine eq_of_pittsDist_eq_zero hW'fin hWfin (le_antisymm ?_ (pittsDist_nonneg hW'fin hWfin))
    refine le_of_forall_pos_le_add fun η hη => ?_
    rw [zero_add]
    obtain ⟨k, hk1, hk2⟩ := ((hp1.eventually (Iio_mem_nhds (half_pos hη))).and
      (hp2.eventually (Iio_mem_nhds (half_pos hη)))).exists
    have htri := pittsDist_triangle hW'fin (hVfin (next (ψ k))) hWfin
    rw [pittsDist_symm W' (V (next (ψ k)))] at htri
    have hk1' : pittsDist (V (next (ψ k))) W' < η / 2 := hk1
    have hk2' : pittsDist (V (next (ψ k))) W < η / 2 := hk2
    linarith
  rw [hW'_eq] at hW'tend
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp (hW'tend f)) ε hε).exists
  exact not_lt.mpr (hnext_ge (ψ k)) hk

/-- General Borel version of `RectChain.restrict_compl_eq_zero_of_support_subset`: works for any
Borel set `B ⊆ M` (not just open sets), using second-countability of `M`. -/
private theorem rectChain_restrict_compl_eq_zero_of_support_subset
    (g : SymTensor n M) (hg : g ∈ Met n M)
    (S : RectChain m M) {B : Set M} (hB : MeasurableSet[borel M] B) (hsub : S.support ⊆ B) :
    S.restrict Bᶜ hB.compl = 0 := by
  refine RectChain.eq_zero_of_mass_eq_zero hg ?_
  rw [RectChain.mass_restrict_eq_varifold]
  have hmiss : ∀ x ∈ Bᶜ, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      (S.varifold g hg) (Plane.pt ⁻¹' O) = 0 := by
    intro x hx
    have hnot : x ∉ S.support := fun hxs => hx (hsub hxs)
    simp only [RectChain.support, mem_ofPred_eq, not_forall, not_lt] at hnot
    obtain ⟨O, hO, hxO, g', hg', h0'⟩ := hnot
    have h0_eq : (S.restrict O hO.measurableSet).mass g' hg' = 0 := le_antisymm h0' bot_le
    have hchain0 : S.restrict O hO.measurableSet = 0 := RectChain.eq_zero_of_mass_eq_zero hg' h0_eq
    have hmass0 : (S.restrict O hO.measurableSet).mass g hg = 0 := by
      rw [hchain0, RectChain.mass_zero]
    rw [RectChain.mass_restrict_eq_varifold] at hmass0
    exact ⟨O, hO, hxO, hmass0⟩
  choose O hO_open hxO hO_zero using fun x : {y : M // y ∈ Bᶜ} => hmiss x.1 x.2
  haveI : SecondCountableTopology M :=
    ((canonicalAmbient M).e.2.1.continuous.isClosedEmbedding
      (canonicalAmbient M).e.2.2.1).isInducing.secondCountableTopology
  obtain ⟨t, ht_cnt, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable O hO_open
  have hcov : Bᶜ ⊆ ⋃ x ∈ t, O x := by
    rw [ht_cov]
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxO ⟨y, hy⟩⟩
  have hpre : Plane.pt (n := n) (M := M) ⁻¹' Bᶜ ⊆ ⋃ x ∈ t, Plane.pt ⁻¹' O x := by
    intro P hP
    rcases mem_iUnion₂.mp (hcov hP) with ⟨x, hx, hPx⟩
    exact mem_iUnion₂.mpr ⟨x, hx, hPx⟩
  exact measure_mono_null hpre ((measure_biUnion_null_iff ht_cnt).mpr fun x _ => hO_zero x)

private theorem rectChain_restrict_add_compl (S : RectChain m M)
    {B : Set M} (hB : MeasurableSet[borel M] B) :
    S.restrict B hB + S.restrict Bᶜ hB.compl = S := by
  induction S using Quotient.ind with
  | _ R =>
    refine Quotient.sound fun g' _ => ?_
    change ((R.restrict B hB).symmDiff (R.restrict Bᶜ hB.compl)).varifold g' = R.varifold g'
    rw [RectRep.varifold_symmDiff, RectRep.varifold_restrict, RectRep.varifold_restrict,
      RectRep.varifold_restrict, RectRep.varifold_restrict]
    have hBm : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' B) :=
      continuous_plane_pt.measurable hB
    have hsub1 : (R.restrict B hB).carrier ⊆ B := fun x hx => by
      rcases mem_iUnion.mp hx with ⟨j, y, hy, rfl⟩; exact hy.2
    have hsub2 : (R.restrict Bᶜ hB.compl).carrier ⊆ Bᶜ := fun x hx => by
      rcases mem_iUnion.mp hx with ⟨j, y, hy, rfl⟩; exact hy.2
    have h1 : (Plane.pt (n := n) (M := M) ⁻¹' B) ∩
        (Plane.pt (n := n) (M := M) ⁻¹' (R.restrict Bᶜ hB.compl).carrierᶜ) =
        Plane.pt ⁻¹' B :=
      inter_eq_left.mpr fun P hP hmem => hsub2 hmem hP
    have h2 : (Plane.pt (n := n) (M := M) ⁻¹' Bᶜ) ∩
        (Plane.pt (n := n) (M := M) ⁻¹' (R.restrict B hB).carrierᶜ) =
        Plane.pt ⁻¹' Bᶜ :=
      inter_eq_left.mpr fun P hP hmem => hP (hsub1 hmem)
    rw [Measure.restrict_restrict (continuous_plane_pt.measurable
        (R.restrict Bᶜ hB.compl).measurableSet_carrier.compl),
      Measure.restrict_restrict (continuous_plane_pt.measurable
        (R.restrict B hB).measurableSet_carrier.compl),
      inter_comm _ (Plane.pt ⁻¹' B), h1,
      inter_comm _ (Plane.pt ⁻¹' Bᶜ), h2]
    simpa [preimage_compl] using Measure.restrict_add_restrict_compl (μ := R.varifold g') hBm

private theorem rectChain_restrict_union {k : ℕ} (S : RectChain k M)
    {A B : Set M} (hA : MeasurableSet[borel M] A) (hB : MeasurableSet[borel M] B) :
    S.restrict (A ∪ B) (hA.union hB) = S.restrict A hA + (S.restrict Aᶜ hA.compl).restrict B hB := by
  have h1 : S.restrict (A ∪ B) (hA.union hB) =
      (S.restrict (A ∪ B) (hA.union hB)).restrict A hA +
        (S.restrict (A ∪ B) (hA.union hB)).restrict Aᶜ hA.compl :=
    (rectChain_restrict_add_compl (S.restrict (A ∪ B) (hA.union hB)) hA).symm
  rw [h1, RectChain.restrict_restrict, RectChain.restrict_restrict, RectChain.restrict_restrict]
  have hAB1 : (A ∪ B) ∩ A = A := union_inter_cancel_left
  have hAB2 : (A ∪ B) ∩ Aᶜ = Aᶜ ∩ B := by ext z; simp; tauto
  congr 1
  · refine RectChain.eq_of_varifold_eq fun g' hg' => ?_
    rw [RectChain.varifold_restrict, RectChain.varifold_restrict, hAB1]
  · refine RectChain.eq_of_varifold_eq fun g' hg' => ?_
    rw [RectChain.varifold_restrict, RectChain.varifold_restrict, hAB2]

/-! ### Part 1: Finite-chain combinators & `Lemma 4.4` (`flowsteps`) -/

/-- Reverse a finite chain `seq : Fin (q + 1) → Mod2Cycle m M`, preserving support, step mass,
and total mass bounds. -/
private theorem chain_reverse (g : SymTensor n M) (hg : g ∈ Met n M)
    {U : Set M} {R : Mod2Cycle m M} {δ B : ℝ} {q : ℕ}
    (seq : Fin (q + 1) → Mod2Cycle m M)
    (hsupp : ∀ i, ((seq i).1 - R.1).support ⊆ U)
    (hstep : ∀ i : Fin q, (((seq i.succ).1 - (seq i.castSucc).1).mass g hg).toReal ≤ δ)
    (hmass : ∀ i, ((seq i).mass g hg).toReal ≤ B) :
    ∃ seq' : Fin (q + 1) → Mod2Cycle m M,
      seq' 0 = seq ⟨q, Nat.lt_succ_self q⟩ ∧
      seq' ⟨q, Nat.lt_succ_self q⟩ = seq 0 ∧
      (∀ i, ((seq' i).1 - R.1).support ⊆ U) ∧
      (∀ i : Fin q, (((seq' i.succ).1 - (seq' i.castSucc).1).mass g hg).toReal ≤ δ) ∧
      (∀ i, ((seq' i).mass g hg).toReal ≤ B) := by
  let seq' : Fin (q + 1) → Mod2Cycle m M := fun i => seq ⟨q - i.1, by omega⟩
  refine ⟨seq', ?_, ?_, fun i => hsupp _, fun i => ?_, fun i => hmass _⟩
  · simp [seq']
  · simp [seq']
  · let j : Fin q := ⟨q - 1 - i.1, by omega⟩
    have h1 : seq' i.succ = seq j.castSucc := by
      simp only [seq', j]; congr 1; ext; dsimp; omega
    have h2 : seq' i.castSucc = seq j.succ := by
      simp only [seq', j]; congr 1; ext; dsimp; omega
    rw [h1, h2, RectChain.sub_eq_add, RectChain.add_comm, ← RectChain.sub_eq_add]
    exact hstep j

/-- Concatenate two finite chains sharing an endpoint, preserving support, step mass, and
total mass bounds. -/
private theorem chain_concat (g : SymTensor n M) (hg : g ∈ Met n M)
    {U : Set M} {R : Mod2Cycle m M} {δ B : ℝ} {q₁ q₂ : ℕ}
    (seq₁ : Fin (q₁ + 1) → Mod2Cycle m M) (seq₂ : Fin (q₂ + 1) → Mod2Cycle m M)
    (hjoin : seq₁ ⟨q₁, Nat.lt_succ_self q₁⟩ = seq₂ 0)
    (hsupp₁ : ∀ i, ((seq₁ i).1 - R.1).support ⊆ U)
    (hsupp₂ : ∀ i, ((seq₂ i).1 - R.1).support ⊆ U)
    (hstep₁ : ∀ i : Fin q₁, (((seq₁ i.succ).1 - (seq₁ i.castSucc).1).mass g hg).toReal ≤ δ)
    (hstep₂ : ∀ i : Fin q₂, (((seq₂ i.succ).1 - (seq₂ i.castSucc).1).mass g hg).toReal ≤ δ)
    (hmass₁ : ∀ i, ((seq₁ i).mass g hg).toReal ≤ B)
    (hmass₂ : ∀ i, ((seq₂ i).mass g hg).toReal ≤ B) :
    ∃ seq : Fin (q₁ + q₂ + 1) → Mod2Cycle m M,
      seq 0 = seq₁ 0 ∧
      seq ⟨q₁ + q₂, Nat.lt_succ_self _⟩ = seq₂ ⟨q₂, Nat.lt_succ_self q₂⟩ ∧
      (∀ i, ((seq i).1 - R.1).support ⊆ U) ∧
      (∀ i : Fin (q₁ + q₂), (((seq i.succ).1 - (seq i.castSucc).1).mass g hg).toReal ≤ δ) ∧
      (∀ i, ((seq i).mass g hg).toReal ≤ B) := by
  let seq : Fin (q₁ + q₂ + 1) → Mod2Cycle m M := fun i =>
    if h : i.1 ≤ q₁ then seq₁ ⟨i.1, by omega⟩ else seq₂ ⟨i.1 - q₁, by omega⟩
  refine ⟨seq, ?_, ?_, ?_, ?_, ?_⟩
  · simp [seq]
  · dsimp only [seq]
    by_cases h : q₁ + q₂ ≤ q₁
    · have hq₂ : q₂ = 0 := by omega
      subst hq₂; simpa using hjoin
    · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
  · intro i
    dsimp only [seq]; split_ifs
    · exact hsupp₁ _
    · exact hsupp₂ _
  · intro i
    dsimp only [seq]
    by_cases h1 : i.1 + 1 ≤ q₁
    · have h0 : i.1 ≤ q₁ := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, h1, h0, ↓reduceDIte]
      exact hstep₁ ⟨i.1, by omega⟩
    · by_cases h0 : i.1 ≤ q₁
      · have hi : i.1 = q₁ := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, h1, h0, ↓reduceDIte]
        have heq1 : (⟨i.1, by omega⟩ : Fin (q₁ + 1)) = ⟨q₁, Nat.lt_succ_self q₁⟩ := Fin.ext hi
        have heq2 : (⟨i.1 + 1 - q₁, by omega⟩ : Fin (q₂ + 1)) = (⟨0, by omega⟩ : Fin q₂).succ := by
          ext; dsimp; omega
        rw [heq1, hjoin, heq2]
        exact hstep₂ ⟨0, by omega⟩
      · simp only [Fin.val_succ, Fin.val_castSucc, h1, h0, ↓reduceDIte]
        let j : Fin q₂ := ⟨i.1 - q₁, by omega⟩
        have heq1 : (⟨i.1 + 1 - q₁, by omega⟩ : Fin (q₂ + 1)) = j.succ := by ext; dsimp [j]; omega
        have heq2 : (⟨i.1 - q₁, by omega⟩ : Fin (q₂ + 1)) = j.castSucc := rfl
        rw [heq1, heq2]
        exact hstep₂ j
  · intro i
    dsimp only [seq]; split_ifs
    · exact hmass₁ _
    · exact hmass₂ _

/-- Inductive slicing of `Q` (`∂Q = T`) across `N` geodesic balls `B(x_j, s_j)` with
`s_j ∈ (a_j, b_j)`, yielding cumulative open unions `G_j = ⋃_{i ≤ j} B(x_i, s_i)` and
boundary slices `L_j` with `∂(Q ⌞ G_j) = T ⌞ G_j + L_j`, `spt(L_j) ⊆ ⋃_{i ≤ j} S(x_i, s_i)`,
and `M(L_j) ≤ ∑_{i ≤ j} (M(Q) / (b_i - a_i) + η)` for the chosen `η > 0`. -/
private theorem inductive_ball_slice
    (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) [ConnectedSpace M]
    (hSlice : FedererCoareaSlicing n m M)
    (g : SymTensor n M) (hg : g ∈ Met n M)
    (Q : RectChain (m + 1) M) (T : RectChain m M) (hQT : IsMod2Boundary Q T)
    (N : ℕ) (x : Fin N → M) (a b : Fin N → ℝ)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) (η : ℝ) (hη : 0 < η) :
    ∃ (s : Fin N → ℝ) (L : Fin N → RectChain m M),
      (∀ i, s i ∈ Ioo (a i) (b i)) ∧
      (∀ (j : Fin N) (hGj : MeasurableSet[borel M]
          (⋃ i : Fin N, ⋃ _ : i.1 ≤ j.1, geodesicBall g (x i) (s i))),
        IsMod2Boundary (Q.restrict (⋃ i : Fin N, ⋃ _ : i.1 ≤ j.1, geodesicBall g (x i) (s i)) hGj)
          (T.restrict (⋃ i : Fin N, ⋃ _ : i.1 ≤ j.1, geodesicBall g (x i) (s i)) hGj + L j)) ∧
      (∀ j : Fin N, (L j).support ⊆
        ⋃ i : Fin N, ⋃ _ : i.1 ≤ j.1, {y : M | riemDist g (x i) y = ENNReal.ofReal (s i)}) ∧
      (∀ j : Fin N, ((L j).mass g hg).toReal ≤
        ∑ i : Fin N with i.1 ≤ j.1, ((Q.mass g hg).toReal / (b i - a i) + η)) := by
  induction N with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ N ih =>
    -- Apply induction hypothesis to the first `N` balls!
    obtain ⟨s₀, L₀, hs₀, hbdry₀, hsupp₀, hmass₀⟩ :=
      ih (fun i => x i.castSucc) (fun i => a i.castSucc) (fun i => b i.castSucc)
        (fun i => ha i.castSucc) (fun i => hab i.castSucc)
    -- Define the union `Gprev` of the first `N` balls (empty if `N = 0`).
    let Gprev : Set M := ⋃ i : Fin N, geodesicBall g (x i.castSucc) (s₀ i)
    have hGprev_open : IsOpen Gprev := isOpen_iUnion fun i => isOpen_geodesicBall g _ _
    have hGprev_meas : MeasurableSet[borel M] Gprev := hGprev_open.measurableSet
    let Lprev : RectChain m M :=
      if hN : N = 0 then 0 else L₀ ⟨N - 1, by omega⟩
    have hGprev_eq : ∀ hN : N ≠ 0,
        Gprev = ⋃ i : Fin N, ⋃ _ : i.1 ≤ (⟨N - 1, by omega⟩ : Fin N).1,
          geodesicBall g (x i.castSucc) (s₀ i) := by
      intro hN
      ext y; simp only [Gprev, mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, by omega, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
    have hbdry_prev : IsMod2Boundary (Q.restrict Gprev hGprev_meas)
        (T.restrict Gprev hGprev_meas + Lprev) := by
      by_cases hN : N = 0
      · subst hN
        have hGempty : Gprev = ∅ := by simp [Gprev]
        have hQ0 : Q.restrict Gprev hGprev_meas = 0 := by
          apply RectChain.eq_zero_of_mass_eq_zero hg
          rw [RectChain.mass_restrict_eq_varifold, hGempty]; simp
        have hT0 : T.restrict Gprev hGprev_meas = 0 := by
          apply RectChain.eq_zero_of_mass_eq_zero hg
          rw [RectChain.mass_restrict_eq_varifold, hGempty]; simp
        simp only [Lprev, ↓reduceDIte, hQ0, hT0, RectChain.add_zero]
        let A := canonicalAmbient M
        refine ⟨IntRectCurrent.zero A (m + 1), IntRectCurrent.zero A m, IntRectCurrent.zero A m,
          ?_, ?_, fun η => by simp [IntRectCurrent.eval, IntRectCurrent.zero],
          fun _ => ⟨IntRectCurrent.zero A (m - 1), fun α => by simp [IntRectCurrent.eval, IntRectCurrent.zero]⟩⟩
        · refine ⟨RectRep.zero (m + 1) M, rfl, fun g' _ => ?_⟩
          have h1 : (RectRep.zero (m + 1) M).carrier = ∅ := by simp [RectRep.carrier, RectRep.zero]
          have h2 : (IntRectCurrent.zero A (m + 1)).oddCarrier = ∅ :=
            IntRectCurrent.oddCarrier_eq_empty_of_theta_zero _ fun _ => rfl
          rw [h1, h2, symmDiff_self]
          exact hausdorffArea_empty _ _
        · refine ⟨RectRep.zero m M, rfl, fun g' _ => ?_⟩
          have h1 : (RectRep.zero m M).carrier = ∅ := by simp [RectRep.carrier, RectRep.zero]
          have h2 : (IntRectCurrent.zero A m).oddCarrier = ∅ :=
            IntRectCurrent.oddCarrier_eq_empty_of_theta_zero _ fun _ => rfl
          rw [h1, h2, symmDiff_self]
          exact hausdorffArea_empty _ _
      · simp only [Lprev, hN, ↓reduceDIte]
        have h1 := hbdry₀ ⟨N - 1, by omega⟩ (by rw [← hGprev_eq hN]; exact hGprev_meas)
        convert h1 using 1
        · congr 1; exact hGprev_eq hN
        · congr 2; exact hGprev_eq hN
    -- Now slice `Q' := Q.restrict Gprevᶜ` with `∂ Q' = T.restrict Gprevᶜ + Lprev` across the `N`-th ball!
    let Q' : RectChain (m + 1) M := Q.restrict Gprevᶜ hGprev_meas.compl
    let T' : RectChain m M := T.restrict Gprevᶜ hGprev_meas.compl + Lprev
    have hQ'T' : IsMod2Boundary Q' T' := by
      have hsum := IsMod2Boundary.add hQT hbdry_prev
      have hQeq : Q + Q.restrict Gprev hGprev_meas = Q' := by
        have hsp := rectChain_restrict_add_compl Q hGprev_meas
        conv_lhs => arg 1; rw [← hsp]
        rw [RectChain.add_comm (Q.restrict Gprev hGprev_meas) Q', RectChain.add_assoc,
          RectChain.add_self, RectChain.add_zero]
      have hTeq : T + (T.restrict Gprev hGprev_meas + Lprev) = T' := by
        have hsp := rectChain_restrict_add_compl T hGprev_meas
        conv_lhs => arg 1; rw [← hsp]
        rw [RectChain.add_comm (T.restrict Gprev hGprev_meas) (T.restrict Gprevᶜ hGprev_meas.compl),
          RectChain.add_assoc, ← RectChain.add_assoc (T.restrict Gprev hGprev_meas) (T.restrict Gprev hGprev_meas) Lprev,
          RectChain.add_self, RectChain.zero_add]
      rwa [hQeq, hTeq] at hsum
    obtain ⟨Lslice, hL_ae, hL_int⟩ :=
      hSlice hn hm1 hmn inferInstance g hg Q' T' hQ'T' (x (Fin.last N))
        (a (Fin.last N)) (b (Fin.last N)) (ha (Fin.last N)) (hab (Fin.last N))
    have hQ'_le : Q'.mass g hg ≤ Q.mass g hg := by
      rw [RectChain.mass_restrict_eq_varifold]
      exact measure_mono (subset_univ _)
    have hwidth_pos : 0 < b (Fin.last N) - a (Fin.last N) := sub_pos.mpr (hab (Fin.last N))
    have hex_sN : ∃ sN ∈ Ioo (a (Fin.last N)) (b (Fin.last N)),
        (∀ hBs : MeasurableSet[borel M] (geodesicBall g (x (Fin.last N)) sN),
          IsMod2Boundary (Q'.restrict (geodesicBall g (x (Fin.last N)) sN) hBs)
            (T'.restrict (geodesicBall g (x (Fin.last N)) sN) hBs + Lslice sN)) ∧
        (Lslice sN).support ⊆ {y : M | riemDist g (x (Fin.last N)) y = ENNReal.ofReal sN} ∧
        ((Lslice sN).mass g hg).toReal ≤ (Q.mass g hg).toReal / (b (Fin.last N) - a (Fin.last N)) + η := by
      by_contra hnone
      push Not at hnone
      let c_enn : ℝ≥0∞ := ENNReal.ofReal ((Q.mass g hg).toReal / (b (Fin.last N) - a (Fin.last N)) + η)
      have hge_ae : ∀ᵐ s ∂(volume.restrict (Ioo (a (Fin.last N)) (b (Fin.last N)))),
          c_enn ≤ (Lslice s).mass g hg := by
        filter_upwards [hL_ae, ae_restrict_mem measurableSet_Ioo] with s hs_ae hsI
        have hgt := hnone s hsI hs_ae.1 hs_ae.2
        rw [← ENNReal.ofReal_toReal (RectChain.mass_ne_top g hg (Lslice s))]
        exact ENNReal.ofReal_le_ofReal hgt.le
      have h1 : c_enn * volume (Ioo (a (Fin.last N)) (b (Fin.last N))) ≤ Q.mass g hg := by
        calc c_enn * volume (Ioo (a (Fin.last N)) (b (Fin.last N)))
            = ∫⁻ _ in Ioo (a (Fin.last N)) (b (Fin.last N)), c_enn := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ s in Ioo (a (Fin.last N)) (b (Fin.last N)), (Lslice s).mass g hg := lintegral_mono_ae hge_ae
          _ ≤ Q'.mass g hg := hL_int
          _ ≤ Q.mass g hg := hQ'_le
      dsimp only [c_enn] at h1
      rw [Real.volume_Ioo,
        ← ENNReal.ofReal_mul (add_nonneg (div_nonneg ENNReal.toReal_nonneg hwidth_pos.le) hη.le),
        ← ENNReal.ofReal_toReal (RectChain.mass_ne_top g hg Q)] at h1
      have hreal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
      have hmul : ((Q.mass g hg).toReal / (b (Fin.last N) - a (Fin.last N)) + η) *
          (b (Fin.last N) - a (Fin.last N)) =
          (Q.mass g hg).toReal + η * (b (Fin.last N) - a (Fin.last N)) := by
        rw [add_mul, div_mul_cancel₀ _ hwidth_pos.ne']
      rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, hmul] at hreal
      linarith [mul_pos hη hwidth_pos]
    rcases hex_sN with ⟨sN, hsN_mem, hbdry_N, hsupp_N, hmass_N⟩
    -- Define the extended arrays `s : Fin (N + 1) → ℝ` and `L : Fin (N + 1) → RectChain m M`!
    let BN : Set M := geodesicBall g (x (Fin.last N)) sN
    have hBN_meas : MeasurableSet[borel M] BN := (isOpen_geodesicBall g _ _).measurableSet
    let LN : RectChain m M := Lprev.restrict BNᶜ hBN_meas.compl + Lslice sN
    let s : Fin (N + 1) → ℝ := Fin.snoc s₀ sN
    let L : Fin (N + 1) → RectChain m M := Fin.snoc L₀ LN
    refine ⟨s, L, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [s] using hsN_mem
      · simpa [s] using hs₀ j
    · intro j
      refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · intro hGj -- At `j = Fin.last N`: `G_last = Gprev ∪ BN`, `Q ⌞ (Gprev ∪ BN) = Q ⌞ Gprev + Q' ⌞ BN`!
        have hGlast : (⋃ i : Fin (N + 1), ⋃ _ : i.1 ≤ (Fin.last N).1, geodesicBall g (x i) (s i)) =
            Gprev ∪ BN := by
          ext y
          simp only [mem_iUnion, mem_union, Gprev, BN]
          constructor
          · rintro ⟨i, _, hi⟩
            refine Fin.lastCases ?_ (fun i₀ => ?_) i hi
            · intro hlast; right; simpa [s] using hlast
            · intro hcast; left; exact ⟨i₀, by simpa [s] using hcast⟩
          · rintro (⟨i₀, hi₀⟩ | hlast)
            · exact ⟨i₀.castSucc, Nat.le_of_lt i₀.2, by simpa [s] using hi₀⟩
            · exact ⟨Fin.last N, le_rfl, by simpa [s] using hlast⟩
        have hQ_union : Q.restrict (Gprev ∪ BN) (hGprev_meas.union hBN_meas) =
            Q.restrict Gprev hGprev_meas + Q'.restrict BN hBN_meas :=
          rectChain_restrict_union Q hGprev_meas hBN_meas
        have hT_union : T.restrict (Gprev ∪ BN) (hGprev_meas.union hBN_meas) + LN =
            (T.restrict Gprev hGprev_meas + Lprev) + (T'.restrict BN hBN_meas + Lslice sN) := by
          have hT_part : T.restrict (Gprev ∪ BN) (hGprev_meas.union hBN_meas) =
              T.restrict Gprev hGprev_meas + (T.restrict Gprevᶜ hGprev_meas.compl).restrict BN hBN_meas :=
            rectChain_restrict_union T hGprev_meas hBN_meas
          have hLsplit : Lprev + Lprev.restrict BN hBN_meas = Lprev.restrict BNᶜ hBN_meas.compl := by
            have hsp := rectChain_restrict_add_compl Lprev hBN_meas
            conv_lhs => arg 1; rw [← hsp]
            rw [RectChain.add_comm (Lprev.restrict BN hBN_meas) (Lprev.restrict BNᶜ hBN_meas.compl),
              RectChain.add_assoc, RectChain.add_self, RectChain.add_zero]
          dsimp only [T', LN]
          rw [RectChain.restrict_add, hT_part]
          -- Rearrange mod-2 sum cleanly!
          have hrearr : ∀ (a b c d e : RectChain m M),
              (a + b) + (c + d + e) = (a + c) + (b + d + e) := fun a b c d e => by
            rw [← RectChain.add_assoc, ← RectChain.add_assoc, ← RectChain.add_assoc,
              RectChain.add_assoc a b c, RectChain.add_comm b c, ← RectChain.add_assoc,
              RectChain.add_assoc (a + c) b d, RectChain.add_assoc (a + c) (b + d) e]
          calc (T.restrict Gprev hGprev_meas + (T.restrict Gprevᶜ hGprev_meas.compl).restrict BN hBN_meas) +
                (Lprev.restrict BNᶜ hBN_meas.compl + Lslice sN)
              = (T.restrict Gprev hGprev_meas + (T.restrict Gprevᶜ hGprev_meas.compl).restrict BN hBN_meas) +
                ((Lprev + Lprev.restrict BN hBN_meas) + Lslice sN) := by rw [hLsplit]
            _ = (T.restrict Gprev hGprev_meas + Lprev) +
                (((T.restrict Gprevᶜ hGprev_meas.compl).restrict BN hBN_meas + Lprev.restrict BN hBN_meas) + Lslice sN) :=
                hrearr _ _ _ _ _
        have hsum := IsMod2Boundary.add hbdry_prev (hbdry_N hBN_meas)
        rw [← hQ_union, ← hT_union] at hsum
        convert hsum using 1
        · congr 1
        · simp only [L, Fin.snoc_last]; congr 2
      · intro hGj -- At `j = j₀.castSucc`: matches `hbdry₀ j₀`!
        have hGcast : (⋃ i : Fin (N + 1), ⋃ _ : i.1 ≤ j₀.castSucc.1, geodesicBall g (x i) (s i)) =
            ⋃ i : Fin N, ⋃ _ : i.1 ≤ j₀.1, geodesicBall g (x i.castSucc) (s₀ i) := by
          ext y
          simp only [mem_iUnion]
          constructor
          · rintro ⟨i, hi, hy⟩
            have hlt : i.1 < N := by have := j₀.2; simp only [Fin.val_castSucc] at hi; omega
            refine ⟨⟨i.1, hlt⟩, hi, ?_⟩
            have hxe : x (⟨i.1, hlt⟩ : Fin N).castSucc = x i := congrArg x (Fin.ext rfl)
            have hsnoc : s i = s₀ ⟨i.1, hlt⟩ := by
              dsimp only [s, Fin.snoc]
              rw [dif_pos hlt]
              rfl
            rw [hxe, ← hsnoc]
            exact hy
          · rintro ⟨i, hi, hy⟩
            exact ⟨i.castSucc, hi, by simpa [s] using hy⟩
        have h1 := hbdry₀ j₀ (by rw [← hGcast]; exact hGj)
        convert h1 using 1
        · congr 1
        · simp only [L, Fin.snoc_castSucc]; congr 2
    · intro j
      refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · simp only [L, Fin.snoc_last]
        refine (RectChain.support_add_subset _ _).trans (union_subset ?_ ?_)
        · refine (RectChain.support_restrict_subset_self _ _).trans ?_
          by_cases hN : N = 0
          · simp [Lprev, hN, RectChain.support_zero_eq_empty]
          · simp only [Lprev, hN, ↓reduceDIte]
            refine (hsupp₀ ⟨N - 1, by omega⟩).trans ?_
            intro y hy
            rcases mem_iUnion.mp hy with ⟨i₀, hy⟩
            rcases mem_iUnion.mp hy with ⟨_, hy⟩
            exact mem_iUnion.mpr ⟨i₀.castSucc, mem_iUnion.mpr ⟨Nat.le_of_lt i₀.2, by simpa [s] using hy⟩⟩
        · refine hsupp_N.trans ?_
          intro y hy
          exact mem_iUnion.mpr ⟨Fin.last N, mem_iUnion.mpr ⟨le_rfl, by simpa [s] using hy⟩⟩
      · simp only [L, Fin.snoc_castSucc]
        refine (hsupp₀ j₀).trans ?_
        intro y hy
        rcases mem_iUnion.mp hy with ⟨i₀, hy⟩
        rcases mem_iUnion.mp hy with ⟨hi₀, hy⟩
        exact mem_iUnion.mpr ⟨i₀.castSucc, mem_iUnion.mpr ⟨hi₀, by simpa [s] using hy⟩⟩
    · intro j
      refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · simp only [L, Fin.snoc_last]
        have hadd := RectChain.mass_add_le g hg (Lprev.restrict BNᶜ hBN_meas.compl) (Lslice sN)
        have hadd_r : ((LN).mass g hg).toReal ≤
            ((Lprev.restrict BNᶜ hBN_meas.compl).mass g hg).toReal + ((Lslice sN).mass g hg).toReal := by
          have h1 := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩) hadd
          rwa [ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)] at h1
        have hLprev_r : ((Lprev.restrict BNᶜ hBN_meas.compl).mass g hg).toReal ≤ (Lprev.mass g hg).toReal := by
          refine ENNReal.toReal_mono (RectChain.mass_ne_top g hg Lprev) ?_
          rw [RectChain.mass_restrict_eq_varifold]; exact measure_mono (subset_univ _)
        have hsum_split : (∑ i : Fin (N + 1) with i.1 ≤ (Fin.last N).1,
            ((Q.mass g hg).toReal / (b i - a i) + η)) =
            (∑ i : Fin N, ((Q.mass g hg).toReal / (b i.castSucc - a i.castSucc) + η)) +
            ((Q.mass g hg).toReal / (b (Fin.last N) - a (Fin.last N)) + η) := by
          have hall : (Finset.univ.filter fun i : Fin (N + 1) => i.1 ≤ (Fin.last N).1) = Finset.univ := by
            ext i; simp [Fin.is_le]
          rw [hall, Fin.sum_univ_castSucc]
        rw [hsum_split]
        have hLprev_le : (Lprev.mass g hg).toReal ≤
            ∑ i : Fin N, ((Q.mass g hg).toReal / (b i.castSucc - a i.castSucc) + η) := by
          by_cases hN : N = 0
          · subst hN; simp [Lprev, RectChain.mass_zero]
          · simp only [Lprev, hN, ↓reduceDIte]
            have h1 := hmass₀ ⟨N - 1, by omega⟩
            have hall : (Finset.univ.filter fun i : Fin N => i.1 ≤ N - 1) = Finset.univ := by
              ext i; simp; omega
            simpa [hall] using h1
        linarith
      · simp only [L, Fin.snoc_castSucc]
        have hsum_eq : (∑ i : Fin (N + 1) with i.1 ≤ j₀.castSucc.1,
            ((Q.mass g hg).toReal / (b i - a i) + η)) =
            ∑ i : Fin N with i.1 ≤ j₀.1,
              ((Q.mass g hg).toReal / (b i.castSucc - a i.castSucc) + η) := by
          symm
          refine Finset.sum_nbij (fun i : Fin N => i.castSucc) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi ⊢; exact hi
          · intro _ _ _ _ h; exact Fin.castSucc_injective N h
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi
            have hlt : i.1 < N := by have := j₀.2; have : i.1 ≤ j₀.1 := hi; omega
            exact ⟨⟨i.1, hlt⟩, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi, Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hsum_eq]
        exact hmass₀ j₀

/-- A boundary of the zero filling vanishes. Apply the Pitts convergence criterion
to the constant zero sequence with the proposed boundary as its flat limit. -/
theorem IsMod2Boundary.eq_zero_of_zero
    (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) [ConnectedSpace M]
    (hPitts : PittsVarifoldConvergence n m M) (g : SymTensor n M) (hg : g ∈ Met n M)
    {T : RectChain m M} (h : IsMod2Boundary 0 T) : T = 0 := by
  let S : Mod2Cycle m M := ⟨T, h.isMod2Cycle⟩
  have hflat : Mod2Cycle.flatDist g hg 0 S = 0 := by
    refine le_antisymm ?_ bot_le
    unfold Mod2Cycle.flatDist
    refine iInf_le_of_le (0 : RectChain m M)
      (iInf_le_of_le (0 : RectChain (m + 1) M) (iInf_le_of_le ?_ ?_))
    · change IsMod2Boundary 0 ((0 : RectChain m M) + T + 0)
      rwa [RectChain.zero_add, RectChain.add_zero]
    · simp [RectChain.mass_zero]
  have hlim := hPitts hn hm1 hmn inferInstance g hg (fun _ => 0) S
    (by simpa only [hflat, ENNReal.toReal_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    (by
      intro ε hε
      refine Eventually.of_forall fun _ => ?_
      change ((0 : RectChain m M).mass g hg).toReal ≤ (T.mass g hg).toReal + ε
      rw [RectChain.mass_zero, ENNReal.toReal_zero]
      exact add_nonneg ENNReal.toReal_nonneg hε.le)
  have hdist : pittsDist ((0 : RectChain m M).varifold g hg) (T.varifold g hg) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have heq := eq_of_pittsDist_eq_zero (RectChain.varifold_univ_ne_top g hg 0)
    (RectChain.varifold_univ_ne_top g hg T) hdist
  apply RectChain.eq_zero_of_mass_eq_zero hg
  change (T.varifold g hg) univ = 0
  rw [← heq, RectChain.varifold_zero]
  rfl

/-- A mod-two boundary is supported on the support of the filling.
Slice in a ball on which the filling vanishes. The boundary in the open ball
then agrees with a chain supported on the sphere. -/
theorem IsMod2Boundary.support_subset
    (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) [ConnectedSpace M]
    (hSlice : FedererCoareaSlicing n m M) (hPitts : PittsVarifoldConvergence n m M)
    (g : SymTensor n M) (hg : g ∈ Met n M)
    {Q : RectChain (m + 1) M} {T : RectChain m M} (h : IsMod2Boundary Q T) :
    T.support ⊆ Q.support := by
  intro x hx
  by_contra hnot
  simp only [RectChain.support, mem_ofPred_eq, not_forall, not_lt] at hnot
  obtain ⟨O, hO, hxO, g', hg', hzero⟩ := hnot
  have hQ : (Q.restrict O hO.measurableSet).mass g' hg' = 0 := le_antisymm hzero bot_le
  rw [RectChain.mass_restrict_eq_varifold] at hQ
  obtain ⟨r, hr, hrO⟩ := exists_geodesicBall_subset_of_isOpen g hg hO hxO
  obtain ⟨L, hL, _⟩ := hSlice hn hm1 hmn inferInstance g hg Q T h x
    (r / 2) r (half_pos hr) (half_lt_self hr)
  have : NeZero (volume.restrict (Ioo (r / 2) r)) := by
    refine ⟨fun h0 => ?_⟩
    have hvol := congrArg (fun ν : Measure ℝ => ν (Ioo (r / 2) r)) h0
    rw [Measure.restrict_apply_self, Real.volume_Ioo] at hvol
    exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < r - r / 2)).ne' hvol
  obtain ⟨s, ⟨hb, hsupp⟩, hs⟩ := (hL.and (ae_restrict_mem measurableSet_Ioo)).exists
  let B := geodesicBall g x s
  have hB : IsOpen B := isOpen_geodesicBall g x s
  have hxB : x ∈ B := by
    change riemDist g x x < ENNReal.ofReal s
    rw [riemDist_self]
    exact ENNReal.ofReal_pos.mpr ((half_pos hr).trans hs.1)
  have hBO : B ⊆ O := fun _ hy => hrO (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hs.2.le))
  have hz : Q.restrict B hB.measurableSet = 0 := by
    apply RectChain.eq_zero_of_mass_eq_zero hg'
    rw [RectChain.mass_restrict_eq_varifold]
    exact measure_mono_null (preimage_mono hBO) hQ
  have hbd := hb hB.measurableSet
  rw [hz] at hbd
  have hsum := IsMod2Boundary.eq_zero_of_zero hn hm1 hmn hPitts g hg hbd
  have heq : T.restrict B hB.measurableSet = L s := by
    calc
      _ = (T.restrict B hB.measurableSet + L s) + L s := by
        rw [RectChain.add_assoc, RectChain.add_self, RectChain.add_zero]
      _ = _ := by rw [hsum, RectChain.zero_add]
  have hmem : x ∈ (T.restrict B hB.measurableSet).support := by
    intro V hV hxV g₁ hg₁
    rw [RectChain.restrict_restrict]
    exact hx (B ∩ V) (hB.inter hV) ⟨hxB, hxV⟩ g₁ hg₁
  rw [heq] at hmem
  exact (show riemDist g x x < ENNReal.ofReal s from hxB).ne (hsupp hmem)

set_option maxHeartbeats 800000 in
/-- Lemma 4.4. The supplied family satisfies the support, boundary and Jacobian identities
globally, with mass bounds on `[0,t₀]`. If the changes and fillings are supported in a compact set
`K`, the discretization stays supported there too. Stationarity is not required. -/
theorem lemma_4_4_flowsteps
    (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) [ConnectedSpace M]
    (hSlice : FedererCoareaSlicing n m M) (hPitts : PittsVarifoldConvergence n m M)
    (g : SymTensor n M) (hg : g ∈ Met n M)
    (Φ : ℝ × M → M) (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ) (hΦ0 : ∀ x, Φ (0, x) = x)
    (hΦ_imm : ∀ t x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) x))
    (K : Set M) (hK : IsCompact K)
    (R : Mod2Cycle m M)
    (push : ℝ → Mod2Cycle m M) (Q : ℝ → ℝ → RectChain (m + 1) M) (C : ℝ)
    (hC : 0 ≤ C) (hpush0 : push 0 = R)
    (hpush_supp : ∀ t, ((push t).1 - R.1).support ⊆ K)
    (hQ_bdry : ∀ s t, IsMod2Boundary (Q s t) ((push t).1 - (push s).1))
    (hQ_supp : ∀ s t, (Q s t).support ⊆ K) (t₀ : ℝ)
    (hQ_mass : ∀ s t, s ∈ Icc 0 t₀ → t ∈ Icc 0 t₀ → ((Q s t).mass g hg).toReal ≤ C * |t - s|)
    (hpush_mass : ∀ t, ((push t).mass g hg).toReal =
      ∫ P, planeJacobian g (fun x => Φ (t, x)) P ∂(R.varifold g hg))
    (δ : ℝ) (ht₀0 : 0 ≤ t₀) (hδ : 0 < δ)
    (hmass_le : ∀ t ∈ Icc 0 t₀, ((push t).mass g hg).toReal ≤ (R.mass g hg).toReal + δ / 2) :
    ∃ (q : ℕ) (seq : Fin (q + 1) → Mod2Cycle m M),
      seq 0 = R ∧ seq ⟨q, Nat.lt_succ_self q⟩ = push t₀ ∧
      (∀ i, ((seq i).1 - R.1).support ⊆ K) ∧
      (∀ i : Fin q, (((seq i.succ).1 - (seq i.castSucc).1).mass g hg).toReal ≤ δ) ∧
      (∀ i, ((seq i).mass g hg).toReal ≤ (R.mass g hg).toReal + δ) := by
  -- Continuity of `t ↦ ((push t).mass g hg).toReal` on `ℝ`.
  have hmass_cont : Continuous (fun t : ℝ => ((push t).mass g hg).toReal) := by
    have h1 := continuous_integral_planeJacobian_flow g hg Φ hΦ hΦ_imm
      (R.varifold g hg) (RectChain.varifold_univ_ne_top g hg R.1)
    exact h1.congr fun t => (hpush_mass t).symm
  -- Helper: `pittsDist ((push τ).varifold g hg) ((push τ₀).varifold g hg) → 0` as `τ → τ₀` in `[0, t₀]`.
  have hvar_cont : ∀ τ₀ ∈ Icc 0 t₀, ∀ (τseq : ℕ → ℝ),
      (∀ k, τseq k ∈ Icc 0 t₀) → Tendsto τseq atTop (𝓝 τ₀) →
      VarifoldTendsto (fun k => (push (τseq k)).varifold g hg) ((push τ₀).varifold g hg) := by
    intro τ₀ hτ₀ τseq hτseq hlim
    have hflat0 : Tendsto (fun k => (Mod2Cycle.flatDist g hg (push (τseq k)) (push τ₀)).toReal)
        atTop (𝓝 0) := by
      have hle : ∀ k, (Mod2Cycle.flatDist g hg (push (τseq k)) (push τ₀)).toReal ≤
          C * |τseq k - τ₀| := by
        intro k
        have hbd : Mod2Cycle.flatDist g hg (push (τseq k)) (push τ₀) ≤ (Q τ₀ (τseq k)).mass g hg := by
          unfold Mod2Cycle.flatDist
          refine iInf_le_of_le (0 : RectChain m M) (iInf_le_of_le (Q τ₀ (τseq k)) (iInf_le_of_le ?_ ?_))
          · simpa [RectChain.add_zero] using hQ_bdry τ₀ (τseq k)
          · simp [RectChain.mass_zero]
        have h1 : (Mod2Cycle.flatDist g hg (push (τseq k)) (push τ₀)).toReal ≤
            ((Q τ₀ (τseq k)).mass g hg).toReal :=
          ENNReal.toReal_mono (RectChain.mass_ne_top g hg _) hbd
        exact h1.trans (hQ_mass τ₀ (τseq k) hτ₀ (hτseq k))
      refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) hle ?_
      have hsub : Tendsto (fun k => |τseq k - τ₀|) atTop (𝓝 0) := by
        simpa [sub_self, abs_zero] using (hlim.sub (tendsto_const_nhds (x := τ₀))).abs
      simpa using hsub.const_mul C
    have hmass_up : ∀ ε > 0, ∀ᶠ k in atTop,
        ((push (τseq k)).mass g hg).toReal ≤ ((push τ₀).mass g hg).toReal + ε := by
      intro ε hε
      have h1 := (hmass_cont.tendsto τ₀).comp hlim
      filter_upwards [h1 (Iio_mem_nhds (by linarith : ((push τ₀).mass g hg).toReal <
        ((push τ₀).mass g hg).toReal + ε))] with k hk
      exact le_of_lt hk
    have hpitts0 := hPitts hn hm1 hmn inferInstance g hg (fun k => push (τseq k)) (push τ₀) hflat0 hmass_up
    exact varifoldTendsto_of_pittsDist_tendsto (fun k => RectChain.varifold_univ_ne_top g hg _)
      (RectChain.varifold_univ_ne_top g hg _) hpitts0
  -- Step A: Local connectivity around every `τ₀ ∈ Icc 0 t₀`.
  have hlocal : ∀ τ₀ ∈ Icc 0 t₀, ∃ η > 0, ∀ τ ∈ Icc 0 t₀, |τ - τ₀| < η →
      ∃ (q : ℕ) (seq : Fin (q + 1) → Mod2Cycle m M),
        seq 0 = push τ₀ ∧ seq ⟨q, Nat.lt_succ_self q⟩ = push τ ∧
        (∀ i, ((seq i).1 - R.1).support ⊆ K) ∧
        (∀ i : Fin q, (((seq i.succ).1 - (seq i.castSucc).1).mass g hg).toReal ≤ δ) ∧
        (∀ i, ((seq i).mass g hg).toReal ≤ (R.mass g hg).toReal + δ) := by
    intro τ₀ hτ₀
    let R₀ := push τ₀
    let μ₀ : Measure M := varifoldWeight (R₀.varifold g hg)
    have hμ₀_fin : μ₀ univ ≠ ⊤ := by
      change (varifoldWeight (R₀.varifold g hg)) univ ≠ ⊤
      rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
      exact RectChain.varifold_univ_ne_top g hg R₀.1
    have : IsFiniteMeasure μ₀ := ⟨hμ₀_fin.lt_top⟩
    -- Choose small balls with uniformly small mass at twice the radius.
    have hex_ρ : ∀ x ∈ K, ∃ ρ > 0, μ₀.real (geodesicBall g x (2 * ρ)) ≤ δ / 16 := by
      intro x _
      have hatom : μ₀ {x} = 0 := by
        change (varifoldWeight (R₀.varifold g hg)) {x} = 0
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable (isClosed_singleton.measurableSet)]
        exact cycleWeight_singleton_eq_zero hm1 g hg R₀ x
      have hinter : (⋂ k : ℕ, geodesicBall g x (1 / ((k : ℝ) + 1))) = {x} := by
        ext y
        simp only [mem_iInter, geodesicBall, mem_setOf_eq, mem_singleton_iff]
        constructor
        · intro hall
          by_contra hne
          have hpos : 0 < riemDist g x y := riemDist_pos_of_ne hg (Ne.symm hne)
          have hfin : riemDist g x y ≠ ⊤ := riemDist_ne_top g x y
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' hfin)
          have h1 := hall k
          rw [← ENNReal.ofReal_toReal hfin] at h1
          have h2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
          linarith
        · rintro rfl k
          rw [riemDist_self]; exact ENNReal.ofReal_pos.mpr (by positivity)
      have hanti : Antitone (fun k : ℕ => geodesicBall g x (1 / ((k : ℝ) + 1))) := by
        intro i j hij y hy
        refine lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal ?_)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      have htend0 : Tendsto (fun k : ℕ => μ₀ (geodesicBall g x (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
        have h1 := tendsto_measure_iInter_atTop
          (fun k => (isOpen_geodesicBall g x _).measurableSet.nullMeasurableSet) hanti
          ⟨0, ne_top_of_le_ne_top hμ₀_fin (measure_mono (subset_univ _))⟩
        rwa [hinter, hatom] at h1
      have htend_r : Tendsto (fun k : ℕ => μ₀.real (geodesicBall g x (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
        have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend0
        simpa [Measure.real, Function.comp_def] using h1
      obtain ⟨k, hk⟩ := (htend_r.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 16))).exists
      refine ⟨(1 / ((k : ℝ) + 1)) / 2, by positivity, ?_⟩
      rw [show 2 * ((1 / ((k : ℝ) + 1)) / 2) = 1 / ((k : ℝ) + 1) by ring]
      exact le_of_lt hk
    -- Extract a finite subcover of the compact set.
    choose ρfn hρ_pos hρ_mass using fun x : K => hex_ρ x.1 x.2
    have hcover : K ⊆ ⋃ x : K, geodesicBall g x.1 (ρfn x) := by
      intro x hxK
      refine mem_iUnion.mpr ⟨⟨x, hxK⟩, ?_⟩
      rw [geodesicBall, mem_setOf_eq, riemDist_self]
      exact ENNReal.ofReal_pos.mpr (hρ_pos ⟨x, hxK⟩)
    obtain ⟨F, hFsub⟩ := hK.elim_finite_subcover (fun x : K => geodesicBall g x.1 (ρfn x))
      (fun x => isOpen_geodesicBall g x.1 (ρfn x)) hcover
    -- Index `F` by `Fin N`!
    let N : ℕ := F.card
    let eF : Fin N ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
    let x : Fin N → M := fun i => (eF i).1.1
    let ρ : Fin N → ℝ := fun i => ρfn (eF i).1
    have hρ_p : ∀ i : Fin N, 0 < ρ i := fun i => hρ_pos (eF i).1
    have hρ_m : ∀ i : Fin N, μ₀.real (geodesicBall g (x i) (2 * ρ i)) ≤ δ / 16 := fun i => hρ_mass (eF i).1
    have hK_cov : K ⊆ ⋃ i : Fin N, geodesicBall g (x i) (ρ i) := by
      intro y hyK
      have hy1 := hFsub hyK
      rcases mem_iUnion₂.mp hy1 with ⟨z, hzF, hyz⟩
      exact mem_iUnion.mpr ⟨eF.symm ⟨z, hzF⟩, by simpa [x, ρ] using hyz⟩
    -- For each `i : Fin N`, pick a tiny interval `(a i, b i) ⊆ (ρ i, 3 * ρ i / 2)` with
    -- `μ₀(S(x i, a i)) = 0`, `μ₀(S(x i, b i)) = 0`, and `μ₀.real {a i ≤ dist ≤ b i} ≤ δ / (64 * (N + 1))`!
    have hex_ab : ∀ i : Fin N, ∃ a b : ℝ,
        ρ i < a ∧ a < b ∧ b < 3 * ρ i / 2 ∧
        μ₀ {y : M | riemDist g (x i) y = ENNReal.ofReal a} = 0 ∧
        μ₀ {y : M | riemDist g (x i) y = ENNReal.ofReal b} = 0 ∧
        μ₀.real {y : M | ENNReal.ofReal a ≤ riemDist g (x i) y ∧
          riemDist g (x i) y ≤ ENNReal.ofReal b} ≤ δ / (64 * ((N : ℝ) + 1)) := by
      intro i
      -- Pick `r ∈ Ioo (ρ i) (3 * ρ i / 2)` with `μ₀(S(x i, r)) = 0`!
      have hae0 := ae_geodesicSphere_zero g (x i) (fun _ : ℕ => μ₀) (fun _ => hμ₀_fin)
        (a := ρ i) (b := 3 * ρ i / 2) (hρ_p i)
      have hposI : volume (Ioo (ρ i) (3 * ρ i / 2)) ≠ 0 := by
        rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith [hρ_p i])).ne'
      have hne0 : (volume.restrict (Ioo (ρ i) (3 * ρ i / 2))) ≠ 0 := by
        intro h0
        have := congrArg (fun ν : Measure ℝ => ν (Ioo (ρ i) (3 * ρ i / 2))) h0
        rw [Measure.restrict_apply_self] at this
        exact hposI this
      haveI : NeZero (volume.restrict (Ioo (ρ i) (3 * ρ i / 2))) := ⟨hne0⟩
      obtain ⟨r, hr_zero, hr_mem⟩ := (hae0.and (ae_restrict_mem measurableSet_Ioo)).exists
      have hr0 : μ₀ {y : M | riemDist g (x i) y = ENNReal.ofReal r} = 0 := hr_zero 0
      -- Shrink closed annuli around `r`: `⋂ k, {r - 1/(k+1) ≤ dist ≤ r + 1/(k+1)} = {dist = r}`!
      let An : ℕ → Set M := fun k =>
        {y : M | ENNReal.ofReal (r - 1 / ((k : ℝ) + 1)) ≤ riemDist g (x i) y ∧
          riemDist g (x i) y ≤ ENNReal.ofReal (r + 1 / ((k : ℝ) + 1))}
      have hAn_inter : (⋂ k : ℕ, An k) = {y : M | riemDist g (x i) y = ENNReal.ofReal r} := by
        ext y
        simp only [mem_iInter, An, mem_setOf_eq]
        constructor
        · intro hall
          have hfin : riemDist g (x i) y ≠ ⊤ := riemDist_ne_top g (x i) y
          have hr_nn : 0 ≤ r := (hρ_p i).le.trans hr_mem.1.le
          have hle : (riemDist g (x i) y).toReal ≤ r := by
            by_contra hgt; push Not at hgt
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
            have h1 := (hall k).2
            rw [← ENNReal.ofReal_toReal hfin] at h1
            have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
            linarith
          have hge : r ≤ (riemDist g (x i) y).toReal := by
            by_contra hlt; push Not at hlt
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            have h1 := (hall k).1
            rw [← ENNReal.ofReal_toReal hfin] at h1
            have h2 := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
            linarith
          rw [← ENNReal.ofReal_toReal hfin, le_antisymm hle hge]
        · intro heq k
          rw [heq]
          exact ⟨ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]),
            ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩
      have hAn_anti : Antitone An := by
        intro j₁ j₂ hj y hy
        have hdiv : 1 / ((j₂ : ℝ) + 1) ≤ 1 / ((j₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
        exact ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans hy.1,
          hy.2.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
      have hAn_meas : ∀ k, MeasurableSet[borel M] (An k) := fun k =>
        (isClosed_le continuous_const (continuous_riemDist_left g (x i))).measurableSet.inter
          (isClosed_le (continuous_riemDist_left g (x i)) continuous_const).measurableSet
      have hAn_tend0 : Tendsto (fun k => μ₀.real (An k)) atTop (𝓝 0) := by
        have h1 := tendsto_measure_iInter_atTop (fun k => (hAn_meas k).nullMeasurableSet) hAn_anti
          ⟨0, ne_top_of_le_ne_top hμ₀_fin (measure_mono (subset_univ _))⟩
        rw [hAn_inter, hr0] at h1
        have h2 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
        simpa [Measure.real, Function.comp_def] using h2
      have hgap : 0 < min (r - ρ i) (3 * ρ i / 2 - r) :=
        lt_min (sub_pos.mpr hr_mem.1) (sub_pos.mpr hr_mem.2)
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hgap
      obtain ⟨k₁, hk₁⟩ := (hAn_tend0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / (64 * ((N : ℝ) + 1))))).exists
      let k := max k₀ k₁
      have heps_lt : 1 / ((k : ℝ) + 1) < min (r - ρ i) (3 * ρ i / 2 - r) :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left k₀ k₁) 1)) hk₀
      have hAn_le : μ₀.real (An k) ≤ δ / (64 * ((N : ℝ) + 1)) :=
        (measureReal_mono (hAn_anti (le_max_right k₀ k₁))).trans (le_of_lt hk₁)
      -- Pick `a ∈ Ioo (r - 1/(k+1)) r` and `b ∈ Ioo r (r + 1/(k+1))` with `μ₀(S) = 0`!
      have hae_a := ae_geodesicSphere_zero g (x i) (fun _ : ℕ => μ₀) (fun _ => hμ₀_fin)
        (a := r - 1 / ((k : ℝ) + 1)) (b := r) (by linarith [lt_of_lt_of_le heps_lt (min_le_left _ _), hρ_p i])
      have hne_a : (volume.restrict (Ioo (r - 1 / ((k : ℝ) + 1)) r)) ≠ 0 := by
        intro h0
        have := congrArg (fun ν : Measure ℝ => ν (Ioo (r - 1 / ((k : ℝ) + 1)) r)) h0
        rw [Measure.restrict_apply_self, Real.volume_Ioo] at this
        have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' this
      haveI : NeZero (volume.restrict (Ioo (r - 1 / ((k : ℝ) + 1)) r)) := ⟨hne_a⟩
      obtain ⟨a, ha_zero, ha_mem⟩ := (hae_a.and (ae_restrict_mem measurableSet_Ioo)).exists
      have hae_b := ae_geodesicSphere_zero g (x i) (fun _ : ℕ => μ₀) (fun _ => hμ₀_fin)
        (a := r) (b := r + 1 / ((k : ℝ) + 1)) (by linarith [hr_mem.1, hρ_p i])
      have hne_b : (volume.restrict (Ioo r (r + 1 / ((k : ℝ) + 1)))) ≠ 0 := by
        intro h0
        have := congrArg (fun ν : Measure ℝ => ν (Ioo r (r + 1 / ((k : ℝ) + 1)))) h0
        rw [Measure.restrict_apply_self, Real.volume_Ioo] at this
        have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' this
      haveI : NeZero (volume.restrict (Ioo r (r + 1 / ((k : ℝ) + 1)))) := ⟨hne_b⟩
      obtain ⟨b, hb_zero, hb_mem⟩ := (hae_b.and (ae_restrict_mem measurableSet_Ioo)).exists
      refine ⟨a, b, ?_, lt_trans ha_mem.2 hb_mem.1, ?_, ha_zero 0, hb_zero 0, ?_⟩
      · linarith [ha_mem.1, lt_of_lt_of_le heps_lt (min_le_left _ _)]
      · linarith [hb_mem.2, lt_of_lt_of_le heps_lt (min_le_right _ _)]
      · refine (measureReal_mono ?_).trans hAn_le
        intro y ⟨hy1, hy2⟩
        exact ⟨(ENNReal.ofReal_le_ofReal ha_mem.1.le).trans hy1,
          hy2.trans (ENNReal.ofReal_le_ofReal hb_mem.2.le)⟩
    choose a b hρa hab hb3 ha_zero hb_zero hA_mass using hex_ab
    -- Define the FIXED continuity sets `Gplus j` and `Bplus j` (all with `μ₀(frontier _) = 0`)!
    let Gplus : Fin N → Set M := fun j =>
      ⋃ i : Fin N, ⋃ _ : i.1 ≤ j.1, geodesicBall g (x i) (b i)
    let Bplus : Fin N → Set M := fun j => geodesicBall g (x j) (b j)
    have hfront_Bplus : ∀ j : Fin N, μ₀ (frontier (Bplus j)) = 0 := fun j =>
      measure_mono_null (frontier_geodesicBall_subset_sphere g (x j) (b j)) (hb_zero j)
    have hfront_Gplus : ∀ j : Fin N, μ₀ (frontier (Gplus j)) = 0 := by
      intro j
      -- `frontier (⋃_{i ≤ j} B_i) ⊆ ⋃_{i ≤ j} frontier B_i`!
      have hsub : frontier (Gplus j) ⊆ ⋃ i : Fin N, frontier (Bplus i) := by
        intro y ⟨hcl, hnint⟩
        have hcl_eq : closure (Gplus j) = ⋃ i : Fin N, ⋃ _ : i.1 ≤ j.1, closure (Bplus i) := by
          let S_j : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.1 ≤ j.1
          have hGeq : Gplus j = ⋃ i ∈ (S_j : Set (Fin N)), Bplus i := by
            ext z; simp [Gplus, Bplus, S_j]
          rw [hGeq, Set.Finite.closure_biUnion (Finset.finite_toSet S_j)]
          ext z; simp [S_j]
        rw [hcl_eq] at hcl
        rcases mem_iUnion.mp hcl with ⟨i, hi⟩
        rcases mem_iUnion.mp hi with ⟨hij, hycl⟩
        refine mem_iUnion.mpr ⟨i, hycl, fun hyint => hnint ?_⟩
        exact interior_mono (fun z hz => mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hij, hz⟩⟩) hyint
      exact measure_mono_null hsub (measure_iUnion_null hfront_Bplus)
    -- Use `tendsto_varifoldWeight_of_frontier_zero` to find `η₁ > 0` controlling `Gplus j` and `Bplus j`!
    have hex_η₁ : ∃ η₁ > 0, ∀ τ ∈ Icc 0 t₀, |τ - τ₀| < η₁ →
        ∀ j : Fin N,
          (varifoldWeight ((push τ).varifold g hg)).real (Gplus j) ≤ μ₀.real (Gplus j) + δ / 16 ∧
          (varifoldWeight ((push τ).varifold g hg)).real (Bplus j) ≤ μ₀.real (Bplus j) + δ / 16 := by
      by_contra hnone
      push Not at hnone
      have hseq : ∀ k : ℕ, ∃ τ ∈ Icc 0 t₀, |τ - τ₀| < 1 / ((k : ℝ) + 1) ∧
          ∃ j : Fin N,
            μ₀.real (Gplus j) + δ / 16 < (varifoldWeight ((push τ).varifold g hg)).real (Gplus j) ∨
            μ₀.real (Bplus j) + δ / 16 < (varifoldWeight ((push τ).varifold g hg)).real (Bplus j) := fun k => by
        obtain ⟨τ, hτm, hτd, j, hj⟩ := hnone (1 / ((k : ℝ) + 1)) (by positivity)
        refine ⟨τ, hτm, hτd, j, ?_⟩
        by_cases h1 : (varifoldWeight ((push τ).varifold g hg)).real (Gplus j) ≤ μ₀.real (Gplus j) + δ / 16
        · exact Or.inr (hj h1)
        · exact Or.inl (lt_of_not_ge h1)
      choose τseq hτseq_mem hτseq_dist jseq hjseq using hseq
      have hτ_lim : Tendsto τseq atTop (𝓝 τ₀) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hε
        refine ⟨K₀, fun k hk => ?_⟩
        rw [Real.dist_eq]
        exact (hτseq_dist k).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hk 1)) hK₀)
      have hvlim := hvar_cont τ₀ hτ₀ τseq hτseq_mem hτ_lim
      -- Since `Fin N` is finite, for each `j` the convergence holds eventually; take `max` over `Fin N`!
      have hev_all : ∀ j : Fin N, ∀ᶠ k in atTop,
          (varifoldWeight ((push (τseq k)).varifold g hg)).real (Gplus j) ≤ μ₀.real (Gplus j) + δ / 16 ∧
          (varifoldWeight ((push (τseq k)).varifold g hg)).real (Bplus j) ≤ μ₀.real (Bplus j) + δ / 16 := by
        intro j
        have hG := tendsto_varifoldWeight_of_frontier_zero hvlim
          (fun k => RectChain.varifold_univ_ne_top g hg _)
          (RectChain.varifold_univ_ne_top g hg _) (hfront_Gplus j)
        have hB := tendsto_varifoldWeight_of_frontier_zero hvlim
          (fun k => RectChain.varifold_univ_ne_top g hg _)
          (RectChain.varifold_univ_ne_top g hg _) (hfront_Bplus j)
        exact ((hG.eventually (Iio_mem_nhds (by linarith : μ₀.real (Gplus j) < μ₀.real (Gplus j) + δ / 16))).and
          (hB.eventually (Iio_mem_nhds (by linarith : μ₀.real (Bplus j) < μ₀.real (Bplus j) + δ / 16))))
          |>.mono fun k hk => ⟨le_of_lt hk.1, le_of_lt hk.2⟩
      obtain ⟨k, hk⟩ := (Filter.eventually_all.mpr hev_all).exists
      rcases hjseq k with hbad | hbad
      · linarith [(hk (jseq k)).1]
      · linarith [(hk (jseq k)).2]
    rcases hex_η₁ with ⟨η₁, hη₁, hη₁_bd⟩
    -- Pick `η₂ > 0` so `∑ i, C * |τ - τ₀| / (b i - a i) ≤ δ / 32` whenever `|τ - τ₀| < η₂`!
    let sumInv : ℝ := ∑ i : Fin N, (b i - a i)⁻¹
    have hsumInv_nn : 0 ≤ sumInv := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (sub_pos.mpr (hab i)).le
    let η := min η₁ (δ / (32 * (C * sumInv + 1)))
    refine ⟨η, lt_min hη₁ (div_pos hδ (by positivity)), fun τ hτ hdist => ?_⟩
    have hdist1 : |τ - τ₀| < η₁ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hdist2 : |τ - τ₀| < δ / (32 * (C * sumInv + 1)) := lt_of_lt_of_le hdist (min_le_right _ _)
    -- Apply `inductive_ball_slice` to `Q τ₀ τ` with `∂(Q τ₀ τ) = (push τ).1 - (push τ₀).1`!
    let η_sl : ℝ := δ / (32 * ((N : ℝ) + 1))
    obtain ⟨s, L, hs_mem, hL_bdry, _, hL_mass⟩ :=
      inductive_ball_slice hn hm1 hmn hSlice g hg (Q τ₀ τ) ((push τ).1 - R₀.1) (hQ_bdry τ₀ τ)
        N x a b (fun i => (hρ_p i).trans (hρa i)) hab η_sl (by positivity)
    -- Bound `M(L j) ≤ δ / 16` for all `j : Fin N`!
    have hQ_bound : ((Q τ₀ τ).mass g hg).toReal ≤ C * |τ - τ₀| :=
      hQ_mass τ₀ τ hτ₀ hτ
    have hL_le : ∀ j : Fin N, ((L j).mass g hg).toReal ≤ δ / 16 := by
      intro j
      refine (hL_mass j).trans ?_
      calc ∑ i : Fin N with i.1 ≤ j.1, (((Q τ₀ τ).mass g hg).toReal / (b i - a i) + η_sl)
          ≤ ∑ i : Fin N with i.1 ≤ j.1, ((C * |τ - τ₀|) / (b i - a i) + η_sl) :=
            Finset.sum_le_sum fun i _ => add_le_add
              (div_le_div_of_nonneg_right hQ_bound (sub_pos.mpr (hab i)).le) le_rfl
        _ ≤ ∑ i : Fin N, ((C * |τ - τ₀|) / (b i - a i) + η_sl) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
              add_nonneg (div_nonneg (mul_nonneg hC (abs_nonneg _)) (sub_pos.mpr (hab i)).le) (by positivity)
        _ = (C * |τ - τ₀|) * sumInv + (N : ℝ) * η_sl := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            congr 1
            simp only [sumInv, div_eq_mul_inv, Finset.mul_sum]
        _ ≤ δ / 32 + δ / 32 := by
            have h1 : (C * |τ - τ₀|) * sumInv ≤ δ / 32 := by
              have h2 : |τ - τ₀| * (C * sumInv + 1) < δ / 32 := by
                rw [lt_div_iff₀ (by positivity)] at hdist2
                linarith
              have h3 : (C * |τ - τ₀|) * sumInv ≤ |τ - τ₀| * (C * sumInv + 1) := by
                have := abs_nonneg (τ - τ₀); nlinarith
              linarith
            have h2 : (N : ℝ) * η_sl ≤ δ / 32 := by
              dsimp only [η_sl]
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
            linarith
        _ = δ / 16 := by ring
    -- fix that 2-step sum bound cleanly without `sum_le_sum_of_subset_of_nonneg` mismatch!
    -- Now construct the chain `seq : Fin (N + 2) → Mod2Cycle m M`:
    -- `seq 0 = R₀`, `seq (j + 1) = R₀ + ((push τ).1 - R₀.1) ⌞ G j + L j` (`j : Fin N`), `seq (N + 1) = push τ`!
    let Gset : Fin N → Set M := fun j =>
      ⋃ i : Fin N, ⋃ _ : i.1 ≤ j.1, geodesicBall g (x i) (s i)
    have hG_meas : ∀ j : Fin N, MeasurableSet[borel M] (Gset j) := fun j =>
      (isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_geodesicBall g _ _).measurableSet
    let Tmid : Fin N → Mod2Cycle m M := fun j =>
      ⟨R₀.1 + (((push τ).1 - R₀.1).restrict (Gset j) (hG_meas j) + L j),
        IsMod2Cycle.add R₀.2 (IsMod2Boundary.isMod2Cycle (hL_bdry j (hG_meas j)))⟩
    let seq : Fin (N + 2) → Mod2Cycle m M := fun i =>
      if h0 : i.1 = 0 then R₀
      else if hlast : i.1 = N + 1 then push τ
      else Tmid ⟨i.1 - 1, by omega⟩
    -- Helper bounds on `Tmid j`!
    have hG_sub_plus : ∀ j : Fin N, Gset j ⊆ Gplus j := fun j y hy => by
      rcases mem_iUnion.mp hy with ⟨i, hy⟩
      rcases mem_iUnion.mp hy with ⟨hij, hy⟩
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hij, lt_trans hy (ENNReal.ofReal_lt_ofReal_iff
        ((hρ_p i).trans ((hρa i).trans (hab i))) |>.mpr (hs_mem i).2)⟩⟩
    have hGplus_diff_G : ∀ j : Fin N, μ₀.real (Gplus j \ Gset j) ≤ δ / 64 := by
      intro j
      have hsub : Gplus j \ Gset j ⊆ ⋃ i : Fin N,
          {y : M | ENNReal.ofReal (a i) ≤ riemDist g (x i) y ∧
            riemDist g (x i) y ≤ ENNReal.ofReal (b i)} := by
        intro y ⟨hy_plus, hy_not⟩
        rcases mem_iUnion.mp hy_plus with ⟨i, hyi⟩
        rcases mem_iUnion.mp hyi with ⟨hij, hyb⟩
        refine mem_iUnion.mpr ⟨i, ?_, le_of_lt hyb⟩
        by_contra hlt; push Not at hlt
        apply hy_not
        refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hij, lt_trans hlt ?_⟩⟩
        exact (ENNReal.ofReal_lt_ofReal_iff ((hρ_p i).trans ((hρa i).trans (hs_mem i).1))).mpr (hs_mem i).1
      have hle_sum : μ₀.real (Gplus j \ Gset j) ≤
          ∑ i : Fin N, μ₀.real {y : M | ENNReal.ofReal (a i) ≤ riemDist g (x i) y ∧
            riemDist g (x i) y ≤ ENNReal.ofReal (b i)} := by
        have h1 : μ₀ (Gplus j \ Gset j) ≤
            ∑ i : Fin N, μ₀ {y : M | ENNReal.ofReal (a i) ≤ riemDist g (x i) y ∧
              riemDist g (x i) y ≤ ENNReal.ofReal (b i)} :=
          (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
        have hfin : ∀ i : Fin N, μ₀ {y : M | ENNReal.ofReal (a i) ≤ riemDist g (x i) y ∧
            riemDist g (x i) y ≤ ENNReal.ofReal (b i)} ≠ ⊤ := fun i =>
          ne_top_of_le_ne_top hμ₀_fin (measure_mono (subset_univ _))
        have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => hfin i) h1
        rwa [ENNReal.toReal_sum (fun i _ => hfin i)] at h2
      refine hle_sum.trans ?_
      calc ∑ i : Fin N, μ₀.real {y : M | ENNReal.ofReal (a i) ≤ riemDist g (x i) y ∧
              riemDist g (x i) y ≤ ENNReal.ofReal (b i)}
          ≤ ∑ _i : Fin N, δ / (64 * ((N : ℝ) + 1)) := Finset.sum_le_sum fun i _ => hA_mass i
        _ = (N : ℝ) * (δ / (64 * ((N : ℝ) + 1))) := by simp
        _ ≤ δ / 64 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hTmid_mass : ∀ j : Fin N, ((Tmid j).mass g hg).toReal ≤ (R.mass g hg).toReal + δ := by
      intro j
      -- Rewrite `(Tmid j).1 = (push τ).1 ⌞ G j + R₀.1 ⌞ (G j)ᶜ + L j`!
      have hdecomp : (Tmid j).1 =
          ((push τ).1.restrict (Gset j) (hG_meas j) + R₀.1.restrict (Gset j)ᶜ (hG_meas j).compl) + L j := by
        have hsplitR₀ : R₀.1 = R₀.1.restrict (Gset j) (hG_meas j) + R₀.1.restrict (Gset j)ᶜ (hG_meas j).compl :=
          (rectChain_restrict_add_compl R₀.1 (hG_meas j)).symm
        change R₀.1 + (((push τ).1 - R₀.1).restrict (Gset j) (hG_meas j) + L j) = _
        rw [RectChain.sub_eq_add, RectChain.restrict_add]
        conv_lhs => arg 1; rw [hsplitR₀]
        -- Cancel `R₀.1 ⌞ G + R₀.1 ⌞ G = 0`!
        rw [← RectChain.add_assoc]
        congr 1
        have hcancel3 : ∀ (a b c : RectChain m M), (a + b) + (c + a) = c + b := fun a b c => by
          rw [RectChain.add_comm c a, ← RectChain.add_assoc, RectChain.add_comm a b,
            RectChain.add_assoc b a a, RectChain.add_self, RectChain.add_zero, RectChain.add_comm]
        exact hcancel3 _ _ _
      -- Now apply triangle inequality `mass_add_le` twice!
      have h1 : ((Tmid j).mass g hg).toReal ≤
          (((push τ).1.restrict (Gset j) (hG_meas j)).mass g hg).toReal +
          ((R₀.1.restrict (Gset j)ᶜ (hG_meas j).compl).mass g hg).toReal +
          ((L j).mass g hg).toReal := by
        change ((Tmid j).1.mass g hg).toReal ≤ _
        rw [hdecomp]
        have ha := RectChain.mass_add_le g hg
          ((push τ).1.restrict (Gset j) (hG_meas j) + R₀.1.restrict (Gset j)ᶜ (hG_meas j).compl) (L j)
        have hb := RectChain.mass_add_le g hg
          ((push τ).1.restrict (Gset j) (hG_meas j)) (R₀.1.restrict (Gset j)ᶜ (hG_meas j).compl)
        have ha' := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩) ha
        rw [ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)] at ha'
        have hb' := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩) hb
        rw [ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)] at hb'
        linarith
      -- Relate `restrict` mass to `varifoldWeight`!
      have hpush_G : (((push τ).1.restrict (Gset j) (hG_meas j)).mass g hg).toReal ≤
          μ₀.real (Gplus j) + δ / 16 := by
        have heq : (((push τ).1.restrict (Gset j) (hG_meas j)).mass g hg).toReal =
            (varifoldWeight ((push τ).varifold g hg)).real (Gset j) := by
          rw [RectChain.mass_restrict_eq_varifold, varifoldWeight_real_eq _ (hG_meas j)]; rfl
        rw [heq]
        haveI : IsFiniteMeasure (varifoldWeight ((push τ).varifold g hg)) :=
          ⟨by rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
              exact (RectChain.varifold_univ_ne_top g hg _).lt_top⟩
        exact (measureReal_mono (hG_sub_plus j) (measure_ne_top _ _)).trans (hη₁_bd τ hτ hdist1 j).1
      have hR₀_Gc : ((R₀.1.restrict (Gset j)ᶜ (hG_meas j).compl).mass g hg).toReal =
          μ₀.real (Gset j)ᶜ := by
        rw [RectChain.mass_restrict_eq_varifold, varifoldWeight_real_eq _ (hG_meas j).compl]; rfl
      have hsum_G : μ₀.real (Gplus j) + μ₀.real (Gset j)ᶜ =
          (R₀.mass g hg).toReal + μ₀.real (Gplus j \ Gset j) := by
        have h1 : μ₀.real (Gplus j) = μ₀.real (Gset j) + μ₀.real (Gplus j \ Gset j) := by
          rw [← measureReal_union disjoint_sdiff_self_right ((isOpen_iUnion fun i => isOpen_iUnion fun _ =>
            isOpen_geodesicBall g _ _).measurableSet.diff (hG_meas j)) (measure_ne_top _ _) (measure_ne_top _ _),
            union_diff_cancel (hG_sub_plus j)]
        have h2 : μ₀.real (Gset j) + μ₀.real (Gset j)ᶜ = (R₀.mass g hg).toReal := by
          rw [← measureReal_union disjoint_compl_right (hG_meas j).compl (measure_ne_top _ _) (measure_ne_top _ _),
            union_compl_self, varifoldWeight_real_eq _ MeasurableSet.univ, preimage_univ]
          rfl
        linarith
      have hR₀_le : (R₀.mass g hg).toReal ≤ (R.mass g hg).toReal + δ / 2 := hmass_le τ₀ hτ₀
      linarith [h1, hpush_G, hR₀_Gc, hsum_G, hR₀_le, hGplus_diff_G j, hL_le j]
    -- The change is a sum of the initial change and a boundary of a restricted filling.
    have hTmid_supp : ∀ j : Fin N, ((Tmid j).1 - R.1).support ⊆ K := by
      intro j
      have heq : (Tmid j).1 - R.1 =
          (R₀.1 - R.1) + (((push τ).1 - R₀.1).restrict (Gset j) (hG_meas j) + L j) := by
        change (R₀.1 + (((push τ).1 - R₀.1).restrict (Gset j) (hG_meas j) + L j)) + R.1 =
          (R₀.1 + R.1) + (((push τ).1 - R₀.1).restrict (Gset j) (hG_meas j) + L j)
        rw [RectChain.add_assoc R₀.1, RectChain.add_comm (((push τ).1 - R₀.1).restrict (Gset j) (hG_meas j) + L j) R.1,
          ← RectChain.add_assoc]
      rw [heq]
      refine (RectChain.support_add_subset _ _).trans (union_subset ?_ ?_)
      · exact hpush_supp τ₀
      · exact (IsMod2Boundary.support_subset hn hm1 hmn hSlice hPitts g hg
          (hL_bdry j (hG_meas j))).trans
            ((RectChain.support_restrict_subset_self (Q τ₀ τ) (hG_meas j)).trans (hQ_supp τ₀ τ))
    -- Now verify all 5 properties of `seq : Fin (N + 2) → Mod2Cycle m M`!
    refine ⟨N + 1, seq, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [seq, Fin.val_zero, ↓reduceDIte]; rfl
    · show (if h0 : N + 1 = 0 then R₀ else if hlast : N + 1 = N + 1 then push τ else _) = push τ
      simp only [Nat.succ_ne_zero, ↓reduceDIte]
    · intro i
      dsimp only [seq]
      split_ifs
      · exact hpush_supp τ₀
      · exact hpush_supp τ
      · exact hTmid_supp _
    · intro i
      dsimp only [seq]
      by_cases h0 : i.1 = 0
      · -- Step `0 → 1`: either `N = 0` (so `push τ = R₀` since `K = ∅`) or `Tmid 0 - R₀`!
        by_cases hN0 : N = 0
        · have hKempty : K = ∅ := by
            ext y; constructor
            · intro hyK
              rcases mem_iUnion.mp (hK_cov hyK) with ⟨j, _⟩
              exact absurd j.2 (by omega)
            · exact False.elim
          have hpush_eq : (push τ).1 - R₀.1 = 0 := by
            have hsupp0 : ((push τ).1 - R₀.1).support = ∅ := by
              have hsub : ((push τ).1 - R₀.1).support ⊆ K := by
                have : (push τ).1 - R₀.1 = ((push τ).1 - R.1) + (R₀.1 - R.1) := by
                  rw [RectChain.sub_eq_add, RectChain.sub_eq_add, RectChain.sub_eq_add,
                    RectChain.add_assoc, ← RectChain.add_assoc R.1 R₀.1 R.1,
                    RectChain.add_comm R.1 R₀.1, RectChain.add_assoc R₀.1 R.1 R.1,
                    RectChain.add_self, RectChain.add_zero]
                rw [this]
                exact (RectChain.support_add_subset _ _).trans (union_subset (hpush_supp τ) (hpush_supp τ₀))
              exact subset_empty_iff.mp (hKempty ▸ hsub)
            have h1 := RectChain.restrict_compl_eq_zero_of_support_subset hg isOpen_empty
              (subset_of_eq hsupp0)
            have h2 := rectChain_restrict_add_compl ((push τ).1 - R₀.1) MeasurableSet.empty
            have hem : ((push τ).1 - R₀.1).restrict ∅ MeasurableSet.empty = 0 := by
              apply RectChain.eq_zero_of_mass_eq_zero hg; rw [RectChain.mass_restrict_eq_varifold]; simp
            rw [hem, h1, RectChain.add_zero] at h2
            exact h2.symm
          simp only [Fin.val_succ, Fin.val_castSucc, h0, Nat.zero_add, hN0, ↓reduceDIte, one_ne_zero]
          rw [hpush_eq, RectChain.mass_zero]; simpa using hδ.le
        · have hsucc_ne : i.1 + 1 ≠ N + 1 := by omega
          have h1_ne : (1 : ℕ) ≠ N + 1 := by omega
          simp only [Fin.val_succ, Fin.val_castSucc, h0, Nat.zero_add, ↓reduceDIte, one_ne_zero, h1_ne]
          let j0 : Fin N := ⟨0, by omega⟩
          change (((Tmid j0).1 - R₀.1).mass g hg).toReal ≤ δ
          have hdiff : (Tmid j0).1 - R₀.1 = ((push τ).1 - R₀.1).restrict (Gset j0) (hG_meas j0) + L j0 := by
            change (R₀.1 + (((push τ).1 - R₀.1).restrict (Gset j0) (hG_meas j0) + L j0)) + R₀.1 = _
            rw [RectChain.add_comm R₀.1, RectChain.add_assoc, RectChain.add_self, RectChain.add_zero]
          rw [hdiff]
          have hG0_sub : Gset j0 ⊆ Bplus j0 := by
            intro y hy
            rcases mem_iUnion.mp hy with ⟨k, hy⟩
            rcases mem_iUnion.mp hy with ⟨hk0, hy⟩
            have hkeq : k = j0 := Fin.ext (by dsimp [j0] at hk0 ⊢; omega)
            subst hkeq
            exact lt_trans hy ((ENNReal.ofReal_lt_ofReal_iff ((hρ_p j0).trans ((hρa j0).trans (hab j0)))).mpr (hs_mem j0).2)
          have hB0_le : μ₀.real (Bplus j0) ≤ δ / 16 :=
            (measureReal_mono (fun y hy => lt_trans hy ((ENNReal.ofReal_lt_ofReal_iff
              (by linarith [hρ_p j0])).mpr (by linarith [hb3 j0, hρ_p j0]))) (measure_ne_top _ _)).trans (hρ_m j0)
          -- Bound `M(((push τ) - R₀) ⌞ G0 + L0) ≤ ‖push τ‖(Bplus 0) + ‖R₀‖(Bplus 0) + M(L0) ≤ δ`!
          have hadd1 := RectChain.mass_add_le g hg (((push τ).1 - R₀.1).restrict (Gset j0) (hG_meas j0)) (L j0)
          have hadd2 : (((push τ).1 - R₀.1).restrict (Gset j0) (hG_meas j0)).mass g hg ≤
              ((push τ).1.restrict (Gset j0) (hG_meas j0)).mass g hg + (R₀.1.restrict (Gset j0) (hG_meas j0)).mass g hg := by
            rw [RectChain.sub_eq_add, RectChain.restrict_add]; exact RectChain.mass_add_le g hg _ _
          have hto1 := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩) hadd1
          rw [ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)] at hto1
          have hto2 := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩) hadd2
          rw [ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)] at hto2
          have hm1 : (((push τ).1.restrict (Gset j0) (hG_meas j0)).mass g hg).toReal ≤ μ₀.real (Bplus j0) + δ / 16 := by
            have hfin_p : varifoldWeight ((push τ).varifold g hg) univ ≠ ⊤ := by
              rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
              exact RectChain.varifold_univ_ne_top g hg _
            rw [RectChain.mass_restrict_eq_varifold, ← Measure.real_def, ← varifoldWeight_real_eq _ (hG_meas j0)]
            exact (measureReal_mono hG0_sub (ne_top_of_le_ne_top hfin_p (measure_mono (subset_univ _)))).trans
              (hη₁_bd τ hτ hdist1 j0).2
          have hm2 : ((R₀.1.restrict (Gset j0) (hG_meas j0)).mass g hg).toReal ≤ μ₀.real (Bplus j0) := by
            rw [RectChain.mass_restrict_eq_varifold, ← Measure.real_def, ← varifoldWeight_real_eq _ (hG_meas j0)]
            exact measureReal_mono hG0_sub (ne_top_of_le_ne_top hμ₀_fin (measure_mono (subset_univ _)))
          linarith [hL_le j0]
      · by_cases hlast : i.1 = N
        · -- Final step `N → N + 1`: `push τ - Tmid (N - 1) = L (N - 1)` since `K ⊆ Gset (N - 1)`!
          have hN_pos : 0 < N := by omega
          have hnot_eq : N ≠ N + 1 := by omega
          simp only [Fin.val_succ, Fin.val_castSucc, hlast, Nat.succ_ne_zero, hN_pos.ne', hnot_eq, ↓reduceDIte]
          let jlast : Fin N := ⟨N - 1, by omega⟩
          have hK_sub_G : K ⊆ Gset jlast := by
            refine hK_cov.trans ?_
            intro y hy
            rcases mem_iUnion.mp hy with ⟨j, hyj⟩
            refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨by dsimp [jlast]; omega, ?_⟩⟩
            exact lt_trans hyj ((ENNReal.ofReal_lt_ofReal_iff ((hρ_p j).trans ((hρa j).trans (hs_mem j).1))).mpr
              ((hρa j).trans (hs_mem j).1))
          have hsupp_sub : ((push τ).1 - R₀.1).support ⊆ Gset jlast := by
            have hsub : ((push τ).1 - R₀.1).support ⊆ K := by
              have : (push τ).1 - R₀.1 = ((push τ).1 - R.1) + (R₀.1 - R.1) := by
                rw [RectChain.sub_eq_add, RectChain.sub_eq_add, RectChain.sub_eq_add,
                  RectChain.add_assoc, ← RectChain.add_assoc R.1 R₀.1 R.1,
                  RectChain.add_comm R.1 R₀.1, RectChain.add_assoc R₀.1 R.1 R.1,
                  RectChain.add_self, RectChain.add_zero]
              rw [this]
              exact (RectChain.support_add_subset _ _).trans (union_subset (hpush_supp τ) (hpush_supp τ₀))
            exact hsub.trans hK_sub_G
          have hrestr_full : ((push τ).1 - R₀.1).restrict (Gset jlast) (hG_meas jlast) = (push τ).1 - R₀.1 := by
            have hG_open : IsOpen (Gset jlast) :=
              isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_geodesicBall g _ _
            have hcompl0 := RectChain.restrict_compl_eq_zero_of_support_subset hg hG_open hsupp_sub
            have hsp := rectChain_restrict_add_compl ((push τ).1 - R₀.1) (hG_meas jlast)
            rwa [hcompl0, RectChain.add_zero] at hsp
          have hdiff : (push τ).1 - (Tmid jlast).1 = L jlast := by
            change (push τ).1 + (R₀.1 + (((push τ).1 - R₀.1).restrict (Gset jlast) (hG_meas jlast) + L jlast)) = _
            rw [hrestr_full, RectChain.sub_eq_add, ← RectChain.add_assoc, ← RectChain.add_assoc,
              RectChain.add_self, RectChain.zero_add]
          change (((push τ).1 - (Tmid jlast).1).mass g hg).toReal ≤ δ
          rw [hdiff]
          exact (hL_le jlast).trans (by linarith)
        · -- Interior step `j → j + 1`: `Tmid j_next - Tmid j_prev = ((push τ) - R₀) ⌞ (G_next \ G_prev) + (L_next + L_prev)`!
          have h1_ne : i.1 + 1 ≠ 0 := by omega
          have h2_ne : i.1 + 1 ≠ N + 1 := by omega
          have h3_ne : i.1 ≠ N + 1 := by omega
          simp only [Fin.val_succ, Fin.val_castSucc, h1_ne, h2_ne, h0, h3_ne, ↓reduceDIte]
          let jp : Fin N := ⟨i.1 - 1, by omega⟩
          let jn : Fin N := ⟨i.1, by omega⟩
          have hGsub : Gset jp ⊆ Gset jn := fun y hy => by
            rcases mem_iUnion.mp hy with ⟨k, hy⟩
            rcases mem_iUnion.mp hy with ⟨hk, hy⟩
            exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨by dsimp [jp, jn] at hk ⊢; have : k.1 ≤ i.1 - 1 := hk; omega, hy⟩⟩
          have hGdiff_sub : Gset jn \ Gset jp ⊆ Bplus jn := by
            intro y ⟨hyn, hyp⟩
            rcases mem_iUnion.mp hyn with ⟨k, hyk⟩
            rcases mem_iUnion.mp hyk with ⟨hkn, hyb⟩
            have hkeq : k = jn := by
              by_contra hne
              have hlt : k.1 ≤ jp.1 := by
                have h1 : k.1 ≤ i.1 := hkn
                have h2 : k.1 ≠ i.1 := fun h => hne (Fin.ext h)
                change k.1 ≤ i.1 - 1
                omega
              exact hyp (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hlt, hyb⟩⟩)
            subst hkeq
            exact lt_trans hyb ((ENNReal.ofReal_lt_ofReal_iff ((hρ_p jn).trans ((hρa jn).trans (hab jn)))).mpr (hs_mem jn).2)
          have hrestr_diff : ((push τ).1 - R₀.1).restrict (Gset jn) (hG_meas jn) +
              ((push τ).1 - R₀.1).restrict (Gset jp) (hG_meas jp) =
              ((push τ).1 - R₀.1).restrict (Gset jn \ Gset jp) ((hG_meas jn).diff (hG_meas jp)) := by
            have hu := rectChain_restrict_union ((push τ).1 - R₀.1) (hG_meas jp) (hG_meas jn)
            have hunion : Gset jp ∪ Gset jn = Gset jn := union_eq_right.mpr hGsub
            have hdiff_eq : Gset jn \ Gset jp = (Gset jp)ᶜ ∩ Gset jn := by
              ext z; simp only [mem_diff, mem_inter_iff, mem_compl_iff]; tauto
            have hu' : ((push τ).1 - R₀.1).restrict (Gset jn) (hG_meas jn) =
                ((push τ).1 - R₀.1).restrict (Gset jp) (hG_meas jp) +
                ((push τ).1 - R₀.1).restrict (Gset jn \ Gset jp) ((hG_meas jn).diff (hG_meas jp)) := by
              have h1 : (((push τ).1 - R₀.1).restrict (Gset jp)ᶜ (hG_meas jp).compl).restrict (Gset jn) (hG_meas jn) =
                  ((push τ).1 - R₀.1).restrict (Gset jn \ Gset jp) ((hG_meas jn).diff (hG_meas jp)) := by
                rw [RectChain.restrict_restrict _ (hG_meas jp).compl (hG_meas jn)]
                congr 1; exact hdiff_eq.symm
              rw [h1] at hu
              convert hu using 1
              congr 1; exact hunion.symm
            rw [hu', RectChain.add_comm (((push τ).1 - R₀.1).restrict (Gset jp) (hG_meas jp)),
              RectChain.add_assoc, RectChain.add_self, RectChain.add_zero]
          have hdiff : (Tmid jn).1 - (Tmid jp).1 =
              ((push τ).1 - R₀.1).restrict (Gset jn \ Gset jp) ((hG_meas jn).diff (hG_meas jp)) + (L jn + L jp) := by
            have hT : (Tmid jn).1 - (Tmid jp).1 =
                (((push τ).1 - R₀.1).restrict (Gset jn) (hG_meas jn) +
                  ((push τ).1 - R₀.1).restrict (Gset jp) (hG_meas jp)) + (L jn + L jp) := by
              change (R₀.1 + (((push τ).1 - R₀.1).restrict (Gset jn) (hG_meas jn) + L jn)) +
                (R₀.1 + (((push τ).1 - R₀.1).restrict (Gset jp) (hG_meas jp) + L jp)) = _
              rw [RectChain.add_assoc R₀.1, RectChain.add_comm (((push τ).1 - R₀.1).restrict (Gset jn) (hG_meas jn) + L jn),
                ← RectChain.add_assoc R₀.1, ← RectChain.add_assoc R₀.1 R₀.1, RectChain.add_self, RectChain.zero_add,
                RectChain.add_comm (((push τ).1 - R₀.1).restrict (Gset jp) (hG_meas jp) + L jp)]
              rw [RectChain.add_assoc, ← RectChain.add_assoc (L jn), RectChain.add_comm (L jn),
                RectChain.add_assoc, ← RectChain.add_assoc]
            rw [hT, hrestr_diff]
          have hidx : (⟨i.1 + 1 - 1, by omega⟩ : Fin N) = jn := Fin.ext (Nat.add_sub_cancel i.1 1)
          change (((Tmid ⟨i.1 + 1 - 1, by omega⟩).1 - (Tmid jp).1).mass g hg).toReal ≤ δ
          rw [hidx, hdiff]
          have hBn_le : μ₀.real (Bplus jn) ≤ δ / 16 :=
            (measureReal_mono (fun y hy => lt_trans hy ((ENNReal.ofReal_lt_ofReal_iff
              (by linarith [hρ_p jn])).mpr (by linarith [hb3 jn, hρ_p jn]))) (measure_ne_top _ _)).trans (hρ_m jn)
          have ha1 := RectChain.mass_add_le g hg
            (((push τ).1 - R₀.1).restrict (Gset jn \ Gset jp) ((hG_meas jn).diff (hG_meas jp))) (L jn + L jp)
          have ha2 := RectChain.mass_add_le g hg (L jn) (L jp)
          have ha3 : (((push τ).1 - R₀.1).restrict (Gset jn \ Gset jp) ((hG_meas jn).diff (hG_meas jp))).mass g hg ≤
              ((push τ).1.restrict (Gset jn \ Gset jp) ((hG_meas jn).diff (hG_meas jp))).mass g hg +
              (R₀.1.restrict (Gset jn \ Gset jp) ((hG_meas jn).diff (hG_meas jp))).mass g hg := by
            rw [RectChain.sub_eq_add, RectChain.restrict_add]; exact RectChain.mass_add_le g hg _ _
          have hto1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩) ha1
          rw [ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)] at hto1
          have hto2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩) ha2
          rw [ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)] at hto2
          have hto3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩) ha3
          rw [ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)] at hto3
          have hm1 : (((push τ).1.restrict (Gset jn \ Gset jp) ((hG_meas jn).diff (hG_meas jp))).mass g hg).toReal ≤
              μ₀.real (Bplus jn) + δ / 16 := by
            have hfin_p : varifoldWeight ((push τ).varifold g hg) univ ≠ ⊤ := by
              rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ, preimage_univ]
              exact RectChain.varifold_univ_ne_top g hg _
            rw [RectChain.mass_restrict_eq_varifold, ← Measure.real_def, ← varifoldWeight_real_eq _ ((hG_meas jn).diff (hG_meas jp))]
            exact (measureReal_mono hGdiff_sub (ne_top_of_le_ne_top hfin_p (measure_mono (subset_univ _)))).trans
              (hη₁_bd τ hτ hdist1 jn).2
          have hm2 : ((R₀.1.restrict (Gset jn \ Gset jp) ((hG_meas jn).diff (hG_meas jp))).mass g hg).toReal ≤
              μ₀.real (Bplus jn) := by
            rw [RectChain.mass_restrict_eq_varifold, ← Measure.real_def, ← varifoldWeight_real_eq _ ((hG_meas jn).diff (hG_meas jp))]
            exact measureReal_mono hGdiff_sub (ne_top_of_le_ne_top hμ₀_fin (measure_mono (subset_univ _)))
          linarith [hL_le jn, hL_le jp]
    · intro i
      dsimp only [seq]
      split_ifs
      · exact (hmass_le τ₀ hτ₀).trans (by linarith)
      · exact (hmass_le τ hτ).trans (by linarith)
      · exact hTmid_mass _
  -- Step B: Compactness of `[0, t₀]` (Lebesgue number) chains finitely many local steps from `0` to `t₀`!
  choose ηfn hη_pos hη_chain using fun τ₀ : Icc 0 t₀ => hlocal τ₀.1 τ₀.2
  have hcov : Icc 0 t₀ ⊆ ⋃ τ₀ : Icc 0 t₀, Metric.ball τ₀.1 (ηfn τ₀) := fun t ht =>
    mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hη_pos ⟨t, ht⟩)⟩
  obtain ⟨L_leb, hL_pos, hL_cov⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun _ => Metric.isOpen_ball) hcov
  obtain ⟨Msteps, hM_gt⟩ := exists_nat_gt (t₀ / L_leb)
  let Ksteps : ℕ := max Msteps 1
  have hK_pos : (0 : ℝ) < (Ksteps : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right Msteps 1))
  have hstep_lt : t₀ / (Ksteps : ℝ) < L_leb := by
    rw [div_lt_iff₀ hK_pos]
    have hM_le : (Msteps : ℝ) ≤ (Ksteps : ℝ) := by exact_mod_cast le_max_left Msteps 1
    rw [div_lt_iff₀ hL_pos] at hM_gt
    nlinarith
  -- Inductively connect `push 0 = R` to `push (k * t₀ / Ksteps)` for all `k ≤ Ksteps`!
  have hind : ∀ k : ℕ, k ≤ Ksteps →
      ∃ (q : ℕ) (seq : Fin (q + 1) → Mod2Cycle m M),
        seq 0 = R ∧ seq ⟨q, Nat.lt_succ_self q⟩ = push ((k : ℝ) * t₀ / (Ksteps : ℝ)) ∧
        (∀ i, ((seq i).1 - R.1).support ⊆ K) ∧
        (∀ i : Fin q, (((seq i.succ).1 - (seq i.castSucc).1).mass g hg).toReal ≤ δ) ∧
        (∀ i, ((seq i).mass g hg).toReal ≤ (R.mass g hg).toReal + δ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, fun _ => R, rfl, by simp [hpush0], fun _ => by simp [RectChain.sub_eq_add, RectChain.add_self, RectChain.support_zero_eq_empty],
        fun i => i.elim0, fun _ => by linarith⟩
    | succ k ih =>
      intro hk
      obtain ⟨q₁, seq₁, h1_0, h1_end, h1_supp, h1_step, h1_mass⟩ := ih (by omega)
      let s_prev : ℝ := (k : ℝ) * t₀ / (Ksteps : ℝ)
      let s_next : ℝ := ((k + 1 : ℕ) : ℝ) * t₀ / (Ksteps : ℝ)
      have hs_prev_mem : s_prev ∈ Icc 0 t₀ := ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg k) ht₀0) hK_pos.le,
        (div_le_iff₀ hK_pos).mpr (by
          have : (k : ℝ) ≤ (Ksteps : ℝ) := by exact_mod_cast (show k ≤ Ksteps by omega)
          nlinarith)⟩
      have hs_next_mem : s_next ∈ Icc 0 t₀ := ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht₀0) hK_pos.le,
        (div_le_iff₀ hK_pos).mpr (by
          have : ((k + 1 : ℕ) : ℝ) ≤ (Ksteps : ℝ) := by exact_mod_cast hk
          nlinarith)⟩
      obtain ⟨τ₀, hball_sub⟩ := hL_cov s_prev hs_prev_mem
      have hs_prev_in : |s_prev - τ₀.1| < ηfn τ₀ := by
        simpa [Metric.mem_ball, Real.dist_eq] using hball_sub (Metric.mem_ball_self hL_pos)
      have hs_next_in : |s_next - τ₀.1| < ηfn τ₀ := by
        have hds : dist s_next s_prev < L_leb := by
          rw [Real.dist_eq]
          have hsub : s_next - s_prev = t₀ / (Ksteps : ℝ) := by
            dsimp only [s_next, s_prev]; push_cast; ring
          rw [hsub, abs_of_nonneg (div_nonneg ht₀0 hK_pos.le)]
          exact hstep_lt
        simpa [Metric.mem_ball, Real.dist_eq] using hball_sub hds
      -- Connect `push s_prev → push τ₀` (reversed) and `push τ₀ → push s_next`!
      obtain ⟨qa, seqa, ha0, ha_end, ha_supp, ha_step, ha_mass⟩ := hη_chain τ₀ s_prev hs_prev_mem hs_prev_in
      obtain ⟨seqa_rev, har0, har_end, har_supp, har_step, har_mass⟩ :=
        chain_reverse g hg seqa ha_supp ha_step ha_mass
      obtain ⟨qb, seqb, hb0, hb_end, hb_supp, hb_step, hb_mass⟩ := hη_chain τ₀ s_next hs_next_mem hs_next_in
      obtain ⟨seq₂, h2_0, h2_end, h2_supp, h2_step, h2_mass⟩ :=
        chain_concat g hg seqa_rev seqb (har_end.trans (ha0.trans hb0.symm))
          har_supp hb_supp har_step hb_step har_mass hb_mass
      obtain ⟨seq_all, hall0, hall_end, hall_supp, hall_step, hall_mass⟩ :=
        chain_concat g hg seq₁ seq₂ (h1_end.trans (h2_0.trans (har0.trans ha_end)).symm)
          h1_supp h2_supp h1_step h2_step h1_mass h2_mass
      exact ⟨q₁ + (qa + qb), seq_all, hall0.trans h1_0, hall_end.trans (h2_end.trans hb_end),
        hall_supp, hall_step, hall_mass⟩
  obtain ⟨q, seq, h0, hend, hsupp, hstep, hmass⟩ := hind Ksteps le_rfl
  rw [mul_div_cancel_left₀ t₀ hK_pos.ne'] at hend
  exact ⟨q, seq, h0, hend, hsupp, hstep, hmass⟩

/-! ### Part 2: `Lemma 4.5` (`amstable`) -/

set_option maxHeartbeats 800000 in
/-- **Lemma 4.5 (`amstable`):**
Every finite `m`-varifold `V` that is almost minimizing in an open set `U ⊆ M` is stationary and
stable in `U` (`IsStableIn g U V`). -/
theorem lemma_4_5_amstable
    (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) [ConnectedSpace M]
    (hHom : FedererHomotopyFormula n m M)
    (hSlice : FedererCoareaSlicing n m M)
    (hPitts : PittsVarifoldConvergence n m M)
    (g : SymTensor n M) (hg : g ∈ Met n M)
    (U : Set M) (hU : IsOpen U) (V : Measure (Plane n M))
    (ham : IsAlmostMinimizingIn m g hg U V) :
    IsStableIn g U V := by
  have hVm : IsMVarifold m V := ham.1
  -- Reusable helper: for any smooth variation `Ψ` supported in compact `K ⊆ U` with `Ψ 0 = id`,
  -- `planeJacobian_C2_expansion` gives `δ, C, J₁, J₂`.
  -- Step 1: First show `IsStationaryIn g U V` (i.e. `∫ J₁ ∂V = 0`).
  have hstat : IsStationaryIn g U V := by
    intro Φ K hΦ hΦ0 hK hKU hΦout
    obtain ⟨δ_c, C_c, J₁, J₂, hδ_c, hC_c, hJ₁_cont, hJ₂_cont, hExp⟩ :=
      planeJacobian_C2_expansion g hg Φ hΦ hΦ0
    have hV_deriv := (hExp V hVm.1).1
    suffices hJ1_zero : ∫ P, J₁ P ∂V = 0 by rwa [hJ1_zero] at hV_deriv
    -- Show `∫ J₁ ∂V ≥ 0` for any `Φ`, then apply to both `Φ(s, x)` and `Φ(-s, x)`!
    have hJ1_nonneg : ∀ (Ψ : ℝ × M → M),
        ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Ψ → (∀ x, Ψ (0, x) = x) →
        (∀ s x, x ∉ K → Ψ (s, x) = x) →
        ∀ (J₁' : Plane n M → ℝ),
          (HasDerivAt (fun s => ∫ P, planeJacobian g (fun x => Ψ (s, x)) P ∂V) (∫ P, J₁' P ∂V) 0) →
          0 ≤ ∫ P, J₁' P ∂V := by
      intro Ψ hΨ hΨ0 hΨout J₁' hderiv'
      by_contra hneg; push Not at hneg
      obtain ⟨δ', C', J₁_p, J₂_p, hδ', hC', hJ₁p_cont, hJ₂p_cont, hExp'⟩ :=
        planeJacobian_C2_expansion g hg Ψ hΨ hΨ0
      have hEqJ1 : ∫ P, J₁_p P ∂V = ∫ P, J₁' P ∂V := (hExp' V hVm.1).1.unique hderiv'
      let a : ℝ := -(∫ P, J₁_p P ∂V)
      have ha : 0 < a := by dsimp only [a]; linarith
      -- Rescale `Ψ` via `α(u) = t_d * u / √(1 + u²)` so it is a global diffeo flow on all of `ℝ`!
      obtain ⟨t_d, ht_d, hdiffeo⟩ := exists_small_diffeo Ψ hΨ hΨ0
      -- Actually `Ψ_clamped (u, x) = Ψ (t_d * u / √(1 + u²), x)` has `α'(0) = t_d > 0`!
      let α : ℝ → ℝ := fun u => t_d * u / Real.sqrt (1 + u ^ 2)
      have hα_sm : ContDiff ℝ ∞ α :=
        (contDiff_const.mul contDiff_id).div
          ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun u => by positivity)
          (fun u => (Real.sqrt_pos.mpr (by positivity)).ne')
      have hα_lt : ∀ u : ℝ, |α u| ≤ t_d := fun u => by
        rw [abs_div, abs_mul, abs_of_pos ht_d, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
        have hle : |u| ≤ Real.sqrt (1 + u ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        nlinarith
      let Ψg : ℝ × M → M := fun p => Ψ (α p.1, p.2)
      have hΨg_sm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Ψg :=
        hΨ.comp ((hα_sm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      have hΨg0 : ∀ x, Ψg (0, x) = x := fun x => by simp [Ψg, α, hΨ0]
      have hΨg_out : ∀ u x, x ∉ K → Ψg (u, x) = x := fun u x hx => hΨout (α u) x hx
      have hΨg_bij : ∀ u, Function.Bijective (fun x => Ψg (u, x)) := fun u => (hdiffeo (α u) (hα_lt u)).1
      have hΨg_imm : ∀ u x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun y => Ψg (u, y)) x) :=
        fun u x => (hdiffeo (α u) (hα_lt u)).2 x
      obtain ⟨δg, Cg, J₁g, J₂g, hδg, hCg, hJ₁g_cont, hJ₂g_cont, hExpg⟩ :=
        planeJacobian_C2_expansion g hg Ψg hΨg_sm hΨg0
      -- Compute `∫ J₁g ∂V = t_d * ∫ J₁_p ∂V = -t_d * a < 0`!
      have hα_deriv0 : HasDerivAt α t_d 0 := by
        have hnum : HasDerivAt (fun u : ℝ => t_d * u) t_d 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul t_d
        have hden : HasDerivAt (fun u : ℝ => Real.sqrt (1 + u ^ 2)) 0 0 := by
          have h1 : HasDerivAt (fun u : ℝ => 1 + u ^ 2) 0 0 := by
            simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (1 : ℝ)
          simpa using h1.sqrt (by norm_num)
        have hq : HasDerivAt (fun u : ℝ => t_d * u / Real.sqrt (1 + u ^ 2))
            ((t_d * Real.sqrt (1 + (0 : ℝ) ^ 2) - t_d * 0 * 0) / Real.sqrt (1 + (0 : ℝ) ^ 2) ^ 2) 0 :=
          hnum.div hden (by norm_num)
        simpa [α] using hq
      have hJ1g_val : ∫ P, J₁g P ∂V = -(t_d * a) := by
        have hcomp : HasDerivAt (fun u => ∫ P, planeJacobian g (fun x => Ψg (u, x)) P ∂V)
            ((∫ P, J₁_p P ∂V) * t_d) 0 := by
          have hα0 : α 0 = 0 := by simp [α]
          have h1 := (hExp' V hVm.1).1
          rw [← hα0] at h1
          exact h1.comp (0 : ℝ) hα_deriv0
        have huniq := (hExpg V hVm.1).1.unique hcomp
        dsimp only [a] at *
        linarith
      let ag : ℝ := t_d * a
      have hag : 0 < ag := mul_pos ht_d ha
      -- Pick a uniform bound `B₂` on `|J₂g P|` over compact `Plane n M`, and pick small `u₀ ∈ (0, min 1 δg]`!
      obtain ⟨B₂, hB₂⟩ := (isCompact_univ.image_of_continuousOn hJ₂g_cont.norm.continuousOn).isBounded.subset_closedBall 0
      let M₂ : ℝ := max B₂ 0
      have hJ₂g_le : ∀ P : Plane n M, |J₂g P| ≤ M₂ := fun P => by
        have hmem := hB₂ ⟨P, mem_univ _, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_norm, Real.norm_eq_abs] at hmem
        exact hmem.trans (le_max_left _ _)
      let u₀ : ℝ := min 1 (min δg (ag / (4 * ((M₂ / 2 + Cg) * (V.real univ + 1) + 1))))
      have hu₀_pos : 0 < u₀ := lt_min one_pos (lt_min hδg (div_pos hag (by positivity)))
      have hu₀1 : u₀ ≤ 1 := min_le_left _ _
      have hu₀δ : u₀ ≤ δg := (min_le_right _ _).trans (min_le_left _ _)
      have hu₀_small : u₀ * ((M₂ / 2 + Cg) * (V.real univ + 1) + 1) ≤ ag / 4 := by
        have h1 : u₀ ≤ ag / (4 * ((M₂ / 2 + Cg) * (V.real univ + 1) + 1)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h1
        linarith
      -- Choose `ε_k = 1 / (k + 1) → 0` and `T_k ∈ InAlmostMinClass U ε_k δ_k` with `pittsDist |T_k| V < ε_k`!
      have hex_k : ∀ k : ℕ, ∃ δ > 0, ∃ T : Mod2Cycle m M,
          InAlmostMinClass g hg U (1 / ((k : ℝ) + 1)) δ T ∧
          pittsDist (T.varifold g hg) V < 1 / ((k : ℝ) + 1) :=
        fun k => ham.2 (1 / ((k : ℝ) + 1)) (by positivity)
      choose δ_k hδ_k T_k hTam hTpitts using hex_k
      have hT_tend : VarifoldTendsto (fun k => (T_k k).varifold g hg) V :=
        varifoldTendsto_of_pittsDist_tendsto (fun k => RectChain.varifold_univ_ne_top g hg _) hVm.1
          (squeeze_zero (fun k => pittsDist_nonneg (RectChain.varifold_univ_ne_top g hg _) hVm.1)
            (fun k => (hTpitts k).le)
            tendsto_one_div_add_atTop_nhds_zero_nat)
      have hJ1g_tend : Tendsto (fun k => ∫ P, J₁g P ∂((T_k k).varifold g hg)) atTop (𝓝 (-ag)) := by
        have h1 := hT_tend (BoundedContinuousFunction.mkOfCompact ⟨J₁g, hJ₁g_cont⟩)
        simpa [hJ1g_val, ag] using h1
      have hmass_tend : Tendsto (fun k => ((T_k k).mass g hg).toReal) atTop (𝓝 (V.real univ)) := by
        have h1 := hT_tend (BoundedContinuousFunction.const (Plane n M) (1 : ℝ))
        simpa [Mod2Cycle.mass, Mod2Cycle.varifold, RectChain.mass, measureReal_def] using h1
      have hev1 : ∀ᶠ k : ℕ in atTop, ∫ P, J₁g P ∂((T_k k).varifold g hg) ≤ -ag / 2 :=
        (hJ1g_tend.eventually (Iio_mem_nhds (by linarith : -ag < -ag / 2))).mono fun _ h => h.le
      have hev2 : ∀ᶠ k : ℕ in atTop, ((T_k k).mass g hg).toReal ≤ V.real univ + 1 :=
        (hmass_tend.eventually (Iio_mem_nhds (by linarith : V.real univ < V.real univ + 1))).mono fun _ h => h.le
      have hev3 : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ag * u₀ / 4 :=
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds (by positivity))
      obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
      -- Apply `FedererHomotopyFormula` and `lemma_4_4_flowsteps` to `T_k k` along `Ψg` on `[0, u₀]`!
      obtain ⟨push, Q, C, hC, hpush0, hpush_supp, hQ_bdry, hQ_supp, hQ_mass, hpush_mass⟩ :=
        hHom hn hm1 hmn inferInstance g hg Ψg K hΨg_sm hΨg0 hK hΨg_out hΨg_bij hΨg_imm (T_k k)
      have hJ2_bd : |∫ P, J₂g P ∂((T_k k).varifold g hg)| ≤ M₂ * ((T_k k).mass g hg).toReal := by
        haveI : IsFiniteMeasure ((T_k k).varifold g hg) := ⟨(RectChain.varifold_univ_ne_top g hg _).lt_top⟩
        calc |∫ P, J₂g P ∂((T_k k).varifold g hg)|
            ≤ ∫ P, |J₂g P| ∂((T_k k).varifold g hg) := abs_integral_le_integral_abs
          _ ≤ ∫ _P, M₂ ∂((T_k k).varifold g hg) :=
              integral_mono (hJ₂g_cont.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                (integrable_const M₂) hJ₂g_le
          _ = M₂ * ((T_k k).mass g hg).toReal := by
              rw [integral_const, smul_eq_mul, mul_comm]; rfl
      have hpush_le : ∀ u ∈ Icc 0 u₀,
          ((push u).mass g hg).toReal ≤ ((T_k k).mass g hg).toReal - (ag / 4) * u := by
        intro u hu
        have hu_abs : |u| ≤ δg := by rw [abs_of_nonneg hu.1]; exact hu.2.trans hu₀δ
        have htail := (hExpg ((T_k k).varifold g hg) (RectChain.varifold_univ_ne_top g hg _)).2.2 u hu_abs
        rw [← hpush_mass u, abs_of_nonneg hu.1] at htail
        have htail_le := (le_abs_self _).trans htail
        have hVreal : ((T_k k).varifold g hg).real univ = ((T_k k).mass g hg).toReal := rfl
        rw [hVreal] at htail_le
        have hquad : (u ^ 2 / 2) * (∫ P, J₂g P ∂((T_k k).varifold g hg)) ≤
            (M₂ / 2) * ((T_k k).mass g hg).toReal * u ^ 2 := by
          have := le_abs_self (∫ P, J₂g P ∂((T_k k).varifold g hg))
          have hu2 : 0 ≤ u ^ 2 / 2 := by positivity
          nlinarith [hJ2_bd]
        have hu3 : u ^ 3 ≤ u ^ 2 := by
          have : u ≤ 1 := hu.2.trans hu₀1
          nlinarith [hu.1]
        have hrem : (M₂ / 2) * ((T_k k).mass g hg).toReal * u ^ 2 +
            Cg * u ^ 3 * ((T_k k).mass g hg).toReal ≤ (ag / 4) * u := by
          have h1 : (M₂ / 2) * ((T_k k).mass g hg).toReal * u ^ 2 +
              Cg * u ^ 3 * ((T_k k).mass g hg).toReal ≤
              (M₂ / 2 + Cg) * (V.real univ + 1) * u₀ * u := by
            have hM2_nn : 0 ≤ M₂ := le_max_right _ _
            have hT_nn : 0 ≤ ((T_k k).mass g hg).toReal := ENNReal.toReal_nonneg
            have hsum_le : (M₂ / 2) * ((T_k k).mass g hg).toReal + Cg * ((T_k k).mass g hg).toReal ≤
                (M₂ / 2 + Cg) * (V.real univ + 1) := by nlinarith
            have hsq_le : u ^ 2 ≤ u₀ * u := by nlinarith [hu.1, hu.2]
            have hcu_le : u ^ 3 ≤ u₀ * u := hu3.trans hsq_le
            calc (M₂ / 2) * ((T_k k).mass g hg).toReal * u ^ 2 +
                  Cg * u ^ 3 * ((T_k k).mass g hg).toReal
                ≤ (M₂ / 2) * ((T_k k).mass g hg).toReal * (u₀ * u) +
                  Cg * ((T_k k).mass g hg).toReal * (u₀ * u) := by
                    nlinarith [mul_nonneg (by positivity : 0 ≤ M₂ / 2) hT_nn,
                      mul_nonneg hCg hT_nn]
              _ = ((M₂ / 2) * ((T_k k).mass g hg).toReal + Cg * ((T_k k).mass g hg).toReal) * (u₀ * u) := by ring
              _ ≤ (M₂ / 2 + Cg) * (V.real univ + 1) * (u₀ * u) :=
                    mul_le_mul_of_nonneg_right hsum_le (mul_nonneg hu₀_pos.le hu.1)
              _ = (M₂ / 2 + Cg) * (V.real univ + 1) * u₀ * u := by ring
          have h2 : (M₂ / 2 + Cg) * (V.real univ + 1) * u₀ ≤ ag / 4 := by
            nlinarith [hu₀_pos, hu₀_small]
          nlinarith [hu.1]
        have hlin : u * (∫ P, J₁g P ∂((T_k k).varifold g hg)) ≤ -(ag / 2) * u := by
          nlinarith [hu.1, hk1]
        linarith
      obtain ⟨q, seq, hseq0, hseq_end, hseq_supp, hseq_step, hseq_mass⟩ :=
        lemma_4_4_flowsteps hn hm1 hmn hSlice hPitts g hg Ψg hΨg_sm hΨg0 hΨg_imm
          K hK (T_k k) push Q C hC hpush0 hpush_supp hQ_bdry hQ_supp u₀
          (fun s t hs ht => hQ_mass s t
            (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hu₀1)
            (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hu₀1)) hpush_mass
          (δ_k k) hu₀_pos.le (hδ_k k)
          (fun u hu => (hpush_le u hu).trans (by nlinarith [hu.1, hag, hδ_k k]))
      have ham_lb := (hTam k) q seq hseq0 (fun i => (hseq_supp i).trans hKU) hseq_step hseq_mass
      rw [hseq_end] at ham_lb
      have hup := hpush_le u₀ ⟨hu₀_pos.le, le_rfl⟩
      linarith
    -- Apply `hJ1_nonneg` to `Φ` and to `Φ_rev(s, x) = Φ(-s, x)`!
    have hge0 : 0 ≤ ∫ P, J₁ P ∂V := hJ1_nonneg Φ hΦ hΦ0 hΦout J₁ hV_deriv
    let Φ_rev : ℝ × M → M := fun p => Φ (-p.1, p.2)
    have hΦrev_sm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ_rev :=
      hΦ.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    have hΦrev0 : ∀ x, Φ_rev (0, x) = x := fun x => by simp [Φ_rev, hΦ0]
    have hΦrev_out : ∀ s x, x ∉ K → Φ_rev (s, x) = x := fun s x hx => hΦout (-s) x hx
    have hrev_deriv : HasDerivAt (fun s => ∫ P, planeJacobian g (fun x => Φ_rev (s, x)) P ∂V)
        (∫ P, (-J₁ P) ∂V) 0 := by
      have h1 : HasDerivAt (fun s => ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V)
          (∫ P, J₁ P ∂V) (-(0 : ℝ)) := by simpa using hV_deriv
      have h2 := h1.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
      have h3 : HasDerivAt (fun s => ∫ P, planeJacobian g (fun x => Φ_rev (s, x)) P ∂V)
          ((∫ P, J₁ P ∂V) * (-1)) 0 :=
        h2.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      simpa [integral_neg] using h3
    have hle0 : 0 ≤ ∫ P, (-J₁ P) ∂V := hJ1_nonneg Φ_rev hΦrev_sm hΦrev0 hΦrev_out (fun P => -J₁ P) hrev_deriv
    rw [integral_neg] at hle0
    linarith
  -- Step 2: Now prove stability (`0 ≤ ∫ J₂ ∂V`) by choosing `Φ` or `Φ_rev` per `T_k` so `∫ J₁ ∂|T_k| ≤ 0`!
  refine ⟨hstat, fun Φ K hΦ hΦ0 hK hKU hΦout => ?_⟩
  obtain ⟨δ_c, C_c, J₁, J₂, hδ_c, hC_c, hJ₁_cont, hJ₂_cont, hExp⟩ :=
    planeJacobian_C2_expansion g hg Φ hΦ hΦ0
  refine ⟨∫ P, J₂ P ∂V, ?_, (hExp V hVm.1).2.1⟩
  by_contra hneg; push Not at hneg
  -- Clamped global diffeo flow `Φg (u, x) = Φ (t_d * u / √(1 + u²), x)`!
  obtain ⟨t_d, ht_d, hdiffeo⟩ := exists_small_diffeo Φ hΦ hΦ0
  let α : ℝ → ℝ := fun u => t_d * u / Real.sqrt (1 + u ^ 2)
  have hα_sm : ContDiff ℝ ∞ α :=
    (contDiff_const.mul contDiff_id).div
      ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun u => by positivity)
      (fun u => (Real.sqrt_pos.mpr (by positivity)).ne')
  have hα_lt : ∀ u : ℝ, |α u| ≤ t_d := fun u => by
    rw [abs_div, abs_mul, abs_of_pos ht_d, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hle : |u| ≤ Real.sqrt (1 + u ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    nlinarith
  let Φg : ℝ × M → M := fun p => Φ (α p.1, p.2)
  have hΦg_sm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φg :=
    hΦ.comp ((hα_sm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hΦg0 : ∀ x, Φg (0, x) = x := fun x => by simp [Φg, α, hΦ0]
  have hΦg_out : ∀ u x, x ∉ K → Φg (u, x) = x := fun u x hx => hΦout (α u) x hx
  have hΦg_bij : ∀ u, Function.Bijective (fun x => Φg (u, x)) := fun u => (hdiffeo (α u) (hα_lt u)).1
  have hΦg_imm : ∀ u x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun y => Φg (u, y)) x) :=
    fun u x => (hdiffeo (α u) (hα_lt u)).2 x
  obtain ⟨δg, Cg, J₁g, J₂g, hδg, hCg, hJ₁g_cont, hJ₂g_cont, hExpg⟩ :=
    planeJacobian_C2_expansion g hg Φg hΦg_sm hΦg0
  -- Since `∫ J₁ ∂V = 0`, `α(0) = 0`, `α'(0) = t_d`, `α''(0) = 0`, we get `∫ J₂g ∂V = t_d² * ∫ J₂ ∂V < 0`!
  have hJ1_zero : ∫ P, J₁ P ∂V = 0 := (hExp V hVm.1).1.unique (hstat Φ K hΦ hΦ0 hK hKU hΦout)
  have hJ1g_zero : ∫ P, J₁g P ∂V = 0 := (hExpg V hVm.1).1.unique (hstat Φg K hΦg_sm hΦg0 hK hKU hΦg_out)
  have hJ2g_neg : ∫ P, J₂g P ∂V < 0 := by
    -- Compare the `O(u³)` Taylor expansions of `f(α u)` and `f_g(u)` around `u = 0`!
    -- For small `u > 0`, `α u = t_d * u + O(u³)`, so `f(α u) - f(0) = (∫ J₂ ∂V / 2) * (α u)² + O(u³)`
    -- while `f_g(u) - f_g(0) = (∫ J₂g ∂V / 2) * u² + O(u³)`!
    -- Dividing by `u² / 2` and sending `u → 0⁺` gives `∫ J₂g ∂V = t_d² * ∫ J₂ ∂V < 0`!
    have hα_lim : Tendsto (fun u : ℝ => α u / u) (𝓝[>] 0) (𝓝 t_d) := by
      have h1 : (fun u : ℝ => α u / u) =ᶠ[𝓝[>] 0] (fun u : ℝ => t_d / Real.sqrt (1 + u ^ 2)) := by
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        dsimp only [α]; field_simp [hu.ne']
      have h2 : Tendsto (fun u : ℝ => t_d / Real.sqrt (1 + u ^ 2)) (𝓝[>] 0) (𝓝 t_d) := by
        have hc : ContinuousAt (fun u : ℝ => t_d / Real.sqrt (1 + u ^ 2)) 0 :=
          continuousAt_const.div
            ((continuousAt_const.add (continuousAt_id.pow 2)).sqrt) (by norm_num)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact h2.congr' h1.symm
    have hfg_lim : Tendsto (fun u : ℝ =>
        ((∫ P, planeJacobian g (fun x => Φg (u, x)) P ∂V) - V.real univ) / (u ^ 2 / 2))
        (𝓝[>] 0) (𝓝 (∫ P, J₂g P ∂V)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hev : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u ∧ u ≤ δg ∧ 2 * Cg * u * V.real univ < ε := by
        refine eventually_nhdsWithin_of_forall (fun _ hu => hu) |>.and ?_
        have h1 : ∀ᶠ u : ℝ in 𝓝[>] 0, u < min δg (ε / (2 * Cg * V.real univ + 1)) :=
          nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδg (div_pos hε (by positivity))))
        filter_upwards [h1, self_mem_nhdsWithin] with u hu (hup : 0 < u)
        refine ⟨(lt_of_lt_of_le hu (min_le_left _ _)).le, ?_⟩
        have hlt : u < ε / (2 * Cg * V.real univ + 1) := lt_of_lt_of_le hu (min_le_right _ _)
        rw [lt_div_iff₀ (by positivity)] at hlt
        nlinarith [hCg, ENNReal.toReal_nonneg (a := V univ)]
      filter_upwards [hev] with u ⟨hup, huδ, hubd⟩
      have htail := (hExpg V hVm.1).2.2 u (by rw [abs_of_pos hup]; exact huδ)
      rw [hJ1g_zero, mul_zero, sub_zero, abs_of_pos hup] at htail
      rw [Real.dist_eq]
      have hdiv : ((∫ P, planeJacobian g (fun x => Φg (u, x)) P ∂V) - V.real univ) / (u ^ 2 / 2) -
          (∫ P, J₂g P ∂V) =
          (((∫ P, planeJacobian g (fun x => Φg (u, x)) P ∂V) - V.real univ) -
            (u ^ 2 / 2) * (∫ P, J₂g P ∂V)) / (u ^ 2 / 2) := by
        field_simp [hup.ne']
      rw [hdiv, abs_div, abs_of_pos (by positivity : 0 < u ^ 2 / 2), div_lt_iff₀ (by positivity)]
      calc |∫ P, planeJacobian g (fun x => Φg (u, x)) P ∂V - V.real univ - u ^ 2 / 2 * ∫ P, J₂g P ∂V|
          ≤ Cg * u ^ 3 * V.real univ := htail
        _ = (2 * Cg * u * V.real univ) * (u ^ 2 / 2) := by ring
        _ < ε * (u ^ 2 / 2) := mul_lt_mul_of_pos_right hubd (by positivity)
    have hf_lim : Tendsto (fun u : ℝ =>
        ((∫ P, planeJacobian g (fun x => Φg (u, x)) P ∂V) - V.real univ) / (u ^ 2 / 2))
        (𝓝[>] 0) (𝓝 (t_d ^ 2 * ∫ P, J₂ P ∂V)) := by
      -- Express via `f(α u) - V.real univ = ((α u)² / 2) * ∫ J₂ ∂V + O(|α u|³)`!
      have hratio : Tendsto (fun u : ℝ =>
          ((∫ P, planeJacobian g (fun x => Φ (α u, x)) P ∂V) - V.real univ) / ((α u) ^ 2 / 2))
          (𝓝[>] 0) (𝓝 (∫ P, J₂ P ∂V)) := by
        have h1 : Tendsto (fun s : ℝ =>
            ((∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) - V.real univ) / (s ^ 2 / 2))
            (𝓝[>] 0) (𝓝 (∫ P, J₂ P ∂V)) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < min δ_c (ε / (2 * C_c * V.real univ + 1)) :=
            nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ_c (div_pos hε (by positivity))))
          filter_upwards [h2, self_mem_nhdsWithin] with s hs (hsp : 0 < s)
          have htail := (hExp V hVm.1).2.2 s (by rw [abs_of_pos hsp]; exact (lt_of_lt_of_le hs (min_le_left _ _)).le)
          rw [hJ1_zero, mul_zero, sub_zero, abs_of_pos hsp] at htail
          rw [Real.dist_eq]
          have hdiv : ((∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) - V.real univ) / (s ^ 2 / 2) -
              (∫ P, J₂ P ∂V) =
              (((∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) - V.real univ) -
                (s ^ 2 / 2) * (∫ P, J₂ P ∂V)) / (s ^ 2 / 2) := by field_simp [hsp.ne']
          rw [hdiv, abs_div, abs_of_pos (by positivity : 0 < s ^ 2 / 2), div_lt_iff₀ (by positivity)]
          have hlt : s < ε / (2 * C_c * V.real univ + 1) := lt_of_lt_of_le hs (min_le_right _ _)
          rw [lt_div_iff₀ (by positivity)] at hlt
          have hbd : 2 * C_c * s * V.real univ < ε := by nlinarith [hC_c, ENNReal.toReal_nonneg (a := V univ)]
          calc |∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V - V.real univ - s ^ 2 / 2 * ∫ P, J₂ P ∂V|
              ≤ C_c * s ^ 3 * V.real univ := htail
            _ = (2 * C_c * s * V.real univ) * (s ^ 2 / 2) := by ring
            _ < ε * (s ^ 2 / 2) := mul_lt_mul_of_pos_right hbd (by positivity)
        have hα_pos : Tendsto α (𝓝[>] 0) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : ContinuousAt α 0 := hα_sm.continuous.continuousAt
            simpa [α] using hc.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
            exact div_pos (mul_pos ht_d hu) (Real.sqrt_pos.mpr (by positivity))
        exact h1.comp hα_pos
      have hmul := (hα_lim.pow 2).mul hratio
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      have hαu_pos : 0 < α u := div_pos (mul_pos ht_d hu) (Real.sqrt_pos.mpr (by positivity))
      change (α u / u) ^ 2 * ((∫ P, planeJacobian g (fun x => Φ (α u, x)) P ∂V - V.real univ) / ((α u) ^ 2 / 2)) =
        (∫ P, planeJacobian g (fun x => Φ (α u, x)) P ∂V - V.real univ) / (u ^ 2 / 2)
      field_simp [hu.ne', hαu_pos.ne']
    have heq_J2 : ∫ P, J₂g P ∂V = t_d ^ 2 * ∫ P, J₂ P ∂V := tendsto_nhds_unique hfg_lim hf_lim
    rw [heq_J2]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos ht_d) hneg
  -- Now run the sign-flip trick of the paper Lemma 4.5!
  let θ : ℝ := -(∫ P, J₂g P ∂V) / 4
  have hθ : 0 < θ := by dsimp only [θ]; linarith
  let u₀ : ℝ := min 1 (min δg (θ / (2 * Cg * (V.real univ + 1) + 1)))
  have hu₀_pos : 0 < u₀ := lt_min one_pos (lt_min hδg (div_pos hθ (by positivity)))
  have hu₀1 : u₀ ≤ 1 := min_le_left _ _
  have hu₀δ : u₀ ≤ δg := (min_le_right _ _).trans (min_le_left _ _)
  have hu₀_bd : Cg * u₀ * (V.real univ + 1) ≤ θ / 2 := by
    have h1 : u₀ ≤ θ / (2 * Cg * (V.real univ + 1) + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- Choose `T_k ∈ InAlmostMinClass U (1/(k+1)) δ_k` with `pittsDist |T_k| V < 1/(k+1)`!
  have hex_k : ∀ k : ℕ, ∃ δ > 0, ∃ T : Mod2Cycle m M,
      InAlmostMinClass g hg U (1 / ((k : ℝ) + 1)) δ T ∧
      pittsDist (T.varifold g hg) V < 1 / ((k : ℝ) + 1) :=
    fun k => ham.2 (1 / ((k : ℝ) + 1)) (by positivity)
  choose δ_k hδ_k T_k hTam hTpitts using hex_k
  have hT_tend : VarifoldTendsto (fun k => (T_k k).varifold g hg) V :=
    varifoldTendsto_of_pittsDist_tendsto (fun k => RectChain.varifold_univ_ne_top g hg _) hVm.1
      (squeeze_zero (fun k => pittsDist_nonneg (RectChain.varifold_univ_ne_top g hg _) hVm.1)
        (fun k => (hTpitts k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
  have hJ2g_tend : Tendsto (fun k => ∫ P, J₂g P ∂((T_k k).varifold g hg)) atTop (𝓝 (-4 * θ)) := by
    have h1 : Tendsto (fun k => ∫ P, J₂g P ∂((T_k k).varifold g hg)) atTop (𝓝 (∫ P, J₂g P ∂V)) :=
      hT_tend (BoundedContinuousFunction.mkOfCompact ⟨J₂g, hJ₂g_cont⟩)
    have hθ4 : ∫ P, J₂g P ∂V = -4 * θ := by dsimp only [θ]; ring
    rwa [hθ4] at h1
  have hmass_tend : Tendsto (fun k => ((T_k k).mass g hg).toReal) atTop (𝓝 (V.real univ)) := by
    have h1 := hT_tend (BoundedContinuousFunction.const (Plane n M) (1 : ℝ))
    simpa [Mod2Cycle.mass, Mod2Cycle.varifold, RectChain.mass, measureReal_def] using h1
  have hev1 : ∀ᶠ k : ℕ in atTop, ∫ P, J₂g P ∂((T_k k).varifold g hg) ≤ -2 * θ :=
    (hJ2g_tend.eventually (Iio_mem_nhds (by linarith : -4 * θ < -2 * θ))).mono fun _ h => h.le
  have hev2 : ∀ᶠ k : ℕ in atTop, ((T_k k).mass g hg).toReal ≤ V.real univ + 1 :=
    (hmass_tend.eventually (Iio_mem_nhds (by linarith : V.real univ < V.real univ + 1))).mono fun _ h => h.le
  have hev3 : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < (θ / 2) * u₀ ^ 2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
  -- Pick sign `σ ∈ {1, -1}` so that `σ * ∫ J₁g ∂|T_k| ≤ 0`, and run `Φs(u, x) = Φg(σ * u, x)` on `[0, u₀]`!
  let σ : ℝ := if ∫ P, J₁g P ∂((T_k k).varifold g hg) ≤ 0 then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_J1 : σ * (∫ P, J₁g P ∂((T_k k).varifold g hg)) ≤ 0 := by
    dsimp only [σ]; split_ifs with h
    · linarith
    · linarith
  let Φs : ℝ × M → M := fun p => Φg (σ * p.1, p.2)
  have hΦs_sm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φs :=
    hΦg_sm.comp ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst |>.prodMk contMDiff_snd)
  have hΦs0 : ∀ x, Φs (0, x) = x := fun x => by simp [Φs, hΦg0]
  have hΦs_out : ∀ u x, x ∉ K → Φs (u, x) = x := fun u x hx => hΦg_out (σ * u) x hx
  have hΦs_bij : ∀ u, Function.Bijective (fun x => Φs (u, x)) := fun u => hΦg_bij (σ * u)
  have hΦs_imm : ∀ u x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun y => Φs (u, y)) x) :=
    fun u x => hΦg_imm (σ * u) x
  obtain ⟨push, Q, C, hC, hpush0, hpush_supp, hQ_bdry, hQ_supp, hQ_mass, hpush_mass⟩ :=
    hHom hn hm1 hmn inferInstance g hg Φs K hΦs_sm hΦs0 hK hΦs_out hΦs_bij hΦs_imm (T_k k)
  have hpush_le : ∀ u ∈ Icc 0 u₀,
      ((push u).mass g hg).toReal ≤ ((T_k k).mass g hg).toReal - (θ / 2) * u ^ 2 := by
    intro u hu
    have hsu_abs : |σ * u| ≤ δg := by
      rw [abs_mul, hσ_abs, one_mul, abs_of_nonneg hu.1]; exact hu.2.trans hu₀δ
    have htail := (hExpg ((T_k k).varifold g hg) (RectChain.varifold_univ_ne_top g hg _)).2.2 (σ * u) hsu_abs
    have hpeq : ((push u).mass g hg).toReal =
        ∫ P, planeJacobian g (fun x => Φg (σ * u, x)) P ∂((T_k k).varifold g hg) := hpush_mass u
    rw [← hpeq, abs_mul, hσ_abs, one_mul, abs_of_nonneg hu.1] at htail
    have htail_le := (le_abs_self _).trans htail
    have hVreal : ((T_k k).varifold g hg).real univ = ((T_k k).mass g hg).toReal := rfl
    rw [hVreal] at htail_le
    have hsq_eq : (σ * u) ^ 2 = u ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
    rw [hsq_eq] at htail_le
    have hlin : (σ * u) * (∫ P, J₁g P ∂((T_k k).varifold g hg)) ≤ 0 := by
      have : (σ * u) * (∫ P, J₁g P ∂((T_k k).varifold g hg)) =
          u * (σ * ∫ P, J₁g P ∂((T_k k).varifold g hg)) := by ring
      rw [this]; exact mul_nonpos_of_nonneg_of_nonpos hu.1 hσ_J1
    have hquad : (u ^ 2 / 2) * (∫ P, J₂g P ∂((T_k k).varifold g hg)) ≤ -θ * u ^ 2 := by
      nlinarith [sq_nonneg u, hk1]
    have hcu : Cg * u ^ 3 * ((T_k k).mass g hg).toReal ≤ (θ / 2) * u ^ 2 := by
      have h1 : Cg * u * ((T_k k).mass g hg).toReal ≤ Cg * u₀ * (V.real univ + 1) := by
        have hT_nn : 0 ≤ ((T_k k).mass g hg).toReal := ENNReal.toReal_nonneg
        exact mul_le_mul (mul_le_mul_of_nonneg_left hu.2 hCg) hk2 hT_nn (mul_nonneg hCg hu₀_pos.le)
      calc Cg * u ^ 3 * ((T_k k).mass g hg).toReal
          = (Cg * u * ((T_k k).mass g hg).toReal) * u ^ 2 := by ring
        _ ≤ (θ / 2) * u ^ 2 := mul_le_mul_of_nonneg_right (h1.trans hu₀_bd) (sq_nonneg u)
    calc ((push u).mass g hg).toReal
        ≤ ((T_k k).mass g hg).toReal +
          (σ * u) * (∫ P, J₁g P ∂((T_k k).varifold g hg)) +
          (u ^ 2 / 2) * (∫ P, J₂g P ∂((T_k k).varifold g hg)) +
          Cg * u ^ 3 * ((T_k k).mass g hg).toReal := by linarith [htail_le]
      _ ≤ ((T_k k).mass g hg).toReal + 0 + (-θ * u ^ 2) + (θ / 2) * u ^ 2 :=
          add_le_add (add_le_add (add_le_add le_rfl hlin) hquad) hcu
      _ = ((T_k k).mass g hg).toReal - (θ / 2) * u ^ 2 := by ring
  obtain ⟨q, seq, hseq0, hseq_end, hseq_supp, hseq_step, hseq_mass⟩ :=
    lemma_4_4_flowsteps hn hm1 hmn hSlice hPitts g hg Φs hΦs_sm hΦs0 hΦs_imm
      K hK (T_k k) push Q C hC hpush0 hpush_supp hQ_bdry hQ_supp u₀
      (fun s t hs ht => hQ_mass s t
        (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hu₀1)
        (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hu₀1)) hpush_mass
      (δ_k k) hu₀_pos.le (hδ_k k)
      (fun u hu => (hpush_le u hu).trans (by nlinarith [sq_nonneg u, hθ, hδ_k k]))
  have ham_lb := (hTam k) q seq hseq0 (fun i => (hseq_supp i).trans hKU) hseq_step hseq_mass
  rw [hseq_end] at ham_lb
  have hup := hpush_le u₀ ⟨hu₀_pos.le, le_rfl⟩
  have hk3' : 1 / ((k : ℝ) + 1) < (θ / 2) * u₀ ^ 2 := hk3
  linarith

/-! ### Part 3: Helpers and Proposition 4.6 (Replacements) -/

/-- Smooth cutoff function on a closed manifold `M`: for any compact `C ⊆ U` (`IsOpen U`), there
exists `χ : M → ℝ` smooth (`ContMDiff`), equal to `1` on an open neighborhood of `C`, and with
`tsupport χ ⊆ U`. -/
theorem exists_contMDiff_cutoff {C U : Set M} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ χ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ χ ∧
      (∃ W : Set M, IsOpen W ∧ C ⊆ W ∧ ∀ x ∈ W, χ x = 1) ∧
      tsupport χ ⊆ U := by
  let A := canonicalAmbient M
  have hUc_comp : IsCompact (A.e.1 '' Uᶜ) := hU.isClosed_compl.isCompact.image A.e.2.1.continuous
  have hdisj : ∀ x ∈ C, ∃ r > 0, Metric.closedBall (A.e.1 x) r ∩ (A.e.1 '' Uᶜ) = ∅ := by
    intro x hx
    have hnot : A.e.1 x ∉ A.e.1 '' Uᶜ := by
      rintro ⟨y, hy, hyx⟩
      exact hy (A.e.2.2.1 hyx ▸ hCU hx)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUc_comp.isClosed.isOpen_compl (A.e.1 x) hnot
    refine ⟨r / 2, half_pos hr, ?_⟩
    ext z
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hz1 hz2
    exact hball (Metric.closedBall_subset_ball (half_lt_self hr) hz1) hz2
  choose r hr_pos hr_disj using fun x : C => hdisj x.1 x.2
  have hcover : C ⊆ ⋃ x : C, A.e.1 ⁻¹' Metric.ball (A.e.1 x.1) (r x / 2) := fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩
  obtain ⟨F, hF⟩ := hC.elim_finite_subcover
    (fun x : C => A.e.1 ⁻¹' Metric.ball (A.e.1 x.1) (r x / 2))
    (fun x => Metric.isOpen_ball.preimage A.e.2.1.continuous) hcover
  let bump : ∀ x : C, ContDiffBump (A.e.1 x.1) := fun x =>
    ⟨r x / 2, r x, half_pos (hr_pos x), half_lt_self (hr_pos x)⟩
  let S : Eu A.N → ℝ := fun z => ∑ x ∈ F, (bump x) z
  have hS_sm : ContDiff ℝ ∞ S :=
    ContDiff.sum fun x _ => (bump x).contDiff
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩
  let χ : M → ℝ := fun y => 1 - β (S (A.e.1 y))
  have hχ_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ χ := by
    have h1 : ContDiff ℝ ∞ (fun z : Eu A.N => 1 - β (S z)) :=
      contDiff_const.sub (β.contDiff.comp hS_sm)
    exact h1.contMDiff.comp A.e.2.1
  let W : Set M := ⋃ x ∈ F, A.e.1 ⁻¹' Metric.ball (A.e.1 x.1) (r x / 2)
  have hW_open : IsOpen W :=
    isOpen_biUnion fun x _ => Metric.isOpen_ball.preimage A.e.2.1.continuous
  have hχ_one : ∀ y ∈ W, χ y = 1 := by
    intro y hy
    rcases mem_iUnion₂.mp hy with ⟨x₀, hx₀F, hyB⟩
    have hS_ge : 1 ≤ S (A.e.1 y) := by
      have h1 : (bump x₀) (A.e.1 y) = 1 :=
        (bump x₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hyB)
      have hnn : ∀ x ∈ F, 0 ≤ (bump x) (A.e.1 y) := fun x _ => (bump x).nonneg
      calc (1 : ℝ) = (bump x₀) (A.e.1 y) := h1.symm
        _ ≤ ∑ x ∈ F, (bump x) (A.e.1 y) := Finset.single_le_sum hnn hx₀F
    have hβ0 : β (S (A.e.1 y)) = 0 := by
      refine β.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
      change (3 / 4 : ℝ) ≤ S (A.e.1 y); linarith
    simp [χ, hβ0]
  have htsupp : tsupport χ ⊆ U := by
    let K_cov : Set M := ⋃ x ∈ F, A.e.1 ⁻¹' Metric.closedBall (A.e.1 x.1) (r x)
    have hK_cl : IsClosed K_cov :=
      isClosed_biUnion_finset fun x _ => Metric.isClosed_closedBall.preimage A.e.2.1.continuous
    have hsupp_sub : Function.support χ ⊆ K_cov := by
      intro y hy
      by_contra hnot
      have hS0 : S (A.e.1 y) = 0 := by
        refine Finset.sum_eq_zero fun x hxF => ?_
        have hnotB : A.e.1 y ∉ Metric.closedBall (A.e.1 x.1) (r x) := fun hm =>
          hnot (mem_iUnion₂.mpr ⟨x, hxF, hm⟩)
        refine (bump x).zero_of_le_dist ?_
        have hgt : r x < dist (A.e.1 y) (A.e.1 x.1) := by
          simpa [Metric.mem_closedBall, not_le] using hnotB
        exact hgt.le
      have hβ1 : β (S (A.e.1 y)) = 1 := by
        rw [hS0]
        exact β.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
      exact hy (by simp [χ, hβ1])
    have hK_sub : K_cov ⊆ U := by
      intro y hy
      rcases mem_iUnion₂.mp hy with ⟨x, _, hyB⟩
      by_contra hyU
      have hmem : A.e.1 y ∈ Metric.closedBall (A.e.1 x.1) (r x) ∩ (A.e.1 '' Uᶜ) :=
        ⟨hyB, ⟨y, hyU, rfl⟩⟩
      rw [hr_disj x] at hmem
      exact hmem
    exact (closure_minimal hsupp_sub hK_cl).trans hK_sub
  exact ⟨χ, hχ_sm, ⟨W, hW_open, hF, hχ_one⟩, htsupp⟩

set_option maxHeartbeats 600000 in
/-- **2-set partition of unity for stationarity:** if `V` is stationary in open sets `U₁` and `U₂`,
then `V` is stationary in `U₁ ∪ U₂`. Proved via the closed-form split `Φ₁(s, x) = Φ(χ(x) s, x)`
and `Φ₂(s, x) = Φ((1 - χ(x)) s, x)`. -/
theorem isStationaryIn_union_of_isOpen (g : SymTensor n M) (hg : g ∈ Met n M)
    {U₁ U₂ : Set M} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (V : Measure (Plane n M)) (hV_fin : V univ ≠ ⊤)
    (h1 : IsStationaryIn g U₁ V) (h2 : IsStationaryIn g U₂ V) :
    IsStationaryIn g (U₁ ∪ U₂) V := by
  intro Φ K hΦ hΦ0 hK hKU hΦout
  -- `K \ U₂` is compact and `⊆ U₁`: build smooth `χ` with `χ = 1` on a neighborhood of `K \ U₂`
  -- and `tsupport χ ⊆ U₁`.
  have hC_comp : IsCompact (K \ U₂) := hK.diff hU₂
  have hC_sub : K \ U₂ ⊆ U₁ := fun x ⟨hxK, hx2⟩ => (hKU hxK).resolve_right hx2
  obtain ⟨χ, hχ_sm, ⟨W, hW_open, hCW, hχW⟩, hχ_tsupp⟩ := exists_contMDiff_cutoff hC_comp hU₁ hC_sub
  let Φ₁ : ℝ × M → M := fun p => Φ (χ p.2 * p.1, p.2)
  let Φ₂ : ℝ × M → M := fun p => Φ ((1 - χ p.2) * p.1, p.2)
  have hΦ₁_sm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ₁ :=
    hΦ.comp ((((hχ_sm.comp contMDiff_snd).mul contMDiff_fst)).prodMk contMDiff_snd)
  have hΦ₂_sm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ₂ :=
    hΦ.comp ((((contMDiff_const.sub (hχ_sm.comp contMDiff_snd)).mul contMDiff_fst)).prodMk contMDiff_snd)
  have hΦ₁0 : ∀ x, Φ₁ (0, x) = x := fun x => by simp [Φ₁, hΦ0]
  have hΦ₂0 : ∀ x, Φ₂ (0, x) = x := fun x => by simp [Φ₂, hΦ0]
  have hK₁_comp : IsCompact (tsupport χ) := isClosed_tsupport χ |>.isCompact
  have hΦ₁_out : ∀ s x, x ∉ tsupport χ → Φ₁ (s, x) = x := fun s x hx => by
    have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [Φ₁, h0, hΦ0]
  let K₂ : Set M := K \ W
  have hK₂_comp : IsCompact K₂ := hK.diff hW_open
  have hK₂_sub : K₂ ⊆ U₂ := fun x ⟨hxK, hxW⟩ => by
    by_contra hx2
    exact hxW (hCW ⟨hxK, hx2⟩)
  have hΦ₂_out : ∀ s x, x ∉ K₂ → Φ₂ (s, x) = x := fun s x hx => by
    by_cases hxK : x ∈ K
    · have hxW : x ∈ W := by by_contra hnot; exact hx ⟨hxK, hnot⟩
      simp [Φ₂, hχW x hxW, hΦ0]
    · exact hΦout _ x hxK
  obtain ⟨_, _, J₁, _, _, _, hJ₁_cont, _, hExp⟩ := planeJacobian_C2_expansion g hg Φ hΦ hΦ0
  obtain ⟨_, _, J₁₁, _, _, _, hJ₁₁_cont, _, hExp₁⟩ := planeJacobian_C2_expansion g hg Φ₁ hΦ₁_sm hΦ₁0
  obtain ⟨_, _, J₁₂, _, _, _, hJ₁₂_cont, _, hExp₂⟩ := planeJacobian_C2_expansion g hg Φ₂ hΦ₂_sm hΦ₂0
  -- Pointwise linearity of first variation: `J₁ P = J₁₁ P + J₁₂ P` for EVERY `P : Plane n M`!
  have hJ_add : ∀ P : Plane n M, J₁ P = J₁₁ P + J₁₂ P := by
    intro P
    have hd0 : HasDerivAt (fun s => planeJacobian g (fun x => Φ (s, x)) P) (J₁ P) 0 := by
      simpa using (hExp (Measure.dirac P) (by simp)).1
    have hd1 : HasDerivAt (fun s => planeJacobian g (fun x => Φ₁ (s, x)) P) (J₁₁ P) 0 := by
      simpa using (hExp₁ (Measure.dirac P) (by simp)).1
    have hd2 : HasDerivAt (fun s => planeJacobian g (fun x => Φ₂ (s, x)) P) (J₁₂ P) 0 := by
      simpa using (hExp₂ (Measure.dirac P) (by simp)).1
    -- Compute each derivative at `s = 0` in the chart `cM = chartAt (Eu n) P.pt`!
    let cM := chartAt (Eu n) P.pt
    let y₀ : Eu n := cM P.pt
    let b := Module.finBasis ℝ P.dir
    let d := Module.finrank ℝ P.dir
    let v : Fin d → Eu n := fun i => (b i).1
    let f : ℝ × Eu n → Eu n := fun uy => cM (Φ (uy.1, cM.symm uy.2))
    let χ_loc : Eu n → ℝ := fun y => χ (cM.symm y)
    have hf_sm : ContDiffAt ℝ ∞ f (0, y₀) := by
      have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun uy : ℝ × Eu n => Φ (uy.1, cM.symm uy.2)) (0, y₀) :=
        hΦ.contMDiffAt.comp (0, y₀) (contMDiffAt_fst.prodMk
          (((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
            (cM.open_target.mem_nhds (mem_chart_target _ _))).comp (0, y₀) contMDiffAt_snd))
      have h0 : Φ (0, cM.symm y₀) = P.pt := by rw [cM.left_inv (mem_chart_source _ _), hΦ0]
      have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ f (0, y₀) :=
        ((contMDiffOn_chart (n := ∞) (x := P.pt)).contMDiffAt
          (cM.open_source.mem_nhds (by rw [h0]; exact mem_chart_source _ _))).comp (0, y₀) h1
      have h2' : ContMDiffAt 𝓘(ℝ, ℝ × Eu n) 𝓘(ℝ, Eu n) ∞ f (0, y₀) := by
        rw [contMDiffAt_iff] at h2 ⊢; simpa using h2
      exact contMDiffAt_iff_contDiffAt.mp h2'
    have hχ_loc_sm : ContDiffAt ℝ ∞ χ_loc y₀ := by
      have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ χ_loc y₀ :=
        hχ_sm.contMDiffAt.comp y₀ ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
          (cM.open_target.mem_nhds (mem_chart_target _ _)))
      exact contMDiffAt_iff_contDiffAt.mp h1
    have hχ0_eq : χ_loc y₀ = χ P.pt := by
      simp [χ_loc, y₀, cM.left_inv (mem_chart_source _ _)]
    -- Helper: for ANY smooth scalar function `α : M → ℝ` with `α_loc y = α (cM.symm y)`, compute
    -- the derivative of `s ↦ planeJacobian g (fun x => Φ (α x * s, x)) P` at `s = 0` explicitly as
    -- a linear function of `(α P.pt, fderiv ℝ α_loc y₀)`!
    let g_loc : Eu n → Bil n := SymTensor.coord g P.pt
    have hg_loc_sm : ContDiffAt ℝ ∞ g_loc y₀ :=
      ((isRep_symTensor (n := n) (M := M)).smooth g P.pt).contDiffAt
        (cM.open_target.mem_nhds (mem_chart_target _ _))
    let D1f : ℝ × Eu n → Eu n := fun p => fderiv ℝ f p (1, 0)
    let D2f : ℝ × Eu n → (Eu n →L[ℝ] Eu n) := fun p =>
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ (Eu n))
    have hD1f_diff : DifferentiableAt ℝ (fun t : ℝ => D1f (t, y₀)) 0 := by
      have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) (0, y₀) := hf_sm.fderiv_right (by simp)
      exact (ContinuousLinearMap.apply ℝ (Eu n) ((1 : ℝ), (0 : Eu n))).differentiableAt.comp 0
        ((hfd.differentiableAt (by simp)).comp (f := fun t : ℝ => (t, y₀)) 0
          (differentiableAt_id.prodMk (differentiableAt_const _)))
    have hD2f_diff : DifferentiableAt ℝ (fun t : ℝ => D2f (t, y₀)) 0 := by
      have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) (0, y₀) := hf_sm.fderiv_right (by simp)
      exact (((ContinuousLinearMap.compL ℝ (Eu n) (ℝ × Eu n) (Eu n)).flip
        (ContinuousLinearMap.inr ℝ ℝ (Eu n))).differentiableAt).comp 0
        ((hfd.differentiableAt (by simp)).comp (f := fun t : ℝ => (t, y₀)) 0
          (differentiableAt_id.prodMk (differentiableAt_const _)))
    have hg_path_diff : DifferentiableAt ℝ (fun t : ℝ => g_loc (f (t, y₀))) 0 := by
      have hf0 : f (0, y₀) = y₀ := by simp [f, y₀, cM.left_inv (mem_chart_source _ _), hΦ0]
      have hg_d : DifferentiableAt ℝ g_loc (f (0, y₀)) := by
        rw [hf0]; exact hg_loc_sm.differentiableAt (by simp)
      exact hg_d.comp (0 : ℝ)
        ((hf_sm.differentiableAt (by simp)).comp (f := fun t : ℝ => (t, y₀)) 0
          (differentiableAt_id.prodMk (differentiableAt_const _)))
    have hD2f0 : D2f (0, y₀) = ContinuousLinearMap.id ℝ (Eu n) := by
      have hconst : (fun y : Eu n => f (0, y)) =ᶠ[𝓝 y₀] id := by
        filter_upwards [cM.open_target.mem_nhds (mem_chart_target _ _)] with y hy
        simp [f, hΦ0, cM.right_inv hy]
      have h1 : fderiv ℝ (fun y : Eu n => f (0, y)) y₀ = ContinuousLinearMap.id ℝ (Eu n) := by
        rw [hconst.fderiv_eq, fderiv_id]
      have h2 : fderiv ℝ (fun y : Eu n => f (0, y)) y₀ = D2f (0, y₀) := by
        have hinr : HasFDerivAt (fun y : Eu n => ((0 : ℝ), y))
            (ContinuousLinearMap.inr ℝ ℝ (Eu n)) y₀ := by
          have h := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) y₀)
          simpa [ContinuousLinearMap.inr] using h
        exact ((hf_sm.differentiableAt (by simp)).hasFDerivAt.comp y₀ hinr).fderiv
      rw [← h2, h1]
    have hg0_eq : g_loc (f (0, y₀)) = g_loc y₀ := by
      have hf0 : f (0, y₀) = y₀ := by simp [f, y₀, cM.left_inv (mem_chart_source _ _), hΦ0]
      rw [hf0]
    let B0 : Matrix (Fin d) (Fin d) ℝ := gram g P.pt fun i => (b i).1
    have hB0_pos : 0 < B0.det :=
      det_gram_pos hg P.pt (b.linearIndependent.map' P.dir.subtype (Submodule.ker_subtype P.dir))
    -- Derivative formula for `Φ_α(s, x) = Φ(α x * s, x)` in terms of `(a₀, da₀) = (α P.pt, fderiv (α ∘ cM.symm) y₀)`:
    let dGram : ℝ → (Eu n →L[ℝ] ℝ) → Matrix (Fin d) (Fin d) ℝ := fun a₀ da₀ =>
      Matrix.of fun i j =>
        a₀ * (deriv (fun t => g_loc (f (t, y₀))) 0 (v i) (v j)) +
        g_loc y₀ (a₀ • (deriv (fun t => D2f (t, y₀)) 0 (v i)) + (da₀ (v i)) • D1f (0, y₀)) (v j) +
        g_loc y₀ (v i) (a₀ • (deriv (fun t => D2f (t, y₀)) 0 (v j)) + (da₀ (v j)) • D1f (0, y₀))
    let dDet : Matrix (Fin d) (Fin d) ℝ → ℝ := fun M' =>
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
        ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, B0 (σ j) j) * M' (σ i) i
    have hderiv_alpha : ∀ (α : M → ℝ) (hα : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ α),
        HasDerivAt (fun s => planeJacobian g (fun x => Φ (α x * s, x)) P)
          ((dDet (dGram (α P.pt) (fderiv ℝ (fun y => α (cM.symm y)) y₀)) / B0.det) / 2) 0 := by
      intro α hα
      let α_loc : Eu n → ℝ := fun y => α (cM.symm y)
      have hα_loc_sm : ContDiffAt ℝ ∞ α_loc y₀ :=
        contMDiffAt_iff_contDiffAt.mp (hα.contMDiffAt.comp y₀
          ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
            (cM.open_target.mem_nhds (mem_chart_target _ _))))
      have hα0 : α_loc y₀ = α P.pt := by simp [α_loc, y₀, cM.left_inv (mem_chart_source _ _)]
      let Φα : ℝ × M → M := fun p => Φ (α p.2 * p.1, p.2)
      have hΦα_sm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φα :=
        hΦ.comp ((((hα.comp contMDiff_snd).mul contMDiff_fst)).prodMk contMDiff_snd)
      let fα : ℝ × Eu n → Eu n := fun sy => f (α_loc sy.2 * sy.1, sy.2)
      let D2fα : ℝ → (Eu n →L[ℝ] Eu n) := fun s =>
        s • ((fderiv ℝ α_loc y₀).smulRight (D1f (α P.pt * s, y₀))) + D2f (α P.pt * s, y₀)
      have hD2fα_deriv : ∀ w : Eu n,
          HasDerivAt (fun s => D2fα s w)
            ((α P.pt) • (deriv (fun t => D2f (t, y₀)) 0 w) + (fderiv ℝ α_loc y₀ w) • D1f (0, y₀)) 0 := by
        intro w
        have h1 : HasDerivAt (fun s : ℝ => s * (fderiv ℝ α_loc y₀ w)) (fderiv ℝ α_loc y₀ w) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ α_loc y₀ w)
        have h2 : HasDerivAt (fun s : ℝ => D1f (α P.pt * s, y₀))
            ((α P.pt) • deriv (fun t => D1f (t, y₀)) 0) 0 := by
          have hd0 : HasDerivAt (fun t : ℝ => D1f (t, y₀)) (deriv (fun t => D1f (t, y₀)) 0) (α P.pt * 0) := by
            simpa [mul_zero] using hD1f_diff.hasDerivAt
          have hc : HasDerivAt ((fun t : ℝ => D1f (t, y₀)) ∘ fun s : ℝ => α P.pt * s)
              ((α P.pt) • deriv (fun t => D1f (t, y₀)) 0) (0 : ℝ) := by
            simpa [mul_zero, smul_eq_mul] using
              hd0.scomp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (α P.pt))
          exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hterm1 : HasDerivAt (fun s : ℝ => (s * fderiv ℝ α_loc y₀ w) • D1f (α P.pt * s, y₀))
            ((fderiv ℝ α_loc y₀ w) • D1f (0, y₀)) 0 := by
          have hsm : HasDerivAt (fun s : ℝ => (s * fderiv ℝ α_loc y₀ w) • D1f (α P.pt * s, y₀))
              ((0 * fderiv ℝ α_loc y₀ w) • (α P.pt • deriv (fun t => D1f (t, y₀)) 0) +
                (fderiv ℝ α_loc y₀ w) • D1f (α P.pt * 0, y₀)) 0 :=
            h1.smul h2
          simpa [zero_mul, mul_zero, zero_smul, zero_add] using hsm
        have hterm2 : HasDerivAt (fun s : ℝ => D2f (α P.pt * s, y₀) w)
            ((α P.pt) • deriv (fun t => D2f (t, y₀)) 0 w) 0 := by
          have hd_ev0 : HasDerivAt (fun t : ℝ => D2f (t, y₀) w) (deriv (fun t => D2f (t, y₀)) 0 w) 0 :=
            ((ContinuousLinearMap.apply ℝ (Eu n) w).hasFDerivAt.comp_hasDerivAt 0 hD2f_diff.hasDerivAt).congr_of_eventuallyEq
              (Eventually.of_forall fun _ => rfl)
          have hd_ev : HasDerivAt (fun t : ℝ => D2f (t, y₀) w) (deriv (fun t => D2f (t, y₀)) 0 w) (α P.pt * 0) := by
            simpa [mul_zero] using hd_ev0
          have hc : HasDerivAt ((fun t : ℝ => D2f (t, y₀) w) ∘ fun s : ℝ => α P.pt * s)
              ((α P.pt) • deriv (fun t => D2f (t, y₀)) 0 w) (0 : ℝ) := by
            simpa [mul_zero, smul_eq_mul] using
              hd_ev.scomp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (α P.pt))
          exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        have hsum := hterm2.add hterm1
        refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        simp only [D2fα, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smulRight_apply, smul_smul]
        rw [add_comm]
        rfl
      have hgα_deriv : HasDerivAt (fun s => g_loc (f (α P.pt * s, y₀)))
          ((α P.pt) • deriv (fun t => g_loc (f (t, y₀))) 0) 0 := by
        have hd0 : HasDerivAt (fun t : ℝ => g_loc (f (t, y₀))) (deriv (fun t => g_loc (f (t, y₀))) 0) (α P.pt * 0) := by
          simpa [mul_zero] using hg_path_diff.hasDerivAt
        have hc : HasDerivAt ((fun t : ℝ => g_loc (f (t, y₀))) ∘ fun s : ℝ => α P.pt * s)
            ((α P.pt) • deriv (fun t => g_loc (f (t, y₀))) 0) (0 : ℝ) := by
          simpa [mul_zero, smul_eq_mul] using
            hd0.scomp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (α P.pt))
        exact hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      -- Entrywise derivative of the Gram matrix `Aα(s)` at `s = 0`!
      let Aα : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s =>
        gram g (Φα (s, P.pt)) fun i => mfderiv (𝓡 n) (𝓡 n) (fun x => Φα (s, x)) P.pt (v i)
      have hAα_eq_loc : ∀ᶠ s : ℝ in 𝓝 0, ∀ i j : Fin d,
          Aα s i j = g_loc (f (α P.pt * s, y₀)) (D2fα s (v i)) (D2fα s (v j)) := by
        have hmem : ∀ᶠ s : ℝ in 𝓝 0, Φα (s, P.pt) ∈ cM.source := by
          have hc : Continuous (fun s => Φα (s, P.pt)) :=
            hΦα_sm.continuous.comp (continuous_id.prodMk continuous_const)
          have h0 : Φα (0, P.pt) = P.pt := by simp [Φα, hΦ0]
          exact hc.continuousAt (cM.open_source.mem_nhds (by rw [h0]; exact mem_chart_source _ _))
        have hdiff_f : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ f (α P.pt * s, y₀) := by
          have hcd : ∀ᶠ p : ℝ × Eu n in 𝓝 (α P.pt * (0 : ℝ), y₀), ContDiffAt ℝ 1 f p := by
            rw [mul_zero]; exact (hf_sm.of_le (by simp)).eventually (by simp)
          have hpc : ContinuousAt (fun s : ℝ => (α P.pt * s, y₀)) 0 :=
            (continuousAt_const.mul continuousAt_id).prodMk continuousAt_const
          exact (hpc.eventually hcd).mono fun s hs => hs.differentiableAt (by simp)
        filter_upwards [hmem, hdiff_f] with s hs hdf
        -- Show `fderiv ℝ (fun y => fα (s, y)) y₀ = D2fα s`!
        have hfd_fα : fderiv ℝ (fun y => fα (s, y)) y₀ = D2fα s := by
          have hmap : HasFDerivAt (fun y : Eu n => (α_loc y * s, y))
              (((ContinuousLinearMap.inl ℝ ℝ (Eu n)).comp (s • fderiv ℝ α_loc y₀)) +
                ContinuousLinearMap.inr ℝ ℝ (Eu n)) y₀ := by
            have h1 : HasFDerivAt (fun y : Eu n => α_loc y * s) (s • fderiv ℝ α_loc y₀) y₀ := by
              have h := (hα_loc_sm.differentiableAt (by simp)).hasFDerivAt.mul_const s
              simpa [mul_comm, smul_eq_mul] using h
            have h2 := h1.prodMk (hasFDerivAt_id (𝕜 := ℝ) y₀)
            have hclm : ((s • fderiv ℝ α_loc y₀).prod (ContinuousLinearMap.id ℝ (Eu n))) =
                ((ContinuousLinearMap.inl ℝ ℝ (Eu n)).comp (s • fderiv ℝ α_loc y₀)) +
                  ContinuousLinearMap.inr ℝ ℝ (Eu n) := by
              apply ContinuousLinearMap.ext; intro w; apply Prod.ext <;> simp
            rw [hclm] at h2
            exact h2
          have hdf' : HasFDerivAt f (fderiv ℝ f (α_loc y₀ * s, y₀)) (α_loc y₀ * s, y₀) := by
            rw [hα0]; exact hdf.hasFDerivAt
          have hcomp := hdf'.comp (f := fun y : Eu n => (α_loc y * s, y)) y₀ hmap
          change fderiv ℝ (f ∘ fun y : Eu n => (α_loc y * s, y)) y₀ = D2fα s
          rw [hcomp.fderiv]
          apply ContinuousLinearMap.ext
          intro w
          simp only [D2fα, D1f, D2f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
          rw [hα0, map_add]
          congr 1
          rw [show (s • (fderiv ℝ α_loc y₀) w, (0 : Eu n)) =
              (s * (fderiv ℝ α_loc y₀) w) • ((1 : ℝ), (0 : Eu n)) from
                Prod.ext (by simp [smul_eq_mul]) (by simp),
            ContinuousLinearMap.map_smul, smul_smul]
        -- Connect `mfderiv (Φα s) P.pt` with `fderiv (fα s) y₀ = D2fα s` via `chartD`!
        have hd_cM : MDifferentiableAt (𝓡 n) (𝓡 n) cM (Φα (s, P.pt)) :=
          ((contMDiffOn_chart (n := ∞)).contMDiffAt (cM.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
        have hd_Φαs : MDifferentiableAt (𝓡 n) (𝓡 n) (fun x => Φα (s, x)) P.pt :=
          (hΦα_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) P.pt
        have hd_cMs : MDifferentiableAt (𝓡 n) (𝓡 n) cM.symm y₀ :=
          ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
            (cM.open_target.mem_nhds (mem_chart_target _ _))).mdifferentiableAt (by simp)
        have hcomp_f : mfderiv (𝓡 n) (𝓡 n) (fun y => fα (s, y)) y₀ =
            (mfderiv (𝓡 n) (𝓡 n) cM (Φα (s, P.pt))).comp
              (mfderiv (𝓡 n) (𝓡 n) (fun x => Φα (s, x)) P.pt) := by
          have h1 : (fun y => fα (s, y)) = (cM ∘ fun x => Φα (s, x)) ∘ cM.symm := rfl
          have hsymm_eq : cM.symm y₀ = P.pt := cM.left_inv (mem_chart_source _ _)
          have hmd1 : MDifferentiableAt (𝓡 n) (𝓡 n) (cM ∘ fun x => Φα (s, x)) (cM.symm y₀) := by
            rw [hsymm_eq]; exact hd_cM.comp P.pt hd_Φαs
          have hcD : mfderiv (𝓡 n) (𝓡 n) cM.symm y₀ = ContinuousLinearMap.id ℝ (Eu n) :=
            chartD_self P.pt
          rw [h1, mfderiv_comp y₀ hmd1 hd_cMs, hsymm_eq, mfderiv_comp P.pt hd_cM hd_Φαs, hcD]
          rfl
        have hf_eq : f (α P.pt * s, y₀) = cM (Φα (s, P.pt)) := by
          simp [f, Φα, y₀, cM.left_inv (mem_chart_source _ _)]
        have hf_tgt : f (α P.pt * s, y₀) ∈ cM.target := by rw [hf_eq]; exact cM.map_source hs
        have hd_cMs' : MDifferentiableAt (𝓡 n) (𝓡 n) cM.symm (f (α P.pt * s, y₀)) :=
          ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
            (cM.open_target.mem_nhds hf_tgt)).mdifferentiableAt (by simp)
        have hinv_deriv :
            (chartD P.pt (f (α P.pt * s, y₀))).comp (mfderiv (𝓡 n) (𝓡 n) cM (Φα (s, P.pt))) =
              ContinuousLinearMap.id ℝ (Eu n) := by
          have hd' : MDifferentiableAt (𝓡 n) (𝓡 n) cM.symm (cM (Φα (s, P.pt))) := by
            rwa [← hf_eq]
          have hcomp2 : (mfderiv (𝓡 n) (𝓡 n) cM.symm (cM (Φα (s, P.pt)))).comp
              (mfderiv (𝓡 n) (𝓡 n) cM (Φα (s, P.pt))) =
              mfderiv (𝓡 n) (𝓡 n) (cM.symm ∘ cM) (Φα (s, P.pt)) :=
            (mfderiv_comp (Φα (s, P.pt)) hd' hd_cM).symm
          have hev : (cM.symm ∘ cM) =ᶠ[𝓝 (Φα (s, P.pt))] id := by
            filter_upwards [cM.open_source.mem_nhds hs] with z hz
            exact cM.left_inv hz
          have hpt_eq : (cM.symm ∘ cM) (Φα (s, P.pt)) = Φα (s, P.pt) := cM.left_inv hs
          have hmf_id : mfderiv (𝓡 n) (𝓡 n) (cM.symm ∘ cM) (Φα (s, P.pt)) =
              ContinuousLinearMap.id ℝ (Eu n) := by
            have hd_comp : MDifferentiableAt (𝓡 n) (𝓡 n) (cM.symm ∘ cM) (Φα (s, P.pt)) :=
              hd'.comp (Φα (s, P.pt)) hd_cM
            have hwr : writtenInExtChartAt (𝓡 n) (𝓡 n) (Φα (s, P.pt)) (cM.symm ∘ cM) =ᶠ[𝓝 (extChartAt (𝓡 n) (Φα (s, P.pt)) (Φα (s, P.pt)))] id := by
              let c2 := extChartAt (𝓡 n) (Φα (s, P.pt))
              have hcont : ContinuousAt c2.symm (c2 (Φα (s, P.pt))) :=
                (continuousOn_extChartAt_symm (Φα (s, P.pt))).continuousAt (extChartAt_target_mem_nhds (Φα (s, P.pt)))
              have hmap : c2.symm (c2 (Φα (s, P.pt))) = Φα (s, P.pt) :=
                c2.left_inv (mem_extChartAt_source (Φα (s, P.pt)))
              have hev0 : ∀ᶠ x in 𝓝 (c2.symm (c2 (Φα (s, P.pt)))), (cM.symm ∘ cM) x = x := by
                rw [hmap]; exact hev
              have hev1 : ∀ᶠ z in 𝓝 (c2 (Φα (s, P.pt))), (cM.symm ∘ cM) (c2.symm z) = c2.symm z :=
                hcont.tendsto.eventually hev0
              filter_upwards [hev1, extChartAt_target_mem_nhds (Φα (s, P.pt))] with z hz hzt
              simp only [writtenInExtChartAt, Function.comp_apply]
              rw [show cM.symm (cM (Φα (s, P.pt))) = Φα (s, P.pt) from hpt_eq,
                show cM.symm (cM ((extChartAt (𝓡 n) (Φα (s, P.pt))).symm z)) =
                  (extChartAt (𝓡 n) (Φα (s, P.pt))).symm z from hz]
              exact (extChartAt (𝓡 n) (Φα (s, P.pt))).right_inv hzt
            apply ContinuousLinearMap.ext
            intro u
            rw [mfderiv, ite_eq_left hd_comp]
            have hr : range (𝓡 n) = univ := Set.range_id
            rw [hr, fderivWithin_univ, hwr.fderiv_eq, fderiv_id]
            rfl
          rw [hmf_id] at hcomp2
          change (mfderiv (𝓡 n) (𝓡 n) cM.symm (f (α P.pt * s, y₀))).comp
              (mfderiv (𝓡 n) (𝓡 n) cM (Φα (s, P.pt))) = ContinuousLinearMap.id ℝ (Eu n)
          rw [hf_eq]
          exact hcomp2
        have hcancel : ∀ w : Eu n,
            chartD P.pt (f (α P.pt * s, y₀)) (D2fα s w) =
              mfderiv (𝓡 n) (𝓡 n) (fun x => Φα (s, x)) P.pt w := by
          intro w
          have hmf_fd : mfderiv (𝓡 n) (𝓡 n) (fun y => fα (s, y)) y₀ = fderiv ℝ (fun y => fα (s, y)) y₀ :=
            mfderiv_eq_fderiv
          rw [← hfd_fα, ← hmf_fd, hcomp_f]
          have h1 := congrArg (fun L : Eu n →L[ℝ] Eu n => L (mfderiv (𝓡 n) (𝓡 n) (fun x => Φα (s, x)) P.pt w))
            hinv_deriv
          exact h1
        have hsymm_pt : cM.symm (f (α P.pt * s, y₀)) = Φα (s, P.pt) := by
          rw [hf_eq]; exact cM.left_inv hs
        intro i j
        simp only [Aα, gram, Matrix.of_apply, g_loc, SymTensor.coord,
          ContinuousLinearMap.bilinearComp_apply]
        change g.1 (Φα (s, P.pt)) (mfderiv (𝓡 n) (𝓡 n) (fun x => Φα (s, x)) P.pt (v i))
            (mfderiv (𝓡 n) (𝓡 n) (fun x => Φα (s, x)) P.pt (v j)) =
          g.1 (cM.symm (f (α P.pt * s, y₀))) (chartD P.pt (f (α P.pt * s, y₀)) (D2fα s (v i)))
            (chartD P.pt (f (α P.pt * s, y₀)) (D2fα s (v j)))
        rw [hsymm_pt, hcancel (v i), hcancel (v j)]
      have hAα_ent : ∀ i j : Fin d,
          HasDerivAt (fun s => Aα s i j) (dGram (α P.pt) (fderiv ℝ α_loc y₀) i j) 0 := by
        intro i j
        have h1 : HasDerivAt (fun s => g_loc (f (α P.pt * s, y₀)) (D2fα s (v i)))
            (((α P.pt) • deriv (fun t => g_loc (f (t, y₀))) 0) (v i) +
              g_loc y₀ ((α P.pt) • deriv (fun t => D2f (t, y₀)) 0 (v i) +
                (fderiv ℝ α_loc y₀ (v i)) • D1f (0, y₀))) 0 := by
          have h := hgα_deriv.clm_apply (hD2fα_deriv (v i))
          have hD0 : D2fα 0 (v i) = v i := by simp [D2fα, hD2f0]
          simpa [hD0, mul_zero, hg0_eq] using h
        have h2 := h1.clm_apply (hD2fα_deriv (v j))
        have hD0j : D2fα 0 (v j) = v j := by simp [D2fα, hD2f0]
        have hD0i : D2fα 0 (v i) = v i := by simp [D2fα, hD2f0]
        have hval : ((α P.pt • deriv (fun t => g_loc (f (t, y₀))) 0) (v i) +
              g_loc y₀ (α P.pt • deriv (fun t => D2f (t, y₀)) 0 (v i) +
                fderiv ℝ α_loc y₀ (v i) • D1f (0, y₀))) (v j) +
            g_loc (f (α P.pt * 0, y₀)) (D2fα 0 (v i))
              (α P.pt • deriv (fun t => D2f (t, y₀)) 0 (v j) +
                fderiv ℝ α_loc y₀ (v j) • D1f (0, y₀)) =
            dGram (α P.pt) (fderiv ℝ α_loc y₀) i j := by
          simp only [dGram, Matrix.of_apply, mul_zero, hD0i, hg0_eq, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [hD0j, hval] at h2
        exact h2.congr_of_eventuallyEq (hAα_eq_loc.mono fun s hs => hs i j)
      have hAα0 : Aα 0 = B0 := by
        ext i j
        have hΦα0_d : mfderiv (𝓡 n) (𝓡 n) (fun x => Φα (0, x)) P.pt =
            ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) P.pt) := by
          have heq : (fun x => Φα (0, x)) = id := funext fun x => by simp [Φα, hΦ0]
          rw [heq, mfderiv_id]
        simp only [Aα, B0, gram, Matrix.of_apply, hΦα0_d, ContinuousLinearMap.id_apply]
        have hpt0 : Φα (0, P.pt) = P.pt := by simp [Φα, hΦ0]
        rw [hpt0]; rfl
      have hdet : HasDerivAt (fun s => (Aα s).det)
          (dDet (dGram (α P.pt) (fderiv ℝ α_loc y₀))) 0 := by
        have h1 : (fun s => (Aα s).det) =
            fun s => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, Aα s (σ i) i := by
          funext s; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
        rw [h1]
        refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.const_mul (Equiv.Perm.sign σ : ℝ) ?_
        have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin d)))
          (f := fun i s => Aα s (σ i) i)
          (f' := fun i => dGram (α P.pt) (fderiv ℝ α_loc y₀) (σ i) i)
          fun i _ => hAα_ent (σ i) i
        have hfun : (∏ i : Fin d, fun s => Aα s (σ i) i) = fun s => ∏ i : Fin d, Aα s (σ i) i := by
          funext s; simp [Finset.prod_apply]
        rw [hfun] at hprod
        simpa [hAα0, smul_eq_mul] using hprod
      have hsqrt := (hdet.div_const B0.det).sqrt (by rw [hAα0, div_self hB0_pos.ne']; norm_num)
      rw [hAα0, div_self hB0_pos.ne', Real.sqrt_one, mul_one] at hsqrt
      exact hsqrt.congr_of_eventuallyEq (Eventually.of_forall fun s => by
        unfold planeJacobian; rfl)
    -- Apply `hderiv_alpha` to `α = 1`, `α = χ`, and `α = 1 - χ`, and sum!
    have hα_1 := hderiv_alpha (fun _ => (1 : ℝ)) contMDiff_const
    have hα_χ := hderiv_alpha χ hχ_sm
    have hα_1χ := hderiv_alpha (fun x => 1 - χ x) (contMDiff_const.sub hχ_sm)
    have hJ1_val : J₁ P = (dDet (dGram 1 (fderiv ℝ (fun _ : Eu n => (1 : ℝ)) y₀)) / B0.det) / 2 := by
      have hd0' : HasDerivAt (fun s => planeJacobian g (fun x => Φ (1 * s, x)) P) (J₁ P) 0 := by
        simpa [one_mul] using hd0
      exact hd0'.unique hα_1
    have hJ11_val : J₁₁ P = (dDet (dGram (χ P.pt) (fderiv ℝ χ_loc y₀)) / B0.det) / 2 :=
      hd1.unique hα_χ
    have hJ12_val : J₁₂ P = (dDet (dGram (1 - χ P.pt) (fderiv ℝ (fun y => 1 - χ_loc y) y₀)) / B0.det) / 2 :=
      hd2.unique hα_1χ
    have hfd_1 : fderiv ℝ (fun _ : Eu n => (1 : ℝ)) y₀ = 0 := fderiv_const_apply 1
    have hfd_1χ : fderiv ℝ (fun y => 1 - χ_loc y) y₀ = -(fderiv ℝ χ_loc y₀) := by
      have hd := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) y₀).sub
        (hχ_loc_sm.differentiableAt (by simp)).hasFDerivAt
      have hd' : HasFDerivAt (fun y => 1 - χ_loc y) (0 - fderiv ℝ χ_loc y₀) y₀ := hd
      simpa using hd'.fderiv
    have hdGram_add : dGram 1 0 = dGram (χ P.pt) (fderiv ℝ χ_loc y₀) +
        dGram (1 - χ P.pt) (-(fderiv ℝ χ_loc y₀)) := by
      ext i j
      simp only [dGram, Matrix.of_apply, Matrix.add_apply, ContinuousLinearMap.zero_apply,
        ContinuousLinearMap.neg_apply, zero_smul, add_zero, one_smul, one_mul, neg_smul,
        map_add, map_smul, map_neg, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.neg_apply, smul_eq_mul]
      ring
    have hdDet_add : ∀ A B : Matrix (Fin d) (Fin d) ℝ, dDet (A + B) = dDet A + dDet B := fun A B => by
      simp only [dDet, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hJ1_val, hJ11_val, hJ12_val, hfd_1, hfd_1χ, hdGram_add, hdDet_add]
    ring
  -- Integrate `J₁ P = J₁₁ P + J₁₂ P` against `V`!
  have : IsFiniteMeasure V := ⟨hV_fin.lt_top⟩
  have hint1 : Integrable J₁₁ V :=
    hJ₁₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable J₁₂ V :=
    hJ₁₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_eq : ∫ P, J₁ P ∂V = (∫ P, J₁₁ P ∂V) + (∫ P, J₁₂ P ∂V) := by
    rw [← integral_add hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall hJ_add)
  have h0_1 : ∫ P, J₁₁ P ∂V = 0 :=
    (hExp₁ V hV_fin).1.unique (h1 Φ₁ (tsupport χ) hΦ₁_sm hΦ₁0 hK₁_comp hχ_tsupp hΦ₁_out)
  have h0_2 : ∫ P, J₁₂ P ∂V = 0 :=
    (hExp₂ V hV_fin).1.unique (h2 Φ₂ K₂ hΦ₂_sm hΦ₂0 hK₂_comp hK₂_sub hΦ₂_out)
  have h0 : ∫ P, J₁ P ∂V = 0 := by rw [hint_eq, h0_1, h0_2, add_zero]
  have hd := (hExp V hV_fin).1
  rwa [h0] at hd

/-- Two finite Borel measures on `Plane n M` with equal integrals on all continuous functions are
equal. -/
theorem measure_eq_of_forall_integral_eq {μ ν : Measure (Plane n M)}
    (hμ : μ univ ≠ ⊤) (hν : ν univ ≠ ⊤)
    (heq : ∀ f : C(Plane n M, ℝ), ∫ P, f P ∂μ = ∫ P, f P ∂ν) : μ = ν := by
  have : IsFiniteMeasure μ := ⟨hμ.lt_top⟩
  have : IsFiniteMeasure ν := ⟨hν.lt_top⟩
  let A := canonicalAmbient M
  have hopen : ∀ O : Set (Plane n M), IsOpen O → μ O = ν O := by
    intro O hO
    by_cases hOc : Oᶜ = ∅
    · have hOu : O = univ := compl_empty_iff.mp hOc
      rw [hOu]
      have h1 := heq (ContinuousMap.const _ (1 : ℝ))
      simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one, Measure.real] at h1
      exact (ENNReal.toReal_eq_toReal_iff' hμ hν).mp h1
    · have hne : (planeEmbed A '' Oᶜ).Nonempty := (Set.nonempty_iff_ne_empty.mpr hOc).image _
      have hcl : IsClosed (planeEmbed A '' Oᶜ) :=
        (hO.isClosed_compl.isCompact.image (continuous_planeEmbed A)).isClosed
      let φ : ℕ → C(Plane n M, ℝ) := fun k =>
        ⟨fun P => min 1 (((k : ℝ) + 1) * Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ)),
          continuous_const.min (continuous_const.mul
            ((Metric.continuous_infDist_pt _).comp (continuous_planeEmbed A)))⟩
      have hlim_pt : ∀ P : Plane n M, Tendsto (fun k => φ k P) atTop
          (𝓝 (O.indicator (fun _ => (1 : ℝ)) P)) := by
        intro P
        by_cases hP : P ∈ O
        · rw [Set.indicator_of_mem hP]
          have hnot : planeEmbed A P ∉ planeEmbed A '' Oᶜ := by
            rintro ⟨Q, hQ, hPQ⟩
            exact hQ (planeEmbed_injective A hPQ ▸ hP)
          have hd_pos : 0 < Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ) :=
            (hcl.notMem_iff_infDist_pos hne).mp hnot
          have hev : ∀ᶠ k : ℕ in atTop, φ k P = 1 := by
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ))
            refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
            have hge : 1 ≤ ((k : ℝ) + 1) * Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ) := by
              have h1 : 1 / Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ) < (k : ℝ) + 1 :=
                lt_of_lt_of_le hN (by exact_mod_cast (Nat.le_succ_of_le hk))
              rw [div_lt_iff₀ hd_pos] at h1
              linarith
            exact min_eq_left hge
          exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
        · rw [Set.indicator_of_notMem hP]
          have h0 : Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ) = 0 :=
            Metric.infDist_zero_of_mem ⟨P, hP, rfl⟩
          have hev : ∀ k, φ k P = 0 := fun k => by
            change min 1 (((k : ℝ) + 1) * Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ)) = 0
            rw [h0, mul_zero, min_eq_right zero_le_one]
          simp_rw [hev]
          exact tendsto_const_nhds
      have hbd : ∀ k P, ‖φ k P‖ ≤ 1 := fun k P => by
        rw [Real.norm_eq_abs]
        change |min 1 (((k : ℝ) + 1) * Metric.infDist (planeEmbed A P) (planeEmbed A '' Oᶜ))| ≤ 1
        rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg))]
        exact min_le_left _ _
      have hμ_lim : Tendsto (fun k => ∫ P, φ k P ∂μ) atTop (𝓝 (μ.real O)) := by
        have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
          (fun k => (φ k).continuous.aestronglyMeasurable) (integrable_const (μ := μ) 1)
          (fun k => Eventually.of_forall (hbd k)) (Eventually.of_forall hlim_pt)
        simpa [integral_indicator_const _ hO.measurableSet] using h
      have hν_lim : Tendsto (fun k => ∫ P, φ k P ∂ν) atTop (𝓝 (ν.real O)) := by
        have h := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
          (fun k => (φ k).continuous.aestronglyMeasurable) (integrable_const (μ := ν) 1)
          (fun k => Eventually.of_forall (hbd k)) (Eventually.of_forall hlim_pt)
        simpa [integral_indicator_const _ hO.measurableSet] using h
      have hreal : μ.real O = ν.real O := by
        have h1 : (fun k => ∫ P, φ k P ∂μ) = fun k => ∫ P, φ k P ∂ν := funext fun k => heq (φ k)
        rw [h1] at hμ_lim
        exact tendsto_nhds_unique hμ_lim hν_lim
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ O) (measure_ne_top ν O)).mp hreal
  exact MeasureTheory.ext_of_generate_finite {O : Set (Plane n M) | IsOpen O}
    BorelSpace.measurable_eq isPiSystem_isOpen hopen (hopen univ isOpen_univ)

/-- Two finite measures on `Plane n M` whose integrals agree on every continuous function
`f : C(Plane n M, ℝ)` vanishing outside `Plane.pt ⁻¹' O` (open `O ⊆ M`) have equal restrictions to
`Plane.pt ⁻¹' O`. -/
theorem measure_restrict_eq_of_integral_eq_on_open {μ ν : Measure (Plane n M)}
    (hμ : μ univ ≠ ⊤) (hν : ν univ ≠ ⊤) {O : Set M} (hO : IsOpen O)
    (heq : ∀ f : C(Plane n M, ℝ), (∀ P, P.pt ∉ O → f P = 0) → ∫ P, f P ∂μ = ∫ P, f P ∂ν) :
    μ.restrict (Plane.pt ⁻¹' O) = ν.restrict (Plane.pt ⁻¹' O) := by
  have hOm : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' O) :=
    (hO.preimage continuous_plane_pt).measurableSet
  refine measure_eq_of_forall_integral_eq
    (ne_top_of_le_ne_top hμ (Measure.restrict_le_self univ))
    (ne_top_of_le_ne_top hν (Measure.restrict_le_self univ)) fun f => ?_
  have : IsFiniteMeasure μ := ⟨hμ.lt_top⟩
  have : IsFiniteMeasure ν := ⟨hν.lt_top⟩
  by_cases hOc : Oᶜ = ∅
  · have hOu : O = univ := compl_empty_iff.mp hOc
    rw [hOu, preimage_univ, Measure.restrict_univ, Measure.restrict_univ]
    exact heq f fun P hP => (hP (hOu ▸ mem_univ P.pt)).elim
  · let A := canonicalAmbient M
    have hne : (A.e.1 '' Oᶜ).Nonempty := (Set.nonempty_iff_ne_empty.mpr hOc).image _
    have hcl : IsClosed (A.e.1 '' Oᶜ) :=
      (hO.isClosed_compl.isCompact.image A.e.2.1.continuous).isClosed
    let ψ : ℕ → C(Plane n M, ℝ) := fun k =>
      ⟨fun P => min 1 (((k : ℝ) + 1) * Metric.infDist (A.e.1 P.pt) (A.e.1 '' Oᶜ)) * f P,
        (continuous_const.min (continuous_const.mul
          ((Metric.continuous_infDist_pt _).comp (A.e.2.1.continuous.comp continuous_plane_pt)))).mul
          f.continuous⟩
    have hψ_vanish : ∀ k P, P.pt ∉ O → ψ k P = 0 := fun k P hP => by
      have h0 : Metric.infDist (A.e.1 P.pt) (A.e.1 '' Oᶜ) = 0 :=
        Metric.infDist_zero_of_mem ⟨P.pt, hP, rfl⟩
      change min 1 (((k : ℝ) + 1) * Metric.infDist (A.e.1 P.pt) (A.e.1 '' Oᶜ)) * f P = 0
      rw [h0, mul_zero, min_eq_right zero_le_one, zero_mul]
    have hlim_pt : ∀ P : Plane n M, Tendsto (fun k => ψ k P) atTop
        (𝓝 ((Plane.pt ⁻¹' O).indicator f P)) := by
      intro P
      by_cases hP : P.pt ∈ O
      · rw [Set.indicator_of_mem (show P ∈ Plane.pt ⁻¹' O from hP)]
        have hnot : A.e.1 P.pt ∉ A.e.1 '' Oᶜ := by
          rintro ⟨y, hy, hyx⟩; exact hy (A.e.2.2.1 hyx ▸ hP)
        have hd_pos : 0 < Metric.infDist (A.e.1 P.pt) (A.e.1 '' Oᶜ) :=
          (hcl.notMem_iff_infDist_pos hne).mp hnot
        have hev : ∀ᶠ k : ℕ in atTop, ψ k P = f P := by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist (A.e.1 P.pt) (A.e.1 '' Oᶜ))
          refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
          have hge : 1 ≤ ((k : ℝ) + 1) * Metric.infDist (A.e.1 P.pt) (A.e.1 '' Oᶜ) := by
            have h1 : 1 / Metric.infDist (A.e.1 P.pt) (A.e.1 '' Oᶜ) < (k : ℝ) + 1 :=
              lt_of_lt_of_le hN (by exact_mod_cast (Nat.le_succ_of_le hk))
            rw [div_lt_iff₀ hd_pos] at h1; linarith
          change min 1 (((k : ℝ) + 1) * Metric.infDist (A.e.1 P.pt) (A.e.1 '' Oᶜ)) * f P = f P
          rw [min_eq_left hge, one_mul]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      · rw [Set.indicator_of_notMem (show P ∉ Plane.pt ⁻¹' O from hP)]
        simp_rw [hψ_vanish _ P hP]
        exact tendsto_const_nhds
    have hbd : ∀ k P, ‖ψ k P‖ ≤ ‖f‖ := fun k P => by
      change ‖min 1 (((k : ℝ) + 1) * Metric.infDist (A.e.1 P.pt) (A.e.1 '' Oᶜ)) * f P‖ ≤ ‖f‖
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity)
        Metric.infDist_nonneg))]
      calc min 1 (((k : ℝ) + 1) * Metric.infDist (A.e.1 P.pt) (A.e.1 '' Oᶜ)) * ‖f P‖
          ≤ 1 * ‖f‖ := mul_le_mul (min_le_left _ _) (ContinuousMap.norm_coe_le_norm f P)
            (norm_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _
    have hμ_lim : Tendsto (fun k => ∫ P, ψ k P ∂μ) atTop (𝓝 (∫ P, f P ∂(μ.restrict (Plane.pt ⁻¹' O)))) := by
      have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => ‖f‖)
        (fun k => (ψ k).continuous.aestronglyMeasurable) (integrable_const (μ := μ) _)
        (fun k => Eventually.of_forall (hbd k)) (Eventually.of_forall hlim_pt)
      simpa [integral_indicator hOm] using h
    have hν_lim : Tendsto (fun k => ∫ P, ψ k P ∂ν) atTop (𝓝 (∫ P, f P ∂(ν.restrict (Plane.pt ⁻¹' O)))) := by
      have h := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => ‖f‖)
        (fun k => (ψ k).continuous.aestronglyMeasurable) (integrable_const (μ := ν) _)
        (fun k => Eventually.of_forall (hbd k)) (Eventually.of_forall hlim_pt)
      simpa [integral_indicator hOm] using h
    have heq_k : (fun k => ∫ P, ψ k P ∂μ) = fun k => ∫ P, ψ k P ∂ν :=
      funext fun k => heq (ψ k) (hψ_vanish k)
    rw [heq_k] at hμ_lim
    exact tendsto_nhds_unique hμ_lim hν_lim

/-- Gluing local measure equalities across an open cover of an open set `O ⊆ M`. -/
theorem measure_restrict_eq_of_open_cover {μ ν : Measure (Plane n M)} {O : Set M} (hO : IsOpen O)
    (hloc : ∀ y ∈ O, ∃ U : Set M, IsOpen U ∧ y ∈ U ∧ U ⊆ O ∧
      μ.restrict (Plane.pt ⁻¹' U) = ν.restrict (Plane.pt ⁻¹' U)) :
    μ.restrict (Plane.pt ⁻¹' O) = ν.restrict (Plane.pt ⁻¹' O) := by
  by_cases hO_emp : O = ∅
  · subst hO_emp; simp
  · choose U hU_open hyU hUO hU_eq using fun y : O => hloc y.1 y.2
    have hcov : (⋃ y : O, U y) = O := by
      ext x; constructor
      · rintro ⟨_, ⟨y, rfl⟩, hx⟩; exact hUO y hx
      · intro hx; exact mem_iUnion.mpr ⟨⟨x, hx⟩, hyU ⟨x, hx⟩⟩
    haveI : SecondCountableTopology M :=
      ((canonicalAmbient M).e.2.1.continuous.isClosedEmbedding
        (canonicalAmbient M).e.2.2.1).isInducing.secondCountableTopology
    obtain ⟨t, ht_cnt, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
    have hO_eq : (⋃ y ∈ t, U y) = O := by rw [ht_cov, hcov]
    have ht_ne : t.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, biUnion_empty] at hO_eq
      exact hO_emp hO_eq.symm
    obtain ⟨seq, hseq⟩ := ht_cnt.exists_eq_range ht_ne
    let A : ℕ → Set (Plane n M) := fun k => Plane.pt ⁻¹' U (seq k)
    have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
      ((hU_open (seq k)).preimage continuous_plane_pt).measurableSet
    have hA_union : (⋃ k, A k) = Plane.pt ⁻¹' O := by
      rw [← preimage_iUnion]
      congr 1
      rw [← hO_eq, hseq, biUnion_range]
    let D : ℕ → Set (Plane n M) := disjointed A
    have hD_meas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hA_meas
    have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed A
    have hD_sub : ∀ k, D k ⊆ A k := disjointed_subset A
    have hD_union : (⋃ k, D k) = Plane.pt ⁻¹' O := by rw [iUnion_disjointed, hA_union]
    ext s hs
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, ← hD_union, inter_iUnion,
      measure_iUnion (fun i j hij => (hD_disj hij).mono inter_subset_right inter_subset_right)
        (fun k => hs.inter (hD_meas k)),
      measure_iUnion (fun i j hij => (hD_disj hij).mono inter_subset_right inter_subset_right)
        (fun k => hs.inter (hD_meas k))]
    congr 1; funext k
    have h1 := congrArg (fun ρ : Measure (Plane n M) => ρ (s ∩ D k)) (hU_eq (seq k))
    rw [Measure.restrict_apply (hs.inter (hD_meas k)),
      Measure.restrict_apply (hs.inter (hD_meas k)),
      inter_eq_left.mpr (inter_subset_right.trans (hD_sub k))] at h1
    exact h1

/-- Every Borel restriction of a rectifiable `m`-chain's varifold is an integral `m`-varifold
(by inner regularity of Lebesgue measure on `Eu m`, decomposing each measurable piece domain into
countably many pairwise disjoint compact subsets up to measure zero). -/
theorem isIntegralVarifold_rectChain_restrict (g : SymTensor n M) (hg : g ∈ Met n M)
    (S : RectChain m M) {B : Set M} (hB : MeasurableSet[borel M] B) :
    IsIntegralVarifold m g ((S.varifold g hg).restrict (Plane.pt ⁻¹' B)) := by
  induction S using Quotient.ind with
  | _ R =>
    change IsIntegralVarifold m g ((R.varifold g).restrict (Plane.pt ⁻¹' B))
    rw [← RectRep.varifold_restrict g R hB]
    let R' := R.restrict B hB
    have hfin : R'.varifold g univ ≠ ⊤ := R'.finite g hg
    -- For each piece `j` of `R'`, decompose `R'.K j` into pairwise disjoint compact sets `C j r`
    -- with `volume (R'.K j \ ⋃ r, C j r) = 0`!
    have hdecomp : ∀ j : ℕ, ∃ C : ℕ → Set (Eu m),
        (∀ r, IsCompact (C r) ∧ C r ⊆ R'.K j) ∧
        Pairwise (Function.onFun Disjoint C) ∧
        volume (R'.K j \ ⋃ r, C r) = 0 := by
      intro j
      rcases R'.piece j with ⟨hKm, _, _, _, _, _, hcomp_cl, _, _⟩
      have hvol_fin : volume (R'.K j) ≠ ⊤ :=
        ne_top_of_le_ne_top hcomp_cl.measure_lt_top.ne (measure_mono subset_closure)
      -- Build the nested sequence `rem r = R'.K j \ ⋃ i < r, C i` directly by `Nat.rec`:
      let recBuild : ℕ → {p : Set (Eu m) × Set (Eu m) //
          IsCompact p.1 ∧ p.1 ⊆ R'.K j ∧ MeasurableSet p.2 ∧ p.2 ⊆ R'.K j} :=
        Nat.rec
          (let h0 := hKm.exists_isCompact_diff_lt hvol_fin
              (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / ((0 : ℝ) + 1))).ne';
            ⟨(h0.choose, R'.K j \ h0.choose),
              h0.choose_spec.2.1, h0.choose_spec.1,
              hKm.diff h0.choose_spec.2.1.measurableSet, diff_subset⟩)
          (fun r prev =>
            let hr := prev.2.2.2.1.exists_isCompact_diff_lt
              (ne_top_of_le_ne_top hvol_fin (measure_mono prev.2.2.2.2))
              (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (((r + 1 : ℕ) : ℝ) + 1))).ne';
            ⟨(hr.choose, prev.1.2 \ hr.choose),
              hr.choose_spec.2.1, hr.choose_spec.1.trans prev.2.2.2.2,
              prev.2.2.2.1.diff hr.choose_spec.2.1.measurableSet,
              diff_subset.trans prev.2.2.2.2⟩)
      -- Verify the exact properties of `C r := (recBuild r).1.1` and `rem r := (recBuild r).1.2`!
      let C : ℕ → Set (Eu m) := fun r => (recBuild r).1.1
      let rem : ℕ → Set (Eu m) := fun r => (recBuild r).1.2
      have hC_sub_rem : ∀ r, C (r + 1) ⊆ rem r := fun r => by
        dsimp only [C, rem, recBuild]
        exact (Classical.choose_spec ((recBuild r).2.2.2.1.exists_isCompact_diff_lt
          (ne_top_of_le_ne_top hvol_fin (measure_mono (recBuild r).2.2.2.2))
          (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (((r + 1 : ℕ) : ℝ) + 1))).ne')).1
      have hrem_step : ∀ r, rem (r + 1) = rem r \ C (r + 1) := fun _ => rfl
      have hrem_anti : Antitone rem := antitone_nat_of_succ_le fun r => by
        rw [hrem_step]; exact diff_subset
      have hrem_disj : ∀ r, Disjoint (C r) (rem r) := fun r => by
        cases r with
        | zero => exact disjoint_sdiff_self_right
        | succ r => rw [hrem_step]; exact disjoint_sdiff_self_right
      have hrem_vol : ∀ r, volume (rem r) < ENNReal.ofReal (1 / ((r : ℝ) + 1)) := fun r => by
        cases r with
        | zero =>
          dsimp only [rem, recBuild]
          simpa using (Classical.choose_spec (hKm.exists_isCompact_diff_lt hvol_fin
            (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / ((0 : ℝ) + 1))).ne')).2.2
        | succ r =>
          dsimp only [rem, recBuild]
          exact (Classical.choose_spec ((recBuild r).2.2.2.1.exists_isCompact_diff_lt
            (ne_top_of_le_ne_top hvol_fin (measure_mono (recBuild r).2.2.2.2))
            (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (((r + 1 : ℕ) : ℝ) + 1))).ne')).2.2
      have hrem_eq : ∀ r, R'.K j \ ⋃ i ≤ r, C i ⊆ rem r := by
        intro r
        induction r with
        | zero =>
          intro y ⟨hy1, hy2⟩
          have hynot : y ∉ C 0 := fun h => hy2 (mem_iUnion₂.mpr ⟨0, le_rfl, h⟩)
          exact ⟨hy1, hynot⟩
        | succ r ih =>
          intro y ⟨hy1, hy2⟩
          rw [hrem_step]
          refine ⟨ih ⟨hy1, fun h => hy2 ?_⟩, fun h => hy2 (mem_iUnion₂.mpr ⟨r + 1, le_rfl, h⟩)⟩
          rcases mem_iUnion₂.mp h with ⟨i, hi, hyi⟩
          exact mem_iUnion₂.mpr ⟨i, hi.trans (Nat.le_succ r), hyi⟩
      refine ⟨C, fun r => ⟨(recBuild r).2.1, (recBuild r).2.2.1⟩, ?_, ?_⟩
      · intro r₁ r₂ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : C r₂ ⊆ rem r₁ := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hlt
            rw [show k + r₁.succ = (r₁ + k) + 1 by omega]
            exact (hC_sub_rem (r₁ + k)).trans (hrem_anti (Nat.le_add_right r₁ k))
          exact (hrem_disj r₁).mono_right hsub
        · have hsub : C r₁ ⊆ rem r₂ := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hgt
            rw [show k + r₂.succ = (r₂ + k) + 1 by omega]
            exact (hC_sub_rem (r₂ + k)).trans (hrem_anti (Nat.le_add_right r₂ k))
          exact ((hrem_disj r₂).mono_right hsub).symm
      · refine le_antisymm ?_ bot_le
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        rw [zero_add]
        obtain ⟨r, hr⟩ := exists_nat_gt (1 / (ε : ℝ))
        have hsub : R'.K j \ ⋃ i, C i ⊆ rem r := fun y ⟨hy1, hy2⟩ =>
          hrem_eq r ⟨hy1, fun h => hy2 (by
            rcases mem_iUnion₂.mp h with ⟨i, _, hyi⟩
            exact mem_iUnion.mpr ⟨i, hyi⟩)⟩
        calc volume (R'.K j \ ⋃ i, C i)
            ≤ volume (rem r) := measure_mono hsub
          _ ≤ ENNReal.ofReal (1 / ((r : ℝ) + 1)) := (hrem_vol r).le
          _ ≤ (ε : ℝ≥0∞) := by
              rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]
              have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
              have hlt : 1 / (ε : ℝ) < (r : ℝ) + 1 := lt_trans hr (by linarith)
              rw [div_lt_iff₀ hε_pos] at hlt
              rw [div_le_iff₀ (by positivity)]
              simpa [ENNReal.coe_toReal, mul_comm] using hlt.le
    choose C hC_prop hC_disj hC_null using hdecomp
    -- Package `(Nat.unpair k).1` and `(Nat.unpair k).2` into a single `ℕ`-indexed family!
    refine ⟨hfin, fun k => R'.F (Nat.unpair k).1, fun k => C (Nat.unpair k).1 (Nat.unpair k).2,
      fun k => ?_, ?_⟩
    · let j := (Nat.unpair k).1
      let r := (Nat.unpair k).2
      rcases R'.piece j with ⟨_, _, hInj, O, hO, hclO, _, hC1, hdF⟩
      have hsub : C j r ⊆ R'.K j := (hC_prop j r).2
      refine ⟨(hC_prop j r).1, hInj.mono hsub, O, hO, hsub.trans (subset_closure.trans hclO), hC1,
        fun y hy => hdF y (subset_closure (hsub hy))⟩
    · -- Show `R'.varifold g = Measure.sum fun k => pieceVarifold g (R'.F (unpair k).1) (C (unpair k).1 (unpair k).2)`!
      have hpiece_sum : ∀ j : ℕ,
          pieceVarifold g (R'.F j) (R'.K j) =
            Measure.sum fun r => pieceVarifold g (R'.F j) (C j r) := by
        intro j
        have hvol_eq : volume.restrict (R'.K j) = Measure.sum fun r => volume.restrict (C j r) := by
          ext s hs
          rw [Measure.restrict_apply hs, Measure.sum_apply _ hs]
          simp_rw [Measure.restrict_apply hs]
          have hdisj_s : Pairwise (Function.onFun Disjoint fun r => s ∩ C j r) :=
            fun a b hab => (hC_disj j hab).mono inter_subset_right inter_subset_right
          rw [← measure_iUnion hdisj_s (fun r => hs.inter (hC_prop j r).1.measurableSet),
            ← inter_iUnion]
          have hsplit : s ∩ R'.K j = (s ∩ ⋃ r, C j r) ∪ (s ∩ (R'.K j \ ⋃ r, C j r)) := by
            ext y; constructor
            · rintro ⟨hys, hyD⟩; by_cases h : y ∈ ⋃ r, C j r
              · exact Or.inl ⟨hys, h⟩
              · exact Or.inr ⟨hys, hyD, h⟩
            · rintro (⟨hys, hyU⟩ | ⟨hys, hyD, _⟩)
              · rcases mem_iUnion.mp hyU with ⟨r, hyr⟩
                exact ⟨hys, (hC_prop j r).2 hyr⟩
              · exact ⟨hys, hyD⟩
          rw [hsplit]
          have h0 : volume (s ∩ (R'.K j \ ⋃ r, C j r)) = 0 :=
            measure_mono_null inter_subset_right (hC_null j)
          exact le_antisymm ((measure_union_le _ _).trans (by rw [h0, add_zero]))
            (measure_mono subset_union_left)
        -- Push `hvol_eq` through `withDensity` and `Measure.map (tangentPlaneMap (R'.F j))`!
        let f_dens : Eu m → ℝ≥0∞ := fun y => ENNReal.ofReal (areaDensity g (R'.F j) y)
        have hwd_eq : (volume.restrict (R'.K j)).withDensity f_dens =
            Measure.sum fun r => (volume.restrict (C j r)).withDensity f_dens := by
          ext s hs
          rw [withDensity_apply _ hs, hvol_eq, Measure.sum_apply _ hs]
          simp_rw [withDensity_apply _ hs]
          rw [Measure.restrict_sum_of_countable, lintegral_sum_measure]
        classical
        let P₀ : Plane n M := ⟨Classical.arbitrary M, ⊥⟩
        let tp : Eu m → Plane n M := fun y =>
          if y ∈ R'.K j then tangentPlaneMap (R'.F j) y else P₀
        have htp_meas : Measurable tp := by
          have hcont_on := (R'.piece j).continuousOn_tangentPlaneMap
          have hKm : MeasurableSet (R'.K j) := (R'.piece j).1
          intro s hs
          refine MeasurableSet.induction_on_open
            (C := fun t _ => MeasurableSet (tp ⁻¹' t))
            (fun U hU => ?_) (fun t _ ht => by simpa [preimage_compl] using ht.compl)
            (fun f _ _ hf => by simpa [preimage_iUnion] using MeasurableSet.iUnion hf) s hs
          obtain ⟨V, hV_open, hVU⟩ := continuousOn_iff'.mp hcont_on U hU
          have hpre : tp ⁻¹' U = (V ∩ R'.K j) ∪ (if P₀ ∈ U then (R'.K j)ᶜ else ∅) := by
            ext y
            by_cases hy : y ∈ R'.K j
            · simp only [mem_preimage, tp, hy, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff]
              constructor
              · intro h1; left
                have h2 : y ∈ R'.K j ∩ tangentPlaneMap (R'.F j) ⁻¹' U := ⟨hy, h1⟩
                rw [inter_comm, hVU] at h2
                exact ⟨h2.1, trivial⟩
              · rintro (⟨hyV, _⟩ | h2)
                · have h2 : y ∈ V ∩ R'.K j := ⟨hyV, hy⟩
                  rw [← hVU] at h2
                  exact h2.1
                · split_ifs at h2 <;> simp [hy] at h2
            · simp only [mem_preimage, tp, hy, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff]
              constructor
              · intro hP; right; simp [hP, hy]
              · rintro (⟨_, hyD⟩ | h2)
                · exact hyD.elim
                · split_ifs at h2 with hP
                  · exact hP
                  · exact h2.elim
          rw [hpre]
          split_ifs
          · exact (hV_open.measurableSet.inter hKm).union hKm.compl
          · exact (hV_open.measurableSet.inter hKm).union MeasurableSet.empty
        have hae_all : tangentPlaneMap (R'.F j) =ᵐ[(volume.restrict (R'.K j)).withDensity f_dens] tp := by
          have h0 : ((volume.restrict (R'.K j)).withDensity f_dens) (R'.K j)ᶜ = 0 := by
            rw [withDensity_apply _ (R'.piece j).1.compl,
              Measure.restrict_restrict (R'.piece j).1.compl, compl_inter_self,
              Measure.restrict_empty, lintegral_zero_measure]
          have hae : ∀ᵐ y ∂((volume.restrict (R'.K j)).withDensity f_dens), y ∈ R'.K j :=
            ae_iff.mpr h0
          filter_upwards [hae] with y hy
          simp [tp, hy]
        have hae_r : ∀ r, tangentPlaneMap (R'.F j) =ᵐ[(volume.restrict (C j r)).withDensity f_dens] tp := fun r => by
          have h0 : ((volume.restrict (C j r)).withDensity f_dens) (C j r)ᶜ = 0 := by
            rw [withDensity_apply _ (hC_prop j r).1.measurableSet.compl,
              Measure.restrict_restrict (hC_prop j r).1.measurableSet.compl, compl_inter_self,
              Measure.restrict_empty, lintegral_zero_measure]
          have hae : ∀ᵐ y ∂((volume.restrict (C j r)).withDensity f_dens), y ∈ C j r :=
            ae_iff.mpr h0
          filter_upwards [hae] with y hy
          simp [tp, (hC_prop j r).2 hy]
        change ((volume.restrict (R'.K j)).withDensity f_dens).map (tangentPlaneMap (R'.F j)) =
          Measure.sum fun r => ((volume.restrict (C j r)).withDensity f_dens).map (tangentPlaneMap (R'.F j))
        rw [Measure.map_congr hae_all, hwd_eq, Measure.map_sum htp_meas.aemeasurable]
        congr 1; funext r
        exact (Measure.map_congr (hae_r r)).symm
      change Measure.sum (fun j => pieceVarifold g (R'.F j) (R'.K j)) =
        Measure.sum (fun k => pieceVarifold g (R'.F (Nat.unpair k).1) (C (Nat.unpair k).1 (Nat.unpair k).2))
      ext s hs
      rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
      simp_rw [hpiece_sum, Measure.sum_apply _ hs]
      rw [← ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => pieceVarifold g (R'.F p.1) (C p.1 p.2) s)]
      exact (Nat.pairEquiv.symm.tsum_eq
        (fun p : ℕ × ℕ => pieceVarifold g (R'.F p.1) (C p.1 p.2) s)).symm

set_option maxHeartbeats 800000 in
/-- **Proposition 4.6 (`replace`) with Proposition 4.8 Step 1 exports:**
Let `V` be a finite stationary `m`-varifold that is almost minimizing in an open set `U ⊆ M`, and
let `K ⊆ U` be compact. Then there exist a stationary `m`-varifold `V_star` and approximating
sequences `V_seq` and `S_seq` such that:
* `V_star = V` over `M \ K`, and `V_star.real univ = V.real univ`;
* `V_star` is an integral varifold and stable over `interior K`;
* `V_seq i → V_star`, each `V_seq i` agrees with `|S_seq i|` over `interior K`, is stationary
  and stable in `interior K`, and each `S_seq i` is locally mass-minimizing in `interior K`. -/
theorem proposition_4_6_replace
    (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n - 1) [ConnectedSpace M]
    (hAllard : AllardCompactnessFixed m)
    (hMono : StationaryMonotonicity n m M)
    (hComp : FedererCycleCompactness n m M)
    (hHom : FedererHomotopyFormula n m M)
    (hSlice : FedererCoareaSlicing n m M)
    (hPitts : PittsVarifoldConvergence n m M)
    (g : SymTensor n M) (hg : g ∈ Met n M)
    (U K : Set M) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (V : Measure (Plane n M)) (hVm : IsMVarifold m V)
    (hstat : IsStationary g V)
    (ham : IsAlmostMinimizingIn m g hg U V) :
    ∃ (V_star : Measure (Plane n M))
      (V_seq : ℕ → Measure (Plane n M)) (S_seq : ℕ → Mod2Cycle m M),
      IsMVarifold m V_star ∧
      IsStationary g V_star ∧
      V_star.restrict (Plane.pt ⁻¹' Kᶜ) = V.restrict (Plane.pt ⁻¹' Kᶜ) ∧
      V_star.real univ = V.real univ ∧
      IsIntegralVarifold m g (V_star.restrict (Plane.pt ⁻¹' interior K)) ∧
      IsStableIn g (interior K) V_star ∧
      VarifoldTendsto V_seq V_star ∧
      (∀ i, IsMVarifold m (V_seq i) ∧
        (V_seq i).real univ ≤ V.real univ + 1 ∧
        (V_seq i).restrict (Plane.pt ⁻¹' interior K) =
          ((S_seq i).varifold g hg).restrict (Plane.pt ⁻¹' interior K) ∧
        IsStationaryIn g (interior K) (V_seq i) ∧
        IsStableIn g (interior K) (V_seq i) ∧
        (∀ y ∈ interior K, ∃ r > 0, geodesicBall g y r ⊆ interior K ∧
          ∀ S' : Mod2Cycle m M, (S'.1 - (S_seq i).1).support ⊆ geodesicBall g y r →
            cycleWeight g hg (S_seq i) (geodesicBall g y r) ≤
              cycleWeight g hg S' (geodesicBall g y r))) := by
  -- Choose `ε_i = 1/(i+1)`, `δ_i > 0`, `T_i ∈ InAlmostMinClass U ε_i δ_i` with `pittsDist |T_i| V < ε_i`.
  have hex_T : ∀ i : ℕ, ∃ δ > 0, ∃ T : Mod2Cycle m M,
      InAlmostMinClass g hg U (1 / ((i : ℝ) + 1)) δ T ∧
      pittsDist (T.varifold g hg) V < 1 / ((i : ℝ) + 1) :=
    fun i => ham.2 (1 / ((i : ℝ) + 1)) (by positivity)
  choose δ_raw hδ_raw T_raw hT_raw_am hT_raw_pitts using hex_T
  have hT_raw_tend : VarifoldTendsto (fun i => (T_raw i).varifold g hg) V :=
    varifoldTendsto_of_pittsDist_tendsto (fun i => RectChain.varifold_univ_ne_top g hg _) hVm.1
      (squeeze_zero (fun i => pittsDist_nonneg (RectChain.varifold_univ_ne_top g hg _) hVm.1)
        (fun i => (hT_raw_pitts i).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
  have hT_raw_mass : Tendsto (fun i => ((T_raw i).mass g hg).toReal) atTop (𝓝 (V.real univ)) := by
    have h1 := hT_raw_tend (BoundedContinuousFunction.const (Plane n M) (1 : ℝ))
    simpa [Mod2Cycle.mass, Mod2Cycle.varifold, RectChain.mass, measureReal_def] using h1
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp (hT_raw_mass (Iio_mem_nhds (by linarith : V.real univ < V.real univ + 1)))
  let ε : ℕ → ℝ := fun i => 1 / (((i + i₀ : ℕ) : ℝ) + 1)
  let δ : ℕ → ℝ := fun i => δ_raw (i + i₀)
  let T : ℕ → Mod2Cycle m M := fun i => T_raw (i + i₀)
  have hε_pos : ∀ i, 0 < ε i := fun i => by dsimp only [ε]; positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat i₀)
  have hδ_pos : ∀ i, 0 < δ i := fun i => hδ_raw (i + i₀)
  have hT_am : ∀ i, InAlmostMinClass g hg U (ε i) (δ i) (T i) := fun i => hT_raw_am (i + i₀)
  have hT_pitts : ∀ i, pittsDist ((T i).varifold g hg) V < ε i := fun i => hT_raw_pitts (i + i₀)
  have hT_mass_le : ∀ i, ((T i).mass g hg).toReal ≤ V.real univ + 1 := fun i =>
    (hi₀ (i + i₀) (Nat.le_add_left i₀ i)).le
  have hT_tend : VarifoldTendsto (fun i => (T i).varifold g hg) V :=
    fun f => (hT_raw_tend f).comp (tendsto_add_atTop_nat i₀)
  -- For each `i`, define the admissible replacement class `Adm i` and build `(V_i, S_i, S_star_i)`!
  let Adm : ℕ → Set (Mod2Cycle m M) := fun i =>
    {S : Mod2Cycle m M |
      ∃ (q : ℕ) (seq : Fin (q + 1) → Mod2Cycle m M),
        seq 0 = T i ∧ seq (Fin.last q) = S ∧
        (∀ j, ((seq j).1 - (T i).1).support ⊆ K) ∧
        (∀ j : Fin q, (((seq j.succ).1 - (seq j.castSucc).1).mass g hg).toReal ≤ δ i) ∧
        (∀ j, ((seq j).mass g hg).toReal ≤ ((T i).mass g hg).toReal + δ i)}
  have hT_mem_Adm : ∀ i, T i ∈ Adm i := fun i =>
    ⟨0, fun _ => T i, rfl, rfl,
      fun _ => by rw [RectChain.sub_eq_add, RectChain.add_self, RectChain.support_zero_eq_empty]; exact empty_subset K,
      fun j => Fin.elim0 j,
      fun _ => by linarith [hδ_pos i]⟩
  have hAdm_append : ∀ i {S : Mod2Cycle m M}, S ∈ Adm i →
      ∀ (q : ℕ) (seq : Fin (q + 1) → Mod2Cycle m M),
        seq 0 = S →
        (∀ j, ((seq j).1 - S.1).support ⊆ K) →
        (∀ j : Fin q, (((seq j.succ).1 - (seq j.castSucc).1).mass g hg).toReal ≤ δ i) →
        (∀ j, ((seq j).mass g hg).toReal ≤ ((T i).mass g hg).toReal + δ i) →
        seq (Fin.last q) ∈ Adm i := by
    intro i S ⟨q₁, seq₁, h10, h1end, h1supp, h1step, h1mass⟩ q₂ seq₂ h20 h2supp h2step h2mass
    have h2supp' : ∀ j, ((seq₂ j).1 - (T i).1).support ⊆ K := fun j => by
      have heq : (seq₂ j).1 - (T i).1 = ((seq₂ j).1 - S.1) + (S.1 - (T i).1) := by
        rw [RectChain.sub_eq_add, RectChain.sub_eq_add, RectChain.sub_eq_add,
          RectChain.add_assoc, ← RectChain.add_assoc S.1 S.1, RectChain.add_self,
          RectChain.zero_add]
      rw [heq]
      refine (RectChain.support_add_subset _ _).trans (union_subset (h2supp j) ?_)
      rw [← h1end]; exact h1supp (Fin.last q₁)
    obtain ⟨seq, h0, hend, hsupp, hstep, hmass⟩ :=
      chain_concat g hg seq₁ seq₂ (h1end.trans h20.symm)
        h1supp h2supp' h1step h2step h1mass h2mass
    exact ⟨q₁ + q₂, seq, h0.trans h10, hend, hsupp, hstep, hmass⟩
  have hAdm_lb : ∀ i S, S ∈ Adm i → ((T i).mass g hg).toReal - ε i ≤ (S.mass g hg).toReal := by
    rintro i S ⟨q, seq, h0, hend, hsupp, hstep, hmass⟩
    have := hT_am i q seq h0 (fun j => (hsupp j).trans hKU) hstep hmass
    change ((T i).mass g hg).toReal - ε i ≤ ((seq (Fin.last q)).mass g hg).toReal at this
    rwa [hend] at this
  have hAdm_supp : ∀ i S, S ∈ Adm i → (S.1 - (T i).1).support ⊆ K := by
    rintro i S ⟨q, seq, _, hend, hsupp, _, _⟩
    rw [← hend]; exact hsupp (Fin.last q)
  -- Per-`i` construction of `(V_i, S_i, S_star_i)`:
  have hex_i : ∀ i : ℕ, ∃ (V_i : Measure (Plane n M)) (S_i S_star_i : Mod2Cycle m M),
      IsMVarifold m V_i ∧
      V_i.real univ ≤ V.real univ + 1 ∧
      V_i.restrict (Plane.pt ⁻¹' interior K) = (S_i.varifold g hg).restrict (Plane.pt ⁻¹' interior K) ∧
      IsStationaryIn g (interior K) V_i ∧
      IsStableIn g (interior K) V_i ∧
      (∀ y ∈ interior K, ∃ r > 0, geodesicBall g y r ⊆ interior K ∧
        ∀ S' : Mod2Cycle m M, (S'.1 - S_i.1).support ⊆ geodesicBall g y r →
          cycleWeight g hg S_i (geodesicBall g y r) ≤ cycleWeight g hg S' (geodesicBall g y r)) ∧
      S_star_i ∈ Adm i ∧
      (S_star_i.mass g hg).toReal ≤ ((T i).mass g hg).toReal ∧
      pittsDist (S_star_i.varifold g hg) V_i < ε i := by
    intro i
    let a_i : ℝ := sInf ((fun S : Mod2Cycle m M => (S.mass g hg).toReal) '' Adm i)
    have hbdd_below : BddBelow ((fun S : Mod2Cycle m M => (S.mass g hg).toReal) '' Adm i) :=
      ⟨((T i).mass g hg).toReal - ε i, by rintro _ ⟨S, hS, rfl⟩; exact hAdm_lb i S hS⟩
    have hne_img : ((fun S : Mod2Cycle m M => (S.mass g hg).toReal) '' Adm i).Nonempty :=
      ⟨((T i).mass g hg).toReal, T i, hT_mem_Adm i, rfl⟩
    have hai_le : a_i ≤ ((T i).mass g hg).toReal :=
      csInf_le hbdd_below ⟨T i, hT_mem_Adm i, rfl⟩
    have hai_ge : ((T i).mass g hg).toReal - ε i ≤ a_i :=
      le_csInf hne_img (by rintro _ ⟨S, hS, rfl⟩; exact hAdm_lb i S hS)
    have hex_min : ∀ l : ℕ, ∃ S : Mod2Cycle m M,
        S ∈ Adm i ∧ (S.mass g hg).toReal ≤ ((T i).mass g hg).toReal ∧
        (S.mass g hg).toReal ≤ a_i + 1 / ((l : ℝ) + 1) := by
      intro l
      by_cases hlt : a_i < ((T i).mass g hg).toReal
      · have hpos : a_i < min ((T i).mass g hg).toReal (a_i + 1 / ((l : ℝ) + 1)) :=
          lt_min hlt (by linarith [show (0 : ℝ) < 1 / ((l : ℝ) + 1) by positivity])
        obtain ⟨_, ⟨S, hS, rfl⟩, hSlt⟩ := exists_lt_of_csInf_lt hne_img hpos
        exact ⟨S, hS, (lt_of_lt_of_le hSlt (min_le_left _ _)).le,
          (lt_of_lt_of_le hSlt (min_le_right _ _)).le⟩
      · have heq : a_i = ((T i).mass g hg).toReal := le_antisymm hai_le (not_lt.mp hlt)
        exact ⟨T i, hT_mem_Adm i, le_rfl, by rw [heq]; linarith [show (0 : ℝ) < 1 / ((l : ℝ) + 1) by positivity]⟩
    choose S_raw hS_raw_adm hS_raw_leT hS_raw_lea using hex_min
    -- Pass to a subsequence where `|S_raw l| → V_i` AND `S_raw l → S_i` in flat topology!
    obtain ⟨φ₁, V_i, hφ₁_mono, hVi_fin, hVi_mass_le, hVi_tend1⟩ :=
      varifold_seqCompact_of_mass_le
        (V := fun l => (S_raw l).varifold g hg) (A := ((T i).mass g hg).toReal)
        (fun l => RectChain.varifold_univ_ne_top g hg _) (fun l => hS_raw_leT l)
    obtain ⟨φ₂, S_i, Q_seq, hφ₂_mono, hQ_bdry, hQ_mass_tend, _⟩ :=
      hComp hn hm1 hmn inferInstance g hg (fun l => S_raw (φ₁ l)) ((T i).mass g hg).toReal
        (fun l => hS_raw_leT (φ₁ l))
    let S_l : ℕ → Mod2Cycle m M := fun l => S_raw (φ₁ (φ₂ l))
    have hSl_adm : ∀ l, S_l l ∈ Adm i := fun l => hS_raw_adm _
    have hSl_leT : ∀ l, ((S_l l).mass g hg).toReal ≤ ((T i).mass g hg).toReal := fun l => hS_raw_leT _
    have hSl_ge_a : ∀ l, a_i ≤ ((S_l l).mass g hg).toReal := fun l =>
      csInf_le hbdd_below ⟨S_l l, hSl_adm l, rfl⟩
    have hSl_mass_tend : Tendsto (fun l => ((S_l l).mass g hg).toReal) atTop (𝓝 a_i) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := a_i))
        (by simpa using (tendsto_const_nhds (x := a_i)).add (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (hφ₁_mono.comp hφ₂_mono).tendsto_atTop))
        hSl_ge_a (fun l => hS_raw_lea (φ₁ (φ₂ l)))
    have hVi_tend : VarifoldTendsto (fun l => (S_l l).varifold g hg) V_i :=
      fun f => (hVi_tend1 f).comp hφ₂_mono.tendsto_atTop
    have hVi_m : IsMVarifold m V_i :=
      isMVarifold_of_varifoldTendsto hVi_tend hVi_fin fun l => mod2Cycle_isMVarifold g hg (S_l l)
    have hVi_pitts : Tendsto (fun l => pittsDist ((S_l l).varifold g hg) V_i) atTop (𝓝 0) :=
      tendsto_pittsDist_of_varifoldTendsto (fun l => RectChain.varifold_univ_ne_top g hg _) hVi_fin hVi_tend
    -- **Step 1: `V_i` is almost minimizing in `interior K`, hence stationary and stable in `interior K`!**
    have hVi_am : IsAlmostMinimizingIn m g hg (interior K) V_i := by
      refine ⟨hVi_m, fun ε' hε' => ?_⟩
      have hev1 : ∀ᶠ l in atTop, ((S_l l).mass g hg).toReal - a_i < ε' := by
        have h := hSl_mass_tend.sub (tendsto_const_nhds (x := a_i))
        rw [sub_self] at h
        exact h.eventually (Iio_mem_nhds hε')
      have hev2 : ∀ᶠ l in atTop, pittsDist ((S_l l).varifold g hg) V_i < ε' :=
        hVi_pitts.eventually (Iio_mem_nhds hε')
      obtain ⟨l, hl1, hl2⟩ := (hev1.and hev2).exists
      refine ⟨δ i, hδ_pos i, S_l l, ?_, hl2⟩
      intro q seq hseq0 hseq_supp hseq_step hseq_mass
      have hend_adm : seq (Fin.last q) ∈ Adm i :=
        hAdm_append i (hSl_adm l) q seq hseq0
          (fun j => (hseq_supp j).trans interior_subset) hseq_step
          (fun j => (hseq_mass j).trans (by linarith [hSl_leT l]))
      have hge : a_i ≤ ((seq ⟨q, Nat.lt_succ_self q⟩).mass g hg).toReal :=
        csInf_le hbdd_below ⟨seq (Fin.last q), hend_adm, rfl⟩
      have hl1' : ((S_l l).mass g hg).toReal - a_i < ε' := hl1
      linarith
    have hVi_stab : IsStableIn g (interior K) V_i :=
      lemma_4_5_amstable hn hm1 hmn hHom hSlice hPitts g hg (interior K) isOpen_interior V_i hVi_am
    have hVi_stat : IsStationaryIn g (interior K) V_i := hVi_stab.1
    -- **Step 2: Local `Z_l` argument at each `y ∈ interior K` gives `V_i = |S_i|` AND local minimizing!**
    have hloc_y : ∀ y ∈ interior K, ∃ r > 0, geodesicBall g y r ⊆ interior K ∧
        V_i.restrict (Plane.pt ⁻¹' geodesicBall g y r) =
          (S_i.varifold g hg).restrict (Plane.pt ⁻¹' geodesicBall g y r) ∧
        (∀ S' : Mod2Cycle m M, (S'.1 - S_i.1).support ⊆ geodesicBall g y r →
          cycleWeight g hg S_i (geodesicBall g y r) ≤ cycleWeight g hg S' (geodesicBall g y r)) := by
      intro y hy
      -- `varifoldWeight V_i {y} = 0` by `StationaryMonotonicity`:
      obtain ⟨_, _, _, _, _, _, hMono_all⟩ := hMono hn hm1 hmn inferInstance g hg
      have hVy0 : varifoldWeight V_i {y} = 0 :=
        (hMono_all (interior K) isOpen_interior V_i hVi_m hVi_stat).2.1 y hy
      -- Shrink `s > 0` so the closed ball lies in `interior K` and `‖V_i‖(closed B(y, s)) < δ_i / 4`:
      have hV_wt_fin : varifoldWeight V_i univ ≠ ⊤ := by
        rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable MeasurableSet.univ,
          preimage_univ]
        exact hVi_fin
      have : IsFiniteMeasure (varifoldWeight V_i) := ⟨hV_wt_fin.lt_top⟩
      let cB : ℝ → Set M := fun r => {z : M | riemDist g y z ≤ ENNReal.ofReal r}
      have hcB_closed : ∀ r : ℝ, IsClosed (cB r) := fun r =>
        isClosed_le (continuous_riemDist_left g y) continuous_const
      have hcB_inter : (⋂ k : ℕ, cB (1 / ((k : ℝ) + 1))) = {y} := by
        ext z; simp only [mem_iInter, mem_singleton_iff, cB, mem_setOf_eq]
        constructor
        · intro h
          have h0 : riemDist g y z = 0 := by
            refine le_antisymm ?_ bot_le
            refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
            rw [zero_add]
            obtain ⟨k, hk⟩ := exists_nat_gt (1 / (ε : ℝ))
            calc riemDist g y z ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := h k
              _ ≤ (ε : ℝ≥0∞) := by
                  rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]
                  have hεp : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
                  have hlt : 1 / (ε : ℝ) < (k : ℝ) + 1 := lt_trans hk (by linarith)
                  rw [div_lt_iff₀ hεp] at hlt
                  rw [div_le_iff₀ (by positivity)]
                  simpa [ENNReal.coe_toReal, mul_comm] using hlt.le
          by_contra hne
          exact ne_of_gt (riemDist_pos_of_ne hg (Ne.symm hne)) h0
        · rintro rfl k; rw [riemDist_self]; exact bot_le
      have hmeas_tend : Tendsto (fun k : ℕ => varifoldWeight V_i (cB (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
        rw [← hVy0, ← hcB_inter]
        exact tendsto_measure_iInter_atTop (fun k => (hcB_closed _).measurableSet.nullMeasurableSet)
          (fun a b hab z hz => hz.trans (ENNReal.ofReal_le_ofReal (by
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1))))
          ⟨0, measure_ne_top _ _⟩
      have hreal_tend : Tendsto (fun k : ℕ => (varifoldWeight V_i).real (cB (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
        simpa [Measure.real, Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas_tend
      obtain ⟨s₀, hs₀_pos, hs₀_sub⟩ := exists_geodesicBall_subset_of_isOpen g hg isOpen_interior hy
      obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hreal_tend (Iio_mem_nhds (by linarith [hδ_pos i] : (0 : ℝ) < δ i / 4)))
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1 / s₀)
      let k := max k₁ k₂
      let s : ℝ := 1 / ((k : ℝ) + 1)
      have hs_pos : 0 < s := by dsimp only [s]; positivity
      have hs_lt : s < s₀ := by
        have h1 : 1 / s₀ < (k : ℝ) + 1 := lt_of_lt_of_le hk₂ (by
          have : (k₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k₁ k₂
          linarith)
        rw [div_lt_iff₀ hs₀_pos] at h1
        dsimp only [s]; rw [div_lt_iff₀ (by positivity)]; linarith
      have hcBs_sub : cB s ⊆ interior K := fun z hz =>
        hs₀_sub (lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff hs₀_pos).mpr hs_lt))
      have hVi_cBs : (varifoldWeight V_i).real (cB s) < δ i / 4 := hk₁ k (le_max_left k₁ k₂)
      -- By Portmanteau (`limsup_varifoldWeight_isClosed`), for all large `l`,
      -- `(cycleWeight g hg (S_l l) (cB s)).toReal < δ i / 4`!
      have hlim_cBs : limsup (fun l => (varifoldWeight ((S_l l).varifold g hg)).real (cB s)) atTop < δ i / 4 :=
        lt_of_le_of_lt (limsup_varifoldWeight_isClosed hVi_tend
          (fun l => RectChain.varifold_univ_ne_top g hg _) hVi_fin (hcB_closed s)) hVi_cBs
      have hbdd_cBs : IsBoundedUnder (· ≤ ·) atTop
          (fun l => (varifoldWeight ((S_l l).varifold g hg)).real (cB s)) := by
        refine ⟨((T i).mass g hg).toReal, eventually_map.2 (Eventually.of_forall fun l => ?_)⟩
        rw [varifoldWeight_real_eq _ (hcB_closed s).measurableSet]
        calc ((S_l l).varifold g hg).real (Plane.pt ⁻¹' cB s)
            ≤ ((S_l l).varifold g hg).real univ :=
              ENNReal.toReal_mono (RectChain.varifold_univ_ne_top g hg _) (measure_mono (subset_univ _))
          _ = ((S_l l).mass g hg).toReal := rfl
          _ ≤ ((T i).mass g hg).toReal := hSl_leT l
      obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlim_cBs hbdd_cBs)
      -- For each `l`, slice `Q_seq (l + L₀)` at a radius `ρ l ∈ (s / 2, s)` using `+ η` Markov!
      let Q' : ℕ → RectChain (m + 1) M := fun l => Q_seq (l + L₀)
      let Sl' : ℕ → Mod2Cycle m M := fun l => S_l (l + L₀)
      have hSl'_cBs : ∀ l, (cycleWeight g hg (Sl' l) (cB s)).toReal < δ i / 4 := fun l => by
        have h := hL₀ (l + L₀) (Nat.le_add_left L₀ l)
        rwa [varifoldWeight_real_eq _ (hcB_closed s).measurableSet] at h
      have hslice_l : ∀ l : ℕ, ∃ (ρ : ℝ) (L : RectChain m M),
          ρ ∈ Ioo (s / 2) s ∧
          (∀ hB : MeasurableSet[borel M] (geodesicBall g y ρ),
            IsMod2Boundary ((Q' l).restrict (geodesicBall g y ρ) hB)
              ((S_i.1 - (Sl' l).1).restrict (geodesicBall g y ρ) hB + L)) ∧
          L.support ⊆ {z : M | riemDist g y z = ENNReal.ofReal ρ} ∧
          (L.mass g hg).toReal ≤ ((Q' l).mass g hg).toReal / (s / 2) + 1 / ((l : ℝ) + 1) := by
        intro l
        obtain ⟨L_fn, hL_ae, hL_int⟩ :=
          hSlice hn hm1 hmn inferInstance g hg (Q' l) (S_i.1 - (Sl' l).1) (hQ_bdry (l + L₀))
            y (s / 2) s (half_pos hs_pos) (half_lt_self hs_pos)
        let c : ℝ := ((Q' l).mass g hg).toReal / (s / 2) + 1 / ((l : ℝ) + 1)
        have hc_pos : 0 < c := by dsimp only [c]; positivity
        have hex : ∃ ρ ∈ Ioo (s / 2) s,
            ((∀ hB : MeasurableSet[borel M] (geodesicBall g y ρ),
              IsMod2Boundary ((Q' l).restrict (geodesicBall g y ρ) hB)
                ((S_i.1 - (Sl' l).1).restrict (geodesicBall g y ρ) hB + L_fn ρ)) ∧
             (L_fn ρ).support ⊆ {z : M | riemDist g y z = ENNReal.ofReal ρ}) ∧
            ((L_fn ρ).mass g hg).toReal ≤ c := by
          by_contra hnone; push Not at hnone
          have hae_gt : ∀ᵐ ρ ∂(volume.restrict (Ioo (s / 2) s)), ENNReal.ofReal c ≤ (L_fn ρ).mass g hg := by
            filter_upwards [hL_ae, ae_restrict_mem measurableSet_Ioo] with ρ hρ hρ_mem
            have hgt := hnone ρ hρ_mem hρ
            rw [← ENNReal.ofReal_toReal (RectChain.mass_ne_top g hg (L_fn ρ))]
            exact ENNReal.ofReal_le_ofReal hgt.le
          have h1 : ENNReal.ofReal c * ENNReal.ofReal (s / 2) ≤ ∫⁻ ρ in Ioo (s / 2) s, (L_fn ρ).mass g hg := by
            calc ENNReal.ofReal c * ENNReal.ofReal (s / 2)
                = ENNReal.ofReal c * volume (Ioo (s / 2) s) := by
                    rw [Real.volume_Ioo]; congr 2; ring
              _ = ∫⁻ _ in Ioo (s / 2) s, ENNReal.ofReal c := (setLIntegral_const _ _).symm
              _ ≤ ∫⁻ ρ in Ioo (s / 2) s, (L_fn ρ).mass g hg := lintegral_mono_ae hae_gt
          have h2 : ENNReal.ofReal (c * (s / 2)) ≤ (Q' l).mass g hg := by
            rw [ENNReal.ofReal_mul hc_pos.le]; exact h1.trans hL_int
          have h3 : c * (s / 2) ≤ ((Q' l).mass g hg).toReal :=
            (ENNReal.ofReal_le_iff_le_toReal (RectChain.mass_ne_top g hg (Q' l))).mp h2
          have h4 : c * (s / 2) = ((Q' l).mass g hg).toReal + (s / 2) / ((l : ℝ) + 1) := by
            dsimp only [c]; field_simp [(half_pos hs_pos).ne']
          linarith [show (0 : ℝ) < (s / 2) / ((l : ℝ) + 1) by positivity]
        obtain ⟨ρ, hρ_mem, ⟨hρ_bd, hρ_supp⟩, hρ_mass⟩ := hex
        exact ⟨ρ, L_fn ρ, hρ_mem, hρ_bd, hρ_supp, hρ_mass⟩
      choose ρ L_l hρ_mem hL_bdry hL_supp hL_mass using hslice_l
      have hL_mass_tend : Tendsto (fun l => ((L_l l).mass g hg).toReal) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) hL_mass ?_
        have h1 := (hQ_mass_tend.comp (tendsto_add_atTop_nat L₀)).div_const (s / 2)
        simpa using h1.add tendsto_one_div_add_atTop_nhds_zero_nat
      -- Define `B_l = geodesicBall g y (ρ l)`, `bd_l = ∂(Q'_l ⌞ B_l)`, `S'_l = Sl'_l + bd_l`, `Z_l = S_i + bd_l`!
      let B : ℕ → Set M := fun l => geodesicBall g y (ρ l)
      have hB_open : ∀ l, IsOpen (B l) := fun l => isOpen_geodesicBall g y (ρ l)
      have hB_meas : ∀ l, MeasurableSet[borel M] (B l) := fun l => (hB_open l).measurableSet
      let bd : ℕ → Mod2Cycle m M := fun l =>
        ⟨(S_i.1 - (Sl' l).1).restrict (B l) (hB_meas l) + L_l l,
          (hL_bdry l (hB_meas l)).isMod2Cycle⟩
      let S' : ℕ → Mod2Cycle m M := fun l => Sl' l + bd l
      let Z : ℕ → Mod2Cycle m M := fun l => S_i + bd l
      have hbd_supp : ∀ l, (bd l).1.support ⊆ cB s := fun l => by
        refine (RectChain.support_add_subset _ _).trans (union_subset ?_ ?_)
        · refine (RectChain.support_restrict_subset _ _).trans ?_
          intro z hz
          have hcl : closure (B l) ⊆ cB (ρ l) :=
            closure_minimal (fun w hw => show riemDist g y w ≤ ENNReal.ofReal (ρ l) from hw.le)
              (hcB_closed (ρ l))
          exact (hcl hz).trans (ENNReal.ofReal_le_ofReal (hρ_mem l).2.le)
        · exact (hL_supp l).trans fun z hz => by
            change riemDist g y z ≤ ENNReal.ofReal s
            rw [hz]; exact ENNReal.ofReal_le_ofReal (hρ_mem l).2.le
      -- Explicit formula: `S'_l = S_i ⌞ B_l + Sl'_l ⌞ B_l^c + L_l` and `Z_l = Sl'_l ⌞ B_l + S_i ⌞ B_l^c + L_l`!
      have hS'_eq : ∀ l, (S' l).1 =
          S_i.1.restrict (B l) (hB_meas l) + (Sl' l).1.restrict (B l)ᶜ (hB_meas l).compl + L_l l := fun l => by
        change (Sl' l).1 + ((S_i.1 - (Sl' l).1).restrict (B l) (hB_meas l) + L_l l) = _
        conv_lhs => arg 1; rw [← rectChain_restrict_add_compl (Sl' l).1 (hB_meas l)]
        rw [RectChain.sub_eq_add, RectChain.restrict_add]
        -- Simplify `(a + b) + ((c + a) + L) = c + b + L` in characteristic 2!
        have hchar2 : ∀ (a b c L : RectChain m M), (a + b) + ((c + a) + L) = c + b + L := fun a b c L => by
          rw [← RectChain.add_assoc (a + b), RectChain.add_assoc a b (c + a),
            RectChain.add_comm c a, ← RectChain.add_assoc b a c, RectChain.add_comm b a,
            RectChain.add_assoc a b c, ← RectChain.add_assoc a a (b + c),
            RectChain.add_self, RectChain.zero_add, RectChain.add_comm b c]
        exact hchar2 _ _ _ _
      have hZ_eq : ∀ l, (Z l).1 =
          (Sl' l).1.restrict (B l) (hB_meas l) + S_i.1.restrict (B l)ᶜ (hB_meas l).compl + L_l l := fun l => by
        change S_i.1 + ((S_i.1 - (Sl' l).1).restrict (B l) (hB_meas l) + L_l l) = _
        conv_lhs => arg 1; rw [← rectChain_restrict_add_compl S_i.1 (hB_meas l)]
        rw [RectChain.sub_eq_add, RectChain.restrict_add]
        have hchar2 : ∀ (a b c L : RectChain m M), (a + b) + ((a + c) + L) = c + b + L := fun a b c L => by
          rw [← RectChain.add_assoc (a + b), RectChain.add_assoc a b (a + c),
            ← RectChain.add_assoc b a c, RectChain.add_comm b a,
            RectChain.add_assoc a b c, ← RectChain.add_assoc a a (b + c),
            RectChain.add_self, RectChain.zero_add, RectChain.add_comm b c]
        exact hchar2 _ _ _ _
      -- Step 2a: Prove `a_i ≤ M(S' l)` for every `l`!
      have hS'_ge_a : ∀ l, a_i ≤ ((S' l).mass g hg).toReal := by
        intro l
        by_cases hle : ((Sl' l).mass g hg).toReal ≤ ((S' l).mass g hg).toReal
        · exact (hSl_ge_a (l + L₀)).trans hle
        · push Not at hle
          -- Since `S' l` and `Sl' l` agree outside `cB s`, `M(S' l) < M(Sl' l)` implies
          -- `cycleWeight (S' l) (cB s) < cycleWeight (Sl' l) (cB s) < δ i / 4`, hence
          -- `M(S' l - Sl' l) < δ i / 2 ≤ δ i`, so `S' l ∈ Adm i`!
          have hcBs_m : MeasurableSet[borel M] (cB s) := (hcB_closed s).measurableSet
          have hdiff_eq : (S' l).1 - (Sl' l).1 = (bd l).1 := by
            change (Sl' l).1 + (bd l).1 + (Sl' l).1 = (bd l).1
            rw [RectChain.add_comm ((Sl' l).1 + (bd l).1), ← RectChain.add_assoc,
              RectChain.add_self, RectChain.zero_add]
          have hcompl0 : ((S' l).1 - (Sl' l).1).restrict (cB s)ᶜ hcBs_m.compl = 0 :=
            rectChain_restrict_compl_eq_zero_of_support_subset g hg _ hcBs_m (by rw [hdiff_eq]; exact hbd_supp l)
          have hcompl_eq : (S' l).1.restrict (cB s)ᶜ hcBs_m.compl = (Sl' l).1.restrict (cB s)ᶜ hcBs_m.compl := by
            rw [RectChain.sub_eq_add, RectChain.restrict_add] at hcompl0
            have := congrArg (fun X => X + (Sl' l).1.restrict (cB s)ᶜ hcBs_m.compl) hcompl0
            simpa [RectChain.add_assoc, RectChain.add_self, RectChain.add_zero, RectChain.zero_add] using this
          have hsp1 := RectChain.mass_split g hg (S' l).1 hcBs_m
          have hsp2 := RectChain.mass_split g hg (Sl' l).1 hcBs_m
          have hS'_cB_lt : (((S' l).1.restrict (cB s) hcBs_m).mass g hg).toReal < δ i / 4 := by
            have h1 : ((S' l).mass g hg).toReal =
                (((S' l).1.restrict (cB s) hcBs_m).mass g hg).toReal +
                (((S' l).1.restrict (cB s)ᶜ hcBs_m.compl).mass g hg).toReal := by
              change ((S' l).1.mass g hg).toReal = _
              rw [hsp1, ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)]
            have h2 : ((Sl' l).mass g hg).toReal =
                (((Sl' l).1.restrict (cB s) hcBs_m).mass g hg).toReal +
                (((Sl' l).1.restrict (cB s)ᶜ hcBs_m.compl).mass g hg).toReal := by
              change ((Sl' l).1.mass g hg).toReal = _
              rw [hsp2, ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)]
            have h3 : (((Sl' l).1.restrict (cB s) hcBs_m).mass g hg).toReal =
                (cycleWeight g hg (Sl' l) (cB s)).toReal := by
              rw [RectChain.mass_restrict_eq_varifold]; rfl
            rw [hcompl_eq] at h1
            linarith [hSl'_cBs l]
          have hstep_le : (((S' l).1 - (Sl' l).1).mass g hg).toReal ≤ δ i := by
            have hsp := RectChain.mass_split g hg ((S' l).1 - (Sl' l).1) hcBs_m
            rw [hcompl0, RectChain.mass_zero g hg, add_zero, RectChain.sub_eq_add,
              RectChain.restrict_add] at hsp
            have hle_enn := RectChain.mass_add_le g hg
              ((S' l).1.restrict (cB s) hcBs_m) ((Sl' l).1.restrict (cB s) hcBs_m)
            rw [← hsp] at hle_enn
            have hle_r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
              ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩) hle_enn
            rw [ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)] at hle_r
            have h3 : (((Sl' l).1.restrict (cB s) hcBs_m).mass g hg).toReal =
                (cycleWeight g hg (Sl' l) (cB s)).toReal := by
              rw [RectChain.mass_restrict_eq_varifold]; rfl
            rw [RectChain.sub_eq_add]
            linarith [hSl'_cBs l, hS'_cB_lt, hle_r, h3, hδ_pos i]
          have hS'_mem : S' l ∈ Adm i := by
            let seq1 : Fin 2 → Mod2Cycle m M := ![Sl' l, S' l]
            have hmem := hAdm_append i (hSl_adm (l + L₀)) 1 seq1 rfl
              (fun j => by
                fin_cases j
                · dsimp [seq1]
                  rw [RectChain.sub_eq_add, RectChain.add_self, RectChain.support_zero_eq_empty]
                  exact empty_subset K
                · change ((S' l).1 - (Sl' l).1).support ⊆ K
                  rw [hdiff_eq]
                  exact (hbd_supp l).trans (hcBs_sub.trans interior_subset))
              (fun j => by
                fin_cases j
                exact hstep_le)
              (fun j => by
                fin_cases j
                · exact (hSl_leT (l + L₀)).trans (by linarith [hδ_pos i])
                · exact hle.le.trans ((hSl_leT (l + L₀)).trans (by linarith [hδ_pos i])))
            exact hmem
          exact csInf_le hbdd_below ⟨S' l, hS'_mem, rfl⟩
      -- Step 2b: Bound `cycleWeight (Sl' l) (B l)` and `M(Z l)`!
      have hSl'_Bl_le : ∀ l, (cycleWeight g hg (Sl' l) (B l)).toReal ≤
          (cycleWeight g hg S_i (B l)).toReal + ((L_l l).mass g hg).toReal +
          (((Sl' l).mass g hg).toReal - a_i) := by
        intro l
        have h1 : ((S' l).mass g hg).toReal ≤
            (cycleWeight g hg S_i (B l)).toReal +
            (((Sl' l).1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg).toReal +
            ((L_l l).mass g hg).toReal := by
          have hm1 : (S' l).1.mass g hg ≤
              (S_i.1.restrict (B l) (hB_meas l)).mass g hg +
              ((Sl' l).1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg +
              (L_l l).mass g hg := by
            rw [hS'_eq l]
            exact (RectChain.mass_add_le g hg _ _).trans
              (add_le_add (RectChain.mass_add_le g hg _ _) le_rfl)
          have hne : (S_i.1.restrict (B l) (hB_meas l)).mass g hg +
              ((Sl' l).1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg + (L_l l).mass g hg ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
              ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩, RectChain.mass_ne_top g hg _⟩
          have hr := ENNReal.toReal_mono hne hm1
          rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩)
              (RectChain.mass_ne_top g hg _),
            ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _),
            RectChain.mass_restrict_eq_varifold] at hr
          exact hr
        have h2 : ((Sl' l).mass g hg).toReal =
            (cycleWeight g hg (Sl' l) (B l)).toReal +
            (((Sl' l).1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg).toReal := by
          change ((Sl' l).1.mass g hg).toReal = _
          rw [RectChain.mass_split g hg (Sl' l).1 (hB_meas l),
            ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _),
            RectChain.mass_restrict_eq_varifold]; rfl
        linarith [hS'_ge_a l]
      have hZ_mass_le : ∀ l, ((Z l).mass g hg).toReal ≤
          (S_i.mass g hg).toReal + 2 * ((L_l l).mass g hg).toReal +
          (((Sl' l).mass g hg).toReal - a_i) := by
        intro l
        have hm1 : (Z l).1.mass g hg ≤
            ((Sl' l).1.restrict (B l) (hB_meas l)).mass g hg +
            (S_i.1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg +
            (L_l l).mass g hg := by
          rw [hZ_eq l]
          exact (RectChain.mass_add_le g hg _ _).trans
            (add_le_add (RectChain.mass_add_le g hg _ _) le_rfl)
        have hne : ((Sl' l).1.restrict (B l) (hB_meas l)).mass g hg +
            (S_i.1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg + (L_l l).mass g hg ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
            ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩, RectChain.mass_ne_top g hg _⟩
        have hr := ENNReal.toReal_mono hne hm1
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩)
            (RectChain.mass_ne_top g hg _),
          ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _),
          RectChain.mass_restrict_eq_varifold] at hr
        have hsp_Si : (S_i.mass g hg).toReal =
            (cycleWeight g hg S_i (B l)).toReal +
            ((S_i.1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg).toReal := by
          change (S_i.1.mass g hg).toReal = _
          rw [RectChain.mass_split g hg S_i.1 (hB_meas l),
            ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _),
            RectChain.mass_restrict_eq_varifold]; rfl
        have hr' : ((Z l).mass g hg).toReal ≤
            (cycleWeight g hg (Sl' l) (B l)).toReal +
            ((S_i.1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg).toReal +
            ((L_l l).mass g hg).toReal := hr
        linarith [hSl'_Bl_le l, hr', hsp_Si]
      -- Step 2c: `flatDist (Z l) S_i ≤ M(Q' l) → 0` and `M(Z l) ≤ M(S_i) + o(1)` -> `|Z l| → |S_i|`!
      have hZ_flat : Tendsto (fun l => (Mod2Cycle.flatDist g hg (Z l) S_i).toReal) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun l => ?_)
          (hQ_mass_tend.comp (tendsto_add_atTop_nat L₀))
        have hdiff_Z : (Z l).1 - S_i.1 = (bd l).1 := by
          change S_i.1 + (bd l).1 + S_i.1 = (bd l).1
          rw [RectChain.add_comm (S_i.1 + (bd l).1), ← RectChain.add_assoc,
            RectChain.add_self, RectChain.zero_add]
        have hflat_le : Mod2Cycle.flatDist g hg (Z l) S_i ≤ (Q' l).mass g hg := by
          unfold Mod2Cycle.flatDist
          refine (iInf_le_of_le (0 : RectChain m M) (iInf_le_of_le ((Q' l).restrict (B l) (hB_meas l))
            (iInf_le_of_le (by
                rw [hdiff_Z, RectChain.add_zero]
                exact hL_bdry l (hB_meas l))
              (by rw [RectChain.mass_zero, zero_add])))).trans ?_
          rw [RectChain.mass_restrict_eq_varifold]
          exact measure_mono (subset_univ _)
        exact ENNReal.toReal_mono (RectChain.mass_ne_top g hg _) hflat_le
      have hZ_pitts : Tendsto (fun l => pittsDist ((Z l).varifold g hg) (S_i.varifold g hg)) atTop (𝓝 0) := by
        refine hPitts hn hm1 hmn inferInstance g hg Z S_i hZ_flat fun ε' hε' => ?_
        have h1 : ∀ᶠ l in atTop, 2 * ((L_l l).mass g hg).toReal < ε' / 2 := by
          have := (hL_mass_tend.const_mul 2)
          rw [mul_zero] at this
          exact this.eventually (Iio_mem_nhds (half_pos hε'))
        have h2 : ∀ᶠ l in atTop, ((Sl' l).mass g hg).toReal - a_i < ε' / 2 := by
          have := ((hSl_mass_tend.comp (tendsto_add_atTop_nat L₀)).sub (tendsto_const_nhds (x := a_i)))
          rw [sub_self] at this
          exact this.eventually (Iio_mem_nhds (half_pos hε'))
        filter_upwards [h1, h2] with l hl1 hl2
        linarith [hZ_mass_le l]
      have hZ_tend : VarifoldTendsto (fun l => (Z l).varifold g hg) (S_i.varifold g hg) :=
        varifoldTendsto_of_pittsDist_tendsto (fun l => RectChain.varifold_univ_ne_top g hg _)
          (RectChain.varifold_univ_ne_top g hg _) hZ_pitts
      -- Step 2d: `Z l` and `Sl' l` agree identically on `B_half = geodesicBall g y (s / 2) ⊆ B l`!
      let B_half : Set M := geodesicBall g y (s / 2)
      have hBhalf_open : IsOpen B_half := isOpen_geodesicBall g y (s / 2)
      have hBhalf_meas : MeasurableSet[borel M] B_half := hBhalf_open.measurableSet
      have hBhalf_sub_Bl : ∀ l, B_half ⊆ B l := fun l z hz =>
        lt_trans hz ((ENNReal.ofReal_lt_ofReal_iff (lt_trans (half_pos hs_pos) (hρ_mem l).1)).mpr (hρ_mem l).1)
      have hBhalf_sub_int : B_half ⊆ interior K := fun z hz =>
        hcBs_sub ((lt_trans hz ((ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (half_lt_self hs_pos))).le)
      have hZ_eq_Sl'_on_Bhalf : ∀ l,
          ((Z l).varifold g hg).restrict (Plane.pt ⁻¹' B_half) =
            ((Sl' l).varifold g hg).restrict (Plane.pt ⁻¹' B_half) := by
        intro l
        change ((Z l).1.varifold g hg).restrict (Plane.pt ⁻¹' B_half) =
          ((Sl' l).1.varifold g hg).restrict (Plane.pt ⁻¹' B_half)
        rw [← RectChain.varifold_restrict g hg (Z l).1 hBhalf_meas,
          ← RectChain.varifold_restrict g hg (Sl' l).1 hBhalf_meas]
        congr 1
        rw [hZ_eq l, RectChain.restrict_add, RectChain.restrict_add,
          RectChain.restrict_restrict, RectChain.restrict_restrict]
        have hsame : (Sl' l).1.restrict (B l ∩ B_half) ((hB_meas l).inter hBhalf_meas) =
            (Sl' l).1.restrict B_half hBhalf_meas := by
          congr 1; exact inter_eq_right.mpr (hBhalf_sub_Bl l)
        have hdisj1 : (B l)ᶜ ∩ B_half = ∅ := by
          ext z; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
          exact fun h1 h2 => h1 (hBhalf_sub_Bl l h2)
        have hzero1 : (S_i.1.restrict ((B l)ᶜ ∩ B_half) ((hB_meas l).compl.inter hBhalf_meas)) = 0 :=
          RectChain.eq_zero_of_mass_eq_zero hg (by
            rw [RectChain.mass_restrict_eq_varifold, hdisj1]; simp)
        have hzero2 : (L_l l).restrict B_half hBhalf_meas = 0 := by
          have hsub_compl : (L_l l).support ⊆ B_halfᶜ := by
            intro z hzL hzB
            have h1 : riemDist g y z = ENNReal.ofReal (ρ l) := hL_supp l hzL
            have h2 : riemDist g y z < ENNReal.ofReal (ρ l) := hBhalf_sub_Bl l hzB
            exact ne_of_lt h2 h1
          have h0 := rectChain_restrict_compl_eq_zero_of_support_subset g hg (L_l l) hBhalf_meas.compl hsub_compl
          convert h0 using 1
          congr 1; exact (compl_compl B_half).symm
        rw [hsame, hzero1, hzero2, RectChain.add_zero, RectChain.add_zero]
      have hVi_eq_Si_Bhalf : V_i.restrict (Plane.pt ⁻¹' B_half) =
          (S_i.varifold g hg).restrict (Plane.pt ⁻¹' B_half) := by
        refine measure_restrict_eq_of_integral_eq_on_open hVi_fin
          (RectChain.varifold_univ_ne_top g hg _) hBhalf_open fun f hf => ?_
        let fb : BoundedContinuousFunction (Plane n M) ℝ := BoundedContinuousFunction.mkOfCompact f
        have heq_l : ∀ l, ∫ P, fb P ∂((Sl' l).varifold g hg) = ∫ P, fb P ∂((Z l).varifold g hg) := fun l => by
          have hBm := (hBhalf_open.preimage continuous_plane_pt).measurableSet
          have hfb_ind : (fun P => fb P) = (Plane.pt ⁻¹' B_half).indicator (fun P => fb P) := by
            funext P
            by_cases hP : P.pt ∈ B_half
            · rw [Set.indicator_of_mem (show P ∈ Plane.pt ⁻¹' B_half from hP)]
            · rw [Set.indicator_of_notMem (show P ∉ Plane.pt ⁻¹' B_half from hP)]; exact hf P hP
          rw [hfb_ind, integral_indicator hBm, integral_indicator hBm, hZ_eq_Sl'_on_Bhalf l]
        have h1 : Tendsto (fun l => ∫ P, fb P ∂((Sl' l).varifold g hg)) atTop (𝓝 (∫ P, fb P ∂V_i)) :=
          (hVi_tend fb).comp (tendsto_add_atTop_nat L₀)
        have h2 : Tendsto (fun l => ∫ P, fb P ∂((Z l).varifold g hg)) atTop (𝓝 (∫ P, fb P ∂(S_i.varifold g hg))) :=
          hZ_tend fb
        simp_rw [heq_l] at h1
        exact tendsto_nhds_unique h1 h2
      -- Step 2e: Local mass-minimizing property of `S_i` on `B_half`!
      have hSi_min : ∀ S_alt : Mod2Cycle m M, (S_alt.1 - S_i.1).support ⊆ B_half →
          cycleWeight g hg S_i B_half ≤ cycleWeight g hg S_alt B_half := by
        intro S_alt hsupp
        by_contra hlt; push Not at hlt
        have hlt_r : (cycleWeight g hg S_alt B_half).toReal < (cycleWeight g hg S_i B_half).toReal :=
          ENNReal.toReal_strict_mono
            (ne_top_of_le_ne_top (RectChain.varifold_univ_ne_top g hg _) (measure_mono (subset_univ _))) hlt
        let η : ℝ := (cycleWeight g hg S_i B_half).toReal - (cycleWeight g hg S_alt B_half).toReal
        have hη : 0 < η := sub_pos.mpr hlt_r
        -- Notice `S_alt` and `S_i` agree outside `B_half`, hence for every `l`:
        -- `cycleWeight S_alt (B l) = cycleWeight S_i (B l) - η`!
        have hcompl_alt : S_alt.1.restrict B_halfᶜ hBhalf_meas.compl = S_i.1.restrict B_halfᶜ hBhalf_meas.compl := by
          have h0 := rectChain_restrict_compl_eq_zero_of_support_subset g hg (S_alt.1 - S_i.1) hBhalf_meas hsupp
          rw [RectChain.sub_eq_add, RectChain.restrict_add] at h0
          have := congrArg (fun X => X + S_i.1.restrict B_halfᶜ hBhalf_meas.compl) h0
          simpa [RectChain.add_assoc, RectChain.add_self, RectChain.add_zero, RectChain.zero_add] using this
        have hcw_Bl_diff : ∀ l, (cycleWeight g hg S_alt (B l)).toReal =
            (cycleWeight g hg S_i (B l)).toReal - η := fun l => by
          have hsplit_Bl : ∀ X : Mod2Cycle m M,
              (cycleWeight g hg X (B l)).toReal =
                (cycleWeight g hg X B_half).toReal +
                ((X.1.restrict (B l \ B_half) ((hB_meas l).diff hBhalf_meas)).mass g hg).toReal := fun X => by
            have h1 : B l = B_half ∪ (B l \ B_half) := (union_diff_cancel (hBhalf_sub_Bl l)).symm
            have hdisj : Disjoint (Plane.pt (n := n) (M := M) ⁻¹' B_half)
                (Plane.pt ⁻¹' (B l \ B_half)) :=
              disjoint_sdiff_self_right.preimage _
            have hdm := continuous_plane_pt.measurable ((hB_open l).measurableSet.diff hBhalf_open.measurableSet)
            have hun : cycleWeight g hg X (B l) =
                cycleWeight g hg X B_half + (X.varifold g hg) (Plane.pt ⁻¹' (B l \ B_half)) := by
              change (X.varifold g hg) (Plane.pt ⁻¹' B l) = _
              conv_lhs => rw [h1]
              rw [preimage_union, measure_union hdisj hdm]; rfl
            rw [hun]
            change ((X.1.varifold g hg) (Plane.pt ⁻¹' B_half) +
              (X.1.varifold g hg) (Plane.pt ⁻¹' (B l \ B_half))).toReal = _
            rw [ENNReal.toReal_add
              (ne_top_of_le_ne_top (RectChain.varifold_univ_ne_top g hg _) (measure_mono (subset_univ _)))
              (ne_top_of_le_ne_top (RectChain.varifold_univ_ne_top g hg _) (measure_mono (subset_univ _))),
              RectChain.mass_restrict_eq_varifold]
            rfl
          have hdiff_eq : S_alt.1.restrict (B l \ B_half) ((hB_meas l).diff hBhalf_meas) =
              S_i.1.restrict (B l \ B_half) ((hB_meas l).diff hBhalf_meas) := by
            have h1 : B l \ B_half = B_halfᶜ ∩ B l := by rw [diff_eq, inter_comm]
            have h2 := congrArg (fun X => X.restrict (B l) (hB_meas l)) hcompl_alt
            rw [RectChain.restrict_restrict, RectChain.restrict_restrict] at h2
            simpa only [h1] using h2
          rw [hsplit_Bl S_alt, hsplit_Bl S_i, hdiff_eq]
          dsimp only [η]; ring
        -- From `M(Z l) → M(S_i)`, we get `cycleWeight S_i (B l) - cycleWeight (Sl' l) (B l) → 0`!
        have hZ_mass_tend : Tendsto (fun l => ((Z l).mass g hg).toReal) atTop (𝓝 (S_i.mass g hg).toReal) := by
          have h1 := hZ_tend (BoundedContinuousFunction.const (Plane n M) (1 : ℝ))
          simpa [Mod2Cycle.mass, Mod2Cycle.varifold, RectChain.mass, measureReal_def] using h1
        have hSi_sub_Sl'_Bl : ∀ l,
            (cycleWeight g hg S_i (B l)).toReal - (cycleWeight g hg (Sl' l) (B l)).toReal ≤
              ((S_i.mass g hg).toReal - ((Z l).mass g hg).toReal) + ((L_l l).mass g hg).toReal := fun l => by
          have hm1 : (Z l).1.mass g hg ≤
              ((Sl' l).1.restrict (B l) (hB_meas l)).mass g hg +
              (S_i.1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg + (L_l l).mass g hg := by
            rw [hZ_eq l]
            exact (RectChain.mass_add_le g hg _ _).trans
              (add_le_add (RectChain.mass_add_le g hg _ _) le_rfl)
          have hne : ((Sl' l).1.restrict (B l) (hB_meas l)).mass g hg +
              (S_i.1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg + (L_l l).mass g hg ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
              ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩, RectChain.mass_ne_top g hg _⟩
          have hr := ENNReal.toReal_mono hne hm1
          rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩)
              (RectChain.mass_ne_top g hg _),
            ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _),
            RectChain.mass_restrict_eq_varifold] at hr
          have hsp_Si : (S_i.mass g hg).toReal =
              (cycleWeight g hg S_i (B l)).toReal +
              ((S_i.1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg).toReal := by
            change (S_i.1.mass g hg).toReal = _
            rw [RectChain.mass_split g hg S_i.1 (hB_meas l),
              ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _),
              RectChain.mass_restrict_eq_varifold]; rfl
          have hr' : ((Z l).mass g hg).toReal ≤
              (cycleWeight g hg (Sl' l) (B l)).toReal +
              ((S_i.1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg).toReal +
              ((L_l l).mass g hg).toReal := hr
          linarith [hr', hsp_Si]
        -- Choose `l` so large that `M(Sl' l) - a_i`, `M(S_i) - M(Z l)`, and `M(L_l l)` are tiny!
        let m_err : ℝ := min (η / 4) (δ i / 8)
        have hm_err : 0 < m_err := lt_min (by positivity) (by linarith [hδ_pos i])
        have hev1 : ∀ᶠ l in atTop, ((Sl' l).mass g hg).toReal - a_i < m_err := by
          have h := ((hSl_mass_tend.comp (tendsto_add_atTop_nat L₀)).sub (tendsto_const_nhds (x := a_i)))
          rw [sub_self] at h; exact h.eventually (Iio_mem_nhds hm_err)
        have hev2 : ∀ᶠ l in atTop, (S_i.mass g hg).toReal - ((Z l).mass g hg).toReal < m_err := by
          have h := (tendsto_const_nhds (x := (S_i.mass g hg).toReal)).sub hZ_mass_tend
          rw [sub_self] at h; exact h.eventually (Iio_mem_nhds hm_err)
        have hev3 : ∀ᶠ l in atTop, ((L_l l).mass g hg).toReal < m_err :=
          hL_mass_tend.eventually (Iio_mem_nhds hm_err)
        obtain ⟨l, hl1, hl2, hl3⟩ := (hev1.and (hev2.and hev3)).exists
        -- Define `S'' := S' l + (S_alt - S_i) = S_alt ⌞ B_l + Sl'_l ⌞ B_l^c + L_l`!
        let S'' : Mod2Cycle m M :=
          ⟨(S' l).1 + (S_alt.1 - S_i.1),
            IsMod2Cycle.add (S' l).2 (by rw [RectChain.sub_eq_add]; exact IsMod2Cycle.add S_alt.2 S_i.2)⟩
        have hS''_eq : S''.1 =
            S_alt.1.restrict (B l) (hB_meas l) + (Sl' l).1.restrict (B l)ᶜ (hB_meas l).compl + L_l l := by
          have hdiff_Bl : S_alt.1 - S_i.1 = (S_alt.1 - S_i.1).restrict (B l) (hB_meas l) := by
            have h0 := rectChain_restrict_compl_eq_zero_of_support_subset g hg (S_alt.1 - S_i.1) (hB_meas l)
              (hsupp.trans (hBhalf_sub_Bl l))
            conv_lhs => rw [← rectChain_restrict_add_compl (S_alt.1 - S_i.1) (hB_meas l)]
            rw [h0, RectChain.add_zero]
          change (S' l).1 + (S_alt.1 - S_i.1) = _
          rw [hS'_eq l, hdiff_Bl, RectChain.sub_eq_add, RectChain.restrict_add]
          have hchar2 : ∀ (a b c d : RectChain m M), (a + b + c) + (d + a) = d + b + c := fun a b c d => by
            rw [RectChain.add_comm d a, ← RectChain.add_assoc (a + b + c),
              RectChain.add_assoc a b c, RectChain.add_assoc a (b + c) a,
              RectChain.add_comm (b + c) a, ← RectChain.add_assoc a a (b + c),
              RectChain.add_self, RectChain.zero_add,
              RectChain.add_comm (b + c) d, ← RectChain.add_assoc]
          exact hchar2 _ _ _ _
        -- Bound `M(S'') < a_i` and `M(S'' - Sl' l) ≤ δ i` and `spt(S'' - Sl' l) ⊆ K`!
        have hS''_mass : (S''.mass g hg).toReal < a_i := by
          have hm1 : S''.1.mass g hg ≤
              (S_alt.1.restrict (B l) (hB_meas l)).mass g hg +
              ((Sl' l).1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg + (L_l l).mass g hg := by
            rw [hS''_eq]
            exact (RectChain.mass_add_le g hg _ _).trans
              (add_le_add (RectChain.mass_add_le g hg _ _) le_rfl)
          have hne : (S_alt.1.restrict (B l) (hB_meas l)).mass g hg +
              ((Sl' l).1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg + (L_l l).mass g hg ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
              ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩, RectChain.mass_ne_top g hg _⟩
          have hr := ENNReal.toReal_mono hne hm1
          rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩)
              (RectChain.mass_ne_top g hg _),
            ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _),
            RectChain.mass_restrict_eq_varifold] at hr
          have hsp_Sl : ((Sl' l).mass g hg).toReal =
              (cycleWeight g hg (Sl' l) (B l)).toReal +
              (((Sl' l).1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg).toReal := by
            change ((Sl' l).1.mass g hg).toReal = _
            rw [RectChain.mass_split g hg (Sl' l).1 (hB_meas l),
              ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _),
              RectChain.mass_restrict_eq_varifold]; rfl
          have hm_le : m_err ≤ η / 4 := min_le_left _ _
          have hr' : (S''.mass g hg).toReal ≤
              (cycleWeight g hg S_alt (B l)).toReal +
              (((Sl' l).1.restrict (B l)ᶜ (hB_meas l).compl).mass g hg).toReal +
              ((L_l l).mass g hg).toReal := hr
          have hl1' : ((Sl' l).mass g hg).toReal - a_i < m_err := hl1
          have hl2' : (S_i.mass g hg).toReal - ((Z l).mass g hg).toReal < m_err := hl2
          have hl3' : ((L_l l).mass g hg).toReal < m_err := hl3
          linarith [hcw_Bl_diff l, hSi_sub_Sl'_Bl l, hr', hsp_Sl, hm_le, hl1', hl2', hl3']
        have hS''_step : ((S''.1 - (Sl' l).1).mass g hg).toReal ≤ δ i := by
          have hdiff : S''.1 - (Sl' l).1 =
              S_alt.1.restrict (B l) (hB_meas l) + (Sl' l).1.restrict (B l) (hB_meas l) + L_l l := by
            rw [RectChain.sub_eq_add, hS''_eq]
            conv_lhs => arg 2; rw [← rectChain_restrict_add_compl (Sl' l).1 (hB_meas l)]
            have hchar2 : ∀ (a b c d : RectChain m M), (a + b + c) + (d + b) = a + d + c := fun a b c d => by
              rw [RectChain.add_comm d b, ← RectChain.add_assoc (a + b + c),
                RectChain.add_assoc a b c, RectChain.add_assoc a (b + c) b,
                RectChain.add_comm (b + c) b, ← RectChain.add_assoc b b c,
                RectChain.add_self, RectChain.zero_add,
                RectChain.add_assoc a c d, RectChain.add_comm c d, ← RectChain.add_assoc]
            exact hchar2 _ _ _ _
          have hm1 : (S''.1 - (Sl' l).1).mass g hg ≤
              (S_alt.1.restrict (B l) (hB_meas l)).mass g hg +
              ((Sl' l).1.restrict (B l) (hB_meas l)).mass g hg + (L_l l).mass g hg := by
            rw [hdiff]
            exact (RectChain.mass_add_le g hg _ _).trans
              (add_le_add (RectChain.mass_add_le g hg _ _) le_rfl)
          have hne : (S_alt.1.restrict (B l) (hB_meas l)).mass g hg +
              ((Sl' l).1.restrict (B l) (hB_meas l)).mass g hg + (L_l l).mass g hg ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
              ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩, RectChain.mass_ne_top g hg _⟩
          have hr := ENNReal.toReal_mono hne hm1
          rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩)
              (RectChain.mass_ne_top g hg _),
            ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _),
            RectChain.mass_restrict_eq_varifold, RectChain.mass_restrict_eq_varifold] at hr
          have hBl_cBs : (cycleWeight g hg (Sl' l) (B l)).toReal < δ i / 4 := by
            have hle : cycleWeight g hg (Sl' l) (B l) ≤ cycleWeight g hg (Sl' l) (cB s) :=
              measure_mono fun P hP => (hP.le).trans (ENNReal.ofReal_le_ofReal (hρ_mem l).2.le)
            exact lt_of_le_of_lt (ENNReal.toReal_mono
              (ne_top_of_le_ne_top (RectChain.varifold_univ_ne_top g hg _) (measure_mono (subset_univ _))) hle)
              (hSl'_cBs l)
          have hm_le : m_err ≤ δ i / 8 := min_le_right _ _
          have hr' : ((S''.1 - (Sl' l).1).mass g hg).toReal ≤
              (cycleWeight g hg S_alt (B l)).toReal + (cycleWeight g hg (Sl' l) (B l)).toReal +
              ((L_l l).mass g hg).toReal := hr
          have hl2' : (S_i.mass g hg).toReal - ((Z l).mass g hg).toReal < m_err := hl2
          have hl3' : ((L_l l).mass g hg).toReal < m_err := hl3
          linarith [hcw_Bl_diff l, hSi_sub_Sl'_Bl l, hr', hBl_cBs, hm_le, hl2', hl3']
        have hS''_supp : (S''.1 - (Sl' l).1).support ⊆ K := by
          have hdiff : S''.1 - (Sl' l).1 = (bd l).1 + (S_alt.1 - S_i.1) := by
            change ((Sl' l).1 + (bd l).1) + (S_alt.1 - S_i.1) + (Sl' l).1 = _
            rw [RectChain.add_comm ((Sl' l).1 + (bd l).1 + (S_alt.1 - S_i.1)),
              ← RectChain.add_assoc, ← RectChain.add_assoc, RectChain.add_self, RectChain.zero_add]
          rw [hdiff]
          refine (RectChain.support_add_subset _ _).trans (union_subset
            ((hbd_supp l).trans (hcBs_sub.trans interior_subset))
            (hsupp.trans (hBhalf_sub_int.trans interior_subset)))
        have hS''_mem : S'' ∈ Adm i := by
          let seq1 : Fin 2 → Mod2Cycle m M := ![Sl' l, S'']
          exact hAdm_append i (hSl_adm (l + L₀)) 1 seq1 rfl
            (fun j => by
              fin_cases j
              · dsimp [seq1]
                rw [RectChain.sub_eq_add, RectChain.add_self, RectChain.support_zero_eq_empty]
                exact empty_subset K
              · exact hS''_supp)
            (fun j => by fin_cases j; exact hS''_step)
            (fun j => by
              fin_cases j
              · exact (hSl_leT (l + L₀)).trans (by linarith [hδ_pos i])
              · exact hS''_mass.le.trans (hai_le.trans (by linarith [hδ_pos i])))
        exact not_lt.mpr (csInf_le hbdd_below ⟨S'', hS''_mem, rfl⟩) hS''_mass
      exact ⟨s / 2, half_pos hs_pos, hBhalf_sub_int, hVi_eq_Si_Bhalf, hSi_min⟩
    -- Glue `V_i = |S_i|` across `interior K`!
    have hVi_eq_Si : V_i.restrict (Plane.pt ⁻¹' interior K) =
        (S_i.varifold g hg).restrict (Plane.pt ⁻¹' interior K) := by
      refine measure_restrict_eq_of_open_cover isOpen_interior fun y hy => ?_
      obtain ⟨r, hr, hsub, heq, _⟩ := hloc_y y hy
      exact ⟨geodesicBall g y r, isOpen_geodesicBall g y r,
        by simp [geodesicBall, riemDist_self, ENNReal.ofReal_pos.mpr hr], hsub, heq⟩
    -- Pick `l_star` with `pittsDist |S_l l_star| V_i < ε i`!
    obtain ⟨l_star, hl_star⟩ := (hVi_pitts.eventually (Iio_mem_nhds (hε_pos i))).exists
    exact ⟨V_i, S_i, S_l l_star, hVi_m, hVi_mass_le.trans (hT_mass_le i), hVi_eq_Si,
      hVi_stat, hVi_stab, fun y hy => by
        obtain ⟨r, hr, hsub, _, hmin⟩ := hloc_y y hy
        exact ⟨r, hr, hsub, hmin⟩,
      hSl_adm l_star, hSl_leT l_star, hl_star⟩
  choose V_i S_i S_star hVi_m hVi_mass hVi_eq_Si hVi_stat hVi_stab hSi_min hSstar_adm hSstar_leT hSstar_pitts using hex_i
  -- **Step 3: Apply `AllardCompactnessFixed m` on `interior K` to `V_i`!**
  have hVi_allard : ∀ i, IsMVarifold m (V_i i) ∧ (V_i i).real univ ≤ V.real univ + 1 ∧
      IsIntegralVarifold m g ((V_i i).restrict (Plane.pt ⁻¹' interior K)) ∧
      IsStationaryIn g (interior K) (V_i i) := fun i =>
    ⟨hVi_m i, hVi_mass i, by
      rw [hVi_eq_Si i]
      exact isIntegralVarifold_rectChain_restrict g hg (S_i i).1 isOpen_interior.measurableSet,
      hVi_stat i⟩
  obtain ⟨φ, V_star, hφ_mono, hVstar_m, hVstar_tend, hVstar_int, _⟩ :=
    hAllard n M hn hm1 hmn inferInstance g hg (interior K) isOpen_interior V_i (V.real univ + 1) hVi_allard
  -- Also `|S_star (φ i)| → V_star`!
  have hVi_pitts_tend : Tendsto (fun i => pittsDist (V_i (φ i)) V_star) atTop (𝓝 0) :=
    tendsto_pittsDist_of_varifoldTendsto (fun i => (hVi_m (φ i)).1) hVstar_m.1 hVstar_tend
  have hSstar_pitts_Vstar : Tendsto (fun i => pittsDist ((S_star (φ i)).varifold g hg) V_star) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => pittsDist_nonneg (RectChain.varifold_univ_ne_top g hg _) hVstar_m.1) (fun i =>
      (pittsDist_triangle (RectChain.varifold_univ_ne_top g hg _) (hVi_m (φ i)).1 hVstar_m.1).trans
        (add_le_add (hSstar_pitts (φ i)).le le_rfl)) ?_
    simpa using (hε_tend.comp hφ_mono.tendsto_atTop).add hVi_pitts_tend
  have hSstar_tend : VarifoldTendsto (fun i => (S_star (φ i)).varifold g hg) V_star :=
    varifoldTendsto_of_pittsDist_tendsto (fun i => RectChain.varifold_univ_ne_top g hg _)
      hVstar_m.1 hSstar_pitts_Vstar
  -- `V_star` agrees with `V` outside `K`!
  have hVstar_out : V_star.restrict (Plane.pt ⁻¹' Kᶜ) = V.restrict (Plane.pt ⁻¹' Kᶜ) := by
    refine measure_restrict_eq_of_integral_eq_on_open hVstar_m.1 hVm.1 hK.isClosed.isOpen_compl fun f hf => ?_
    let fb : BoundedContinuousFunction (Plane n M) ℝ := BoundedContinuousFunction.mkOfCompact f
    have heq_i : ∀ i, ∫ P, fb P ∂((S_star (φ i)).varifold g hg) = ∫ P, fb P ∂((T (φ i)).varifold g hg) := by
      intro i
      have hKm : MeasurableSet[borel M] K := hK.isClosed.measurableSet
      have h0 := rectChain_restrict_compl_eq_zero_of_support_subset g hg
        ((S_star (φ i)).1 - (T (φ i)).1) hKm (hAdm_supp (φ i) (S_star (φ i)) (hSstar_adm (φ i)))
      rw [RectChain.sub_eq_add, RectChain.restrict_add] at h0
      have hrestr_eq : (S_star (φ i)).1.restrict Kᶜ hKm.compl = (T (φ i)).1.restrict Kᶜ hKm.compl := by
        have := congrArg (fun X => X + (T (φ i)).1.restrict Kᶜ hKm.compl) h0
        simpa [RectChain.add_assoc, RectChain.add_self, RectChain.add_zero, RectChain.zero_add] using this
      have hvar_eq : ((S_star (φ i)).varifold g hg).restrict (Plane.pt ⁻¹' Kᶜ) =
          ((T (φ i)).varifold g hg).restrict (Plane.pt ⁻¹' Kᶜ) := by
        change ((S_star (φ i)).1.varifold g hg).restrict (Plane.pt ⁻¹' Kᶜ) =
          ((T (φ i)).1.varifold g hg).restrict (Plane.pt ⁻¹' Kᶜ)
        rw [← RectChain.varifold_restrict g hg (S_star (φ i)).1 hKm.compl,
          ← RectChain.varifold_restrict g hg (T (φ i)).1 hKm.compl, hrestr_eq]
      have hKcm := (hK.isClosed.isOpen_compl.preimage continuous_plane_pt).measurableSet
      have hfb_ind : (fun P => fb P) = (Plane.pt ⁻¹' Kᶜ).indicator (fun P => fb P) := by
        funext P
        by_cases hP : P.pt ∈ Kᶜ
        · rw [Set.indicator_of_mem (show P ∈ Plane.pt ⁻¹' Kᶜ from hP)]
        · rw [Set.indicator_of_notMem (show P ∉ Plane.pt ⁻¹' Kᶜ from hP)]; exact hf P hP
      rw [hfb_ind, integral_indicator hKcm, integral_indicator hKcm, hvar_eq]
    have h1 := hSstar_tend fb
    have h2 := (hT_tend fb).comp hφ_mono.tendsto_atTop
    simp_rw [heq_i] at h1
    exact tendsto_nhds_unique h1 h2
  -- Total mass equality `V_star.real univ = V.real univ`!
  have hVstar_mass : V_star.real univ = V.real univ := by
    have hT_m : Tendsto (fun i => ((T (φ i)).mass g hg).toReal) atTop (𝓝 (V.real univ)) := by
      have h1 := (hT_tend (BoundedContinuousFunction.const (Plane n M) (1 : ℝ))).comp hφ_mono.tendsto_atTop
      simpa [Mod2Cycle.mass, Mod2Cycle.varifold, RectChain.mass, measureReal_def, Function.comp_def] using h1
    have hS_m : Tendsto (fun i => ((S_star (φ i)).mass g hg).toReal) atTop (𝓝 (V_star.real univ)) := by
      have h1 := hSstar_tend (BoundedContinuousFunction.const (Plane n M) (1 : ℝ))
      simpa [Mod2Cycle.mass, Mod2Cycle.varifold, RectChain.mass, measureReal_def] using h1
    have hS_m' : Tendsto (fun i => ((S_star (φ i)).mass g hg).toReal) atTop (𝓝 (V.real univ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using hT_m.sub (hε_tend.comp hφ_mono.tendsto_atTop)) hT_m
        (fun i => hAdm_lb (φ i) (S_star (φ i)) (hSstar_adm (φ i)))
        (fun i => hSstar_leT (φ i))
    exact tendsto_nhds_unique hS_m hS_m'
  -- Stability of `V_star` on `interior K` (and on `U` via `IsAlmostMinimizingIn m g hg U V_star`!)
  have hVstar_am_U : IsAlmostMinimizingIn m g hg U V_star := by
    refine ⟨hVstar_m, fun ε' hε' => ?_⟩
    have hev1 : ∀ᶠ i in atTop, ε (φ i) < ε' := (hε_tend.comp hφ_mono.tendsto_atTop).eventually (Iio_mem_nhds hε')
    have hev2 : ∀ᶠ i in atTop, pittsDist ((S_star (φ i)).varifold g hg) V_star < ε' :=
      hSstar_pitts_Vstar.eventually (Iio_mem_nhds hε')
    obtain ⟨i, hi1, hi2⟩ := (hev1.and hev2).exists
    refine ⟨δ (φ i), hδ_pos (φ i), S_star (φ i), ?_, hi2⟩
    intro q seq hseq0 hseq_supp hseq_step hseq_mass
    rcases hSstar_adm (φ i) with ⟨q₁, seq₁, h10, h1end, h1supp, h1step, h1mass⟩
    have hseq_supp' : ∀ j, ((seq j).1 - (T (φ i)).1).support ⊆ U := fun j => by
      have heq : (seq j).1 - (T (φ i)).1 = ((seq j).1 - (S_star (φ i)).1) + ((S_star (φ i)).1 - (T (φ i)).1) := by
        rw [RectChain.sub_eq_add, RectChain.sub_eq_add, RectChain.sub_eq_add,
          RectChain.add_assoc, ← RectChain.add_assoc (S_star (φ i)).1 (S_star (φ i)).1,
          RectChain.add_self, RectChain.zero_add]
      rw [heq]
      refine (RectChain.support_add_subset _ _).trans (union_subset (hseq_supp j) ?_)
      rw [← h1end]; exact (h1supp (Fin.last q₁)).trans hKU
    obtain ⟨seq_all, hall0, hall_end, hall_supp, hall_step, hall_mass⟩ :=
      chain_concat g hg seq₁ seq (h1end.trans hseq0.symm)
        (fun j => (h1supp j).trans hKU) hseq_supp' h1step hseq_step h1mass
        (fun j => (hseq_mass j).trans (by linarith [hSstar_leT (φ i)]))
    have hlb := hT_am (φ i) (q₁ + q) seq_all (hall0.trans h10) hall_supp hall_step hall_mass
    rw [hall_end] at hlb
    have hi1' : ε (φ i) < ε' := hi1
    linarith [hSstar_leT (φ i), hi1']
  have hVstar_stab_U : IsStableIn g U V_star :=
    lemma_4_5_amstable hn hm1 hmn hHom hSlice hPitts g hg U hU V_star hVstar_am_U
  have hVstar_stab_int : IsStableIn g (interior K) V_star :=
    ⟨fun Φ C hΦ hΦ0 hC hCK hΦout => hVstar_stab_U.1 Φ C hΦ hΦ0 hC (hCK.trans (interior_subset.trans hKU)) hΦout,
     fun Φ C hΦ hΦ0 hC hCK hΦout => hVstar_stab_U.2 Φ C hΦ hΦ0 hC (hCK.trans (interior_subset.trans hKU)) hΦout⟩
  -- Stationarity on `Kᶜ` (since `V_star = V` outside `K` and `V` is stationary on `M`)!
  have hVstar_stat_Kc : IsStationaryIn g Kᶜ V_star := by
    intro Φ C hΦ hΦ0 hC hCKc hΦout
    obtain ⟨_, _, J₁, _, _, _, hJ₁_cont, _, hExp⟩ := planeJacobian_C2_expansion g hg Φ hΦ hΦ0
    have hJ₁_out : ∀ P : Plane n M, P.pt ∉ Kᶜ → J₁ P = 0 := by
      intro P hP
      have hnotC : P.pt ∉ C := fun h => hP (hCKc h)
      have h1 : ∀ s : ℝ, planeJacobian g (fun x => Φ (s, x)) P = 1 := fun s => by
        have hev : (fun x => Φ (s, x)) =ᶠ[𝓝 P.pt] id := by
          filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hnotC] with x hx
          exact hΦout s x hx
        have hpt_s : Φ (s, P.pt) = P.pt := hΦout s P.pt hnotC
        have h1_d : ∀ u : TangentSpace (𝓡 n) P.pt,
            (mfderiv (𝓡 n) (𝓡 n) (fun x => Φ (s, x)) P.pt u : Eu n) = (u : Eu n) := by
          have hd_f : MDifferentiableAt (𝓡 n) (𝓡 n) (fun x => Φ (s, x)) P.pt :=
            (hΦ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) P.pt
          have hwr : writtenInExtChartAt (𝓡 n) (𝓡 n) P.pt (fun x => Φ (s, x)) =ᶠ[𝓝 (extChartAt (𝓡 n) P.pt P.pt)] id := by
            let c := extChartAt (𝓡 n) P.pt
            have hcont : ContinuousAt c.symm (c P.pt) :=
              (continuousOn_extChartAt_symm P.pt).continuousAt (extChartAt_target_mem_nhds P.pt)
            have hmap : c.symm (c P.pt) = P.pt := c.left_inv (mem_extChartAt_source P.pt)
            have hev0 : ∀ᶠ x in 𝓝 (c.symm (c P.pt)), Φ (s, x) = x := by rw [hmap]; exact hev
            have hev1 : ∀ᶠ z in 𝓝 (c P.pt), Φ (s, c.symm z) = c.symm z :=
              hcont.tendsto.eventually hev0
            filter_upwards [hev1, extChartAt_target_mem_nhds P.pt] with z hz hzt
            simp only [writtenInExtChartAt, Function.comp_apply, c, hz, hpt_s]
            exact (extChartAt (𝓡 n) P.pt).right_inv hzt
          intro u
          rw [mfderiv, ite_eq_left hd_f]
          have hr : range (𝓡 n) = univ := Set.range_id
          rw [hr, fderivWithin_univ, hwr.fderiv_eq, fderiv_id]
          rfl
        have hgram_eq_of_eq : ∀ (y : M) (hy : y = P.pt)
            (L : TangentSpace (𝓡 n) P.pt →L[ℝ] TangentSpace (𝓡 n) y),
            (∀ u : TangentSpace (𝓡 n) P.pt, (L u : Eu n) = (u : Eu n)) →
            (gram g y fun i => L (Module.finBasis ℝ P.dir i).1) =
              gram g P.pt fun i => (Module.finBasis ℝ P.dir i).1 := by
          rintro _ rfl L hL
          ext a b
          simp only [gram, Matrix.of_apply]
          have ha : L (Module.finBasis ℝ P.dir a).1 = (Module.finBasis ℝ P.dir a).1 := hL _
          have hb : L (Module.finBasis ℝ P.dir b).1 = (Module.finBasis ℝ P.dir b).1 := hL _
          rw [ha, hb]
        have hgram_eq :
            (gram g ((fun x => Φ (s, x)) P.pt) fun i =>
              mfderiv (𝓡 n) (𝓡 n) (fun x => Φ (s, x)) P.pt (Module.finBasis ℝ P.dir i).1) =
            (gram g P.pt fun i => (Module.finBasis ℝ P.dir i).1) :=
          hgram_eq_of_eq (Φ (s, P.pt)) hpt_s (mfderiv (𝓡 n) (𝓡 n) (fun x => Φ (s, x)) P.pt) h1_d
        unfold planeJacobian
        rw [hgram_eq]
        have hpos : 0 < (gram g P.pt fun i => (Module.finBasis ℝ P.dir i).1).det :=
          det_gram_pos hg P.pt
            ((Module.finBasis ℝ P.dir).linearIndependent.map' P.dir.subtype (Submodule.ker_subtype P.dir))
        rw [div_self hpos.ne', Real.sqrt_one]
      have hd := (hExp (Measure.dirac P) (by simp)).1
      simp_rw [integral_dirac] at hd
      have hd' : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (J₁ P) 0 :=
        hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (h1 s).symm)
      exact hd'.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    have hKcm := (hK.isClosed.isOpen_compl.preimage continuous_plane_pt).measurableSet
    have hJ₁_ind : J₁ = (Plane.pt ⁻¹' Kᶜ).indicator J₁ := by
      funext P
      by_cases hP : P.pt ∈ Kᶜ
      · rw [Set.indicator_of_mem (show P ∈ Plane.pt ⁻¹' Kᶜ from hP)]
      · rw [Set.indicator_of_notMem (show P ∉ Plane.pt ⁻¹' Kᶜ from hP)]; exact hJ₁_out P hP
    have hint_eq : ∫ P, J₁ P ∂V_star = ∫ P, J₁ P ∂V := by
      conv_lhs => rw [hJ₁_ind]
      conv_rhs => rw [hJ₁_ind]
      rw [integral_indicator hKcm, integral_indicator hKcm, hVstar_out]
    have hV_zero : ∫ P, J₁ P ∂V = 0 :=
      (hExp V hVm.1).1.unique (hstat.2 Φ hΦ hΦ0)
    have hd := (hExp V_star hVstar_m.1).1
    rwa [hint_eq, hV_zero] at hd
  -- Combine `hVstar_stab_U.1` and `hVstar_stat_Kc` via `isStationaryIn_union_of_isOpen`!
  have hVstar_stat : DistinctAreas.IsStationary g V_star := by
    have hunion : U ∪ Kᶜ = univ := by
      ext x; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases h : x ∈ K
      · exact Or.inl (hKU h)
      · exact Or.inr h
    refine (isStationary_iff_isStationaryIn_univ g V_star).mpr ⟨hVstar_m.1, ?_⟩
    rw [← hunion]
    exact isStationaryIn_union_of_isOpen g hg hU hK.isClosed.isOpen_compl V_star hVstar_m.1
      hVstar_stab_U.1 hVstar_stat_Kc
  exact ⟨V_star, fun i => V_i (φ i), fun i => S_i (φ i),
    hVstar_m, hVstar_stat, hVstar_out, hVstar_mass, hVstar_int, hVstar_stab_int, hVstar_tend,
    fun i => ⟨hVi_m (φ i), hVi_mass (φ i), hVi_eq_Si (φ i), hVi_stat (φ i), hVi_stab (φ i),
      hSi_min (φ i)⟩⟩

end MinimalEquidistribution

