/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.AllardVarying
public import MinimalEquidistribution.Proofs.AlmostMinCore

/-!
# Flat `n`-Torus Blowup Infrastructure for `Theorem 4.3` and `Proposition 4.8`

We construct the reusable blowup toolkit shared by `AlmostMinIntegrality.lean` (`Theorem 4.3`)
and `ClassCompactness.lean` (`Proposition 4.8` Step 2):

1. **The flat `n`-torus `TorusN n : ClosedManifold n`** (`(S¹)^n`) with its exact flat product
   metric `gFlat n ∈ Met n (TorusN n)` and isometric chart `torusExp n : Eu n → TorusN n` with
   smooth inverse `torusLog n` on `torusExp n '' Metric.ball 0 6`, satisfying
   `gFlat n (torusExp n z) (d(torusExp n)_z u) (d(torusExp n)_z v) = inner ℝ u v` identically.
2. **Global orthonormal chart `exists_orthonormal_global_chart`:** at any `x ∈ M`, a smooth open
   embedding `ψ : Eu n → M` with `ψ 0 = x`, `g_x(dψ_0 u, dψ_0 v) = inner ℝ u v`, and bi-Lipschitz
   geodesic distance comparison `(4/5) ‖w‖ ≤ d_g(x, ψ w) ≤ (6/5) ‖w‖` for small `‖w‖`.
3. **Smoothly rescaled torus metrics `rescaledTorusMetric`:** a smooth path
   `ρ ↦ g_T(ρ) ∈ Met n (TorusN n)` with `g_T(0) = gFlat n`, `Continuous g_T`, and on
   `torusExp n '' Metric.ball 0 (9/2)` equal to `ρ⁻² (ψ(ρ • ·) ∘ torusLog n)^* g`.
4. **Blowup varifolds `blowupVarifold`:** pushforward of `ρ⁻ᵐ • (V ⌞ ψ(ρ • B(0, 9/2)))` along
   `torusExp n ∘ (ρ⁻¹ • ·) ∘ ψ⁻¹`, with transfer lemmas for `IsMVarifold m`, total mass,
   `IsStationaryIn`, `IsStableIn`, `IsIntegralVarifold`, `HasOptimalRegularityIn`, and weight
   integrals.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Classical
open MeasureTheory Set Filter Bundle

namespace MinimalEquidistribution

open DistinctAreas

/-! ### Part 1: Round metric on `circle1` and smooth circle exponential -/

/-- Canonical embedding `circle1 → Eu 2` as a clean function on `circle1.carrier`. -/
def circle1Val (q : circle1) : Eu 2 := q.1

/-- The smooth map `t ↦ (cos t, sin t)` from `ℝ` to `circle1`. -/
noncomputable def circleExp (t : ℝ) : circle1 :=
  ⟨WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then Real.cos t else Real.sin t), by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2,
        ‖(if i = 0 then Real.cos t else Real.sin t)‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq t
    rw [hsum, Real.sqrt_one]⟩

theorem contMDiff_circleExp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ circleExp := by
  have : Fact (Module.finrank ℝ (Eu 2) = 1 + 1) := ⟨by simp⟩
  have hval : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Eu 2) ∞ (fun t : ℝ => (circleExp t).1) := by
    have hpi : ContDiff ℝ ∞ (fun t : ℝ => fun i : Fin 2 => if i = 0 then Real.cos t else Real.sin t) :=
      contDiff_pi.mpr fun i => by fin_cases i <;> simp [Real.contDiff_cos, Real.contDiff_sin]
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp hpi).contMDiff
  exact hval.codRestrict_sphere (fun t => (circleExp t).2)

/-- Smooth rotation curve `t ↦ (x cos t - y sin t, x sin t + y cos t)` on `circle1` passing
through `q = (x, y)` at `t = 0`. -/
noncomputable def circleRot (q : circle1) (t : ℝ) : circle1 :=
  ⟨WithLp.toLp 2 (fun i : Fin 2 =>
    if i = 0 then q.1.ofLp 0 * Real.cos t - q.1.ofLp 1 * Real.sin t
    else q.1.ofLp 0 * Real.sin t + q.1.ofLp 1 * Real.cos t), by
    have hq : (q.1.ofLp 0) ^ 2 + (q.1.ofLp 1) ^ 2 = 1 := by
      have h1 : ‖q.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using q.2
      have h2 := congrArg (fun r : ℝ => r ^ 2) h1
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, Real.norm_eq_abs, sq_abs]
    have halg : (q.1.ofLp 0 * Real.cos t - q.1.ofLp 1 * Real.sin t) ^ 2 +
        (q.1.ofLp 0 * Real.sin t + q.1.ofLp 1 * Real.cos t) ^ 2 =
        ((q.1.ofLp 0) ^ 2 + (q.1.ofLp 1) ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    rw [halg, hq, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_one]⟩

theorem circleRot_zero (q : circle1) : circleRot q 0 = q := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [circleRot]

theorem contMDiff_circleRot (q : circle1) : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (circleRot q) := by
  have : Fact (Module.finrank ℝ (Eu 2) = 1 + 1) := ⟨by simp⟩
  have hpi : ContDiff ℝ ∞ (fun t : ℝ => fun i : Fin 2 =>
      if i = 0 then q.1.ofLp 0 * Real.cos t - q.1.ofLp 1 * Real.sin t
      else q.1.ofLp 0 * Real.sin t + q.1.ofLp 1 * Real.cos t) :=
    contDiff_pi.mpr fun i => by
      fin_cases i
      · simp; exact (contDiff_const.mul Real.contDiff_cos).sub (contDiff_const.mul Real.contDiff_sin)
      · simp; exact (contDiff_const.mul Real.contDiff_sin).add (contDiff_const.mul Real.contDiff_cos)
  have hval : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Eu 2) ∞ (fun t : ℝ => (circleRot q t).1) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp hpi).contMDiff
  exact hval.codRestrict_sphere (fun t => (circleRot q t).2)

theorem contMDiff_circle1Val : ContMDiff (𝓡 1) (𝓡 2) ∞ circle1Val := by
  have : Fact (Module.finrank ℝ (Eu 2) = 1 + 1) := ⟨by simp⟩
  exact (contMDiff_coe_sphere (E := Eu 2) (n := 1)).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)

theorem mfderiv_circle1Val_injective (q : circle1) :
    Function.Injective (mfderiv (𝓡 1) (𝓡 2) circle1Val q) := by
  have hcomp : mfderiv 𝓘(ℝ) (𝓡 2) (circle1Val ∘ circleRot q) 0 =
      (mfderiv (𝓡 1) (𝓡 2) circle1Val q).comp (mfderiv 𝓘(ℝ) (𝓡 1) (circleRot q) 0) := by
    have h := mfderiv_comp (0 : ℝ)
      (by rw [circleRot_zero]; exact contMDiff_circle1Val.mdifferentiable (by simp) q)
      ((contMDiff_circleRot q).mdifferentiable (by simp) 0)
    rw [circleRot_zero] at h
    exact h
  have hd_val : HasDerivAt (fun t : ℝ => circle1Val (circleRot q t))
      (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(q.1.ofLp 1) else q.1.ofLp 0)) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => q.1.ofLp 0 * Real.cos t - q.1.ofLp 1 * Real.sin t)
        (-(q.1.ofLp 1)) 0 := by
      have ha := (Real.hasDerivAt_cos 0).const_mul (q.1.ofLp 0)
      have hb := (Real.hasDerivAt_sin 0).const_mul (q.1.ofLp 1)
      have hsub := ha.fun_sub hb
      simpa using hsub
    have h1 : HasDerivAt (fun t : ℝ => q.1.ofLp 0 * Real.sin t + q.1.ofLp 1 * Real.cos t)
        (q.1.ofLp 0) 0 := by
      have ha := (Real.hasDerivAt_sin 0).const_mul (q.1.ofLp 0)
      have hb := (Real.hasDerivAt_cos 0).const_mul (q.1.ofLp 1)
      have hadd := ha.fun_add hb
      simpa using hadd
    have hpi : HasDerivAt (fun t : ℝ => fun i : Fin 2 =>
        if i = 0 then q.1.ofLp 0 * Real.cos t - q.1.ofLp 1 * Real.sin t
        else q.1.ofLp 0 * Real.sin t + q.1.ofLp 1 * Real.cos t)
        (fun i : Fin 2 => if i = 0 then -(q.1.ofLp 1) else q.1.ofLp 0) 0 :=
      hasDerivAt_pi.mpr fun i => by fin_cases i <;> simpa using ‹_›
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
  have hmfd_eq : (mfderiv 𝓘(ℝ) (𝓡 2) (circle1Val ∘ circleRot q) 0 (1 : ℝ) : Eu 2) =
      WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(q.1.ofLp 1) else q.1.ofLp 0) := by
    have hmfd : mfderiv 𝓘(ℝ) (𝓡 2) (circle1Val ∘ circleRot q) 0 =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(q.1.ofLp 1) else q.1.ofLp 0)) :=
      hd_val.hasFDerivAt.hasMFDerivAt.mfderiv
    rw [hmfd]
    change (1 : ℝ) • WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(q.1.ofLp 1) else q.1.ofLp 0) =
      WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(q.1.ofLp 1) else q.1.ofLp 0)
    rw [one_smul]
  have hne0 : WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(q.1.ofLp 1) else q.1.ofLp 0) ≠ 0 := by
    intro hzero
    have h0 : -(q.1.ofLp 1) = 0 := by simpa using congrArg (fun v : Eu 2 => v.ofLp 0) hzero
    have h1 : q.1.ofLp 0 = 0 := by simpa using congrArg (fun v : Eu 2 => v.ofLp 1) hzero
    have hq : ‖q.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using q.2
    have hq0 : q.1 = 0 := by ext i; fin_cases i <;> simp [h1, neg_eq_zero.mp h0]
    rw [hq0, norm_zero] at hq
    norm_num at hq
  let L : Eu 1 →L[ℝ] Eu 2 := mfderiv (𝓡 1) (𝓡 2) circle1Val q
  let v₀ : Eu 1 := mfderiv 𝓘(ℝ) (𝓡 1) (circleRot q) 0 (1 : ℝ)
  have hLv₀ : L v₀ ≠ 0 := by
    have h1 := congrArg (fun T : ℝ →L[ℝ] Eu 2 => T (1 : ℝ)) hcomp
    have h2 : L v₀ = (mfderiv 𝓘(ℝ) (𝓡 2) (circle1Val ∘ circleRot q) 0 (1 : ℝ) : Eu 2) := h1.symm
    rw [h2, hmfd_eq]
    exact hne0
  have hv₀_ne : v₀.ofLp 0 ≠ 0 := by
    intro hv0
    have : v₀ = 0 := by ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact hv0
    exact hLv₀ (by rw [this, map_zero])
  intro a b hab
  let a' : Eu 1 := a
  let b' : Eu 1 := b
  have hab' : L a' = L b' := hab
  have hsub : L (a' - b') = 0 := by rw [map_sub, hab', sub_self]
  have ha_eq : a' - b' = ((a'.ofLp 0 - b'.ofLp 0) / v₀.ofLp 0) • v₀ := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [div_mul_cancel₀ _ hv₀_ne]
  rw [ha_eq, map_smul, smul_eq_zero] at hsub
  have hc0 : (a'.ofLp 0 - b'.ofLp 0) / v₀.ofLp 0 = 0 := hsub.resolve_right hLv₀
  have hd0 : a'.ofLp 0 - b'.ofLp 0 = 0 := (div_eq_zero_iff.mp hc0).resolve_right hv₀_ne
  suffices h : a' = b' from h
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  linarith

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The standard round Riemannian metric on `circle1 ⊂ Eu 2`, pulled back from the Euclidean inner
product on `Eu 2`. -/
noncomputable def gS1Round : SymTensor 1 circle1 := by
  let Γ₀ : (q : circle1) → TangentSpace (𝓡 1) q →L[ℝ] TangentSpace (𝓡 1) q →L[ℝ] ℝ :=
    fun q =>
      let d : Eu 1 →L[ℝ] Eu 2 := mfderiv (𝓡 1) (𝓡 2) circle1Val q
      let b : Bil 1 := (innerSL ℝ (E := Eu 2)).bilinearComp d d
      b
  have hsm : ContMDiff (𝓘(ℝ).prod (𝓡 1)) ((𝓡 1).prod 𝓘(ℝ, Bil 1)) ∞
      (fun z : ℝ × circle1 => TotalSpace.mk' (Bil 1)
        (E := fun q : circle1 => TangentSpace (𝓡 1) q →L[ℝ] TangentSpace (𝓡 1) q →L[ℝ] ℝ)
        z.2 (Γ₀ z.2)) := by
    refine (contMDiff_section_iff (M := circle1) (fun _ => Γ₀)).2 ?_
    intro q₀
    have hval_cd : ContDiffOn ℝ ∞ (fun y : Eu 1 => circle1Val ((chartAt (Eu 1) q₀).symm y))
        (chartAt (Eu 1) q₀).target := by
      have h1 : ContMDiffOn (𝓡 1) (𝓡 2) ∞ (circle1Val ∘ (chartAt (Eu 1) q₀).symm)
          (chartAt (Eu 1) q₀).target :=
        contMDiff_circle1Val.comp_contMDiffOn contMDiffOn_chart_symm
      exact (contMDiffOn_iff_contDiffOn (f := circle1Val ∘ (chartAt (Eu 1) q₀).symm)).1 h1
    have hfd_cd : ContDiffOn ℝ ∞ (fun y : Eu 1 => fderiv ℝ (fun w : Eu 1 => circle1Val ((chartAt (Eu 1) q₀).symm w)) y)
        (chartAt (Eu 1) q₀).target :=
      (hval_cd.fderivWithin (chartAt (Eu 1) q₀).open_target.uniqueDiffOn (by simp)).congr
        fun y hy => (fderivWithin_of_isOpen (chartAt (Eu 1) q₀).open_target hy).symm
    let bilBilin : (Eu 1 →L[ℝ] Eu 2) →L[ℝ] (Eu 1 →L[ℝ] Eu 2) →L[ℝ] Bil 1 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A => LinearMap.toContinuousLinearMap
            { toFun := fun B => (innerSL ℝ (E := Eu 2)).bilinearComp A B
              map_add' := fun B₁ B₂ => by ext u v; simp [inner_add_right]
              map_smul' := fun c B => by ext u v; simp }
          map_add' := fun A₁ A₂ => by ext B u v; simp
          map_smul' := fun c A => by ext B u v; simp }
    have hpull_cd : ContDiffOn ℝ ∞
        (fun z : ℝ × Eu 1 =>
          bilBilin (fderiv ℝ (fun w : Eu 1 => circle1Val ((chartAt (Eu 1) q₀).symm w)) z.2)
            (fderiv ℝ (fun w : Eu 1 => circle1Val ((chartAt (Eu 1) q₀).symm w)) z.2))
        (univ ×ˢ (chartAt (Eu 1) q₀).target) := by
      have hfd2 : ContDiffOn ℝ ∞
          (fun z : ℝ × Eu 1 => fderiv ℝ (fun w : Eu 1 => circle1Val ((chartAt (Eu 1) q₀).symm w)) z.2)
          (univ ×ˢ (chartAt (Eu 1) q₀).target) :=
        hfd_cd.comp contDiffOn_snd fun _ hz => hz.2
      exact (bilBilin.contDiff.comp_contDiffOn hfd2).clm_apply hfd2
    refine hpull_cd.congr fun z hz => ?_
    ext u v
    have hchain : (mfderiv (𝓡 1) (𝓡 2) circle1Val ((chartAt (Eu 1) q₀).symm z.2)).comp
        (chartD (M := circle1) q₀ z.2) =
        fderiv ℝ (fun w : Eu 1 => circle1Val ((chartAt (Eu 1) q₀).symm w)) z.2 := by
      have hd1 : MDifferentiableAt (𝓡 1) (𝓡 2) circle1Val ((chartAt (Eu 1) q₀).symm z.2) :=
        contMDiff_circle1Val.mdifferentiable (by simp) _
      have hd2 : MDifferentiableAt (𝓡 1) (𝓡 1) (chartAt (Eu 1) q₀).symm z.2 :=
        (contMDiffOn_chart_symm.contMDiffAt ((chartAt (Eu 1) q₀).open_target.mem_nhds hz.2)).mdifferentiableAt
          (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
      have hc := mfderiv_comp z.2 hd1 hd2
      have hdiff : DifferentiableAt ℝ (fun w : Eu 1 => circle1Val ((chartAt (Eu 1) q₀).symm w)) z.2 :=
        (hval_cd.contDiffAt ((chartAt (Eu 1) q₀).open_target.mem_nhds hz.2)).differentiableAt
          (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
      have hmfe : mfderiv (𝓡 1) (𝓡 2) (circle1Val ∘ (chartAt (Eu 1) q₀).symm) z.2 =
          fderiv ℝ (fun w : Eu 1 => circle1Val ((chartAt (Eu 1) q₀).symm w)) z.2 :=
        mfderiv_eu hdiff
      rw [← hmfe, hc]
      rfl
    have hu : (mfderiv (𝓡 1) (𝓡 2) circle1Val ((chartAt (Eu 1) q₀).symm z.2)
        (chartD (M := circle1) q₀ z.2 u) : Eu 2) =
        fderiv ℝ (fun w : Eu 1 => circle1Val ((chartAt (Eu 1) q₀).symm w)) z.2 u :=
      congrArg (fun T : Eu 1 →L[ℝ] Eu 2 => T u) hchain
    have hv : (mfderiv (𝓡 1) (𝓡 2) circle1Val ((chartAt (Eu 1) q₀).symm z.2)
        (chartD (M := circle1) q₀ z.2 v) : Eu 2) =
        fderiv ℝ (fun w : Eu 1 => circle1Val ((chartAt (Eu 1) q₀).symm w)) z.2 v :=
      congrArg (fun T : Eu 1 →L[ℝ] Eu 2 => T v) hchain
    change inner ℝ ((mfderiv (𝓡 1) (𝓡 2) circle1Val ((chartAt (Eu 1) q₀).symm z.2)
        (chartD (M := circle1) q₀ z.2 u) : Eu 2))
      ((mfderiv (𝓡 1) (𝓡 2) circle1Val ((chartAt (Eu 1) q₀).symm z.2)
        (chartD (M := circle1) q₀ z.2 v) : Eu 2)) =
      inner ℝ (fderiv ℝ (fun w : Eu 1 => circle1Val ((chartAt (Eu 1) q₀).symm w)) z.2 u)
        (fderiv ℝ (fun w : Eu 1 => circle1Val ((chartAt (Eu 1) q₀).symm w)) z.2 v)
    rw [hu, hv]
    rfl
  refine ⟨⟨Γ₀, hsm.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)⟩, ?_⟩
  intro q u v
  change inner ℝ ((mfderiv (𝓡 1) (𝓡 2) circle1Val q u : Eu 2)) ((mfderiv (𝓡 1) (𝓡 2) circle1Val q v : Eu 2)) =
    inner ℝ ((mfderiv (𝓡 1) (𝓡 2) circle1Val q v : Eu 2)) ((mfderiv (𝓡 1) (𝓡 2) circle1Val q u : Eu 2))
  exact real_inner_comm _ _

theorem gS1Round_apply (q : circle1) (u v : TangentSpace (𝓡 1) q) :
    gS1Round.1 q u v =
      inner ℝ (mfderiv (𝓡 1) (𝓡 2) circle1Val q u : Eu 2)
        (mfderiv (𝓡 1) (𝓡 2) circle1Val q v : Eu 2) := rfl

theorem gS1Round_mem_Met : gS1Round ∈ Met 1 circle1 := by
  intro q v hv
  rw [gS1Round_apply]
  have hne : (mfderiv (𝓡 1) (𝓡 2) circle1Val q v : Eu 2) ≠ 0 := fun h0 =>
    hv (mfderiv_circle1Val_injective q (by change (mfderiv (𝓡 1) (𝓡 2) circle1Val q v : Eu 2) = _; rw [h0, map_zero]))
  exact real_inner_self_pos.mpr hne

theorem gS1Round_circleExp (t a b : ℝ) :
    gS1Round.1 (circleExp t)
      (mfderiv 𝓘(ℝ) (𝓡 1) circleExp t a) (mfderiv 𝓘(ℝ) (𝓡 1) circleExp t b) = a * b := by
  rw [gS1Round_apply]
  have hcomp : mfderiv 𝓘(ℝ) (𝓡 2) (circle1Val ∘ circleExp) t =
      (mfderiv (𝓡 1) (𝓡 2) circle1Val (circleExp t)).comp
        (mfderiv 𝓘(ℝ) (𝓡 1) circleExp t) :=
    mfderiv_comp t (contMDiff_circle1Val.mdifferentiable (by simp) _)
      (contMDiff_circleExp.mdifferentiable (by simp) t)
  have hd : HasDerivAt (fun s : ℝ => circle1Val (circleExp s))
      (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(Real.sin t) else Real.cos t)) t := by
    have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 2 => if i = 0 then Real.cos s else Real.sin s)
        (fun i : Fin 2 => if i = 0 then -(Real.sin t) else Real.cos t) t :=
      hasDerivAt_pi.mpr fun i => by
        fin_cases i
        · simpa using Real.hasDerivAt_cos t
        · simpa using Real.hasDerivAt_sin t
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi
  have heval : ∀ r : ℝ,
      (mfderiv (𝓡 1) (𝓡 2) circle1Val (circleExp t) (mfderiv 𝓘(ℝ) (𝓡 1) circleExp t r) : Eu 2) =
      r • WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(Real.sin t) else Real.cos t) := fun r => by
    have h1 := congrArg (fun T : ℝ →L[ℝ] Eu 2 => T r) hcomp.symm
    have hmfd : mfderiv 𝓘(ℝ) (𝓡 2) (circle1Val ∘ circleExp) t =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(Real.sin t) else Real.cos t)) :=
      hd.hasFDerivAt.hasMFDerivAt.mfderiv
    have h1' : (mfderiv (𝓡 1) (𝓡 2) circle1Val (circleExp t) (mfderiv 𝓘(ℝ) (𝓡 1) circleExp t r) : Eu 2) =
        (mfderiv 𝓘(ℝ) (𝓡 2) (circle1Val ∘ circleExp) t r : Eu 2) := h1
    rw [h1', hmfd]; rfl
  let u_dir : Eu 2 := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(Real.sin t) else Real.cos t)
  change inner ℝ (mfderiv (𝓡 1) (𝓡 2) circle1Val (circleExp t) (mfderiv 𝓘(ℝ) (𝓡 1) circleExp t a) : Eu 2)
    (mfderiv (𝓡 1) (𝓡 2) circle1Val (circleExp t) (mfderiv 𝓘(ℝ) (𝓡 1) circleExp t b) : Eu 2) = a * b
  rw [heval a, heval b]
  change inner ℝ (a • u_dir) (b • u_dir) = a * b
  rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [u_dir, dotProduct, Fin.sum_univ_two, star_trivial, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
  have h1 : -(Real.sin t) * -(Real.sin t) + Real.cos t * Real.cos t = 1 := by
    nlinarith [Real.cos_sq_add_sin_sq t]
  rw [h1, mul_one]

/-! ### Part 2: The flat `n`-torus `TorusN n` as a `ClosedManifold n` -/

set_option synthInstance.maxHeartbeats 200000 in
/-- Canonical continuous linear equivalence `(Fin n → Eu 1) ≃L[ℝ] Eu n`. -/
noncomputable def finEuEquiv (n : ℕ) : (Fin n → Eu 1) ≃L[ℝ] Eu n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun f => WithLp.toLp 2 (fun i : Fin n => (f i).ofLp 0)
      invFun := fun z i => WithLp.toLp 2 (fun _ : Fin 1 => z.ofLp i)
      map_add' := fun f g => by ext i; rfl
      map_smul' := fun c f => by ext i; rfl
      left_inv := fun f => by
        funext i; ext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; rfl
      right_inv := fun z => by ext i; rfl }

/-- Thin wrapper around `Fin n → circle1` carrying a clean `ChartedSpace (Eu n)` instance. -/
structure TorusN (n : ℕ) where
  coord : Fin n → circle1

namespace TorusN

variable {n : ℕ}

noncomputable instance : TopologicalSpace (TorusN n) :=
  TopologicalSpace.induced TorusN.coord inferInstance

noncomputable def toPiHomeo : TorusN n ≃ₜ (Fin n → circle1) where
  toFun := TorusN.coord
  invFun := TorusN.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : CompactSpace (TorusN n) := toPiHomeo.symm.compactSpace
instance : T2Space (TorusN n) := toPiHomeo.isEmbedding.t2Space
instance : Nonempty (TorusN n) := ⟨⟨fun _ => circle1Base⟩⟩

instance : ConnectedSpace (TorusN n) := by
  have : ConnectedSpace circle1 := connectedSpace_circle1
  exact toPiHomeo.symm.surjective.connectedSpace toPiHomeo.symm.continuous

/-- Lift a product of `n` charts on `circle1` to a chart on `TorusN n` valued in `Eu n`. -/
noncomputable def liftPiChart (c : Fin n → OpenPartialHomeomorph circle1 (Eu 1)) :
    OpenPartialHomeomorph (TorusN n) (Eu n) :=
  (toPiHomeo.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.pi c)).transHomeomorph
    (finEuEquiv n).toHomeomorph

noncomputable instance : ChartedSpace (Eu n) (TorusN n) where
  atlas := liftPiChart '' {c : Fin n → OpenPartialHomeomorph circle1 (Eu 1) |
      ∀ i, c i ∈ atlas (Eu 1) circle1}
  chartAt p := liftPiChart (fun i => chartAt (Eu 1) (p.coord i))
  mem_chart_source p := by
    refine ⟨trivial, fun i _ => mem_chart_source (Eu 1) (p.coord i)⟩
  chart_mem_atlas p := ⟨fun i => chartAt (Eu 1) (p.coord i), fun i => chart_mem_atlas _ _, rfl⟩

/-- Coordinate projection `Eu n →L[ℝ] Eu 1`. -/
noncomputable def projEu (i : Fin n) : Eu n →L[ℝ] Eu 1 :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (finEuEquiv n).symm.toContinuousLinearMap

private theorem liftPiChart_symm_trans_mem
    {c₁ c₂ : Fin n → OpenPartialHomeomorph circle1 (Eu 1)}
    (hc₁ : ∀ i, c₁ i ∈ atlas (Eu 1) circle1) (hc₂ : ∀ i, c₂ i ∈ atlas (Eu 1) circle1) :
    (liftPiChart c₁).symm ≫ₕ liftPiChart c₂ ∈ contDiffGroupoid ∞ (𝓡 n) := by
  have hcomp : ∀ i, (c₁ i).symm ≫ₕ (c₂ i) ∈ contDiffGroupoid ∞ (𝓡 1) := fun i =>
    StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 1)) (hc₁ i) (hc₂ i)
  have hcd_fwd : ∀ i, ContDiffOn ℝ ∞ ((c₁ i).symm ≫ₕ (c₂ i)) ((c₁ i).symm ≫ₕ (c₂ i)).source :=
    fun i => by simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] using (hcomp i).1
  have hcd_symm : ∀ i, ContDiffOn ℝ ∞ ((c₁ i).symm ≫ₕ (c₂ i)).symm ((c₁ i).symm ≫ₕ (c₂ i)).target :=
    fun i => by simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] using (hcomp i).2
  have hsrc : ∀ z ∈ ((liftPiChart c₁).symm ≫ₕ liftPiChart c₂).source, ∀ i,
      projEu i z ∈ ((c₁ i).symm ≫ₕ (c₂ i)).source := by
    intro z hz i
    exact ⟨hz.1.1 i trivial, hz.2.2 i trivial⟩
  have htgt : ∀ z ∈ ((liftPiChart c₁).symm ≫ₕ liftPiChart c₂).target, ∀ i,
      projEu i z ∈ ((c₁ i).symm ≫ₕ (c₂ i)).target := by
    intro z hz i
    exact ⟨hz.1.1 i trivial, hz.2.2 i trivial⟩
  simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid, mfld_simps]
  refine ⟨?_, ?_⟩
  · have hpi : ContDiffOn ℝ ∞
        (fun z : Eu n => fun i : Fin n => ((c₁ i).symm ≫ₕ (c₂ i)) (projEu i z))
        ((liftPiChart c₁).symm ≫ₕ liftPiChart c₂).source :=
      contDiffOn_pi.mpr fun i => (hcd_fwd i).comp (projEu i).contDiff.contDiffOn fun z hz => hsrc z hz i
    have h1 := (finEuEquiv n).contDiff.comp_contDiffOn hpi
    exact h1.congr fun z _ => rfl
  · have hpi : ContDiffOn ℝ ∞
        (fun z : Eu n => fun i : Fin n => ((c₁ i).symm ≫ₕ (c₂ i)).symm (projEu i z))
        ((liftPiChart c₁).symm ≫ₕ liftPiChart c₂).target :=
      contDiffOn_pi.mpr fun i => (hcd_symm i).comp (projEu i).contDiff.contDiffOn fun z hz => htgt z hz i
    have h1 := (finEuEquiv n).contDiff.comp_contDiffOn hpi
    exact h1.congr fun z _ => rfl

instance : HasGroupoid (TorusN n) (contDiffGroupoid ∞ (𝓡 n)) where
  compatible := by
    intro e₁ e₂ he₁ he₂
    rcases he₁ with ⟨c₁, hc₁, rfl⟩
    rcases he₂ with ⟨c₂, hc₂, rfl⟩
    exact liftPiChart_symm_trans_mem hc₁ hc₂

instance : IsManifold (𝓡 n) ∞ (TorusN n) := {}

/-- The `n`-torus packaged as a `ClosedManifold n` (`abbrev` so `.carrier` unfolds definitionally). -/
noncomputable abbrev toClosedManifold (n : ℕ) : ClosedManifold n where
  carrier := TorusN n
  top := inferInstance
  charts := inferInstance
  smooth := inferInstance
  compact := inferInstance
  hausdorff := inferInstance
  nonempty := inferInstance

noncomputable instance : MeasurableSpace (TorusN n) := borel _
instance : BorelSpace (TorusN n) := ⟨rfl⟩
instance : T2Space (Plane n (TorusN n)) := t2Space_plane (M := toClosedManifold n)
instance : CompactSpace (Plane n (TorusN n)) := compactSpace_plane (M := toClosedManifold n)

theorem mem_liftPiChart_target {p : TorusN n} {z : Eu n}
    (hz : z ∈ (chartAt (Eu n) p).target) (i : Fin n) :
    projEu i z ∈ (chartAt (Eu 1) (p.coord i)).target :=
  hz.1 i trivial

theorem contMDiff_coord (i : Fin n) :
    ContMDiff (𝓡 n) (𝓡 1) ∞ (fun p : TorusN n => p.coord i) := by
  intro p₀
  rw [contMDiffAt_iff]
  refine ⟨(continuous_apply i).comp toPiHomeo.continuous |>.continuousAt, ?_⟩
  have heq : (extChartAt (𝓡 1) (p₀.coord i) ∘ (fun p : TorusN n => p.coord i) ∘
      (extChartAt (𝓡 n) p₀).symm) =ᶠ[𝓝 (extChartAt (𝓡 n) p₀ p₀)] projEu i := by
    filter_upwards [(chartAt (Eu n) p₀).open_target.mem_nhds
      ((chartAt (Eu n) p₀).map_source (mem_chart_source (Eu n) p₀))] with z hz
    change chartAt (Eu 1) (p₀.coord i) (((chartAt (Eu n) p₀).symm z).coord i) = projEu i z
    have hsym : ((chartAt (Eu n) p₀).symm z).coord i = (chartAt (Eu 1) (p₀.coord i)).symm (projEu i z) := rfl
    rw [hsym]
    exact (chartAt (Eu 1) (p₀.coord i)).right_inv (mem_liftPiChart_target hz i)
  exact ((projEu i).contDiff.contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
    (heq.filter_mono nhdsWithin_le_nhds) (heq.self_of_nhds)

theorem chartD_coord (p₀ : TorusN n) {z : Eu n} (hz : z ∈ (chartAt (Eu n) p₀).target) (i : Fin n) :
    (mfderiv (𝓡 n) (𝓡 1) (fun p : TorusN n => p.coord i) ((chartAt (Eu n) p₀).symm z)).comp
      (chartD (M := toClosedManifold n) p₀ z) =
    (chartD (M := circle1) (p₀.coord i) (projEu i z)).comp (projEu i) := by
  have hd1 : MDifferentiableAt (𝓡 n) (𝓡 1) (fun p : TorusN n => p.coord i) ((chartAt (Eu n) p₀).symm z) :=
    (contMDiff_coord i).mdifferentiable (by simp) _
  have hd2 : MDifferentiableAt (𝓡 n) (𝓡 n) (chartAt (Eu n) p₀).symm z :=
    (contMDiffOn_chart_symm.contMDiffAt ((chartAt (Eu n) p₀).open_target.mem_nhds hz)).mdifferentiableAt
      (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
  have hd3 : MDifferentiableAt (𝓡 1) (𝓡 1) (chartAt (Eu 1) (p₀.coord i)).symm (projEu i z) :=
    (contMDiffOn_chart_symm.contMDiffAt
      ((chartAt (Eu 1) (p₀.coord i)).open_target.mem_nhds (mem_liftPiChart_target hz i))).mdifferentiableAt
      (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
  have hd4 : MDifferentiableAt (𝓡 n) (𝓡 1) (projEu i) z :=
    (projEu i).contDiff.contMDiff.mdifferentiable (by norm_num : (∞ : WithTop ℕ∞) ≠ 0) z
  have h1 := mfderiv_comp z hd1 hd2
  have h2 := mfderiv_comp z hd3 hd4
  have hfun : ((fun p : TorusN n => p.coord i) ∘ (chartAt (Eu n) p₀).symm) =
      (chartAt (Eu 1) (p₀.coord i)).symm ∘ projEu i := rfl
  have hmfd_proj : mfderiv (𝓡 n) (𝓡 1) (projEu i) z = projEu i := by
    rw [mfderiv_eu (projEu i).differentiableAt, (projEu i).fderiv]
  change (mfderiv (𝓡 n) (𝓡 1) (fun p : TorusN n => p.coord i) ((chartAt (Eu n) p₀).symm z)).comp
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Eu n) p₀).symm z) =
    (mfderiv (𝓡 1) (𝓡 1) (chartAt (Eu 1) (p₀.coord i)).symm (projEu i z)).comp (projEu i)
  rw [← h1, hfun, h2, hmfd_proj]
  rfl

theorem mfderiv_coord_eq (p : TorusN n) (i : Fin n) (v : TangentSpace (𝓡 n) p) :
    (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) p v : Eu 1) = projEu i (v : Eu n) := by
  have h := chartD_coord p ((chartAt (Eu n) p).map_source (mem_chart_source (Eu n) p)) i
  have hsym : (chartAt (Eu n) p).symm (chartAt (Eu n) p p) = p :=
    (chartAt (Eu n) p).left_inv (mem_chart_source (Eu n) p)
  have hc1 : ∀ u : Eu n, (chartD (M := toClosedManifold n) p (chartAt (Eu n) p p) u : Eu n) = u := by
    intro u
    have hd : MDifferentiableAt (𝓡 n) (𝓡 n) (chartAt (Eu n) p).symm (chartAt (Eu n) p p) :=
      (contMDiffOn_chart_symm.contMDiffAt
        ((chartAt (Eu n) p).open_target.mem_nhds
          ((chartAt (Eu n) p).map_source (mem_chart_source (Eu n) p)))).mdifferentiableAt
        (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    have hwr : writtenInExtChartAt (𝓡 n) (𝓡 n) (chartAt (Eu n) p p) (chartAt (Eu n) p).symm =ᶠ[𝓝 (chartAt (Eu n) p p)] id := by
      filter_upwards [(chartAt (Eu n) p).open_target.mem_nhds
        ((chartAt (Eu n) p).map_source (mem_chart_source (Eu n) p))] with z hz
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id, hsym]
      exact (chartAt (Eu n) p).right_inv hz
    change (mfderiv (𝓡 n) (𝓡 n) (chartAt (Eu n) p).symm (chartAt (Eu n) p p) u : Eu n) = u
    rw [mfderiv, ite_eq_left hd]
    have hr : range (𝓡 n) = univ := Set.range_id
    rw [hr, fderivWithin_univ]
    have hwr' : writtenInExtChartAt (𝓡 n) (𝓡 n) (chartAt (Eu n) p p) (chartAt (Eu n) p).symm =ᶠ[𝓝 (extChartAt (𝓡 n) (chartAt (Eu n) p p) (chartAt (Eu n) p p))] id := by
      simpa using hwr
    rw [hwr'.fderiv_eq, fderiv_id]; rfl
  have hc2 : ∀ u : Eu 1, (chartD (M := circle1) (p.coord i) (projEu i (chartAt (Eu n) p p)) u : Eu 1) = u := by
    intro u
    have hpj : projEu i (chartAt (Eu n) p p) = chartAt (Eu 1) (p.coord i) (p.coord i) := by
      change ((finEuEquiv n).symm (finEuEquiv n (fun j => chartAt (Eu 1) (p.coord j) (p.coord j)))) i = _
      rw [(finEuEquiv n).symm_apply_apply]
    rw [hpj]
    have hsym2 : (chartAt (Eu 1) (p.coord i)).symm (chartAt (Eu 1) (p.coord i) (p.coord i)) = p.coord i :=
      (chartAt (Eu 1) (p.coord i)).left_inv (mem_chart_source (Eu 1) (p.coord i))
    have hd : MDifferentiableAt (𝓡 1) (𝓡 1) (chartAt (Eu 1) (p.coord i)).symm
        (chartAt (Eu 1) (p.coord i) (p.coord i)) :=
      (contMDiffOn_chart_symm.contMDiffAt
        ((chartAt (Eu 1) (p.coord i)).open_target.mem_nhds
          ((chartAt (Eu 1) (p.coord i)).map_source (mem_chart_source (Eu 1) (p.coord i))))).mdifferentiableAt
        (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    have hwr : writtenInExtChartAt (𝓡 1) (𝓡 1) (chartAt (Eu 1) (p.coord i) (p.coord i))
        (chartAt (Eu 1) (p.coord i)).symm =ᶠ[𝓝 (chartAt (Eu 1) (p.coord i) (p.coord i))] id := by
      filter_upwards [(chartAt (Eu 1) (p.coord i)).open_target.mem_nhds
        ((chartAt (Eu 1) (p.coord i)).map_source (mem_chart_source (Eu 1) (p.coord i)))] with z hz
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id, hsym2]
      exact (chartAt (Eu 1) (p.coord i)).right_inv hz
    change (mfderiv (𝓡 1) (𝓡 1) (chartAt (Eu 1) (p.coord i)).symm (chartAt (Eu 1) (p.coord i) (p.coord i)) u : Eu 1) = u
    rw [mfderiv, ite_eq_left hd]
    have hr : range (𝓡 1) = univ := Set.range_id
    rw [hr, fderivWithin_univ]
    have hwr' : writtenInExtChartAt (𝓡 1) (𝓡 1) (chartAt (Eu 1) (p.coord i) (p.coord i))
        (chartAt (Eu 1) (p.coord i)).symm =ᶠ[𝓝 (extChartAt (𝓡 1) (chartAt (Eu 1) (p.coord i) (p.coord i))
          (chartAt (Eu 1) (p.coord i) (p.coord i)))] id := by
      simpa using hwr
    rw [hwr'.fderiv_eq, fderiv_id]; rfl
  have h1 := congrArg (fun T : Eu n →L[ℝ] TangentSpace (𝓡 1) (((chartAt (Eu n) p).symm (chartAt (Eu n) p p)).coord i) => (T (v : Eu n) : Eu 1)) h
  have h1L : (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) ((chartAt (Eu n) p).symm (chartAt (Eu n) p p))
      (chartD (M := toClosedManifold n) p (chartAt (Eu n) p p) (v : Eu n)) : Eu 1) =
      (chartD (M := circle1) (p.coord i) (projEu i (chartAt (Eu n) p p)) (projEu i (v : Eu n)) : Eu 1) := h1
  rw [hc2 (projEu i (v : Eu n))] at h1L
  have haux : ∀ (q : TorusN n) (hq : q = p) (w : TangentSpace (𝓡 n) q),
      (w : Eu n) = (v : Eu n) →
      (mfderiv (𝓡 n) (𝓡 1) (fun r : TorusN n => r.coord i) q w : Eu 1) =
        (mfderiv (𝓡 n) (𝓡 1) (fun r : TorusN n => r.coord i) p v : Eu 1) := by
    rintro _ rfl w hw; have hw' : w = v := hw; rw [hw']
  rw [← haux _ hsym _ (hc1 (v : Eu n))]
  exact h1L

theorem mfderiv_coord_injective (p : TorusN n) {v : TangentSpace (𝓡 n) p}
    (hv : ∀ i : Fin n, mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) p v = 0) : v = 0 := by
  let v' : Eu n := v
  suffices h : v' = 0 from h
  ext i
  have h1 : (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) p v : Eu 1) = 0 := hv i
  rw [mfderiv_coord_eq] at h1
  exact congrArg (fun w : Eu 1 => w.ofLp 0) h1

/-- Underlying bilinear form for `gFlat n`. -/
noncomputable def gFlatForm (n : ℕ) (p : toClosedManifold n) : Bil n :=
  (16 : ℝ) • ∑ i : Fin n,
    let d : Eu n →L[ℝ] Eu 1 := mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) p
    let b : Bil 1 := gS1Round.1 (p.coord i)
    b.bilinearComp d d

theorem gFlatForm_apply (p : toClosedManifold n) (u v : Eu n) :
    gFlatForm n p u v =
      16 * ∑ i : Fin n,
        gS1Round.1 (p.coord i)
          (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) p u)
          (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) p v) := by
  unfold gFlatForm
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
  congr 1

/-- The exact flat product metric `gFlat n = 16 * ∑ i, coord_i^* gS1Round` on `TorusN n`. -/
noncomputable def gFlat (n : ℕ) : SymTensor n (toClosedManifold n) := by
  have hsm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, Bil n)) ∞
      (fun z : ℝ × toClosedManifold n => TotalSpace.mk' (Bil n)
        (E := fun p : toClosedManifold n => TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ)
        z.2 (gFlatForm n z.2)) := by
    refine (contMDiff_section_iff (M := toClosedManifold n) (fun _ => gFlatForm n)).2 ?_
    intro p₀
    let pullI : Fin n → Bil 1 →L[ℝ] Bil n := fun i =>
      LinearMap.toContinuousLinearMap
        { toFun := fun b => b.bilinearComp (projEu i) (projEu i)
          map_add' := fun a b => by ext; simp
          map_smul' := fun c b => by ext; simp }
    have hterm : ∀ i : Fin n, ContDiffOn ℝ ∞
        (fun z : ℝ × Eu n => pullI i (SymTensor.coord gS1Round (p₀.coord i) (projEu i z.2)))
        (univ ×ˢ (chartAt (Eu n) p₀).target) := fun i => by
      have hg_cd : ContDiffOn ℝ ∞ (SymTensor.coord gS1Round (p₀.coord i))
          (chartAt (Eu 1) (p₀.coord i)).target :=
        (isRep_symTensor (n := 1) (M := circle1)).smooth gS1Round (p₀.coord i)
      have hproj_cd : ContDiffOn ℝ ∞ (fun z : ℝ × Eu n => projEu i z.2)
          (univ ×ˢ (chartAt (Eu n) p₀).target) :=
        ((projEu i).contDiff.comp contDiff_snd).contDiffOn
      exact (pullI i).contDiff.comp_contDiffOn
        (hg_cd.comp hproj_cd fun z hz => mem_liftPiChart_target hz.2 i)
    have hsum_cd : ContDiffOn ℝ ∞
        (fun z : ℝ × Eu n => (16 : ℝ) • ∑ i : Fin n,
          pullI i (SymTensor.coord gS1Round (p₀.coord i) (projEu i z.2)))
        (univ ×ˢ (chartAt (Eu n) p₀).target) :=
      (ContDiffOn.sum fun i _ => hterm i).const_smul (16 : ℝ)
    refine hsum_cd.congr fun z hz => ?_
    ext u v
    simp only [pull, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      pullI, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.bilinearComp_apply, smul_eq_mul]
    rw [gFlatForm_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc := chartD_coord p₀ hz.2 i
    have hu : (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) ((chartAt (Eu n) p₀).symm z.2)
        (chartD (M := toClosedManifold n) p₀ z.2 u) : Eu 1) =
        (chartD (M := circle1) (p₀.coord i) (projEu i z.2) (projEu i u) : Eu 1) :=
      congrArg (fun T : Eu n →L[ℝ] Eu 1 => T u) hc
    have hv : (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) ((chartAt (Eu n) p₀).symm z.2)
        (chartD (M := toClosedManifold n) p₀ z.2 v) : Eu 1) =
        (chartD (M := circle1) (p₀.coord i) (projEu i z.2) (projEu i v) : Eu 1) :=
      congrArg (fun T : Eu n →L[ℝ] Eu 1 => T v) hc
    change gS1Round.1 (((chartAt (Eu n) p₀).symm z.2).coord i)
        (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) ((chartAt (Eu n) p₀).symm z.2)
          (chartD (M := toClosedManifold n) p₀ z.2 u))
        (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) ((chartAt (Eu n) p₀).symm z.2)
          (chartD (M := toClosedManifold n) p₀ z.2 v)) =
      gS1Round.1 ((chartAt (Eu 1) (p₀.coord i)).symm (projEu i z.2))
        (chartD (M := circle1) (p₀.coord i) (projEu i z.2) (projEu i u))
        (chartD (M := circle1) (p₀.coord i) (projEu i z.2) (projEu i v))
    have hpt : ((chartAt (Eu n) p₀).symm z.2).coord i = (chartAt (Eu 1) (p₀.coord i)).symm (projEu i z.2) := rfl
    have haux : ∀ (a b : TangentSpace (𝓡 1) ((chartAt (Eu 1) (p₀.coord i)).symm (projEu i z.2)))
        (a' b' : TangentSpace (𝓡 1) ((chartAt (Eu 1) (p₀.coord i)).symm (projEu i z.2))),
        (a : Eu 1) = (a' : Eu 1) → (b : Eu 1) = (b' : Eu 1) →
        gS1Round.1 _ a b = gS1Round.1 _ a' b' := fun a b a' b' ha hb => by
      have ha' : a = a' := ha; have hb' : b = b' := hb; rw [ha', hb']
    exact haux _ _ _ _ hu hv
  refine ⟨⟨gFlatForm n, hsm.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)⟩, ?_⟩
  intro p u v
  let u' : Eu n := u
  let v' : Eu n := v
  change gFlatForm n p u' v' = gFlatForm n p v' u'
  rw [gFlatForm_apply, gFlatForm_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => gS1Round.2 (p.coord i) _ _

theorem gFlat_apply (p : toClosedManifold n) (u v : TangentSpace (𝓡 n) p) :
    (gFlat n).1 p u v =
      16 * ∑ i : Fin n,
        gS1Round.1 (p.coord i)
          (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) p u)
          (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) p v) :=
  gFlatForm_apply p (u : Eu n) (v : Eu n)

theorem gFlat_mem_Met (n : ℕ) : gFlat n ∈ Met n (toClosedManifold n) := by
  intro p v hv
  rw [gFlat_apply]
  have hex : ∃ i : Fin n, mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) p v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (mfderiv_coord_injective p h)
  rcases hex with ⟨i₀, hi₀⟩
  have hsum_pos : 0 < ∑ i : Fin n,
      gS1Round.1 (p.coord i)
        (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) p v)
        (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) p v) :=
    Finset.sum_pos'
      (fun i _ => by
        by_cases h0 : mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) p v = 0
        · simp [h0]
        · exact (gS1Round_mem_Met _ _ h0).le)
      ⟨i₀, Finset.mem_univ i₀, gS1Round_mem_Met _ _ hi₀⟩
  linarith

/-! ### Part 3: Isometric torus chart `torusExp` and `torusLog` -/

/-- The flat exponential map `z ↦ (circleExp (z_i / 4))_{i : Fin n}` from `Eu n` to `TorusN n`. -/
noncomputable def torusExp (n : ℕ) (z : Eu n) : toClosedManifold n :=
  ⟨fun i => circleExp (z.ofLp i / 4)⟩

/-- The smooth local inverse `p ↦ (4 * arcsin((p.coord i)_1))_{i : Fin n}` on the right-half
product open set `torusOpen n`. -/
noncomputable def torusLog (n : ℕ) (p : toClosedManifold n) : Eu n :=
  WithLp.toLp 2 (fun i : Fin n => 4 * Real.arcsin ((p.coord i).1.ofLp 1))

/-- Open subset of `TorusN n` where every circle coordinate has strictly positive first component. -/
def torusOpen (n : ℕ) : Set (toClosedManifold n) :=
  {p : TorusN n | ∀ i : Fin n, 0 < (p.coord i).1.ofLp 0}

theorem isOpen_torusOpen (n : ℕ) : IsOpen (torusOpen n) := by
  have heq : torusOpen n = ⋂ i : Fin n, {p : TorusN n | 0 < (p.coord i).1.ofLp 0} := by
    ext p; simp [torusOpen]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => ?_
  have hc : Continuous (fun p : TorusN n => (p.coord i).1.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp ((continuous_apply i).comp toPiHomeo.continuous))
  exact isOpen_lt continuous_const hc

theorem torusExp_mem_torusOpen {z : Eu n} (hz : z ∈ Metric.ball (0 : Eu n) 6) :
    torusExp n z ∈ torusOpen n := by
  intro i
  change 0 < Real.cos (z.ofLp i / 4)
  have hnorm : ‖z‖ < 6 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hi : |z.ofLp i| ≤ ‖z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hlt : |z.ofLp i / 4| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  exact Real.cos_pos_of_mem_Ioo (abs_lt.mp hlt)

theorem torusLog_torusExp {z : Eu n} (hz : z ∈ Metric.ball (0 : Eu n) 6) :
    torusLog n (torusExp n z) = z := by
  ext i
  change 4 * Real.arcsin (Real.sin (z.ofLp i / 4)) = z.ofLp i
  have hnorm : ‖z‖ < 6 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hi : |z.ofLp i| ≤ ‖z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hmem : z.ofLp i / 4 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hlt : |z.ofLp i / 4| < Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
  rw [Real.arcsin_sin hmem.1 hmem.2]
  ring

theorem torusExp_torusLog {p : toClosedManifold n} (hp : p ∈ torusOpen n) :
    torusExp n (torusLog n p) = p := by
  cases p with
  | mk f =>
    change TorusN.mk (fun i => circleExp ((torusLog n ⟨f⟩).ofLp i / 4)) = TorusN.mk f
    congr 1; funext i
    apply Subtype.ext; ext j
    have hx_pos : 0 < (f i).1.ofLp 0 := hp i
    have hsq : ((f i).1.ofLp 0) ^ 2 + ((f i).1.ofLp 1) ^ 2 = 1 := by
      have h1 : ‖(f i).1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using (f i).2
      have h2 := congrArg (fun r : ℝ => r ^ 2) h1
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have hmul : (4 * Real.arcsin ((f i).1.ofLp 1)) / 4 = Real.arcsin ((f i).1.ofLp 1) := by ring
    fin_cases j
    · change Real.cos ((4 * Real.arcsin ((f i).1.ofLp 1)) / 4) = (f i).1.ofLp 0
      rw [hmul, Real.cos_arcsin]
      have h1 : 1 - ((f i).1.ofLp 1) ^ 2 = ((f i).1.ofLp 0) ^ 2 := by linarith
      rw [h1, Real.sqrt_sq hx_pos.le]
    · change Real.sin ((4 * Real.arcsin ((f i).1.ofLp 1)) / 4) = (f i).1.ofLp 1
      rw [hmul, Real.sin_arcsin]
      · nlinarith
      · nlinarith

theorem contMDiff_torusExp (n : ℕ) : ContMDiff (𝓡 n) (𝓡 n) ∞ (torusExp n) := by
  intro z₀
  rw [contMDiffAt_iff]
  have hcont : Continuous (torusExp n) :=
    toPiHomeo.symm.continuous.comp (continuous_pi fun i =>
      contMDiff_circleExp.continuous.comp (((EuclideanSpace.proj i).continuous).div_const 4))
  refine ⟨hcont.continuousAt, ?_⟩
  have hci : ∀ i : Fin n, ContMDiffAt 𝓘(ℝ) (𝓡 1) ∞
      (fun t : ℝ => circleExp (t / 4)) (z₀.ofLp i) := fun i =>
    contMDiff_circleExp.contMDiffAt.comp (z₀.ofLp i)
      ((contDiff_id.div_const 4).contMDiff.contMDiffAt)
  have hcd_i : ∀ i : Fin n, ContDiffAt ℝ ∞
      (fun t : ℝ => chartAt (Eu 1) (circleExp (z₀.ofLp i / 4)) (circleExp (t / 4))) (z₀.ofLp i) :=
    fun i => ((contMDiffAt_iff.mp (hci i)).2).contDiffAt (by simp)
  have hpi : ContDiffAt ℝ ∞
      (fun z : Eu n => fun i : Fin n =>
        chartAt (Eu 1) (circleExp (z₀.ofLp i / 4)) (circleExp (z.ofLp i / 4))) z₀ :=
    contDiffAt_pi.mpr fun i => by
      change ContDiffAt ℝ ∞ ((fun t : ℝ => chartAt (Eu 1) (circleExp (z₀.ofLp i / 4)) (circleExp (t / 4))) ∘
        fun z : Eu n => (EuclideanSpace.proj (𝕜 := ℝ) i) z) z₀
      exact (hcd_i i).comp z₀ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hfin := (finEuEquiv n).contDiff.contDiffAt.comp z₀ hpi
  exact hfin.contDiffWithinAt

theorem contMDiffOn_torusLog (n : ℕ) : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (torusLog n) (torusOpen n) := by
  intro p₀ hp₀
  have hsub : ∀ i : Fin n, ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞
      (fun p : TorusN n => 4 * Real.arcsin ((p.coord i).1.ofLp 1)) p₀ := fun i => by
    have hsin : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (fun p : TorusN n => (p.coord i).1.ofLp 1) p₀ :=
      (contMDiff_circle1Sin.comp (contMDiff_coord i)).contMDiffAt
    have hsq : ((p₀.coord i).1.ofLp 0) ^ 2 + ((p₀.coord i).1.ofLp 1) ^ 2 = 1 := by
      have h1 : ‖(p₀.coord i).1‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using (p₀.coord i).2
      have h2 := congrArg (fun r : ℝ => r ^ 2) h1
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have hne1 : (p₀.coord i).1.ofLp 1 ≠ 1 := by nlinarith [hp₀ i]
    have hnem1 : (p₀.coord i).1.ofLp 1 ≠ -1 := by nlinarith [hp₀ i]
    have harcsin : ContDiffAt ℝ ∞ (fun t : ℝ => 4 * Real.arcsin t) ((p₀.coord i).1.ofLp 1) :=
      contDiffAt_const.mul (Real.contDiffAt_arcsin hnem1 hne1)
    change ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ ((fun t : ℝ => 4 * Real.arcsin t) ∘
      fun p : TorusN n => (p.coord i).1.ofLp 1) p₀
    exact ContMDiffAt.comp (I := 𝓡 n) (I' := 𝓘(ℝ)) (I'' := 𝓘(ℝ)) p₀ harcsin.contMDiffAt hsin
  have hpi : ContMDiffAt (𝓡 n) (𝓘(ℝ, Fin n → ℝ)) ∞
      (fun p : TorusN n => fun i : Fin n => 4 * Real.arcsin ((p.coord i).1.ofLp 1)) p₀ :=
    contMDiffAt_pi_module_iff.mpr hsub
  have hfin : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (torusLog n) p₀ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff.contMDiff.contMDiffAt.comp p₀ hpi
  exact hfin.contMDiffWithinAt

theorem isOpen_torusExp_image {U : Set (Eu n)} (hU : IsOpen U) (hU6 : U ⊆ Metric.ball (0 : Eu n) 6) :
    IsOpen (torusExp n '' U) := by
  have heq : torusExp n '' U = torusOpen n ∩ torusLog n ⁻¹' U := by
    ext p; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨torusExp_mem_torusOpen (hU6 hz), by simpa [torusLog_torusExp (hU6 hz)] using hz⟩
    · rintro ⟨hp, hlog⟩
      exact ⟨torusLog n p, hlog, torusExp_torusLog hp⟩
  rw [heq]
  exact (contMDiffOn_torusLog n).continuousOn.isOpen_inter_preimage (isOpen_torusOpen n) hU

/-- Exact flat pullback identity: `torusExp n` is an exact local Riemannian isometry from
`(Eu n, inner)` into `(TorusN n, gFlat n)` at EVERY `z : Eu n`! -/
theorem gFlat_torusExp (z u v : Eu n) :
    (gFlat n).1 (torusExp n z)
      (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z u) (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z v) =
    inner ℝ u v := by
  rw [gFlat_apply]
  have hchain : ∀ (i : Fin n) (w : Eu n),
      (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) (torusExp n z)
        (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z w) : Eu 1) =
      (mfderiv 𝓘(ℝ) (𝓡 1) circleExp (z.ofLp i / 4) (w.ofLp i / 4) : Eu 1) := fun i w => by
    have h1 := mfderiv_comp z ((contMDiff_coord i).mdifferentiable (by simp) (torusExp n z))
      ((contMDiff_torusExp n).mdifferentiable (by simp) z)
    let L_i : Eu n →L[ℝ] ℝ := (1 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i
    have h2 : (fun q : TorusN n => q.coord i) ∘ torusExp n = circleExp ∘ L_i := by
      funext y; simp [L_i, torusExp, div_eq_inv_mul]
    have h3 := mfderiv_comp z (I := 𝓡 n) (I' := 𝓘(ℝ)) (I'' := 𝓡 1)
      (f := L_i) (g := circleExp)
      (contMDiff_circleExp.mdifferentiable (by simp) (L_i z))
      (L_i.contDiff.contMDiff.mdifferentiable (by norm_num : (∞ : WithTop ℕ∞) ≠ 0) z)
    have h4 : (mfderiv (𝓡 n) 𝓘(ℝ) L_i z w : ℝ) = w.ofLp i / 4 := by
      have hmfd : mfderiv (𝓡 n) 𝓘(ℝ) L_i z = L_i := L_i.hasFDerivAt.hasMFDerivAt.mfderiv
      rw [hmfd]
      change (1 / 4 : ℝ) * w.ofLp i = w.ofLp i / 4
      ring
    have h5_eq : (mfderiv (𝓡 n) (𝓡 1) (fun p : TorusN n => p.coord i) (torusExp n z)).comp
        (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z) =
        (mfderiv 𝓘(ℝ) (𝓡 1) circleExp (L_i z)).comp (mfderiv (𝓡 n) 𝓘(ℝ) L_i z) :=
      h1.symm.trans (by rw [h2]; exact h3)
    have h5 : (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) (torusExp n z)
        (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z w) : Eu 1) =
        (mfderiv 𝓘(ℝ) (𝓡 1) circleExp (L_i z) (mfderiv (𝓡 n) 𝓘(ℝ) L_i z w) : Eu 1) :=
      congrArg (fun T : Eu n →L[ℝ] TangentSpace (𝓡 1) (circleExp (L_i z)) => (T w : Eu 1)) h5_eq
    have hLz : L_i z = z.ofLp i / 4 := by simp [L_i, div_eq_inv_mul]
    rw [h5]
    have haux : ∀ (r : ℝ) (hr : r = z.ofLp i / 4) (a : ℝ), a = w.ofLp i / 4 →
        (mfderiv 𝓘(ℝ) (𝓡 1) circleExp r a : Eu 1) = (mfderiv 𝓘(ℝ) (𝓡 1) circleExp (z.ofLp i / 4) (w.ofLp i / 4) : Eu 1) := by
      rintro _ rfl _ rfl; rfl
    exact haux (L_i z) hLz _ h4
  have hsum_eq : ∑ i : Fin n,
      gS1Round.1 ((torusExp n z).coord i)
        (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) (torusExp n z) (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z u))
        (mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) (torusExp n z) (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z v)) =
      ∑ i : Fin n, (u.ofLp i / 4) * (v.ofLp i / 4) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change gS1Round.1 (circleExp (z.ofLp i / 4)) _ _ = _
    have hu : mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) (torusExp n z) (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z u) =
        mfderiv 𝓘(ℝ) (𝓡 1) circleExp (z.ofLp i / 4) (u.ofLp i / 4) := hchain i u
    have hv : mfderiv (𝓡 n) (𝓡 1) (fun q : TorusN n => q.coord i) (torusExp n z) (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z v) =
        mfderiv 𝓘(ℝ) (𝓡 1) circleExp (z.ofLp i / 4) (v.ofLp i / 4) := hchain i v
    rw [hu, hv]
    exact gS1Round_circleExp (z.ofLp i / 4) (u.ofLp i / 4) (v.ofLp i / 4)
  rw [hsum_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [star_trivial]; ring

private theorem torusLog_torusExp_box {z : Eu n} (hz : ∀ i : Fin n, |z.ofLp i| < 2 * Real.pi) :
    torusLog n (torusExp n z) = z := by
  ext i
  change 4 * Real.arcsin (Real.sin (z.ofLp i / 4)) = z.ofLp i
  have hlt : |z.ofLp i / 4| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hz i]
  rw [Real.arcsin_sin (abs_lt.mp hlt).1.le (abs_lt.mp hlt).2.le]
  ring

private theorem torusExp_mem_torusOpen_box {z : Eu n} (hz : ∀ i : Fin n, |z.ofLp i| < 2 * Real.pi) :
    torusExp n z ∈ torusOpen n := fun i => by
  change 0 < Real.cos (z.ofLp i / 4)
  have hlt : |z.ofLp i / 4| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hz i]
  exact Real.cos_pos_of_mem_Ioo (abs_lt.mp hlt)

theorem mfderiv_torusLog_comp_torusExp_box {z : Eu n} (hz : ∀ i : Fin n, |z.ofLp i| < 2 * Real.pi) (u : Eu n) :
    (mfderiv (𝓡 n) (𝓡 n) (torusLog n) (torusExp n z)
      (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z u) : Eu n) = u := by
  have hopen_box : IsOpen {w : Eu n | ∀ i : Fin n, |w.ofLp i| < 2 * Real.pi} := by
    have heq : {w : Eu n | ∀ i : Fin n, |w.ofLp i| < 2 * Real.pi} =
        ⋂ i : Fin n, {w : Eu n | |w.ofLp i| < 2 * Real.pi} := by ext w; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt ((EuclideanSpace.proj i).continuous.abs) continuous_const
  have hd1 : MDifferentiableAt (𝓡 n) (𝓡 n) (torusLog n) (torusExp n z) :=
    ((contMDiffOn_torusLog n).contMDiffAt
      ((isOpen_torusOpen n).mem_nhds (torusExp_mem_torusOpen_box hz))).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt (𝓡 n) (𝓡 n) (torusExp n) z :=
    (contMDiff_torusExp n).mdifferentiable (by simp) z
  have hc := mfderiv_comp z hd1 hd2
  have hfe : mfderiv (𝓡 n) (𝓡 n) (torusLog n ∘ torusExp n) z = fderiv ℝ (torusLog n ∘ torusExp n) z :=
    mfderiv_eu (hd1.comp z hd2).differentiableAt
  have hev : (torusLog n ∘ torusExp n) =ᶠ[𝓝 z] id := by
    filter_upwards [hopen_box.mem_nhds hz] with w hw
    exact torusLog_torusExp_box hw
  have hcomp_id : (mfderiv (𝓡 n) (𝓡 n) (torusLog n) (torusExp n z)).comp
      (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z) = ContinuousLinearMap.id ℝ (Eu n) := by
    rw [← hc, hfe, hev.fderiv_eq, fderiv_id]
  exact congrArg (fun T : Eu n →L[ℝ] Eu n => T u) hcomp_id

theorem mfderiv_torusLog_comp_torusExp {z : Eu n} (hz : z ∈ Metric.ball (0 : Eu n) 6) (u : Eu n) :
    (mfderiv (𝓡 n) (𝓡 n) (torusLog n) (torusExp n z)
      (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z u) : Eu n) = u := by
  refine mfderiv_torusLog_comp_torusExp_box (fun i => ?_) u
  have hnorm : ‖z‖ < 6 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hi : |z.ofLp i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  linarith [Real.pi_gt_three]

theorem mfderiv_torusExp_comp_torusLog {p : toClosedManifold n} (hp : p ∈ torusOpen n)
    (u : TangentSpace (𝓡 n) p) :
    (mfderiv (𝓡 n) (𝓡 n) (torusExp n) (torusLog n p)
      (mfderiv (𝓡 n) (𝓡 n) (torusLog n) p u) : Eu n) = (u : Eu n) := by
  -- Use finite-dimensional `LinearMap.mul_eq_one_comm` on `d(torusLog n)_p ∘ d(torusExp n)_{torusLog n p} = id`!
  let z : Eu n := torusLog n p
  have hz_box : ∀ i : Fin n, |z.ofLp i| < 2 * Real.pi := fun i => by
    change |4 * Real.arcsin ((p.coord i).1.ofLp 1)| < 2 * Real.pi
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hsq : ((p.coord i).1.ofLp 0) ^ 2 + ((p.coord i).1.ofLp 1) ^ 2 = 1 := by
      have h1 : ‖(p.coord i).1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using (p.coord i).2
      have h2 := congrArg (fun r : ℝ => r ^ 2) h1
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have hy_lt : |(p.coord i).1.ofLp 1| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith [hp i]
    have harcsin_lt : |Real.arcsin ((p.coord i).1.ofLp 1)| < Real.pi / 2 := by
      rw [abs_lt]
      exact ⟨(Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hy_lt).1),
             (Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hy_lt).2)⟩
    linarith
  let A : Eu n →ₗ[ℝ] Eu n := (mfderiv (𝓡 n) (𝓡 n) (torusLog n) p).toLinearMap
  let B : Eu n →ₗ[ℝ] Eu n := (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z).toLinearMap
  have hAB : ∀ w : Eu n, A (B w) = w := fun w => by
    have h1 := mfderiv_torusLog_comp_torusExp_box hz_box w
    have haux : ∀ (q : toClosedManifold n) (hq : q = p) (v : TangentSpace (𝓡 n) q) (v' : TangentSpace (𝓡 n) p),
        (v : Eu n) = (v' : Eu n) →
        (mfderiv (𝓡 n) (𝓡 n) (torusLog n) q v : Eu n) = (mfderiv (𝓡 n) (𝓡 n) (torusLog n) p v' : Eu n) := by
      rintro _ rfl v v' hv; have hv' : v = v' := hv; rw [hv']
    change (mfderiv (𝓡 n) (𝓡 n) (torusLog n) p (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z w) : Eu n) = w
    rw [← haux (torusExp n z) (torusExp_torusLog hp) (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z w)
      (mfderiv (𝓡 n) (𝓡 n) (torusExp n) z w) rfl]
    exact h1
  have hB_inj : Function.Injective B := fun a b hab => by
    have := congrArg A hab; rwa [hAB a, hAB b] at this
  have hB_surj : Function.Surjective B := LinearMap.surjective_of_injective hB_inj
  obtain ⟨w, hw⟩ := hB_surj (u : Eu n)
  change B (A (u : Eu n)) = (u : Eu n)
  rw [← hw, hAB w]

/-- Pullback of `inner ℝ` by `torusLog n` equals `gFlat n` on `torusOpen n`! -/
theorem inner_mfderiv_torusLog {p : toClosedManifold n} (hp : p ∈ torusOpen n)
    (u v : TangentSpace (𝓡 n) p) :
    inner ℝ (mfderiv (𝓡 n) (𝓡 n) (torusLog n) p u) (mfderiv (𝓡 n) (𝓡 n) (torusLog n) p v) =
    (gFlat n).1 p u v := by
  have h := gFlat_torusExp (torusLog n p)
    (mfderiv (𝓡 n) (𝓡 n) (torusLog n) p u) (mfderiv (𝓡 n) (𝓡 n) (torusLog n) p v)
  have hsym : ∀ (q : toClosedManifold n) (hq : q = p)
      (a b : TangentSpace (𝓡 n) q),
      (a : Eu n) = (u : Eu n) → (b : Eu n) = (v : Eu n) →
      (gFlat n).1 q a b = (gFlat n).1 p u v := by
    rintro _ rfl a b ha hb
    have ha' : a = u := ha
    have hb' : b = v := hb
    rw [ha', hb']
  have h1 := hsym (torusExp n (torusLog n p)) (torusExp_torusLog hp)
    (mfderiv (𝓡 n) (𝓡 n) (torusExp n) (torusLog n p) (mfderiv (𝓡 n) (𝓡 n) (torusLog n) p u))
    (mfderiv (𝓡 n) (𝓡 n) (torusExp n) (torusLog n p) (mfderiv (𝓡 n) (𝓡 n) (torusLog n) p v))
    (mfderiv_torusExp_comp_torusLog hp u) (mfderiv_torusExp_comp_torusLog hp v)
  exact h.symm.trans h1

end TorusN

/-- Trace of orthogonal projection onto a subspace `S ≤ Eu N` equals `Module.finrank ℝ S`. -/
private theorem sum_inner_starProjection_eq_finrank {N : ℕ} (S : Submodule ℝ (Eu N)) :
    (∑ i : Fin N, inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (S.starProjection (EuclideanSpace.single i (1 : ℝ)))) = (Module.finrank ℝ S : ℝ) := by
  let bS := stdOrthonormalBasis ℝ S
  -- First show `S.starProjection v = ∑ k, inner (bS k) v • (bS k)`!
  have hproj_eq : ∀ v : Eu N,
      S.starProjection v = ∑ k : Fin (Module.finrank ℝ S), inner ℝ (bS k : Eu N) v • (bS k : Eu N) := by
    intro v
    have hmem : ∑ k : Fin (Module.finrank ℝ S), inner ℝ (bS k : Eu N) v • (bS k : Eu N) ∈ S :=
      Submodule.sum_mem S fun k _ => Submodule.smul_mem S _ (bS k).2
    have horth : v - ∑ k : Fin (Module.finrank ℝ S), inner ℝ (bS k : Eu N) v • (bS k : Eu N) ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hw_eq : (⟨w, hw⟩ : S) = ∑ j, inner ℝ (bS j : Eu N) w • bS j := by
        simpa [OrthonormalBasis.repr_apply_apply] using (bS.sum_repr ⟨w, hw⟩).symm
      have hw_val : w = ∑ j, inner ℝ (bS j : Eu N) w • (bS j : Eu N) := by
        simpa using congrArg Subtype.val hw_eq
      rw [hw_val, inner_sub_right, sum_inner, sum_inner]
      refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ => ?_)
      rw [inner_smul_left, inner_smul_left, inner_sum]
      simp only [conj_trivial, inner_smul_right]
      have horth_j : ∀ k : Fin (Module.finrank ℝ S),
          inner ℝ (bS j : Eu N) (bS k : Eu N) = if j = k then 1 else 0 := fun k =>
        orthonormal_iff_ite.mp bS.orthonormal j k
      simp_rw [horth_j]
      simp [Finset.sum_ite_eq]
    exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth
  simp_rw [hproj_eq, inner_sum, inner_smul_right]
  rw [Finset.sum_comm]
  have hterm : ∀ k : Fin (Module.finrank ℝ S),
      ∑ i : Fin N, inner ℝ (bS k : Eu N) (EuclideanSpace.single i (1 : ℝ)) *
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (bS k : Eu N) = 1 := fun k => by
    have hsq : ∑ i : Fin N, inner ℝ (bS k : Eu N) (EuclideanSpace.single i (1 : ℝ)) *
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (bS k : Eu N) = ‖(bS k : Eu N)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left]
      simp [Real.norm_eq_abs, sq_abs, sq]
    have hnorm1 : ‖(bS k : Eu N)‖ ^ 2 = 1 := by
      have h1 := orthonormal_iff_ite.mp bS.orthonormal k k
      simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h1
      exact h1
    rw [hsq, hnorm1]
  simp_rw [hterm]; simp

/-- `{P : Plane k M' | Module.finrank ℝ P.dir = m}` is closed on any closed smooth `k`-manifold `M'`. -/
theorem isClosed_finrank_eq {k : ℕ} (M' : ClosedManifold k) (m : ℕ) :
    IsClosed {P : Plane k M' | Module.finrank ℝ P.dir = m} := by
  let A_M := canonicalAmbient M'
  let tr : Plane k M' → ℝ := fun Q =>
    ∑ i : Fin A_M.N, inner ℝ (EuclideanSpace.single i (1 : ℝ))
      ((A_M.e.image Q).starProjection (EuclideanSpace.single i (1 : ℝ)))
  have htr_cont : Continuous tr :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.inner (((ContinuousLinearMap.apply ℝ (Eu A_M.N)
        (EuclideanSpace.single i (1 : ℝ))).continuous).comp
        (continuous_snd.comp (continuous_planeEmbed A_M)))
  have htr_eq : ∀ Q : Plane k M', tr Q = (Module.finrank ℝ Q.dir : ℝ) := fun Q => by
    change ∑ i : Fin A_M.N, inner ℝ (EuclideanSpace.single i (1 : ℝ))
      ((A_M.e.image Q).starProjection (EuclideanSpace.single i (1 : ℝ))) = _
    rw [sum_inner_starProjection_eq_finrank (A_M.e.image Q)]
    congr 1
    have h1 : A_M.e.image Q =
        LinearMap.range ((mfderiv (𝓡 k) (𝓡 A_M.N) A_M.e.1 Q.pt).toLinearMap.domRestrict Q.dir) := by
      ext w
      simp only [EuclideanEmbedding.image, Submodule.mem_map, LinearMap.mem_range,
        LinearMap.domRestrict_apply]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩, fun ⟨⟨a, ha⟩, h⟩ => ⟨a, ha, h⟩⟩
    rw [h1]
    exact LinearMap.finrank_range_of_inj
      (f := (mfderiv (𝓡 k) (𝓡 A_M.N) A_M.e.1 Q.pt).toLinearMap.domRestrict Q.dir)
      (fun a b hab => Subtype.ext (A_M.e.2.2.2 Q.pt (by simpa using hab)))
  have heq : {Q : Plane k M' | Module.finrank ℝ Q.dir = m} = tr ⁻¹' {(m : ℝ)} := by
    ext Q; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, htr_eq Q, Nat.cast_inj]
  rw [heq]
  exact isClosed_singleton.preimage htr_cont

theorem isOpen_finrank_eq {k : ℕ} (M' : ClosedManifold k) (m : ℕ) :
    IsOpen {P : Plane k M' | Module.finrank ℝ P.dir = m} := by
  have hcompl : {P : Plane k M' | Module.finrank ℝ P.dir = m}ᶜ =
      ⋃ d ∈ (Finset.range (k + 1)).erase m, {P : Plane k M' | Module.finrank ℝ P.dir = d} := by
    ext P; simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_erase, Finset.mem_range]
    constructor
    · intro hne
      have hle : Module.finrank ℝ P.dir ≤ k := by
        have h1 : Module.finrank ℝ P.dir ≤ Module.finrank ℝ (TangentSpace (𝓡 k) P.pt) :=
          Submodule.finrank_le P.dir
        have h2 : Module.finrank ℝ (TangentSpace (𝓡 k) P.pt) = k := by
          change Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k
          simp
        omega
      exact ⟨Module.finrank ℝ P.dir, ⟨hne, Nat.lt_succ_of_le hle⟩, rfl⟩
    · rintro ⟨d, ⟨hdm, _⟩, hd⟩; exact hd ▸ hdm
  rw [← isClosed_compl_iff, hcompl]
  exact isClosed_biUnion_finset fun d _ => isClosed_finrank_eq M' d

theorem measurableSet_finrank_ne_tb {k : ℕ} (M' : ClosedManifold k) (m : ℕ) :
    MeasurableSet {P : Plane k M' | Module.finrank ℝ P.dir ≠ m} :=
  (isClosed_finrank_eq M' m).isOpen_compl.measurableSet

/-! ### Part 4: Global orthonormal chart at `x ∈ M` with bi-Lipschitz distance comparison -/

set_option maxHeartbeats 800000 in
/-- At any point `x` of a closed connected Riemannian manifold `(M, g)`, there exists a smooth
open embedding `ψ : Eu n → M` with `ψ 0 = x`, `g_x(dψ_0 u, dψ_0 v) = inner ℝ u v`, everywhere
injective `mfderiv`, and bi-Lipschitz geodesic distance comparison
`(4/5) ‖w‖ ≤ (riemDist g x (ψ w)).toReal ≤ (6/5) ‖w‖` for all `‖w‖ < δ_ψ`. -/
theorem exists_orthonormal_global_chart {n : ℕ} {M : ClosedManifold n} [ConnectedSpace M]
    (g : SymTensor n M) (hg : g ∈ Met n M) (x : M) :
    ∃ (ψ : Eu n → M) (δ_ψ : ℝ),
      0 < δ_ψ ∧
      ContMDiff (𝓡 n) (𝓡 n) ∞ ψ ∧
      Topology.IsOpenEmbedding ψ ∧
      (∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w)) ∧
      ψ 0 = x ∧
      (∀ u v : Eu n,
        g.1 (ψ 0) (mfderiv (𝓡 n) (𝓡 n) ψ 0 u) (mfderiv (𝓡 n) (𝓡 n) ψ 0 v) = inner ℝ u v) ∧
      (∀ w : Eu n, ‖w‖ < δ_ψ →
        (4 / 5 : ℝ) * ‖w‖ ≤ (riemDist g x (ψ w)).toReal ∧
        (riemDist g x (ψ w)).toReal ≤ (6 / 5 : ℝ) * ‖w‖) := by
  classical
  -- Step 1: Orthonormalize `g.1 x` via spectral decomposition of its Gram matrix `Gmat`!
  let B : Bil n := g.1 x
  let Gmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hGsym : Gmat.IsHermitian := by
    ext i j
    simp only [Gmat, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, B]
    exact g.2 x _ _
  have hB_eq_mulVec : ∀ a b : Eu n, B a b = star a.ofLp ⬝ᵥ Gmat.mulVec b.ofLp := fun a b => by
    have ha : a = ∑ i : Fin n, a.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    have hb : b = ∑ i : Fin n, b.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [ha, hb]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
      star_trivial, Gmat, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hGpos : Gmat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hGsym, fun v hv => ?_⟩
    let w : Eu n := WithLp.toLp 2 v
    have hw : w ≠ 0 := fun h0 => hv (funext fun i => congrArg (fun z : Eu n => z.ofLp i) h0)
    have hval : star v ⬝ᵥ Gmat.mulVec v = B w w := (hB_eq_mulVec w w).symm
    rw [hval]
    exact hg x w hw
  -- Spectral theorem for symmetric positive definite `Gmat`!
  let eb := hGsym.eigenvectorBasis
  let ev := hGsym.eigenvalues
  have hev_pos : ∀ i : Fin n, 0 < ev i := hGpos.eigenvalues_pos
  let L_orth : Eu n →L[ℝ] Eu n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u => ∑ i : Fin n, (u.ofLp i / Real.sqrt (ev i)) • (eb i : Eu n)
        map_add' := fun u v => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          change ((u.ofLp i + v.ofLp i) / Real.sqrt (ev i)) • _ = _
          rw [add_div, add_smul]
        map_smul' := fun c u => by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change ((c * u.ofLp i) / Real.sqrt (ev i)) • _ = _
          rw [mul_div_assoc, mul_smul]; rfl }
  have hL_orth_inner : ∀ u v : Eu n, B (L_orth u) (L_orth v) = inner ℝ u v := by
    intro u v
    have heb_B : ∀ i j : Fin n, B (eb i) (eb j) = if i = j then ev i else 0 := fun i j => by
      rw [hB_eq_mulVec]
      have heig : Gmat.mulVec (eb j).ofLp = ev j • (eb j).ofLp :=
        hGsym.mulVec_eigenvectorBasis j
      rw [heig, dotProduct_smul, smul_eq_mul]
      have hdot : star (eb i).ofLp ⬝ᵥ (eb j).ofLp = inner ℝ (eb i) (eb j) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hdot, orthonormal_iff_ite.mp eb.orthonormal i j]
      split_ifs with hij
      · subst hij; ring
      · ring
    simp only [L_orth, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    simp_rw [heb_B]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner_j : (∑ j : Fin n, u.ofLp j / Real.sqrt (ev j) * (if j = i then ev j else 0)) =
        u.ofLp i / Real.sqrt (ev i) * ev i := by
      simp [mul_ite]
    rw [hinner_j]
    have hsq : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt (hev_pos i).le
    have hne : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
    simp only [star_trivial]
    field_simp [hne]
    rw [Real.sq_sqrt (hev_pos i).le]; ring
  have hL_inj : Function.Injective L_orth := by
    intro u v huv
    have h0 : inner ℝ (u - v) (u - v) = 0 := by
      rw [← hL_orth_inner, map_sub, huv, sub_self, map_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hL_surj : Function.Surjective L_orth :=
    LinearMap.surjective_of_injective (f := L_orth.toLinearMap) hL_inj
  let L_equiv : Eu n ≃L[ℝ] Eu n :=
    (LinearEquiv.ofBijective L_orth.toLinearMap ⟨hL_inj, hL_surj⟩).toContinuousLinearEquiv
  -- Step 2: Choose `r_c > 0` so `Metric.ball (chartAt x x) (r_c * ‖L_orth‖ + 1)`? Even simpler:
  -- choose `r_c > 0` so `L_orth '' Metric.ball 0 r_c ⊆ {w | chartAt x x + w ∈ (chartAt x).target}`!
  let c := chartAt (Eu n) x
  let y₀ : Eu n := c x
  have hy₀_mem : y₀ ∈ c.target := c.map_source (mem_chart_source (Eu n) x)
  obtain ⟨r_tgt, hr_tgt, hr_ball⟩ := Metric.isOpen_iff.mp c.open_target y₀ hy₀_mem
  let r_c : ℝ := r_tgt / (‖L_orth‖ + 1)
  have hr_c : 0 < r_c := div_pos hr_tgt (by positivity)
  -- Radial squash `σ(z) = z / √(1 + ‖z‖² / r_c²)` maps `Eu n` smoothly diffeomorphically onto `Metric.ball 0 r_c`
  -- with `σ(0) = 0` and `fderiv ℝ σ 0 = id`!
  let sqDen : Eu n → ℝ := fun z => Real.sqrt (1 + ‖z‖ ^ 2 / r_c ^ 2)
  have hsqDen_pos : ∀ z : Eu n, 0 < sqDen z := fun z => Real.sqrt_pos.mpr (by positivity)
  have hsqDen_ge : ∀ z : Eu n, 1 ≤ sqDen z := fun z => by
    rw [Real.le_sqrt zero_le_one (by positivity)]; norm_num; positivity
  let σ : Eu n → Eu n := fun z => (sqDen z)⁻¹ • z
  have hσ_cd : ContDiff ℝ ∞ σ := by
    have hnorm2 : ContDiff ℝ ∞ (fun z : Eu n => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
    have hden_cd : ContDiff ℝ ∞ sqDen :=
      (contDiff_const.add (hnorm2.div_const (r_c ^ 2))).sqrt fun z => by positivity
    exact (hden_cd.inv fun z => (hsqDen_pos z).ne').smul contDiff_id
  have hσ_0 : σ 0 = 0 := by simp [σ]
  have hσ_mem : ∀ z : Eu n, ‖σ z‖ < r_c := fun z => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsqDen_pos z)), inv_mul_lt_iff₀ (hsqDen_pos z)]
    have h1 : ‖z‖ ^ 2 < r_c ^ 2 * (1 + ‖z‖ ^ 2 / r_c ^ 2) := by
      have : r_c ^ 2 * (1 + ‖z‖ ^ 2 / r_c ^ 2) = r_c ^ 2 + ‖z‖ ^ 2 := by
        field_simp [hr_c.ne']
      nlinarith [sq_pos_of_pos hr_c]
    have h2 : Real.sqrt (‖z‖ ^ 2) < Real.sqrt (r_c ^ 2 * (1 + ‖z‖ ^ 2 / r_c ^ 2)) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rw [Real.sqrt_sq (norm_nonneg z), Real.sqrt_mul (sq_nonneg r_c), Real.sqrt_sq hr_c.le] at h2
    linarith
  have hσ_fderiv0 : HasFDerivAt σ (ContinuousLinearMap.id ℝ (Eu n)) 0 := by
    have hden_d : DifferentiableAt ℝ sqDen 0 :=
      (((contDiff_const.add ((contDiff_norm_sq ℝ).div_const (r_c ^ 2))).sqrt
        fun z => by positivity).differentiable (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)) 0
    have hinv_d : DifferentiableAt ℝ (fun z => (sqDen z)⁻¹) 0 :=
      hden_d.inv (hsqDen_pos 0).ne'
    have hsmul := hinv_d.hasFDerivAt.smul (hasFDerivAt_id (0 : Eu n))
    have hsq0 : sqDen 0 = 1 := by simp [sqDen]
    have hfn : ((fun z => (sqDen z)⁻¹) • id) = σ := funext fun z => rfl
    rw [hfn] at hsmul
    simpa [hsq0] using hsmul
  -- Explicit inverse `σInv(w) = w / √(1 - ‖w‖² / r_c²)` on `Metric.ball 0 r_c`!
  let σInv : Eu n → Eu n := fun w => (Real.sqrt (1 - ‖w‖ ^ 2 / r_c ^ 2))⁻¹ • w
  have hσInv_cd : ContDiffOn ℝ ∞ σInv (Metric.ball 0 r_c) := by
    have hpos : ∀ w ∈ Metric.ball (0 : Eu n) r_c, 0 < 1 - ‖w‖ ^ 2 / r_c ^ 2 := fun w hw => by
      have h1 : ‖w‖ < r_c := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have h2 : ‖w‖ ^ 2 / r_c ^ 2 < 1 := by
        rw [div_lt_one (sq_pos_of_pos hr_c)]; nlinarith [norm_nonneg w]
      linarith
    have hden : ContDiffOn ℝ ∞ (fun w : Eu n => Real.sqrt (1 - ‖w‖ ^ 2 / r_c ^ 2)) (Metric.ball 0 r_c) :=
      ((contDiff_const.sub ((contDiff_norm_sq ℝ).div_const (r_c ^ 2))).contDiffOn).sqrt
        fun w hw => (hpos w hw).ne'
    exact (hden.inv fun w hw => (Real.sqrt_pos.mpr (hpos w hw)).ne').smul contDiffOn_id
  have hσInv_σ : ∀ z : Eu n, σInv (σ z) = z := fun z => by
    have h1 : 1 - ‖σ z‖ ^ 2 / r_c ^ 2 = (1 + ‖z‖ ^ 2 / r_c ^ 2)⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsqDen_pos z)), mul_pow,
        inv_pow, Real.sq_sqrt (by positivity)]
      have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 / r_c ^ 2 := by positivity
      have hpos2 : (0 : ℝ) < r_c ^ 2 + ‖z‖ ^ 2 := by positivity
      field_simp [hr_c.ne', hpos.ne', hpos2.ne']
      ring
    simp only [σInv, σ, h1, Real.sqrt_inv, inv_inv, smul_smul]
    rw [mul_inv_cancel₀ (hsqDen_pos z).ne', one_smul]
  have hσ_σInv : ∀ w ∈ Metric.ball (0 : Eu n) r_c, σ (σInv w) = w := fun w hw => by
    have hwn : ‖w‖ < r_c := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hpos : 0 < 1 - ‖w‖ ^ 2 / r_c ^ 2 := by
      have : ‖w‖ ^ 2 / r_c ^ 2 < 1 := by
        rw [div_lt_one (sq_pos_of_pos hr_c)]; nlinarith [norm_nonneg w]
      linarith
    have h1 : 1 + ‖σInv w‖ ^ 2 / r_c ^ 2 = (1 - ‖w‖ ^ 2 / r_c ^ 2)⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)), mul_pow,
        inv_pow, Real.sq_sqrt hpos.le]
      have hpos2 : 0 < r_c ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      field_simp [hr_c.ne', hpos.ne', hpos2.ne']
      ring
    simp only [σ, σInv, sqDen, h1, Real.sqrt_inv, inv_inv, smul_smul]
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_smul]
  -- Define `ψ(z) := c.symm (y₀ + L_orth (σ z))`!
  let ψ_euc : Eu n → Eu n := fun z => y₀ + L_orth (σ z)
  have hψ_euc_mem : ∀ z : Eu n, ψ_euc z ∈ c.target := fun z => by
    apply hr_ball
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [ψ_euc, add_sub_cancel_left]
    calc ‖L_orth (σ z)‖ ≤ ‖L_orth‖ * ‖σ z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖L_orth‖ + 1) * ‖σ z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖L_orth‖ + 1) * r_c := mul_lt_mul_of_pos_left (hσ_mem z) (by positivity)
      _ = r_tgt := by dsimp only [r_c]; field_simp [show ‖L_orth‖ + 1 ≠ 0 by positivity]
  let ψ : Eu n → M := fun z => c.symm (ψ_euc z)
  have hψ_sm : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ := by
    have h1 : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ_euc :=
      (contDiff_const.add (L_orth.contDiff.comp hσ_cd)).contMDiff
    exact contMDiffOn_chart_symm.comp_contMDiff h1 hψ_euc_mem
  have hψ_0 : ψ 0 = x := by
    simp only [ψ, ψ_euc, hσ_0, map_zero, add_zero, y₀]
    exact c.left_inv (mem_chart_source (Eu n) x)
  have hψ_open_emb : Topology.IsOpenEmbedding ψ := by
    have hσ_emb : Topology.IsOpenEmbedding σ := by
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hσ_cd.continuous
        (fun a b hab => by simpa [hσInv_σ] using congrArg σInv hab) ?_
      intro U hU
      have him : σ '' U = Metric.ball 0 r_c ∩ σInv ⁻¹' U := by
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hσ_mem z, by rwa [mem_preimage, hσInv_σ]⟩
        · rintro ⟨hw, hpre⟩
          exact ⟨σInv w, hpre, hσ_σInv w hw⟩
      rw [him]
      exact hσInv_cd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hU
    have hL_homeo : Topology.IsOpenEmbedding (fun w : Eu n => y₀ + L_orth w) :=
      (Homeomorph.addLeft y₀).isOpenEmbedding.comp L_equiv.toHomeomorph.isOpenEmbedding
    have hcomp_emb : Topology.IsOpenEmbedding ψ_euc := hL_homeo.comp hσ_emb
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hψ_sm.continuous
      (fun a b hab => hcomp_emb.injective (c.symm.injOn (hψ_euc_mem a) (hψ_euc_mem b) hab)) ?_
    intro U hU
    have hU_im : IsOpen (ψ_euc '' U) := hcomp_emb.isOpenMap U hU
    have heq : ψ '' U = c.source ∩ c ⁻¹' (ψ_euc '' U) := by
      ext p; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨c.map_target (hψ_euc_mem z), by
          rw [mem_preimage, c.right_inv (hψ_euc_mem z)]; exact ⟨z, hz, rfl⟩⟩
      · rintro ⟨hp, hcp⟩
        rcases hcp with ⟨z, hz, hcz⟩
        exact ⟨z, hz, by dsimp only [ψ]; rw [hcz, c.left_inv hp]⟩
    rw [heq]
    exact c.continuousOn_toFun.isOpen_inter_preimage c.open_source hU_im
  have hψ_inj_deriv : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w) := fun w => by
    let ψInv : M → Eu n := fun p => σInv (L_equiv.symm (c p - y₀))
    have hψInv_md : MDifferentiableAt (𝓡 n) (𝓡 n) ψInv (ψ w) := by
      have hp_src : ψ w ∈ c.source := c.map_target (hψ_euc_mem w)
      have hc_md : MDifferentiableAt (𝓡 n) (𝓡 n) c (ψ w) :=
        (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hp_src)).mdifferentiableAt
          (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
      have hlin_md : MDifferentiableAt (𝓡 n) (𝓡 n) (fun y : Eu n => L_equiv.symm (y - y₀)) (c (ψ w)) :=
        (L_equiv.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.mdifferentiable
          (by norm_num : (∞ : WithTop ℕ∞) ≠ 0) _
      have hval : L_equiv.symm (c (ψ w) - y₀) = σ w := by
        simp only [ψ, c.right_inv (hψ_euc_mem w), ψ_euc, add_sub_cancel_left]
        exact L_equiv.symm_apply_apply (σ w)
      have hσInv_md : MDifferentiableAt (𝓡 n) (𝓡 n) σInv (L_equiv.symm (c (ψ w) - y₀)) := by
        rw [hval]
        exact (hσInv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
          (by simpa [Metric.mem_ball, dist_zero_right] using hσ_mem w))).contMDiffAt.mdifferentiableAt
          (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
      change MDifferentiableAt (𝓡 n) (𝓡 n) (σInv ∘ (fun y : Eu n => L_equiv.symm (y - y₀)) ∘ c) (ψ w)
      exact hσInv_md.comp (ψ w) (hlin_md.comp (ψ w) hc_md)
    have hcomp := mfderiv_comp w hψInv_md (hψ_sm.mdifferentiable (by simp) w)
    have heq : ψInv ∘ ψ = id := by
      funext z
      simp only [Function.comp_apply, ψInv, ψ, c.right_inv (hψ_euc_mem z), ψ_euc,
        add_sub_cancel_left, id_eq]
      change σInv (L_equiv.symm (L_equiv (σ z))) = z
      rw [L_equiv.symm_apply_apply, hσInv_σ]
    rw [heq, mfderiv_id] at hcomp
    intro a b hab
    have h1 : mfderiv (𝓡 n) (𝓡 n) ψInv (ψ w) (mfderiv (𝓡 n) (𝓡 n) ψ w a) = a :=
      (congrArg (fun T : Eu n →L[ℝ] Eu n => T a) hcomp).symm
    have h2 : mfderiv (𝓡 n) (𝓡 n) ψInv (ψ w) (mfderiv (𝓡 n) (𝓡 n) ψ w b) = b :=
      (congrArg (fun T : Eu n →L[ℝ] Eu n => T b) hcomp).symm
    rw [← h1, ← h2, hab]
  -- Compute `mfderiv (𝓡 n) (𝓡 n) ψ 0 = L_orth` (using `ψ 0 = x` and `c.symm` at `y₀ = c x`)!
  have hψ_orth : ∀ u v : Eu n,
      g.1 (ψ 0) (mfderiv (𝓡 n) (𝓡 n) ψ 0 u) (mfderiv (𝓡 n) (𝓡 n) ψ 0 v) = inner ℝ u v := by
    have hfe : HasFDerivAt ψ_euc L_orth 0 := by
      have h1 := (L_orth.hasFDerivAt.comp 0 hσ_fderiv0).const_add y₀
      have hcomp_id : L_orth.comp (ContinuousLinearMap.id ℝ (Eu n)) = L_orth := ContinuousLinearMap.comp_id L_orth
      rw [hcomp_id] at h1
      exact h1
    have hmfd_euc : mfderiv (𝓡 n) (𝓡 n) ψ_euc 0 = L_orth := by
      rw [mfderiv_eu hfe.differentiableAt, hfe.fderiv]
    have hd_csym : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm y₀ :=
      (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hy₀_mem)).mdifferentiableAt
        (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    have hcsym_id : ∀ w : Eu n, (mfderiv (𝓡 n) (𝓡 n) c.symm y₀ w : Eu n) = w := fun w => by
      have hwr : writtenInExtChartAt (𝓡 n) (𝓡 n) y₀ c.symm =ᶠ[𝓝 y₀] id := by
        filter_upwards [c.open_target.mem_nhds hy₀_mem] with z hz
        have hsym : c.symm y₀ = x := c.left_inv (mem_chart_source (Eu n) x)
        simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id, hsym]
        exact c.right_inv hz
      rw [mfderiv, ite_eq_left hd_csym]
      have hr : range (𝓡 n) = univ := Set.range_id
      rw [hr, fderivWithin_univ]
      have hwr' : writtenInExtChartAt (𝓡 n) (𝓡 n) y₀ c.symm =ᶠ[𝓝 (extChartAt (𝓡 n) y₀ y₀)] id := by
        simpa using hwr
      rw [hwr'.fderiv_eq, fderiv_id]; rfl
    have hcomp_0 : mfderiv (𝓡 n) (𝓡 n) ψ 0 =
        (mfderiv (𝓡 n) (𝓡 n) c.symm (ψ_euc 0)).comp (mfderiv (𝓡 n) (𝓡 n) ψ_euc 0) :=
      mfderiv_comp (0 : Eu n) (f := ψ_euc) (g := c.symm)
        (by simp [ψ_euc, hσ_0]; exact hd_csym) (hfe.differentiableAt.mdifferentiableAt)
    have hψe0 : ψ_euc 0 = y₀ := by simp [ψ_euc, hσ_0]
    have hval0 : ∀ w : Eu n, (mfderiv (𝓡 n) (𝓡 n) ψ 0 w : Eu n) = L_orth w := fun w => by
      have h1 : (mfderiv (𝓡 n) (𝓡 n) ψ 0 w : Eu n) =
          (mfderiv (𝓡 n) (𝓡 n) c.symm (ψ_euc 0) (L_orth w) : Eu n) := by
        have := congrArg (fun T : Eu n →L[ℝ] TangentSpace (𝓡 n) (ψ 0) => (T w : Eu n)) hcomp_0
        change (mfderiv (𝓡 n) (𝓡 n) ψ 0 w : Eu n) =
          (mfderiv (𝓡 n) (𝓡 n) c.symm (ψ_euc 0) (mfderiv (𝓡 n) (𝓡 n) ψ_euc 0 w) : Eu n) at this
        rwa [hmfd_euc] at this
      rw [h1]
      have haux : ∀ (y : Eu n) (hy : y = y₀), (mfderiv (𝓡 n) (𝓡 n) c.symm y (L_orth w) : Eu n) = L_orth w := by
        rintro _ rfl; exact hcsym_id (L_orth w)
      exact haux (ψ_euc 0) hψe0
    have hsym_g : ∀ (q : M) (hq : q = x) (a b : TangentSpace (𝓡 n) q) (u v : Eu n),
        (a : Eu n) = L_orth u → (b : Eu n) = L_orth v → g.1 q a b = inner ℝ u v := by
      rintro _ rfl a b u v ha hb
      have ha' : a = L_orth u := ha
      have hb' : b = L_orth v := hb
      rw [ha', hb']; exact hL_orth_inner u v
    intro u v
    exact hsym_g (ψ 0) hψ_0 (mfderiv (𝓡 n) (𝓡 n) ψ 0 u) (mfderiv (𝓡 n) (𝓡 n) ψ 0 v) u v (hval0 u) (hval0 v)
  -- Step 3: Bi-Lipschitz geodesic distance comparison near `0`!
  let H : Eu n → Bil n := fun w =>
    (SymTensor.coord g x (ψ_euc w)).bilinearComp (fderiv ℝ ψ_euc w) (fderiv ℝ ψ_euc w)
  have hH_cont : Continuous H := by
    have hg_cont : ContinuousOn (SymTensor.coord g x) c.target :=
      ((isRep_symTensor (n := n) (M := M)).smooth g x).continuousOn
    have hψ_euc_cd : ContDiff ℝ ∞ ψ_euc := contDiff_const.add (L_orth.contDiff.comp hσ_cd)
    have hfd_cont : Continuous (fderiv ℝ ψ_euc) := hψ_euc_cd.continuous_fderiv (by simp)
    have hcomp_g : Continuous (fun w => SymTensor.coord g x (ψ_euc w)) :=
      hg_cont.comp_continuous hψ_euc_cd.continuous hψ_euc_mem
    have h1 : Continuous (fun w => (SymTensor.coord g x (ψ_euc w)).comp (fderiv ℝ ψ_euc w)) :=
      hcomp_g.clm_comp hfd_cont
    have h2 : Continuous (fun w => (ContinuousLinearMap.compL ℝ (Eu n) (Eu n) ℝ).flip (fderiv ℝ ψ_euc w)) :=
      (ContinuousLinearMap.compL ℝ (Eu n) (Eu n) ℝ).flip.continuous.comp hfd_cont
    exact (h2.clm_comp h1).congr fun w => by ext u v; rfl
  have hH_apply : ∀ (w u v : Eu n),
      H w u v = g.1 (ψ w) (mfderiv (𝓡 n) (𝓡 n) ψ w u) (mfderiv (𝓡 n) (𝓡 n) ψ w v) := fun w u v => by
    have hψ_euc_cd : ContDiff ℝ ∞ ψ_euc := contDiff_const.add (L_orth.contDiff.comp hσ_cd)
    have hd1 : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm (ψ_euc w) :=
      (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (hψ_euc_mem w))).mdifferentiableAt
        (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    have hd2 : MDifferentiableAt (𝓡 n) (𝓡 n) ψ_euc w :=
      hψ_euc_cd.contMDiff.mdifferentiable (by norm_num : (∞ : WithTop ℕ∞) ≠ 0) w
    have hcomp := mfderiv_comp w hd1 hd2
    have hfe : mfderiv (𝓡 n) (𝓡 n) ψ_euc w = fderiv ℝ ψ_euc w :=
      mfderiv_eu (hψ_euc_cd.differentiable (by norm_num : (∞ : WithTop ℕ∞) ≠ 0) w)
    have hu : (mfderiv (𝓡 n) (𝓡 n) ψ w u : Eu n) = (chartD x (ψ_euc w) (fderiv ℝ ψ_euc w u) : Eu n) := by
      have h1 : (mfderiv (𝓡 n) (𝓡 n) (c.symm ∘ ψ_euc) w u : Eu n) =
          (mfderiv (𝓡 n) (𝓡 n) c.symm (ψ_euc w) (mfderiv (𝓡 n) (𝓡 n) ψ_euc w u) : Eu n) :=
        congrArg (fun T : Eu n →L[ℝ] TangentSpace (𝓡 n) (c.symm (ψ_euc w)) => (T u : Eu n)) hcomp
      rw [hfe] at h1; exact h1
    have hv : (mfderiv (𝓡 n) (𝓡 n) ψ w v : Eu n) = (chartD x (ψ_euc w) (fderiv ℝ ψ_euc w v) : Eu n) := by
      have h1 : (mfderiv (𝓡 n) (𝓡 n) (c.symm ∘ ψ_euc) w v : Eu n) =
          (mfderiv (𝓡 n) (𝓡 n) c.symm (ψ_euc w) (mfderiv (𝓡 n) (𝓡 n) ψ_euc w v) : Eu n) :=
        congrArg (fun T : Eu n →L[ℝ] TangentSpace (𝓡 n) (c.symm (ψ_euc w)) => (T v : Eu n)) hcomp
      rw [hfe] at h1; exact h1
    have hu' : mfderiv (𝓡 n) (𝓡 n) ψ w u = chartD x (ψ_euc w) (fderiv ℝ ψ_euc w u) := hu
    have hv' : mfderiv (𝓡 n) (𝓡 n) ψ w v = chartD x (ψ_euc w) (fderiv ℝ ψ_euc w v) := hv
    rw [hu', hv']; rfl
  let I_eu : Bil n := innerSL ℝ (E := Eu n)
  have hH0 : H 0 = I_eu := by
    ext u v; rw [hH_apply, hψ_orth]; rfl
  obtain ⟨δ₀, hδ₀_pos, hδ₀_bound⟩ :=
    Metric.continuousAt_iff.mp hH_cont.continuousAt (9 / 25 : ℝ) (by norm_num)
  have hH_bilip : ∀ w : Eu n, ‖w‖ < δ₀ → ∀ u : Eu n,
      (4 / 5 : ℝ) ^ 2 * ‖u‖ ^ 2 ≤ H w u u ∧ H w u u ≤ (6 / 5 : ℝ) ^ 2 * ‖u‖ ^ 2 := by
    intro w hw u
    have hdist : ‖H w - I_eu‖ < 9 / 25 := by
      have h1 : dist (H w) (H 0) < 9 / 25 := hδ₀_bound (by rw [dist_zero_right]; exact hw)
      rw [dist_eq_norm, hH0] at h1
      exact h1
    have hdiff : |H w u u - ‖u‖ ^ 2| ≤ ‖H w - I_eu‖ * ‖u‖ * ‖u‖ := by
      have h1 : H w u u - ‖u‖ ^ 2 = (H w - I_eu) u u := by
        change H w u u - ‖u‖ ^ 2 = H w u u - inner ℝ u u
        rw [real_inner_self_eq_norm_sq]
      rw [h1, ← Real.norm_eq_abs]
      exact ContinuousLinearMap.le_opNorm₂ (H w - I_eu) u u
    have hle : |H w u u - ‖u‖ ^ 2| ≤ (9 / 25 : ℝ) * ‖u‖ ^ 2 := by
      calc |H w u u - ‖u‖ ^ 2| ≤ ‖H w - I_eu‖ * ‖u‖ * ‖u‖ := hdiff
        _ = ‖H w - I_eu‖ * ‖u‖ ^ 2 := by ring
        _ ≤ (9 / 25 : ℝ) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hdist.le (sq_nonneg _)
    have habs := abs_le.mp hle
    constructor <;> nlinarith [sq_nonneg ‖u‖]
  -- Now prove the distance comparison for `‖w‖ < δ_ψ := δ₀ / 2`!
  refine ⟨ψ, δ₀ / 2, half_pos hδ₀_pos, hψ_sm, hψ_open_emb, hψ_inj_deriv, hψ_0, hψ_orth, ?_⟩
  intro w hw
  have hw0 : ‖w‖ < δ₀ := by linarith
  have hne_top : riemDist g x (ψ w) ≠ ⊤ := riemDist_ne_top g x (ψ w)
  constructor
  · -- Lower bound: `(4 / 5) * ‖w‖ ≤ (riemDist g x (ψ w)).toReal`!
    rw [← ENNReal.ofReal_le_iff_le_toReal hne_top]
    unfold riemDist
    refine le_iInf fun γ => le_iInf fun ⟨hγ, hγ0, hγ1⟩ => ?_
    unfold pathLength
    -- Define `R := 3 * δ₀ / 4` (so `‖w‖ < δ₀ / 2 < R < δ₀`)!
    let R : ℝ := 3 * δ₀ / 4
    have hR_lt : R < δ₀ := by dsimp only [R]; linarith
    have hw_lt_R : ‖w‖ < R := by dsimp only [R]; linarith
    have hR_pos : 0 < R := by dsimp only [R]; linarith
    let U_R : Set M := ψ '' Metric.ball 0 R
    have hU_R_open : IsOpen U_R := hψ_open_emb.isOpenMap _ Metric.isOpen_ball
    let ψInv_all : M → Eu n := Function.invFun ψ
    have hψInv_eq : ∀ z : Eu n, ψInv_all (ψ z) = z := fun z =>
      Function.leftInverse_invFun hψ_open_emb.injective z
    have hψInv_on : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψInv_all (range ψ) := by
      -- On `range ψ`, `ψInv_all p = σInv (L_equiv.symm (c p - y₀))`!
      let ψInv0 : M → Eu n := fun p => σInv (L_equiv.symm (c p - y₀))
      have heq : EqOn ψInv_all ψInv0 (range ψ) := by
        rintro _ ⟨z, rfl⟩
        rw [hψInv_eq z]
        simp only [ψInv0, ψ, c.right_inv (hψ_euc_mem z), ψ_euc, add_sub_cancel_left]
        change z = σInv (L_equiv.symm (L_equiv (σ z)))
        rw [L_equiv.symm_apply_apply, hσInv_σ]
      refine ContMDiffOn.congr (f := ψInv0) ?_ heq
      rintro _ ⟨z, rfl⟩
      have hp_src : ψ z ∈ c.source := c.map_target (hψ_euc_mem z)
      have hc_md : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (ψ z) :=
        contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hp_src)
      have hlin_md : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun y : Eu n => L_equiv.symm (y - y₀)) (c (ψ z)) :=
        (L_equiv.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt
      have hval : L_equiv.symm (c (ψ z) - y₀) = σ z := by
        simp only [ψ, c.right_inv (hψ_euc_mem z), ψ_euc, add_sub_cancel_left]
        exact L_equiv.symm_apply_apply (σ z)
      have hσInv_md : ContMDiffAt (𝓡 n) (𝓡 n) ∞ σInv (L_equiv.symm (c (ψ z) - y₀)) := by
        rw [hval]
        exact (hσInv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
          (by simpa [Metric.mem_ball, dist_zero_right] using hσ_mem z))).contMDiffAt
      exact (hσInv_md.comp (ψ z) (hlin_md.comp (ψ z) hc_md)).contMDiffWithinAt
    -- Key helper: if `t₁ ∈ (0, 1]` and `γ([0, t₁]) ⊆ ψ '' Metric.ball 0 δ₀`, then
    -- `(4/5) * ‖ψInv_all (γ t₁)‖ ≤ pathLength g γ`!
    have hseg : ∀ t₁ ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc (0 : ℝ) t₁, γ t ∈ ψ '' Metric.ball 0 δ₀) →
        ENNReal.ofReal ((4 / 5 : ℝ) * ‖ψInv_all (γ t₁)‖) ≤
          ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
            (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1))) := by
      intro t₁ ht₁ hsub
      let η : ℝ → Eu n := ψInv_all ∘ γ
      have hη_open : ∃ O_t : Set ℝ, IsOpen O_t ∧ Icc (0 : ℝ) t₁ ⊆ O_t ∧
          ∀ t ∈ O_t, γ t ∈ ψ '' Metric.ball 0 δ₀ := by
        let O_t := γ ⁻¹' (ψ '' Metric.ball 0 δ₀)
        exact ⟨O_t, (hψ_open_emb.isOpenMap _ Metric.isOpen_ball).preimage hγ.continuous, hsub, fun _ h => h⟩
      rcases hη_open with ⟨O_t, hOt_open, hIcc_Ot, hOt_sub⟩
      have hη_c1 : ContDiffOn ℝ 1 η O_t := by
        have h1 : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 η O_t :=
          (hψInv_on.of_le (by simp)).comp hγ.contMDiffOn fun t ht => by
            rcases hOt_sub t ht with ⟨z, _, hz⟩; exact ⟨z, hz⟩
        exact (contMDiffOn_iff_contDiffOn (f := η)).1 h1
      have hη_deriv : ∀ t ∈ Icc (0 : ℝ) t₁, HasDerivAt η (deriv η t) t := fun t ht =>
        ((hη_c1.contDiffAt (hOt_open.mem_nhds (hIcc_Ot ht))).differentiableAt (by simp)).hasDerivAt
      have hη_cont_d : ContinuousOn (deriv η) (Icc (0 : ℝ) t₁) := by
        have h1 := (hη_c1.continuousOn_derivWithin hOt_open.uniqueDiffOn le_rfl).mono hIcc_Ot
        exact h1.congr fun t ht => (derivWithin_of_isOpen hOt_open (hIcc_Ot ht)).symm
      have hspd_lb : ∀ t ∈ Icc (0 : ℝ) t₁,
          (4 / 5 : ℝ) * ‖deriv η t‖ ≤
            Real.sqrt (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)) := by
        intro t ht
        rcases hsub t ht with ⟨z, hz_ball, hγz⟩
        have hz_norm : ‖z‖ < δ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
        have hηt : η t = z := by simp [η, ← hγz, hψInv_eq]
        have hγ_eq : γ =ᶠ[𝓝 t] ψ ∘ η := by
          filter_upwards [hOt_open.mem_nhds (hIcc_Ot ht)] with s hs
          rcases hOt_sub s hs with ⟨zs, _, hzs⟩
          simp [η, ← hzs, hψInv_eq]
        have hd_η : MDifferentiableAt 𝓘(ℝ) (𝓡 n) η t :=
          (hη_deriv t ht).differentiableAt.mdifferentiableAt
        have hchain : mfderiv 𝓘(ℝ) (𝓡 n) γ t 1 =
            mfderiv (𝓡 n) (𝓡 n) ψ (η t) (deriv η t) := by
          rw [hγ_eq.mfderiv_eq, mfderiv_comp t (hψ_sm.mdifferentiable (by simp) (η t)) hd_η]
          have h1 : mfderiv 𝓘(ℝ) (𝓡 n) η t (1 : ℝ) = deriv η t := by
            have hmfd := (hη_deriv t ht).hasFDerivAt.hasMFDerivAt.mfderiv
            rw [hmfd]; change (1 : ℝ) • deriv η t = deriv η t; rw [one_smul]
          change mfderiv (𝓡 n) (𝓡 n) ψ (η t) (mfderiv 𝓘(ℝ) (𝓡 n) η t 1) = _
          exact congrArg (mfderiv (𝓡 n) (𝓡 n) ψ (η t)) h1
        have hpt : γ t = ψ (η t) := by rw [← hγz, hηt]
        have hbil := (hH_bilip (η t) (by rwa [hηt]) (deriv η t)).1
        rw [hH_apply (η t) (deriv η t) (deriv η t)] at hbil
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
        rwa [← mul_pow, Real.sqrt_sq (by positivity)] at hsq
      have hftc : ∫ t in (0 : ℝ)..t₁, deriv η t = η t₁ - η 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hη_deriv t (by rwa [uIcc_of_le ht₁.1] at ht))
          (hη_cont_d.intervalIntegrable_of_Icc ht₁.1)
      have hη0 : η 0 = 0 := by simp [η, hγ0, ← hψ_0, hψInv_eq]
      have hnorm_le : ‖η t₁‖ ≤ ∫ t in (0 : ℝ)..t₁, ‖deriv η t‖ := by
        calc ‖η t₁‖ = ‖η t₁ - η 0‖ := by rw [hη0, sub_zero]
          _ = ‖∫ t in (0 : ℝ)..t₁, deriv η t‖ := by rw [hftc]
          _ ≤ ∫ t in (0 : ℝ)..t₁, ‖deriv η t‖ := intervalIntegral.norm_integral_le_integral_norm ht₁.1
      have hlint : ENNReal.ofReal ((4 / 5 : ℝ) * ∫ t in (0 : ℝ)..t₁, ‖deriv η t‖) ≤
          ∫⁻ t in Icc (0 : ℝ) t₁, ENNReal.ofReal (Real.sqrt
            (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1))) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le ht₁.1,
          ofReal_integral_eq_lintegral_ofReal
            (((hη_cont_d.norm.const_mul (4 / 5 : ℝ)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
            (Eventually.of_forall fun t => by positivity)]
        rw [← MeasureTheory.setLIntegral_congr Ioc_ae_eq_Icc]
        exact setLIntegral_mono' measurableSet_Ioc fun t ht =>
          ENNReal.ofReal_le_ofReal (hspd_lb t (Ioc_subset_Icc_self ht))
      calc ENNReal.ofReal ((4 / 5 : ℝ) * ‖η t₁‖)
          ≤ ENNReal.ofReal ((4 / 5 : ℝ) * ∫ t in (0 : ℝ)..t₁, ‖deriv η t‖) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnorm_le (by positivity))
        _ ≤ ∫⁻ t in Icc (0 : ℝ) t₁, ENNReal.ofReal (Real.sqrt
              (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1))) := hlint
        _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
              (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1))) :=
            lintegral_mono_set (Icc_subset_Icc_right ht₁.2)
    -- Split into Case A (`γ([0, 1]) ⊆ U_R`) and Case B (`γ` exits `U_R`)!
    by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U_R
    · have h1 := hseg 1 ⟨zero_le_one, le_rfl⟩ fun t ht => by
        rcases hall t ht with ⟨z, hz, hze⟩
        exact ⟨z, Metric.ball_subset_ball hR_lt.le hz, hze⟩
      rw [hγ1, hψInv_eq] at h1
      exact h1
    · push Not at hall
      let S_exit : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ U_R}
      have hS_ne : S_exit.Nonempty := hall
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
        · exfalso
          have : γ 0 ∈ U_R := ⟨0, by simp [Metric.mem_ball, hR_pos], by rw [hψ_0, hγ0]⟩
          exact ht₁_in.2 (h0 ▸ this)
        · exact hpos
      have hpre_in : ∀ t ∈ Ico (0 : ℝ) t₁, γ t ∈ U_R := fun t ht => by
        by_contra hnot
        have hmem : t ∈ S_exit := ⟨⟨ht.1, ht.2.le.trans ht₁_mem.2⟩, hnot⟩
        exact not_lt.mpr (csInf_le hS_bdd hmem) ht.2
      -- Since `ψ '' Metric.closedBall 0 R` is compact (hence closed) and contains `γ([0, t₁))`,
      -- continuity of `γ` gives `γ t₁ ∈ ψ '' Metric.closedBall 0 R`!
      have hγt₁_cl : γ t₁ ∈ ψ '' Metric.closedBall 0 R := by
        have hcl : IsClosed (ψ '' Metric.closedBall 0 R) :=
          ((isCompact_closedBall (0 : Eu n) R).image hψ_sm.continuous).isClosed
        have htend : Tendsto (fun k : ℕ => γ (t₁ - t₁ / ((k : ℝ) + 2))) atTop (𝓝 (γ t₁)) := by
          have ht : Tendsto (fun k : ℕ => t₁ - t₁ / ((k : ℝ) + 2)) atTop (𝓝 t₁) := by
            have h0 : Tendsto (fun k : ℕ => t₁ / ((k : ℝ) + 2)) atTop (𝓝 0) := by
              have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul t₁
              rw [mul_zero] at h1
              refine h1.congr fun k => ?_
              simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
              ring_nf
            simpa using tendsto_const_nhds.sub h0
          exact (hγ.continuous.tendsto t₁).comp ht
        refine hcl.mem_of_tendsto htend (Eventually.of_forall fun k => ?_)
        have hk_mem : t₁ - t₁ / ((k : ℝ) + 2) ∈ Ico (0 : ℝ) t₁ := by
          have hdiv_pos : 0 < t₁ / ((k : ℝ) + 2) := by positivity
          have hdiv_le : t₁ / ((k : ℝ) + 2) ≤ t₁ :=
            div_le_self ht₁_pos.le (by linarith)
          exact ⟨by linarith, by linarith⟩
        rcases hpre_in _ hk_mem with ⟨z, hz, hz_eq⟩
        exact ⟨z, Metric.ball_subset_closedBall hz, hz_eq⟩
      rcases hγt₁_cl with ⟨z₁, hz₁_cl, hγt₁_eq⟩
      have hz₁_norm : ‖z₁‖ = R := by
        have hle : ‖z₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz₁_cl
        have hge : R ≤ ‖z₁‖ := by
          by_contra hlt; push Not at hlt
          exact ht₁_in.2 ⟨z₁, by simpa [Metric.mem_ball, dist_zero_right] using hlt, hγt₁_eq⟩
        exact le_antisymm hle hge
      have hsub_t₁ : ∀ t ∈ Icc (0 : ℝ) t₁, γ t ∈ ψ '' Metric.ball 0 δ₀ := fun t ht => by
        rcases ht.2.eq_or_lt with rfl | hlt
        · exact ⟨z₁, by simpa [Metric.mem_ball, dist_zero_right, hz₁_norm] using hR_lt, hγt₁_eq⟩
        · rcases hpre_in t ⟨ht.1, hlt⟩ with ⟨z, hz, hz_eq⟩
          exact ⟨z, Metric.ball_subset_ball hR_lt.le hz, hz_eq⟩
      have h1 := hseg t₁ ht₁_mem hsub_t₁
      have hηt₁ : ‖ψInv_all (γ t₁)‖ = R := by rw [← hγt₁_eq, hψInv_eq, hz₁_norm]
      rw [hηt₁] at h1
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw_lt_R.le (by positivity))).trans h1
  · -- Upper bound: `(riemDist g x (ψ w)).toReal ≤ (6 / 5) * ‖w‖` using the straight line `t ↦ ψ (t • w)`!
    let γ : ℝ → M := fun t => ψ (t • w)
    have hγ : ContMDiff 𝓘(ℝ) (𝓡 n) 1 γ :=
      (hψ_sm.of_le (by simp)).comp (contDiff_id.smul contDiff_const).contMDiff
    have hγ0 : γ 0 = x := by simp [γ, hψ_0]
    have hγ1 : γ 1 = ψ w := by simp [γ]
    have hle_len : riemDist g x (ψ w) ≤ pathLength g γ :=
      iInf_le_of_le γ (iInf_le_of_le ⟨hγ, hγ0, hγ1⟩ le_rfl)
    have hlen_le : pathLength g γ ≤ ENNReal.ofReal ((6 / 5 : ℝ) * ‖w‖) := by
      unfold pathLength
      have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1))) ≤
            ENNReal.ofReal ((6 / 5 : ℝ) * ‖w‖) := fun t ht => by
        have htw : ‖t • w‖ < δ₀ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
            _ = ‖w‖ := one_mul _
            _ < δ₀ := hw0
        have hchain : mfderiv 𝓘(ℝ) (𝓡 n) γ t 1 = mfderiv (𝓡 n) (𝓡 n) ψ (t • w) w := by
          have hd : HasDerivAt (fun s : ℝ => s • w) w t := by simpa using (hasDerivAt_id t).smul_const w
          have h1 := mfderiv_comp t (hψ_sm.mdifferentiable (by simp) (t • w))
            hd.differentiableAt.mdifferentiableAt
          have h2 : mfderiv 𝓘(ℝ) (𝓡 n) (fun s : ℝ => s • w) t (1 : ℝ) = w := by
            have hmfd := hd.hasFDerivAt.hasMFDerivAt.mfderiv
            rw [hmfd]; change (1 : ℝ) • w = w; rw [one_smul]
          have h3 : mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) =
              mfderiv (𝓡 n) (𝓡 n) ψ (t • w) (mfderiv 𝓘(ℝ) (𝓡 n) (fun s : ℝ => s • w) t (1 : ℝ)) :=
            congrArg (fun T : ℝ →L[ℝ] TangentSpace (𝓡 n) (γ t) => T (1 : ℝ)) h1
          exact h3.trans (congrArg _ h2)
        rw [hchain]
        have hbil := (hH_bilip (t • w) htw w).2
        rw [hH_apply (t • w) w w] at hbil
        apply ENNReal.ofReal_le_ofReal
        have hsq := Real.sqrt_le_sqrt hbil
        rwa [← mul_pow, Real.sqrt_sq (by positivity)] at hsq
      calc ∫⁻ t in Icc (0 : ℝ) 1,
              ENNReal.ofReal (Real.sqrt (g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)))
          ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((6 / 5 : ℝ) * ‖w‖) :=
            setLIntegral_mono' measurableSet_Icc hbd
        _ = ENNReal.ofReal ((6 / 5 : ℝ) * ‖w‖) * volume (Icc (0 : ℝ) 1) := setLIntegral_const _ _
        _ = ENNReal.ofReal ((6 / 5 : ℝ) * ‖w‖) := by simp [Real.volume_Icc]
    have hfin : ENNReal.ofReal ((6 / 5 : ℝ) * ‖w‖) ≠ ⊤ := ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (6 / 5 : ℝ) * ‖w‖)] using
      ENNReal.toReal_mono hfin (hle_len.trans hlen_le)

/-! ### Part 5: Smoothly rescaled torus metrics `rescaledTorusMetric` (`g_T(ρ) → gFlat n`) -/

/-- Smooth cutoff `torusCutoff n : TorusN n → ℝ` supported inside `torusExp n '' Metric.ball 0 (11/2)`
and identically `1` on `torusExp n '' Metric.closedBall 0 (9/2)`. -/
noncomputable def torusBump (n : ℕ) : ContDiffBump (0 : Eu n) :=
  ⟨9 / 2, 11 / 2, by norm_num, by norm_num⟩

noncomputable def torusCutoff (n : ℕ) (p : TorusN.toClosedManifold n) : ℝ :=
  if p ∈ TorusN.torusOpen n then (torusBump n) (TorusN.torusLog n p) else 0

theorem torusCutoff_eq_one {n : ℕ} {z : Eu n} (hz : z ∈ Metric.closedBall (0 : Eu n) (9 / 2)) :
    torusCutoff n (TorusN.torusExp n z) = 1 := by
  have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖z‖ ≤ 9 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    linarith
  simp only [torusCutoff, TorusN.torusExp_mem_torusOpen hz6, ↓reduceIte, TorusN.torusLog_torusExp hz6]
  exact (torusBump n).one_of_mem_closedBall hz

theorem torusCutoff_eq_zero_of_notMem {n : ℕ} {p : TorusN.toClosedManifold n}
    (hp : p ∉ TorusN.torusExp n '' Metric.ball (0 : Eu n) (11 / 2)) :
    torusCutoff n p = 0 := by
  by_cases hopen : p ∈ TorusN.torusOpen n
  · simp only [torusCutoff, hopen, ↓reduceIte]
    refine (torusBump n).zero_of_le_dist ?_
    change (11 / 2 : ℝ) ≤ dist (TorusN.torusLog n p) 0
    by_contra hlt; push Not at hlt
    exact hp ⟨TorusN.torusLog n p, by simpa [Metric.mem_ball] using hlt, TorusN.torusExp_torusLog hopen⟩
  · simp [torusCutoff, hopen]

theorem torusCutoff_nonneg {n : ℕ} (p : TorusN.toClosedManifold n) : 0 ≤ torusCutoff n p := by
  unfold torusCutoff; split_ifs; exact (torusBump n).nonneg; exact le_rfl

theorem torusCutoff_le_one {n : ℕ} (p : TorusN.toClosedManifold n) : torusCutoff n p ≤ 1 := by
  unfold torusCutoff; split_ifs; exact (torusBump n).le_one; exact zero_le_one

theorem contMDiff_torusCutoff (n : ℕ) : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (torusCutoff n) := by
  intro p₀
  by_cases hp₀ : p₀ ∈ TorusN.torusExp n '' Metric.ball (0 : Eu n) (23 / 4)
  · have hopen : IsOpen (TorusN.torusExp n '' Metric.ball (0 : Eu n) (23 / 4)) :=
      TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
    have hsub : TorusN.torusExp n '' Metric.ball (0 : Eu n) (23 / 4) ⊆ TorusN.torusOpen n := by
      rintro _ ⟨z, hz, rfl⟩
      exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
    have hlog : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (TorusN.torusLog n) p₀ :=
      (TorusN.contMDiffOn_torusLog n).contMDiffAt ((TorusN.isOpen_torusOpen n).mem_nhds (hsub hp₀))
    have hcomp : ContMDiffAt (𝓡 n) 𝓘(ℝ) ∞ (fun p => (torusBump n) (TorusN.torusLog n p)) p₀ :=
      (torusBump n).contDiff.contMDiff.contMDiffAt.comp p₀ hlog
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hp₀] with p hp
    simp [torusCutoff, hsub hp]
  · have hcl : IsClosed (TorusN.torusExp n '' Metric.closedBall (0 : Eu n) (11 / 2)) :=
      ((isCompact_closedBall (0 : Eu n) (11 / 2)).image (TorusN.contMDiff_torusExp n).continuous).isClosed
    have hp₀_not : p₀ ∉ TorusN.torusExp n '' Metric.closedBall (0 : Eu n) (11 / 2) := by
      rintro ⟨z, hz, rfl⟩
      exact hp₀ ⟨z, Metric.closedBall_subset_ball (by norm_num) hz, rfl⟩
    refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hp₀_not] with p hp
    exact torusCutoff_eq_zero_of_notMem fun h => hp (image_mono Metric.ball_subset_closedBall h)

/-- Underlying raw bilinear family for `rescaledTorusMetric`. -/
noncomputable def rescaledTorusForm {n : ℕ} {M : ClosedManifold n}
    (g : SymTensor n M) (ψ : Eu n → M) (ρ : ℝ) (p : TorusN.toClosedManifold n) :
    TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ :=
  let χ := torusCutoff n p
  let term1 : Bil n :=
    if p ∈ TorusN.torusOpen n then
      let z := TorusN.torusLog n p
      let dL : Eu n →L[ℝ] Eu n := mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) p
      let dψ : Eu n →L[ℝ] Eu n := mfderiv (𝓡 n) (𝓡 n) ψ (ρ • z)
      let A : Eu n →L[ℝ] Eu n := dψ.comp dL
      let b_g : Bil n := g.1 (ψ (ρ • z))
      b_g.bilinearComp A A
    else 0
  let b_flat : Bil n := (TorusN.gFlat n).1 p
  let res : Bil n := χ • term1 + (1 - χ) • b_flat
  res

theorem rescaledTorusForm_apply {n : ℕ} {M : ClosedManifold n}
    (g : SymTensor n M) (ψ : Eu n → M) (ρ : ℝ) (p : TorusN.toClosedManifold n)
    (u v : TangentSpace (𝓡 n) p) :
    rescaledTorusForm g ψ ρ p u v =
      torusCutoff n p *
        (if p ∈ TorusN.torusOpen n then
          g.1 (ψ (ρ • TorusN.torusLog n p))
            (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • TorusN.torusLog n p) (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) p u))
            (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • TorusN.torusLog n p) (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) p v))
        else 0) +
      (1 - torusCutoff n p) * (TorusN.gFlat n).1 p u v := by
  unfold rescaledTorusForm
  dsimp only
  by_cases hp : p ∈ TorusN.torusOpen n
  · simp only [hp, ↓reduceIte, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    rfl
  · simp only [hp, ↓reduceIte, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply, smul_eq_mul]
    rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem contMDiff_rescaledTorusForm {n : ℕ} {M : ClosedManifold n}
    (g : SymTensor n M) (ψ : Eu n → M) (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, Bil n)) ∞
      (fun q : ℝ × TorusN.toClosedManifold n => TotalSpace.mk' (Bil n)
        (E := fun p : TorusN.toClosedManifold n => TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ)
        q.2 (rescaledTorusForm g ψ q.1 q.2)) := by
  refine (contMDiff_section_iff (M := TorusN.toClosedManifold n) (rescaledTorusForm g ψ)).2 ?_
  intro p₀
  intro ⟨ρ₀, y₀⟩ ⟨_, hy₀⟩
  suffices h : ContDiffAt ℝ ∞
      (fun q : ℝ × Eu n => pull (chartD (M := TorusN.toClosedManifold n) p₀ q.2)
        (rescaledTorusForm g ψ q.1 ((chartAt (Eu n) p₀).symm q.2))) (ρ₀, y₀) from
    h.contDiffWithinAt
  let q₀ : TorusN.toClosedManifold n := (chartAt (Eu n) p₀).symm y₀
  have hχ_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Eu n => torusCutoff n ((chartAt (Eu n) p₀).symm q.2)) (ρ₀, y₀) := by
    have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (torusCutoff n ∘ (chartAt (Eu n) p₀).symm) (chartAt (Eu n) p₀).target :=
      (contMDiff_torusCutoff n).comp_contMDiffOn contMDiffOn_chart_symm
    have h2 := ((contMDiffOn_iff_contDiffOn (f := torusCutoff n ∘ (chartAt (Eu n) p₀).symm)).1 h1).contDiffAt
      ((chartAt (Eu n) p₀).open_target.mem_nhds hy₀)
    exact h2.comp (ρ₀, y₀) contDiffAt_snd
  have hgFlat_cd : ContDiffAt ℝ ∞
      (fun q : ℝ × Eu n => SymTensor.coord (TorusN.gFlat n) p₀ q.2) (ρ₀, y₀) :=
    (((isRep_symTensor (n := n) (M := TorusN.toClosedManifold n)).smooth (TorusN.gFlat n) p₀).contDiffAt
      ((chartAt (Eu n) p₀).open_target.mem_nhds hy₀)).comp (ρ₀, y₀) contDiffAt_snd
  by_cases hq₀ : q₀ ∈ TorusN.torusExp n '' Metric.ball (0 : Eu n) (23 / 4)
  · have hopen : IsOpen (TorusN.torusExp n '' Metric.ball (0 : Eu n) (23 / 4)) :=
      TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
    have hsub : TorusN.torusExp n '' Metric.ball (0 : Eu n) (23 / 4) ⊆ TorusN.torusOpen n := by
      rintro _ ⟨z, hz, rfl⟩
      exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
    let x₀ : M := ψ (ρ₀ • TorusN.torusLog n q₀)
    let cM := chartAt (Eu n) x₀
    let F_log : Eu n → Eu n := fun y => TorusN.torusLog n ((chartAt (Eu n) p₀).symm y)
    have hF_log_cd : ContDiffAt ℝ ∞ F_log y₀ := by
      have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (TorusN.torusLog n ∘ (chartAt (Eu n) p₀).symm) y₀ :=
        ((TorusN.contMDiffOn_torusLog n).contMDiffAt
          ((TorusN.isOpen_torusOpen n).mem_nhds (hsub hq₀))).comp y₀
          (contMDiffOn_chart_symm.contMDiffAt ((chartAt (Eu n) p₀).open_target.mem_nhds hy₀))
      exact contMDiffAt_iff_contDiffAt.mp h1
    have hF_log2_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Eu n => F_log q.2) (ρ₀, y₀) := by
      change ContDiffAt ℝ ∞ (F_log ∘ Prod.snd) (ρ₀, y₀)
      exact hF_log_cd.comp (ρ₀, y₀) contDiffAt_snd
    let F_M : ℝ × Eu n → Eu n := fun q => cM (ψ (q.1 • F_log q.2))
    have hF_M_cd : ContDiffAt ℝ ∞ F_M (ρ₀, y₀) := by
      have hψ_at : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (cM ∘ ψ) (ρ₀ • F_log y₀) :=
        (contMDiffOn_chart.contMDiffAt (cM.open_source.mem_nhds (mem_chart_source (Eu n) x₀))).comp
          (ρ₀ • F_log y₀) hψ.contMDiffAt
      have hsm : ContDiffAt ℝ ∞ (fun q : ℝ × Eu n => q.1 • F_log q.2) (ρ₀, y₀) :=
        contDiffAt_fst.smul hF_log2_cd
      change ContDiffAt ℝ ∞ ((cM ∘ ψ) ∘ fun q : ℝ × Eu n => q.1 • F_log q.2) (ρ₀, y₀)
      exact (contMDiffAt_iff_contDiffAt.mp hψ_at).comp (ρ₀, y₀) hsm
    have hDF_M_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Eu n => fderiv ℝ (cM ∘ ψ) (q.1 • F_log q.2)) (ρ₀, y₀) := by
      have hψ_at : ContDiffAt ℝ ∞ (cM ∘ ψ) (ρ₀ • F_log y₀) :=
        contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_chart.contMDiffAt (cM.open_source.mem_nhds (mem_chart_source (Eu n) x₀))).comp
            (ρ₀ • F_log y₀) hψ.contMDiffAt)
      have hsm : ContDiffAt ℝ ∞ (fun q : ℝ × Eu n => q.1 • F_log q.2) (ρ₀, y₀) :=
        contDiffAt_fst.smul hF_log2_cd
      exact (hψ_at.fderiv_right (by simp)).comp (ρ₀, y₀) hsm
    have hDF_log_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Eu n => fderiv ℝ F_log q.2) (ρ₀, y₀) :=
      (hF_log_cd.fderiv_right (by simp)).comp (ρ₀, y₀) contDiffAt_snd
    have hg_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Eu n => SymTensor.coord g x₀ (F_M q)) (ρ₀, y₀) := by
      have hg0 : ContDiffAt ℝ ∞ (SymTensor.coord g x₀) (cM x₀) :=
        ((isRep_symTensor (n := n) (M := M)).smooth g x₀).contDiffAt
          (cM.open_target.mem_nhds (cM.map_source (mem_chart_source (Eu n) x₀)))
      exact hg0.comp (ρ₀, y₀) hF_M_cd
    let A_loc : ℝ × Eu n → (Eu n →L[ℝ] Eu n) := fun q =>
      (fderiv ℝ (cM ∘ ψ) (q.1 • F_log q.2)).comp (fderiv ℝ F_log q.2)
    have hA_loc_cd : ContDiffAt ℝ ∞ A_loc (ρ₀, y₀) := hDF_M_cd.clm_comp hDF_log_cd
    have hterm1_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Eu n =>
        (SymTensor.coord g x₀ (F_M q)).bilinearComp (A_loc q) (A_loc q)) (ρ₀, y₀) := by
      let E_ij : Fin n → Fin n → Bil n := fun i j =>
        (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j)
      have hsum_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Eu n =>
          ∑ i : Fin n, ∑ j : Fin n,
            (SymTensor.coord g x₀ (F_M q) (A_loc q (EuclideanSpace.single i 1))
              (A_loc q (EuclideanSpace.single j 1))) • E_ij i j) (ρ₀, y₀) := by
        refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
        have hAi : ContDiffAt ℝ ∞ (fun q => A_loc q (EuclideanSpace.single i 1)) (ρ₀, y₀) :=
          hA_loc_cd.clm_apply contDiffAt_const
        have hAj : ContDiffAt ℝ ∞ (fun q => A_loc q (EuclideanSpace.single j 1)) (ρ₀, y₀) :=
          hA_loc_cd.clm_apply contDiffAt_const
        exact ((hg_cd.clm_apply hAi).clm_apply hAj).smul contDiffAt_const
      refine hsum_cd.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      ext u v
      have hu : u = ∑ i : Fin n, u.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
      have hv : v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
      simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, E_ij, ContinuousLinearMap.smulRight_apply]
      change SymTensor.coord g x₀ (F_M q) (A_loc q u) (A_loc q v) =
        ∑ i : Fin n, ∑ j : Fin n,
          SymTensor.coord g x₀ (F_M q) (A_loc q (EuclideanSpace.single i 1))
            (A_loc q (EuclideanSpace.single j 1)) * (u.ofLp i * v.ofLp j)
      conv_lhs => rw [hu, hv, map_sum, map_sum]
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hcomb_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Eu n =>
        (torusCutoff n ((chartAt (Eu n) p₀).symm q.2)) •
          ((SymTensor.coord g x₀ (F_M q)).bilinearComp (A_loc q) (A_loc q)) +
        (1 - torusCutoff n ((chartAt (Eu n) p₀).symm q.2)) •
          SymTensor.coord (TorusN.gFlat n) p₀ q.2) (ρ₀, y₀) :=
      (hχ_cd.smul hterm1_cd).add ((contDiffAt_const.sub hχ_cd).smul hgFlat_cd)
    refine hcomb_cd.congr_of_eventuallyEq ?_
    have hnb1 : ∀ᶠ q : ℝ × Eu n in 𝓝 (ρ₀, y₀), q.2 ∈ (chartAt (Eu n) p₀).target :=
      continuousAt_snd ((chartAt (Eu n) p₀).open_target.mem_nhds hy₀)
    have hnb2 : ∀ᶠ q : ℝ × Eu n in 𝓝 (ρ₀, y₀),
        (chartAt (Eu n) p₀).symm q.2 ∈ TorusN.torusExp n '' Metric.ball (0 : Eu n) (23 / 4) := by
      have hc : ContinuousAt (fun q : ℝ × Eu n => (chartAt (Eu n) p₀).symm q.2) (ρ₀, y₀) :=
        ((chartAt (Eu n) p₀).continuousOn_symm.continuousAt
          ((chartAt (Eu n) p₀).open_target.mem_nhds hy₀)).comp continuousAt_snd
      exact hc (hopen.mem_nhds hq₀)
    have hnb3 : ∀ᶠ q : ℝ × Eu n in 𝓝 (ρ₀, y₀), ψ (q.1 • F_log q.2) ∈ cM.source := by
      have hc : ContinuousAt (fun q : ℝ × Eu n => ψ (q.1 • F_log q.2)) (ρ₀, y₀) :=
        hψ.continuous.continuousAt.comp (continuousAt_fst.smul hF_log2_cd.continuousAt)
      exact hc (cM.open_source.mem_nhds (mem_chart_source (Eu n) x₀))
    filter_upwards [hnb1, hnb2, hnb3] with q hq1 hq2 hq3
    have hq_open : (chartAt (Eu n) p₀).symm q.2 ∈ TorusN.torusOpen n := hsub hq2
    ext u v
    have hd_csym : MDifferentiableAt (𝓡 n) (𝓡 n) (chartAt (Eu n) p₀).symm q.2 :=
      (contMDiffOn_chart_symm.contMDiffAt ((chartAt (Eu n) p₀).open_target.mem_nhds hq1)).mdifferentiableAt
        (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    have hd_log : MDifferentiableAt (𝓡 n) (𝓡 n) (TorusN.torusLog n) ((chartAt (Eu n) p₀).symm q.2) :=
      ((TorusN.contMDiffOn_torusLog n).contMDiffAt ((TorusN.isOpen_torusOpen n).mem_nhds hq_open)).mdifferentiableAt (by simp)
    have hlog_chain : (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) ((chartAt (Eu n) p₀).symm q.2)).comp
        (chartD (M := TorusN.toClosedManifold n) p₀ q.2) = fderiv ℝ F_log q.2 := by
      have hc := mfderiv_comp q.2 hd_log hd_csym
      have hdiff : DifferentiableAt ℝ F_log q.2 := (hd_log.comp q.2 hd_csym).differentiableAt
      have hfe := mfderiv_eu hdiff
      change (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) ((chartAt (Eu n) p₀).symm q.2)).comp
          (mfderiv (𝓡 n) (𝓡 n) (chartAt (Eu n) p₀).symm q.2) = _
      rw [← hc]; exact hfe
    have hψ_chain : ∀ w : Eu n,
        (mfderiv (𝓡 n) (𝓡 n) ψ (q.1 • F_log q.2) w : Eu n) =
          (chartD x₀ (F_M q) (fderiv ℝ (cM ∘ ψ) (q.1 • F_log q.2) w) : Eu n) := fun w => by
      have hd_cM : MDifferentiableAt (𝓡 n) (𝓡 n) cM (ψ (q.1 • F_log q.2)) :=
        (contMDiffOn_chart.contMDiffAt (cM.open_source.mem_nhds hq3)).mdifferentiableAt
          (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
      have hd_cMsym : MDifferentiableAt (𝓡 n) (𝓡 n) cM.symm (F_M q) :=
        (contMDiffOn_chart_symm.contMDiffAt (cM.open_target.mem_nhds (cM.map_source hq3))).mdifferentiableAt
          (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
      have hd_ψ : MDifferentiableAt (𝓡 n) (𝓡 n) ψ (q.1 • F_log q.2) := hψ.mdifferentiable (by simp) _
      have hfe : mfderiv (𝓡 n) (𝓡 n) (cM ∘ ψ) (q.1 • F_log q.2) = fderiv ℝ (cM ∘ ψ) (q.1 • F_log q.2) :=
        mfderiv_eu (hd_cM.comp (q.1 • F_log q.2) hd_ψ).differentiableAt
      have hev : (cM.symm ∘ (cM ∘ ψ)) =ᶠ[𝓝 (q.1 • F_log q.2)] ψ := by
        filter_upwards [(hψ.continuous.continuousAt (x := q.1 • F_log q.2)) (cM.open_source.mem_nhds hq3)] with z hz
        exact cM.left_inv hz
      have hcomp := mfderiv_comp (q.1 • F_log q.2) hd_cMsym (hd_cM.comp (q.1 • F_log q.2) hd_ψ)
      rw [hev.mfderiv_eq] at hcomp
      have hcast : ∀ (y₁ y₂ : M) (h : y₁ = y₂) (v : TangentSpace (𝓡 n) y₁),
          (tangentSpaceCast (𝓡 n) y₁ y₂ v : Eu n) = (v : Eu n) := by rintro _ _ rfl _; rfl
      have h1 := congrArg (fun T : Eu n →L[ℝ] TangentSpace (𝓡 n) (cM.symm (F_M q)) => (T w : Eu n)) hcomp
      change (tangentSpaceCast (𝓡 n) _ _ (mfderiv (𝓡 n) (𝓡 n) ψ (q.1 • F_log q.2) w) : Eu n) = _ at h1
      rw [hcast _ _ (cM.left_inv hq3).symm] at h1
      change (mfderiv (𝓡 n) (𝓡 n) ψ (q.1 • F_log q.2) w : Eu n) =
        (mfderiv (𝓡 n) (𝓡 n) cM.symm (F_M q) (mfderiv (𝓡 n) (𝓡 n) (cM ∘ ψ) (q.1 • F_log q.2) w) : Eu n) at h1
      rwa [hfe] at h1
    have hcm_left : cM.symm (F_M q) = ψ (q.1 • F_log q.2) := cM.left_inv hq3
    have hterm1_eq :
        g.1 (ψ (q.1 • F_log q.2))
          (mfderiv (𝓡 n) (𝓡 n) ψ (q.1 • F_log q.2)
            (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) ((chartAt (Eu n) p₀).symm q.2)
              (chartD (M := TorusN.toClosedManifold n) p₀ q.2 u)))
          (mfderiv (𝓡 n) (𝓡 n) ψ (q.1 • F_log q.2)
            (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) ((chartAt (Eu n) p₀).symm q.2)
              (chartD (M := TorusN.toClosedManifold n) p₀ q.2 v))) =
        SymTensor.coord g x₀ (F_M q) (A_loc q u) (A_loc q v) := by
      have hu : mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) ((chartAt (Eu n) p₀).symm q.2)
          (chartD (M := TorusN.toClosedManifold n) p₀ q.2 u) = fderiv ℝ F_log q.2 u :=
        congrArg (fun T : Eu n →L[ℝ] Eu n => T u) hlog_chain
      have hv : mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) ((chartAt (Eu n) p₀).symm q.2)
          (chartD (M := TorusN.toClosedManifold n) p₀ q.2 v) = fderiv ℝ F_log q.2 v :=
        congrArg (fun T : Eu n →L[ℝ] Eu n => T v) hlog_chain
      rw [hu, hv]
      have haux : ∀ (y : M) (hy : y = cM.symm (F_M q)) (a b : TangentSpace (𝓡 n) y)
          (a' b' : TangentSpace (𝓡 n) (cM.symm (F_M q))),
          (a : Eu n) = (a' : Eu n) → (b : Eu n) = (b' : Eu n) →
          g.1 y a b = g.1 (cM.symm (F_M q)) a' b' := by
        rintro _ rfl a b a' b' ha hb; have ha' : a = a' := ha; have hb' : b = b' := hb; rw [ha', hb']
      exact haux (ψ (q.1 • F_log q.2)) hcm_left.symm _ _ _ _ (hψ_chain _) (hψ_chain _)
    let a_q : TangentSpace (𝓡 n) ((chartAt (Eu n) p₀).symm q.2) := chartD (M := TorusN.toClosedManifold n) p₀ q.2 u
    let b_q : TangentSpace (𝓡 n) ((chartAt (Eu n) p₀).symm q.2) := chartD (M := TorusN.toClosedManifold n) p₀ q.2 v
    change rescaledTorusForm g ψ q.1 ((chartAt (Eu n) p₀).symm q.2) a_q b_q =
      torusCutoff n ((chartAt (Eu n) p₀).symm q.2) * SymTensor.coord g x₀ (F_M q) (A_loc q u) (A_loc q v) +
        (1 - torusCutoff n ((chartAt (Eu n) p₀).symm q.2)) *
          SymTensor.coord (TorusN.gFlat n) p₀ q.2 u v
    rw [rescaledTorusForm_apply, if_pos hq_open, hterm1_eq]; rfl
  · have hcl : IsClosed (TorusN.torusExp n '' Metric.closedBall (0 : Eu n) (11 / 2)) :=
      ((isCompact_closedBall (0 : Eu n) (11 / 2)).image (TorusN.contMDiff_torusExp n).continuous).isClosed
    have hq₀_not : q₀ ∉ TorusN.torusExp n '' Metric.closedBall (0 : Eu n) (11 / 2) := by
      rintro ⟨z, hz, hze⟩
      exact hq₀ ⟨z, Metric.closedBall_subset_ball (by norm_num) hz, hze⟩
    refine hgFlat_cd.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun q : ℝ × Eu n => (chartAt (Eu n) p₀).symm q.2) (ρ₀, y₀) :=
      ((chartAt (Eu n) p₀).continuousOn_symm.continuousAt
        ((chartAt (Eu n) p₀).open_target.mem_nhds hy₀)).comp continuousAt_snd
    filter_upwards [hc (hcl.isOpen_compl.mem_nhds hq₀_not)] with q hq
    have hχ0 : torusCutoff n ((chartAt (Eu n) p₀).symm q.2) = 0 :=
      torusCutoff_eq_zero_of_notMem fun h => hq (image_mono Metric.ball_subset_closedBall h)
    ext u v
    let a : TangentSpace (𝓡 n) ((chartAt (Eu n) p₀).symm q.2) := chartD (M := TorusN.toClosedManifold n) p₀ q.2 u
    let b : TangentSpace (𝓡 n) ((chartAt (Eu n) p₀).symm q.2) := chartD (M := TorusN.toClosedManifold n) p₀ q.2 v
    change rescaledTorusForm g ψ q.1 ((chartAt (Eu n) p₀).symm q.2) a b =
      (TorusN.gFlat n).1 ((chartAt (Eu n) p₀).symm q.2) a b
    rw [rescaledTorusForm_apply, hχ0]; ring

/-- Smooth family of Riemannian metrics `ρ ↦ rescaledTorusMetric g ψ ρ` on `TorusN n`. -/
noncomputable def rescaledTorusMetric {n : ℕ} {M : ClosedManifold n}
    (g : SymTensor n M) (ψ : Eu n → M) (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ) :
    ℝ → SymTensor n (TorusN.toClosedManifold n) := fun ρ =>
  ⟨⟨rescaledTorusForm g ψ ρ,
    (contMDiff_rescaledTorusForm g ψ hψ).comp ((contMDiff_const (c := ρ)).prodMk contMDiff_id)⟩,
   fun p u v => by
    change rescaledTorusForm g ψ ρ p u v = rescaledTorusForm g ψ ρ p v u
    rw [rescaledTorusForm_apply, rescaledTorusForm_apply]
    congr 1
    · congr 1
      split_ifs
      · exact g.2 _ _ _
      · rfl
    · congr 1; exact (TorusN.gFlat n).2 p u v⟩

theorem isSmoothPath_rescaledTorusMetric {n : ℕ} {M : ClosedManifold n}
    (g : SymTensor n M) (ψ : Eu n → M) (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ) :
    IsSmoothPath (rescaledTorusMetric g ψ hψ) :=
  contMDiff_rescaledTorusForm g ψ hψ

theorem continuous_rescaledTorusMetric {n : ℕ} {M : ClosedManifold n}
    (g : SymTensor n M) (ψ : Eu n → M) (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ) :
    Continuous (rescaledTorusMetric g ψ hψ) :=
  (isRep_symTensor (n := n) (M := TorusN.toClosedManifold n)).continuous_path rfl
    ((isSmoothPath_iff (rescaledTorusMetric g ψ hψ)).1 (isSmoothPath_rescaledTorusMetric g ψ hψ))

theorem rescaledTorusMetric_zero {n : ℕ} {M : ClosedManifold n}
    (g : SymTensor n M) (ψ : Eu n → M) (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_orth : ∀ u v : Eu n,
      g.1 (ψ 0) (mfderiv (𝓡 n) (𝓡 n) ψ 0 u) (mfderiv (𝓡 n) (𝓡 n) ψ 0 v) = inner ℝ u v) :
    rescaledTorusMetric g ψ hψ 0 = TorusN.gFlat n := by
  refine (isRep_symTensor (n := n) (M := TorusN.toClosedManifold n)).ext _ _ fun p y hy => ?_
  ext u v
  let q := (chartAt (Eu n) p).symm y
  let a : TangentSpace (𝓡 n) q := chartD (M := TorusN.toClosedManifold n) p y u
  let b : TangentSpace (𝓡 n) q := chartD (M := TorusN.toClosedManifold n) p y v
  change rescaledTorusForm g ψ 0 q a b = (TorusN.gFlat n).1 q a b
  rw [rescaledTorusForm_apply]
  by_cases hq : q ∈ TorusN.torusOpen n
  · have hlog_in : inner ℝ (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) q a : Eu n)
        (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) q b : Eu n) = (TorusN.gFlat n).1 q a b :=
      TorusN.inner_mfderiv_torusLog hq a b
    rw [if_pos hq, zero_smul,
      hψ_orth (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) q a) (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) q b)]
    change torusCutoff n q * inner ℝ (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) q a : Eu n)
        (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) q b : Eu n) +
      (1 - torusCutoff n q) * (TorusN.gFlat n).1 q a b = (TorusN.gFlat n).1 q a b
    rw [hlog_in]; ring
  · have hχ0 : torusCutoff n q = 0 := by simp [torusCutoff, hq]
    rw [if_neg hq, hχ0]; ring

theorem rescaledTorusMetric_mem_Met {n : ℕ} {M : ClosedManifold n}
    (g : SymTensor n M) (hg : g ∈ Met n M)
    (ψ : Eu n → M) (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w)) (ρ : ℝ) :
    rescaledTorusMetric g ψ hψ ρ ∈ Met n (TorusN.toClosedManifold n) := by
  intro p v hv
  change 0 < rescaledTorusForm g ψ ρ p v v
  rw [rescaledTorusForm_apply]
  have hχ0 : 0 ≤ torusCutoff n p := torusCutoff_nonneg p
  have hχ1 : torusCutoff n p ≤ 1 := torusCutoff_le_one p
  have hflat_pos : 0 < (TorusN.gFlat n).1 p v v := TorusN.gFlat_mem_Met n p v hv
  by_cases hp : p ∈ TorusN.torusOpen n
  · rw [if_pos hp]
    let dlog : Eu n := mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) p v
    have hlog_ne : dlog ≠ 0 := by
      intro h0
      have h1 := TorusN.mfderiv_torusExp_comp_torusLog hp v
      change (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n) (TorusN.torusLog n p) dlog : Eu n) = (v : Eu n) at h1
      rw [h0] at h1
      change (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n) (TorusN.torusLog n p) (0 : TangentSpace (𝓡 n) (TorusN.torusLog n p)) : Eu n) = (v : Eu n) at h1
      rw [map_zero] at h1
      exact hv h1.symm
    have hdψ_ne : mfderiv (𝓡 n) (𝓡 n) ψ (ρ • TorusN.torusLog n p) dlog ≠ 0 := fun h0 =>
      hlog_ne (hψ_inj (ρ • TorusN.torusLog n p) (by
        change mfderiv (𝓡 n) (𝓡 n) ψ (ρ • TorusN.torusLog n p) dlog =
          mfderiv (𝓡 n) (𝓡 n) ψ (ρ • TorusN.torusLog n p) (0 : TangentSpace (𝓡 n) (ρ • TorusN.torusLog n p))
        rw [map_zero]; exact h0))
    have hterm_pos : 0 < g.1 (ψ (ρ • TorusN.torusLog n p))
        (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • TorusN.torusLog n p) dlog)
        (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • TorusN.torusLog n p) dlog) := hg _ _ hdψ_ne
    rcases hχ0.eq_or_lt with h0 | hpos
    · rw [← h0]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos hterm_pos) (mul_nonneg (by linarith) hflat_pos.le)
  · have hχ_zero : torusCutoff n p = 0 := by simp [torusCutoff, hp]
    rw [if_neg hp, hχ_zero]; linarith

theorem rescaledTorusMetric_torusExp {n : ℕ} {M : ClosedManifold n}
    (g : SymTensor n M) (ψ : Eu n → M) (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (ρ : ℝ) {z : Eu n} (hz : z ∈ Metric.closedBall (0 : Eu n) (9 / 2)) (u v : Eu n) :
    (rescaledTorusMetric g ψ hψ ρ).1 (TorusN.torusExp n z)
      (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n) z u)
      (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n) z v) =
    g.1 (ψ (ρ • z)) (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • z) u) (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • z) v) := by
  have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖z‖ ≤ 9 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    linarith
  have hopen : TorusN.torusExp n z ∈ TorusN.torusOpen n := TorusN.torusExp_mem_torusOpen hz6
  have hlog : TorusN.torusLog n (TorusN.torusExp n z) = z := TorusN.torusLog_torusExp hz6
  have hχ1 : torusCutoff n (TorusN.torusExp n z) = 1 := torusCutoff_eq_one hz
  have hu : (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (TorusN.torusExp n z)
      (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n) z u) : Eu n) = u :=
    TorusN.mfderiv_torusLog_comp_torusExp hz6 u
  have hv : (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (TorusN.torusExp n z)
      (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusExp n) z v) : Eu n) = v :=
    TorusN.mfderiv_torusLog_comp_torusExp hz6 v
  change rescaledTorusForm g ψ ρ (TorusN.torusExp n z) _ _ = _
  rw [rescaledTorusForm_apply, if_pos hopen, hχ1, sub_self, zero_mul, add_zero, one_mul]
  have haux : ∀ (w : Eu n) (hw : w = z) (a b : Eu n), a = u → b = v →
      g.1 (ψ (ρ • w)) (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • w) a) (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • w) b) =
      g.1 (ψ (ρ • z)) (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • z) u) (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • z) v) := by
    rintro _ rfl _ _ rfl rfl; rfl
  exact haux (TorusN.torusLog n (TorusN.torusExp n z)) hlog _ _ hu hv

/-! ### Part 6: Blowup varifold pushforward and homothety transfer lemmas -/

/-- The smooth blowup map `y ↦ torusExp n (ρ⁻¹ • ψ⁻¹ y)` from `M` into `TorusN n` (meaningful on
`range ψ`, and a smooth diffeomorphism from `ψ '' Metric.ball 0 ((9/2) * ρ)` onto
`torusExp n '' Metric.ball 0 (9/2)`). -/
noncomputable def blowupMap {n : ℕ} {M : ClosedManifold n}
    (ψ : Eu n → M) (ρ : ℝ) (y : M) : TorusN.toClosedManifold n :=
  TorusN.torusExp n (ρ⁻¹ • Function.invFun ψ y)

/-- The smooth inverse `p ↦ ψ (ρ • torusLog n p)` on `torusOpen n`. -/
noncomputable def blowupInv {n : ℕ} {M : ClosedManifold n}
    (ψ : Eu n → M) (ρ : ℝ) (p : TorusN.toClosedManifold n) : M :=
  ψ (ρ • TorusN.torusLog n p)

/-- The tangent-plane lift of `blowupMap ψ ρ`. -/
noncomputable def blowupPlane {n : ℕ} {M : ClosedManifold n}
    (ψ : Eu n → M) (ρ : ℝ) (P : Plane n M) : Plane n (TorusN.toClosedManifold n) :=
  ⟨blowupMap ψ ρ P.pt,
    P.dir.map (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt).toLinearMap⟩

/-- The blowup ball in `M`: `ψ '' Metric.ball 0 ((9/2) * ρ)`. -/
def blowupBallM {n : ℕ} {M : ClosedManifold n} (ψ : Eu n → M) (ρ : ℝ) : Set M :=
  ψ '' Metric.ball (0 : Eu n) ((9 / 2 : ℝ) * ρ)

/-- The blowup ball in `TorusN n`: `torusExp n '' Metric.ball 0 (9/2)`. -/
def blowupBallT (n : ℕ) : Set (TorusN.toClosedManifold n) :=
  TorusN.torusExp n '' Metric.ball (0 : Eu n) (9 / 2)

/-- The rescaled blowup varifold on `TorusN n`: pushforward of `ρ⁻ᵐ • (V ⌞ blowupBallM ψ ρ)` along
`blowupPlane ψ ρ`. -/
noncomputable def blowupVarifold {n : ℕ} {M : ClosedManifold n}
    (m : ℕ) (ψ : Eu n → M) (ρ : ℝ) (V : Measure (Plane n M)) :
    Measure (Plane n (TorusN.toClosedManifold n)) :=
  ENNReal.ofReal (ρ⁻¹ ^ m) •
    ((V.restrict (Plane.pt ⁻¹' blowupBallM ψ ρ)).map (blowupPlane ψ ρ))

section BlowupProperties

variable {n m : ℕ} {M : ClosedManifold n}

theorem blowupInv_blowupMap {ψ : Eu n → M} (hψ_inj : Function.Injective ψ)
    {ρ : ℝ} (hρ : 0 < ρ) {y : M} (hy : y ∈ blowupBallM ψ ρ) :
    blowupInv ψ ρ (blowupMap ψ ρ y) = y := by
  rcases hy with ⟨w, hw, rfl⟩
  have hinv : Function.invFun ψ (ψ w) = w := Function.leftInverse_invFun hψ_inj w
  have hw_ball : ρ⁻¹ • w ∈ Metric.ball (0 : Eu n) 6 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
    have hw_n : ‖w‖ < (9 / 2 : ℝ) * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    calc ρ⁻¹ * ‖w‖ < ρ⁻¹ * ((9 / 2 : ℝ) * ρ) := mul_lt_mul_of_pos_left hw_n (inv_pos.mpr hρ)
      _ = 9 / 2 := by field_simp [hρ.ne']
      _ < 6 := by norm_num
  simp only [blowupInv, blowupMap, hinv, TorusN.torusLog_torusExp hw_ball,
    smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]

theorem blowupMap_blowupInv {ψ : Eu n → M} (hψ_inj : Function.Injective ψ)
    {ρ : ℝ} (hρ : 0 < ρ) {p : TorusN.toClosedManifold n} (hp : p ∈ TorusN.torusOpen n) :
    blowupMap ψ ρ (blowupInv ψ ρ p) = p := by
  dsimp only [blowupMap, blowupInv]
  rw [Function.leftInverse_invFun hψ_inj, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul,
    TorusN.torusExp_torusLog hp]

theorem blowupMap_mem_blowupBallT {ψ : Eu n → M} (hψ_inj : Function.Injective ψ)
    {ρ : ℝ} (hρ : 0 < ρ) {y : M} (hy : y ∈ blowupBallM ψ ρ) :
    blowupMap ψ ρ y ∈ blowupBallT n := by
  rcases hy with ⟨w, hw, rfl⟩
  refine ⟨ρ⁻¹ • w, ?_, by dsimp only [blowupMap]; rw [Function.leftInverse_invFun hψ_inj]⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
  have hw_n : ‖w‖ < (9 / 2 : ℝ) * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hw
  calc ρ⁻¹ * ‖w‖ < ρ⁻¹ * ((9 / 2 : ℝ) * ρ) := mul_lt_mul_of_pos_left hw_n (inv_pos.mpr hρ)
    _ = 9 / 2 := by field_simp [hρ.ne']

theorem blowupInv_mem_blowupBallM {ψ : Eu n → M}
    {ρ : ℝ} (hρ : 0 < ρ) {p : TorusN.toClosedManifold n} (hp : p ∈ blowupBallT n) :
    blowupInv ψ ρ p ∈ blowupBallM ψ ρ := by
  rcases hp with ⟨z, hz, rfl⟩
  have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz
  refine ⟨ρ • z, ?_, by simp [blowupInv, TorusN.torusLog_torusExp hz6]⟩
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
  have hz_n : ‖z‖ < 9 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  nlinarith

theorem contMDiffOn_blowupInv {ψ : Eu n → M} (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ) (ρ : ℝ) :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ (blowupInv ψ ρ) (TorusN.torusOpen n) := by
  have hsmul : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun z : Eu n => ρ • z) :=
    (contDiff_id.const_smul ρ : ContDiff ℝ ∞ fun z : Eu n => ρ • z).contMDiff
  exact hψ.comp_contMDiffOn (hsmul.comp_contMDiffOn (TorusN.contMDiffOn_torusLog n))

/-- `Function.invFun ψ` is smooth on `range ψ` whenever `ψ : Eu n → M` is a smooth open embedding
with everywhere injective `mfderiv`. -/
theorem contMDiffOn_invFun_of_openEmbedding {ψ : Eu n → M}
    (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w)) :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ (Function.invFun ψ) (range ψ) := by
  rintro _ ⟨w₀, rfl⟩
  let c := chartAt (Eu n) (ψ w₀)
  let f : Eu n → Eu n := c ∘ ψ
  have hf_cd : ContDiffAt ℝ ∞ f w₀ :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source (Eu n) (ψ w₀)))).comp
        w₀ hψ.contMDiffAt)
  have hf_inj : Function.Injective (fderiv ℝ f w₀) := by
    have hd_c : MDifferentiableAt (𝓡 n) (𝓡 n) c (ψ w₀) :=
      (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source (Eu n) (ψ w₀)))).mdifferentiableAt
        (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    have hcomp := mfderiv_comp w₀ hd_c (hψ.mdifferentiable (by simp) w₀)
    have hfe : mfderiv (𝓡 n) (𝓡 n) f w₀ = fderiv ℝ f w₀ :=
      mfderiv_eu (hd_c.comp w₀ (hψ.mdifferentiable (by simp) w₀)).differentiableAt
    have hc_id : ∀ u : TangentSpace (𝓡 n) (ψ w₀), (mfderiv (𝓡 n) (𝓡 n) c (ψ w₀) u : Eu n) = (u : Eu n) := fun u => by
      have hwr : writtenInExtChartAt (𝓡 n) (𝓡 n) (ψ w₀) c =ᶠ[𝓝 (c (ψ w₀))] id := by
        filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source (Eu n) (ψ w₀)))] with z hz
        simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id]
        exact c.right_inv hz
      rw [mfderiv, ite_eq_left hd_c]
      have hr : range (𝓡 n) = univ := Set.range_id
      rw [hr, fderivWithin_univ]
      have hwr' : writtenInExtChartAt (𝓡 n) (𝓡 n) (ψ w₀) c =ᶠ[𝓝 (extChartAt (𝓡 n) (ψ w₀) (ψ w₀))] id := hwr
      rw [hwr'.fderiv_eq, fderiv_id]; rfl
    intro a b hab
    have h1 : fderiv ℝ f w₀ a = mfderiv (𝓡 n) (𝓡 n) c (ψ w₀) (mfderiv (𝓡 n) (𝓡 n) ψ w₀ a) :=
      congrArg (fun T : Eu n →L[ℝ] Eu n => T a) (hfe.symm.trans hcomp)
    have h2 : fderiv ℝ f w₀ b = mfderiv (𝓡 n) (𝓡 n) c (ψ w₀) (mfderiv (𝓡 n) (𝓡 n) ψ w₀ b) :=
      congrArg (fun T : Eu n →L[ℝ] Eu n => T b) (hfe.symm.trans hcomp)
    have ha' : (mfderiv (𝓡 n) (𝓡 n) ψ w₀ a : Eu n) = fderiv ℝ f w₀ a :=
      (hc_id (mfderiv (𝓡 n) (𝓡 n) ψ w₀ a)).symm.trans h1.symm
    have hb' : (mfderiv (𝓡 n) (𝓡 n) ψ w₀ b : Eu n) = fderiv ℝ f w₀ b :=
      (hc_id (mfderiv (𝓡 n) (𝓡 n) ψ w₀ b)).symm.trans h2.symm
    exact hψ_inj w₀ (by change (mfderiv (𝓡 n) (𝓡 n) ψ w₀ a : Eu n) = (mfderiv (𝓡 n) (𝓡 n) ψ w₀ b : Eu n); rw [ha', hb', hab])
  have hf_bij : Function.Bijective (fderiv ℝ f w₀) :=
    ⟨hf_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ f w₀).toLinearMap) hf_inj⟩
  let f' : Eu n ≃L[ℝ] Eu n := (LinearEquiv.ofBijective (fderiv ℝ f w₀).toLinearMap hf_bij).toContinuousLinearEquiv
  have hf_has : HasFDerivAt f (f' : Eu n →L[ℝ] Eu n) w₀ :=
    (hf_cd.differentiableAt (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
  have hloc_inv_cd : ContDiffAt ℝ ∞ (hf_cd.localInverse hf_has (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)) (f w₀) :=
    hf_cd.to_localInverse hf_has (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
  have hhas : HasStrictFDerivAt f (f' : Eu n →L[ℝ] Eu n) w₀ :=
    hf_cd.hasStrictFDerivAt' hf_has (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
  have hloc_left : ∀ᶠ w in 𝓝 w₀,
      hf_cd.localInverse hf_has (by norm_num : (∞ : WithTop ℕ∞) ≠ 0) (f w) = w :=
    hhas.eventually_left_inverse
  obtain ⟨U, hU_sub, hU_open, hw₀_U⟩ := mem_nhds_iff.mp hloc_left
  have hopen_im : IsOpen (ψ '' U) := hψ_emb.isOpenMap U hU_open
  have hmem_im : ψ w₀ ∈ ψ '' U := ⟨w₀, hw₀_U, rfl⟩
  have hcomp_cd : ContMDiffAt (𝓡 n) (𝓡 n) ∞
      ((hf_cd.localInverse hf_has (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)) ∘ c) (ψ w₀) :=
    hloc_inv_cd.contMDiffAt.comp (ψ w₀)
      (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (mem_chart_source (Eu n) (ψ w₀))))
  refine (hcomp_cd.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hopen_im.mem_nhds hmem_im] with y hy
  rcases hy with ⟨w, hw, rfl⟩
  rw [Function.leftInverse_invFun hψ_emb.injective w]
  exact (hU_sub hw).symm

theorem contMDiffOn_blowupMap {ψ : Eu n → M}
    (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w)) (ρ : ℝ) :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ (blowupMap ψ ρ) (range ψ) := by
  have hsmul : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun z : Eu n => ρ⁻¹ • z) :=
    (contDiff_id.const_smul ρ⁻¹ : ContDiff ℝ ∞ fun z : Eu n => ρ⁻¹ • z).contMDiff
  exact (TorusN.contMDiff_torusExp n).comp_contMDiffOn
    (hsmul.comp_contMDiffOn (contMDiffOn_invFun_of_openEmbedding hψ hψ_emb hψ_inj))

theorem mfderiv_blowupInv_comp_blowupMap {ψ : Eu n → M}
    (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ) {y : M} (hy : y ∈ blowupBallM ψ ρ) (u : TangentSpace (𝓡 n) y) :
    (mfderiv (𝓡 n) (𝓡 n) (blowupInv ψ ρ) (blowupMap ψ ρ y)
      (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) y u) : Eu n) = (u : Eu n) := by
  have hopenM : IsOpen (blowupBallM ψ ρ) := hψ_emb.isOpenMap _ Metric.isOpen_ball
  have hsubR : blowupBallM ψ ρ ⊆ range ψ := by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
  have hopenT : blowupMap ψ ρ y ∈ TorusN.torusOpen n := by
    rcases blowupMap_mem_blowupBallT hψ_emb.injective hρ hy with ⟨z, hz, hz_eq⟩
    rw [← hz_eq]
    exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
  have hd1 : MDifferentiableAt (𝓡 n) (𝓡 n) (blowupInv ψ ρ) (blowupMap ψ ρ y) :=
    ((contMDiffOn_blowupInv hψ ρ).contMDiffAt ((TorusN.isOpen_torusOpen n).mem_nhds hopenT)).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt (𝓡 n) (𝓡 n) (blowupMap ψ ρ) y :=
    ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).contMDiffAt
      (hψ_emb.isOpen_range.mem_nhds (hsubR hy))).mdifferentiableAt (by simp)
  have hc := mfderiv_comp y hd1 hd2
  have hpt : (blowupInv ψ ρ ∘ blowupMap ψ ρ) y = y := blowupInv_blowupMap hψ_emb.injective hρ hy
  have hd_id : MDifferentiableAt (𝓡 n) (𝓡 n) (blowupInv ψ ρ ∘ blowupMap ψ ρ) y := hd1.comp y hd2
  have hwr : writtenInExtChartAt (𝓡 n) (𝓡 n) y (blowupInv ψ ρ ∘ blowupMap ψ ρ) =ᶠ[𝓝 (extChartAt (𝓡 n) y y)] id := by
    let c := extChartAt (𝓡 n) y
    have hcont : ContinuousAt c.symm (c y) :=
      (continuousOn_extChartAt_symm y).continuousAt (extChartAt_target_mem_nhds y)
    have hmap : c.symm (c y) = y := c.left_inv (mem_extChartAt_source y)
    have hev : ∀ᶠ x in 𝓝 y, blowupInv ψ ρ (blowupMap ψ ρ x) = x := by
      filter_upwards [hopenM.mem_nhds hy] with x hx; exact blowupInv_blowupMap hψ_emb.injective hρ hx
    filter_upwards [hcont.tendsto.eventually (by rw [hmap]; exact hev), extChartAt_target_mem_nhds y] with z hz hzt
    change extChartAt (𝓡 n) ((blowupInv ψ ρ ∘ blowupMap ψ ρ) y) ((blowupInv ψ ρ ∘ blowupMap ψ ρ) (c.symm z)) = z
    rw [hpt]
    change c (blowupInv ψ ρ (blowupMap ψ ρ (c.symm z))) = z
    rw [hz]
    exact c.right_inv hzt
  have h1 : (mfderiv (𝓡 n) (𝓡 n) (blowupInv ψ ρ) (blowupMap ψ ρ y)
      (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) y u) : Eu n) =
      (mfderiv (𝓡 n) (𝓡 n) (blowupInv ψ ρ ∘ blowupMap ψ ρ) y u : Eu n) :=
    congrArg (fun T : TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) (blowupInv ψ ρ (blowupMap ψ ρ y)) => (T u : Eu n)) hc.symm
  rw [h1, mfderiv, ite_eq_left hd_id]
  have hr : range (𝓡 n) = univ := Set.range_id
  rw [hr, fderivWithin_univ, hwr.fderiv_eq, fderiv_id]
  rfl

theorem mfderiv_blowupMap_injective {ψ : Eu n → M}
    (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ) {y : M} (hy : y ∈ blowupBallM ψ ρ) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) y) := by
  intro a b hab
  have ha := mfderiv_blowupInv_comp_blowupMap hψ hψ_emb hψ_inj hρ hy a
  have hb := mfderiv_blowupInv_comp_blowupMap hψ hψ_emb hψ_inj hρ hy b
  change (a : Eu n) = (b : Eu n)
  rw [← ha, ← hb, hab]

/-- Exact homothety identity: `blowupInv ψ ρ` pulls `g` back to `ρ^2 • rescaledTorusMetric g ψ hψ ρ`
on `blowupBallT n`! -/
theorem rescaledTorusMetric_homothety (g : SymTensor n M)
    {ψ : Eu n → M} (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (ρ : ℝ) {p : TorusN.toClosedManifold n} (hp : p ∈ blowupBallT n)
    (u v : TangentSpace (𝓡 n) p) :
    g.1 (blowupInv ψ ρ p)
      (mfderiv (𝓡 n) (𝓡 n) (blowupInv ψ ρ) p u)
      (mfderiv (𝓡 n) (𝓡 n) (blowupInv ψ ρ) p v) =
    ρ ^ 2 * (rescaledTorusMetric g ψ hψ ρ).1 p u v := by
  rcases hp with ⟨z, hz, rfl⟩
  have hz_cl : z ∈ Metric.closedBall (0 : Eu n) (9 / 2) := Metric.ball_subset_closedBall hz
  have hz6 : z ∈ Metric.ball (0 : Eu n) 6 := Metric.ball_subset_ball (by norm_num) hz
  have hopen : TorusN.torusExp n z ∈ TorusN.torusOpen n := TorusN.torusExp_mem_torusOpen hz6
  have hlog : TorusN.torusLog n (TorusN.torusExp n z) = z := TorusN.torusLog_torusExp hz6
  have hd_log : MDifferentiableAt (𝓡 n) (𝓡 n) (TorusN.torusLog n) (TorusN.torusExp n z) :=
    ((TorusN.contMDiffOn_torusLog n).contMDiffAt ((TorusN.isOpen_torusOpen n).mem_nhds hopen)).mdifferentiableAt (by simp)
  have hd_smul : MDifferentiableAt (𝓡 n) (𝓡 n) (fun w : Eu n => ρ • w) z :=
    (contDiff_id.const_smul ρ : ContDiff ℝ ∞ fun w : Eu n => ρ • w).contMDiff.mdifferentiable
      (by norm_num : (∞ : WithTop ℕ∞) ≠ 0) z
  have hd_ψ : MDifferentiableAt (𝓡 n) (𝓡 n) ψ (ρ • z) := hψ.mdifferentiable (by simp) (ρ • z)
  have hsmul_d : mfderiv (𝓡 n) (𝓡 n) (fun w : Eu n => ρ • w) z =
      ρ • ContinuousLinearMap.id ℝ (Eu n) := by
    have hf : HasFDerivAt (fun w : Eu n => ρ • w) (ρ • ContinuousLinearMap.id ℝ (Eu n)) z :=
      (hasFDerivAt_id z).const_smul ρ
    rw [mfderiv_eu hf.differentiableAt, hf.fderiv]
  have hchain : ∀ w : TangentSpace (𝓡 n) (TorusN.torusExp n z),
      (mfderiv (𝓡 n) (𝓡 n) (blowupInv ψ ρ) (TorusN.torusExp n z) w : Eu n) =
        ρ • (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • z) (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (TorusN.torusExp n z) w) : Eu n) := by
    intro w
    have h1 := mfderiv_comp (TorusN.torusExp n z)
      (by rw [hlog]; exact hd_ψ.comp z hd_smul) hd_log
    have h2 := mfderiv_comp z hd_ψ hd_smul
    rw [hsmul_d] at h2
    have hfun : blowupInv ψ ρ = (ψ ∘ fun w : Eu n => ρ • w) ∘ TorusN.torusLog n := rfl
    have h3 : (mfderiv (𝓡 n) (𝓡 n) (blowupInv ψ ρ) (TorusN.torusExp n z) w : Eu n) =
        (mfderiv (𝓡 n) (𝓡 n) (ψ ∘ fun w : Eu n => ρ • w) (TorusN.torusLog n (TorusN.torusExp n z))
          (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (TorusN.torusExp n z) w) : Eu n) := by
      rw [hfun, h1]; rfl
    rw [h3]
    have haux : ∀ (y : Eu n) (hy : y = z) (a : Eu n),
        (mfderiv (𝓡 n) (𝓡 n) (ψ ∘ fun w : Eu n => ρ • w) y a : Eu n) =
        (mfderiv (𝓡 n) (𝓡 n) (ψ ∘ fun w : Eu n => ρ • w) z a : Eu n) := by rintro _ rfl _; rfl
    rw [haux (TorusN.torusLog n (TorusN.torusExp n z)) hlog (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (TorusN.torusExp n z) w), h2]
    let v_log : TangentSpace (𝓡 n) (ρ • z) := mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (TorusN.torusExp n z) w
    change (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • z) (ρ • v_log) : Eu n) = ρ • (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • z) v_log : Eu n)
    rw [map_smul]
  have hχ1 : torusCutoff n (TorusN.torusExp n z) = 1 := torusCutoff_eq_one hz_cl
  change g.1 (ψ (ρ • TorusN.torusLog n (TorusN.torusExp n z))) _ _ =
    ρ ^ 2 * rescaledTorusForm g ψ ρ (TorusN.torusExp n z) u v
  rw [rescaledTorusForm_apply, if_pos hopen, hχ1, sub_self, zero_mul, add_zero, one_mul]
  have haux_g : ∀ (w : Eu n) (hw : w = z)
      (a b : TangentSpace (𝓡 n) (ψ (ρ • w)))
      (a' b' : TangentSpace (𝓡 n) (ψ (ρ • z))),
      (a : Eu n) = ρ • (a' : Eu n) → (b : Eu n) = ρ • (b' : Eu n) →
      g.1 (ψ (ρ • w)) a b = ρ ^ 2 * g.1 (ψ (ρ • z)) a' b' := by
    rintro _ rfl a b a' b' ha hb
    have ha' : a = ρ • a' := ha
    have hb' : b = ρ • b' := hb
    rw [ha', hb', map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have h1 := haux_g (TorusN.torusLog n (TorusN.torusExp n z)) hlog
    (mfderiv (𝓡 n) (𝓡 n) (blowupInv ψ ρ) (TorusN.torusExp n z) u)
    (mfderiv (𝓡 n) (𝓡 n) (blowupInv ψ ρ) (TorusN.torusExp n z) v)
    (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • z) (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (TorusN.torusExp n z) u))
    (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • z) (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (TorusN.torusExp n z) v))
    (hchain u) (hchain v)
  rw [h1]
  have haux2 : ∀ (w : Eu n) (hw : w = z),
      g.1 (ψ (ρ • z)) (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • z) (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (TorusN.torusExp n z) u))
        (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • z) (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (TorusN.torusExp n z) v)) =
      g.1 (ψ (ρ • w)) (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • w) (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (TorusN.torusExp n z) u))
        (mfderiv (𝓡 n) (𝓡 n) ψ (ρ • w) (mfderiv (𝓡 n) (𝓡 n) (TorusN.torusLog n) (TorusN.torusExp n z) v)) := by
    rintro _ rfl; rfl
  rw [haux2 (TorusN.torusLog n (TorusN.torusExp n z)) hlog]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- `blowupPlane ψ ρ` is continuous on `Plane.pt ⁻¹' blowupBallM ψ ρ`! -/
theorem continuousOn_blowupPlane {ψ : Eu n → M}
    (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (blowupPlane ψ ρ) (Plane.pt ⁻¹' blowupBallM ψ ρ) := by
  let A_T := canonicalAmbient (TorusN.toClosedManifold n)
  let A_M := canonicalAmbient M
  have hopenM : IsOpen (blowupBallM ψ ρ) := hψ_emb.isOpenMap _ Metric.isOpen_ball
  have hsubR : blowupBallM ψ ρ ⊆ range ψ := by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
  rw [continuousOn_iff_continuous_domRestrict]
  change @Continuous (Plane.pt ⁻¹' blowupBallM ψ ρ) (Plane n (TorusN.toClosedManifold n)) _
    (⨅ (N : ℕ) (e : EuclideanEmbedding n (TorusN.toClosedManifold n) N),
      TopologicalSpace.induced
        (fun Q : Plane n (TorusN.toClosedManifold n) => (e.1 Q.pt, (e.image Q).starProjection)) inferInstance)
    (fun P => blowupPlane ψ ρ P.1)
  refine continuous_iInf_rng.2 fun N => continuous_iInf_rng.2 fun e =>
    continuous_induced_rng.2 ?_
  rw [continuous_iff_continuousAt]
  intro ⟨P₀, hP₀⟩
  have hmap_cont : ContinuousAt (fun P : Plane n M => e.1 (blowupMap ψ ρ P.pt)) P₀ :=
    (e.2.1.continuous.continuousAt.comp
      (((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).continuousOn.continuousAt
        (hψ_emb.isOpen_range.mem_nhds (hsubR hP₀))))).comp continuous_plane_pt.continuousAt
  -- For the tangent plane projection, lift `e.1 ∘ blowupMap ψ ρ` to `A_M.O ∩ A_M.ρ ⁻¹' blowupBallM ψ ρ`:
  let U_amb : Set (Eu A_M.N) := A_M.O ∩ A_M.ρ ⁻¹' blowupBallM ψ ρ
  have hU_amb_open : IsOpen U_amb := A_M.smooth.continuousOn.isOpen_inter_preimage A_M.isOpen hopenM
  have hx₀_amb : A_M.e.1 P₀.pt ∈ U_amb :=
    ⟨A_M.subset_O (A_M.range_subset ⟨P₀.pt, rfl⟩), by simpa [A_M.retract] using hP₀⟩
  let G_amb : Eu A_M.N → Eu N := fun z => e.1 (blowupMap ψ ρ (A_M.ρ z))
  have hG_cd : ContDiffOn ℝ ∞ G_amb U_amb := by
    have hmd : ContMDiffOn (𝓡 A_M.N) (𝓡 N) ∞ G_amb U_amb :=
      e.2.1.comp_contMDiffOn
        ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).comp
          (A_M.smooth.mono inter_subset_left) fun z hz => hsubR hz.2)
    exact (contMDiffOn_iff_contDiffOn (f := G_amb)).1 hmd
  have hDG_cont : ContinuousAt (fderiv ℝ G_amb) (A_M.e.1 P₀.pt) := by
    have h1 := (hG_cd.continuousOn_fderivWithin hU_amb_open.uniqueDiffOn (by simp)).continuousAt
      (hU_amb_open.mem_nhds hx₀_amb)
    refine h1.congr ?_
    filter_upwards [hU_amb_open.mem_nhds hx₀_amb] with z hz
    exact fderivWithin_of_isOpen hU_amb_open hz
  -- For every `P` with `P.pt ∈ blowupBallM ψ ρ`, `e.image (blowupPlane ψ ρ P)` is the range of
  -- `(fderiv ℝ G_amb (A_M.e.1 P.pt)) ∘ (A_M.e.image P).starProjection`!
  -- Using an orthonormal basis of `A_M.e.image P₀`, we get a continuous family of full-rank linear maps
  -- `B(P) : Eu d →L[ℝ] Eu N` near `P₀` whose range is `e.image (blowupPlane ψ ρ P)`!
  let d := Module.finrank ℝ P₀.dir
  let b₀ := stdOrthonormalBasis ℝ (A_M.e.image P₀)
  have hfin_P0 : Module.finrank ℝ (A_M.e.image P₀) = d := by
    have h1 : A_M.e.image P₀ =
        LinearMap.range ((mfderiv (𝓡 n) (𝓡 A_M.N) A_M.e.1 P₀.pt).toLinearMap.domRestrict P₀.dir) := by
      ext w
      simp only [EuclideanEmbedding.image, Submodule.mem_map, LinearMap.mem_range,
        LinearMap.domRestrict_apply]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩, fun ⟨⟨a, ha⟩, h⟩ => ⟨a, ha, h⟩⟩
    rw [h1]
    exact LinearMap.finrank_range_of_inj
      (f := (mfderiv (𝓡 n) (𝓡 A_M.N) A_M.e.1 P₀.pt).toLinearMap.domRestrict P₀.dir)
      (fun a b hab => Subtype.ext (A_M.e.2.2.2 P₀.pt (by simpa using hab)))
  let e_d : Eu d →L[ℝ] Eu A_M.N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => ∑ i : Fin d, v.ofLp i •
          ((b₀ (i.cast hfin_P0.symm) : A_M.e.image P₀) : Eu A_M.N)
        map_add' := fun u v => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          change (u.ofLp i + v.ofLp i) • _ = _; rw [add_smul]
        map_smul' := fun c u => by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change (c * u.ofLp i) • _ = _; rw [mul_smul]; rfl }
  let L_P : Plane n M → (Eu d →L[ℝ] Eu N) := fun P =>
    ((fderiv ℝ G_amb (A_M.e.1 P.pt)).comp (A_M.e.image P).starProjection).comp e_d
  have hL_cont : ContinuousAt L_P P₀ := by
    have hpt_emb : Continuous (fun P : Plane n M => (A_M.e.1 P.pt, (A_M.e.image P).starProjection)) :=
      continuous_planeEmbed A_M
    have h1 : ContinuousAt (fun P : Plane n M => fderiv ℝ G_amb (A_M.e.1 P.pt)) P₀ :=
      hDG_cont.comp (f := fun P : Plane n M => A_M.e.1 P.pt) (continuous_fst.comp hpt_emb).continuousAt
    have h2 : ContinuousAt (fun P : Plane n M => (A_M.e.image P).starProjection) P₀ :=
      (continuous_snd.comp hpt_emb).continuousAt
    exact (h1.clm_comp h2).clm_comp continuousAt_const
  -- Show `fderiv ℝ G_amb (A_M.e.1 P.pt) (de_P u) = d(e ∘ blowupMap)_P u` for `P.pt ∈ blowupBallM ψ ρ`!
  have hDG_eq : ∀ P : Plane n M, P.pt ∈ blowupBallM ψ ρ → ∀ u : TangentSpace (𝓡 n) P.pt,
      fderiv ℝ G_amb (A_M.e.1 P.pt) (mfderiv (𝓡 n) (𝓡 A_M.N) A_M.e.1 P.pt u) =
        mfderiv (𝓡 n) (𝓡 N) e.1 (blowupMap ψ ρ P.pt)
          (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt u) := by
    intro P hP u
    have hP_amb : A_M.e.1 P.pt ∈ U_amb :=
      ⟨A_M.subset_O (A_M.range_subset ⟨P.pt, rfl⟩), by simpa [A_M.retract] using hP⟩
    have hd_G : MDifferentiableAt (𝓡 A_M.N) (𝓡 N) G_amb (A_M.e.1 P.pt) :=
      ((hG_cd.contDiffAt (hU_amb_open.mem_nhds hP_amb)).differentiableAt (by simp)).mdifferentiableAt
    have hd_eM : MDifferentiableAt (𝓡 n) (𝓡 A_M.N) A_M.e.1 P.pt := A_M.e.2.1.mdifferentiable (by simp) P.pt
    have hd_b : MDifferentiableAt (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt :=
      ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).contMDiffAt
        (hψ_emb.isOpen_range.mem_nhds (hsubR hP))).mdifferentiableAt (by simp)
    have hd_eT : MDifferentiableAt (𝓡 n) (𝓡 N) e.1 (blowupMap ψ ρ P.pt) :=
      e.2.1.mdifferentiable (by simp) _
    have h1 := mfderiv_comp P.pt hd_G hd_eM
    have h2 := mfderiv_comp P.pt hd_eT hd_b
    have hfun : G_amb ∘ A_M.e.1 = e.1 ∘ blowupMap ψ ρ := by
      funext x; simp [G_amb, A_M.retract]
    rw [hfun] at h1
    have hfe : mfderiv (𝓡 A_M.N) (𝓡 N) G_amb (A_M.e.1 P.pt) = fderiv ℝ G_amb (A_M.e.1 P.pt) :=
      mfderiv_eu ((hG_cd.contDiffAt (hU_amb_open.mem_nhds hP_amb)).differentiableAt (by simp))
    have h3 : (mfderiv (𝓡 A_M.N) (𝓡 N) G_amb (A_M.e.1 P.pt) (mfderiv (𝓡 n) (𝓡 A_M.N) A_M.e.1 P.pt u) : Eu N) =
        (mfderiv (𝓡 n) (𝓡 N) e.1 (blowupMap ψ ρ P.pt) (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt u) : Eu N) :=
      congrArg (fun T : TangentSpace (𝓡 n) P.pt →L[ℝ] Eu N => T u) (h1.symm.trans h2)
    rwa [hfe] at h3
  have hL₀_inj : Function.Injective (L_P P₀) := by
    intro u v huv
    have hmem : e_d (u - v) ∈ A_M.e.image P₀ := by
      change ∑ i : Fin d, (u - v).ofLp i • _ ∈ A_M.e.image P₀
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b₀ _).2
    have hfix : (A_M.e.image P₀).starProjection (e_d (u - v)) = e_d (u - v) :=
      Submodule.starProjection_eq_self_iff.mpr hmem
    have hzero : fderiv ℝ G_amb (A_M.e.1 P₀.pt) (e_d (u - v)) = 0 := by
      have h1 : L_P P₀ (u - v) = 0 := by rw [map_sub, huv, sub_self]
      change fderiv ℝ G_amb (A_M.e.1 P₀.pt) ((A_M.e.image P₀).starProjection (e_d (u - v))) = 0 at h1
      rwa [hfix] at h1
    rcases hmem with ⟨w, _, hw⟩
    have hw' : mfderiv (𝓡 n) (𝓡 A_M.N) A_M.e.1 P₀.pt w = e_d (u - v) := hw
    rw [← hw', hDG_eq P₀ hP₀ w] at hzero
    have hw0 : mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P₀.pt w = 0 :=
      e.2.2.2 (blowupMap ψ ρ P₀.pt) (by rw [hzero, map_zero]; rfl)
    have hw_zero : w = 0 := by
      have h1 := mfderiv_blowupInv_comp_blowupMap hψ hψ_emb hψ_inj hρ hP₀ w
      rw [hw0, map_zero] at h1
      exact h1.symm
    have hed0 : e_d (u - v) = 0 := by rw [← hw', hw_zero, map_zero]; rfl
    -- Since `b₀` is orthonormal, `e_d` is injective!
    ext i
    have hinner := congrArg (fun z : Eu A_M.N => inner ℝ (b₀ (i.cast hfin_P0.symm) : Eu A_M.N) z) hed0
    simp only [e_d, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      inner_sum, inner_smul_right, inner_zero_right] at hinner
    have horth : ∀ j : Fin d, inner ℝ (b₀ (i.cast hfin_P0.symm) : Eu A_M.N) (b₀ (j.cast hfin_P0.symm) : Eu A_M.N) =
        if j = i then 1 else 0 := fun j => by
      have h1 : inner ℝ (b₀ (i.cast hfin_P0.symm) : Eu A_M.N) (b₀ (j.cast hfin_P0.symm) : Eu A_M.N) =
          if i.cast hfin_P0.symm = j.cast hfin_P0.symm then 1 else 0 :=
        orthonormal_iff_ite.mp b₀.orthonormal (i.cast hfin_P0.symm) (j.cast hfin_P0.symm)
      rw [h1]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : (i.cast hfin_P0.symm : Fin (Module.finrank ℝ (A_M.e.image P₀))) ≠ j.cast hfin_P0.symm :=
          fun h => hji (Fin.ext (congrArg Fin.val h).symm)
        simp [hji, hne]
    simp_rw [horth] at hinner
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hinner
    exact sub_eq_zero.mp hinner
  -- For `P` close to `P₀`, `finrank (P.dir) = d` (`Plane` topology makes `starProjection` continuous,
  -- so `tr(starProjection) = finrank` is locally constant!), hence `range (L_P P) = e.image (blowupPlane ψ ρ P)`!
  have hnb_finrank : ∀ᶠ P : Plane n M in 𝓝 P₀, Module.finrank ℝ P.dir = d :=
    (isOpen_finrank_eq M d).mem_nhds rfl
  have hnb_inj : ∀ᶠ P : Plane n M in 𝓝 P₀, Function.Injective (L_P P) := by
    -- `L_P P` is injective iff `IsUnit ((L_P P).adjoint.comp (L_P P))` (open condition!)
    have hu : IsUnit ((L_P P₀).adjoint.comp (L_P P₀)) := by
      rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot]
      change ((L_P P₀).adjoint.comp (L_P P₀)).ker = ⊥
      rw [ContinuousLinearMap.ker_adjoint_comp_self]
      exact LinearMap.ker_eq_bot.mpr hL₀_inj
    have hcont_g : ContinuousAt (fun P => (L_P P).adjoint.comp (L_P P)) P₀ :=
      (ContinuousLinearMap.adjoint.continuous.continuousAt.comp hL_cont).clm_comp hL_cont
    filter_upwards [hcont_g (Units.isOpen.mem_nhds hu)] with P hP
    have hker : ((L_P P).adjoint.comp (L_P P)).ker = ⊥ :=
      (LinearMap.isUnit_iff_ker_eq_bot (f := ((L_P P).adjoint.comp (L_P P)).toLinearMap)).mp
        (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mp hP)
    rw [ContinuousLinearMap.ker_adjoint_comp_self] at hker
    exact LinearMap.ker_eq_bot.mp hker
  have hproj_cont : ContinuousAt (fun P => (L_P P).range.starProjection) P₀ := by
    have hadj : ContinuousAt (fun P => (L_P P).adjoint) P₀ :=
      ContinuousLinearMap.adjoint.continuous.continuousAt.comp hL_cont
    have hGram : ContinuousAt (fun P => (L_P P).adjoint.comp (L_P P)) P₀ := hadj.clm_comp hL_cont
    have hu : IsUnit ((L_P P₀).adjoint.comp (L_P P₀)) := by
      rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot]
      change ((L_P P₀).adjoint.comp (L_P P₀)).ker = ⊥
      rw [ContinuousLinearMap.ker_adjoint_comp_self]
      exact LinearMap.ker_eq_bot.mpr hL₀_inj
    obtain ⟨u, hu_eq⟩ := hu
    have hinv_u : ContinuousAt (Ring.inverse : (Eu d →L[ℝ] Eu d) → (Eu d →L[ℝ] Eu d))
        ((L_P P₀).adjoint.comp (L_P P₀)) := by
      rw [← hu_eq]
      exact NormedRing.inverse_continuousAt u
    have hinv : ContinuousAt (fun P => Ring.inverse ((L_P P).adjoint.comp (L_P P))) P₀ :=
      hinv_u.comp (f := fun P => (L_P P).adjoint.comp (L_P P)) hGram
    have hcont : ContinuousAt
        (fun P => ((L_P P).comp (Ring.inverse ((L_P P).adjoint.comp (L_P P)))).comp (L_P P).adjoint) P₀ :=
      (hL_cont.clm_comp hinv).clm_comp hadj
    refine hcont.congr ?_
    filter_upwards [hGram (Units.isOpen.mem_nhds ⟨u, hu_eq⟩)] with P hP
    obtain ⟨v, hv⟩ := hP
    have hv' : (v : Eu d →L[ℝ] Eu d) = (L_P P).adjoint.comp (L_P P) := hv
    have hright : (L_P P).adjoint.comp ((L_P P).comp (Ring.inverse ((L_P P).adjoint.comp (L_P P)))) =
        ContinuousLinearMap.id ℝ (Eu d) := by
      change ((L_P P).adjoint.comp (L_P P)) * Ring.inverse ((L_P P).adjoint.comp (L_P P)) = 1
      rw [← hv', Ring.inverse_unit]
      exact congrArg (fun w : (Eu d →L[ℝ] Eu d)ˣ => (w : Eu d →L[ℝ] Eu d)) (mul_inv_cancel v)
    symm
    apply ContinuousLinearMap.ext
    intro x
    have hmem : L_P P (Ring.inverse ((L_P P).adjoint.comp (L_P P)) ((L_P P).adjoint x)) ∈ (L_P P).range :=
      ⟨_, rfl⟩
    have horth : x - L_P P (Ring.inverse ((L_P P).adjoint.comp (L_P P)) ((L_P P).adjoint x)) ∈ (L_P P).rangeᗮ := by
      rw [ContinuousLinearMap.orthogonal_range]
      change (L_P P).adjoint (x - _) = 0
      have hv1 := congrArg (fun T : Eu d →L[ℝ] Eu d => T ((L_P P).adjoint x)) hright
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv1
      rw [map_sub, hv1, sub_self]
    exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth
  have hproj_eq : ContinuousAt (fun P => (e.image (blowupPlane ψ ρ P)).starProjection) P₀ := by
    refine hproj_cont.congr ?_
    filter_upwards [(hopenM.preimage continuous_plane_pt).mem_nhds hP₀, hnb_finrank, hnb_inj] with P hPM hPrank hPinj
    congr 1
    have hsub : (L_P P).range ≤ e.image (blowupPlane ψ ρ P) := by
      rintro _ ⟨v, rfl⟩
      have hmem : (A_M.e.image P).starProjection (e_d v) ∈ A_M.e.image P := Submodule.coe_mem _
      rcases hmem with ⟨w, hw, hw_eq⟩
      have hw_eq' : mfderiv (𝓡 n) (𝓡 A_M.N) A_M.e.1 P.pt w = (A_M.e.image P).starProjection (e_d v) := hw_eq
      change fderiv ℝ G_amb (A_M.e.1 P.pt) ((A_M.e.image P).starProjection (e_d v)) ∈
        e.image (blowupPlane ψ ρ P)
      rw [← hw_eq', hDG_eq P hPM w]
      exact ⟨mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt w, ⟨w, hw, rfl⟩, rfl⟩
    have hfin1 : Module.finrank ℝ (L_P P).range = d := by
      have h1 := LinearMap.finrank_range_of_inj (f := (L_P P).toLinearMap) hPinj
      simpa using h1
    have hfin2 : Module.finrank ℝ (e.image (blowupPlane ψ ρ P)) = d := by
      have hbd : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt) :=
        mfderiv_blowupMap_injective hψ hψ_emb hψ_inj hρ hPM
      have hfin_map : ∀ {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
          [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (f : V →ₗ[ℝ] W),
          Function.Injective f → ∀ S : Submodule ℝ V, Module.finrank ℝ (S.map f) = Module.finrank ℝ S :=
        fun f hf S => by
          have h1 : S.map f = LinearMap.range (f.domRestrict S) := by
            ext w; simp [Submodule.mem_map, LinearMap.mem_range]
          rw [h1, LinearMap.finrank_range_of_inj (fun a b hab => Subtype.ext (hf (by simpa using hab)))]
      let S₁ : Submodule ℝ (TangentSpace (𝓡 n) (blowupMap ψ ρ P.pt)) :=
        P.dir.map (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt).toLinearMap
      have h1 : Module.finrank ℝ (S₁.map (mfderiv (𝓡 n) (𝓡 N) e.1 (blowupMap ψ ρ P.pt)).toLinearMap) =
          Module.finrank ℝ S₁ := hfin_map _ (e.2.2.2 _) S₁
      have h2 : Module.finrank ℝ S₁ = Module.finrank ℝ P.dir := hfin_map _ hbd P.dir
      exact (h1.trans h2).trans hPrank
    let R_sub : Submodule ℝ (Eu N) := (L_P P).range
    let E_sub : Submodule ℝ (Eu N) := e.image (blowupPlane ψ ρ P)
    exact Submodule.eq_of_le_of_finrank_eq hsub (by rw [hfin1, hfin2])
  exact (hmap_cont.prodMk hproj_eq).comp (f := Subtype.val) (continuous_subtype_val.continuousAt (x := ⟨P₀, hP₀⟩))

/-- `blowupPlane ψ ρ` is `AEMeasurable` with respect to `V.restrict (Plane.pt ⁻¹' blowupBallM ψ ρ)`. -/
theorem aemeasurable_blowupPlane {ψ : Eu n → M}
    (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ) (V : Measure (Plane n M)) :
    AEMeasurable (blowupPlane ψ ρ) (V.restrict (Plane.pt ⁻¹' blowupBallM ψ ρ)) :=
  (continuousOn_blowupPlane hψ hψ_emb hψ_inj hρ).aemeasurable
    (((hψ_emb.isOpenMap _ Metric.isOpen_ball).preimage continuous_plane_pt).measurableSet)

private theorem finrank_blowupPlane {ψ : Eu n → M}
    (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ) {P : Plane n M} (hP : P.pt ∈ blowupBallM ψ ρ) :
    Module.finrank ℝ (blowupPlane ψ ρ P).dir = Module.finrank ℝ P.dir := by
  have hbd : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt) :=
    mfderiv_blowupMap_injective hψ hψ_emb hψ_inj hρ hP
  let S : Submodule ℝ (TangentSpace (𝓡 n) (blowupMap ψ ρ P.pt)) :=
    P.dir.map (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt).toLinearMap
  change Module.finrank ℝ S = Module.finrank ℝ P.dir
  exact (LinearEquiv.ofInjective
    ((mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt).toLinearMap.domRestrict P.dir)
    (fun a b hab => Subtype.ext (hbd (by simpa using hab))) |>.trans
    (LinearEquiv.ofEq _ _ (by
      ext w; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply]
      exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩))).finrank_eq.symm

/-- `blowupVarifold m ψ ρ V` is a finite `m`-varifold whenever `V` is. -/
theorem isMVarifold_blowupVarifold {ψ : Eu n → M}
    (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ) {V : Measure (Plane n M)} (hVm : IsMVarifold m V) :
    IsMVarifold m (blowupVarifold m ψ ρ V) := by
  have hae := aemeasurable_blowupPlane hψ hψ_emb hψ_inj hρ V
  have hopenM : IsOpen (blowupBallM ψ ρ) := hψ_emb.isOpenMap _ Metric.isOpen_ball
  have hBm : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' blowupBallM ψ ρ) :=
    (hopenM.preimage continuous_plane_pt).measurableSet
  refine ⟨?_, ?_⟩
  · unfold blowupVarifold
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hae MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hVm.1 (measure_mono (subset_univ _)))
  · unfold blowupVarifold
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply_of_aemeasurable hae (measurableSet_finrank_ne_tb (TorusN.toClosedManifold n) m),
      Measure.restrict_apply' hBm]
    have hsub : (blowupPlane ψ ρ ⁻¹' {Q : Plane n (TorusN.toClosedManifold n) | Module.finrank ℝ Q.dir ≠ m}) ∩
        (Plane.pt ⁻¹' blowupBallM ψ ρ) ⊆ {P : Plane n M | Module.finrank ℝ P.dir ≠ m} := by
      rintro P ⟨h1, h2⟩
      change Module.finrank ℝ (blowupPlane ψ ρ P).dir ≠ m at h1
      rwa [finrank_blowupPlane hψ hψ_emb hψ_inj hρ h2] at h1
    rw [measure_mono_null hsub hVm.2, mul_zero]

/-- Total mass of `blowupVarifold m ψ ρ V`. -/
theorem blowupVarifold_real_univ {ψ : Eu n → M}
    (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ) (V : Measure (Plane n M)) :
    (blowupVarifold m ψ ρ V).real univ =
      ρ⁻¹ ^ m * (varifoldWeight V).real (blowupBallM ψ ρ) := by
  have hae := aemeasurable_blowupPlane hψ hψ_emb hψ_inj hρ V
  have hopenM : IsOpen (blowupBallM ψ ρ) := hψ_emb.isOpenMap _ Metric.isOpen_ball
  unfold blowupVarifold
  simp only [Measure.real, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ ρ⁻¹ ^ m)]
  rw [varifoldWeight, Measure.map_apply continuous_plane_pt.measurable hopenM.measurableSet]

/-- Integral of a continuous function against `blowupVarifold m ψ ρ V`. -/
theorem integral_blowupVarifold {ψ : Eu n → M}
    (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ) (V : Measure (Plane n M))
    (f : Plane n (TorusN.toClosedManifold n) → ℝ) (hf : Continuous f) :
    ∫ Q, f Q ∂(blowupVarifold m ψ ρ V) =
      ρ⁻¹ ^ m * ∫ P in Plane.pt ⁻¹' blowupBallM ψ ρ, f (blowupPlane ψ ρ P) ∂V := by
  have hae := aemeasurable_blowupPlane hψ hψ_emb hψ_inj hρ V
  unfold blowupVarifold
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ ρ⁻¹ ^ m), smul_eq_mul,
    integral_map hae hf.aestronglyMeasurable]

/-- Weight integral of a continuous function `φ : TorusN n → ℝ` against `varifoldWeight (blowupVarifold m ψ ρ V)`. -/
theorem integral_varifoldWeight_blowupVarifold {ψ : Eu n → M}
    (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ) {V : Measure (Plane n M)}
    (φ : TorusN.toClosedManifold n → ℝ) (hφ : Continuous φ) :
    ∫ p, φ p ∂(varifoldWeight (blowupVarifold m ψ ρ V)) =
      ρ⁻¹ ^ m * ∫ y in blowupBallM ψ ρ, φ (blowupMap ψ ρ y) ∂(varifoldWeight V) := by
  have hopenM : IsOpen (blowupBallM ψ ρ) := hψ_emb.isOpenMap _ Metric.isOpen_ball
  rw [varifoldWeight, integral_map continuous_plane_pt.measurable.aemeasurable hφ.aestronglyMeasurable]
  change ∫ Q, (φ ∘ Plane.pt) Q ∂(blowupVarifold m ψ ρ V) = _
  rw [integral_blowupVarifold hψ hψ_emb hψ_inj hρ V (φ ∘ Plane.pt) (hφ.comp continuous_plane_pt)]
  congr 1
  change ∫ P in Plane.pt ⁻¹' blowupBallM ψ ρ, φ (blowupMap ψ ρ P.pt) ∂V = _
  rw [varifoldWeight, Measure.restrict_map continuous_plane_pt.measurable hopenM.measurableSet]
  have hcomp_ae : AEStronglyMeasurable (fun y => φ (blowupMap ψ ρ y))
      ((V.restrict (Plane.pt ⁻¹' blowupBallM ψ ρ)).map Plane.pt) := by
    rw [← Measure.restrict_map continuous_plane_pt.measurable hopenM.measurableSet]
    have hsubR : blowupBallM ψ ρ ⊆ range ψ := by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
    exact (hφ.comp_continuousOn ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).continuousOn.mono hsubR)).aestronglyMeasurable
      hopenM.measurableSet
  rw [integral_map continuous_plane_pt.measurable.aemeasurable hcomp_ae]

/-- Key homothety identity for `planeJacobian`: conjugating a smooth variation `F_T` on `TorusN n`
supported inside `K_T ⊆ blowupBallT n` to `F_M` on `M` preserves `planeJacobian` IDENTICALLY! -/
theorem conjugate_variation_planeJacobian (g : SymTensor n M) (hg : g ∈ Met n M)
    {ψ : Eu n → M} (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ)
    (Φ_T : ℝ × TorusN.toClosedManifold n → TorusN.toClosedManifold n)
    (K_T : Set (TorusN.toClosedManifold n))
    (hΦ_T : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ_T)
    (hΦ_T0 : ∀ p, Φ_T (0, p) = p)
    (hK_T : IsCompact K_T) (hK_sub : K_T ⊆ blowupBallT n)
    (hΦ_Tout : ∀ s p, p ∉ K_T → Φ_T (s, p) = p) :
    ∃ (Φ_M : ℝ × M → M) (K_M : Set M) (r_s : ℝ),
      0 < r_s ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ_M ∧
      (∀ y, Φ_M (0, y) = y) ∧
      IsCompact K_M ∧ K_M = blowupInv ψ ρ '' K_T ∧
      (∀ s y, y ∉ K_M → Φ_M (s, y) = y) ∧
      ∀ (s : ℝ), |s| ≤ r_s → ∀ (P : Plane n M), P.pt ∈ blowupBallM ψ ρ →
        planeJacobian (rescaledTorusMetric g ψ hψ ρ) (fun p => Φ_T (s, p)) (blowupPlane ψ ρ P) =
          planeJacobian g (fun y => Φ_M (s, y)) P := by
  classical
  have hopenM : IsOpen (blowupBallM ψ ρ) := hψ_emb.isOpenMap _ Metric.isOpen_ball
  have hopenT : IsOpen (blowupBallT n) :=
    TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
  have hBT_open : blowupBallT n ⊆ TorusN.torusOpen n := by
    rintro _ ⟨z, hz, rfl⟩
    exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
  have hsubR : blowupBallM ψ ρ ⊆ range ψ := by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
  let K_M : Set M := blowupInv ψ ρ '' K_T
  have hK_M_comp : IsCompact K_M :=
    hK_T.image_of_continuousOn ((contMDiffOn_blowupInv hψ ρ).continuousOn.mono (hK_sub.trans hBT_open))
  have hK_M_sub : K_M ⊆ blowupBallM ψ ρ := by
    rintro _ ⟨p, hp, rfl⟩
    exact blowupInv_mem_blowupBallM hρ (hK_sub hp)
  -- Step 1: Find `δ > 0` such that `Φ_T (t, p) ∈ blowupBallT n` for all `|t| < δ` and all `p ∈ blowupBallT n`.
  have hex_δ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ p ∈ blowupBallT n, Φ_T (t, p) ∈ blowupBallT n := by
    have hcov : ∀ p : K_T, ∃ r > 0, ∃ U : Set (TorusN.toClosedManifold n), IsOpen U ∧ p.1 ∈ U ∧
        ∀ t : ℝ, |t| < r → ∀ q ∈ U, Φ_T (t, q) ∈ blowupBallT n := by
      intro p
      have hnb := (hΦ_T.continuous.continuousAt (x := (0, p.1)))
        (hopenT.mem_nhds (by rw [hΦ_T0]; exact hK_sub p.2))
      rw [Filter.mem_map, nhds_prod_eq, Filter.mem_prod_iff] at hnb
      rcases hnb with ⟨V, hV, W, hW, hVW⟩
      obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
      obtain ⟨U, hUW, hUopen, hpU⟩ := mem_nhds_iff.mp hW
      exact ⟨r, hr, U, hUopen, hpU, fun t ht q hq =>
        hVW ⟨hrV (by simpa [Metric.mem_ball, Real.dist_eq] using ht), hUW hq⟩⟩
    choose r hr U hUopen hpU hU_good using hcov
    obtain ⟨F, hF_cov⟩ := hK_T.elim_finite_subcover U hUopen
      fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩
    by_cases hFne : F.Nonempty
    · let δ : ℝ := F.inf' hFne r
      have hδ : 0 < δ := (Finset.lt_inf'_iff hFne).mpr fun p _ => hr p
      refine ⟨δ, hδ, fun t ht p hp => ?_⟩
      by_cases hpK : p ∈ K_T
      · obtain ⟨q, hqF, hqU⟩ := mem_iUnion₂.mp (hF_cov hpK)
        exact hU_good q t (ht.trans_le (Finset.inf'_le r hqF)) p hqU
      · rwa [hΦ_Tout t p hpK]
    · refine ⟨1, one_pos, fun t _ p hp => ?_⟩
      have hpK : p ∉ K_T := fun h => by
        obtain ⟨q, hqF, _⟩ := mem_iUnion₂.mp (hF_cov h)
        exact hFne ⟨q, hqF⟩
      rwa [hΦ_Tout t p hpK]
  rcases hex_δ with ⟨δ, hδ, hΦ_in⟩
  -- Step 2: Smooth time cutoff `τ(s) = s * b(s)` equal to `s` on `|s| ≤ δ/2` and `|τ(s)| < δ` everywhere!
  let b_s : ContDiffBump (0 : ℝ) := ⟨δ / 2, 3 * δ / 4, by linarith, by linarith⟩
  let τ : ℝ → ℝ := fun s => s * b_s s
  have hτ_cd : ContDiff ℝ ∞ τ := contDiff_id.mul b_s.contDiff
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ_id : ∀ s : ℝ, |s| ≤ δ / 2 → τ s = s := fun s hs => by
    have h1 : b_s s = 1 := b_s.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs)
    simp [τ, h1]
  have hτ_lt : ∀ s : ℝ, |τ s| < δ := fun s => by
    by_cases hs : |s| < 3 * δ / 4
    · rw [abs_mul, abs_of_nonneg b_s.nonneg]
      calc |s| * b_s s ≤ |s| * 1 := mul_le_mul_of_nonneg_left b_s.le_one (abs_nonneg s)
        _ = |s| := mul_one _
        _ < δ := by linarith
    · push Not at hs
      have h0 : b_s s = 0 := b_s.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
      simp [τ, h0, hδ]
  -- Step 3: Define `Φ_M (s, y) := if y ∈ blowupBallM ψ ρ then blowupInv ψ ρ (Φ_T (τ s, blowupMap ψ ρ y)) else y`!
  let Φ_M : ℝ × M → M := fun sy =>
    if sy.2 ∈ blowupBallM ψ ρ then blowupInv ψ ρ (Φ_T (τ sy.1, blowupMap ψ ρ sy.2)) else sy.2
  have hΦ_M0 : ∀ y, Φ_M (0, y) = y := fun y => by
    dsimp only [Φ_M]; split_ifs with hy
    · rw [hτ0, hΦ_T0, blowupInv_blowupMap hψ_emb.injective hρ hy]
    · rfl
  have hΦ_Mout : ∀ s y, y ∉ K_M → Φ_M (s, y) = y := fun s y hy => by
    dsimp only [Φ_M]; split_ifs with hyB
    · have hnotK : blowupMap ψ ρ y ∉ K_T := fun hmem =>
        hy ⟨blowupMap ψ ρ y, hmem, blowupInv_blowupMap hψ_emb.injective hρ hyB⟩
      rw [hΦ_Tout (τ s) _ hnotK, blowupInv_blowupMap hψ_emb.injective hρ hyB]
    · rfl
  have hΦ_M_sm : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ_M := by
    intro ⟨s₀, y₀⟩
    by_cases hy₀ : y₀ ∈ blowupBallM ψ ρ
    · have hnb : ∀ᶠ sy : ℝ × M in 𝓝 (s₀, y₀), sy.2 ∈ blowupBallM ψ ρ :=
        continuousAt_snd (hopenM.mem_nhds hy₀)
      have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) ∞
          (fun sy : ℝ × M => (τ sy.1, blowupMap ψ ρ sy.2)) (s₀, y₀) := by
        have ha : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ (fun sy : ℝ × M => τ sy.1) (s₀, y₀) :=
          ContMDiffAt.comp (s₀, y₀) hτ_cd.contMDiff.contMDiffAt contMDiffAt_fst
        have hb : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun sy : ℝ × M => blowupMap ψ ρ sy.2) (s₀, y₀) := by
          change ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ (blowupMap ψ ρ ∘ Prod.snd) (s₀, y₀)
          exact ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).contMDiffAt
            (hψ_emb.isOpen_range.mem_nhds (hsubR hy₀))).comp (s₀, y₀) contMDiffAt_snd
        exact ha.prodMk hb
      have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
          (fun sy : ℝ × M => Φ_T (τ sy.1, blowupMap ψ ρ sy.2)) (s₀, y₀) :=
        ContMDiffAt.comp (s₀, y₀) hΦ_T.contMDiffAt h1
      have hmemT : Φ_T (τ s₀, blowupMap ψ ρ y₀) ∈ TorusN.torusOpen n :=
        hBT_open (hΦ_in (τ s₀) (hτ_lt s₀) (blowupMap ψ ρ y₀) (blowupMap_mem_blowupBallT hψ_emb.injective hρ hy₀))
      have h3 : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
          (fun sy : ℝ × M => blowupInv ψ ρ (Φ_T (τ sy.1, blowupMap ψ ρ sy.2))) (s₀, y₀) := by
        change ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
          (blowupInv ψ ρ ∘ fun sy : ℝ × M => Φ_T (τ sy.1, blowupMap ψ ρ sy.2)) (s₀, y₀)
        exact ((contMDiffOn_blowupInv hψ ρ).contMDiffAt ((TorusN.isOpen_torusOpen n).mem_nhds hmemT)).comp (s₀, y₀) h2
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hnb] with sy hsy
      simp [Φ_M, hsy]
    · have hy₀_not : y₀ ∉ K_M := fun h => hy₀ (hK_M_sub h)
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd (hK_M_comp.isClosed.isOpen_compl.mem_nhds hy₀_not)] with sy hsy
      exact hΦ_Mout sy.1 sy.2 hsy
  -- Step 4: Exact `planeJacobian` equality for `|s| ≤ δ / 2` and `P.pt ∈ blowupBallM ψ ρ`!
  refine ⟨Φ_M, K_M, δ / 2, half_pos hδ, hΦ_M_sm, hΦ_M0, hK_M_comp, rfl, hΦ_Mout, ?_⟩
  intro s hs P hP
  have hτs : τ s = s := hτ_id s hs
  have hP_T : blowupMap ψ ρ P.pt ∈ blowupBallT n := blowupMap_mem_blowupBallT hψ_emb.injective hρ hP
  have hP_Fs_T : Φ_T (s, blowupMap ψ ρ P.pt) ∈ blowupBallT n :=
    hΦ_in s (by linarith [hδ]) _ hP_T
  -- Compute `mfderiv (Φ_M s) P.pt = d(blowupInv) ∘ d(Φ_T s) ∘ d(blowupMap)` pointwise in `Eu n`!
  have hchain_M : ∀ u : TangentSpace (𝓡 n) P.pt,
      (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ_M (s, y)) P.pt u : Eu n) =
        (mfderiv (𝓡 n) (𝓡 n) (blowupInv ψ ρ) (Φ_T (s, blowupMap ψ ρ P.pt))
          (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_T (s, p)) (blowupMap ψ ρ P.pt)
            (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt u)) : Eu n) := fun u => by
    have hev : (fun y => Φ_M (s, y)) =ᶠ[𝓝 P.pt]
        (blowupInv ψ ρ ∘ (fun p => Φ_T (s, p)) ∘ blowupMap ψ ρ) := by
      filter_upwards [hopenM.mem_nhds hP] with y hy
      simp [Φ_M, hy, hτs]
    have hd_b : MDifferentiableAt (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt :=
      ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).contMDiffAt
        (hψ_emb.isOpen_range.mem_nhds (hsubR hP))).mdifferentiableAt (by simp)
    have hd_Φ : MDifferentiableAt (𝓡 n) (𝓡 n) (fun p => Φ_T (s, p)) (blowupMap ψ ρ P.pt) :=
      (hΦ_T.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _
    have hd_inv : MDifferentiableAt (𝓡 n) (𝓡 n) (blowupInv ψ ρ) (Φ_T (s, blowupMap ψ ρ P.pt)) :=
      ((contMDiffOn_blowupInv hψ ρ).contMDiffAt
        ((TorusN.isOpen_torusOpen n).mem_nhds (hBT_open hP_Fs_T))).mdifferentiableAt (by simp)
    have hcomp1 := mfderiv_comp P.pt (hd_inv.comp (blowupMap ψ ρ P.pt) hd_Φ) hd_b
    have hcomp2 := mfderiv_comp (blowupMap ψ ρ P.pt) hd_inv hd_Φ
    have hcast : ∀ (y₁ y₂ : M) (h : y₁ = y₂) (v : TangentSpace (𝓡 n) y₁),
        (tangentSpaceCast (𝓡 n) y₁ y₂ v : Eu n) = (v : Eu n) := by rintro _ _ rfl _; rfl
    have hev_m := congrArg (fun T : TangentSpace (𝓡 n) P.pt →L[ℝ] TangentSpace (𝓡 n) (Φ_M (s, P.pt)) => (T u : Eu n)) hev.mfderiv_eq
    change (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ_M (s, y)) P.pt u : Eu n) =
      (tangentSpaceCast (𝓡 n) _ _ (mfderiv (𝓡 n) (𝓡 n) (blowupInv ψ ρ ∘ (fun p => Φ_T (s, p)) ∘ blowupMap ψ ρ) P.pt u) : Eu n) at hev_m
    rw [hev_m, hcast _ _ (by simp [Φ_M, hP, hτs])]
    have h1 := congrArg (fun T : TangentSpace (𝓡 n) P.pt →L[ℝ] TangentSpace (𝓡 n) (blowupInv ψ ρ (Φ_T (s, blowupMap ψ ρ P.pt))) => (T u : Eu n)) hcomp1
    have h2 := congrArg (fun T : TangentSpace (𝓡 n) (blowupMap ψ ρ P.pt) →L[ℝ] TangentSpace (𝓡 n) (blowupInv ψ ρ (Φ_T (s, blowupMap ψ ρ P.pt))) =>
      (T (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt u) : Eu n)) hcomp2
    exact h1.trans h2
  -- Compare `planeJacobian` using `gram_det_div_eq` and `rescaledTorusMetric_homothety`!
  let b := Module.finBasis ℝ P.dir
  let d := Module.finrank ℝ P.dir
  let L_b := mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) P.pt
  have hLb_inj : Function.Injective L_b :=
    mfderiv_blowupMap_injective hψ hψ_emb hψ_inj hρ hP
  let e_dir : P.dir ≃ₗ[ℝ] (blowupPlane ψ ρ P).dir :=
    LinearEquiv.ofInjective (L_b.toLinearMap.domRestrict P.dir)
      (fun x y hxy => Subtype.ext (hLb_inj (by simpa using hxy)))
    |>.trans (LinearEquiv.ofEq _ _ (by
      ext w
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, blowupPlane, Submodule.mem_map]
      exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩))
  let bp : Module.Basis (Fin d) ℝ (blowupPlane ψ ρ P).dir := b.map e_dir
  let gT := rescaledTorusMetric g ψ hψ ρ
  let β₁ : LinearMap.BilinForm ℝ (blowupPlane ψ ρ P).dir :=
    LinearMap.mk₂ ℝ
      (fun x y => gT.1 (Φ_T (s, blowupMap ψ ρ P.pt))
        (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_T (s, p)) (blowupMap ψ ρ P.pt) x.1)
        (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_T (s, p)) (blowupMap ψ ρ P.pt) y.1))
      (fun x y z => by
        change gT.1 _ (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_T (s, p)) _ (x.1 + y.1)) _ = _
        rw [map_add, map_add]; rfl)
      (fun c x y => by
        change gT.1 _ (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_T (s, p)) _ (c • x.1)) _ = _
        rw [map_smul, map_smul]; rfl)
      (fun x y z => by
        change gT.1 _ _ (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_T (s, p)) _ (y.1 + z.1)) = _
        rw [map_add, map_add]; rfl)
      (fun c x y => by
        change gT.1 _ _ (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_T (s, p)) _ (c • y.1)) = _
        rw [map_smul, map_smul]; rfl)
  let β₂ : LinearMap.BilinForm ℝ (blowupPlane ψ ρ P).dir :=
    LinearMap.mk₂ ℝ (fun x y => gT.1 (blowupMap ψ ρ P.pt) x.1 y.1)
      (fun x y z => by change gT.1 _ (x.1 + y.1) z.1 = _; rw [map_add]; rfl)
      (fun c x y => by change gT.1 _ (c • x.1) y.1 = _; rw [map_smul]; rfl)
      (fun x y z => by change gT.1 _ x.1 (y.1 + z.1) = _; rw [map_add]; rfl)
      (fun c x y => by change gT.1 _ x.1 (c • y.1) = _; rw [map_smul]; rfl)
  unfold planeJacobian
  congr 1
  have hrat := gram_det_div_eq bp (Module.finBasis ℝ (blowupPlane ψ ρ P).dir) β₁ β₂
  change (Matrix.of fun i j => β₁ (Module.finBasis ℝ (blowupPlane ψ ρ P).dir i)
      (Module.finBasis ℝ (blowupPlane ψ ρ P).dir j)).det /
    (Matrix.of fun i j => β₂ (Module.finBasis ℝ (blowupPlane ψ ρ P).dir i)
      (Module.finBasis ℝ (blowupPlane ψ ρ P).dir j)).det = _
  rw [hrat]
  -- Show `gram g (Φ_M s P.pt) (d(Φ_M s) (b i)) = (ρ ^ 2) • (Matrix.of fun i j => β₁ (bp i) (bp j))`
  -- and `gram g P.pt (b i) = (ρ ^ 2) • (Matrix.of fun i j => β₂ (bp i) (bp j))`!
  have hnum : gram g (Φ_M (s, P.pt)) (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => Φ_M (s, y)) P.pt (b i).1) =
      (ρ ^ 2) • (Matrix.of fun i j : Fin d => β₁ (bp i) (bp j)) := by
    ext i j
    simp only [gram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, β₁, LinearMap.mk₂_apply]
    have hpt : Φ_M (s, P.pt) = blowupInv ψ ρ (Φ_T (s, blowupMap ψ ρ P.pt)) := by simp [Φ_M, hP, hτs]
    have hhom := rescaledTorusMetric_homothety g hψ ρ hP_Fs_T
      (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_T (s, p)) (blowupMap ψ ρ P.pt) (L_b (b i).1))
      (mfderiv (𝓡 n) (𝓡 n) (fun p => Φ_T (s, p)) (blowupMap ψ ρ P.pt) (L_b (b j).1))
    have haux : ∀ (y : M) (hy : y = blowupInv ψ ρ (Φ_T (s, blowupMap ψ ρ P.pt)))
        (u v : TangentSpace (𝓡 n) y)
        (u' v' : TangentSpace (𝓡 n) (blowupInv ψ ρ (Φ_T (s, blowupMap ψ ρ P.pt)))),
        (u : Eu n) = (u' : Eu n) → (v : Eu n) = (v' : Eu n) →
        g.1 y u v = g.1 (blowupInv ψ ρ (Φ_T (s, blowupMap ψ ρ P.pt))) u' v' := by
      rintro _ rfl u v u' v' hu hv; have hu' : u = u' := hu; have hv' : v = v' := hv; rw [hu', hv']
    rw [haux (Φ_M (s, P.pt)) hpt _ _ _ _ (hchain_M (b i).1) (hchain_M (b j).1)]
    exact hhom
  have hden : gram g P.pt (fun i => (b i).1) =
      (ρ ^ 2) • (Matrix.of fun i j : Fin d => β₂ (bp i) (bp j)) := by
    ext i j
    simp only [gram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, β₂, LinearMap.mk₂_apply]
    have hpt : P.pt = blowupInv ψ ρ (blowupMap ψ ρ P.pt) := (blowupInv_blowupMap hψ_emb.injective hρ hP).symm
    have hhom := rescaledTorusMetric_homothety g hψ ρ hP_T (L_b (b i).1) (L_b (b j).1)
    have haux : ∀ (y : M) (hy : y = blowupInv ψ ρ (blowupMap ψ ρ P.pt))
        (u v : TangentSpace (𝓡 n) y)
        (u' v' : TangentSpace (𝓡 n) (blowupInv ψ ρ (blowupMap ψ ρ P.pt))),
        (u : Eu n) = (u' : Eu n) → (v : Eu n) = (v' : Eu n) →
        g.1 y u v = g.1 (blowupInv ψ ρ (blowupMap ψ ρ P.pt)) u' v' := by
      rintro _ rfl u v u' v' hu hv; have hu' : u = u' := hu; have hv' : v = v' := hv; rw [hu', hv']
    rw [haux P.pt hpt _ _ _ _
      (mfderiv_blowupInv_comp_blowupMap hψ hψ_emb hψ_inj hρ hP (b i).1).symm
      (mfderiv_blowupInv_comp_blowupMap hψ hψ_emb hψ_inj hρ hP (b j).1).symm]
    exact hhom
  rw [hnum, hden, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin]
  have hρ_ne : (ρ ^ 2) ^ d ≠ 0 := pow_ne_zero d (pow_ne_zero 2 hρ.ne')
  rw [mul_div_mul_left _ _ hρ_ne]

/-- Stationarity transfers to `blowupVarifold`! -/
theorem isStationaryIn_blowupVarifold (g : SymTensor n M) (hg : g ∈ Met n M)
    {ψ : Eu n → M} (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ) {U_T : Set (TorusN.toClosedManifold n)}
    (hUT_sub : U_T ⊆ blowupBallT n)
    {V : Measure (Plane n M)} (hV_fin : V univ ≠ ⊤)
    (hstat : IsStationaryIn g (blowupInv ψ ρ '' U_T) V) :
    IsStationaryIn (rescaledTorusMetric g ψ hψ ρ) U_T (blowupVarifold m ψ ρ V) := by
  intro Φ_T K_T hΦ_T hΦ_T0 hK_T hK_UT hΦ_Tout
  obtain ⟨Φ_M, K_M, r_s, hr_s, hΦ_M, hΦ_M0, hK_M, hK_M_eq, hΦ_Mout, hpj⟩ :=
    conjugate_variation_planeJacobian g hg hψ hψ_emb hψ_inj hρ Φ_T K_T hΦ_T hΦ_T0 hK_T
      (hK_UT.trans hUT_sub) hΦ_Tout
  have hK_M_sub : K_M ⊆ blowupInv ψ ρ '' U_T := hK_M_eq ▸ image_mono hK_UT
  have hstat_M := hstat Φ_M K_M hΦ_M hΦ_M0 hK_M hK_M_sub hΦ_Mout
  have hopenM : IsOpen (blowupBallM ψ ρ) := hψ_emb.isOpenMap _ Metric.isOpen_ball
  have hBm : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' blowupBallM ψ ρ) :=
    (hopenM.preimage continuous_plane_pt).measurableSet
  -- For `|s| ≤ r_s`, `∫ Q, jac(Φ_T s) Q ∂(blowupVarifold V) = ρ⁻¹^m * (∫ P, jac(Φ_M s) P ∂V - V.real (blowupBallM ψ ρ)ᶜ)`!
  have hK_M_in : K_M ⊆ blowupBallM ψ ρ := by
    rw [hK_M_eq]; rintro _ ⟨p, hp, rfl⟩; exact blowupInv_mem_blowupBallM hρ (hUT_sub (hK_UT hp))
  have hjac_out : ∀ s : ℝ, ∀ P : Plane n M, P.pt ∉ blowupBallM ψ ρ →
      planeJacobian g (fun y => Φ_M (s, y)) P = 1 := fun s P hP => by
    have hnotK : P.pt ∉ K_M := fun h => hP (hK_M_in h)
    have hev : (fun y => Φ_M (s, y)) =ᶠ[𝓝 P.pt] id := by
      filter_upwards [hK_M.isClosed.isOpen_compl.mem_nhds hnotK] with y hy
      exact hΦ_Mout s y hy
    have hpt : Φ_M (s, P.pt) = P.pt := hΦ_Mout s P.pt hnotK
    have hd_f : MDifferentiableAt (𝓡 n) (𝓡 n) (fun y => Φ_M (s, y)) P.pt :=
      (hΦ_M.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) P.pt
    have hwr : writtenInExtChartAt (𝓡 n) (𝓡 n) P.pt (fun y => Φ_M (s, y)) =ᶠ[𝓝 (extChartAt (𝓡 n) P.pt P.pt)] id := by
      let c := extChartAt (𝓡 n) P.pt
      have hcont : ContinuousAt c.symm (c P.pt) :=
        (continuousOn_extChartAt_symm P.pt).continuousAt (extChartAt_target_mem_nhds P.pt)
      have hmap : c.symm (c P.pt) = P.pt := c.left_inv (mem_extChartAt_source P.pt)
      have hev1 : ∀ᶠ z in 𝓝 (c P.pt), Φ_M (s, c.symm z) = c.symm z :=
        hcont.tendsto.eventually (by rw [hmap]; exact hev)
      filter_upwards [hev1, extChartAt_target_mem_nhds P.pt] with z hz hzt
      simp only [writtenInExtChartAt, Function.comp_apply, c, hz, hpt]
      exact (extChartAt (𝓡 n) P.pt).right_inv hzt
    have h1_d : ∀ u : TangentSpace (𝓡 n) P.pt,
        (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ_M (s, y)) P.pt u : Eu n) = (u : Eu n) := fun u => by
      rw [mfderiv, ite_eq_left hd_f]
      have hr : range (𝓡 n) = univ := Set.range_id
      rw [hr, fderivWithin_univ, hwr.fderiv_eq, fderiv_id]; rfl
    have haux : ∀ (y : M) (hy : y = P.pt) (L : TangentSpace (𝓡 n) P.pt →L[ℝ] TangentSpace (𝓡 n) y),
        (∀ u, (L u : Eu n) = (u : Eu n)) →
        (gram g y fun i => L (Module.finBasis ℝ P.dir i).1) = gram g P.pt fun i => (Module.finBasis ℝ P.dir i).1 := by
      rintro _ rfl L hL; ext a b; simp only [gram, Matrix.of_apply]
      have ha : L (Module.finBasis ℝ P.dir a).1 = (Module.finBasis ℝ P.dir a).1 := hL _
      have hb : L (Module.finBasis ℝ P.dir b).1 = (Module.finBasis ℝ P.dir b).1 := hL _
      rw [ha, hb]
    unfold planeJacobian
    rw [haux _ hpt _ h1_d]
    have hpos : 0 < (gram g P.pt fun i => (Module.finBasis ℝ P.dir i).1).det :=
      det_gram_pos hg P.pt
        ((Module.finBasis ℝ P.dir).linearIndependent.map' P.dir.subtype (Submodule.ker_subtype P.dir))
    rw [div_self hpos.ne', Real.sqrt_one]
  haveI : IsFiniteMeasure V := ⟨hV_fin.lt_top⟩
  obtain ⟨δ_T, _, J₁T, J₂T, hδT, _, hJ₁T_c, hJ₂T_c, hExp_T⟩ :=
    planeJacobian_C2_expansion (rescaledTorusMetric g ψ hψ ρ)
      (rescaledTorusMetric_mem_Met g hg ψ hψ hψ_inj ρ) Φ_T hΦ_T hΦ_T0
  obtain ⟨δ_M, _, J₁M, J₂M, hδM, _, hJ₁M_c, hJ₂M_c, hExp_M⟩ :=
    planeJacobian_C2_expansion g hg Φ_M hΦ_M hΦ_M0
  -- Directly compare `J₁T (blowupPlane ψ ρ P) = J₁M P` on `blowupBallM ψ ρ` and `J₁M P = 0` outside!
  have hJ₁_eq : ∀ P : Plane n M, P.pt ∈ blowupBallM ψ ρ → J₁T (blowupPlane ψ ρ P) = J₁M P := fun P hP => by
    have hdT : HasDerivAt (fun s => planeJacobian (rescaledTorusMetric g ψ hψ ρ) (fun p => Φ_T (s, p)) (blowupPlane ψ ρ P))
        (J₁T (blowupPlane ψ ρ P)) 0 := by
      simpa using (hExp_T (Measure.dirac (blowupPlane ψ ρ P)) (by simp)).1
    have hdM : HasDerivAt (fun s => planeJacobian g (fun y => Φ_M (s, y)) P) (J₁M P) 0 := by
      simpa using (hExp_M (Measure.dirac P) (by simp)).1
    exact hdT.unique (hdM.congr_of_eventuallyEq (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_s] with s hs
      exact hpj s (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hs)) P hP))
  have hJ₁_out : ∀ P : Plane n M, P.pt ∉ blowupBallM ψ ρ → J₁M P = 0 := fun P hP => by
    have hdM : HasDerivAt (fun s => planeJacobian g (fun y => Φ_M (s, y)) P) (J₁M P) 0 := by
      simpa using (hExp_M (Measure.dirac P) (by simp)).1
    exact (hdM.congr_of_eventuallyEq (Eventually.of_forall fun s => (hjac_out s P hP).symm)).unique (hasDerivAt_const 0 1)
  have hV_zero : ∫ P, J₁M P ∂V = 0 := (hExp_M V hV_fin).1.unique hstat_M
  have hT_zero : ∫ Q, J₁T Q ∂(blowupVarifold m ψ ρ V) = 0 := by
    rw [integral_blowupVarifold hψ hψ_emb hψ_inj hρ V J₁T hJ₁T_c,
      setIntegral_congr_fun hBm fun P hP => hJ₁_eq P hP]
    have hsplit := integral_add_compl hBm
      (hJ₁M_c.integrable_of_hasCompactSupport (μ := V) (HasCompactSupport.of_compactSpace _))
    have hcompl : ∫ P in (Plane.pt ⁻¹' blowupBallM ψ ρ)ᶜ, J₁M P ∂V = 0 := by
      rw [setIntegral_congr_fun hBm.compl fun P hP => hJ₁_out P hP, integral_zero]
    rw [hcompl, add_zero] at hsplit
    rw [hsplit, hV_zero, mul_zero]
  have hW_fin : blowupVarifold m ψ ρ V univ ≠ ⊤ := by
    unfold blowupVarifold
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply_of_aemeasurable (aemeasurable_blowupPlane hψ hψ_emb hψ_inj hρ V) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hV_fin (measure_mono (subset_univ _)))
  have hd_T := (hExp_T (blowupVarifold m ψ ρ V) hW_fin).1
  rwa [hT_zero] at hd_T

/-- Stability transfers to `blowupVarifold`! -/
theorem isStableIn_blowupVarifold (g : SymTensor n M) (hg : g ∈ Met n M)
    {ψ : Eu n → M} (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ) {U_T : Set (TorusN.toClosedManifold n)}
    (hUT_sub : U_T ⊆ blowupBallT n)
    {V : Measure (Plane n M)} (hV_fin : V univ ≠ ⊤)
    (hstab : IsStableIn g (blowupInv ψ ρ '' U_T) V) :
    IsStableIn (rescaledTorusMetric g ψ hψ ρ) U_T (blowupVarifold m ψ ρ V) := by
  refine ⟨isStationaryIn_blowupVarifold g hg hψ hψ_emb hψ_inj hρ hUT_sub hV_fin hstab.1, ?_⟩
  intro Φ_T K_T hΦ_T hΦ_T0 hK_T hK_UT hΦ_Tout
  obtain ⟨Φ_M, K_M, r_s, hr_s, hΦ_M, hΦ_M0, hK_M, hK_M_eq, hΦ_Mout, hpj⟩ :=
    conjugate_variation_planeJacobian g hg hψ hψ_emb hψ_inj hρ Φ_T K_T hΦ_T hΦ_T0 hK_T
      (hK_UT.trans hUT_sub) hΦ_Tout
  have hK_M_sub : K_M ⊆ blowupInv ψ ρ '' U_T := hK_M_eq ▸ image_mono hK_UT
  obtain ⟨d₂, hd₂0, hd₂⟩ := hstab.2 Φ_M K_M hΦ_M hΦ_M0 hK_M hK_M_sub hΦ_Mout
  have hopenM : IsOpen (blowupBallM ψ ρ) := hψ_emb.isOpenMap _ Metric.isOpen_ball
  have hBm : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' blowupBallM ψ ρ) :=
    (hopenM.preimage continuous_plane_pt).measurableSet
  have hK_M_in : K_M ⊆ blowupBallM ψ ρ := by
    rw [hK_M_eq]; rintro _ ⟨p, hp, rfl⟩; exact blowupInv_mem_blowupBallM hρ (hUT_sub (hK_UT hp))
  haveI : IsFiniteMeasure V := ⟨hV_fin.lt_top⟩
  have hjac_out : ∀ s : ℝ, ∀ P : Plane n M, P.pt ∉ blowupBallM ψ ρ →
      planeJacobian g (fun y => Φ_M (s, y)) P = 1 := fun s P hP => by
    have hnotK : P.pt ∉ K_M := fun h => hP (hK_M_in h)
    have hev : (fun y => Φ_M (s, y)) =ᶠ[𝓝 P.pt] id := by
      filter_upwards [hK_M.isClosed.isOpen_compl.mem_nhds hnotK] with y hy
      exact hΦ_Mout s y hy
    have hpt : Φ_M (s, P.pt) = P.pt := hΦ_Mout s P.pt hnotK
    have hd_f : MDifferentiableAt (𝓡 n) (𝓡 n) (fun y => Φ_M (s, y)) P.pt :=
      (hΦ_M.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) P.pt
    have hwr : writtenInExtChartAt (𝓡 n) (𝓡 n) P.pt (fun y => Φ_M (s, y)) =ᶠ[𝓝 (extChartAt (𝓡 n) P.pt P.pt)] id := by
      let c := extChartAt (𝓡 n) P.pt
      have hcont : ContinuousAt c.symm (c P.pt) :=
        (continuousOn_extChartAt_symm P.pt).continuousAt (extChartAt_target_mem_nhds P.pt)
      have hmap : c.symm (c P.pt) = P.pt := c.left_inv (mem_extChartAt_source P.pt)
      have hev1 : ∀ᶠ z in 𝓝 (c P.pt), Φ_M (s, c.symm z) = c.symm z :=
        hcont.tendsto.eventually (by rw [hmap]; exact hev)
      filter_upwards [hev1, extChartAt_target_mem_nhds P.pt] with z hz hzt
      simp only [writtenInExtChartAt, Function.comp_apply, c, hz, hpt]
      exact (extChartAt (𝓡 n) P.pt).right_inv hzt
    have h1_d : ∀ u : TangentSpace (𝓡 n) P.pt,
        (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ_M (s, y)) P.pt u : Eu n) = (u : Eu n) := fun u => by
      rw [mfderiv, ite_eq_left hd_f]
      have hr : range (𝓡 n) = univ := Set.range_id
      rw [hr, fderivWithin_univ, hwr.fderiv_eq, fderiv_id]; rfl
    have haux : ∀ (y : M) (hy : y = P.pt) (L : TangentSpace (𝓡 n) P.pt →L[ℝ] TangentSpace (𝓡 n) y),
        (∀ u, (L u : Eu n) = (u : Eu n)) →
        (gram g y fun i => L (Module.finBasis ℝ P.dir i).1) = gram g P.pt fun i => (Module.finBasis ℝ P.dir i).1 := by
      rintro _ rfl L hL; ext a b; simp only [gram, Matrix.of_apply]
      have ha : L (Module.finBasis ℝ P.dir a).1 = (Module.finBasis ℝ P.dir a).1 := hL _
      have hb : L (Module.finBasis ℝ P.dir b).1 = (Module.finBasis ℝ P.dir b).1 := hL _
      rw [ha, hb]
    unfold planeJacobian
    rw [haux _ hpt _ h1_d]
    have hpos : 0 < (gram g P.pt fun i => (Module.finBasis ℝ P.dir i).1).det :=
      det_gram_pos hg P.pt
        ((Module.finBasis ℝ P.dir).linearIndependent.map' P.dir.subtype (Submodule.ker_subtype P.dir))
    rw [div_self hpos.ne', Real.sqrt_one]
  obtain ⟨_, _, _, J₂T, _, _, _, hJ₂T_c, hExp_T⟩ :=
    planeJacobian_C2_expansion (rescaledTorusMetric g ψ hψ ρ)
      (rescaledTorusMetric_mem_Met g hg ψ hψ hψ_inj ρ) Φ_T hΦ_T hΦ_T0
  obtain ⟨_, _, _, J₂M, _, _, _, hJ₂M_c, hExp_M⟩ :=
    planeJacobian_C2_expansion g hg Φ_M hΦ_M hΦ_M0
  have hJ₂_eq : ∀ P : Plane n M, P.pt ∈ blowupBallM ψ ρ → J₂T (blowupPlane ψ ρ P) = J₂M P := fun P hP => by
    have hdT : HasDerivAt (deriv fun s => planeJacobian (rescaledTorusMetric g ψ hψ ρ) (fun p => Φ_T (s, p)) (blowupPlane ψ ρ P))
        (J₂T (blowupPlane ψ ρ P)) 0 := by
      simpa using (hExp_T (Measure.dirac (blowupPlane ψ ρ P)) (by simp)).2.1
    have hdM : HasDerivAt (deriv fun s => planeJacobian g (fun y => Φ_M (s, y)) P) (J₂M P) 0 := by
      simpa using (hExp_M (Measure.dirac P) (by simp)).2.1
    have hev_d : (deriv fun s => planeJacobian (rescaledTorusMetric g ψ hψ ρ) (fun p => Φ_T (s, p)) (blowupPlane ψ ρ P)) =ᶠ[𝓝 0]
        (deriv fun s => planeJacobian g (fun y => Φ_M (s, y)) P) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_s] with s hs
      have hloc : (fun t => planeJacobian (rescaledTorusMetric g ψ hψ ρ) (fun p => Φ_T (t, p)) (blowupPlane ψ ρ P)) =ᶠ[𝓝 s]
          (fun t => planeJacobian g (fun y => Φ_M (t, y)) P) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hs] with t ht
        have ht_le : |t| ≤ r_s := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
        exact hpj t ht_le P hP
      exact hloc.deriv_eq
    exact hdT.unique (hdM.congr_of_eventuallyEq hev_d)
  have hJ₂_out : ∀ P : Plane n M, P.pt ∉ blowupBallM ψ ρ → J₂M P = 0 := fun P hP => by
    have hdM : HasDerivAt (deriv fun s => planeJacobian g (fun y => Φ_M (s, y)) P) (J₂M P) 0 := by
      simpa using (hExp_M (Measure.dirac P) (by simp)).2.1
    have hev_d : (deriv fun s => planeJacobian g (fun y => Φ_M (s, y)) P) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards with s
      have h1 : (fun t => planeJacobian g (fun y => Φ_M (t, y)) P) = fun _ => (1 : ℝ) := funext fun t => hjac_out t P hP
      rw [h1, deriv_const]
    exact (hdM.congr_of_eventuallyEq hev_d.symm).unique (hasDerivAt_const 0 0)
  have hM_d2 : ∫ P, J₂M P ∂V = d₂ := (hExp_M V hV_fin).2.1.unique hd₂
  have hT_d2 : ∫ Q, J₂T Q ∂(blowupVarifold m ψ ρ V) = ρ⁻¹ ^ m * d₂ := by
    rw [integral_blowupVarifold hψ hψ_emb hψ_inj hρ V J₂T hJ₂T_c,
      setIntegral_congr_fun hBm fun P hP => hJ₂_eq P hP]
    have hsplit := integral_add_compl hBm
      (hJ₂M_c.integrable_of_hasCompactSupport (μ := V) (HasCompactSupport.of_compactSpace _))
    have hcompl : ∫ P in (Plane.pt ⁻¹' blowupBallM ψ ρ)ᶜ, J₂M P ∂V = 0 := by
      rw [setIntegral_congr_fun hBm.compl fun P hP => hJ₂_out P hP, integral_zero]
    rw [hcompl, add_zero] at hsplit
    rw [hsplit, hM_d2]
  have hW_fin : blowupVarifold m ψ ρ V univ ≠ ⊤ := by
    unfold blowupVarifold
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply_of_aemeasurable (aemeasurable_blowupPlane hψ hψ_emb hψ_inj hρ V) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hV_fin (measure_mono (subset_univ _)))
  have hd_T := (hExp_T (blowupVarifold m ψ ρ V) hW_fin).2.1
  rw [hT_d2] at hd_T
  exact ⟨ρ⁻¹ ^ m * d₂, mul_nonneg (by positivity) hd₂0, hd_T⟩

/-- Integrality transfers to `blowupVarifold`! -/
theorem isIntegralVarifold_blowupVarifold (g : SymTensor n M) (hg : g ∈ Met n M)
    {ψ : Eu n → M} (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ) {U_T : Set (TorusN.toClosedManifold n)}
    (hUT_open : IsOpen U_T) (hUT_sub : U_T ⊆ blowupBallT n)
    {V : Measure (Plane n M)}
    (hint : IsIntegralVarifold m g (V.restrict (Plane.pt ⁻¹' (blowupInv ψ ρ '' U_T)))) :
    IsIntegralVarifold m (rescaledTorusMetric g ψ hψ ρ)
      ((blowupVarifold m ψ ρ V).restrict (Plane.pt ⁻¹' U_T)) := by
  have hopenM : IsOpen (blowupBallM ψ ρ) := hψ_emb.isOpenMap _ Metric.isOpen_ball
  have hBT_open : blowupBallT n ⊆ TorusN.torusOpen n := by
    rintro _ ⟨z, hz, rfl⟩
    exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
  have hUM_sub : blowupInv ψ ρ '' U_T ⊆ blowupBallM ψ ρ := by
    rintro _ ⟨p, hp, rfl⟩; exact blowupInv_mem_blowupBallM hρ (hUT_sub hp)
  have hUM_open : IsOpen (blowupInv ψ ρ '' U_T) := by
    have heq : blowupInv ψ ρ '' U_T = blowupBallM ψ ρ ∩ blowupMap ψ ρ ⁻¹' U_T := by
      ext y; constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨blowupInv_mem_blowupBallM hρ (hUT_sub hp),
          by rw [mem_preimage, blowupMap_blowupInv hψ_emb.injective hρ (hBT_open (hUT_sub hp))]; exact hp⟩
      · rintro ⟨hyB, hyU⟩
        exact ⟨blowupMap ψ ρ y, hyU, blowupInv_blowupMap hψ_emb.injective hρ hyB⟩
    rw [heq]
    have hsubR : blowupBallM ψ ρ ⊆ range ψ := by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
    exact ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).continuousOn.mono hsubR).isOpen_inter_preimage hopenM hUT_open
  have hae := aemeasurable_blowupPlane hψ hψ_emb hψ_inj hρ V
  have hBm : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' blowupBallM ψ ρ) :=
    (hopenM.preimage continuous_plane_pt).measurableSet
  have hUTm : MeasurableSet (Plane.pt (n := n) (M := TorusN.toClosedManifold n) ⁻¹' U_T) :=
    (hUT_open.preimage continuous_plane_pt).measurableSet
  have hUMm : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' (blowupInv ψ ρ '' U_T)) :=
    (hUM_open.preimage continuous_plane_pt).measurableSet
  -- First express `(blowupVarifold V).restrict (Plane.pt ⁻¹' U_T)` as `ρ⁻¹^m • (V.restrict (Plane.pt ⁻¹' U_M)).map (blowupPlane ψ ρ)`:
  have hrestr_eq : (blowupVarifold m ψ ρ V).restrict (Plane.pt ⁻¹' U_T) =
      ENNReal.ofReal (ρ⁻¹ ^ m) • ((V.restrict (Plane.pt ⁻¹' (blowupInv ψ ρ '' U_T))).map (blowupPlane ψ ρ)) := by
    have hae_UM : AEMeasurable (blowupPlane ψ ρ) (V.restrict (Plane.pt ⁻¹' (blowupInv ψ ρ '' U_T))) :=
      hae.mono_measure (Measure.restrict_mono (preimage_mono hUM_sub) le_rfl)
    ext s hs
    unfold blowupVarifold
    rw [Measure.restrict_apply hs, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply_of_aemeasurable hae (hs.inter hUTm),
      Measure.map_apply_of_aemeasurable hae_UM hs,
      Measure.restrict_apply' hBm, Measure.restrict_apply' hUMm]
    congr 2
    ext P; simp only [mem_inter_iff, mem_preimage, blowupPlane]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ⟨blowupMap ψ ρ P.pt, h2, blowupInv_blowupMap hψ_emb.injective hρ h3⟩⟩
    · rintro ⟨h1, ⟨p, hp, hpeq⟩⟩
      have h3 : P.pt ∈ blowupBallM ψ ρ := hpeq ▸ blowupInv_mem_blowupBallM hρ (hUT_sub hp)
      have h2 : blowupMap ψ ρ P.pt ∈ U_T := by
        rw [← hpeq, blowupMap_blowupInv hψ_emb.injective hρ (hBT_open (hUT_sub hp))]; exact hp
      exact ⟨⟨h1, h2⟩, h3⟩
  rcases hint with ⟨hint_fin, F, K, hFK, hint_eq⟩
  have hfin_T : ((blowupVarifold m ψ ρ V).restrict (Plane.pt ⁻¹' U_T)) univ ≠ ⊤ := by
    rw [hrestr_eq, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply_of_aemeasurable
        (hae.mono_measure (Measure.restrict_mono (preimage_mono hUM_sub) le_rfl)) MeasurableSet.univ,
      preimage_univ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint_fin
  -- For each piece `(F l, K l)`, decompose `K' l := K l ∩ F l ⁻¹' (blowupInv ψ ρ '' U_T)` into
  -- countably many disjoint compact sets `C l r ⊆ K' l` up to measure 0 (wait: `K l` is ALREADY compact,
  -- and `F l '' K l` is `volume`-a.e. in `blowupInv ψ ρ '' U_T` because `pieceVarifold` is `≤ V ⌞ U_M`!
  -- Actually: `F l ⁻¹' (blowupInv ψ ρ '' U_T)` is OPEN in `O_l`, so `K l ∩ F l ⁻¹' U_M` is measurable
  -- with compact closure, and since `V.restrict U_M` puts 0 mass on `U_Mᶜ`, `volume (K l \ F l ⁻¹' U_M) = 0`!
  -- `K l ∩ F l ⁻¹' U_M` might NOT be closed if `F l (K l)` hits `∂ U_M`! So use compact inner
  -- exhaustion `K l ∩ F l ⁻¹' U_M = ⋃ r, C l r` (exact same `Nat.rec` or `exists_isCompact_diff_lt` pattern!).)
  have hdecomp : ∀ l : ℕ, ∃ C : ℕ → Set (Eu m),
      (∀ r, IsCompact (C r) ∧ C r ⊆ K l ∩ F l ⁻¹' (blowupInv ψ ρ '' U_T)) ∧
      Pairwise (Function.onFun Disjoint C) ∧
      volume ((K l ∩ F l ⁻¹' (blowupInv ψ ρ '' U_T)) \ ⋃ r, C r) = 0 := by
    intro l
    rcases hFK l with ⟨hKl, _, O, hO, hKO, hC1, _⟩
    let D : Set (Eu m) := K l ∩ F l ⁻¹' (blowupInv ψ ρ '' U_T)
    have hDm : MeasurableSet D := by
      have h1 : D = K l ∩ (O ∩ F l ⁻¹' (blowupInv ψ ρ '' U_T)) := by
        ext y; exact ⟨fun ⟨a, b⟩ => ⟨a, hKO a, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
      rw [h1]
      exact hKl.measurableSet.inter (hC1.continuousOn.isOpen_inter_preimage hO hUM_open).measurableSet
    have hD_fin : volume D ≠ ⊤ :=
      ne_top_of_le_ne_top hKl.measure_lt_top.ne (measure_mono inter_subset_left)
    have h0_ex := hDm.exists_isCompact_diff_lt hD_fin
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1))).ne'
    let recBuild : ℕ → {p : Set (Eu m) × Set (Eu m) // IsCompact p.1 ∧ p.1 ⊆ D ∧ MeasurableSet p.2 ∧ p.2 ⊆ D} :=
      Nat.rec
        ⟨(h0_ex.choose, D \ h0_ex.choose), h0_ex.choose_spec.2.1, h0_ex.choose_spec.1,
          hDm.diff h0_ex.choose_spec.2.1.measurableSet, diff_subset⟩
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
    have hrem_disj : ∀ r, Disjoint (C r) (rem r) := fun r => by
      cases r with
      | zero => exact disjoint_sdiff_self_right
      | succ r => exact disjoint_sdiff_self_right
    have hrem_vol : ∀ r, volume (rem r) < ENNReal.ofReal (1 / ((r : ℝ) + 1)) := fun r => by
      cases r with
      | zero => exact h0_ex.choose_spec.2.2
      | succ r =>
        exact (Classical.choose_spec ((recBuild r).2.2.2.1.exists_isCompact_diff_lt
          (ne_top_of_le_ne_top hD_fin (measure_mono (recBuild r).2.2.2.2))
          (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (((r + 1 : ℕ) : ℝ) + 1))).ne')).2.2
    have hrem_eq : ∀ r, D \ ⋃ i ≤ r, C i ⊆ rem r := fun r => by
      induction r with
      | zero => intro y ⟨hy1, hy2⟩; exact ⟨hy1, fun h => hy2 (mem_iUnion₂.mpr ⟨0, le_rfl, h⟩)⟩
      | succ r ih =>
        intro y ⟨hy1, hy2⟩
        rw [hrem_step]
        refine ⟨ih ⟨hy1, fun h => hy2 ?_⟩, fun h => hy2 (mem_iUnion₂.mpr ⟨r + 1, le_rfl, h⟩)⟩
        rcases mem_iUnion₂.mp h with ⟨i, hi, hyi⟩
        exact mem_iUnion₂.mpr ⟨i, hi.trans (Nat.le_succ r), hyi⟩
    refine ⟨C, fun r => ⟨(recBuild r).2.1, (recBuild r).2.2.1⟩, ?_, ?_⟩
    · intro r₁ r₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hlt
        have h1 : C (k + r₁.succ) ⊆ rem (r₁ + k) := by
          rw [show k + r₁.succ = (r₁ + k) + 1 by omega]; exact hC_sub_rem (r₁ + k)
        exact (hrem_disj r₁).mono_right (h1.trans (hrem_anti (Nat.le_add_right r₁ k)))
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hgt
        have h1 : C (k + r₂.succ) ⊆ rem (r₂ + k) := by
          rw [show k + r₂.succ = (r₂ + k) + 1 by omega]; exact hC_sub_rem (r₂ + k)
        exact ((hrem_disj r₂).mono_right (h1.trans (hrem_anti (Nat.le_add_right r₂ k)))).symm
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
  -- Now package pieces `(blowupMap ψ ρ ∘ F (unpair k).1, C (unpair k).1 (unpair k).2)`!
  refine ⟨hfin_T, fun k => blowupMap ψ ρ ∘ F (Nat.unpair k).1,
    fun k => C (Nat.unpair k).1 (Nat.unpair k).2, fun k => ?_, ?_⟩
  · let l := (Nat.unpair k).1
    let r := (Nat.unpair k).2
    rcases hFK l with ⟨hKl, hInjl, O, hO, hKO, hC1, hdF⟩
    have hsub : C l r ⊆ K l ∩ F l ⁻¹' (blowupInv ψ ρ '' U_T) := (hC_prop l r).2
    let O' : Set (Eu m) := O ∩ F l ⁻¹' (blowupInv ψ ρ '' U_T)
    have hO' : IsOpen O' := hC1.continuousOn.isOpen_inter_preimage hO hUM_open
    have hsubR : blowupBallM ψ ρ ⊆ range ψ := by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
    refine ⟨(hC_prop l r).1, ?_, O', hO', fun y hy => ⟨hKO (hsub hy).1, (hsub hy).2⟩, ?_, ?_⟩
    · intro a ha b hb hab
      have h1 : F l a = F l b := by
        have h1' := congrArg (blowupInv ψ ρ) hab
        change blowupInv ψ ρ (blowupMap ψ ρ (F l a)) = blowupInv ψ ρ (blowupMap ψ ρ (F l b)) at h1'
        rwa [blowupInv_blowupMap hψ_emb.injective hρ (hUM_sub (hsub ha).2),
          blowupInv_blowupMap hψ_emb.injective hρ (hUM_sub (hsub hb).2)] at h1'
      exact hInjl (hsub ha).1 (hsub hb).1 h1
    · exact ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).of_le (by simp)).comp
        (hC1.mono inter_subset_left) fun y hy => hsubR (hUM_sub hy.2)
    · intro y hy
      have hd1 : MDifferentiableAt (𝓡 n) (𝓡 n) (blowupMap ψ ρ) (F l y) :=
        ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).contMDiffAt
          (hψ_emb.isOpen_range.mem_nhds (hsubR (hUM_sub (hsub hy).2)))).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt (𝓡 m) (𝓡 n) (F l) y :=
        (hC1.contMDiffAt (hO.mem_nhds (hKO (hsub hy).1))).mdifferentiableAt (by simp)
      rw [mfderiv_comp y hd1 hd2]
      have hLb_inj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) (F l y)) :=
        mfderiv_blowupMap_injective hψ hψ_emb hψ_inj hρ (hUM_sub (hsub hy).2)
      exact hLb_inj.comp (hdF y (hsub hy).1)
  · -- Verify the exact measure equality!
    -- First, each `pieceVarifold g (F l) (K l)` has 0 mass outside `U_M` because `V.restrict U_M = ∑ pieceVarifold g (F l) (K l)`!
    have hpiece_eq_D : ∀ l : ℕ,
        pieceVarifold g (F l) (K l) = pieceVarifold g (F l) (K l ∩ F l ⁻¹' (blowupInv ψ ρ '' U_T)) := fun l => by
      have hle : pieceVarifold g (F l) (K l) ≤ V.restrict (Plane.pt ⁻¹' (blowupInv ψ ρ '' U_T)) := by
        rw [hint_eq]; exact Measure.le_sum (fun j => pieceVarifold g (F j) (K j)) l
      have h0 : pieceVarifold g (F l) (K l) (Plane.pt ⁻¹' (blowupInv ψ ρ '' U_T))ᶜ = 0 :=
        measure_mono_null subset_rfl (le_antisymm
          ((hle _).trans (by rw [Measure.restrict_apply hUMm.compl, compl_inter_self, measure_empty])) bot_le)
      have hrestr : (pieceVarifold g (F l) (K l)).restrict (Plane.pt ⁻¹' (blowupInv ψ ρ '' U_T)) =
          pieceVarifold g (F l) (K l) :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr h0)
      rcases hFK l with ⟨hKl, hInjl, O, hO, hKO, hC1, hdF⟩
      have hC1p : IsC1Piece m M (F l) (K l) :=
        ⟨hKl.measurableSet, (hKl.image_of_continuousOn (hC1.continuousOn.mono hKO)).isClosed.measurableSet,
          hInjl, O, hO, by rwa [hKl.isClosed.closure_eq], by rwa [hKl.isClosed.closure_eq],
          hC1, by rwa [hKl.isClosed.closure_eq]⟩
      rw [← hrestr, pieceVarifold_restrict_pt g hC1p hUM_open.measurableSet]
    -- Second, for each `(l, r)`, `ρ⁻¹^m • (pieceVarifold g (F l) (C l r)).map (blowupPlane ψ ρ) = pieceVarifold (g_T ρ) (blowupMap ψ ρ ∘ F l) (C l r)`!
    have hpush_piece : ∀ (l r : ℕ),
        ENNReal.ofReal (ρ⁻¹ ^ m) • ((pieceVarifold g (F l) (C l r)).map (blowupPlane ψ ρ)) =
          pieceVarifold (rescaledTorusMetric g ψ hψ ρ) (blowupMap ψ ρ ∘ F l) (C l r) := by
      intro l r
      rcases hFK l with ⟨hKl, hInjl, O, hO, hKO, hC1, hdF⟩
      have hsub : C l r ⊆ K l ∩ F l ⁻¹' (blowupInv ψ ρ '' U_T) := (hC_prop l r).2
      have hsubR : blowupBallM ψ ρ ⊆ range ψ := by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
      -- Show `areaDensity g (F l) y = ρ ^ m * areaDensity (g_T ρ) (blowupMap ψ ρ ∘ F l) y` on `C l r`!
      have hdens : ∀ y ∈ C l r,
          areaDensity g (F l) y = ρ ^ m * areaDensity (rescaledTorusMetric g ψ hψ ρ) (blowupMap ψ ρ ∘ F l) y := by
        intro y hy
        have hyB : F l y ∈ blowupBallM ψ ρ := hUM_sub (hsub hy).2
        have hbyT : blowupMap ψ ρ (F l y) ∈ blowupBallT n := blowupMap_mem_blowupBallT hψ_emb.injective hρ hyB
        have hd_b : MDifferentiableAt (𝓡 n) (𝓡 n) (blowupMap ψ ρ) (F l y) :=
          ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).contMDiffAt
            (hψ_emb.isOpen_range.mem_nhds (hsubR hyB))).mdifferentiableAt (by simp)
        have hd_F : MDifferentiableAt (𝓡 m) (𝓡 n) (F l) y :=
          (hC1.contMDiffAt (hO.mem_nhds (hKO (hsub hy).1))).mdifferentiableAt (by simp)
        have hcomp_bF := mfderiv_comp y hd_b hd_F
        have hgram_eq : gram g (F l y) (fun i => mfderiv (𝓡 m) (𝓡 n) (F l) y (EuclideanSpace.single i 1)) =
            (ρ ^ 2) • gram (rescaledTorusMetric g ψ hψ ρ) (blowupMap ψ ρ (F l y))
              (fun i => mfderiv (𝓡 m) (𝓡 n) (blowupMap ψ ρ ∘ F l) y (EuclideanSpace.single i 1)) := by
          ext i j
          simp only [gram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          have hhom := rescaledTorusMetric_homothety g hψ ρ hbyT
            (mfderiv (𝓡 m) (𝓡 n) (blowupMap ψ ρ ∘ F l) y (EuclideanSpace.single i 1))
            (mfderiv (𝓡 m) (𝓡 n) (blowupMap ψ ρ ∘ F l) y (EuclideanSpace.single j 1))
          have hpt : F l y = blowupInv ψ ρ (blowupMap ψ ρ (F l y)) :=
            (blowupInv_blowupMap hψ_emb.injective hρ hyB).symm
          have hvec : ∀ k : Fin m,
              (mfderiv (𝓡 n) (𝓡 n) (blowupInv ψ ρ) (blowupMap ψ ρ (F l y))
                (mfderiv (𝓡 m) (𝓡 n) (blowupMap ψ ρ ∘ F l) y (EuclideanSpace.single k 1)) : Eu n) =
              (mfderiv (𝓡 m) (𝓡 n) (F l) y (EuclideanSpace.single k 1) : Eu n) := fun k => by
            have hk := congrArg (fun T : Eu m →L[ℝ] TangentSpace (𝓡 n) (blowupMap ψ ρ (F l y)) => T (EuclideanSpace.single k 1)) hcomp_bF
            change mfderiv (𝓡 m) (𝓡 n) (blowupMap ψ ρ ∘ F l) y (EuclideanSpace.single k 1) =
              mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) (F l y) (mfderiv (𝓡 m) (𝓡 n) (F l) y (EuclideanSpace.single k 1)) at hk
            rw [hk]
            exact mfderiv_blowupInv_comp_blowupMap hψ hψ_emb hψ_inj hρ hyB _
          have haux : ∀ (x : M) (hx : x = blowupInv ψ ρ (blowupMap ψ ρ (F l y)))
              (u v : TangentSpace (𝓡 n) x)
              (u' v' : TangentSpace (𝓡 n) (blowupInv ψ ρ (blowupMap ψ ρ (F l y)))),
              (u : Eu n) = (u' : Eu n) → (v : Eu n) = (v' : Eu n) →
              g.1 x u v = g.1 (blowupInv ψ ρ (blowupMap ψ ρ (F l y))) u' v' := by
            rintro _ rfl u v u' v' hu hv; have hu' : u = u' := hu; have hv' : v = v' := hv; rw [hu', hv']
          rw [haux (F l y) hpt _ _ _ _ (hvec i).symm (hvec j).symm]
          exact hhom
        unfold areaDensity
        rw [hgram_eq, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity)]
        have hsq : Real.sqrt ((ρ ^ 2) ^ m) = ρ ^ m := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
        rw [hsq]; rfl
      -- Also `blowupPlane ψ ρ (tangentPlaneMap (F l) y) = tangentPlaneMap (blowupMap ψ ρ ∘ F l) y` on `C l r`!
      have htp : ∀ y ∈ C l r,
          blowupPlane ψ ρ (tangentPlaneMap (F l) y) = tangentPlaneMap (blowupMap ψ ρ ∘ F l) y := by
        intro y hy
        have hyB : F l y ∈ blowupBallM ψ ρ := hUM_sub (hsub hy).2
        have hd_b : MDifferentiableAt (𝓡 n) (𝓡 n) (blowupMap ψ ρ) (F l y) :=
          ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).contMDiffAt
            (hψ_emb.isOpen_range.mem_nhds (hsubR hyB))).mdifferentiableAt (by simp)
        have hd_F : MDifferentiableAt (𝓡 m) (𝓡 n) (F l) y :=
          (hC1.contMDiffAt (hO.mem_nhds (hKO (hsub hy).1))).mdifferentiableAt (by simp)
        unfold blowupPlane tangentPlaneMap
        congr 1
        rw [mfderiv_comp y hd_b hd_F]
        ext v
        simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply]
        exact ⟨fun ⟨_, ⟨u, rfl⟩, h⟩ => ⟨u, h⟩, fun ⟨u, h⟩ => ⟨_, ⟨u, rfl⟩, h⟩⟩
      unfold pieceVarifold
      have hC1_lr : IsC1Piece m M (F l) (C l r) :=
        ⟨(hC_prop l r).1.measurableSet,
          ((hC_prop l r).1.image_of_continuousOn (hC1.continuousOn.mono fun y hy => hKO (hsub hy).1)).isClosed.measurableSet,
          hInjl.mono fun y hy => (hsub hy).1, O, hO,
          by rw [(hC_prop l r).1.isClosed.closure_eq]; exact fun y hy => hKO (hsub hy).1,
          by rw [(hC_prop l r).1.isClosed.closure_eq]; exact (hC_prop l r).1, hC1,
          by rw [(hC_prop l r).1.isClosed.closure_eq]; exact fun y hy => hdF y (hsub hy).1⟩
      have hC1_K : IsC1Piece m M (F l) (K l) :=
        ⟨hKl.measurableSet, (hKl.image_of_continuousOn (hC1.continuousOn.mono hKO)).isClosed.measurableSet,
          hInjl, O, hO, by rwa [hKl.isClosed.closure_eq], by rwa [hKl.isClosed.closure_eq],
          hC1, by rwa [hKl.isClosed.closure_eq]⟩
      have hae_tp := hC1_lr.aemeasurable_tangentPlaneMap g
      have hμ_supp : ∀ᵐ y ∂((volume.restrict (C l r)).withDensity fun y => ENNReal.ofReal (areaDensity g (F l) y)),
          y ∈ C l r :=
        ae_iff.mpr (withDensity_absolutelyContinuous _ _ (by
          change (volume.restrict (C l r)) (C l r)ᶜ = 0
          rw [Measure.restrict_apply (hC_prop l r).1.measurableSet.compl]; simp))
      have hae_bp : AEMeasurable (blowupPlane ψ ρ)
          (((volume.restrict (C l r)).withDensity fun y => ENNReal.ofReal (areaDensity g (F l) y)).map (tangentPlaneMap (F l))) := by
        have hzero_out :
            (((volume.restrict (C l r)).withDensity fun y => ENNReal.ofReal (areaDensity g (F l) y)).map (tangentPlaneMap (F l)))
              (Plane.pt ⁻¹' blowupBallM ψ ρ)ᶜ = 0 := by
          rw [Measure.map_apply_of_aemeasurable hae_tp hBm.compl]
          refine measure_mono_null (fun y hy => ?_)
            (withDensity_absolutelyContinuous _ _ (by
              change (volume.restrict (C l r)) (C l r)ᶜ = 0
              rw [Measure.restrict_apply (hC_prop l r).1.measurableSet.compl]; simp))
          intro hyC
          exact hy (hUM_sub (hsub hyC).2)
        have hself : (((volume.restrict (C l r)).withDensity fun y => ENNReal.ofReal (areaDensity g (F l) y)).map (tangentPlaneMap (F l))).restrict
            (Plane.pt ⁻¹' blowupBallM ψ ρ) =
            ((volume.restrict (C l r)).withDensity fun y => ENNReal.ofReal (areaDensity g (F l) y)).map (tangentPlaneMap (F l)) :=
          Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hzero_out)
        rw [← hself]
        exact aemeasurable_blowupPlane hψ hψ_emb hψ_inj hρ _
      change ENNReal.ofReal (ρ⁻¹ ^ m) •
          Measure.map (blowupPlane ψ ρ)
            (Measure.map (tangentPlaneMap (F l))
              ((volume.restrict (C l r)).withDensity fun y => ENNReal.ofReal (areaDensity g (F l) y))) =
        Measure.map (tangentPlaneMap (blowupMap ψ ρ ∘ F l))
          ((volume.restrict (C l r)).withDensity fun y =>
            ENNReal.ofReal (areaDensity (rescaledTorusMetric g ψ hψ ρ) (blowupMap ψ ρ ∘ F l) y))
      rw [AEMeasurable.map_map_of_aemeasurable hae_bp hae_tp, ← Measure.map_smul]
      swap
      · exact hae_bp.comp_aemeasurable hae_tp
      have hwd : ENNReal.ofReal (ρ⁻¹ ^ m) •
            ((volume.restrict (C l r)).withDensity fun y => ENNReal.ofReal (areaDensity g (F l) y)) =
          (volume.restrict (C l r)).withDensity fun y =>
            ENNReal.ofReal (areaDensity (rescaledTorusMetric g ψ hψ ρ) (blowupMap ψ ρ ∘ F l) y) := by
        ext s hs
        rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
          Measure.restrict_restrict hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun (hs.inter (hC_prop l r).1.measurableSet) fun y hy => ?_
        simp only [hdens y hy.2, ENNReal.ofReal_mul (by positivity : 0 ≤ ρ ^ m),
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ρ⁻¹ ^ m),
          ← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow, ENNReal.ofReal_one, one_mul]
      rw [hwd]
      refine Measure.map_congr ?_
      have hμ_supp2 : ∀ᵐ y ∂((volume.restrict (C l r)).withDensity fun y =>
          ENNReal.ofReal (areaDensity (rescaledTorusMetric g ψ hψ ρ) (blowupMap ψ ρ ∘ F l) y)), y ∈ C l r :=
        ae_iff.mpr (withDensity_absolutelyContinuous _ _ (by
          change (volume.restrict (C l r)) (C l r)ᶜ = 0
          rw [Measure.restrict_apply (hC_prop l r).1.measurableSet.compl]; simp))
      filter_upwards [hμ_supp2] with y hy
      exact htp y hy
    -- Combine across `l` and `r` via `Nat.pairEquiv`!
    have hsplit_l : ∀ l : ℕ,
        pieceVarifold g (F l) (K l) = Measure.sum fun r => pieceVarifold g (F l) (C l r) := fun l => by
      rw [hpiece_eq_D l]
      let D := K l ∩ F l ⁻¹' (blowupInv ψ ρ '' U_T)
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
      rcases hFK l with ⟨hKl, hInjl, O, hO, hKO, hC1, hdF⟩
      have hC1_K' : IsC1Piece m M (F l) (K l) :=
        ⟨hKl.measurableSet, (hKl.image_of_continuousOn (hC1.continuousOn.mono hKO)).isClosed.measurableSet,
          hInjl, O, hO, by rwa [hKl.isClosed.closure_eq], by rwa [hKl.isClosed.closure_eq],
          hC1, by rwa [hKl.isClosed.closure_eq]⟩
      have hC1_D : IsC1Piece m M (F l) D := hC1_K'.inter_preimage hUM_open.measurableSet
      -- Wrap `tangentPlaneMap (F l)` into a globally `Measurable` function `tp` agreeing on `D`:
      let P₀ : Plane n M := ⟨Classical.arbitrary M, ⊥⟩
      let tp : Eu m → Plane n M := fun y => if y ∈ D then tangentPlaneMap (F l) y else P₀
      have hDm : MeasurableSet D := hC1_D.1
      have htp_meas : Measurable tp := by
        have hcont_on := hC1_D.continuousOn_tangentPlaneMap
        intro s hs
        refine MeasurableSet.induction_on_open (C := fun t _ => MeasurableSet (tp ⁻¹' t))
          (fun U hU => ?_) (fun t _ ht => by simpa [preimage_compl] using ht.compl)
          (fun f _ _ hf => by simpa [preimage_iUnion] using MeasurableSet.iUnion hf) s hs
        obtain ⟨V_u, hVu_open, hVu⟩ := continuousOn_iff'.mp hcont_on U hU
        have hpre : tp ⁻¹' U = (V_u ∩ D) ∪ (if P₀ ∈ U then Dᶜ else ∅) := by
          ext y; by_cases hy : y ∈ D
          · simp only [mem_preimage, tp, hy, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff]
            constructor
            · intro h1; left
              have h2 : y ∈ D ∩ tangentPlaneMap (F l) ⁻¹' U := ⟨hy, h1⟩
              rw [inter_comm, hVu] at h2; exact ⟨h2.1, trivial⟩
            · rintro (⟨hV, _⟩ | h2)
              · have h2 : y ∈ V_u ∩ D := ⟨hV, hy⟩; rw [← hVu] at h2; exact h2.1
              · split_ifs at h2 <;> simp [hy] at h2
          · simp only [mem_preimage, tp, hy, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff]
            constructor
            · intro hP; right; simp [hP, hy]
            · rintro (⟨_, hyD⟩ | h2)
              · exact hyD.elim
              · split_ifs at h2 with hP; exact hP; exact h2.elim
        rw [hpre]
        split_ifs
        · exact (hVu_open.measurableSet.inter hDm).union hDm.compl
        · exact (hVu_open.measurableSet.inter hDm).union MeasurableSet.empty
      have hae_D : tangentPlaneMap (F l) =ᵐ[(volume.restrict D).withDensity f_d] tp := by
        have h0 : ((volume.restrict D).withDensity f_d) Dᶜ = 0 :=
          withDensity_absolutelyContinuous _ _ (by rw [Measure.restrict_apply hDm.compl]; simp)
        filter_upwards [ae_iff.mpr h0] with y hy
        exact (if_pos hy).symm
      have hae_r : ∀ r, tangentPlaneMap (F l) =ᵐ[(volume.restrict (C l r)).withDensity f_d] tp := fun r => by
        have h0 : ((volume.restrict (C l r)).withDensity f_d) (C l r)ᶜ = 0 :=
          withDensity_absolutelyContinuous _ _ (by rw [Measure.restrict_apply (hC_prop l r).1.measurableSet.compl]; simp)
        filter_upwards [ae_iff.mpr h0] with y hy
        exact (if_pos ((hC_prop l r).2 hy)).symm
      change Measure.map (tangentPlaneMap (F l)) ((volume.restrict D).withDensity f_d) =
        Measure.sum fun r => Measure.map (tangentPlaneMap (F l)) ((volume.restrict (C l r)).withDensity f_d)
      rw [Measure.map_congr hae_D, hwd, Measure.map_sum htp_meas.aemeasurable]
      congr 1; funext r
      exact (Measure.map_congr (hae_r r)).symm
    -- Now assemble `hrestr_eq` + `hint_eq` + `hsplit_l` + `hpush_piece` via `Nat.pairEquiv`!
    -- Wrap `blowupPlane ψ ρ` into a globally `Measurable` function `bp` agreeing on `Plane.pt ⁻¹' blowupBallM ψ ρ`:
    let Q₀ : Plane n (TorusN.toClosedManifold n) := ⟨⟨fun _ => circle1Base⟩, ⊥⟩
    let bp : Plane n M → Plane n (TorusN.toClosedManifold n) := fun P =>
      if P.pt ∈ blowupBallM ψ ρ then blowupPlane ψ ρ P else Q₀
    have hbp_meas : Measurable bp := by
      have hcont_on := continuousOn_blowupPlane hψ hψ_emb hψ_inj hρ
      intro s hs
      refine MeasurableSet.induction_on_open (C := fun t _ => MeasurableSet (bp ⁻¹' t))
        (fun U hU => ?_) (fun t _ ht => by simpa [preimage_compl] using ht.compl)
        (fun f _ _ hf => by simpa [preimage_iUnion] using MeasurableSet.iUnion hf) s hs
      obtain ⟨V_u, hVu_open, hVu⟩ := continuousOn_iff'.mp hcont_on U hU
      have hpre : bp ⁻¹' U = (V_u ∩ Plane.pt ⁻¹' blowupBallM ψ ρ) ∪
          (if Q₀ ∈ U then (Plane.pt ⁻¹' blowupBallM ψ ρ)ᶜ else ∅) := by
        ext P; by_cases hP : P.pt ∈ blowupBallM ψ ρ
        · simp only [mem_preimage, bp, hP, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff]
          constructor
          · intro h1; left
            have h2 : P ∈ (Plane.pt ⁻¹' blowupBallM ψ ρ) ∩ blowupPlane ψ ρ ⁻¹' U := ⟨hP, h1⟩
            rw [inter_comm, hVu] at h2; exact ⟨h2.1, trivial⟩
          · rintro (⟨hV, _⟩ | h2)
            · have h2 : P ∈ V_u ∩ Plane.pt ⁻¹' blowupBallM ψ ρ := ⟨hV, hP⟩
              rw [← hVu] at h2; exact h2.1
            · split_ifs at h2 <;> simp [hP] at h2
        · simp only [mem_preimage, bp, hP, ↓reduceIte, mem_union, mem_inter_iff, mem_compl_iff]
          constructor
          · intro hQ; right; simp [hQ, hP]
          · rintro (⟨_, hPB⟩ | h2)
            · exact hPB.elim
            · split_ifs at h2 with hQ; exact hQ; exact h2.elim
      rw [hpre]
      split_ifs
      · exact (hVu_open.measurableSet.inter hBm).union hBm.compl
      · exact (hVu_open.measurableSet.inter hBm).union MeasurableSet.empty
    have hbp_ae_UM : blowupPlane ψ ρ =ᵐ[V.restrict (Plane.pt ⁻¹' (blowupInv ψ ρ '' U_T))] bp := by
      have h0 : (V.restrict (Plane.pt ⁻¹' (blowupInv ψ ρ '' U_T))) (Plane.pt ⁻¹' blowupBallM ψ ρ)ᶜ = 0 := by
        rw [Measure.restrict_apply hBm.compl]
        have hemp : (Plane.pt (n := n) (M := M) ⁻¹' blowupBallM ψ ρ)ᶜ ∩
            Plane.pt (n := n) (M := M) ⁻¹' (blowupInv ψ ρ '' U_T) = ∅ := by
          ext P; simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2; exact h1 (hUM_sub h2)
        rw [hemp, measure_empty]
      filter_upwards [ae_iff.mpr h0] with P hP
      exact (if_pos hP).symm
    have hbp_ae_lr : ∀ l r, blowupPlane ψ ρ =ᵐ[pieceVarifold g (F l) (C l r)] bp := fun l r => by
      have hle : pieceVarifold g (F l) (C l r) ≤ V.restrict (Plane.pt ⁻¹' (blowupInv ψ ρ '' U_T)) := by
        have h1 : pieceVarifold g (F l) (C l r) ≤ pieceVarifold g (F l) (K l) := by
          rw [hsplit_l l]; exact Measure.le_sum (fun r => pieceVarifold g (F l) (C l r)) r
        exact h1.trans (by rw [hint_eq]; exact Measure.le_sum (fun j => pieceVarifold g (F j) (K j)) l)
      exact hbp_ae_UM.filter_mono (MeasureTheory.ae_mono hle)
    rw [hrestr_eq, Measure.map_congr hbp_ae_UM, hint_eq]
    ext s hs
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hbp_meas hs,
      Measure.sum_apply _ (hbp_meas hs), Measure.sum_apply _ hs]
    simp_rw [hsplit_l, Measure.sum_apply _ (hbp_meas hs)]
    rw [← ENNReal.tsum_mul_left]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => ENNReal.ofReal (ρ⁻¹ ^ m) * pieceVarifold g (F p.1) (C p.1 p.2) (bp ⁻¹' s))]
    rw [← Nat.pairEquiv.symm.tsum_eq]
    congr 1; funext k
    have h1 := congrArg (fun μ : Measure (Plane n (TorusN.toClosedManifold n)) => μ s)
      (hpush_piece (Nat.unpair k).1 (Nat.unpair k).2)
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_congr (hbp_ae_lr (Nat.unpair k).1 (Nat.unpair k).2),
      Measure.map_apply hbp_meas hs] at h1
    simpa [inv_pow] using h1

/-- Optimal hypersurface regularity (`m = n - 1`) transfers to `blowupVarifold`! -/
theorem hasOptimalRegularityIn_blowupVarifold (g : SymTensor n M) (hg : g ∈ Met n M)
    {ψ : Eu n → M} (hψ : ContMDiff (𝓡 n) (𝓡 n) ∞ ψ)
    (hψ_emb : Topology.IsOpenEmbedding ψ)
    (hψ_inj : ∀ w : Eu n, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ w))
    {ρ : ℝ} (hρ : 0 < ρ) {U_T : Set (TorusN.toClosedManifold n)}
    (hUT_open : IsOpen U_T) (hUT_sub : U_T ⊆ blowupBallT n)
    {V : Measure (Plane n M)}
    (hreg : HasOptimalRegularityIn g (blowupInv ψ ρ '' U_T) V) :
    HasOptimalRegularityIn (rescaledTorusMetric g ψ hψ ρ) U_T (blowupVarifold (n - 1) ψ ρ V) := by
  have hopenM : IsOpen (blowupBallM ψ ρ) := hψ_emb.isOpenMap _ Metric.isOpen_ball
  have hBT_open : blowupBallT n ⊆ TorusN.torusOpen n := by
    rintro _ ⟨z, hz, rfl⟩
    exact TorusN.torusExp_mem_torusOpen (Metric.ball_subset_ball (by norm_num) hz)
  have hUM_sub : blowupInv ψ ρ '' U_T ⊆ blowupBallM ψ ρ := by
    rintro _ ⟨p, hp, rfl⟩; exact blowupInv_mem_blowupBallM hρ (hUT_sub hp)
  have hsubR : blowupBallM ψ ρ ⊆ range ψ := by rintro _ ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
  have hUM_open : IsOpen (blowupInv ψ ρ '' U_T) := by
    have heq : blowupInv ψ ρ '' U_T = blowupBallM ψ ρ ∩ blowupMap ψ ρ ⁻¹' U_T := by
      ext y; constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨blowupInv_mem_blowupBallM hρ (hUT_sub hp),
          by rw [mem_preimage, blowupMap_blowupInv hψ_emb.injective hρ (hBT_open (hUT_sub hp))]; exact hp⟩
      · rintro ⟨hyB, hyU⟩
        exact ⟨blowupMap ψ ρ y, hyU, blowupInv_blowupMap hψ_emb.injective hρ hyB⟩
    rw [heq]
    exact ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).continuousOn.mono hsubR).isOpen_inter_preimage hopenM hUT_open
  -- Relate `varifoldSupport (blowupVarifold (n-1) ψ ρ V) ∩ U_T = blowupMap ψ ρ '' (varifoldSupport V ∩ blowupInv ψ ρ '' U_T)`!
  have hsupp_iff : ∀ p ∈ U_T,
      p ∈ varifoldSupport (blowupVarifold (n - 1) ψ ρ V) ↔ blowupInv ψ ρ p ∈ varifoldSupport V := by
    intro p hp
    have hae := aemeasurable_blowupPlane hψ hψ_emb hψ_inj hρ V
    have hBm : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' blowupBallM ψ ρ) :=
      (hopenM.preimage continuous_plane_pt).measurableSet
    have hmeas_eq : ∀ O : Set (TorusN.toClosedManifold n), IsOpen O → O ⊆ blowupBallT n →
        varifoldWeight (blowupVarifold (n - 1) ψ ρ V) O =
          ENNReal.ofReal (ρ⁻¹ ^ (n - 1)) * varifoldWeight V (blowupInv ψ ρ '' O) := by
      intro O hO hOsub
      have hOM_open : IsOpen (blowupInv ψ ρ '' O) := by
        have heq : blowupInv ψ ρ '' O = blowupBallM ψ ρ ∩ blowupMap ψ ρ ⁻¹' O := by
          ext y; constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨blowupInv_mem_blowupBallM hρ (hOsub hq),
              by rw [mem_preimage, blowupMap_blowupInv hψ_emb.injective hρ (hBT_open (hOsub hq))]; exact hq⟩
          · rintro ⟨hyB, hyO⟩
            exact ⟨blowupMap ψ ρ y, hyO, blowupInv_blowupMap hψ_emb.injective hρ hyB⟩
        rw [heq]
        exact ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).continuousOn.mono hsubR).isOpen_inter_preimage hopenM hO
      rw [varifoldWeight, varifoldWeight,
        Measure.map_apply continuous_plane_pt.measurable hO.measurableSet,
        Measure.map_apply continuous_plane_pt.measurable hOM_open.measurableSet]
      unfold blowupVarifold
      rw [Measure.smul_apply, smul_eq_mul,
        Measure.map_apply_of_aemeasurable hae (hO.preimage continuous_plane_pt).measurableSet,
        Measure.restrict_apply' hBm]
      congr 2
      ext P; simp only [mem_inter_iff, mem_preimage, blowupPlane]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨blowupMap ψ ρ P.pt, h1, blowupInv_blowupMap hψ_emb.injective hρ h2⟩
      · rintro ⟨q, hq, hqe⟩
        exact ⟨by rw [← hqe, blowupMap_blowupInv hψ_emb.injective hρ (hBT_open (hOsub hq))]; exact hq,
          hqe ▸ blowupInv_mem_blowupBallM hρ (hOsub hq)⟩
    have hpos_c : (0 : ℝ≥0∞) < ENNReal.ofReal (ρ⁻¹ ^ (n - 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    constructor
    · intro hp_supp W hW hyW
      let O := U_T ∩ blowupInv ψ ρ ⁻¹' W
      have hO_open : IsOpen O :=
        ((contMDiffOn_blowupInv hψ ρ).continuousOn.mono (hUT_sub.trans hBT_open)).isOpen_inter_preimage hUT_open hW
      have hpO : p ∈ O := ⟨hp, hyW⟩
      have hpos := hp_supp O hO_open hpO
      rw [hmeas_eq O hO_open (inter_subset_left.trans hUT_sub)] at hpos
      have hsubW : blowupInv ψ ρ '' O ⊆ W := by rintro _ ⟨q, ⟨_, hqW⟩, rfl⟩; exact hqW
      have hpos2 : 0 < varifoldWeight V (blowupInv ψ ρ '' O) := by
        by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
        rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
      exact lt_of_lt_of_le hpos2 (measure_mono hsubW)
    · intro hy_supp O hO hpO
      let O' := O ∩ U_T
      have hO'_open : IsOpen O' := hO.inter hUT_open
      have hO'_sub : O' ⊆ blowupBallT n := inter_subset_right.trans hUT_sub
      have hOM_open : IsOpen (blowupInv ψ ρ '' O') := by
        have heq : blowupInv ψ ρ '' O' = blowupBallM ψ ρ ∩ blowupMap ψ ρ ⁻¹' O' := by
          ext y; constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨blowupInv_mem_blowupBallM hρ (hO'_sub hq),
              by rw [mem_preimage, blowupMap_blowupInv hψ_emb.injective hρ (hBT_open (hO'_sub hq))]; exact hq⟩
          · rintro ⟨hyB, hyO⟩
            exact ⟨blowupMap ψ ρ y, hyO, blowupInv_blowupMap hψ_emb.injective hρ hyB⟩
        rw [heq]
        exact ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).continuousOn.mono hsubR).isOpen_inter_preimage hopenM hO'_open
      have hpos := hy_supp (blowupInv ψ ρ '' O') hOM_open ⟨p, ⟨hpO, hp⟩, rfl⟩
      have hpos' : 0 < varifoldWeight (blowupVarifold (n - 1) ψ ρ V) O' := by
        rw [hmeas_eq O' hO'_open hO'_sub]
        exact ENNReal.mul_pos hpos_c.ne' hpos.ne'
      exact lt_of_lt_of_le hpos' (measure_mono inter_subset_left)
  -- Unpack `hreg` and push forward `Sing` and every regular chart!
  rcases hreg with ⟨SingM, hSingM_sub, ⟨Scl, hScl, hSingM_eq⟩, hSing_le7, hSing_ge8, hRegM⟩
  let SingT : Set (TorusN.toClosedManifold n) := blowupMap ψ ρ '' SingM
  have hSingT_sub : SingT ⊆ U_T := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hSingM_sub hy with ⟨p, hp, rfl⟩
    rwa [blowupMap_blowupInv hψ_emb.injective hρ (hBT_open (hUT_sub hp))]
  have hSingT_rel : ∃ Sclosed : Set (TorusN.toClosedManifold n), IsClosed Sclosed ∧ SingT = Sclosed ∩ U_T := by
    refine ⟨closure SingT, isClosed_closure, subset_antisymm (subset_inter subset_closure hSingT_sub) ?_⟩
    rintro p ⟨hp_cl, hpU⟩
    -- Show `p ∈ SingT` using that `blowupInv ψ ρ p ∈ Scl` (since `Scl` is closed and `blowupInv` is continuous on `U_T`)!
    have hinv_cl : blowupInv ψ ρ p ∈ Scl := by
      have hpre : SingT ⊆ blowupInv ψ ρ ⁻¹' Scl := by
        rintro _ ⟨y, hy, rfl⟩
        rw [mem_preimage, blowupInv_blowupMap hψ_emb.injective hρ (hUM_sub (hSingM_sub hy))]
        exact (hSingM_eq ▸ hy).1
      -- `SingT ⊆ U_T ∩ blowupInv ⁻¹' Scl`, which is relatively closed in `U_T`!
      by_contra hnot
      have hO : IsOpen (U_T ∩ blowupInv ψ ρ ⁻¹' Sclᶜ) :=
        ((contMDiffOn_blowupInv hψ ρ).continuousOn.mono (hUT_sub.trans hBT_open)).isOpen_inter_preimage
          hUT_open hScl.isOpen_compl
      have hpO : p ∈ U_T ∩ blowupInv ψ ρ ⁻¹' Sclᶜ := ⟨hpU, hnot⟩
      obtain ⟨q, hqO, hqS⟩ := mem_closure_iff.mp hp_cl _ hO hpO
      exact hqO.2 (hpre hqS)
    have hyM : blowupInv ψ ρ p ∈ SingM := by
      rw [hSingM_eq]; exact ⟨hinv_cl, ⟨p, hpU, rfl⟩⟩
    exact ⟨blowupInv ψ ρ p, hyM, blowupMap_blowupInv hψ_emb.injective hρ (hBT_open (hUT_sub hpU))⟩
  refine ⟨SingT, hSingT_sub, hSingT_rel, ?_, ?_, ?_⟩
  · intro hn7; simp [SingT, hSing_le7 hn7]
  · intro hn8
    -- Exhaust `blowupBallM ψ ρ = ⋃ k : ℕ, K_k` where `K_k := ψ '' Metric.closedBall 0 ((9/2 - 1/(k+1)) * ρ)`!
    let A_T := canonicalAmbient (TorusN.toClosedManifold n)
    let A_M := canonicalAmbient M
    let K_exh : ℕ → Set M := fun k => ψ '' Metric.closedBall (0 : Eu n) ((9 / 2 - 1 / ((k : ℝ) + 1)) * ρ)
    have hK_comp : ∀ k, IsCompact (K_exh k) := fun k =>
      (isCompact_closedBall _ _).image hψ.continuous
    have hK_sub : ∀ k, K_exh k ⊆ blowupBallM ψ ρ := fun k => by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨w, ?_, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hw' : ‖w‖ ≤ (9 / 2 - 1 / ((k : ℝ) + 1)) * ρ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      nlinarith
    have hK_cov : blowupBallM ψ ρ ⊆ ⋃ k : ℕ, K_exh k := by
      rintro _ ⟨w, hw, rfl⟩
      have hw' : ‖w‖ < (9 / 2 : ℝ) * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hgap : 0 < (9 / 2 : ℝ) - ‖w‖ / ρ := by
        rw [sub_pos, div_lt_iff₀ hρ]; linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ((9 / 2 : ℝ) - ‖w‖ / ρ))
      refine mem_iUnion.mpr ⟨k, w, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hlt : 1 / ((k : ℝ) + 1) < (9 / 2 : ℝ) - ‖w‖ / ρ := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 / ((9 / 2 : ℝ) - ‖w‖ / ρ) < (k : ℝ) + 1 := lt_trans hk (by linarith)
        rw [div_lt_iff₀ hgap] at h1
        linarith
      have hmul := mul_le_mul_of_nonneg_right hlt.le hρ.le
      rw [sub_mul, div_mul_cancel₀ _ hρ.ne'] at hmul
      linarith
    -- On each compact `A_M.e.1 '' K_exh k`, the ambient map `F_amb(z) := A_T.e.1 (blowupMap ψ ρ (A_M.ρ z))`
    -- is `C^∞` on an open neighborhood, hence Lipschitz on `A_M.e.1 '' K_exh k`!
    let U_amb : Set (Eu A_M.N) := A_M.O ∩ A_M.ρ ⁻¹' blowupBallM ψ ρ
    have hU_amb_open : IsOpen U_amb := A_M.smooth.continuousOn.isOpen_inter_preimage A_M.isOpen hopenM
    let F_amb : Eu A_M.N → Eu A_T.N := fun z => A_T.e.1 (blowupMap ψ ρ (A_M.ρ z))
    have hF_cd : ContDiffOn ℝ 1 F_amb U_amb := by
      have hmd : ContMDiffOn (𝓡 A_M.N) (𝓡 A_T.N) ∞ F_amb U_amb :=
        A_T.e.2.1.comp_contMDiffOn
          ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).comp
            (A_M.smooth.mono inter_subset_left) fun z hz => hsubR hz.2)
      exact ((contMDiffOn_iff_contDiffOn (f := F_amb)).1 hmd).of_le (by simp)
    have him_eq : A_T.e.1 '' SingT = ⋃ k : ℕ, F_amb '' (A_M.e.1 '' (SingM ∩ K_exh k)) := by
      ext z; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rcases mem_iUnion.mp (hK_cov (hUM_sub (hSingM_sub hy))) with ⟨k, hyk⟩
        exact mem_iUnion.mpr ⟨k, A_M.e.1 y, ⟨y, ⟨hy, hyk⟩, rfl⟩, by simp [F_amb, A_M.retract]⟩
      · rintro h
        rcases mem_iUnion.mp h with ⟨k, _, ⟨y, ⟨hy, _⟩, rfl⟩, rfl⟩
        exact ⟨blowupMap ψ ρ y, ⟨y, hy, rfl⟩, by simp [F_amb, A_M.retract]⟩
    rw [him_eq, dimH_iUnion]
    refine iSup_le fun k => ?_
    have hKk_comp : IsCompact (A_M.e.1 '' K_exh k) := (hK_comp k).image A_M.e.2.1.continuous
    have hKk_sub : A_M.e.1 '' K_exh k ⊆ U_amb := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨A_M.subset_O (A_M.range_subset ⟨y, rfl⟩), by simpa [A_M.retract] using hK_sub k hy⟩
    -- Every `C¹` map on an open set is locally Lipschitz, hence Lipschitz on any compact subset!
    have hloc_lip : ∀ x ∈ A_M.e.1 '' K_exh k, ∃ r > 0, ∃ C : NNReal,
        LipschitzOnWith C F_amb (Metric.ball x r) := by
      intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_amb_open x (hKk_sub hx)
      have hcd_cl : ContDiffOn ℝ 1 F_amb (Metric.closedBall x (r / 2)) :=
        hF_cd.mono (Metric.closedBall_subset_ball (by linarith : r / 2 < r) |>.trans hball)
      have hder_cont : ContinuousOn (fun w => ‖fderiv ℝ F_amb w‖) (Metric.closedBall x (r / 2)) := by
        have h1 := (hF_cd.continuousOn_fderivWithin hU_amb_open.uniqueDiffOn le_rfl).mono
          (Metric.closedBall_subset_ball (by linarith : r / 2 < r) |>.trans hball)
        exact (h1.congr fun w hw => (fderivWithin_of_isOpen hU_amb_open
          (hball (Metric.closedBall_subset_ball (by linarith : r / 2 < r) hw))).symm).norm
      obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn hder_cont
      let C : NNReal := ⟨max C₀ 0, le_max_right _ _⟩
      refine ⟨r / 2, half_pos hr, C, ?_⟩
      refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
        (fun w hw => (hF_cd.contDiffAt (hU_amb_open.mem_nhds
          (hball (Metric.ball_subset_ball (by linarith : r / 2 ≤ r) hw)))).differentiableAt (by simp))
        (fun w hw => ?_) (convex_ball x (r / 2))
      have h1 := hC₀ w (Metric.ball_subset_closedBall hw)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact_mod_cast h1.trans (le_max_left _ _)
    choose r hr C hlip using hloc_lip
    obtain ⟨F_fin, hF_cov⟩ := hKk_comp.elim_finite_subcover
      (fun p : A_M.e.1 '' K_exh k => Metric.ball p.1 (r p.1 p.2))
      (fun _ => Metric.isOpen_ball)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr x hx)⟩)
    have hsplit_k : F_amb '' (A_M.e.1 '' (SingM ∩ K_exh k)) ⊆
        ⋃ p ∈ F_fin, F_amb '' ((A_M.e.1 '' (SingM ∩ K_exh k)) ∩ Metric.ball p.1 (r p.1 p.2)) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxK : x ∈ A_M.e.1 '' K_exh k := by
        rcases hx with ⟨y, ⟨_, hyk⟩, rfl⟩; exact ⟨y, hyk, rfl⟩
      obtain ⟨p, hpF, hxp⟩ := mem_iUnion₂.mp (hF_cov hxK)
      exact mem_iUnion₂.mpr ⟨p, hpF, x, ⟨hx, hxp⟩, rfl⟩
    calc dimH (F_amb '' (A_M.e.1 '' (SingM ∩ K_exh k)))
        ≤ dimH (⋃ p : F_fin, F_amb '' ((A_M.e.1 '' (SingM ∩ K_exh k)) ∩ Metric.ball p.1.1 (r p.1.1 p.1.2))) := by
          refine dimH_mono (hsplit_k.trans ?_)
          intro z hz; rcases mem_iUnion₂.mp hz with ⟨p, hpF, hzp⟩
          exact mem_iUnion.mpr ⟨⟨p, hpF⟩, hzp⟩
      _ = ⨆ p : F_fin, dimH (F_amb '' ((A_M.e.1 '' (SingM ∩ K_exh k)) ∩ Metric.ball p.1.1 (r p.1.1 p.1.2))) :=
          dimH_iUnion _
      _ ≤ ((n - 8 : ℕ) : ℝ≥0∞) := by
          refine iSup_le fun p => ?_
          have hlip_p := (hlip p.1.1 p.1.2).mono (inter_subset_right (s := A_M.e.1 '' (SingM ∩ K_exh k)))
          calc dimH (F_amb '' ((A_M.e.1 '' (SingM ∩ K_exh k)) ∩ Metric.ball p.1.1 (r p.1.1 p.1.2)))
              ≤ dimH ((A_M.e.1 '' (SingM ∩ K_exh k)) ∩ Metric.ball p.1.1 (r p.1.1 p.1.2)) :=
                hlip_p.dimH_image_le
            _ ≤ dimH (A_M.e.1 '' SingM) :=
                dimH_mono (inter_subset_left.trans (image_mono inter_subset_left))
            _ ≤ ((n - 8 : ℕ) : ℝ≥0∞) := hSing_ge8 hn8
  · -- Regular points!
    rintro p ⟨⟨hp_supp, hpU⟩, hp_notS⟩
    let y : M := blowupInv ψ ρ p
    have hyU : y ∈ blowupInv ψ ρ '' U_T := ⟨p, hpU, rfl⟩
    have hy_supp : y ∈ varifoldSupport V := (hsupp_iff p hpU).mp hp_supp
    have hy_notS : y ∉ SingM := fun h =>
      hp_notS ⟨y, h, blowupMap_blowupInv hψ_emb.injective hρ (hBT_open (hUT_sub hpU))⟩
    obtain ⟨W_M, φ_M, hWM_open, hWM_sub, hyWM, hφM_sm, hφM_emb, hφM_imm, hsupp_eq, hstat_M⟩ :=
      hRegM y ⟨⟨hy_supp, hyU⟩, hy_notS⟩
    let W_T : Set (TorusN.toClosedManifold n) := U_T ∩ blowupInv ψ ρ ⁻¹' W_M
    have hWT_open : IsOpen W_T :=
      ((contMDiffOn_blowupInv hψ ρ).continuousOn.mono (hUT_sub.trans hBT_open)).isOpen_inter_preimage hUT_open hWM_open
    have hpWT : p ∈ W_T := ⟨hpU, hyWM⟩
    let φ_T : Eu (n - 1) → TorusN.toClosedManifold n := blowupMap ψ ρ ∘ φ_M
    have hφM_in_B : ∀ u : Eu (n - 1), φ_M u ∈ blowupBallM ψ ρ := fun u => by
      have h1 : φ_M u ∈ varifoldSupport V ∩ W_M := by rw [hsupp_eq]; exact ⟨u, rfl⟩
      exact hUM_sub (hWM_sub h1.2)
    have hφT_sm : ContMDiff (𝓡 (n - 1)) (𝓡 n) ∞ φ_T :=
      (contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).comp_contMDiff hφM_sm fun u => hsubR (hφM_in_B u)
    have hφT_emb : Topology.IsEmbedding φ_T := by
      refine Topology.IsEmbedding.mk (Topology.IsInducing.mk ?_) ?_
      · refine le_antisymm (continuous_iff_le_induced.mp hφT_sm.continuous) ?_
        rw [hφM_emb.eq_induced]
        rw [← continuous_iff_le_induced]
        have hcont_sub : Continuous (fun q : blowupBallT n => blowupInv ψ ρ q.1) :=
          ((contMDiffOn_blowupInv hψ ρ).continuousOn.mono hBT_open).domRestrict
        have hφT_in : ∀ u, φ_T u ∈ blowupBallT n := fun u =>
          blowupMap_mem_blowupBallT hψ_emb.injective hρ (hφM_in_B u)
        have hsub_cont : @Continuous (Eu (n - 1)) (blowupBallT n)
            (TopologicalSpace.induced φ_T inferInstance) inferInstance (fun u => ⟨φ_T u, hφT_in u⟩) := by
          letI : TopologicalSpace (Eu (n - 1)) := TopologicalSpace.induced φ_T inferInstance
          exact continuous_induced_dom.subtype_mk hφT_in
        have heq : φ_M = (fun q : blowupBallT n => blowupInv ψ ρ q.1) ∘ (fun u => ⟨φ_T u, hφT_in u⟩) := by
          funext u; exact (blowupInv_blowupMap hψ_emb.injective hρ (hφM_in_B u)).symm
        rw [heq]
        exact @Continuous.comp (Eu (n - 1)) (blowupBallT n) M
          (TopologicalSpace.induced φ_T inferInstance) inferInstance inferInstance
          _ _ hcont_sub hsub_cont
      · intro a b hab
        have h1 := congrArg (blowupInv ψ ρ) hab
        dsimp only [φ_T] at h1
        rw [Function.comp_apply, Function.comp_apply,
          blowupInv_blowupMap hψ_emb.injective hρ (hφM_in_B a),
          blowupInv_blowupMap hψ_emb.injective hρ (hφM_in_B b)] at h1
        exact hφM_emb.injective h1
    have hφT_imm : ∀ u, Function.Injective (mfderiv (𝓡 (n - 1)) (𝓡 n) φ_T u) := fun u => by
      have hd1 : MDifferentiableAt (𝓡 n) (𝓡 n) (blowupMap ψ ρ) (φ_M u) :=
        ((contMDiffOn_blowupMap hψ hψ_emb hψ_inj ρ).contMDiffAt
          (hψ_emb.isOpen_range.mem_nhds (hsubR (hφM_in_B u)))).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt (𝓡 (n - 1)) (𝓡 n) φ_M u := hφM_sm.mdifferentiable (by simp) u
      rw [mfderiv_comp u hd1 hd2]
      have hLb_inj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (blowupMap ψ ρ) (φ_M u)) :=
        mfderiv_blowupMap_injective hψ hψ_emb hψ_inj hρ (hφM_in_B u)
      exact hLb_inj.comp (hφM_imm u)
    have hsupp_T : varifoldSupport (blowupVarifold (n - 1) ψ ρ V) ∩ W_T = range φ_T := by
      ext q; constructor
      · rintro ⟨hq_supp, ⟨hqU, hqW⟩⟩
        have hy_in : blowupInv ψ ρ q ∈ varifoldSupport V ∩ W_M :=
          ⟨(hsupp_iff q hqU).mp hq_supp, hqW⟩
        rw [hsupp_eq] at hy_in
        rcases hy_in with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        change blowupMap ψ ρ (φ_M u) = q
        rw [hu, blowupMap_blowupInv hψ_emb.injective hρ (hBT_open (hUT_sub hqU))]
      · rintro ⟨u, rfl⟩
        have h1 : φ_M u ∈ varifoldSupport V ∩ W_M := by rw [hsupp_eq]; exact ⟨u, rfl⟩
        have h2 : φ_M u ∈ blowupInv ψ ρ '' U_T := hWM_sub h1.2
        rcases h2 with ⟨q, hqU, hq_eq⟩
        have hq_val : blowupMap ψ ρ (φ_M u) = q := by
          rw [← hq_eq, blowupMap_blowupInv hψ_emb.injective hρ (hBT_open (hUT_sub hqU))]
        refine ⟨?_, ?_, ?_⟩
        · change blowupMap ψ ρ (φ_M u) ∈ varifoldSupport (blowupVarifold (n - 1) ψ ρ V)
          rw [hq_val]; exact (hsupp_iff q hqU).mpr (by rw [hq_eq]; exact h1.1)
        · change blowupMap ψ ρ (φ_M u) ∈ U_T
          rwa [hq_val]
        · change blowupInv ψ ρ (blowupMap ψ ρ (φ_M u)) ∈ W_M
          rw [blowupInv_blowupMap hψ_emb.injective hρ (hφM_in_B u)]
          exact h1.2
    refine ⟨W_T, φ_T, hWT_open, inter_subset_left, hpWT, hφT_sm, hφT_emb, hφT_imm, hsupp_T, ?_⟩
    -- Vanishing first variation of `φ_T` under `rescaledTorusMetric g ψ hψ ρ`!
    intro F_T K_e hFT_sm hFT0 hKe hFT_out
    -- Choose `δ > 0` so `F_T (t, u) ∈ blowupBallT n` for all `|t| < δ` and all `u ∈ K_e`!
    have hopenT : IsOpen (blowupBallT n) :=
      TorusN.isOpen_torusExp_image Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
    have hφT_in : ∀ u, φ_T u ∈ blowupBallT n := fun u =>
      blowupMap_mem_blowupBallT hψ_emb.injective hρ (hφM_in_B u)
    have hcov : ∀ u : K_e, ∃ r > 0, ∃ U : Set (Eu (n - 1)), IsOpen U ∧ u.1 ∈ U ∧
        ∀ t : ℝ, |t| < r → ∀ v ∈ U, F_T (t, v) ∈ blowupBallT n := by
      intro u
      have hnb := (hFT_sm.continuous.continuousAt (x := (0, u.1)))
        (hopenT.mem_nhds (by rw [hFT0]; exact hφT_in u.1))
      rw [Filter.mem_map, nhds_prod_eq, Filter.mem_prod_iff] at hnb
      rcases hnb with ⟨V₁, hV₁, W₁, hW₁, hVW⟩
      obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV₁
      obtain ⟨U, hUW, hUopen, huU⟩ := mem_nhds_iff.mp hW₁
      exact ⟨r, hr, U, hUopen, huU, fun t ht v hv =>
        hVW ⟨hrV (by simpa [Metric.mem_ball, Real.dist_eq] using ht), hUW hv⟩⟩
    choose r_u hr_u U_u hUo huU hU_good using hcov
    obtain ⟨F_fin, hF_cov⟩ := hKe.elim_finite_subcover U_u hUo
      fun u hu => mem_iUnion.mpr ⟨(⟨u, hu⟩ : K_e), huU ⟨u, hu⟩⟩
    have hex_δ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ u : Eu (n - 1), F_T (t, u) ∈ blowupBallT n := by
      by_cases hFne : F_fin.Nonempty
      · refine ⟨F_fin.inf' hFne r_u, (Finset.lt_inf'_iff hFne).mpr fun u _ => hr_u u, fun t ht u => ?_⟩
        by_cases huK : u ∈ K_e
        · obtain ⟨v, hvF, hvU⟩ := mem_iUnion₂.mp (hF_cov huK)
          exact hU_good v t (ht.trans_le (Finset.inf'_le r_u hvF)) u hvU
        · rw [hFT_out t u huK]; exact hφT_in u
      · refine ⟨1, one_pos, fun t _ u => ?_⟩
        have huK : u ∉ K_e := fun h => by
          obtain ⟨v, hvF, _⟩ := mem_iUnion₂.mp (hF_cov h); exact hFne ⟨v, hvF⟩
        rw [hFT_out t u huK]; exact hφT_in u
    rcases hex_δ with ⟨δ, hδ, hFT_in⟩
    let b_s : ContDiffBump (0 : ℝ) := ⟨δ / 2, 3 * δ / 4, by linarith, by linarith⟩
    let τ : ℝ → ℝ := fun s => s * b_s s
    have hτ_cd : ContDiff ℝ ∞ τ := contDiff_id.mul b_s.contDiff
    have hτ0 : τ 0 = 0 := by simp [τ]
    have hτ_id : ∀ s : ℝ, |s| ≤ δ / 2 → τ s = s := fun s hs => by
      simp [τ, b_s.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hs)]
    have hτ_lt : ∀ s : ℝ, |τ s| < δ := fun s => by
      by_cases hs : |s| < 3 * δ / 4
      · rw [abs_mul, abs_of_nonneg b_s.nonneg]
        calc |s| * b_s s ≤ |s| * 1 := mul_le_mul_of_nonneg_left b_s.le_one (abs_nonneg s)
          _ = |s| := mul_one _
          _ < δ := by linarith
      · push Not at hs
        simp [τ, b_s.zero_of_le_dist (by simpa [Real.dist_eq] using hs), hδ]
    let F_M : ℝ × Eu (n - 1) → M := fun su => blowupInv ψ ρ (F_T (τ su.1, su.2))
    have hFM_sm : ContMDiff (𝓘(ℝ).prod (𝓡 (n - 1))) (𝓡 n) ∞ F_M :=
      (contMDiffOn_blowupInv hψ ρ).comp_contMDiff
        (hFT_sm.comp ((hτ_cd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
        fun su => hBT_open (hFT_in (τ su.1) (hτ_lt su.1) su.2)
    have hFM0 : ∀ u, F_M (0, u) = φ_M u := fun u => by
      simp only [F_M, hτ0, hFT0, φ_T, Function.comp_apply]
      exact blowupInv_blowupMap hψ_emb.injective hρ (hφM_in_B u)
    have hFM_out : ∀ s u, u ∉ K_e → F_M (s, u) = φ_M u := fun s u hu => by
      simp only [F_M, hFT_out (τ s) u hu, φ_T, Function.comp_apply]
      exact blowupInv_blowupMap hψ_emb.injective hρ (hφM_in_B u)
    have hd_M := hstat_M F_M K_e hFM_sm hFM0 hKe hFM_out
    -- For `|s| < δ/2`, `areaDensity g (F_M s) u = ρ^(n-1) * areaDensity (g_T ρ) (F_T s) u`!
    have hev_int : (fun s => ∫ u in K_e, areaDensity (rescaledTorusMetric g ψ hψ ρ) (fun z => F_T (s, z)) u) =ᶠ[𝓝 0]
        (fun s => ρ⁻¹ ^ (n - 1) * ∫ u in K_e, areaDensity g (fun z => F_M (s, z)) u) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ)] with s hs
      have hτs : τ s = s := hτ_id s (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hs))
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hKe.measurableSet fun u _ => ?_
      have hFT_u : F_T (s, u) ∈ blowupBallT n := hFT_in s (by
        have h1 : |s| < δ / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        linarith) u
      have hFMs_eq : (fun z => F_M (s, z)) = blowupInv ψ ρ ∘ (fun z => F_T (s, z)) := by
        funext z; simp [F_M, hτs]
      have hd_inv : MDifferentiableAt (𝓡 n) (𝓡 n) (blowupInv ψ ρ) (F_T (s, u)) :=
        ((contMDiffOn_blowupInv hψ ρ).contMDiffAt ((TorusN.isOpen_torusOpen n).mem_nhds (hBT_open hFT_u))).mdifferentiableAt (by simp)
      have hd_FT : MDifferentiableAt (𝓡 (n - 1)) (𝓡 n) (fun z => F_T (s, z)) u :=
        (hFT_sm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) u
      have hgram : gram g (F_M (s, u)) (fun i => mfderiv (𝓡 (n - 1)) (𝓡 n) (fun z => F_M (s, z)) u (EuclideanSpace.single i 1)) =
          (ρ ^ 2) • gram (rescaledTorusMetric g ψ hψ ρ) (F_T (s, u))
            (fun i => mfderiv (𝓡 (n - 1)) (𝓡 n) (fun z => F_T (s, z)) u (EuclideanSpace.single i 1)) := by
        ext i j
        simp only [gram, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        have hpt : F_M (s, u) = blowupInv ψ ρ (F_T (s, u)) := by simp [F_M, hτs]
        have haux : ∀ (y : M) (hy : y = blowupInv ψ ρ (F_T (s, u)))
            (a b : TangentSpace (𝓡 n) y) (a' b' : TangentSpace (𝓡 n) (blowupInv ψ ρ (F_T (s, u)))),
            (a : Eu n) = (a' : Eu n) → (b : Eu n) = (b' : Eu n) →
            g.1 y a b = g.1 (blowupInv ψ ρ (F_T (s, u))) a' b' := by
          rintro _ rfl a b a' b' ha hb; have ha' : a = a' := ha; have hb' : b = b' := hb; rw [ha', hb']
        have hcomp_m := mfderiv_comp u hd_inv hd_FT
        have hvec : ∀ k : Fin (n - 1),
            (mfderiv (𝓡 (n - 1)) (𝓡 n) (fun z => F_M (s, z)) u (EuclideanSpace.single k 1) : Eu n) =
            (mfderiv (𝓡 n) (𝓡 n) (blowupInv ψ ρ) (F_T (s, u))
              (mfderiv (𝓡 (n - 1)) (𝓡 n) (fun z => F_T (s, z)) u (EuclideanSpace.single k 1)) : Eu n) := fun k => by
          rw [hFMs_eq, hcomp_m]; rfl
        rw [haux (F_M (s, u)) hpt _ _ _ _ (hvec i) (hvec j)]
        exact rescaledTorusMetric_homothety g hψ ρ hFT_u _ _
      have hdens : areaDensity g (fun z => F_M (s, z)) u =
          ρ ^ (n - 1) * areaDensity (rescaledTorusMetric g ψ hψ ρ) (fun z => F_T (s, z)) u := by
        unfold areaDensity
        rw [hgram, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity)]
        have hsq : Real.sqrt ((ρ ^ 2) ^ (n - 1)) = ρ ^ (n - 1) := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
        rw [hsq]
      rw [hdens, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow, one_mul]
    exact (by simpa using hd_M.const_mul (ρ⁻¹ ^ (n - 1)) :
      HasDerivAt (fun s => ρ⁻¹ ^ (n - 1) * ∫ u in K_e, areaDensity g (fun z => F_M (s, z)) u) 0 0).congr_of_eventuallyEq hev_int

end BlowupProperties

end MinimalEquidistribution

