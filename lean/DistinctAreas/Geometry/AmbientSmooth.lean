/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.Ambient

/-!
# Smoothness of the fields of bilinear forms

A smooth path of tensors gives a smooth path of fields, with the expected time derivative.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

namespace Ambient

variable (A : Ambient M)

/-- The map `q z = z - e (ρ z)` is smooth on the neighbourhood of `M`. -/
private theorem contDiffOn_q : ContDiffOn ℝ ∞ A.q A.O := by
  change ContDiffOn ℝ ∞ (fun z => z - A.e.1 (A.ρ z)) A.O
  exact contMDiffOn_iff_contDiffOn.mp
    (contMDiffOn_id.sub (A.e.2.1.comp_contMDiffOn A.smooth))

/-- The form `⟨dq v, dq w⟩` is smooth on the neighbourhood of `M`. -/
private theorem contDiffOn_pulledNormal :
    ContDiffOn ℝ ∞ A.pulledNormal A.O := by
  intro z hz
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ A.q) z :=
    ((A.contDiffOn_q).contDiffAt (A.isOpen.mem_nhds hz)).fderiv_right (by simp)
  have hb :
      ContDiffAt ℝ ∞
        (fun y : Eu A.N =>
          pairing (fderiv ℝ A.q y)
            (innerSL ℝ : Eu A.N →L[ℝ] Eu A.N →L[ℝ] ℝ)) z :=
    contDiffAt_pairing hD contDiffAt_const
  have hc :
      ContDiffAt ℝ ∞
        (fun y : Eu A.N =>
          (pairing (fderiv ℝ A.q y)
            (innerSL ℝ : Eu A.N →L[ℝ] Eu A.N →L[ℝ] ℝ)).comp
              (fderiv ℝ A.q y)) z :=
    hb.clm_comp hD
  have heq :
      (fun y : Eu A.N =>
        (pairing (fderiv ℝ A.q y)
          (innerSL ℝ : Eu A.N →L[ℝ] Eu A.N →L[ℝ] ℝ)).comp
            (fderiv ℝ A.q y)) = A.pulledNormal := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp [pulledNormal]
  rw [heq] at hc
  exact hc.contDiffWithinAt

/-- Locally, pulling back a tensor by the retraction can be computed in one fixed chart. -/
private theorem exists_local_chart_pulled {z₀ : Eu A.N} (hz₀ : z₀ ∈ A.O) :
    ∃ (c : M) (h : Eu A.N → Eu n),
      ContDiffAt ℝ ∞ h z₀ ∧
      h z₀ ∈ (chartAt (Eu n) c).target ∧
      ∀ᶠ z in 𝓝 z₀, ∀ (k : SymTensor n M) (v w : Eu A.N),
        BForm.bil (A.pulled k z) v w =
          SymTensor.coord k c (h z) (fderiv ℝ h z v) (fderiv ℝ h z w) := by
  let c : M := A.ρ z₀
  let φ := chartAt (Eu n) c
  let h : Eu A.N → Eu n := fun z => φ (A.ρ z)
  have hsource₀ : A.ρ z₀ ∈ φ.source := by
    dsimp only [φ, c]
    exact mem_chart_source _ _
  have hchart :
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ φ.source :=
    contMDiffOn_chart
  have hchartinv :
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ.symm φ.target :=
    contMDiffOn_chart_symm
  have hρ₀ : ContMDiffAt (𝓡 A.N) (𝓡 n) ∞ A.ρ z₀ :=
    A.smooth.contMDiffAt (A.isOpen.mem_nhds hz₀)
  have hhM : ContMDiffAt (𝓡 A.N) (𝓡 n) ∞ h z₀ :=
    (hchart.contMDiffAt (φ.open_source.mem_nhds hsource₀)).comp z₀ hρ₀
  refine ⟨c, h, hhM.contDiffAt, φ.map_source hsource₀, ?_⟩
  have hsource :
      ∀ᶠ z in 𝓝 z₀, A.ρ z ∈ φ.source :=
    hρ₀.continuousAt.eventually (φ.open_source.mem_nhds hsource₀)
  filter_upwards [A.isOpen.mem_nhds hz₀, hsource] with z hz hzsource
  have hρz : ContMDiffAt (𝓡 A.N) (𝓡 n) ∞ A.ρ z :=
    A.smooth.contMDiffAt (A.isOpen.mem_nhds hz)
  have hhzM : ContMDiffAt (𝓡 A.N) (𝓡 n) ∞ h z :=
    (hchart.contMDiffAt (φ.open_source.mem_nhds hzsource)).comp z hρz
  have hinvM : ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ.symm (h z) :=
    hchartinv.contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hzsource))
  have hchain :
      mfderiv (𝓡 A.N) (𝓡 n) (φ.symm ∘ h) z =
        (mfderiv (𝓡 n) (𝓡 n) φ.symm (h z)).comp
          (mfderiv (𝓡 A.N) (𝓡 n) h z) :=
    mfderiv_comp z
      (hinvM.mdifferentiableAt (by simp))
      (hhzM.mdifferentiableAt (by simp))
  have he : (φ.symm ∘ h) =ᶠ[𝓝 z] A.ρ := by
    filter_upwards
      [hρz.continuousAt.eventually (φ.open_source.mem_nhds hzsource)]
      with y hy
    exact φ.left_inv hy
  have hdeq :
      mfderiv (𝓡 A.N) (𝓡 n) (φ.symm ∘ h) z =
        mfderiv (𝓡 A.N) (𝓡 n) A.ρ z :=
    he.mfderiv_eq
  have hdf :
      mfderiv (𝓡 A.N) (𝓡 n) h z = fderiv ℝ h z := by
    rw [mfderiv_eq_fderiv]
    rfl
  have hd :
      A.dρ z = (chartD c (h z)).comp (fderiv ℝ h z) := by
    change
      mfderiv (𝓡 A.N) (𝓡 n) A.ρ z =
        (mfderiv (𝓡 n) (𝓡 n) φ.symm (h z)).comp (fderiv ℝ h z)
    rw [← hdeq, hchain, hdf]
    rfl
  have hpoint : φ.symm (h z) = A.ρ z :=
    φ.left_inv hzsource
  intro k v w
  rw [A.bil_pulled]
  change
    k.1 (A.ρ z) (A.dρ z v) (A.dρ z w) =
      k.1 (φ.symm (h z))
        (chartD c (h z) (fderiv ℝ h z v))
        (chartD c (h z) (fderiv ℝ h z w))
  rw [hpoint, hd]
  rfl

/-- For a smooth path of tensors the form `k (dρ v, dρ w)` is smooth in the time and the point
together, on the neighbourhood of `M`. -/
private theorem contDiffOn_pulled {γ : ℝ → SymTensor n M} (hγ : IsSmoothPath γ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Eu A.N => A.pulled (γ p.1) p.2)
      (univ ×ˢ A.O) := by
  intro x hx
  obtain ⟨c, h, hh, htarget, he⟩ := A.exists_local_chart_pulled hx.2
  have hc₀ :
      ContDiffAt ℝ ∞
        (fun y : ℝ × Eu n => SymTensor.coord (γ y.1) c y.2)
        (x.1, h x.2) :=
    ((isSmoothPath_iff γ).mp hγ c).contDiffAt
      ((isOpen_univ.prod (chartAt (Eu n) c).open_target).mem_nhds
        ⟨mem_univ _, htarget⟩)
  have hH :
      ContDiffAt ℝ ∞
        (fun y : ℝ × Eu A.N => (y.1, h y.2)) x :=
    contDiffAt_fst.prodMk (hh.comp x contDiffAt_snd)
  have hc :
      ContDiffAt ℝ ∞
        (fun y : ℝ × Eu A.N => SymTensor.coord (γ y.1) c (h y.2)) x := by
    exact ContDiffAt.comp
      (g := fun y : ℝ × Eu n => SymTensor.coord (γ y.1) c y.2)
      (f := fun y : ℝ × Eu A.N => (y.1, h y.2))
      x hc₀ hH
  have hD :
      ContDiffAt ℝ ∞
        (fun y : ℝ × Eu A.N => fderiv ℝ h y.2) x :=
    (hh.fderiv_right (by simp)).comp x contDiffAt_snd
  have hB :
      ContDiffAt ℝ ∞
        (fun y : ℝ × Eu A.N =>
          (pairing (fderiv ℝ h y.2)
            (SymTensor.coord (γ y.1) c (h y.2))).comp
              (fderiv ℝ h y.2)) x :=
    (contDiffAt_pairing hD hc).clm_comp hD
  have heq :
      (fun y : ℝ × Eu A.N => A.pulled (γ y.1) y.2) =ᶠ[𝓝 x]
        (fun y : ℝ × Eu A.N =>
          (pairing (fderiv ℝ h y.2)
            (SymTensor.coord (γ y.1) c (h y.2))).comp
              (fderiv ℝ h y.2)) := by
    filter_upwards [(continuous_snd.tendsto x).eventually he] with y hy
    change
      (A.pulled (γ y.1) y.2 : Eu A.N →L[ℝ] Eu A.N →L[ℝ] ℝ) =
        (pairing (fderiv ℝ h y.2)
          (SymTensor.coord (γ y.1) c (h y.2))).comp
            (fderiv ℝ h y.2)
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change
      BForm.bil (A.pulled (γ y.1) y.2) v w =
        ((pairing (fderiv ℝ h y.2)
          (SymTensor.coord (γ y.1) c (h y.2))).comp
            (fderiv ℝ h y.2)) v w
    simpa only [ContinuousLinearMap.comp_apply, pairing_apply] using hy (γ y.1) v w
  exact (hB.congr_of_eventuallyEq heq).contDiffWithinAt

/-- The field of a smooth path of tensors is smooth in the time and the point together. -/
theorem contDiff_tensor {γ : ℝ → SymTensor n M} (hγ : IsSmoothPath γ) :
    ContDiff ℝ ∞ fun p : ℝ × Eu A.N => A.tensor (γ p.1) p.2 := by
  have hs :
      tsupport (fun p : ℝ × Eu A.N => A.χ p.2) ⊆
        Prod.snd ⁻¹' tsupport A.χ := by
    change
      closure (Function.support (fun p : ℝ × Eu A.N => A.χ p.2)) ⊆
        Prod.snd ⁻¹' closure (Function.support A.χ)
    apply closure_minimal
    · intro p hp
      exact subset_closure hp
    · exact isClosed_closure.preimage continuous_snd
  have hsupp :
      tsupport (fun p : ℝ × Eu A.N => A.χ p.2) ⊆ univ ×ˢ A.O := by
    intro p hp
    exact ⟨mem_univ _, A.cutoff_support (hs hp)⟩
  change ContDiff ℝ ∞
    (fun p : ℝ × Eu A.N => A.χ p.2 • A.pulled (γ p.1) p.2)
  exact contDiff_cutoff (isOpen_univ.prod A.isOpen)
    (A.cutoff_smooth.comp contDiff_snd) hsupp (A.contDiffOn_pulled hγ)

/-- The part of the field that does not depend on the metric is smooth. -/
theorem contDiff_normal : ContDiff ℝ ∞ A.normal := by
  change ContDiff ℝ ∞
    (fun z => A.χ z • A.pulledNormal z + (1 - A.χ z) • euclid A.N)
  exact
    (contDiff_cutoff A.isOpen A.cutoff_smooth A.cutoff_support
      (A.contDiffOn_pulledNormal)).add
        ((contDiff_const.sub A.cutoff_smooth).smul contDiff_const)

/-- The time derivative of the field of a path of tensors. -/
theorem hasDerivAt_tensor {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') (t : ℝ) (z : Eu A.N) :
    HasDerivAt (fun s => A.tensor (γ s) z) (A.tensor (γ' t) z) t := by
  have hs : ContDiff ℝ ∞ (fun s : ℝ => A.tensor (γ s) z) :=
    (A.contDiff_tensor hγ.smooth).comp
      (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => z)))
  have hd : DifferentiableAt ℝ (fun s => A.tensor (γ s) z) t :=
    (hs.differentiable (by simp)).differentiableAt
  have heq :
      deriv (fun s => A.tensor (γ s) z) t = A.tensor (γ' t) z := by
    change
      (deriv (fun s => A.tensor (γ s) z) t :
        Eu A.N →L[ℝ] Eu A.N →L[ℝ] ℝ) =
      (A.tensor (γ' t) z : Eu A.N →L[ℝ] Eu A.N →L[ℝ] ℝ)
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    have heval :=
      (evalBil v w).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    change
      HasDerivAt
        (fun s => BForm.bil (A.tensor (γ s) z) v w)
        (BForm.bil (deriv (fun s => A.tensor (γ s) z) t) v w) t at heval
    have heval' :
        HasDerivAt
          (fun s => A.χ z * (γ s).1 (A.ρ z) (A.dρ z v) (A.dρ z w))
          (BForm.bil (deriv (fun s => A.tensor (γ s) z) t) v w) t := by
      simpa only [bil_tensor] using heval
    have hvalue :=
      (hγ.hasDerivAt t (A.ρ z) (A.dρ z v) (A.dρ z w)).const_mul (A.χ z)
    change
      BForm.bil (deriv (fun s => A.tensor (γ s) z) t) v w =
        BForm.bil (A.tensor (γ' t) z) v w
    rw [A.bil_tensor]
    exact heval'.unique hvalue
  simpa only [heq] using hd.hasDerivAt

end Ambient

end DistinctAreas
