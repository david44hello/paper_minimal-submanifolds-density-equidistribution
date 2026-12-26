/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.GradientModel
public import DistinctAreas.Surface.LagrangianGrad
public import DistinctAreas.Surface.Elliptic
public import DistinctAreas.Surface.AreaLagrangian

/-!
# The area functionals near an immersion form a regular family with a Fredholm gradient

Near an immersion `f₀` and a metric `g₀` the area functionals of all metrics, with their gradients
and their derivatives in the direction of a tensor, form a regular family of functionals on the
space of jets. The derivative of the gradient at `(g₀, 0)` is a Fredholm operator, because its
principal part is the principal part of the Laplace operator of the metric `f₀^* g₀`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric ContinuousLinearMap

namespace DistinctAreas

namespace Base

variable {m n : ℕ} {M : ClosedManifold n} {S : ClosedManifold m} (𝓑 : Base M S)

/-- The metric `f₀^* g₀` is a Riemannian metric. -/
theorem pull_mem : 𝓑.pull ∈ Met m S := 𝓑.exists_pull.choose_spec.1

/-- The space of the unknown functions. -/
abbrev U : Type := 𝓑.B.JetSpace (Eu 𝓑.A.N)

/-- The space of the gradients. -/
abbrev F : Type := 𝓑.B.GradSpace (Eu 𝓑.A.N)

/-- The volume measure of `f₀^* g₀`. -/
noncomputable def μ : Measure 𝓑.B.Pt := 𝓑.B.vol 𝓑.pull

instance : IsFiniteMeasure 𝓑.μ := 𝓑.B.isFiniteMeasure_vol 𝓑.pull_mem

instance : 𝓑.μ.IsOpenPosMeasure := 𝓑.B.isOpenPosMeasure_vol 𝓑.pull_mem

/-- The Lagrangian of a fixed metric is smooth. -/
theorem contDiff_lag_const (g : SymTensor n M) : ContDiff ℝ ∞ (𝓑.lag g) := by
  have h1 := (𝓑.contDiff_lag (isSmoothPath_line g 0)).comp
    (contDiff_prodMk_right (𝕜 := ℝ) (n := ∞) (0 : ℝ))
  simpa [Function.comp_def] using h1

/-- The functional has a gradient for every tensor. -/
theorem exists_grad (g : SymTensor n M) : ∃ G : 𝓑.U → 𝓑.F, ∀ u v,
    fderiv ℝ (𝓑.B.lagEnergy 𝓑.μ (𝓑.lag g)) u v = 𝓑.B.pairing 𝓑.μ (G u) v := by
  obtain ⟨d, hd⟩ := 𝓑.B.exists_divergence 𝓑.pull_mem
  obtain ⟨H, -, -, hH⟩ := 𝓑.B.exists_lagGrad 𝓑.μ hd (𝓑.contDiff_lag (isSmoothPath_line g 0))
  refine ⟨fun u => H (0, u), fun u v => ?_⟩
  have h1 := hH 0 u v
  simpa using h1

/-- The gradient of the functional. -/
noncomputable def areaGrad (g : SymTensor n M) : 𝓑.U → 𝓑.F := (𝓑.exists_grad g).choose

theorem areaGrad_spec (g : SymTensor n M) (u v : 𝓑.U) :
    fderiv ℝ (𝓑.B.lagEnergy 𝓑.μ (𝓑.lag g)) u v = 𝓑.B.pairing 𝓑.μ (𝓑.areaGrad g u) v :=
  (𝓑.exists_grad g).choose_spec u v

/-- Along a smooth path of tensors the gradient is smooth, and bounded and Lipschitz on balls. -/
theorem areaGrad_path {γ : ℝ → SymTensor n M} (hγ : IsSmoothPath γ) :
    ContDiff ℝ ∞ (fun p : ℝ × 𝓑.U => 𝓑.areaGrad (γ p.1) p.2) ∧
      ∀ R : ℝ, BLip (fun p : ℝ × 𝓑.U => 𝓑.areaGrad (γ p.1) p.2) (closedBall 0 R) := by
  obtain ⟨d, hd⟩ := 𝓑.B.exists_divergence 𝓑.pull_mem
  obtain ⟨H, h1, h2, hH⟩ := 𝓑.B.exists_lagGrad 𝓑.μ hd (𝓑.contDiff_lag hγ)
  have h3 : (fun p : ℝ × 𝓑.U => 𝓑.areaGrad (γ p.1) p.2) = H := by
    funext p
    refine 𝓑.B.gradient_unique 𝓑.μ fun φ => ?_
    rw [← 𝓑.areaGrad_spec]
    exact hH p.1 p.2 _
  rw [h3]
  exact ⟨h1, h2⟩

/-- The functional for the metric `g`. -/
noncomputable def areaEnergy (g : SymTensor n M) (u : 𝓑.U) : ℝ := 𝓑.B.lagEnergy 𝓑.μ (𝓑.lag g) u

/-- The derivative of the functional in the direction of the tensor `k`. -/
noncomputable def areaDeriv (g k : SymTensor n M) (u : 𝓑.U) : ℝ :=
  𝓑.B.lagEnergy 𝓑.μ (𝓑.lagDeriv g k) u

theorem contDiff_areaEnergy {γ : ℝ → SymTensor n M} (hγ : IsSmoothPath γ) :
    ContDiff ℝ ∞ fun p : ℝ × 𝓑.U => 𝓑.areaEnergy (γ p.1) p.2 :=
  𝓑.B.contDiff_lagEnergy 𝓑.μ (𝓑.contDiff_lag hγ)

theorem fderiv_areaEnergy (g : SymTensor n M) (u v : 𝓑.U) :
    fderiv ℝ (𝓑.areaEnergy g) u v = 𝓑.B.pairing 𝓑.μ (𝓑.areaGrad g u) v := 𝓑.areaGrad_spec g u v

/-- The time derivative of the Lagrangian along a path. -/
theorem fderiv_lag_time {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') (t : ℝ) :
    (fun z => fderiv ℝ (fun p : ℝ × Eu 𝓑.B.N × 𝓑.J1 => 𝓑.lag (γ p.1) p.2) (t, z) (1, 0)) =
      𝓑.lagDeriv (γ t) (γ' t) := by
  funext z
  let L : ℝ × Eu 𝓑.B.N × 𝓑.J1 → ℝ := fun p => 𝓑.lag (γ p.1) p.2
  have hL : HasFDerivAt L (fderiv ℝ L (t, z)) (t, z) :=
    ((𝓑.contDiff_lag hγ.smooth).differentiable (by simp) (t, z)).hasFDerivAt
  have h3 : HasFDerivAt (fun s : ℝ => L (s, z))
      (fderiv ℝ L (t, z) ∘L inl ℝ ℝ (Eu 𝓑.B.N × 𝓑.J1)) t :=
    HasFDerivAt.comp (g := L) t hL (hasFDerivAt_prodMk_left (𝕜 := ℝ) t z)
  exact h3.hasDerivAt.unique (𝓑.hasDerivAt_lag hγ t z)

theorem hasDerivAt_areaEnergy {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') (t : ℝ)
    (u : 𝓑.U) :
    HasDerivAt (fun s => 𝓑.areaEnergy (γ s) u) (𝓑.areaDeriv (γ t) (γ' t) u) t := by
  have h1 := 𝓑.B.hasDerivAt_lagEnergy 𝓑.μ (𝓑.contDiff_lag hγ.smooth) t u
  rw [𝓑.fderiv_lag_time hγ t] at h1
  exact h1

theorem continuous_areaDeriv {γ κ : ℝ → SymTensor n M} (hγ : IsSmoothPath γ) (hκ : IsSmoothPath κ) :
    Continuous fun p : ℝ × 𝓑.U => 𝓑.areaDeriv (γ p.1) (κ p.1) p.2 :=
  𝓑.B.continuous_lagEnergy 𝓑.μ (𝓑.continuous_lagDeriv hγ hκ)

/-- **The family of the area functionals** near the base immersion, with their gradients. -/
noncomputable def family : GradientFamily M 𝓑.U 𝓑.F where
  energy := 𝓑.areaEnergy
  deriv := 𝓑.areaDeriv
  grad := 𝓑.areaGrad
  pair := 𝓑.B.pairing 𝓑.μ
  contDiff_energy _ hγ := 𝓑.contDiff_areaEnergy hγ
  contDiff_grad _ hγ := (𝓑.areaGrad_path hγ).1
  blip_grad _ hγ := (𝓑.areaGrad_path hγ).2
  fderiv_energy := 𝓑.fderiv_areaEnergy
  hasDerivAt_time _ _ hγ := 𝓑.hasDerivAt_areaEnergy hγ
  continuous_deriv _ _ hγ hκ := 𝓑.continuous_areaDeriv hγ hκ

/-- The gradient vanishes if the derivative of the functional vanishes on all smooth functions. -/
theorem grad_eq_zero {g : SymTensor n M} {u : 𝓑.U}
    (h : ∀ ψ : Smth S (Eu 𝓑.A.N),
      fderiv ℝ (𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g)) u (𝓑.B.toJet (Eu 𝓑.A.N) ψ) = 0) :
    𝓑.family.grad g u = 0 := by
  refine 𝓑.B.gradient_unique 𝓑.μ fun ψ => ?_
  have h1 := 𝓑.areaGrad_spec g u (𝓑.B.toJet (Eu 𝓑.A.N) ψ)
  rw [map_zero, zero_apply]
  exact h1.symm.trans (h ψ)

/-- The field of scalar products along the immersion is symmetric and positive definite. -/
theorem scal_symm_pos : (∀ x v w, BForm.bil (𝓑.scal x) v w = BForm.bil (𝓑.scal x) w v) ∧
    ∀ x v, v ≠ 0 → 0 < BForm.bil (𝓑.scal x) v v := by
  refine ⟨fun x v w => 𝓑.A.bil_metric_symm _ _ _ _, fun x v hv => ?_⟩
  obtain ⟨c, hc, h1⟩ := 𝓑.A.exists_metric_pos 𝓑.metric_mem
  have h2 : 0 < ‖v‖ := norm_pos_iff.2 hv
  exact lt_of_lt_of_le (by positivity) (h1 (𝓑.F₀ x) v)

/-- **The derivative of the gradient at the base immersion is a Fredholm operator.** The solvability
of the Laplace equation and the Schauder estimate are hypotheses, and `S` has dimension `m ≥ 1`. -/
theorem isFredholm_grad (hL : LaplaceSolvability) (hE : SchauderEstimate) (hm : 1 ≤ m) :
    (fderiv ℝ (𝓑.family.grad 𝓑.g₀) 0).IsFredholm := by
  obtain ⟨R, hR0, hR⟩ := 𝓑.exists_second_derivative
  refine 𝓑.B.isFredholm_of_principal hL hE hm 𝓑.pull_mem 𝓑.scal 𝓑.scal_symm_pos.1
    𝓑.scal_symm_pos.2 R hR0 _ fun φ ψ => ?_
  let E : 𝓑.U → ℝ := 𝓑.areaEnergy 𝓑.g₀
  let J := fderiv ℝ (𝓑.family.grad 𝓑.g₀) 0
  let b : 𝓑.U := 𝓑.B.toJet (Eu 𝓑.A.N) ψ
  have hE' : ContDiff ℝ ∞ E := by
    have h1 := (𝓑.family.contDiff_energy _ (isSmoothPath_line 𝓑.g₀ 0)).comp
      (contDiff_prodMk_right (𝕜 := ℝ) (n := ∞) (0 : ℝ))
    simpa [Function.comp_def, family] using h1
  have hJ : HasFDerivAt (𝓑.family.grad 𝓑.g₀) J 0 :=
    ((𝓑.family.contDiff_grad_const 𝓑.g₀).differentiable (by simp) 0).hasFDerivAt
  have h2 : HasFDerivAt (fun u => fderiv ℝ E u b) (((𝓑.B.pairing 𝓑.μ).flip b) ∘L J) 0 := by
    have h3 := ((𝓑.B.pairing 𝓑.μ).flip b).hasFDerivAt.comp (0 : 𝓑.U) hJ
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    exact 𝓑.areaGrad_spec 𝓑.g₀ u b
  have h4 : HasFDerivAt (fun u => fderiv ℝ E u b)
      ((ContinuousLinearMap.apply ℝ ℝ b) ∘L fderiv ℝ (fderiv ℝ E) 0) 0 := by
    have h5 : ContDiff ℝ ∞ (fderiv ℝ E) := hE'.fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp (0 : 𝓑.U)
      (h5.differentiable (by simp) 0).hasFDerivAt
  have h6 := congrArg (fun L => L (𝓑.B.toJet (Eu 𝓑.A.N) φ)) (h2.unique h4)
  have h7 : 𝓑.B.pairing 𝓑.μ (J (𝓑.B.toJet (Eu 𝓑.A.N) φ)) b =
      fderiv ℝ (fderiv ℝ E) 0 (𝓑.B.toJet (Eu 𝓑.A.N) φ) b := h6
  have h9 : fderiv ℝ (fderiv ℝ E) 0 (𝓑.B.toJet (Eu 𝓑.A.N) φ) b = _ :=
    𝓑.B.fderiv_fderiv_lagEnergy 𝓑.μ (𝓑.contDiff_lag_const 𝓑.g₀) φ ψ
  rw [𝓑.B.pairing_apply, h9] at h7
  have h8 : ∀ x : 𝓑.B.Pt, (𝓑.B.jet1At b x).1 = ψ x := fun x =>
    congrArg Prod.fst (𝓑.B.jet1At_toJet ψ x)
  simp only [h8] at h7
  refine h7.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  exact hR φ ψ x

end Base

end DistinctAreas
