/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.AreaLagrangian
public import DistinctAreas.Surface.Lagrangian
public import DistinctAreas.Geometry.AreaVarifold
public import DistinctAreas.Geometry.PlaneIntegral
public import DistinctAreas.Main.Assembly
public import DistinctAreas.Surface.GraphEnergy
public import DistinctAreas.Surface.PlaneMap

/-!
# Closed minimal immersions are critical points of the functional

A closed minimal immersion near the base immersion that is a normal graph over it is a critical
point of the functional with the area Lagrangian. The value of the functional is the area, and the
derivative in the direction of a tensor is the derivative of the mass.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {m n : ℕ} {M : ClosedManifold n} {S : ClosedManifold m}

/-- A continuous function of two variables is continuous for a fixed first variable. -/
private theorem continuous_fix {X Y Z R : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace R] (F : X → Y → R)
    (h : Continuous fun p : X × Y => F p.1 p.2) (a : X) {y : Z → Y} (hy : Continuous y) :
    Continuous fun z => F a (y z) :=
  h.comp (continuous_const.prodMk hy)

namespace Base

variable (𝓑 : Base M S)

/-! ### The functional on smooth functions -/

/-- The functional at the jet of a smooth function. -/
theorem lagEnergy_toJet (ℓ : Eu 𝓑.B.N × 𝓑.J1 → ℝ) (u : Smth S (Eu 𝓑.A.N)) :
    𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) ℓ (𝓑.B.toJet (Eu 𝓑.A.N) u) =
      ∫ x : S, ℓ (𝓑.B.e.1 x, 𝓑.B.jet1 u x) ∂(areaMeasure 𝓑.pull S id) := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact congrArg (fun ξ => ℓ (𝓑.B.e.1 x, ξ)) (𝓑.B.jet1At_toJet u x)

/-- The functional for a fixed metric is differentiable. -/
theorem differentiable_lagEnergy (g : SymTensor n M) :
    Differentiable ℝ (𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g)) := by
  have : IsFiniteMeasure (𝓑.B.vol 𝓑.pull) := isFiniteMeasure_area 𝓑.pull
  have h1 := (𝓑.B.contDiff_lagEnergy (𝓑.B.vol 𝓑.pull)
    (𝓑.contDiff_lag (isSmoothPath_line g 0))).comp
      (contDiff_prodMk_right (𝕜 := ℝ) (n := ∞) (0 : ℝ))
  have h2 : 𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g) =
      (fun p : ℝ × 𝓑.B.JetSpace (Eu 𝓑.A.N) => 𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull)
        (fun z => 𝓑.lag (g + p.1 • (0 : SymTensor n M)) z) p.2) ∘ fun u => ((0 : ℝ), u) := by
    funext u
    simp
  rw [h2]
  exact h1.differentiable (by simp)

/-- The density at the jet of a smooth function is continuous. -/
theorem continuous_sqrt_quot (g : SymTensor n M) (u : Smth S (Eu 𝓑.A.N)) :
    Continuous fun x : S => √(𝓑.quot g x (𝓑.B.jet1 u x)) := by
  have h1 : Continuous fun x : S => ((x, 𝓑.B.jet1 u x) : S × 𝓑.J1) :=
    continuous_id.prodMk (𝓑.B.continuous_jet1 u)
  have h3 := 𝓑.continuous_quot (isSmoothPath_line g 0)
  have h2 := continuous_fix (fun (t : ℝ) (p : S × 𝓑.J1) =>
    𝓑.quot (g + t • (0 : SymTensor n M)) p.1 p.2) h3 0 h1
  exact (h2.congr fun x => by simp).sqrt

/-- The functional is the integral of the density plus the penalty. -/
theorem lagEnergy_eq {g : SymTensor n M} {w : Smth S (Eu 𝓑.A.N)} (hw : ∀ x, 𝓑.P x (w x) = w x)
    (ψ : Smth S (Eu 𝓑.A.N)) (c : ℝ)
    (hr : ∀ x, 1 / 2 < 𝓑.quot g x (𝓑.B.jet1 (w + c • ψ : Smth S (Eu 𝓑.A.N)) x)) :
    𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g) (𝓑.B.toJet (Eu 𝓑.A.N) (w + c • ψ)) =
      ∫ x : S, √(𝓑.quot g x (𝓑.B.jet1 (w + c • ψ : Smth S (Eu 𝓑.A.N)) x))
        ∂(areaMeasure 𝓑.pull S id) +
      c ^ 2 * ∫ x : S, 𝓑.penalty (𝓑.B.e.1 x) (𝓑.B.jet1 ψ x) ∂(areaMeasure 𝓑.pull S id) := by
  rw [lagEnergy_toJet, ← integral_const_mul, ← integral_add
    (integrable_area _ (𝓑.continuous_sqrt_quot g _))
    ((integrable_area _ (𝓑.continuous_penalty ψ)).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change 𝓑.lag g (𝓑.B.e.1 x, 𝓑.B.jet1 (w + c • ψ : Smth S (Eu 𝓑.A.N)) x) = _
  rw [𝓑.lag_jet1 g x (hr x)]
  refine congrArg₂ (· + ·) rfl ?_
  rw [𝓑.B.jet1_add_smul]
  exact 𝓑.penalty_add_smul _ _ c (𝓑.rest_jet1 hw x) (𝓑.restD_jet1 hw x)

/-! ### The gradient vanishes -/

/-- The projections of the graphs of `w + sin s ψ` form a smooth variation. -/
theorem contMDiff_variation (w ψ : Smth S (Eu 𝓑.A.N))
    (hO : ∀ (s : ℝ) (x : S), 𝓑.graph (w + Real.sin s • ψ) x ∈ 𝓑.A.O₁) :
    ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞
      fun p : ℝ × S => 𝓑.A.ρ (𝓑.graph (w + Real.sin p.1 • ψ) p.2) := by
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 𝓑.A.N) ∞
      fun p : ℝ × S => 𝓑.graph (w + Real.sin p.1 • ψ) p.2 := by
    have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ) ∞ fun p : ℝ × S => Real.sin p.1 :=
      Real.contDiff_sin.contMDiff.comp contMDiff_fst
    exact (𝓑.F₀.contMDiff.comp contMDiff_snd).add
      ((𝓑.P.contMDiff.comp contMDiff_snd).clm_apply
        ((w.contMDiff.comp contMDiff_snd).add (h2.smul (ψ.contMDiff.comp contMDiff_snd))))
  exact 𝓑.A.smooth.comp_contMDiff h1 fun p => 𝓑.A.subset_O (hO p.1 p.2)

/-- **The gradient vanishes**: the derivative of the functional at a minimal graph is zero in the
direction of a function `ψ`, if the functions `w + sin s ψ` stay in the region where the Lagrangian
is the area density. -/
theorem fderiv_eq_zero_of_region {g : SymTensor n M} (hg : g ∈ Met n M) {w : Smth S (Eu 𝓑.A.N)}
    (hw : ∀ x, 𝓑.P x (w x) = w x) {f : S → M} (hf : IsMinimalImmersion g S f)
    (hfw : 𝓑.graph w = 𝓑.A.e.1 ∘ f) (ψ : Smth S (Eu 𝓑.A.N))
    (hO : ∀ (s : ℝ) (x : S), 𝓑.graph (w + Real.sin s • ψ) x ∈ 𝓑.A.O₁)
    (hr : ∀ (s : ℝ) (x : S),
      1 / 2 < 𝓑.quot g x (𝓑.B.jet1 (w + Real.sin s • ψ : Smth S (Eu 𝓑.A.N)) x)) :
    fderiv ℝ (𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g)) (𝓑.B.toJet (Eu 𝓑.A.N) w)
      (𝓑.B.toJet (Eu 𝓑.A.N) ψ) = 0 := by
  let E := 𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g)
  let c : ℝ := ∫ x : S, 𝓑.penalty (𝓑.B.e.1 x) (𝓑.B.jet1 ψ x) ∂(areaMeasure 𝓑.pull S id)
  let Φ : ℝ × S → M := fun p => 𝓑.A.ρ (𝓑.graph (w + Real.sin p.1 • ψ) p.2)
  have hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ Φ := 𝓑.contMDiff_variation w ψ hO
  have h0 : w + Real.sin 0 • ψ = w := by simp
  have hΦ0 : ∀ x, Φ (0, x) = f x := by
    intro x
    change 𝓑.A.ρ (𝓑.graph (w + Real.sin 0 • ψ) x) = f x
    rw [h0, hfw]
    exact 𝓑.A.retract (f x)
  have h1 : HasDerivAt (fun s => (areaMeasure g S fun x => Φ (s, x)).real univ) 0 0 :=
    hf.critical Φ hΦ hΦ0
  have h2 : HasDerivAt (fun s => E (𝓑.B.toJet (Eu 𝓑.A.N) (w + Real.sin s • ψ)))
      (fderiv ℝ E (𝓑.B.toJet (Eu 𝓑.A.N) w) (𝓑.B.toJet (Eu 𝓑.A.N) ψ)) 0 := by
    have h3 : HasDerivAt (fun s => 𝓑.B.toJet (Eu 𝓑.A.N) (w + Real.sin s • ψ))
        (𝓑.B.toJet (Eu 𝓑.A.N) ψ) 0 := by
      have h4 := ((Real.hasDerivAt_sin 0).smul_const (𝓑.B.toJet (Eu 𝓑.A.N) ψ)).const_add
        (𝓑.B.toJet (Eu 𝓑.A.N) w)
      rw [Real.cos_zero, one_smul] at h4
      refine h4.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      change 𝓑.B.toJet (Eu 𝓑.A.N) (w + Real.sin s • ψ) = _
      rw [map_add, map_smul]
    have h4 : HasFDerivAt E (fderiv ℝ E (𝓑.B.toJet (Eu 𝓑.A.N) w))
        (𝓑.B.toJet (Eu 𝓑.A.N) (w + Real.sin 0 • ψ)) := by
      rw [h0]
      exact (𝓑.differentiable_lagEnergy g _).hasFDerivAt
    exact h4.comp_hasDerivAt (0 : ℝ) h3
  have h3 : HasDerivAt (fun s => Real.sin s ^ 2 * c) 0 0 := by
    have h4 := ((Real.hasDerivAt_sin 0).fun_pow 2).mul_const c
    simpa using h4
  let δ : ℝ → ℝ := fun s => E (𝓑.B.toJet (Eu 𝓑.A.N) (w + Real.sin s • ψ)) - Real.sin s ^ 2 * c -
    (areaMeasure g S fun x => Φ (s, x)).real univ
  have hδ : HasDerivAt δ (fderiv ℝ E (𝓑.B.toJet (Eu 𝓑.A.N) w) (𝓑.B.toJet (Eu 𝓑.A.N) ψ) - 0 - 0) 0 :=
    (h2.sub h3).sub h1
  have hE : ∀ s, E (𝓑.B.toJet (Eu 𝓑.A.N) (w + Real.sin s • ψ)) - Real.sin s ^ 2 * c =
      ∫ x : S, √(𝓑.quot g x (𝓑.B.jet1 (w + Real.sin s • ψ : Smth S (Eu 𝓑.A.N)) x))
        ∂(areaMeasure 𝓑.pull S id) := fun s =>
    sub_eq_of_eq_add (𝓑.lagEnergy_eq hw ψ (Real.sin s) (hr s))
  have hpos : ∀ s, 0 ≤ δ s := by
    intro s
    refine sub_nonneg.2 ?_
    rw [hE]
    exact area_le_integral g 𝓑.pull_mem_Met (hΦ.comp (contMDiff_const.prodMk contMDiff_id))
      (𝓑.continuous_sqrt_quot g _) (fun x => Real.sqrt_nonneg _)
      fun x => 𝓑.relativeDensity_le hg _ (hO s x)
  have hzero : δ 0 = 0 := by
    refine sub_eq_zero.2 ?_
    rw [hE, h0, show (fun x => Φ (0, x)) = f from funext hΦ0]
    exact (area_eq_integral g 𝓑.pull_mem_Met hf.smooth (𝓑.continuous_sqrt_quot g _)
      (fun x => Real.sqrt_nonneg _) (𝓑.relativeDensity_embed g hf.smooth hfw)).symm
  have hmin : IsLocalMin δ 0 := Eventually.of_forall fun s => by rw [hzero]; exact hpos s
  have h5 := hmin.hasDerivAt_eq_zero hδ
  simpa using h5

/-! ### The derivative in the direction of a tensor -/

/-- The density in the Lagrangian is differentiable in the scalar product. -/
theorem differentiable_areaQ (z : Eu 𝓑.B.N) (ξ : 𝓑.J1) :
    Differentiable ℝ fun b => 𝓑.areaQ b z ξ := by
  have h2 : ∀ v w : Eu 𝓑.A.N, Differentiable ℝ fun b : BForm (Eu 𝓑.A.N) => BForm.bil b v w := by
    intro v w
    have h3 : Differentiable ℝ fun b : BForm (Eu 𝓑.A.N) => BForm.bil b :=
      (BForm.bil (V := Eu 𝓑.A.N)).differentiable
    exact (h3.clm_apply (differentiable_const v)).clm_apply (differentiable_const w)
  have h1 : Differentiable ℝ fun b => (𝓑.gramJ b z ξ).det := by
    simp only [Matrix.det_apply]
    refine Differentiable.fun_sum fun σ _ => Differentiable.fun_const_smul ?_ _
    intro b
    exact (HasFDerivAt.finsetProd fun i _ =>
      (Differentiable.add_const _ (h2 _ _) b).hasFDerivAt).differentiableAt
  have h4 : Differentiable ℝ fun b =>
      (𝓑.gramJ b z ξ).det / (𝓑.B.metric 𝓑.pull z).mat.det := by
    simp only [div_eq_mul_inv]
    exact h1.mul_const _
  exact Differentiable.comp (g := smoothSqrt)
    (exists_smooth_sqrt.choose_spec.1.differentiable (by simp)) h4

/-- The derivative of the Lagrangian in the direction of a tensor is the density times half the
trace. -/
theorem lagDeriv_jet1 {g : SymTensor n M} (hg : g ∈ Met n M) (k : SymTensor n M)
    {w : Smth S (Eu 𝓑.A.N)} {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) {x : S}
    (hi : Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) (hfw : 𝓑.graph w = 𝓑.A.e.1 ∘ f)
    (hr : 1 / 2 < 𝓑.quot g x (𝓑.B.jet1 w x)) :
    𝓑.lagDeriv g k (𝓑.B.e.1 x, 𝓑.B.jet1 w x) =
      √(𝓑.quot g x (𝓑.B.jet1 w x)) * (planeTrace g k (planeMap f x) / 2) := by
  set z := 𝓑.B.e.1 x with hz
  set ξ := 𝓑.B.jet1 w x with hξ
  set b₀ := 𝓑.A.metric g (𝓑.position z ξ) with hb₀
  set t := 𝓑.A.tensor k (𝓑.position z ξ) with ht
  set G := formMat (pullTensor g f x) with hG
  set K := formMat (pullTensor k f x) with hK
  set d := (formMat (form 𝓑.pull x)).det with hd
  have hGd : G.det ≠ 0 := (posDef_pullTensor hg hi).det_pos.ne'
  have hq : 𝓑.quot g x ξ = G.det / d := 𝓑.quot_embed g hf hfw x
  have hpos : 𝓑.position z ξ = 𝓑.A.e.1 (f x) := by
    rw [hz, hξ, position_jet1, hfw]
    rfl
  have h1 : ∀ s : ℝ, 𝓑.areaQ (b₀ + s • t) z ξ = smoothSqrt ((G + s • K).det / d) := by
    intro s
    have h2 : formMat ((b₀ + s • t).pullBack (dEu (𝓑.graph w) x)) = G + s • K := by
      ext i j
      have h3 := 𝓑.A.bil_metric_embed g hf x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ))
      have h4 := 𝓑.A.bil_tensor_embed k hf x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ))
      rw [← hpos, ← hfw] at h3 h4
      change BForm.bil (b₀ + s • t) _ _ = _
      rw [map_add, map_smul]
      exact congrArg₂ (fun a b => a + s * b) h3 h4
    rw [areaQ, 𝓑.gramJ_quot x ξ _ (𝓑.tangent_jet1 w x), h2]
  have h2 : HasDerivAt (fun s : ℝ => 𝓑.areaQ (b₀ + s • t) z ξ) (𝓑.lagDeriv g k (z, ξ)) 0 := by
    have h3 : HasDerivAt (fun s : ℝ => b₀ + s • t) t 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const t).const_add b₀
    have h4 : HasFDerivAt (fun b => 𝓑.areaQ b z ξ) (fderiv ℝ (fun b => 𝓑.areaQ b z ξ) b₀)
        (b₀ + (0 : ℝ) • t) := by
      rw [zero_smul, add_zero]
      exact (𝓑.differentiable_areaQ z ξ b₀).hasFDerivAt
    exact h4.comp_hasDerivAt (0 : ℝ) h3
  have h3 : HasDerivAt (fun s : ℝ => √((G + s • K).det / d))
      (G.det * (G⁻¹ * K).trace / d / (2 * √((G + (0 : ℝ) • K).det / d))) 0 := by
    refine ((hasDerivAt_det_line hGd K).div_const d).sqrt ?_
    rw [zero_smul, add_zero, ← hq]
    linarith
  have h4 : (fun s : ℝ => 𝓑.areaQ (b₀ + s • t) z ξ) =ᶠ[𝓝 0] fun s => √((G + s • K).det / d) := by
    have h5 : ContinuousAt (fun s : ℝ => (G + s • K).det / d) 0 :=
      ((hasDerivAt_det_line hGd K).div_const d).continuousAt
    have h6 : ∀ᶠ s : ℝ in 𝓝 0, 1 / 4 < (G + s • K).det / d := by
      refine continuousAt_const.eventually_lt h5 ?_
      rw [zero_smul, add_zero, ← hq]
      linarith
    filter_upwards [h6] with s hs
    rw [h1, smoothSqrt_eq hs.le]
  have h5 := h2.unique (h3.congr_of_eventuallyEq h4)
  rw [h5, planeTrace_planeMap hg k hi, zero_smul, add_zero, ← hq]
  have h6 : G.det * (G⁻¹ * K).trace / d = 𝓑.quot g x ξ * (G⁻¹ * K).trace := by
    rw [hq]
    ring
  have h7 : 0 < √(𝓑.quot g x ξ) := Real.sqrt_pos.2 (by linarith)
  have h8 : √(𝓑.quot g x ξ) * √(𝓑.quot g x ξ) = 𝓑.quot g x ξ := Real.mul_self_sqrt (by linarith)
  rw [h6, div_eq_iff (by positivity)]
  linear_combination (-(G⁻¹ * K).trace) * h8

/-- The derivative of the mass in the direction of a tensor is the derivative of the functional. -/
theorem massDerivative_eq {g : SymTensor n M} (hg : g ∈ Met n M) (k : SymTensor n M)
    {w : Smth S (Eu 𝓑.A.N)} {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) (hfw : 𝓑.graph w = 𝓑.A.e.1 ∘ f)
    (hr : ∀ x, 1 / 2 < 𝓑.quot g x (𝓑.B.jet1 w x)) :
    massDerivative g k (immersedVarifold g S f) =
      𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lagDeriv g k) (𝓑.B.toJet (Eu 𝓑.A.N) w) := by
  let q : S → ℝ := fun x => √(𝓑.quot g x (𝓑.B.jet1 w x))
  have hq : Continuous q := 𝓑.continuous_sqrt_quot g w
  have hq0 : ∀ x, 0 < q x := fun x => Real.sqrt_pos.2 (by linarith [hr x])
  have hl : Continuous fun x : S => 𝓑.lagDeriv g k (𝓑.B.e.1 x, 𝓑.B.jet1 w x) := by
    have h1 : Continuous fun x : S => ((𝓑.B.e.1 x, 𝓑.B.jet1 w x) : Eu 𝓑.B.N × 𝓑.J1) :=
      𝓑.B.e.2.1.continuous.prodMk (𝓑.B.continuous_jet1 w)
    have h3 := 𝓑.continuous_lagDeriv (isSmoothPath_line g 0) (isSmoothPath_line k 0)
    have h2 := continuous_fix (fun (t : ℝ) (p : Eu 𝓑.B.N × 𝓑.J1) =>
      𝓑.lagDeriv (g + t • (0 : SymTensor n M)) (k + t • (0 : SymTensor n M)) p) h3 0 h1
    exact h2.congr fun x => by simp
  have hld : ∀ x, 𝓑.lagDeriv g k (𝓑.B.e.1 x, 𝓑.B.jet1 w x) =
      q x * (planeTrace g k (planeMap f x) / 2) := fun x =>
    𝓑.lagDeriv_jet1 hg k hf (hi x) hfw (hr x)
  have hc : Continuous ((fun P : Plane n M => planeTrace g k P / 2) ∘ planeMap f) := by
    refine (hl.div hq fun x => (hq0 x).ne').congr fun x => ?_
    rw [Pi.div_apply, hld, mul_div_cancel_left₀ _ (hq0 x).ne']
    rfl
  have h1 : massDerivative g k (immersedVarifold g S f) =
      ∫ x, planeTrace g k (planeMap f x) / 2 ∂(areaMeasure g S f) :=
    (integral_map_of_continuous_comp (areaMeasure g S f) (continuous_planeMap hf hi) hc).2
  rw [h1, areaMeasure_eq_withDensity g 𝓑.pull_mem_Met hf, lagEnergy_toJet]
  simp_rw [𝓑.relativeDensity_embed g hf hfw]
  rw [integral_withDensity_eq_integral_toReal_smul hq.measurable.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (ENNReal.ofReal (q x)).toReal • (planeTrace g k (planeMap f x) / 2) = _
  rw [ENNReal.toReal_ofReal (hq0 x).le]
  exact (hld x).symm

end Base

/-- **Minimal immersions near the base immersion are critical points**, with the right value and the
right derivatives. -/
theorem Base.exists_critical (𝓑 : Base M S) :
    ∃ U ∈ 𝓝 𝓑.g₀, ∃ r₀ > (0 : ℝ), ∀ g ∈ U ∩ Met n M, ∀ w : Smth S (Eu 𝓑.A.N),
      ‖𝓑.B.toJet (Eu 𝓑.A.N) w‖ ≤ r₀ → (∀ x, 𝓑.P x (w x) = w x) →
      ∀ f : S → M, IsMinimalImmersion g S f → (∀ x, 𝓑.A.e.1 (f x) = 𝓑.F₀ x + w x) →
        (∀ ψ : Smth S (Eu 𝓑.A.N), fderiv ℝ (𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g))
          (𝓑.B.toJet (Eu 𝓑.A.N) w) (𝓑.B.toJet (Eu 𝓑.A.N) ψ) = 0) ∧
        (immersedVarifold g S f).real univ =
          𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lag g) (𝓑.B.toJet (Eu 𝓑.A.N) w) ∧
        ∀ k : SymTensor n M, massDerivative g k (immersedVarifold g S f) =
          𝓑.B.lagEnergy (𝓑.B.vol 𝓑.pull) (𝓑.lagDeriv g k) (𝓑.B.toJet (Eu 𝓑.A.N) w) := by
  obtain ⟨U, hU, r, hr, hreg⟩ := 𝓑.exists_region
  refine ⟨U, hU, r / 2, half_pos hr, fun g hg w hwr hw f hf hfw => ?_⟩
  have hgr : 𝓑.graph w = 𝓑.A.e.1 ∘ f := by
    funext x
    change 𝓑.F₀ x + 𝓑.P x (w x) = _
    rw [hw]
    exact (hfw x).symm
  have hreg' : ∀ u : Smth S (Eu 𝓑.A.N), ‖𝓑.B.toJet (Eu 𝓑.A.N) u‖ < r → ∀ x,
      𝓑.graph u x ∈ 𝓑.A.O₁ ∧ 1 / 2 < 𝓑.quot g x (𝓑.B.jet1 u x) := by
    intro u hu x
    rw [← 𝓑.position_jet1]
    exact hreg g hg.1 x _ ((𝓑.B.norm_jet1_le u x).trans_lt hu)
  have hrw := fun x => (hreg' w (by linarith) x).2
  refine ⟨fun ψ => ?_, ?_, fun k => 𝓑.massDerivative_eq hg.2 k hf.smooth hf.immersion hgr hrw⟩
  · let J := 𝓑.B.toJet (Eu 𝓑.A.N)
    obtain ⟨c, hc, hcr⟩ : ∃ c : ℝ, 0 < c ∧ c * ‖J ψ‖ < r / 2 := by
      refine ⟨r / 2 / (‖J ψ‖ + 1), by positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (J ψ)]
    have h1 : ∀ s : ℝ, ‖J (w + Real.sin s • (c • ψ))‖ < r := by
      intro s
      have h2 : ‖Real.sin s • c • J ψ‖ ≤ c * ‖J ψ‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc.le]
        exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one s)
      rw [map_add, map_smul, map_smul]
      calc ‖J w + Real.sin s • c • J ψ‖ ≤ ‖J w‖ + ‖Real.sin s • c • J ψ‖ := norm_add_le _ _
        _ < r := by linarith
    have h2 := 𝓑.fderiv_eq_zero_of_region hg.2 hw hf hgr (c • ψ) (fun s x => (hreg' _ (h1 s) x).1)
      fun s x => (hreg' _ (h1 s) x).2
    rw [map_smul, map_smul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hc.ne'
  · have h1 : (immersedVarifold g S f).real univ = (areaMeasure g S f).real univ := by
      change ((areaMeasure g S f).map (planeMap f) univ).toReal = _
      rw [Measure.map_apply (continuous_planeMap hf.smooth hf.immersion).measurable
        MeasurableSet.univ, preimage_univ]
      rfl
    have h0 : w + (0 : ℝ) • w = w := by simp
    have h2 := 𝓑.lagEnergy_eq (g := g) hw w 0 (by rw [h0]; exact hrw)
    rw [h0] at h2
    rw [h1, h2, area_eq_integral g 𝓑.pull_mem_Met hf.smooth (𝓑.continuous_sqrt_quot g w)
      (fun x => Real.sqrt_nonneg _) (𝓑.relativeDensity_embed g hf.smooth hgr)]
    simp

end DistinctAreas
