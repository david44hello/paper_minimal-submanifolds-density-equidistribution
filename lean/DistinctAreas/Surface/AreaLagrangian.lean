/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.Frame
public import DistinctAreas.Geometry.AmbientSmooth
public import DistinctAreas.Geometry.AmbientPos
public import DistinctAreas.Surface.AreaPull

/-!
# The area of normal graphs as a functional with a smooth Lagrangian

Let `f₀ : S → M` be an immersion and `g₀` a metric on `M`. A function `u : S → ℝ^N` gives the map
`F₀ + P u`, where `F₀ = e ∘ f₀` and `P` is the orthogonal projection onto the normal spaces of `F₀`.
We write the area of this map as the integral of a smooth function of the first jet of `u`, and we
add half the square of the norm of `(1 - P) u` and of its derivative. The principal part of the
second derivative at `u = 0` is the principal form of the metric `f₀^* g₀`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {m n : ℕ}

/-- A smooth immersion `f₀ : S → M` of a closed manifold, a Riemannian metric `g₀` on the target,
and embeddings of both manifolds with their retractions. -/
structure Base (M : ClosedManifold n) (S : ClosedManifold m) where
  /-- The embedding of the target. -/
  A : Ambient M
  /-- The embedding of the source. -/
  B : Ambient S
  /-- The metric. -/
  g₀ : SymTensor n M
  metric_mem : g₀ ∈ Met n M
  /-- The immersion. -/
  f₀ : S → M
  smooth : ContMDiff (𝓡 m) (𝓡 n) ∞ f₀
  immersion : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f₀ x)

/-- There is a smooth function on the real line that is the square root for `s ≥ 1/4`. -/
theorem exists_smooth_sqrt : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ ∀ s, 1 / 4 ≤ s → σ s = √s :=
  AreaAux.exists_sqrt

/-- A smooth function that is the square root for `s ≥ 1/4`. -/
noncomputable def smoothSqrt : ℝ → ℝ := exists_smooth_sqrt.choose

/-- The matrix of a bilinear form for the standard basis. -/
noncomputable def BForm.mat {K : ℕ} (b : BForm (Eu K)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j =>
    BForm.bil b (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

namespace Ambient

variable {S : ClosedManifold m} (B : Ambient S) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The extension of a function on `S` to the Euclidean space. -/
noncomputable def ext (φ : S → W) (z : Eu B.N) : W := B.χ z • φ (B.ρ z)

theorem ext_apply (φ : S → W) (x : S) : B.ext φ (B.e.1 x) = φ x := by
  rw [ext, B.cutoff_one _ (B.range_subset (mem_range_self x)), B.retract, one_smul]

theorem contDiff_ext {φ : S → W} (hφ : ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ φ) : ContDiff ℝ ∞ (B.ext φ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ B.O
  · have h1 : ContDiffAt ℝ ∞ (φ ∘ B.ρ) z :=
      (contMDiffOn_iff_contDiffOn.1 (hφ.comp_contMDiffOn B.smooth)).contDiffAt
        (B.isOpen.mem_nhds hz)
    exact B.cutoff_smooth.contDiffAt.smul h1
  · have h1 : z ∉ tsupport B.χ := fun h => hz (B.cutoff_support h)
    have h2 : B.ext φ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with y hy
      rw [ext, hy]
      exact zero_smul _ _
    exact contDiffAt_const.congr_of_eventuallyEq h2

end Ambient

namespace Base

variable {M : ClosedManifold n} {S : ClosedManifold m} (𝓑 : Base M S)

/-- The immersion as a map into the Euclidean space. -/
noncomputable def F₀ : Smth S (Eu 𝓑.A.N) := ⟨fun x => 𝓑.A.e.1 (𝓑.f₀ x), 𝓑.A.e.2.1.comp 𝓑.smooth⟩

/-- The field of scalar products along the immersion is smooth. -/
theorem contMDiff_scal : ContMDiff (𝓡 m) 𝓘(ℝ, BForm (Eu 𝓑.A.N)) ∞
    fun x => 𝓑.A.metric 𝓑.g₀ (𝓑.F₀ x) :=
  (AreaAux.contDiff_metric 𝓑.A 𝓑.g₀).comp_contMDiff 𝓑.F₀.contMDiff

/-- The field of scalar products along the immersion. -/
noncomputable def scal : Smth S (BForm (Eu 𝓑.A.N)) := ⟨_, 𝓑.contMDiff_scal⟩

/-- The scalar products along the immersion are symmetric. -/
theorem scal_symm (x : S) (v w : Eu 𝓑.A.N) :
    BForm.bil (𝓑.scal x) v w = BForm.bil (𝓑.scal x) w v := 𝓑.A.bil_metric_symm 𝓑.g₀ _ v w

/-- The scalar product along the immersion on tangent vectors is the metric. -/
theorem scal_deriv (x : S) (v w : Eu m) :
    BForm.bil (𝓑.scal x) (AreaAux.dS 𝓑.F₀ x v) (AreaAux.dS 𝓑.F₀ x w) =
      form 𝓑.g₀ (𝓑.f₀ x) (mfderiv (𝓡 m) (𝓡 n) 𝓑.f₀ x v) (mfderiv (𝓡 m) (𝓡 n) 𝓑.f₀ x w) := by
  have h1 : ∀ v : Eu m, AreaAux.dS 𝓑.F₀ x v =
      AreaAux.dS (AreaAux.emb 𝓑.A) (𝓑.f₀ x) (mfderiv (𝓡 m) (𝓡 n) 𝓑.f₀ x v) := fun v =>
    DFunLike.congr_fun (mfderiv_comp x (AreaAux.mdifferentiableAt_e 𝓑.A _)
      ((𝓑.smooth x).mdifferentiableAt (by simp))) v
  rw [h1, h1]
  exact AreaAux.bil_metric_de 𝓑.A 𝓑.g₀ (𝓑.f₀ x) _ _

/-- The pull-back of the metric is a metric on `S`. -/
theorem exists_pull : ∃ h ∈ Met m S, ∀ (x : S) (v w : TangentSpace (𝓡 m) x),
    h.1 x v w = 𝓑.g₀.1 (𝓑.f₀ x) (mfderiv (𝓡 m) (𝓡 n) 𝓑.f₀ x v) (mfderiv (𝓡 m) (𝓡 n) 𝓑.f₀ x w) := by
  obtain ⟨h, hh⟩ := AreaAux.exists_pullback 𝓑.F₀.contMDiff 𝓑.scal.contMDiff 𝓑.scal_symm
  have h1 : ∀ (x : S) (v w : TangentSpace (𝓡 m) x), h.1 x v w = 𝓑.g₀.1 (𝓑.f₀ x)
      (mfderiv (𝓡 m) (𝓡 n) 𝓑.f₀ x v) (mfderiv (𝓡 m) (𝓡 n) 𝓑.f₀ x w) := fun x v w =>
    (hh x v w).trans (𝓑.scal_deriv x v w)
  refine ⟨h, fun x v hv => ?_, h1⟩
  rw [h1]
  refine 𝓑.metric_mem _ _ fun h2 => hv (𝓑.immersion x ?_)
  rw [h2, map_zero]

/-- The metric `f₀^* g₀` on `S`. -/
noncomputable def pull : SymTensor m S := 𝓑.exists_pull.choose

/-- The tensor `f₀^* g₀` is a metric. -/
theorem pull_mem_met : 𝓑.pull ∈ Met m S := 𝓑.exists_pull.choose_spec.1

/-- The metric `f₀^* g₀` in terms of the scalar products along the immersion. -/
theorem form_pull_scal (x : S) (v w : Eu m) : form 𝓑.pull x v w =
    BForm.bil (𝓑.scal x) (AreaAux.dS 𝓑.F₀ x v) (AreaAux.dS 𝓑.F₀ x w) :=
  (𝓑.exists_pull.choose_spec.2 x v w).trans (𝓑.scal_deriv x v w).symm

/-- The orthogonal projections onto the normal spaces form a smooth function. -/
theorem exists_normalProj : ∃ P : Smth S (Eu 𝓑.A.N →L[ℝ] Eu 𝓑.A.N), ∀ x,
    (∀ v : TangentSpace (𝓡 m) x, P x (mfderiv (𝓡 m) (𝓡 𝓑.A.N) 𝓑.F₀ x v) = 0) ∧
    (∀ (v : TangentSpace (𝓡 m) x) (w : Eu 𝓑.A.N),
      BForm.bil (𝓑.scal x) (mfderiv (𝓡 m) (𝓡 𝓑.A.N) 𝓑.F₀ x v) (P x w) = 0) ∧
    ∀ w : Eu 𝓑.A.N, (∀ v : TangentSpace (𝓡 m) x,
      BForm.bil (𝓑.scal x) (mfderiv (𝓡 m) (𝓡 𝓑.A.N) 𝓑.F₀ x v) w = 0) → P x w = w :=
  AreaAux.exists_projection 𝓑.B 𝓑.pull_mem_met 𝓑.F₀ 𝓑.scal 𝓑.scal_symm 𝓑.form_pull_scal

/-- The orthogonal projection onto the normal spaces. -/
noncomputable def P : Smth S (Eu 𝓑.A.N →L[ℝ] Eu 𝓑.A.N) := 𝓑.exists_normalProj.choose

/-- The map `P x` is the orthogonal projection onto the normal space at `x`. -/
theorem isNormalProj_P (x : S) : AreaAux.IsNormalProj 𝓑.F₀ 𝓑.scal x (𝓑.P x) :=
  𝓑.exists_normalProj.choose_spec x

/-- The first jets of functions `S → ℝ^N`. -/
abbrev J1 : Type := Jet1 𝓑.B.N (Eu 𝓑.A.N)

/-- The value of `F₀ + P u` at the point `z`, for the jet `ξ` of `u`. -/
noncomputable def position (z : Eu 𝓑.B.N) (ξ : 𝓑.J1) : Eu 𝓑.A.N :=
  𝓑.B.ext 𝓑.F₀ z + 𝓑.B.ext 𝓑.P z ξ.1

/-- The derivatives of `F₀ + P u`. -/
noncomputable def tangent (z : Eu 𝓑.B.N) (ξ : 𝓑.J1) (a : Fin 𝓑.B.N) : Eu 𝓑.A.N :=
  𝓑.B.ext (𝓑.B.D 𝓑.F₀) z a + 𝓑.B.ext 𝓑.P z (ξ.2 a) + 𝓑.B.ext (𝓑.B.D 𝓑.P) z a ξ.1

/-- The value of `(1 - P) u`. -/
noncomputable def rest (z : Eu 𝓑.B.N) (ξ : 𝓑.J1) : Eu 𝓑.A.N := ξ.1 - 𝓑.B.ext 𝓑.P z ξ.1

/-- The derivatives of `(1 - P) u`. -/
noncomputable def restD (z : Eu 𝓑.B.N) (ξ : 𝓑.J1) (a : Fin 𝓑.B.N) : Eu 𝓑.A.N :=
  ξ.2 a - 𝓑.B.ext 𝓑.P z (ξ.2 a) - 𝓑.B.ext (𝓑.B.D 𝓑.P) z a ξ.1

/-- The Gram matrix of the map `F₀ + P u` for the scalar product `b`, extended by the normal
directions of `S` in its Euclidean space. -/
noncomputable def gramJ (b : BForm (Eu 𝓑.A.N)) (z : Eu 𝓑.B.N) (ξ : 𝓑.J1) :
    Matrix (Fin 𝓑.B.N) (Fin 𝓑.B.N) ℝ :=
  Matrix.of fun a a' => BForm.bil b (𝓑.tangent z ξ a) (𝓑.tangent z ξ a') + (𝓑.B.normal z).mat a a'

/-- The density of the area of `F₀ + P u` for the scalar product `b`, relative to `f₀^* g₀`. -/
noncomputable def areaQ (b : BForm (Eu 𝓑.A.N)) (z : Eu 𝓑.B.N) (ξ : 𝓑.J1) : ℝ :=
  smoothSqrt ((𝓑.gramJ b z ξ).det / (𝓑.B.metric 𝓑.pull z).mat.det)

/-- Half the square of the norm of `(1 - P) u` and of its derivative. -/
noncomputable def penalty (z : Eu 𝓑.B.N) (ξ : 𝓑.J1) : ℝ :=
  (BForm.bil (𝓑.B.ext 𝓑.scal z) (𝓑.rest z ξ) (𝓑.rest z ξ) +
    ∑ a, ∑ a', ((𝓑.B.metric 𝓑.pull z).mat⁻¹ a a') *
      BForm.bil (𝓑.B.ext 𝓑.scal z) (𝓑.restD z ξ a) (𝓑.restD z ξ a')) / 2

/-- The Lagrangian of the area for the metric `g`. -/
noncomputable def lag (g : SymTensor n M) (q : Eu 𝓑.B.N × 𝓑.J1) : ℝ :=
  𝓑.areaQ (𝓑.A.metric g (𝓑.position q.1 q.2)) q.1 q.2 + 𝓑.penalty q.1 q.2

/-- The derivative of the Lagrangian in the direction of the tensor `k`. -/
noncomputable def lagDeriv (g k : SymTensor n M) (q : Eu 𝓑.B.N × 𝓑.J1) : ℝ :=
  fderiv ℝ (fun b => 𝓑.areaQ b q.1 q.2) (𝓑.A.metric g (𝓑.position q.1 q.2))
    (𝓑.A.tensor k (𝓑.position q.1 q.2))

section Smooth

/-- The position is a smooth function of the point and the jet. -/
theorem contDiff_position : ContDiff ℝ ∞ fun q : Eu 𝓑.B.N × 𝓑.J1 => 𝓑.position q.1 q.2 :=
  ((𝓑.B.contDiff_ext 𝓑.F₀.contMDiff).comp contDiff_fst).add
    (((𝓑.B.contDiff_ext 𝓑.P.contMDiff).comp contDiff_fst).clm_apply
      (contDiff_fst.comp contDiff_snd))

/-- The derivatives in a jet are smooth functions of the jet. -/
theorem contDiff_jet_snd (a : Fin 𝓑.B.N) :
    ContDiff ℝ ∞ fun q : Eu 𝓑.B.N × 𝓑.J1 => q.2.2 a :=
  contDiff_pi.1 (contDiff_snd.comp contDiff_snd) a

/-- The derivatives of the projection, applied to the value of the jet, are smooth. -/
theorem contDiff_extDP (a : Fin 𝓑.B.N) :
    ContDiff ℝ ∞ fun q : Eu 𝓑.B.N × 𝓑.J1 => 𝓑.B.ext (𝓑.B.D 𝓑.P) q.1 a q.2.1 :=
  (contDiff_pi.1 ((𝓑.B.contDiff_ext (𝓑.B.contMDiff_D 𝓑.P.contMDiff)).comp contDiff_fst)
    a).clm_apply (contDiff_fst.comp contDiff_snd)

/-- The tangent vectors are smooth functions of the point and the jet. -/
theorem contDiff_tangent (a : Fin 𝓑.B.N) :
    ContDiff ℝ ∞ fun q : Eu 𝓑.B.N × 𝓑.J1 => 𝓑.tangent q.1 q.2 a :=
  ((contDiff_pi.1 ((𝓑.B.contDiff_ext (𝓑.B.contMDiff_D 𝓑.F₀.contMDiff)).comp contDiff_fst) a).add
    (((𝓑.B.contDiff_ext 𝓑.P.contMDiff).comp contDiff_fst).clm_apply (𝓑.contDiff_jet_snd a))).add
    (𝓑.contDiff_extDP a)

/-- The value of `(1 - P) u` is a smooth function of the point and the jet. -/
theorem contDiff_rest : ContDiff ℝ ∞ fun q : Eu 𝓑.B.N × 𝓑.J1 => 𝓑.rest q.1 q.2 :=
  (contDiff_fst.comp contDiff_snd).sub
    (((𝓑.B.contDiff_ext 𝓑.P.contMDiff).comp contDiff_fst).clm_apply
      (contDiff_fst.comp contDiff_snd))

/-- The derivatives of `(1 - P) u` are smooth functions of the point and the jet. -/
theorem contDiff_restD (a : Fin 𝓑.B.N) :
    ContDiff ℝ ∞ fun q : Eu 𝓑.B.N × 𝓑.J1 => 𝓑.restD q.1 q.2 a :=
  ((𝓑.contDiff_jet_snd a).sub
    (((𝓑.B.contDiff_ext 𝓑.P.contMDiff).comp contDiff_fst).clm_apply (𝓑.contDiff_jet_snd a))).sub
    (𝓑.contDiff_extDP a)

/-- The entries of the matrix of the field of `f₀^* g₀` are smooth. -/
theorem contDiff_matG (a a' : Fin 𝓑.B.N) :
    ContDiff ℝ ∞ fun z => AreaAux.matG 𝓑.B 𝓑.pull z a a' :=
  (((BForm.bil (V := Eu 𝓑.B.N)).contDiff.comp (AreaAux.contDiff_metric 𝓑.B 𝓑.pull)).clm_apply
    contDiff_const).clm_apply contDiff_const

/-- The density of the area is a smooth function of the scalar product, the point and the jet. -/
theorem contDiff_areaQ : ContDiff ℝ ∞ fun p : BForm (Eu 𝓑.A.N) × Eu 𝓑.B.N × 𝓑.J1 =>
    𝓑.areaQ p.1 p.2.1 p.2.2 := by
  have h1 : ContDiff ℝ ∞ fun p : BForm (Eu 𝓑.A.N) × Eu 𝓑.B.N × 𝓑.J1 =>
      (𝓑.gramJ p.1 p.2.1 p.2.2).det := by
    refine AreaAux.contDiff_det fun a a' => ?_
    have h2 := fun c => (𝓑.contDiff_tangent c).comp
      (contDiff_snd (𝕜 := ℝ) (E := BForm (Eu 𝓑.A.N)) (F := Eu 𝓑.B.N × 𝓑.J1) (n := ∞))
    have h3 : ContDiff ℝ ∞ fun p : BForm (Eu 𝓑.A.N) × Eu 𝓑.B.N × 𝓑.J1 =>
        (𝓑.B.normal p.2.1).mat a a' :=
      (((BForm.bil (V := Eu 𝓑.B.N)).contDiff.comp (𝓑.B.contDiff_normal.comp
        (contDiff_fst.comp contDiff_snd))).clm_apply contDiff_const).clm_apply contDiff_const
    exact ((((BForm.bil (V := Eu 𝓑.A.N)).contDiff.comp contDiff_fst).clm_apply (h2 a)).clm_apply
      (h2 a')).add h3
  have h4 : ContDiff ℝ ∞ fun p : BForm (Eu 𝓑.A.N) × Eu 𝓑.B.N × 𝓑.J1 =>
      (𝓑.B.metric 𝓑.pull p.2.1).mat.det :=
    (AreaAux.contDiff_det 𝓑.contDiff_matG).comp (contDiff_fst.comp contDiff_snd)
  exact exists_smooth_sqrt.choose_spec.1.comp
    (h1.div h4 fun p => AreaAux.matG_det_ne_zero 𝓑.B 𝓑.pull_mem_met p.2.1)

/-- The penalty is a smooth function of the point and the jet. -/
theorem contDiff_penalty : ContDiff ℝ ∞ fun q : Eu 𝓑.B.N × 𝓑.J1 => 𝓑.penalty q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : Eu 𝓑.B.N × 𝓑.J1 => BForm.bil (𝓑.B.ext 𝓑.scal q.1) :=
    (BForm.bil (V := Eu 𝓑.A.N)).contDiff.comp
      ((𝓑.B.contDiff_ext 𝓑.scal.contMDiff).comp contDiff_fst)
  have h2 : ∀ a a', ContDiff ℝ ∞ fun q : Eu 𝓑.B.N × 𝓑.J1 =>
      ((𝓑.B.metric 𝓑.pull q.1).mat⁻¹ a a') := fun a a' =>
    (AreaAux.contDiff_inv 𝓑.contDiff_matG (AreaAux.matG_det_ne_zero 𝓑.B 𝓑.pull_mem_met) a a').comp
      contDiff_fst
  exact (((h1.clm_apply 𝓑.contDiff_rest).clm_apply 𝓑.contDiff_rest).add
    (ContDiff.sum fun a _ => ContDiff.sum fun a' _ => (h2 a a').mul
      ((h1.clm_apply (𝓑.contDiff_restD a)).clm_apply (𝓑.contDiff_restD a')))).div_const 2

/-- The field of scalar products at the position is smooth along paths of tensors. -/
theorem contDiff_metric_position {γ : ℝ → SymTensor n M} (hγ : IsSmoothPath γ) :
    ContDiff ℝ ∞ fun p : ℝ × Eu 𝓑.B.N × 𝓑.J1 =>
      𝓑.A.metric (γ p.1) (𝓑.position p.2.1 p.2.2) :=
  ((𝓑.A.contDiff_tensor hγ).comp
    (contDiff_fst.prodMk (𝓑.contDiff_position.comp contDiff_snd))).add
    (𝓑.A.contDiff_normal.comp (𝓑.contDiff_position.comp contDiff_snd))

end Smooth

/-- The Lagrangian is smooth along smooth paths of tensors. -/
theorem contDiff_lag {γ : ℝ → SymTensor n M} (hγ : IsSmoothPath γ) :
    ContDiff ℝ ∞ fun p : ℝ × Eu 𝓑.B.N × 𝓑.J1 => 𝓑.lag (γ p.1) p.2 :=
  (𝓑.contDiff_areaQ.comp ((𝓑.contDiff_metric_position hγ).prodMk contDiff_snd)).add
    (𝓑.contDiff_penalty.comp contDiff_snd)

/-- The time derivative of the Lagrangian along a path of tensors. -/
theorem hasDerivAt_lag {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') (t : ℝ)
    (q : Eu 𝓑.B.N × 𝓑.J1) :
    HasDerivAt (fun s => 𝓑.lag (γ s) q) (𝓑.lagDeriv (γ t) (γ' t) q) t := by
  have h1 : HasDerivAt (fun s => 𝓑.A.metric (γ s) (𝓑.position q.1 q.2))
      (𝓑.A.tensor (γ' t) (𝓑.position q.1 q.2)) t :=
    (𝓑.A.hasDerivAt_tensor hγ t _).add_const _
  have h2 := AreaAux.hasFDerivAt_partial (f := fun b (q : Eu 𝓑.B.N × 𝓑.J1) => 𝓑.areaQ b q.1 q.2)
    𝓑.contDiff_areaQ (𝓑.A.metric (γ t) (𝓑.position q.1 q.2)) q
  exact (h2.comp_hasDerivAt t h1).add_const _

/-- The derivative of the Lagrangian is continuous along smooth paths of tensors. -/
theorem continuous_lagDeriv {γ κ : ℝ → SymTensor n M} (hγ : IsSmoothPath γ) (hκ : IsSmoothPath κ) :
    Continuous fun p : ℝ × Eu 𝓑.B.N × 𝓑.J1 => 𝓑.lagDeriv (γ p.1) (κ p.1) p.2 := by
  have h1 : Continuous fun p : ℝ × Eu 𝓑.B.N × 𝓑.J1 =>
      𝓑.A.tensor (κ p.1) (𝓑.position p.2.1 p.2.2) :=
    ((𝓑.A.contDiff_tensor hκ).comp
      (contDiff_fst.prodMk (𝓑.contDiff_position.comp contDiff_snd))).continuous
  exact AreaAux.continuous_partial_comp (f := fun b (q : Eu 𝓑.B.N × 𝓑.J1) => 𝓑.areaQ b q.1 q.2)
    𝓑.contDiff_areaQ (𝓑.contDiff_metric_position hγ).continuous h1 continuous_snd

section SecondDerivative

/-- The derivative of the smooth square root at `1`. -/
theorem _root_.DistinctAreas.hasDerivAt_smoothSqrt : HasDerivAt smoothSqrt (1 / 2) 1 := by
  have h1 : smoothSqrt =ᶠ[𝓝 1] fun s => √s := by
    filter_upwards [Ioi_mem_nhds (show (1 / 4 : ℝ) < 1 by norm_num)] with s hs
    exact exists_smooth_sqrt.choose_spec.2 s (le_of_lt hs)
  have h2 := (Real.hasDerivAt_sqrt (one_ne_zero (α := ℝ))).congr_of_eventuallyEq h1
  exact h2.congr_deriv (by rw [Real.sqrt_one, mul_one])

variable (x : S) (C C' : Fin 𝓑.B.N → Eu 𝓑.A.N)

/-- The Gram matrix of the normal parts of the derivatives. -/
noncomputable def normalGram : Matrix (Fin 𝓑.B.N) (Fin 𝓑.B.N) ℝ :=
  Matrix.of fun a a' => BForm.bil (𝓑.scal x) (𝓑.P x (C a)) (𝓑.P x (C a'))

/-- The scalar product of the derivatives in the global frame. -/
noncomputable def frameForm : ℝ :=
  ∑ a, ∑ a', (AreaAux.matG 𝓑.B 𝓑.pull (AreaAux.emb 𝓑.B x))⁻¹ a a' *
    BForm.bil (𝓑.scal x) (C a) (C' a')

/-- The position for a jet with the value zero is a point of the immersion. -/
theorem position_zero : 𝓑.position (AreaAux.emb 𝓑.B x) (0, C) = 𝓑.F₀ x := by
  rw [position, map_zero, add_zero]
  exact 𝓑.B.ext_apply _ x

/-- The tangent vectors for a jet with the value zero. -/
theorem tangent_zero (t : ℝ) (a : Fin 𝓑.B.N) : 𝓑.tangent (AreaAux.emb 𝓑.B x) (0, t • C) a =
    𝓑.B.D 𝓑.F₀ x a + t • 𝓑.P x (C a) := by
  have h1 : 𝓑.B.ext (𝓑.B.D 𝓑.F₀) (AreaAux.emb 𝓑.B x) = 𝓑.B.D 𝓑.F₀ x := 𝓑.B.ext_apply _ x
  have h2 : 𝓑.B.ext 𝓑.P (AreaAux.emb 𝓑.B x) = 𝓑.P x := 𝓑.B.ext_apply _ x
  rw [tangent, h1, h2, map_zero, add_zero, ← map_smul]
  rfl

/-- The Gram matrix for a jet with the value zero. -/
theorem gramJ_zero (t : ℝ) : 𝓑.gramJ (𝓑.scal x) (AreaAux.emb 𝓑.B x) (0, t • C) =
    AreaAux.matG 𝓑.B 𝓑.pull (AreaAux.emb 𝓑.B x) + t ^ 2 • 𝓑.normalGram x C := by
  ext a a'
  have h1 : ∀ (c : Fin 𝓑.B.N) (w : Eu 𝓑.A.N),
      BForm.bil (𝓑.scal x) (𝓑.B.D 𝓑.F₀ x c) (𝓑.P x w) = 0 := by
    intro c w
    rw [AreaAux.D_eq 𝓑.B 𝓑.F₀.contMDiff]
    exact (𝓑.isNormalProj_P x).2.1 _ w
  have h2 : AreaAux.matG 𝓑.B 𝓑.pull (AreaAux.emb 𝓑.B x) a a' =
      BForm.bil (𝓑.scal x) (𝓑.B.D 𝓑.F₀ x a) (𝓑.B.D 𝓑.F₀ x a') +
        (𝓑.B.normal (AreaAux.emb 𝓑.B x)).mat a a' := by
    refine (AreaAux.bil_metric_split 𝓑.B 𝓑.pull x _ _).trans ?_
    rw [𝓑.form_pull_scal, ← AreaAux.D_eq 𝓑.B 𝓑.F₀.contMDiff, ← AreaAux.D_eq 𝓑.B 𝓑.F₀.contMDiff]
    rfl
  rw [Matrix.add_apply, h2, Matrix.smul_apply, gramJ, normalGram, Matrix.of_apply, Matrix.of_apply,
    𝓑.tangent_zero, 𝓑.tangent_zero]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [h1, 𝓑.scal_symm x (𝓑.P x (C a)) (𝓑.B.D 𝓑.F₀ x a'), h1]
  ring

/-- The penalty for a jet with the value zero. -/
theorem penalty_zero (t : ℝ) : 𝓑.penalty (AreaAux.emb 𝓑.B x) (0, t • C) =
    t ^ 2 * (𝓑.frameForm x (fun a => C a - 𝓑.P x (C a)) (fun a => C a - 𝓑.P x (C a)) / 2) := by
  have h1 : 𝓑.B.ext 𝓑.scal (AreaAux.emb 𝓑.B x) = 𝓑.scal x := 𝓑.B.ext_apply _ x
  have h2 : 𝓑.B.ext 𝓑.P (AreaAux.emb 𝓑.B x) = 𝓑.P x := 𝓑.B.ext_apply _ x
  have h3 : 𝓑.rest (AreaAux.emb 𝓑.B x) (0, t • C) = 0 := by rw [rest, map_zero, sub_zero]
  have h4 : ∀ a, 𝓑.restD (AreaAux.emb 𝓑.B x) (0, t • C) a = t • (C a - 𝓑.P x (C a)) := by
    intro a
    rw [restD, h2, map_zero, sub_zero, smul_sub, ← map_smul]
    rfl
  rw [penalty, h1, h3, map_zero, zero_add, frameForm, mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [h4, h4]
  simp only [map_smul, smul_apply, smul_eq_mul]
  change (AreaAux.matG 𝓑.B 𝓑.pull (AreaAux.emb 𝓑.B x))⁻¹ a a' * _ = _
  ring

/-- The Lagrangian for a jet with the value zero is a function of the square of its length. -/
theorem lag_zero (t : ℝ) : 𝓑.lag 𝓑.g₀ (AreaAux.emb 𝓑.B x, (0, t • C)) =
    smoothSqrt ((AreaAux.matG 𝓑.B 𝓑.pull (AreaAux.emb 𝓑.B x) + t ^ 2 • 𝓑.normalGram x C).det /
      (AreaAux.matG 𝓑.B 𝓑.pull (AreaAux.emb 𝓑.B x)).det) +
    t ^ 2 * (𝓑.frameForm x (fun a => C a - 𝓑.P x (C a)) (fun a => C a - 𝓑.P x (C a)) / 2) := by
  rw [← 𝓑.gramJ_zero, ← 𝓑.penalty_zero, lag, 𝓑.position_zero]
  rfl

/-- The inverse matrix of the field of `f₀^* g₀` is symmetric. -/
theorem matG_inv_symm (a a' : Fin 𝓑.B.N) :
    (AreaAux.matG 𝓑.B 𝓑.pull (AreaAux.emb 𝓑.B x))⁻¹ a a' =
      (AreaAux.matG 𝓑.B 𝓑.pull (AreaAux.emb 𝓑.B x))⁻¹ a' a := by
  conv_lhs => rw [← AreaAux.matG_symm, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]

/-- The scalar product of derivatives in the frame is symmetric. -/
theorem frameForm_symm : 𝓑.frameForm x C C' = 𝓑.frameForm x C' C := by
  rw [frameForm, frameForm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [𝓑.matG_inv_symm, 𝓑.scal_symm]

/-- The scalar product of derivatives in the frame is additive. -/
theorem frameForm_add (C₁ C₂ C' : Fin 𝓑.B.N → Eu 𝓑.A.N) :
    𝓑.frameForm x (C₁ + C₂) C' = 𝓑.frameForm x C₁ C' + 𝓑.frameForm x C₂ C' := by
  simp only [frameForm, Pi.add_apply, map_add, add_apply, mul_add, Finset.sum_add_distrib]

/-- The scalar product in the frame is the sum of a normal and a tangential part. -/
theorem frameForm_split : ((AreaAux.matG 𝓑.B 𝓑.pull (AreaAux.emb 𝓑.B x))⁻¹ *
    𝓑.normalGram x C).trace +
      𝓑.frameForm x (fun a => C a - 𝓑.P x (C a)) (fun a => C a - 𝓑.P x (C a)) =
    𝓑.frameForm x C C := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, frameForm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [← AreaAux.bil_normalProj 𝓑.B 𝓑.pull_mem_met 𝓑.F₀ 𝓑.scal 𝓑.scal_symm 𝓑.form_pull_scal
    (𝓑.isNormalProj_P x) (C a) (C a'), normalGram, Matrix.of_apply, 𝓑.scal_symm x (𝓑.P x (C a'))]
  ring

/-- The Lagrangian for the metric `g₀` is smooth. -/
theorem contDiff_lag_base : ContDiff ℝ ∞ (𝓑.lag 𝓑.g₀) := by
  have h1 := (𝓑.contDiff_lag (isSmoothPath_line 𝓑.g₀ 0)).comp
    (contDiff_const (c := (0 : ℝ)) |>.prodMk contDiff_id)
  have h2 : 𝓑.g₀ + (0 : ℝ) • (0 : SymTensor n M) = 𝓑.g₀ := by rw [smul_zero, add_zero]
  have h3 : 𝓑.lag 𝓑.g₀ = fun q => 𝓑.lag (𝓑.g₀ + (0 : ℝ) • (0 : SymTensor n M)) q := by rw [h2]
  rw [h3]
  exact h1

/-- The Lagrangian for the metric `g₀` is smooth in the jet. -/
theorem contDiff_lag_point (z : Eu 𝓑.B.N) : ContDiff ℝ ∞ fun ξ : 𝓑.J1 => 𝓑.lag 𝓑.g₀ (z, ξ) :=
  𝓑.contDiff_lag_base.comp (contDiff_const.prodMk contDiff_id)

/-- The second derivative of the Lagrangian at the jet zero. -/
noncomputable def lagHess (z : Eu 𝓑.B.N) : 𝓑.J1 →L[ℝ] 𝓑.J1 →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ fun ξ => 𝓑.lag 𝓑.g₀ (z, ξ)) 0

/-- The second derivative of the Lagrangian in the direction of a jet with the value zero. -/
theorem lagHess_diag : 𝓑.lagHess (AreaAux.emb 𝓑.B x) (0, C) (0, C) = 𝓑.frameForm x C C := by
  let G := AreaAux.matG 𝓑.B 𝓑.pull (AreaAux.emb 𝓑.B x)
  let c := 𝓑.frameForm x (fun a => C a - 𝓑.P x (C a)) (fun a => C a - 𝓑.P x (C a)) / 2
  have h0 : G.det ≠ 0 := AreaAux.matG_det_ne_zero 𝓑.B 𝓑.pull_mem_met _
  let p : ℝ → ℝ := fun τ => smoothSqrt ((G + τ • 𝓑.normalGram x C).det / G.det) + τ * c
  have h1 : ContDiff ℝ ∞ p := by
    have h2 : ContDiff ℝ ∞ fun τ : ℝ => (G + τ • 𝓑.normalGram x C).det :=
      AreaAux.contDiff_det fun a a' => contDiff_const.add (contDiff_id.mul contDiff_const)
    exact (exists_smooth_sqrt.choose_spec.1.comp (h2.div_const _)).add
      (contDiff_id.mul contDiff_const)
  have h3 : HasDerivAt p (1 / 2 * (G⁻¹ * 𝓑.normalGram x C).trace + 1 * c) 0 := by
    have h4 := AreaAux.hasDerivAt_det G (𝓑.normalGram x C) h0
    have h5 : HasDerivAt smoothSqrt (1 / 2) ((G + (0 : ℝ) • 𝓑.normalGram x C).det / G.det) := by
      rw [zero_smul, add_zero, div_self h0]
      exact hasDerivAt_smoothSqrt
    exact (h5.comp (0 : ℝ) h4).add ((hasDerivAt_id (0 : ℝ)).mul_const c)
  have h6 := AreaAux.fderiv_fderiv_diag (𝓑.contDiff_lag_point (AreaAux.emb 𝓑.B x)) h1
    ((0, C) : 𝓑.J1) (fun t => by
      rw [Prod.smul_mk, smul_zero]
      exact 𝓑.lag_zero x C t) h3
  refine h6.trans ?_
  rw [← 𝓑.frameForm_split]
  simp only [c, G]
  ring

/-- **The second derivative of the Lagrangian on derivatives**, in the global frame. -/
theorem lagHess_eq : 𝓑.lagHess (AreaAux.emb 𝓑.B x) (0, C) (0, C') = 𝓑.frameForm x C C' := by
  have h1 : ∀ ξ ξ', 𝓑.lagHess (AreaAux.emb 𝓑.B x) ξ ξ' = 𝓑.lagHess (AreaAux.emb 𝓑.B x) ξ' ξ :=
    ((𝓑.contDiff_lag_point _).contDiffAt (x := 0)).isSymmSndFDerivAt (by simp)
  exact AreaAux.polarization ((𝓑.lagHess (AreaAux.emb 𝓑.B x)).bilinearComp
    (ContinuousLinearMap.inr ℝ _ _) (ContinuousLinearMap.inr ℝ _ _)) (fun _ _ => h1 _ _)
    (𝓑.frameForm x) (𝓑.frameForm_add x) (𝓑.frameForm_symm x) (𝓑.lagHess_diag x) C C'

/-- The second derivative of the Lagrangian at the jet zero depends smoothly on the point. -/
theorem contDiff_lagHess : ContDiff ℝ ∞ 𝓑.lagHess := by
  have h1 : ContDiff ℝ ∞ (Function.uncurry fun (z : Eu 𝓑.B.N) (ξ : 𝓑.J1) =>
      fderiv ℝ (fun ξ' => 𝓑.lag 𝓑.g₀ (z, ξ')) ξ) := by
    have h2 : ContDiff ℝ ∞ (Function.uncurry fun (q : Eu 𝓑.B.N × 𝓑.J1) (ξ' : 𝓑.J1) =>
        𝓑.lag 𝓑.g₀ (q.1, ξ')) :=
      𝓑.contDiff_lag_base.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact ContDiff.fderiv (n := ∞) h2 contDiff_snd (by simp)
  exact ContDiff.fderiv (n := ∞) h1 contDiff_const (by simp)

/-- The part of the second derivative without products of two derivatives. -/
noncomputable def lagRest (z : Eu 𝓑.B.N) : BForm 𝓑.J1 :=
  let Q : 𝓑.J1 →L[ℝ] 𝓑.J1 := ContinuousLinearMap.inr ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _
  let R : 𝓑.J1 →L[ℝ] 𝓑.J1 →L[ℝ] ℝ := 𝓑.lagHess z - (𝓑.lagHess z).bilinearComp Q Q
  R

/-- The values of the part without products of two derivatives. -/
theorem bil_lagRest (z : Eu 𝓑.B.N) (ξ ξ' : 𝓑.J1) : BForm.bil (𝓑.lagRest z) ξ ξ' =
    𝓑.lagHess z ξ ξ' - 𝓑.lagHess z (0, ξ.2) (0, ξ'.2) := rfl

/-- The part without products of two derivatives depends smoothly on the point. -/
theorem contDiff_lagRest : ContDiff ℝ ∞ 𝓑.lagRest := by
  have h1 : ContDiff ℝ ∞ fun z => BForm.bil (𝓑.lagRest z) := by
    rw [contDiff_clm_apply_iff]
    intro ξ
    rw [contDiff_clm_apply_iff]
    intro ξ'
    simp only [bil_lagRest]
    exact ((𝓑.contDiff_lagHess.clm_apply contDiff_const).clm_apply contDiff_const).sub
      ((𝓑.contDiff_lagHess.clm_apply contDiff_const).clm_apply contDiff_const)
  exact h1

end SecondDerivative

/-- **The second derivative of the Lagrangian** at `u = 0` is the principal form of the metric
`f₀^* g₀`, up to a form without a product of two derivatives. -/
theorem exists_second_derivative : ∃ R : Smth S (BForm 𝓑.J1),
    (∀ x C C', BForm.bil (R x) (0, C) (0, C') = 0) ∧
    ∀ (φ ψ : Smth S (Eu 𝓑.A.N)) (x : S),
      fderiv ℝ (fderiv ℝ fun ξ => 𝓑.lag 𝓑.g₀ (𝓑.B.e.1 x, ξ)) 0 (𝓑.B.jet1 φ x) (𝓑.B.jet1 ψ x) =
        𝓑.B.gradForm 𝓑.pull x (𝓑.scal x) (𝓑.B.D φ x) (𝓑.B.D ψ x) +
          BForm.bil (R x) (𝓑.B.jet1 φ x) (𝓑.B.jet1 ψ x) := by
  refine ⟨⟨fun x => 𝓑.lagRest (AreaAux.emb 𝓑.B x),
    𝓑.contDiff_lagRest.comp_contMDiff 𝓑.B.e.2.1⟩, fun x C C' => ?_, fun φ ψ x => ?_⟩
  · exact (𝓑.bil_lagRest _ _ _).trans (sub_self _)
  · have h1 : 𝓑.B.gradForm 𝓑.pull x (𝓑.scal x) (𝓑.B.D φ x) (𝓑.B.D ψ x) =
        𝓑.lagHess (AreaAux.emb 𝓑.B x) (0, 𝓑.B.D φ x) (0, 𝓑.B.D ψ x) :=
      (AreaAux.gradForm_eq 𝓑.B 𝓑.pull_mem_met (𝓑.scal x) φ ψ x).trans (𝓑.lagHess_eq x _ _).symm
    rw [h1]
    refine Eq.trans ?_ (congrArg (_ + ·) (𝓑.bil_lagRest _ _ _)).symm
    exact (add_sub_cancel _ _).symm

end Base

end DistinctAreas
