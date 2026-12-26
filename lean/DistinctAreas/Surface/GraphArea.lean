/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.AreaLagrangian
public import DistinctAreas.Surface.GramForm

/-!
# The area Lagrangian on the jets of smooth functions

At the jet of a smooth function `u` the area Lagrangian is the area density of the map `F₀ + P u`
relative to the metric `f₀^* g₀`, for all metrics near `g₀` and all small jets.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {m n : ℕ} {M : ClosedManifold n} {S : ClosedManifold m}

/-! ### The embedding and the retraction -/

namespace Ambient

variable (B : Ambient S) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem e_mem_one (x : S) : B.e.1 x ∈ B.O₁ := B.range_subset (mem_range_self x)

theorem mdifferentiableAt_retraction {z : Eu B.N} (hz : z ∈ B.O₁) :
    MDifferentiableAt (𝓡 B.N) (𝓡 m) B.ρ z :=
  (B.smooth.contMDiffAt (B.isOpen.mem_nhds (B.subset_O hz))).mdifferentiableAt (by simp)

theorem differentiableAt_normalPart {z : Eu B.N} (hz : z ∈ B.O₁) : DifferentiableAt ℝ B.q z := by
  have h1 : ContDiffOn ℝ ∞ (fun z => B.e.1 (B.ρ z)) B.O :=
    contMDiffOn_iff_contDiffOn.1 (B.e.2.1.comp_contMDiffOn B.smooth)
  exact differentiableAt_id.sub
    ((h1.contDiffAt (B.isOpen.mem_nhds (B.subset_O hz))).differentiableAt (by simp))

/-- The derivative of the retraction is a left inverse of the derivative of the embedding. -/
theorem dρ_mfderiv (x : S) (v : Eu m) :
    B.dρ (B.e.1 x) (mfderiv (𝓡 m) (𝓡 B.N) B.e.1 x v) = v := by
  have h1 := mfderiv_comp_apply x (B.mdifferentiableAt_retraction (B.e_mem_one x))
    (B.e.2.1.mdifferentiableAt (by simp)) v
  rw [show B.ρ ∘ B.e.1 = id from funext B.retract, mfderiv_id] at h1
  exact h1.symm

/-- The derivative of the normal part vanishes on the tangent vectors of a map into `S`. -/
theorem fderiv_q_mfderiv {l : ℕ} {T : ClosedManifold l} {f : T → S}
    (hf : ContMDiff (𝓡 l) (𝓡 m) ∞ f) (x : T) (v : Eu l) :
    fderiv ℝ B.q (B.e.1 (f x)) (mfderiv (𝓡 l) (𝓡 B.N) (B.e.1 ∘ f) x v) = 0 := by
  have h1 := mfderiv_comp_apply (I' := 𝓡 B.N) (I'' := 𝓡 B.N) (g := B.q) (f := B.e.1 ∘ f) x
    (B.differentiableAt_normalPart (B.e_mem_one (f x))).mdifferentiableAt
    ((B.e.2.1.comp hf).mdifferentiableAt (by simp)) v
  have h2 : B.q ∘ B.e.1 ∘ f = fun _ => 0 := funext fun y => by simp [q, B.retract]
  rw [h2, mfderiv_const, mfderiv_eq_fderiv] at h1
  exact h1.symm

/-- The derivatives `X_a φ` in terms of the derivative of `φ`. -/
theorem D_eq_mfderiv {φ : S → W} (hφ : ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ φ) (x : S) (a : Fin B.N) :
    B.D φ x a = mfderiv (𝓡 m) 𝓘(ℝ, W) φ x
      (B.dρ (B.e.1 x) (EuclideanSpace.single a (1 : ℝ))) := by
  have h1 := mfderiv_comp_apply_of_eq (I := 𝓡 B.N) (I' := 𝓡 m) (I'' := 𝓘(ℝ, W)) (g := φ)
    (f := B.ρ) (x := B.e.1 x) (y := x) (hφ.mdifferentiableAt (by simp))
    (B.mdifferentiableAt_retraction (B.e_mem_one x)) (B.retract x) (EuclideanSpace.single a (1 : ℝ))
  rw [mfderiv_eq_fderiv] at h1
  exact h1

theorem differentiableAt_comp_retraction (φ : Smth S W) (x : S) :
    DifferentiableAt ℝ (φ ∘ B.ρ) (B.e.1 x) :=
  ((contMDiffOn_iff_contDiffOn.1 (φ.contMDiff.comp_contMDiffOn B.smooth)).contDiffAt
    (B.isOpen.mem_nhds (B.subset_O (B.e_mem_one x)))).differentiableAt (by simp)

/-- The normal part of the scalar products at the points of `S`. -/
theorem bil_normal_at_e (x : S) (v w : Eu B.N) : BForm.bil (B.normal (B.e.1 x)) v w =
    inner ℝ (fderiv ℝ B.q (B.e.1 x) v) (fderiv ℝ B.q (B.e.1 x) w) := by
  rw [normal, B.cutoff_one _ (B.e_mem_one x), sub_self, zero_smul, add_zero, one_smul,
    bil_pulledNormal]

/-- The field of a metric at a point of `S`: a tangential and a normal part. -/
theorem bil_metric_at_e (h : SymTensor m S) (x : S) (v w : Eu B.N) :
    BForm.bil (B.metric h (B.e.1 x)) v w =
      form h x (B.dρ (B.e.1 x) v) (B.dρ (B.e.1 x) w) +
        inner ℝ (fderiv ℝ B.q (B.e.1 x) v) (fderiv ℝ B.q (B.e.1 x) w) := by
  have h1 := B.bil_metric_of_mem h (B.e_mem_one x) v w
  have h2 : form h (B.ρ (B.e.1 x)) (B.dρ (B.e.1 x) v) (B.dρ (B.e.1 x) w) =
      form h x (B.dρ (B.e.1 x) v) (B.dρ (B.e.1 x) w) := by rw [B.retract]
  exact h1.trans (congrArg (· + _) h2)

/-- The matrix of the field of a Riemannian metric is positive definite. -/
theorem posDef_metric {h : SymTensor m S} (hh : h ∈ Met m S) (z : Eu B.N) :
    (B.metric h z).mat.PosDef := by
  obtain ⟨c, hc, hpos⟩ := B.exists_metric_pos hh
  exact posDef_formMat (a := BForm.bil (B.metric h z)) (B.bil_metric_symm h z) fun v hv =>
    lt_of_lt_of_le (by have := norm_pos_iff.2 hv; positivity) (hpos z v)

end Ambient

/-- The matrix of a Riemannian metric is positive definite. -/
theorem posDef_form {h : SymTensor m S} (hh : h ∈ Met m S) (x : S) :
    (formMat (form h x)).PosDef :=
  posDef_formMat (form_symm h x) fun v hv => hh x v hv

/-- The pull-back of a scalar product under a linear map. -/
noncomputable def BForm.pullBack {N : ℕ} (b : BForm (Eu N)) (T : Eu m →L[ℝ] Eu N) : Bil m :=
  let b' : Eu N →L[ℝ] Eu N →L[ℝ] ℝ := b
  b'.bilinearComp T T

theorem BForm.pullBack_apply {N : ℕ} (b : BForm (Eu N)) (T : Eu m →L[ℝ] Eu N) (v w : Eu m) :
    b.pullBack T v w = BForm.bil b (T v) (T w) := rfl

/-- The derivative of a map into a Euclidean space, without the tangent spaces. -/
noncomputable def dEu {N : ℕ} (G : S → Eu N) (x : S) : Eu m →L[ℝ] Eu N :=
  mfderiv (𝓡 m) (𝓡 N) G x

/-- The derivative of a map into a manifold, without the tangent spaces. -/
noncomputable def dMan (f : S → M) (x : S) : Eu m →L[ℝ] Eu n := mfderiv (𝓡 m) (𝓡 n) f x

/-- The pull-back of a tensor under a map. -/
noncomputable def pullTensor (k : SymTensor n M) (f : S → M) (x : S) : Bil m :=
  (form k (f x)).bilinearComp (dMan f x) (dMan f x)

theorem pullTensor_apply (k : SymTensor n M) (f : S → M) (x : S) (v w : Eu m) :
    pullTensor k f x v w = form k (f x) (dMan f x v) (dMan f x w) := rfl

namespace Ambient

variable (A : Ambient M)

/-- The field of a metric on the derivative of a map `G` near `M`: the pull-back of the metric under
the projection of `G`, and a nonnegative part. -/
theorem bil_metric_map (g : SymTensor n M) {G : S → Eu A.N} (hG : ContMDiff (𝓡 m) (𝓡 A.N) ∞ G)
    {x : S} (hx : G x ∈ A.O₁) (v w : Eu m) :
    BForm.bil (A.metric g (G x)) (dEu G x v) (dEu G x w) = pullTensor g (A.ρ ∘ G) x v w +
      inner ℝ (fderiv ℝ A.q (G x) (dEu G x v)) (fderiv ℝ A.q (G x) (dEu G x w)) := by
  have h1 : ∀ v : Eu m, A.dρ (G x) (dEu G x v) = dMan (A.ρ ∘ G) x v := fun v =>
    (mfderiv_comp_apply x (A.mdifferentiableAt_retraction hx)
      (hG.mdifferentiableAt (by simp)) v).symm
  rw [A.bil_metric_of_mem g hx, pullTensor_apply, ← h1, ← h1]
  rfl

/-- The field of a tensor on the derivative of a map `G` near `M` is the pull-back of the tensor
under the projection of `G`. -/
theorem bil_tensor_map (k : SymTensor n M) {G : S → Eu A.N} (hG : ContMDiff (𝓡 m) (𝓡 A.N) ∞ G)
    {x : S} (hx : G x ∈ A.O₁) (v w : Eu m) :
    BForm.bil (A.tensor k (G x)) (dEu G x v) (dEu G x w) = pullTensor k (A.ρ ∘ G) x v w := by
  have h1 : ∀ v : Eu m, A.dρ (G x) (dEu G x v) = dMan (A.ρ ∘ G) x v := fun v =>
    (mfderiv_comp_apply x (A.mdifferentiableAt_retraction hx)
      (hG.mdifferentiableAt (by simp)) v).symm
  rw [A.bil_tensor_of_mem k hx, pullTensor_apply, ← h1, ← h1]
  rfl

theorem ρ_comp_e (f : S → M) : A.ρ ∘ A.e.1 ∘ f = f := funext fun x => A.retract (f x)

/-- For a map into `M` the field of a metric is the pull-back of the metric. -/
theorem bil_metric_embed (g : SymTensor n M) {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (x : S)
    (v w : Eu m) : BForm.bil (A.metric g (A.e.1 (f x))) (dEu (A.e.1 ∘ f) x v)
      (dEu (A.e.1 ∘ f) x w) = pullTensor g f x v w := by
  have h1 := A.bil_metric_map g (A.e.2.1.comp hf) (x := x) (A.e_mem_one (f x)) v w
  have h2 : ∀ v : Eu m, fderiv ℝ A.q (A.e.1 (f x)) (dEu (A.e.1 ∘ f) x v) = 0 :=
    A.fderiv_q_mfderiv hf x
  rw [A.ρ_comp_e] at h1
  refine h1.trans ?_
  change _ + inner ℝ (fderiv ℝ A.q (A.e.1 (f x)) (dEu (A.e.1 ∘ f) x v)) _ = _
  rw [h2, inner_zero_left, add_zero]

/-- For a map into `M` the field of a tensor is the pull-back of the tensor. -/
theorem bil_tensor_embed (k : SymTensor n M) {f : S → M} (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (x : S)
    (v w : Eu m) : BForm.bil (A.tensor k (A.e.1 (f x))) (dEu (A.e.1 ∘ f) x v)
      (dEu (A.e.1 ∘ f) x w) = pullTensor k f x v w := by
  have h1 := A.bil_tensor_map k (A.e.2.1.comp hf) (x := x) (A.e_mem_one (f x)) v w
  rw [A.ρ_comp_e] at h1
  exact h1

end Ambient

namespace Base

variable (𝓑 : Base M S)

/-! ### Jets of smooth functions -/

/-- The map `F₀ + P u`. -/
noncomputable def graph (u : Smth S (Eu 𝓑.A.N)) (x : S) : Eu 𝓑.A.N := 𝓑.F₀ x + 𝓑.P x (u x)

theorem contMDiff_graph (u : Smth S (Eu 𝓑.A.N)) : ContMDiff (𝓡 m) (𝓡 𝓑.A.N) ∞ (𝓑.graph u) :=
  𝓑.F₀.contMDiff.add (𝓑.P.contMDiff.clm_apply u.contMDiff)

/-- The position at the jet of `u` is the value of `F₀ + P u`. -/
theorem position_jet1 (u : Smth S (Eu 𝓑.A.N)) (x : S) :
    𝓑.position (𝓑.B.e.1 x) (𝓑.B.jet1 u x) = 𝓑.graph u x := by
  rw [position, 𝓑.B.ext_apply, 𝓑.B.ext_apply]
  rfl

/-- The product rule for `P u`. -/
theorem fderiv_P_apply (u : Smth S (Eu 𝓑.A.N)) (x : S) (a : Fin 𝓑.B.N) :
    fderiv ℝ (fun z => 𝓑.P (𝓑.B.ρ z) (u (𝓑.B.ρ z))) (𝓑.B.e.1 x)
      (EuclideanSpace.single a (1 : ℝ)) =
      𝓑.P x (𝓑.B.D u x a) + 𝓑.B.D 𝓑.P x a (u x) := by
  have h1 := (𝓑.B.differentiableAt_comp_retraction 𝓑.P x).hasFDerivAt.clm_apply
    (𝓑.B.differentiableAt_comp_retraction u x).hasFDerivAt
  have h2 := DFunLike.congr_fun h1.fderiv (EuclideanSpace.single a (1 : ℝ))
  refine h2.trans ?_
  simp only [Function.comp_apply, 𝓑.B.retract]
  rfl

/-- The derivatives of `F₀ + P u` in terms of the jet of `u`. -/
theorem tangent_jet1 (u : Smth S (Eu 𝓑.A.N)) (x : S) (a : Fin 𝓑.B.N) :
    𝓑.tangent (𝓑.B.e.1 x) (𝓑.B.jet1 u x) a =
      dEu (𝓑.graph u) x (𝓑.B.dρ (𝓑.B.e.1 x) (EuclideanSpace.single a (1 : ℝ))) := by
  have h1 := 𝓑.B.D_eq_mfderiv (𝓑.contMDiff_graph u) x a
  refine Eq.trans ?_ h1
  have h2 : DifferentiableAt ℝ (fun z => 𝓑.P (𝓑.B.ρ z) (u (𝓑.B.ρ z))) (𝓑.B.e.1 x) :=
    (𝓑.B.differentiableAt_comp_retraction 𝓑.P x).clm_apply
      (𝓑.B.differentiableAt_comp_retraction u x)
  have h3 : 𝓑.B.D (𝓑.graph u) x a = 𝓑.B.D 𝓑.F₀ x a +
      fderiv ℝ (fun z => 𝓑.P (𝓑.B.ρ z) (u (𝓑.B.ρ z))) (𝓑.B.e.1 x)
        (EuclideanSpace.single a (1 : ℝ)) := by
    change fderiv ℝ ((𝓑.F₀ ∘ 𝓑.B.ρ) + fun z => 𝓑.P (𝓑.B.ρ z) (u (𝓑.B.ρ z))) (𝓑.B.e.1 x) _ = _
    rw [fderiv_add (𝓑.B.differentiableAt_comp_retraction 𝓑.F₀ x) h2]
    rfl
  rw [h3, 𝓑.fderiv_P_apply, tangent, 𝓑.B.ext_apply, 𝓑.B.ext_apply, 𝓑.B.ext_apply, add_assoc]
  rfl

/-- If `P u = u` then the rest vanishes on the jet of `u`. -/
theorem rest_jet1 {u : Smth S (Eu 𝓑.A.N)} (hu : ∀ x, 𝓑.P x (u x) = u x) (x : S) :
    𝓑.rest (𝓑.B.e.1 x) (𝓑.B.jet1 u x) = 0 := by
  rw [rest, 𝓑.B.ext_apply]
  exact sub_eq_zero.2 (hu x).symm

/-- If `P u = u`, then the derivatives of `(1 - P) u` vanish. -/
theorem restD_jet1 {u : Smth S (Eu 𝓑.A.N)} (hu : ∀ x, 𝓑.P x (u x) = u x) (x : S)
    (a : Fin 𝓑.B.N) : 𝓑.restD (𝓑.B.e.1 x) (𝓑.B.jet1 u x) a = 0 := by
  have h1 := 𝓑.fderiv_P_apply u x a
  have h2 : (fun z => 𝓑.P (𝓑.B.ρ z) (u (𝓑.B.ρ z))) = u ∘ 𝓑.B.ρ := funext fun z => hu _
  rw [h2] at h1
  rw [restD, 𝓑.B.ext_apply, 𝓑.B.ext_apply, sub_sub, sub_eq_zero]
  exact h1

/-! ### The quotient of the determinants -/

/-- The tensor `f₀^* g₀` is a Riemannian metric. -/
theorem pull_mem_Met : 𝓑.pull ∈ Met m S := 𝓑.exists_pull.choose_spec.1

/-- The metric `f₀^* g₀` is the pull-back of `g₀`. -/
theorem form_pull (x : S) : form 𝓑.pull x = pullTensor 𝓑.g₀ 𝓑.f₀ x := by
  ext v w
  exact 𝓑.exists_pull.choose_spec.2 x v w

/-- The quotient of the determinants in the area Lagrangian, for any linear map that gives the
derivatives. -/
theorem gramJ_quot (x : S) (ξ : 𝓑.J1) (T : Eu m →L[ℝ] Eu 𝓑.A.N)
    (hT : ∀ a, 𝓑.tangent (𝓑.B.e.1 x) ξ a =
      T (𝓑.B.dρ (𝓑.B.e.1 x) (EuclideanSpace.single a (1 : ℝ)))) (b : BForm (Eu 𝓑.A.N)) :
    (𝓑.gramJ b (𝓑.B.e.1 x) ξ).det / (𝓑.B.metric 𝓑.pull (𝓑.B.e.1 x)).mat.det =
      (formMat (b.pullBack T)).det / (formMat (form 𝓑.pull x)).det := by
  refine det_extended_form (R := 𝓑.B.dρ (𝓑.B.e.1 x)) (J := dEu 𝓑.B.e.1 x)
    (Q := fderiv ℝ 𝓑.B.q (𝓑.B.e.1 x)) (𝓑.B.dρ_mfderiv x)
    (𝓑.B.fderiv_q_mfderiv (f := id) contMDiff_id x) _ _
    (posDef_form 𝓑.pull_mem_Met x).det_pos.ne' (fun i j => ?_) (fun i j => ?_)
    (𝓑.B.posDef_metric 𝓑.pull_mem_Met _).det_pos.ne'
  · rw [BForm.pullBack_apply, ← hT, ← hT, ← 𝓑.B.bil_normal_at_e]
    rfl
  · exact 𝓑.B.bil_metric_at_e 𝓑.pull x _ _

/-- The quotient of the determinants in the area Lagrangian for the metric `g`. -/
noncomputable def quot (g : SymTensor n M) (x : S) (ξ : 𝓑.J1) : ℝ :=
  (𝓑.gramJ (𝓑.A.metric g (𝓑.position (𝓑.B.e.1 x) ξ)) (𝓑.B.e.1 x) ξ).det /
    (𝓑.B.metric 𝓑.pull (𝓑.B.e.1 x)).mat.det

/-- The quotient of the determinants at the jet of a smooth function. -/
theorem quot_jet1 (g : SymTensor n M) (u : Smth S (Eu 𝓑.A.N)) (x : S) :
    𝓑.quot g x (𝓑.B.jet1 u x) =
      (formMat ((𝓑.A.metric g (𝓑.graph u x)).pullBack (dEu (𝓑.graph u) x))).det /
        (formMat (form 𝓑.pull x)).det := by
  rw [quot, 𝓑.gramJ_quot x _ _ (𝓑.tangent_jet1 u x), position_jet1]

/-- The quotient for a graph that lies in `M`. -/
theorem quot_embed (g : SymTensor n M) {u : Smth S (Eu 𝓑.A.N)} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hu : 𝓑.graph u = 𝓑.A.e.1 ∘ f) (x : S) :
    𝓑.quot g x (𝓑.B.jet1 u x) =
      (formMat (pullTensor g f x)).det / (formMat (form 𝓑.pull x)).det := by
  rw [quot_jet1, hu]
  congr 3
  ext v w
  exact 𝓑.A.bil_metric_embed g hf x v w

end Base

end DistinctAreas
