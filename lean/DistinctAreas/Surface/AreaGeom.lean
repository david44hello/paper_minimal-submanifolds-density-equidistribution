/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.Frame
public import DistinctAreas.Surface.AreaAux
public import DistinctAreas.Geometry.AmbientSmooth
public import DistinctAreas.Geometry.AmbientPos

/-!
# Gram matrices, pull-back metrics and normal projections in the global frame

The derivative of the embedding of `S` and the derivative of the retraction give matrices `E` and
`R` with `R E = 1`. The matrix `G` of the field of a metric `h` at a point of `S` has the property
`R G⁻¹ Rᵀ = h⁻¹`. So the principal form and the projections onto normal spaces have formulas in the
global frame of the vector fields `X_a`, without charts.
-/

@[expose] public section

open scoped Manifold ContDiff Topology Matrix
open MeasureTheory Set Filter

namespace DistinctAreas

namespace AreaAux

/-- The embedding as a function. -/
noncomputable def emb {n : ℕ} {M : ClosedManifold n} (A : Ambient M) : M → Eu A.N := A.e.1

/-- The derivative of a function on a manifold, as a linear map on `ℝ^m`. -/
noncomputable def dS {m : ℕ} {S : ClosedManifold m} {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (φ : S → W) (x : S) : Eu m →L[ℝ] W := mfderiv (𝓡 m) 𝓘(ℝ, W) φ x

/-- The derivative on a vector space. -/
theorem mfderiv_flat {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : Eu k → W)
    (z v : Eu k) : (mfderiv (𝓡 k) 𝓘(ℝ, W) f z v : W) = fderiv ℝ f z v := by
  rw [mfderiv_eq_fderiv]
  rfl

section Ambient

variable {n : ℕ} {M : ClosedManifold n} (A : Ambient M)

/-- The manifold lies in the neighbourhood of the retraction. -/
theorem mem_O (p : M) : emb A p ∈ A.O := A.subset_O (A.range_subset (mem_range_self p))

/-- The embedding is differentiable. -/
theorem mdifferentiableAt_e (p : M) : MDifferentiableAt (𝓡 n) (𝓡 A.N) (emb A) p :=
  (A.e.2.1 p).mdifferentiableAt (by simp)

/-- The retraction is differentiable at the points of the manifold. -/
theorem mdifferentiableAt_ρ (p : M) : MDifferentiableAt (𝓡 A.N) (𝓡 n) A.ρ (emb A p) :=
  (A.smooth.contMDiffAt (A.isOpen.mem_nhds (mem_O A p))).mdifferentiableAt (by simp)

/-- The retraction is a left inverse of the embedding. -/
theorem ρ_emb (p : M) : A.ρ (emb A p) = p := A.retract p

/-- The derivative of the retraction is a left inverse of the derivative of the embedding. -/
theorem dρ_de (p : M) (v : Eu n) :
    A.dρ (emb A p) (dS (emb A) p v) = v := by
  have h1 := mfderiv_comp p (mdifferentiableAt_ρ A p) (mdifferentiableAt_e A p)
  have h2 : A.ρ ∘ emb A = id := funext (ρ_emb A)
  have h3 : (mfderiv (𝓡 n) (𝓡 n) (A.ρ ∘ emb A) p v : Eu n) = v := by
    rw [h2, mfderiv_id]
    rfl
  exact (DFunLike.congr_fun h1 v).symm.trans h3

/-- The difference to the retraction has the derivative zero along the manifold. -/
theorem dq_de (p : M) (v : Eu n) :
    fderiv ℝ A.q (emb A p) (dS (emb A) p v) = 0 := by
  have h0 : MDifferentiableAt (𝓡 A.N) (𝓡 A.N) (emb A ∘ A.ρ) (emb A p) := by
    refine MDifferentiableAt.comp (emb A p) ?_ (mdifferentiableAt_ρ A p)
    exact mdifferentiableAt_e A _
  have h1 : MDifferentiableAt (𝓡 A.N) (𝓡 A.N) A.q (emb A p) :=
    (differentiableAt_id.sub h0.differentiableAt).mdifferentiableAt
  have h2 := mfderiv_comp p h1 (mdifferentiableAt_e A p)
  have h3 : A.q ∘ emb A = fun _ => 0 := funext fun x => by
    change emb A x - emb A (A.ρ (emb A x)) = 0
    rw [ρ_emb, sub_self]
  have h4 : (mfderiv (𝓡 n) (𝓡 A.N) (A.q ∘ emb A) p v : Eu A.N) = 0 := by
    rw [h3, mfderiv_const]
    rfl
  rw [← mfderiv_flat]
  exact (DFunLike.congr_fun h2 v).symm.trans h4

/-- The field of a metric at a point of the manifold. -/
theorem bil_metric_e (g : SymTensor n M) (p : M) (v w : Eu A.N) :
    BForm.bil (A.metric g (emb A p)) v w =
      form g p (A.dρ (emb A p) v) (A.dρ (emb A p) w) +
        inner ℝ (fderiv ℝ A.q (emb A p) v) (fderiv ℝ A.q (emb A p) w) := by
  have h1 : form g (A.ρ (emb A p)) = form g p := by rw [ρ_emb]
  have h2 := A.bil_metric_of_mem g (A.range_subset (mem_range_self p)) v w
  rw [← h1]
  exact h2

/-- The field of a metric at a point of the manifold, with the part that does not depend on it. -/
theorem bil_metric_split (g : SymTensor n M) (p : M) (v w : Eu A.N) :
    BForm.bil (A.metric g (emb A p)) v w =
      form g p (A.dρ (emb A p) v) (A.dρ (emb A p) w) + BForm.bil (A.normal (emb A p)) v w := by
  have h1 : form g (A.ρ (emb A p)) = form g p := by rw [ρ_emb]
  have h2 := A.bil_tensor_of_mem g (A.range_subset (mem_range_self p)) v w
  rw [← h1, Ambient.metric, map_add, add_apply, add_apply]
  exact congrArg (· + _) h2

/-- The field of a metric on tangent vectors of the manifold is the metric. -/
theorem bil_metric_de (g : SymTensor n M) (p : M) (v w : Eu n) :
    BForm.bil (A.metric g (emb A p)) (dS (emb A) p v)
      (dS (emb A) p w) = form g p v w := by
  rw [bil_metric_e, dρ_de, dρ_de, dq_de, inner_zero_left, add_zero]

/-- The field of a metric is smooth. -/
theorem contDiff_metric (g : SymTensor n M) : ContDiff ℝ ∞ (A.metric g) := by
  have h1 := A.contDiff_tensor (isSmoothPath_line g 0)
  have h2 : ContDiff ℝ ∞ fun z : Eu A.N => ((0 : ℝ), z) := contDiff_prodMk_right 0
  have h3 : (fun z : Eu A.N => A.tensor (g + (0 : ℝ) • (0 : SymTensor n M)) z) = A.tensor g := by
    rw [smul_zero, add_zero]
  have h4 : ContDiff ℝ ∞ (A.tensor g) := h3 ▸ h1.comp h2
  exact h4.add A.contDiff_normal

end Ambient

section Frame

/-- A vector is the sum of its coordinates times the standard basis vectors. -/
theorem sum_single {k : ℕ} (v : Eu k) :
    ∑ a, v a • (EuclideanSpace.single a (1 : ℝ) : Eu k) = v := by
  simpa using (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr v

/-- A linear map is determined by its values on the standard basis. -/
theorem map_sum_single {k : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : Eu k →L[ℝ] W) (v : Eu k) :
    L v = ∑ a, v a • L (EuclideanSpace.single a (1 : ℝ) : Eu k) := by
  conv_lhs => rw [← sum_single v]
  simp only [map_sum, map_smul]

variable {m : ℕ} {S : ClosedManifold m} (B : Ambient S) {W : Type} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The derivative `X_a φ` is the derivative of `φ` in the direction `dρ (e_a)`. -/
theorem D_eq {φ : S → W} (hφ : ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ φ) (x : S) (a : Fin B.N) :
    B.D φ x a = dS φ x
      (B.dρ (emb B x) (EuclideanSpace.single a (1 : ℝ))) := by
  have h1 : MDifferentiableAt (𝓡 m) 𝓘(ℝ, W) φ (B.ρ (emb B x)) :=
    (hφ _).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp (emb B x) h1 (mdifferentiableAt_ρ B x)
  have h3 : ∀ (y : S) (u : Eu m), y = x →
      dS φ y u = dS φ x u := by
    rintro y u rfl
    rfl
  rw [← h3 (B.ρ (emb B x)) _ (ρ_emb B x)]
  change fderiv ℝ (φ ∘ B.ρ) (emb B x) _ = _
  rw [← mfderiv_flat]
  exact DFunLike.congr_fun h2 _

/-- The derivative in the direction of a tangent vector is a combination of the fields `X_a φ`. -/
theorem dS_eq_along {φ : S → W} (hφ : ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ φ) (x : S) (v : Eu m) :
    dS φ x v = Ambient.along (B.D φ x) (dS (emb B) x v) := by
  conv_lhs => rw [← dρ_de B x v, map_sum_single (B.dρ (emb B x)), map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, D_eq B hφ]

/-- The matrix of the derivative of the retraction. -/
noncomputable def matR (x : S) : Matrix (Fin m) (Fin B.N) ℝ :=
  Matrix.of fun i a => B.dρ (emb B x) (EuclideanSpace.single a (1 : ℝ)) i

/-- The matrix of the derivative of the embedding. -/
noncomputable def matE (x : S) : Matrix (Fin B.N) (Fin m) ℝ :=
  Matrix.of fun a i => dS (emb B) x (EuclideanSpace.single i (1 : ℝ)) a

/-- The matrix of the normal directions. -/
noncomputable def matN (x : S) : Matrix (Fin B.N) (Fin B.N) ℝ :=
  Matrix.of fun a b => inner ℝ (fderiv ℝ B.q (emb B x) (EuclideanSpace.single a (1 : ℝ)))
    (fderiv ℝ B.q (emb B x) (EuclideanSpace.single b (1 : ℝ)))

/-- The matrix of the field of a metric. -/
noncomputable def matG (h : SymTensor m S) (z : Eu B.N) : Matrix (Fin B.N) (Fin B.N) ℝ :=
  Matrix.of fun a b => BForm.bil (B.metric h z) (EuclideanSpace.single a (1 : ℝ))
    (EuclideanSpace.single b (1 : ℝ))

/-- The matrix of a metric for the standard basis of a tangent space. -/
noncomputable def matH (h : SymTensor m S) (x : S) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => form h x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

/-- The matrix of the retraction is a left inverse of the matrix of the embedding. -/
theorem matR_mul_matE (x : S) : matR B x * matE B x = 1 := by
  ext i j
  have h1 := map_sum_single (B.dρ (emb B x))
    (dS (emb B) x (EuclideanSpace.single j (1 : ℝ) : Eu m))
  rw [dρ_de] at h1
  have h2 := congrArg (fun v : Eu m => v i) h1
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) (h2.symm.trans ?_)
  · exact mul_comm (matR B x i a) (matE B x a j)
  · simp [PiLp.single_apply]

/-- The normal directions vanish on the tangent vectors. -/
theorem matN_mul_matE (x : S) : matN B x * matE B x = 0 := by
  ext a j
  have h1 := map_sum_single (fderiv ℝ B.q (emb B x))
    (dS (emb B) x (EuclideanSpace.single j (1 : ℝ) : Eu m))
  rw [dq_de] at h1
  have h2 := congrArg (fun v => (inner ℝ (fderiv ℝ B.q (emb B x)
    (EuclideanSpace.single a (1 : ℝ))) v : ℝ)) h1
  simp only [inner_sum, inner_smul_right, inner_zero_right] at h2
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h2.symm
  exact mul_comm (matN B x a b) (matE B x b j)

/-- The matrix of the field of a metric is the sum of a tangential and a normal part. -/
theorem matG_eq (h : SymTensor m S) (x : S) :
    matG B h (emb B x) = (matR B x)ᵀ * matH h x * matR B x + matN B x := by
  ext a b
  have h1 : matG B h (emb B x) a b = form h x (B.dρ (emb B x) (EuclideanSpace.single a (1 : ℝ)))
      (B.dρ (emb B x) (EuclideanSpace.single b (1 : ℝ))) + matN B x a b := bil_metric_e B h x _ _
  rw [h1, Matrix.add_apply]
  congr 1
  rw [map_sum_single (form h x (B.dρ (emb B x) (EuclideanSpace.single a (1 : ℝ)))),
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := map_sum_single ((form h x).flip (EuclideanSpace.single j (1 : ℝ)))
    (B.dρ (emb B x) (EuclideanSpace.single a (1 : ℝ)))
  simp only [ContinuousLinearMap.flip_apply] at h2
  rw [h2, Matrix.mul_apply, smul_eq_mul, mul_comm]
  rfl

/-- The matrix of the field of a metric is symmetric. -/
theorem matG_symm (h : SymTensor m S) (z : Eu B.N) : (matG B h z)ᵀ = matG B h z := by
  ext a b
  exact B.bil_metric_symm h z _ _

/-- The matrix of the field of a metric is invertible. -/
theorem matG_det_ne_zero {h : SymTensor m S} (hh : h ∈ Met m S) (z : Eu B.N) :
    (matG B h z).det ≠ 0 := by
  obtain ⟨c, hc, H⟩ := B.exists_metric_pos hh
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let v' : Eu B.N := WithLp.toLp 2 v
  have h1 : BForm.bil (B.metric h z) v' v' = ∑ a, v a * (matG B h z).mulVec v a := by
    have h2 := map_sum_single ((BForm.bil (B.metric h z)).flip v') v'
    simp only [ContinuousLinearMap.flip_apply] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum_single (BForm.bil (B.metric h z) (EuclideanSpace.single a (1 : ℝ))) v']
    rw [smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_eq_mul, mul_comm]
    rfl
  rw [hv0] at h1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1
  have h2 := H z v'
  rw [h1] at h2
  have h3 : v' ≠ 0 := fun h4 => hv (by
    have h5 := congrArg WithLp.ofLp h4
    exact h5)
  have h4 : 0 < c * ‖v'‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.2 h3) 2)
  linarith

/-- **The inverse matrix in the frame:** `R G⁻¹ Rᵀ H = 1` for a Riemannian metric `h` with the
matrix `H`. -/
theorem inv_matG_mul {h : SymTensor m S} (hh : h ∈ Met m S) (x : S) :
    matR B x * (matG B h (emb B x))⁻¹ * (matR B x)ᵀ * matH h x = 1 :=
  mul_inv_mul_transpose_mul (matR_mul_matE B x) (matN_mul_matE B x) (matG_eq B h x)
    (matG_det_ne_zero B hh _)

/-- The derivatives `X_a φ` as linear combinations of the derivatives for the standard basis. -/
theorem D_eq_sum {φ : S → W} (hφ : ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ φ) (x : S) (a : Fin B.N) :
    B.D φ x a = ∑ i, matR B x i a • dS φ x (EuclideanSpace.single i (1 : ℝ)) := by
  rw [D_eq B hφ]
  exact map_sum_single (dS φ x) _

/-- A double sum over the frame is a double sum over a basis of the tangent space. -/
theorem sum_frame {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W'] {h : SymTensor m S}
    (hh : h ∈ Met m S) (β : W →L[ℝ] W →L[ℝ] W') {φ ψ : S → W}
    (hφ : ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ φ) (hψ : ContMDiff (𝓡 m) 𝓘(ℝ, W) ∞ ψ) (x : S) :
    ∑ a, ∑ b, (matG B h (emb B x))⁻¹ a b • β (B.D φ x a) (B.D ψ x b) =
      ∑ i, ∑ j, (matH h x)⁻¹ i j • β
        (dS φ x (EuclideanSpace.single i (1 : ℝ) : Eu m))
        (dS ψ x (EuclideanSpace.single j (1 : ℝ) : Eu m)) := by
  rw [Matrix.inv_eq_left_inv (inv_matG_mul B hh x), ← sum_change]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [D_eq_sum B hφ, D_eq_sum B hψ]

/-- The principal form in the global frame. -/
theorem gradForm_eq {N : ℕ} {h : SymTensor m S} (hh : h ∈ Met m S) (b : BForm (Eu N))
    (φ ψ : Smth S (Eu N)) (x : S) :
    B.gradForm h x b (B.D φ x) (B.D ψ x) =
      ∑ a, ∑ a', (matG B h (emb B x))⁻¹ a a' * BForm.bil b (B.D φ x a) (B.D ψ x a') := by
  have h1 := sum_frame B hh (BForm.bil b) φ.contMDiff ψ.contMDiff x
  simp only [smul_eq_mul] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dS_eq_along B φ.contMDiff, dS_eq_along B ψ.contMDiff]
  rfl

end Frame

end AreaAux

end DistinctAreas
