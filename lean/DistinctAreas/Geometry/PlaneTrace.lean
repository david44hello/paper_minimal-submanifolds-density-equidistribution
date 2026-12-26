/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.Assembly
public import DistinctAreas.Geometry.AmbientPos
public import DistinctAreas.Geometry.AmbientSmooth
public import DistinctAreas.Geometry.AmbientCurve

/-!
# The trace of a tensor on a plane

For an embedding of `M` in `ℝ^N` the trace of a tensor `k` on a tangent plane is the trace of the
product of two `N × N` matrices. The first one depends continuously on the plane, is bounded and
does not depend on `k`, the second one is linear in `k`. So the derivative of the mass of a varifold
in the direction `k` depends continuously on `k`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology Matrix
open MeasureTheory Set Filter

namespace DistinctAreas

/-! ### Matrices -/

/-- Let the columns of `B` be a basis of a subspace with the orthogonal projection `Q`, and let `G`
be symmetric. The trace of `(Bᵀ G B)⁻¹ (Bᵀ H B)` is the trace of `R H`, where `R + (1 - Q)` is the
inverse of `Q G Q + (1 - Q)`. -/
theorem exists_trace_kernel {N ι : Type} [Fintype N] [DecidableEq N] [Fintype ι] [DecidableEq ι]
    {B : Matrix N ι ℝ} {X : Matrix ι N ℝ} {Q G : Matrix N N ℝ} (hQB : Q * B = B)
    (hQX : B * X = Q) (hQt : Qᵀ = Q) (hGt : Gᵀ = G) (hdet : IsUnit (Bᵀ * G * B).det) :
    ∃ R : Matrix N N ℝ,
      (∀ H : Matrix N N ℝ, ((Bᵀ * G * B)⁻¹ * (Bᵀ * H * B)).trace = (R * H).trace) ∧
      (Q * G * Q + (1 - Q)) * (R + (1 - Q)) = 1 ∧ Rᵀ * G * R = R := by
  obtain ⟨S, hS⟩ : ∃ S, S = Bᵀ * G * B := ⟨_, rfl⟩
  rw [← hS] at hdet ⊢
  have h1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hSt : (S⁻¹)ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hGt, Matrix.mul_assoc]
  have hQQ : Q * Q = Q := by
    calc Q * Q = Q * (B * X) := by rw [hQX]
      _ = Q := by rw [← Matrix.mul_assoc, hQB, hQX]
  have hQX' : Xᵀ * Bᵀ = Q := by rw [← Matrix.transpose_mul, hQX, hQt]
  obtain ⟨R, hR⟩ : ∃ R, R = B * S⁻¹ * Bᵀ := ⟨_, rfl⟩
  have hQR : Q * R = R := by rw [hR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQB]
  have hGR : Q * G * R = Q := by
    calc Q * G * R = Xᵀ * Bᵀ * G * (B * S⁻¹ * Bᵀ) := by rw [hQX', hR]
      _ = Xᵀ * ((Bᵀ * G * B) * S⁻¹) * Bᵀ := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [← hS, h1, Matrix.mul_one, hQX']
  refine ⟨R, fun H => ?_, ?_, ?_⟩
  · calc (S⁻¹ * (Bᵀ * H * B)).trace = ((S⁻¹ * Bᵀ * H) * B).trace := by
          simp only [Matrix.mul_assoc]
      _ = (B * (S⁻¹ * Bᵀ * H)).trace := Matrix.trace_mul_comm _ _
      _ = (R * H).trace := by rw [hR]; simp only [Matrix.mul_assoc]
  · have e1 : Q * G * Q * R = Q := by rw [Matrix.mul_assoc _ Q R, hQR, hGR]
    have e2 : Q * (1 - Q) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hQQ, sub_self]
    have e3 : (1 - Q) * R = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hQR, sub_self]
    have e4 : (1 - Q) * (1 - Q) = 1 - Q := by rw [Matrix.sub_mul, Matrix.one_mul, e2, sub_zero]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e1, Matrix.mul_assoc _ Q (1 - Q), e2, e3,
      e4, Matrix.mul_zero]
    abel
  · have hRt : Rᵀ = B * S⁻¹ * Bᵀ := by
      rw [hR]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSt, Matrix.mul_assoc]
    calc Rᵀ * G * R = B * S⁻¹ * ((Bᵀ * G * B) * S⁻¹) * Bᵀ := by
          rw [hRt, hR]; simp only [Matrix.mul_assoc]
      _ = R := by rw [← hS, h1, Matrix.mul_one, hR]

/-- The trace of a product is at most the bound of the first factor times the sum of the absolute
values of the entries of the second factor. -/
theorem abs_trace_mul_le {N : Type} [Fintype N] {R H : Matrix N N ℝ} {C : ℝ}
    (hR : ∀ i j, |R i j| ≤ C) : |(R * H).trace| ≤ C * ∑ i, ∑ j, |H j i| := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hR i j) (abs_nonneg _)

/-- A vector of `ℝ^N` is the sum of its coordinates times the unit vectors. -/
theorem eu_eq_sum_single {N : ℕ} (v : Eu N) :
    v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
  have h := (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v
  simpa using h.symm

/-- The matrix of a bilinear form on `ℝ^N`. -/
noncomputable def stdMat {N : ℕ} (K : BForm (Eu N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => BForm.bil K (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The matrix of a linear map of `ℝ^N`. -/
noncomputable def linMat {N : ℕ} (T : Eu N →L[ℝ] Eu N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => T (EuclideanSpace.single j 1) i

/-- The matrix with given columns. -/
def colMat {N : ℕ} {ι : Type} (w : ι → Eu N) : Matrix (Fin N) ι ℝ := Matrix.of fun r i => w i r

/-- The Gram matrix of vectors as a product of matrices. -/
theorem colMat_gram {N : ℕ} {ι : Type} (K : BForm (Eu N)) (w : ι → Eu N) :
    (colMat w)ᵀ * stdMat K * colMat w = Matrix.of fun i j => BForm.bil K (w i) (w j) := by
  ext i j
  have h1 : BForm.bil K (w i) (w j) = ∑ r, ∑ s, w i r * (w j s *
      BForm.bil K (EuclideanSpace.single r 1) (EuclideanSpace.single s 1)) := by
    conv_lhs => rw [eu_eq_sum_single (w i), map_sum, sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    conv_lhs => rw [map_smul, smul_apply, eu_eq_sum_single (w j), map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul]
    rfl
  rw [Matrix.of_apply, h1]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, colMat, stdMat, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

/-- The matrix of the images of vectors under a linear map. -/
theorem linMat_mul_colMat {N : ℕ} {ι : Type} (T : Eu N →L[ℝ] Eu N) (w : ι → Eu N) :
    linMat T * colMat w = colMat fun i => T (w i) := by
  ext r i
  simp only [Matrix.mul_apply, linMat, colMat, Matrix.of_apply]
  conv_rhs => rw [eu_eq_sum_single (w i), map_sum]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul]
  simp [mul_comm]

/-- The matrix of an orthogonal projection is symmetric. -/
theorem linMat_starProjection_transpose {N : ℕ} (W : Submodule ℝ (Eu N)) :
    (linMat W.starProjection)ᵀ = linMat W.starProjection := by
  ext i j
  have h := W.inner_starProjection_left_eq_right (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single j (1 : ℝ))
  simpa [linMat, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h

/-! ### The trace on a tangent plane -/

variable {n : ℕ} {M : ClosedManifold n}

namespace Ambient

variable (A : Ambient M)

/-- The derivative of the embedding. -/
noncomputable def de (x : M) : Eu n →L[ℝ] Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x

theorem embedding_mem (x : M) : A.e.1 x ∈ A.O₁ := A.range_subset (mem_range_self x)

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the retraction is a left inverse of the derivative of the embedding. -/
theorem dρ_de (x : M) (v : Eu n) : A.dρ (A.e.1 x) (A.de x v) = v := by
  have h1 : HasMFDerivAt (𝓡 n) (𝓡 A.N) A.e.1 x (A.de x) :=
    (A.e.2.1.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 A.N) (𝓡 n) A.ρ (A.e.1 x) (A.dρ (A.e.1 x)) :=
    ((A.contMDiffAt_ρ (A.embedding_mem x)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : HasMFDerivAt (𝓡 n) (𝓡 n) (fun y : M => y) x ((A.dρ (A.e.1 x)).comp (A.de x)) :=
    (h2.comp x h1).congr_of_eventuallyEq (Eventually.of_forall fun y => (A.retract y).symm)
  have h4 : HasMFDerivAt (𝓡 n) (𝓡 n) (fun y : M => y) x (ContinuousLinearMap.id ℝ (Eu n)) :=
    hasMFDerivAt_id x
  exact congrArg (fun T : Eu n →L[ℝ] Eu n => T v) (hasMFDerivAt_unique h3 h4)

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of `q z = z - e (ρ z)` vanishes on the tangent vectors of `M`. -/
theorem dq_de (x : M) (v : Eu n) : fderiv ℝ A.q (A.e.1 x) (A.de x v) = 0 := by
  have h1 : HasMFDerivAt (𝓡 n) (𝓡 A.N) A.e.1 x (A.de x) :=
    (A.e.2.1.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 A.N) (𝓡 A.N) A.q (A.e.1 x) (fderiv ℝ A.q (A.e.1 x)) :=
    ((A.contDiffAt_q (A.embedding_mem x)).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have h3 : HasMFDerivAt (𝓡 n) (𝓡 A.N) (fun _ : M => (0 : Eu A.N)) x
      ((fderiv ℝ A.q (A.e.1 x)).comp (A.de x)) :=
    (h2.comp x h1).congr_of_eventuallyEq (Eventually.of_forall fun y => (A.q_embedding y).symm)
  have h4 : HasMFDerivAt (𝓡 n) (𝓡 A.N) (fun _ : M => (0 : Eu A.N)) x (0 : Eu n →L[ℝ] Eu A.N) :=
    hasMFDerivAt_const _ _
  exact congrArg (fun T : Eu n →L[ℝ] Eu A.N => T v) (hasMFDerivAt_unique h3 h4)

theorem form_congr (k : SymTensor n M) {x y : M} (h : x = y) (v w : Eu n) :
    form k x v w = form k y v w := by rw [h]

/-- On tangent vectors of `M` the extended tensor is the tensor. -/
theorem bil_tensor_de (k : SymTensor n M) (x : M) (v w : Eu n) :
    BForm.bil (A.tensor k (A.e.1 x)) (A.de x v) (A.de x w) = form k x v w := by
  rw [A.bil_tensor_of_mem k (A.embedding_mem x), A.dρ_de, A.dρ_de]
  exact form_congr k (A.retract x) v w

/-- On tangent vectors of `M` the extended metric is the metric. -/
theorem bil_metric_de (g : SymTensor n M) (x : M) (v w : Eu n) :
    BForm.bil (A.metric g (A.e.1 x)) (A.de x v) (A.de x w) = form g x v w := by
  rw [A.bil_metric_of_mem g (A.embedding_mem x), A.dρ_de, A.dρ_de, A.dq_de, A.dq_de,
    inner_zero_left, add_zero]
  exact form_congr g (A.retract x) v w

/-- The field of a tensor is continuous. -/
theorem continuous_tensor (k : SymTensor n M) : Continuous (A.tensor k) := by
  have h : IsSmoothPath fun _ : ℝ => k := (isSmoothPath_iff _).2 fun p =>
    (isRep_symTensor.smooth k p).comp contDiffOn_snd fun z hz => hz.2
  exact (A.contDiff_tensor h).continuous.comp (continuous_const.prodMk continuous_id : Continuous
    fun z : Eu A.N => ((0 : ℝ), z))

/-- The field of a metric is continuous. -/
theorem continuous_metric (g : SymTensor n M) : Continuous (A.metric g) :=
  (A.continuous_tensor g).add A.contDiff_normal.continuous

end Ambient

theorem continuous_stdMat {N : ℕ} : Continuous (stdMat (N := N)) :=
  continuous_matrix fun _ _ =>
    (((BForm.bil (V := Eu N)).continuous).clm_apply continuous_const).clm_apply continuous_const

theorem continuous_linMat {N : ℕ} : Continuous (linMat (N := N)) :=
  continuous_matrix fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (continuous_id.clm_apply continuous_const)

/-- A plane depends on its image under an embedding by definition of the topology. -/
theorem continuous_embedded_plane {N : ℕ} (e : EuclideanEmbedding n M N) :
    Continuous fun P : Plane n M => (e.1 P.pt, (e.image P).starProjection) :=
  continuous_iff_le_induced.mpr (iInf_le_of_le N (iInf_le _ e))

/-- The Gram matrix of the metric `g` for the basis of the plane `P` that is used in the definition
of `planeTrace`. -/
noncomputable def planeGram (g : SymTensor n M) (P : Plane n M) :
    Matrix (Fin (Module.finrank ℝ P.dir)) (Fin (Module.finrank ℝ P.dir)) ℝ :=
  gram g P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)

/-- The image of the basis of a plane in `ℝ^N`. -/
noncomputable def planeFrame (A : Ambient M) (P : Plane n M) (i : Fin (Module.finrank ℝ P.dir)) :
    Eu A.N := A.de P.pt (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)

/-- The vectors of the frame lie in the image of the plane. -/
theorem planeFrame_mem (A : Ambient M) (P : Plane n M) (i) : planeFrame A P i ∈ A.e.image P :=
  Submodule.mem_map_of_mem (Module.finBasis ℝ P.dir i).2

set_option backward.isDefEq.respectTransparency false in
/-- The projection onto the image of a plane has its columns in the span of the frame. -/
theorem exists_colMat_mul (A : Ambient M) (P : Plane n M) :
    ∃ X : Matrix (Fin (Module.finrank ℝ P.dir)) (Fin A.N) ℝ,
      colMat (planeFrame A P) * X = linMat (A.e.image P).starProjection := by
  have h : ∀ s : Fin A.N, ∃ a : Fin (Module.finrank ℝ P.dir) → ℝ,
      ∑ i, a i • planeFrame A P i =
        (A.e.image P).starProjection (EuclideanSpace.single s (1 : ℝ)) := by
    intro s
    obtain ⟨u, hu, hus⟩ := Submodule.mem_map.1
      ((A.e.image P).starProjection_apply_mem (EuclideanSpace.single s (1 : ℝ)))
    refine ⟨fun i => (Module.finBasis ℝ P.dir).repr ⟨u, hu⟩ i, ?_⟩
    have h1 : (∑ i, (Module.finBasis ℝ P.dir).repr ⟨u, hu⟩ i •
        (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)) = u := by
      have h2 := congrArg P.dir.subtype ((Module.finBasis ℝ P.dir).sum_repr ⟨u, hu⟩)
      rw [map_sum] at h2
      simpa only [map_smul, Submodule.subtype_apply] using h2
    calc ∑ i, (Module.finBasis ℝ P.dir).repr ⟨u, hu⟩ i • planeFrame A P i
        = A.de P.pt (∑ i, (Module.finBasis ℝ P.dir).repr ⟨u, hu⟩ i •
            (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
      _ = _ := by rw [h1]; exact hus
  choose a ha using h
  refine ⟨Matrix.of fun i s => a s i, ?_⟩
  ext r s
  have h2 := congrArg (fun v : Eu A.N => v r) (ha s)
  simp only [Matrix.mul_apply, colMat, linMat, Matrix.of_apply]
  rw [← h2, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- **The trace on a plane as a function on the space of planes.** Let `g` be a Riemannian metric,
and let the Gram matrices of all tangent planes be invertible. There is a continuous and bounded
field `R` of matrices with `planeTrace g k P = trace (R P · K)`, where `K` is the matrix of the
extended tensor `k` at the base point of `P`. -/
theorem exists_planeTrace_kernel (A : Ambient M) {g : SymTensor n M} (hg : g ∈ Met n M)
    (hdet : ∀ P : Plane n M, IsUnit (planeGram g P).det) :
    ∃ (R : Plane n M → Matrix (Fin A.N) (Fin A.N) ℝ) (C : ℝ), Continuous R ∧
      (∀ P i j, |R P i j| ≤ C) ∧
      ∀ k P, planeTrace g k P = (R P * stdMat (A.tensor k (A.e.1 P.pt))).trace := by
  obtain ⟨c, hc, hpos⟩ := A.exists_metric_pos hg
  have hgram : ∀ P : Plane n M, (colMat (planeFrame A P))ᵀ * stdMat (A.metric g (A.e.1 P.pt)) *
      colMat (planeFrame A P) = planeGram g P := by
    intro P
    rw [colMat_gram]
    ext i j
    exact A.bil_metric_de g P.pt _ _
  have hsymm : ∀ z, (stdMat (A.metric g z))ᵀ = stdMat (A.metric g z) := by
    intro z
    ext i j
    exact A.bil_metric_symm g z _ _
  have hker : ∀ P : Plane n M, ∃ R : Matrix (Fin A.N) (Fin A.N) ℝ,
      (∀ H : Matrix (Fin A.N) (Fin A.N) ℝ,
        ((planeGram g P)⁻¹ * ((colMat (planeFrame A P))ᵀ * H * colMat (planeFrame A P))).trace
          = (R * H).trace) ∧
      (linMat (A.e.image P).starProjection * stdMat (A.metric g (A.e.1 P.pt)) *
        linMat (A.e.image P).starProjection + (1 - linMat (A.e.image P).starProjection)) *
        (R + (1 - linMat (A.e.image P).starProjection)) = 1 ∧
      Rᵀ * stdMat (A.metric g (A.e.1 P.pt)) * R = R := by
    intro P
    obtain ⟨X, hX⟩ := exists_colMat_mul A P
    have hQB : linMat (A.e.image P).starProjection * colMat (planeFrame A P) =
        colMat (planeFrame A P) := by
      rw [linMat_mul_colMat]
      congr 1
      funext i
      exact Submodule.starProjection_eq_self_iff.2 (planeFrame_mem A P i)
    have h := exists_trace_kernel hQB hX (linMat_starProjection_transpose _) (hsymm (A.e.1 P.pt))
      (by rw [hgram]; exact hdet P)
    rwa [hgram] at h
  choose R hR1 hR2 hR3 using hker
  refine ⟨R, 1 / c, ?_, ?_, ?_⟩
  · have hpl := continuous_embedded_plane A.e
    have hQ : Continuous fun P : Plane n M => linMat (A.e.image P).starProjection :=
      continuous_linMat.comp hpl.snd
    have hG : Continuous fun P : Plane n M => stdMat (A.metric g (A.e.1 P.pt)) :=
      continuous_stdMat.comp ((A.continuous_metric g).comp hpl.fst)
    have hS := ((hQ.matrix_mul hG).matrix_mul hQ).add (continuous_const.sub hQ : Continuous
      fun P : Plane n M => (1 : Matrix (Fin A.N) (Fin A.N) ℝ) - linMat (A.e.image P).starProjection)
    have hinv : ∀ P, R P = ((linMat (A.e.image P).starProjection *
        stdMat (A.metric g (A.e.1 P.pt)) * linMat (A.e.image P).starProjection +
          (1 - linMat (A.e.image P).starProjection)).det)⁻¹ •
        (linMat (A.e.image P).starProjection *
        stdMat (A.metric g (A.e.1 P.pt)) * linMat (A.e.image P).starProjection +
          (1 - linMat (A.e.image P).starProjection)).adjugate -
        (1 - linMat (A.e.image P).starProjection) := by
      intro P
      have h1 := Matrix.inv_eq_right_inv (hR2 P)
      rw [Matrix.inv_def, Ring.inverse_eq_inv'] at h1
      rw [h1, add_sub_cancel_right]
    have hne : ∀ P, (linMat (A.e.image P).starProjection *
        stdMat (A.metric g (A.e.1 P.pt)) * linMat (A.e.image P).starProjection +
          (1 - linMat (A.e.image P).starProjection)).det ≠ 0 := fun P =>
      (Matrix.isUnit_det_of_right_inverse (hR2 P)).ne_zero
    exact (((hS.matrix_det.inv₀ hne).smul hS.matrix_adjugate).sub (continuous_const.sub hQ)).congr
      fun P => (hinv P).symm
  · intro P i j
    let u : Eu A.N := WithLp.toLp 2 fun r => R P r j
    have h1 : BForm.bil (A.metric g (A.e.1 P.pt)) u u = u j := by
      have h2 := congrFun (congrFun (hR3 P) j) j
      have h3 : colMat (fun s : Fin A.N => (WithLp.toLp 2 fun r => R P r s : Eu A.N)) = R P := by
        ext r s
        rfl
      have h4 := congrFun (congrFun (colMat_gram (A.metric g (A.e.1 P.pt))
        (fun s : Fin A.N => (WithLp.toLp 2 fun r => R P r s : Eu A.N))) j) j
      rw [h3, h2] at h4
      exact h4.symm
    have h5 := hpos (A.e.1 P.pt) u
    have h6 : |u j| ≤ ‖u‖ := PiLp.norm_apply_le u j
    have h7 : |u i| ≤ ‖u‖ := PiLp.norm_apply_le u i
    have h8 : c * ‖u‖ ≤ 1 := by
      rcases (norm_nonneg u).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact zero_le_one
      · have h9 : c * ‖u‖ * ‖u‖ ≤ 1 * ‖u‖ := by
          have := (le_abs_self (u j)).trans h6
          nlinarith
        exact le_of_mul_le_mul_right h9 h0
    refine h7.trans ?_
    rw [le_div_iff₀ hc, mul_comm]
    exact h8
  · intro k P
    rw [← hR1 P, colMat_gram]
    unfold planeTrace
    congr 2
    ext i j
    exact (A.bil_tensor_de k P.pt _ _).symm

/-! ### The derivative of the mass is continuous in the direction -/

/-- The trace of a tensor is a continuous function on the space of planes. -/
theorem continuous_planeTrace {g : SymTensor n M} (hg : g ∈ Met n M)
    (hdet : ∀ P : Plane n M, IsUnit (planeGram g P).det) (k : SymTensor n M) :
    Continuous (planeTrace g k) := by
  obtain ⟨A⟩ := nonempty_ambient (M := M)
  obtain ⟨R, C, hR, -, hk⟩ := exists_planeTrace_kernel A hg hdet
  have h1 : Continuous fun P : Plane n M => stdMat (A.tensor k (A.e.1 P.pt)) :=
    continuous_stdMat.comp ((A.continuous_tensor k).comp (continuous_embedded_plane A.e).fst)
  exact ((hR.matrix_mul h1).matrix_trace).congr fun P => (hk k P).symm

/-- The trace of a tensor is integrable for every finite measure on the space of planes. -/
theorem integrable_planeTrace {g : SymTensor n M} (hg : g ∈ Met n M)
    (hdet : ∀ P : Plane n M, IsUnit (planeGram g P).det) (k : SymTensor n M)
    (V : Measure (Plane n M)) [IsFiniteMeasure V] : Integrable (planeTrace g k) V := by
  have hc := continuous_planeTrace hg hdet k
  obtain ⟨A⟩ := nonempty_ambient (M := M)
  obtain ⟨R, C, -, hC, hk⟩ := exists_planeTrace_kernel A hg hdet
  have hF : Continuous fun z : Eu A.N => ∑ i, ∑ j, |stdMat (A.tensor k z) j i| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_stdMat.comp (A.continuous_tensor k)).matrix_elem j i).abs
  obtain ⟨D, hD⟩ :=
    (isCompact_range A.e.2.1.continuous).exists_bound_of_continuousOn hF.continuousOn
  refine Integrable.of_bound hc.aestronglyMeasurable (|C| * D) (Eventually.of_forall fun P => ?_)
  have h1 := abs_trace_mul_le (H := stdMat (A.tensor k (A.e.1 P.pt)))
    fun i l => (hC P i l).trans (le_abs_self C)
  have h2 := (le_abs_self _).trans (hD (A.e.1 P.pt) (mem_range_self _))
  rw [Real.norm_eq_abs, hk]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))

/-- **The derivative of the mass depends continuously on the direction** `k`, for a Riemannian
metric `g` with invertible Gram matrices of all tangent planes and a finite measure on the space of
planes. -/
theorem continuous_massDerivative {g : SymTensor n M} (hg : g ∈ Met n M)
    (hdet : ∀ P : Plane n M, IsUnit (planeGram g P).det) (V : Measure (Plane n M))
    [IsFiniteMeasure V] : Continuous fun k => massDerivative g k V := by
  have h5 : FirstCountableTopology (SymTensor n M) :=
    @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _
      secondCountable_symTensor
  obtain ⟨A⟩ := nonempty_ambient (M := M)
  obtain ⟨R, C, hR, hC, hk⟩ := exists_planeTrace_kernel A hg hdet
  rw [continuous_iff_continuousAt]
  intro k
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  obtain ⟨ν, hν⟩ := exists_smoothPath hs
  obtain ⟨γ, hγ, hγj, hγ0⟩ := hν ν fun _ => le_rfl
  refine ⟨ν, ?_⟩
  have hT : Continuous fun p : ℝ × Eu A.N => stdMat (A.tensor (γ p.1) p.2) :=
    continuous_stdMat.comp (A.contDiff_tensor hγ).continuous
  have hF : Continuous fun p : ℝ × Eu A.N => ∑ i, ∑ j, |stdMat (A.tensor (γ p.1) p.2) j i| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hT.matrix_elem j i).abs
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod (isCompact_range A.e.2.1.continuous) :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ range A.e.1)).exists_bound_of_continuousOn hF.continuousOn
  have hpow : ∀ j : ℕ, (1 / 2 : ℝ) ^ j ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hbound : ∀ (j : ℕ) (P : Plane n M),
      ‖planeTrace g (γ ((1 / 2) ^ j)) P / 2‖ ≤ |C| * D := by
    intro j P
    have h1 := abs_trace_mul_le (H := stdMat (A.tensor (γ ((1 / 2) ^ j)) (A.e.1 P.pt)))
      fun i l => (hC P i l).trans (le_abs_self C)
    have h2 := (le_abs_self _).trans (hD ((1 / 2) ^ j, A.e.1 P.pt) ⟨hpow j, mem_range_self _⟩)
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
    rw [← hk] at h3
    rw [norm_div, Real.norm_eq_abs, Real.norm_two]
    linarith [abs_nonneg (planeTrace g (γ ((1 / 2) ^ j)) P)]
  have hlim : ∀ P : Plane n M, Tendsto (fun j : ℕ => planeTrace g (γ ((1 / 2) ^ j)) P / 2) atTop
      (𝓝 (planeTrace g (γ 0) P / 2)) := by
    intro P
    have h1 : Continuous fun t : ℝ => planeTrace g (γ t) P / 2 := by
      have h2 : Continuous fun t : ℝ => stdMat (A.tensor (γ t) (A.e.1 P.pt)) :=
        hT.comp (continuous_id.prodMk continuous_const)
      exact (((continuous_const.matrix_mul h2 : Continuous fun t : ℝ =>
        R P * stdMat (A.tensor (γ t) (A.e.1 P.pt))).matrix_trace).div_const 2).congr
          fun t => by rw [hk]
    exact (h1.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h := tendsto_integral_of_dominated_convergence (μ := V) (fun _ => |C| * D)
    (fun j => ((continuous_planeTrace hg hdet (γ ((1 / 2) ^ j))).div_const 2).aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall (hbound j)) (Eventually.of_forall hlim)
  simp only [hγ0, hγj] at h
  exact h

end DistinctAreas
