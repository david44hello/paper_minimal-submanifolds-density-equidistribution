/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# Determinants of Gram matrices

Facts on matrices for the area Lagrangian: the determinant of a Gram matrix that is extended by the
normal directions, the monotonicity of the determinant, its derivative on a line, and the
independence of the trace `tr (G⁻¹ K)` of the basis.
-/

@[expose] public section

open Matrix
open scoped MatrixOrder

namespace DistinctAreas

section Block

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Gram matrix of a form on the tangent space, extended by the normal directions, has the
determinant of the form itself, up to a factor that does not depend on the form. -/
theorem det_extended_gram {R : Matrix ι κ ℝ} {J : Matrix κ ι ℝ} {Q : Matrix κ κ ℝ} (hRJ : R * J = 1)
    (hQJ : Q * J = 0) (A : Matrix ι ι ℝ) {H : Matrix ι ι ℝ} (hH : H.det ≠ 0) :
    (Rᵀ * A * R + Qᵀ * Q).det = (Rᵀ * H * R + Qᵀ * Q).det * (A.det / H.det) := by
  have hu : IsUnit H.det := isUnit_iff_ne_zero.2 hH
  have h1 : (Rᵀ * H * R + Qᵀ * Q) * (1 + J * ((H⁻¹ * A - 1) * R)) = Rᵀ * A * R + Qᵀ * Q := by
    have h2 : Rᵀ * H * R * (J * ((H⁻¹ * A - 1) * R)) = Rᵀ * A * R - Rᵀ * H * R := by
      calc Rᵀ * H * R * (J * ((H⁻¹ * A - 1) * R)) = Rᵀ * H * (R * J) * ((H⁻¹ * A - 1) * R) := by
            simp only [Matrix.mul_assoc]
        _ = Rᵀ * (H * H⁻¹) * A * R - Rᵀ * H * R := by
            rw [hRJ]; simp only [Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
              Matrix.mul_assoc]
        _ = _ := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    have h3 : Qᵀ * Q * (J * ((H⁻¹ * A - 1) * R)) = 0 := by
      calc Qᵀ * Q * (J * ((H⁻¹ * A - 1) * R)) = Qᵀ * (Q * J) * ((H⁻¹ * A - 1) * R) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQJ]; simp
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul _ _ (J * _), h2, h3]
    abel
  rw [← h1, Matrix.det_mul, Matrix.det_one_add_mul_comm, Matrix.mul_assoc (H⁻¹ * A - 1), hRJ,
    Matrix.mul_one, add_sub_cancel, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  ring

end Block

section Monotone

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of `1 + A` is at least `1` for a positive semidefinite matrix `A`. -/
theorem one_le_det_one_add {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : 1 ≤ (1 + A).det := by
  have h1 : (1 + A).IsHermitian := Matrix.isHermitian_one.add hA.1
  rw [h1.det_eq_prod_eigenvalues]
  have h2 : ∀ i, 1 ≤ h1.eigenvalues i := by
    intro i
    have h3 := h1.eigenvalues_eq i
    have h4 : star (⇑(h1.eigenvectorBasis i)) ⬝ᵥ ⇑(h1.eigenvectorBasis i) = 1 := by
      have h5 := h1.eigenvectorBasis.orthonormal.1 i
      have h6 : inner ℝ (h1.eigenvectorBasis i) (h1.eigenvectorBasis i) = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, h5]; norm_num
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h6
      rw [dotProduct_comm]
      exact h6
    have h5 := hA.dotProduct_mulVec_nonneg (⇑(h1.eigenvectorBasis i))
    rw [h3, Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec, h4]
    simpa using h5
  have h3 : 1 ≤ ∏ i, h1.eigenvalues i := Finset.one_le_prod₀ fun i _ => h2 i
  simpa using h3

/-- The determinant is monotone on the positive semidefinite matrices. -/
theorem det_le_det_add {A C : Matrix ι ι ℝ} (hA : A.PosSemidef) (hC : C.PosSemidef) :
    A.det ≤ (A + C).det := by
  rcases eq_or_ne A.det 0 with h0 | h0
  · rw [h0]
    exact (hA.add hC).det_nonneg
  obtain ⟨T, hT⟩ : ∃ T : Matrix ι ι ℝ, A = Tᴴ * T :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.nonneg
  have hTd : T.det ≠ 0 := fun h => h0 (by rw [hT, Matrix.det_mul, h, mul_zero])
  have hu : IsUnit T.det := isUnit_iff_ne_zero.2 hTd
  have h1 : A + C = Tᴴ * (1 + T⁻¹ᴴ * C * T⁻¹) * T := by
    have h2 : Tᴴ * T⁻¹ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.conjTranspose_one]
    have h3 : Tᴴ * (T⁻¹ᴴ * C * T⁻¹) * T = C := by
      calc Tᴴ * (T⁻¹ᴴ * C * T⁻¹) * T = (Tᴴ * T⁻¹ᴴ) * C * (T⁻¹ * T) := by
            simp only [Matrix.mul_assoc]
        _ = C := by rw [h2, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, h3, Matrix.mul_one, ← hT]
  have h2 := one_le_det_one_add (hC.conjTranspose_mul_mul_same T⁻¹)
  have h3 : (A + C).det = A.det * (1 + T⁻¹ᴴ * C * T⁻¹).det := by
    rw [h1, hT, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
    ring
  rw [h3]
  exact le_mul_of_one_le_right hA.det_nonneg h2

end Monotone

section Line

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative of the determinant on a line. -/
theorem hasDerivAt_det_line {G : Matrix ι ι ℝ} (hG : G.det ≠ 0) (K : Matrix ι ι ℝ) :
    HasDerivAt (fun s : ℝ => (G + s • K).det) (G.det * (G⁻¹ * K).trace) 0 := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have h1 : ∀ s : ℝ, (G + s • K).det = G.det * (1 + s • (G⁻¹ * K)).det := by
    intro s
    rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  have h4 : (fun s : ℝ => (G + s • K).det) = fun s : ℝ => G.det *
      (1 + (G⁻¹ * K).trace * s + (det (1 + (Polynomial.X : Polynomial ℝ) •
        (G⁻¹ * K).map Polynomial.C)).divX.divX.eval s * s ^ 2) := by
    funext s
    rw [h1, Matrix.det_one_add_smul]
  rw [h4]
  refine HasDerivAt.const_mul _ ?_
  have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul (G⁻¹ * K).trace).const_add 1
  have h3 := HasDerivAt.fun_mul ((1 + (Polynomial.X : Polynomial ℝ) •
    (G⁻¹ * K).map Polynomial.C).det.divX.divX.hasDerivAt (0 : ℝ))
      (hasDerivAt_pow 2 (0 : ℝ))
  simpa using HasDerivAt.fun_add h2 h3

/-- The trace of `G⁻¹ K` does not depend on the basis. -/
theorem trace_inv_mul_congr {κ : Type*} [Fintype κ] [DecidableEq κ] {C : Matrix κ ι ℝ}
    {D : Matrix ι κ ℝ} (hCD : C * D = 1) (hDC : D * C = 1) {G : Matrix ι ι ℝ} (hG : G.det ≠ 0)
    (K : Matrix ι ι ℝ) :
    ((C * G * Cᵀ)⁻¹ * (C * K * Cᵀ)).trace = (G⁻¹ * K).trace := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have h1 : (C * G * Cᵀ)⁻¹ = Dᵀ * G⁻¹ * D := by
    refine Matrix.inv_eq_right_inv ?_
    calc C * G * Cᵀ * (Dᵀ * G⁻¹ * D) = C * G * (D * C)ᵀ * G⁻¹ * D := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = C * (G * G⁻¹) * D := by
          rw [hDC]; simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, hCD]
  calc ((C * G * Cᵀ)⁻¹ * (C * K * Cᵀ)).trace = (Dᵀ * (G⁻¹ * (D * C) * K * Cᵀ)).trace := by
        rw [h1]; simp only [Matrix.mul_assoc]
    _ = (G⁻¹ * (D * C) * K * (D * C)ᵀ).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hDC]; simp

end Line

end DistinctAreas
