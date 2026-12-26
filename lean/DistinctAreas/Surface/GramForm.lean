/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Defs.All
public import DistinctAreas.Surface.GramLemmas

/-!
# Matrices of bilinear forms and linear maps on Euclidean spaces

The matrices of linear maps and of bilinear forms for the standard bases, and the determinant of a
form that is extended by the normal directions.
-/

@[expose] public section

open Matrix

namespace DistinctAreas

variable {k l r : ℕ}

/-- The matrix of a linear map. -/
noncomputable def clmMat (T : Eu k →L[ℝ] Eu l) : Matrix (Fin l) (Fin k) ℝ :=
  Matrix.of fun i j => T (EuclideanSpace.single j (1 : ℝ)) i

/-- The matrix of a bilinear form. -/
noncomputable def formMat (a : Eu k →L[ℝ] Eu k →L[ℝ] ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => a (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

theorem sum_smul_single (v : Eu k) :
    ∑ i, v i • (EuclideanSpace.single i (1 : ℝ) : Eu k) = v := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem clmMat_apply (T : Eu k →L[ℝ] Eu l) (v : Eu k) (i : Fin l) :
    T v i = ∑ j, clmMat T i j * v j := by
  conv_lhs => rw [← sum_smul_single v, map_sum]
  simp [clmMat, mul_comm]

theorem formMat_apply (a : Eu k →L[ℝ] Eu k →L[ℝ] ℝ) (v w : Eu k) :
    a v w = ∑ i, ∑ j, v i * formMat a i j * w j := by
  conv_lhs => rw [← sum_smul_single v, ← sum_smul_single w, map_sum]
  simp only [_root_.sum_apply, map_sum, map_smul, _root_.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [formMat, Matrix.of_apply]
  ring

theorem clmMat_comp (T : Eu l →L[ℝ] Eu r) (U : Eu k →L[ℝ] Eu l) :
    clmMat T * clmMat U = clmMat (T ∘L U) := by
  ext i j
  rw [Matrix.mul_apply]
  exact (clmMat_apply T (U (EuclideanSpace.single j (1 : ℝ))) i).symm

theorem clmMat_id : clmMat (ContinuousLinearMap.id ℝ (Eu k)) = 1 := by
  ext i j
  simp [clmMat, Matrix.one_apply]

/-- The matrix of the pull-back of a bilinear form. -/
theorem transpose_mul_formMat_mul (a : Eu l →L[ℝ] Eu l →L[ℝ] ℝ) (R : Eu k →L[ℝ] Eu l) :
    (clmMat R)ᵀ * formMat a * clmMat R = Matrix.of fun i j =>
      a (R (EuclideanSpace.single i (1 : ℝ))) (R (EuclideanSpace.single j (1 : ℝ))) := by
  ext i j
  rw [Matrix.of_apply, formMat_apply a, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ => rfl

theorem transpose_mul_clmMat (Q : Eu k →L[ℝ] Eu l) :
    (clmMat Q)ᵀ * clmMat Q = Matrix.of fun i j =>
      inner ℝ (Q (EuclideanSpace.single i (1 : ℝ))) (Q (EuclideanSpace.single j (1 : ℝ))) := by
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [clmMat, mul_comm]

/-- The determinant of a form on `ℝ^l` that is extended to `ℝ^k` by the normal directions. -/
theorem det_extended_form {R : Eu k →L[ℝ] Eu l} {J : Eu l →L[ℝ] Eu k} {Q : Eu k →L[ℝ] Eu k}
    (hRJ : ∀ v, R (J v) = v) (hQJ : ∀ v, Q (J v) = 0) (a h : Eu l →L[ℝ] Eu l →L[ℝ] ℝ)
    (hh : (formMat h).det ≠ 0) {A H : Matrix (Fin k) (Fin k) ℝ}
    (hA : ∀ i j, A i j =
      a (R (EuclideanSpace.single i (1 : ℝ))) (R (EuclideanSpace.single j (1 : ℝ)))
      + inner ℝ (Q (EuclideanSpace.single i (1 : ℝ))) (Q (EuclideanSpace.single j (1 : ℝ))))
    (hH : ∀ i j, H i j =
      h (R (EuclideanSpace.single i (1 : ℝ))) (R (EuclideanSpace.single j (1 : ℝ)))
      + inner ℝ (Q (EuclideanSpace.single i (1 : ℝ))) (Q (EuclideanSpace.single j (1 : ℝ))))
    (hHd : H.det ≠ 0) : A.det / H.det = (formMat a).det / (formMat h).det := by
  have h1 : clmMat R * clmMat J = 1 := by
    rw [clmMat_comp, ← clmMat_id]
    exact congrArg clmMat (ContinuousLinearMap.ext hRJ)
  have h2 : clmMat Q * clmMat J = 0 := by
    rw [clmMat_comp, show Q ∘L J = 0 from ContinuousLinearMap.ext hQJ]
    ext i j
    simp [clmMat]
  have h3 : A = (clmMat R)ᵀ * formMat a * clmMat R + (clmMat Q)ᵀ * clmMat Q := by
    rw [transpose_mul_formMat_mul, transpose_mul_clmMat]
    ext i j
    exact hA i j
  have h4 : H = (clmMat R)ᵀ * formMat h * clmMat R + (clmMat Q)ᵀ * clmMat Q := by
    rw [transpose_mul_formMat_mul, transpose_mul_clmMat]
    ext i j
    exact hH i j
  have h5 := det_extended_gram h1 h2 (formMat a) hh
  rw [← h3, ← h4] at h5
  rw [h5, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hHd]

theorem dotProduct_formMat (a : Eu k →L[ℝ] Eu k →L[ℝ] ℝ) (x : Fin k → ℝ) :
    star x ⬝ᵥ (formMat a *ᵥ x) = a (WithLp.toLp 2 x) (WithLp.toLp 2 x) := by
  rw [formMat_apply a]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

theorem isHermitian_formMat {a : Eu k →L[ℝ] Eu k →L[ℝ] ℝ} (hs : ∀ v w, a v w = a w v) :
    (formMat a).IsHermitian := by
  ext i j
  simp [formMat, Matrix.conjTranspose_apply, hs (EuclideanSpace.single j (1 : ℝ))]

/-- The matrix of a symmetric nonnegative form is positive semidefinite. -/
theorem posSemidef_formMat {a : Eu k →L[ℝ] Eu k →L[ℝ] ℝ} (hs : ∀ v w, a v w = a w v)
    (hp : ∀ v, 0 ≤ a v v) : (formMat a).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_formMat hs) fun x => by
    rw [dotProduct_formMat]
    exact hp _

/-- The matrix of a scalar product is positive definite. -/
theorem posDef_formMat {a : Eu k →L[ℝ] Eu k →L[ℝ] ℝ} (hs : ∀ v w, a v w = a w v)
    (hp : ∀ v, v ≠ 0 → 0 < a v v) : (formMat a).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_formMat hs) fun x hx => by
    rw [dotProduct_formMat]
    exact hp _ fun h => hx (by simpa using congrArg (WithLp.ofLp (p := 2)) h)

end DistinctAreas
