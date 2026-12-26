/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# Determinants, inverse matrices and second derivatives

Facts from linear algebra and calculus for the area Lagrangian: determinants and inverse matrices
of smooth matrices are smooth, the inverse of a Gram matrix that is extended by normal directions,
and the second derivative of a function that is even along lines.
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Set Filter

namespace DistinctAreas

namespace AreaAux

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
  {G : E → Matrix (Fin K) (Fin K) ℝ}

/-- The determinant of a smooth matrix is smooth. -/
theorem contDiff_det (hG : ∀ a b, ContDiff ℝ ∞ fun z => G z a b) :
    ContDiff ℝ ∞ fun z => (G z).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hG _ _)

/-- The entries of the inverse of a smooth matrix are smooth. -/
theorem contDiff_inv (hG : ∀ a b, ContDiff ℝ ∞ fun z => G z a b) (h0 : ∀ z, (G z).det ≠ 0)
    (a b : Fin K) : ContDiff ℝ ∞ fun z => (G z)⁻¹ a b := by
  have h1 : (fun z => (G z)⁻¹ a b) =
      fun z => ((G z).det)⁻¹ * ((G z).updateRow b (Pi.single a 1)).det := by
    funext z
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
      smul_eq_mul]
  rw [h1]
  refine ((contDiff_det hG).inv h0).mul (contDiff_det fun c d => ?_)
  by_cases h : c = b
  · subst h
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne h]
    exact hG c d

end Smooth

section Algebra

variable {m K : ℕ}

/-- The inverse of a Gram matrix that is extended by normal directions. -/
theorem mul_inv_mul_transpose_mul {R : Matrix (Fin m) (Fin K) ℝ} {E : Matrix (Fin K) (Fin m) ℝ}
    {h : Matrix (Fin m) (Fin m) ℝ} {N G : Matrix (Fin K) (Fin K) ℝ} (hRE : R * E = 1)
    (hNE : N * E = 0) (hG : G = Rᵀ * h * R + N) (h0 : G.det ≠ 0) : R * G⁻¹ * Rᵀ * h = 1 := by
  have h1 : G * E = Rᵀ * h := by
    rw [hG, Matrix.add_mul, hNE, add_zero, Matrix.mul_assoc, hRE, Matrix.mul_one]
  calc R * G⁻¹ * Rᵀ * h = R * (G⁻¹ * (G * E)) := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [← Matrix.mul_assoc G⁻¹, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0),
        Matrix.one_mul, hRE]

/-- The change of the coefficient matrix of a double sum of a bilinear map. -/
theorem sum_change {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (β : V →L[ℝ] V →L[ℝ] W) (A : Matrix (Fin K) (Fin K) ℝ)
    (R : Matrix (Fin m) (Fin K) ℝ) (c c' : Fin m → V) :
    ∑ a, ∑ b, A a b • β (∑ i, R i a • c i) (∑ j, R j b • c' j) =
      ∑ i, ∑ j, (R * A * Rᵀ) i j • β (c i) (c' j) := by
  have h1 : ∀ a b, A a b • β (∑ i, R i a • c i) (∑ j, R j b • c' j) =
      ∑ i, ∑ j, (R i a * A a b * R j b) • β (c i) (c' j) := by
    intro a b
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  have h2 : ∀ i j, (R * A * Rᵀ) i j • β (c i) (c' j) =
      ∑ a, ∑ b, (R i a * A a b * R j b) • β (c i) (c' j) := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.sum_smul]
    exact Finset.sum_comm
  simp only [h1, h2]
  have h3 : ∀ f : Fin K → Fin K → Fin m → Fin m → W,
      ∑ a, ∑ b, ∑ i, ∑ j, f a b i j = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
    intro f
    calc ∑ a, ∑ b, ∑ i, ∑ j, f a b i j = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  exact h3 _

/-- The orthogonal projection onto the complement of the span of vectors `t`, in terms of the
inverse `A` of their Gram matrix. -/
theorem projection_formula {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ v w, s v w = s w v) (t : Fin m → V)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A * (Matrix.of fun i j => s (t i) (t j)) = 1) (k : Fin m) :
    (∑ i, ∑ j, A i j • s (t i) (t k) • t j = t k) ∧
      ∀ w, s (t k) (∑ i, ∑ j, A i j • s (t i) w • t j) = s (t k) w := by
  have h1 := mul_eq_one_comm.1 hA
  have h2 : ∀ j, ∑ i, A i j * s (t i) (t k) = (1 : Matrix (Fin m) (Fin m) ℝ) k j := by
    intro j
    rw [← h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.of_apply, hs (t k) (t i), mul_comm]
  have h3 : ∀ i, ∑ j, A i j * s (t j) (t k) = (1 : Matrix (Fin m) (Fin m) ℝ) i k := by
    intro i
    rw [← hA, Matrix.mul_apply]
    rfl
  constructor
  · rw [Finset.sum_comm]
    simp only [smul_smul, ← Finset.sum_smul, h2, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · intro w
    simp only [map_sum, map_smul, smul_eq_mul]
    have h4 : ∀ i, ∑ j, A i j * (s (t i) w * s (t k) (t j)) =
        (1 : Matrix (Fin m) (Fin m) ℝ) i k * s (t i) w := by
      intro i
      rw [← h3 i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hs (t k) (t j)]
      ring
    simp only [h4, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

/-- The derivative of a determinant is a trace. -/
theorem hasDerivAt_det (G Q : Matrix (Fin K) (Fin K) ℝ) (h0 : G.det ≠ 0) :
    HasDerivAt (fun τ : ℝ => (G + τ • Q).det / G.det) (G⁻¹ * Q).trace 0 := by
  have h1 : (fun τ : ℝ => (G + τ • Q).det / G.det) = fun τ => 1 + (G⁻¹ * Q).trace * τ +
      ((1 + (Polynomial.X : Polynomial ℝ) • (G⁻¹ * Q).map Polynomial.C).det).divX.divX.eval τ *
        τ ^ 2 := by
    funext τ
    rw [← Matrix.det_one_add_smul, div_eq_iff h0, mul_comm, ← Matrix.det_mul, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h0), Matrix.one_mul]
  rw [h1]
  have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul (G⁻¹ * Q).trace).const_add 1).add
    ((Polynomial.hasDerivAt ((1 + (Polynomial.X : Polynomial ℝ) •
      (G⁻¹ * Q).map Polynomial.C).det).divX.divX (0 : ℝ)).mul (hasDerivAt_pow 2 (0 : ℝ)))
  exact h2.congr_deriv (by simp)

end Algebra

section Second

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The second derivative of a function that is even along a line. -/
theorem fderiv_fderiv_diag {f : V → ℝ} (hf : ContDiff ℝ ∞ f) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (v : V) (h : ∀ t : ℝ, f (t • v) = p (t ^ 2)) {p' : ℝ} (hp' : HasDerivAt p p' 0) :
    fderiv ℝ (fderiv ℝ f) 0 v v = 2 * p' := by
  have hl : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s • v) v t := fun t => by
    simpa using (hasDerivAt_id t).smul_const v
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (s • v)) (fderiv ℝ f (t • v) v) t := fun t =>
    ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hl t)
  have h2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => p (s ^ 2)) (deriv p (t ^ 2) * (2 * t)) t := by
    intro t
    have h3 := ((hp.differentiable (by simp) (t ^ 2)).hasDerivAt).comp t (hasDerivAt_pow 2 t)
    exact h3.congr_deriv (by simp)
  have h3 : (fun t : ℝ => fderiv ℝ f (t • v) v) = fun t => deriv p (t ^ 2) * (2 * t) := by
    funext t
    have h4 := h1 t
    simp only [h] at h4
    exact h4.unique (h2 t)
  have h5 : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • v) v) (fderiv ℝ (fderiv ℝ f) 0 v v) 0 := by
    have h6 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have h7 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact (h6.differentiable (by simp) 0).hasFDerivAt
    have h8 := h7.comp_hasDerivAt (0 : ℝ) (hl 0)
    simpa using h8.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have h6 : HasDerivAt (fun t : ℝ => deriv p (t ^ 2) * (2 * t)) (2 * p') 0 := by
    have h7 : ContDiff ℝ ∞ (deriv p) := by
      have h8 := (contDiff_infty_iff_deriv.1 hp).2
      exact h8
    have h8 : DifferentiableAt ℝ (fun t : ℝ => deriv p (t ^ 2)) 0 :=
      ((h7.comp (contDiff_id.pow 2)).differentiable (by simp)) 0
    have h9 := h8.hasDerivAt.mul ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    exact h9.congr_deriv (by simp [hp'.deriv, mul_comm])
  rw [h3] at h5
  exact h5.unique h6

/-- A symmetric bilinear form is determined by its values on the diagonal. -/
theorem polarization (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v) (b : V → V → ℝ)
    (hl : ∀ u v w, b (u + v) w = b u w + b v w) (hb : ∀ v w, b v w = b w v)
    (h : ∀ v, B v v = b v v) (v w : V) : B v w = b v w := by
  have h1 := h (v + w)
  have h2 : b (v + w) (v + w) = b v v + b w w + 2 * b v w := by
    rw [hl, hb v (v + w), hb w (v + w), hl, hl, hb w v]; ring
  have h3 : B (v + w) (v + w) = B v v + B w w + 2 * B v w := by
    simp only [map_add, add_apply]
    rw [hB w v]; ring
  rw [h2, h3, h v, h w] at h1
  linarith

end Second

section Partial

variable {X Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {f : X → Q → ℝ}

/-- A smooth function of two variables is differentiable in the first one. -/
theorem hasFDerivAt_partial (hf : ContDiff ℝ ∞ fun p : X × Q => f p.1 p.2) (x : X) (q : Q) :
    HasFDerivAt (fun x => f x q) (fderiv ℝ (fun x => f x q) x) x := by
  have h1 : ContDiff ℝ ∞ fun x => f x q := hf.comp (contDiff_id.prodMk (contDiff_const (c := q)))
  exact (h1.differentiable (by simp) x).hasFDerivAt

/-- The partial derivative of a smooth function is continuous in both variables. -/
theorem continuous_partial (hf : ContDiff ℝ ∞ fun p : X × Q => f p.1 p.2) :
    Continuous fun p : X × Q => fderiv ℝ (fun x => f x p.2) p.1 := by
  have h2 : ContDiff ℝ ∞ (Function.uncurry fun (p : X × Q) (x : X) => f x p.2) :=
    hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact (ContDiff.fderiv (n := ∞) h2 contDiff_fst (by simp)).continuous

/-- The derivative of a smooth function along a pair of continuous functions is continuous. -/
theorem continuous_partial_comp {Y : Type*} [TopologicalSpace Y]
    (hf : ContDiff ℝ ∞ fun p : X × Q => f p.1 p.2) {a k : Y → X} {q : Y → Q} (ha : Continuous a)
    (hk : Continuous k) (hq : Continuous q) :
    Continuous fun y => fderiv ℝ (fun x => f x (q y)) (a y) (k y) :=
  ((continuous_partial hf).comp (ha.prodMk hq)).clm_apply hk

end Partial

/-- There is a smooth function on the real line that is the square root for `s ≥ 1/4`. -/
theorem exists_sqrt : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ ∀ s, 1 / 4 ≤ s → σ s = √s := by
  refine ⟨fun s => Real.smoothTransition (8 * s - 1) * √s, ?_, fun s hs => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    have h1 : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (8 * s - 1) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    rcases lt_or_ge 0 s with h | h
    · exact h1.contDiffAt.mul (Real.contDiffAt_sqrt h.ne')
    · have h2 : (fun s : ℝ => Real.smoothTransition (8 * s - 1) * √s) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (show s < 1 / 8 by linarith)] with r hr
        have hr' : r < 1 / 8 := hr
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h2
  · change Real.smoothTransition (8 * s - 1) * √s = √s
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

end AreaAux

end DistinctAreas
