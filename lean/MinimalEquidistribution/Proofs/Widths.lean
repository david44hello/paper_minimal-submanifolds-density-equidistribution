/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Inputs.Published
public import MinimalEquidistribution.Proofs.Cohomology

/-!
# Metric comparison (L), monotonicity (P), continuity, and local Lipschitzness of `\omega_p^m`

We prove Section 2 properties for general `m`-cycle widths `\omega_p^m(g)` (`1 ≤ m ≤ n - 1`):
* **Gram determinant comparison:** if `g' ≤ c² g` (`c > 0`), then `areaDensity g' F y ≤ c^m areaDensity g F y`,
  hence `\mathbf M_{g'}(S) ≤ c^m \mathbf M_g(S)` and `\omega_p^m(g') ≤ c^m \omega_p^m(g)` (`(L)`).
* **Monotonicity (`(P)`):** `\omega_1^m(g) ≤ \omega_p^m(g)` for all `p ≥ 1`.
* **Local Lipschitzness & continuity:** `\omega_p^m(γ t)` is locally Lipschitz along any smooth
  path `HasPathDeriv γ γ'` with constant proportional to `\omega_p^m(γ t₀)` (independent of `p`),
  and `\omega_p^m(g_j) → \omega_p^m(g)` as `g_j → g` in `Met(M)`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal Matrix
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Gram determinant comparison and metric comparison `(L)` -/

/-- If two real symmetric `m × m` matrices satisfy `0 ≤ A` and `0 ≤ B ≤ c² A` as quadratic forms
(`c ≥ 0`), then `B.det ≤ (c ^ 2) ^ m * A.det`. -/
theorem det_le_of_posSemidef_le {A B : Matrix (Fin m) (Fin m) ℝ} {c : ℝ} (_hc : 0 ≤ c)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hle : ∀ v : Fin m → ℝ, dotProduct v (B.mulVec v) ≤ c ^ 2 * dotProduct v (A.mulVec v)) :
    B.det ≤ (c ^ 2) ^ m * A.det := by
  have hA_quad : ∀ v : Fin m → ℝ, 0 ≤ dotProduct v (A.mulVec v) := fun v => by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hA).2 v
  have hB_quad : ∀ v : Fin m → ℝ, 0 ≤ dotProduct v (B.mulVec v) := fun v => by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hB).2 v
  by_cases hA_det : A.det = 0
  · -- If `A.det = 0`, `A` has a nonzero kernel vector `v`, so `vᵀ B v ≤ 0`, hence `B v = 0` and `B.det = 0`.
    have hker : ∃ v : Fin m → ℝ, v ≠ 0 ∧ A.mulVec v = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.2 hA_det
    obtain ⟨v, hv, hAv⟩ := hker
    have hBv0 : dotProduct v (B.mulVec v) ≤ 0 := by
      have h1 := hle v
      rw [hAv, dotProduct_zero, mul_zero] at h1
      exact h1
    have hBv_nonneg : 0 ≤ dotProduct v (B.mulVec v) := hB_quad v
    have hBv_eq : dotProduct v (B.mulVec v) = 0 := le_antisymm hBv0 hBv_nonneg
    have hBmul : B.mulVec v = 0 := by
      -- For PSD `B`, `vᵀ B v = 0 → B v = 0` via Cauchy--Schwarz on `B`.
      by_contra hne
      let w := B.mulVec v
      have hw : 0 < dotProduct w w := by
        have hpos : 0 < ∑ i, (w i) ^ 2 :=
          Finset.sum_pos' (fun i _ => sq_nonneg _) (by
            obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
              by_contra hall; push Not at hall; exact hne (funext hall)
            exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩)
        simpa [dotProduct, sq] using hpos
      -- Consider `(v + t • w)ᵀ B (v + t • w) ≥ 0` for all `t : ℝ`.
      have hquad : ∀ t : ℝ, 0 ≤ 2 * t * dotProduct w w + t ^ 2 * dotProduct w (B.mulVec w) := by
        intro t
        have h1 := hB_quad (v + t • w)
        have hBT : B.transpose = B := by simpa [Matrix.IsHermitian] using hB.1.eq
        have hsymm : dotProduct w (B.mulVec v) = dotProduct v (B.mulVec w) := by
          calc w ⬝ᵥ B.mulVec v = (Matrix.vecMul w B) ⬝ᵥ v := Matrix.dotProduct_mulVec w B v
            _ = (B.transpose.mulVec w) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
            _ = (B.mulVec w) ⬝ᵥ v := by rw [hBT]
            _ = v ⬝ᵥ B.mulVec w := dotProduct_comm _ _
        have hexp : dotProduct (v + t • w) (B.mulVec (v + t • w)) =
            dotProduct v (B.mulVec v) + t * dotProduct v (B.mulVec w) +
              t * dotProduct w (B.mulVec v) + t ^ 2 * dotProduct w (B.mulVec w) := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
            dotProduct_smul, smul_dotProduct, smul_eq_mul]
          ring
        rw [hexp, hBv_eq, zero_add, ← hsymm] at h1
        have hww : dotProduct w (B.mulVec v) = dotProduct w w := rfl
        rw [hww] at h1
        linarith
      let M_val := |dotProduct w (B.mulVec w)| + 1
      have hMpos : 0 < M_val := by positivity
      have hbad := hquad (-(dotProduct w w / M_val))
      have hbd : dotProduct w (B.mulVec w) ≤ M_val := by
        exact (le_abs_self _).trans (by linarith)
      have hsq_nonneg : 0 ≤ (dotProduct w w / M_val) ^ 2 := sq_nonneg _
      have h1 : (-(dotProduct w w / M_val)) ^ 2 * dotProduct w (B.mulVec w) ≤
          (dotProduct w w / M_val) ^ 2 * M_val := by
        rw [neg_sq]
        exact mul_le_mul_of_nonneg_left hbd hsq_nonneg
      have h2 : 2 * (-(dotProduct w w / M_val)) * dotProduct w w +
          (dotProduct w w / M_val) ^ 2 * M_val = -(dotProduct w w ^ 2 / M_val) := by
        field_simp; ring
      have hneg : 0 < dotProduct w w ^ 2 / M_val := by positivity
      linarith
    have hB_det : B.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, hBmul⟩
    rw [hA_det, hB_det, mul_zero]
  · -- When `A.det ≠ 0`, diagonalize `A` by its orthonormal eigenbasis `U` and set `S = U * diag(μ_i^{-1/2})`.
    let μ : Fin m → ℝ := hA.1.eigenvalues
    have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i => by
      let u := hA.1.eigenvectorBasis i
      have hu := hA.1.mulVec_eigenvectorBasis i
      have h1 := hA_quad u
      have hnorm : dotProduct (u : Fin m → ℝ) u = 1 := by
        have h1 : inner ℝ u u = (1 : ℝ) := by
          rw [real_inner_self_eq_norm_sq, hA.1.eigenvectorBasis.orthonormal.1 i, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
        simpa using h1
      rw [hu, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at h1
      exact h1
    have hA_det_prod : A.det = ∏ i, μ i := hA.1.det_eq_prod_eigenvalues
    have hμ_pos : ∀ i, 0 < μ i := fun i =>
      lt_of_le_of_ne (hμ_nonneg i) fun h0 => hA_det <| by
        rw [hA_det_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
    let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => (hA.1.eigenvectorBasis j) i
    have hU_orth : U.transpose * U = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h1 := orthonormal_iff_ite.1 hA.1.eigenvectorBasis.orthonormal i j
      simpa [U, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h1
    have hU_det_sq : U.det ^ 2 = 1 := by
      have h1 := congrArg Matrix.det hU_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      nlinarith
    have hAU : A * U = U * Matrix.diagonal μ := by
      ext i j
      have hcol : A.mulVec (hA.1.eigenvectorBasis j) = μ j • (hA.1.eigenvectorBasis j : Fin m → ℝ) :=
        hA.1.mulVec_eigenvectorBasis j
      have hL : (A * U) i j = A.mulVec (hA.1.eigenvectorBasis j) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, U]
      rw [hL, hcol, Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
      simp [U, mul_comm]
    let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i => (√(μ i))⁻¹
    let S : Matrix (Fin m) (Fin m) ℝ := U * D
    have hSTAS : S.transpose * A * S = 1 := by
      have hDT : D.transpose = D := Matrix.diagonal_transpose _
      have h1 : S.transpose * A * S = D * (U.transpose * (A * U)) * D := by
        simp only [S, Matrix.transpose_mul, hDT, Matrix.mul_assoc]
      rw [h1, hAU, ← Matrix.mul_assoc U.transpose, hU_orth, Matrix.one_mul]
      ext i j
      simp only [D, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        calc (√(μ i))⁻¹ * μ i * (√(μ i))⁻¹ = μ i / (√(μ i) * √(μ i)) := by ring
          _ = μ i / μ i := by rw [Real.mul_self_sqrt (hμ_nonneg i)]
          _ = 1 := div_self (hμ_pos i).ne'
      · simp [hij]
    let Q := S.transpose * B * S
    have hQ_sym : Q.IsHermitian := by
      rw [Matrix.IsHermitian]
      have hBT : B.transpose = B := by simpa [Matrix.IsHermitian] using hB.1.eq
      change Q.transpose = Q
      simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose, hBT, Matrix.mul_assoc]
    have hQ_quad : ∀ u : Fin m → ℝ, 0 ≤ dotProduct u (Q.mulVec u) ∧
        dotProduct u (Q.mulVec u) ≤ c ^ 2 * dotProduct u u := by
      intro u
      let v := S.mulVec u
      have hv : dotProduct u (Q.mulVec u) = dotProduct v (B.mulVec v) := by
        calc u ⬝ᵥ (S.transpose * B * S).mulVec u
            = u ⬝ᵥ S.transpose.mulVec (B.mulVec v) := by
                simp only [v, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          _ = (Matrix.vecMul u S.transpose) ⬝ᵥ (B.mulVec v) := Matrix.dotProduct_mulVec _ _ _
          _ = (S.mulVec u) ⬝ᵥ (B.mulVec v) := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          _ = v ⬝ᵥ B.mulVec v := rfl
      have hAv : dotProduct v (A.mulVec v) = dotProduct u u := by
        have h1 : dotProduct u ((S.transpose * A * S).mulVec u) = dotProduct v (A.mulVec v) := by
          calc u ⬝ᵥ (S.transpose * A * S).mulVec u
              = u ⬝ᵥ S.transpose.mulVec (A.mulVec v) := by
                  simp only [v, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
            _ = (Matrix.vecMul u S.transpose) ⬝ᵥ (A.mulVec v) := Matrix.dotProduct_mulVec _ _ _
            _ = (S.mulVec u) ⬝ᵥ (A.mulVec v) := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
            _ = v ⬝ᵥ A.mulVec v := rfl
        rw [← h1, hSTAS, Matrix.one_mulVec]
      rw [hv]
      exact ⟨hB_quad v, by rw [← hAv]; exact hle v⟩
    have hQ_det : Q.det ≤ (c ^ 2) ^ m := by
      rw [hQ_sym.det_eq_prod_eigenvalues]
      have hcard : (c ^ 2) ^ m = ∏ _i : Fin m, c ^ 2 := by simp
      rw [hcard]
      have heig : ∀ i : Fin m, 0 ≤ hQ_sym.eigenvalues i ∧ hQ_sym.eigenvalues i ≤ c ^ 2 := by
        intro i
        let u := hQ_sym.eigenvectorBasis i
        have hu := hQ_sym.mulVec_eigenvectorBasis i
        have hnorm : dotProduct (u : Fin m → ℝ) u = 1 := by
          have h2 : inner ℝ u u = (1 : ℝ) := by
            rw [real_inner_self_eq_norm_sq, hQ_sym.eigenvectorBasis.orthonormal.1 i, one_pow]
          rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
          simpa using h2
        have h1 := hQ_quad u
        rw [hu, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at h1
        simpa using h1
      have hprod : ∀ s : Finset (Fin m), ∏ i ∈ s, hQ_sym.eigenvalues i ≤ ∏ _i ∈ s, c ^ 2 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          exact mul_le_mul (heig a).2 ih (Finset.prod_nonneg fun i _ => (heig i).1) (sq_nonneg c)
      exact hprod Finset.univ
    have hS_det_sq : S.det ^ 2 * A.det = 1 := by
      have h1 := congrArg Matrix.det hSTAS
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      nlinarith
    have hdet_rel : B.det = Q.det * A.det := by
      have h1 : Q.det = S.det ^ 2 * B.det := by
        simp only [Q, Matrix.det_mul, Matrix.det_transpose]; ring
      calc B.det = 1 * B.det := (one_mul _).symm
        _ = (S.det ^ 2 * A.det) * B.det := by rw [hS_det_sq]
        _ = (S.det ^ 2 * B.det) * A.det := by ring
        _ = Q.det * A.det := by rw [h1]
    rw [hdet_rel]
    have hA_nonneg : 0 ≤ A.det := by rw [hA_det_prod]; exact Finset.prod_nonneg fun i _ => hμ_nonneg i
    exact mul_le_mul_of_nonneg_right hQ_det hA_nonneg

/-- Metric comparison on `areaDensity`: if `g, g' ∈ Met n M` satisfy `g' ≤ c² g` (`c ≥ 0`), then
`areaDensity g' F y ≤ c^m * areaDensity g F y`. -/
theorem areaDensity_le_mul {g g' : SymTensor n M} (hg : g ∈ Met n M) (hg' : g' ∈ Met n M)
    {c : ℝ} (hc : 0 ≤ c) (hcomp : ∀ (x : M) (v : TangentSpace (𝓡 n) x), g'.1 x v v ≤ c ^ 2 * g.1 x v v)
    (F : Eu m → M) (y : Eu m) :
    areaDensity g' F y ≤ c ^ m * areaDensity g F y := by
  unfold areaDensity
  set v : Fin m → TangentSpace (𝓡 n) (F y) :=
    fun i => mfderiv (𝓡 m) (𝓡 n) F y (EuclideanSpace.single i (1 : ℝ))
  have hPSD : ∀ h ∈ Met n M, (gram h (F y) v).PosSemidef := by
    intro h hh
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun a => ?_⟩
    · ext i j; exact h.2 (F y) (v j) (v i)
    · have hlin : dotProduct a ((gram h (F y) v).mulVec a) =
          h.1 (F y) (∑ i, a i • v i) (∑ i, a i • v i) := by
        simp only [dotProduct, Matrix.mulVec, gram, Matrix.of_apply, map_sum, map_smul,
          FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [h.2 (F y) (v j) (v i)]; ring
      simpa [hlin] using Continuity.nonneg_of_mem hh (F y) (∑ i, a i • v i)
  have hle : ∀ a : Fin m → ℝ,
      dotProduct a ((gram g' (F y) v).mulVec a) ≤ c ^ 2 * dotProduct a ((gram g (F y) v).mulVec a) := by
    intro a
    have hlin : ∀ h : SymTensor n M, dotProduct a ((gram h (F y) v).mulVec a) =
        h.1 (F y) (∑ i, a i • v i) (∑ i, a i • v i) := by
      intro h
      simp only [dotProduct, Matrix.mulVec, gram, Matrix.of_apply, map_sum, map_smul,
        FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [h.2 (F y) (v j) (v i)]; ring
    rw [hlin g', hlin g]
    exact hcomp (F y) _
  have hdet := det_le_of_posSemidef_le hc (hPSD g hg) (hPSD g' hg') hle
  calc √(gram g' (F y) v).det
      ≤ √((c ^ 2) ^ m * (gram g (F y) v).det) := Real.sqrt_le_sqrt hdet
    _ = √((c ^ m) ^ 2 * (gram g (F y) v).det) := by congr 2; ring
    _ = c ^ m * √(gram g (F y) v).det := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hc m)]

/-- Metric comparison on `pieceVarifold`: if `g' ≤ c² g` (`c ≥ 0`), then
`pieceVarifold g' F K ≤ ENNReal.ofReal (c ^ m) • pieceVarifold g F K` on `Plane.pt ⁻¹' B`. -/
theorem pieceVarifold_le_mul {g g' : SymTensor n M} (hg : g ∈ Met n M) (hg' : g' ∈ Met n M)
    {c : ℝ} (hc : 0 ≤ c) (hcomp : ∀ (x : M) (v : TangentSpace (𝓡 n) x), g'.1 x v v ≤ c ^ 2 * g.1 x v v)
    {F : Eu m → M} {K : Set (Eu m)} (hpiece : IsC1Piece m M F K) (S : Set (Plane n M))
    (hS : MeasurableSet S) :
    pieceVarifold g' F K S ≤ ENNReal.ofReal (c ^ m) * pieceVarifold g F K S := by
  unfold pieceVarifold
  change (Measure.map (tangentPlaneMap F)
      ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g' F y))) S ≤
    ENNReal.ofReal (c ^ m) * (Measure.map (tangentPlaneMap F)
      ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g F y))) S
  rw [Measure.map_apply_of_aemeasurable (hpiece.aemeasurable_tangentPlaneMap g') hS,
    Measure.map_apply_of_aemeasurable (hpiece.aemeasurable_tangentPlaneMap g) hS]
  have hle_dens : ∀ y, ENNReal.ofReal (areaDensity g' F y) ≤
      ENNReal.ofReal (c ^ m) * ENNReal.ofReal (areaDensity g F y) := fun y => by
    rw [← ENNReal.ofReal_mul (pow_nonneg hc m)]
    exact ENNReal.ofReal_le_ofReal (areaDensity_le_mul hg hg' hc hcomp F y)
  have h1 : ∀ (μ : Measure (Eu m)) (f₁ f₂ : Eu m → ℝ≥0∞), (∀ y, f₁ y ≤ f₂ y) →
      (μ.withDensity f₁) (tangentPlaneMap F ⁻¹' S) ≤ (μ.withDensity f₂) (tangentPlaneMap F ⁻¹' S) := by
    intro μ f₁ f₂ h
    have hle_m : μ.withDensity f₁ ≤ μ.withDensity f₂ :=
      Measure.le_iff.2 fun A hA => by
        rw [withDensity_apply _ hA, withDensity_apply _ hA]
        exact setLIntegral_mono' hA fun y _ => h y
    exact hle_m _
  calc ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g' F y))
        (tangentPlaneMap F ⁻¹' S)
      ≤ ((volume.restrict K).withDensity fun y =>
          ENNReal.ofReal (c ^ m) * ENNReal.ofReal (areaDensity g F y))
          (tangentPlaneMap F ⁻¹' S) := h1 _ _ _ hle_dens
    _ = ENNReal.ofReal (c ^ m) * ((volume.restrict K).withDensity fun y =>
          ENNReal.ofReal (areaDensity g F y)) (tangentPlaneMap F ⁻¹' S) := by
        have hsmul : ((volume.restrict K).withDensity fun y =>
            ENNReal.ofReal (c ^ m) * ENNReal.ofReal (areaDensity g F y)) =
            ENNReal.ofReal (c ^ m) • ((volume.restrict K).withDensity fun y =>
            ENNReal.ofReal (areaDensity g F y)) := by
          ext A hA
          rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA, withDensity_apply _ hA,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [hsmul, Measure.smul_apply, smul_eq_mul]

/-- Metric comparison on cycle mass: if `g' ≤ c² g` (`c ≥ 0`), then
`\mathbf M_{g'}(T) ≤ c^m \mathbf M_g(T)`. -/
theorem rectChain_mass_le_mul {g g' : SymTensor n M} (hg : g ∈ Met n M) (hg' : g' ∈ Met n M)
    {c : ℝ} (hc : 0 ≤ c) (hcomp : ∀ (x : M) (v : TangentSpace (𝓡 n) x), g'.1 x v v ≤ c ^ 2 * g.1 x v v)
    (S : RectChain m M) :
    S.mass g' hg' ≤ ENNReal.ofReal (c ^ m) * S.mass g hg := by
  induction S using Quotient.ind with
  | _ R =>
    change (R.varifold g') univ ≤ ENNReal.ofReal (c ^ m) * (R.varifold g) univ
    rw [RectRep.varifold, RectRep.varifold, Measure.sum_apply _ MeasurableSet.univ,
      Measure.sum_apply _ MeasurableSet.univ, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun j =>
      pieceVarifold_le_mul hg hg' hc hcomp (R.piece j) univ MeasurableSet.univ

/-- **Property (L)** for general `m`-cycle widths:
if `0 < c, c₁`, `g' ≤ c² g`, and `g ≤ c₁² g'`, then `\omega_p^m(g') ≤ c^m \omega_p^m(g)`. -/
theorem mWidth_le_mul {lam : Cocycle (ZeroCycleComp m M) (n - m)}
    {g g' : SymTensor n M} (hg : g ∈ Met n M) (hg' : g' ∈ Met n M)
    {c c₁ : ℝ} (hc : 0 < c) (hcomp : ∀ (x : M) (v : TangentSpace (𝓡 n) x), g'.1 x v v ≤ c ^ 2 * g.1 x v v)
    (hc₁ : 0 < c₁) (hcomp₁ : ∀ (x : M) (v : TangentSpace (𝓡 n) x), g.1 x v v ≤ c₁ ^ 2 * g'.1 x v v)
    (p : ℕ) :
    mWidth m lam g' hg' p ≤ ENNReal.ofReal (c ^ m) * mWidth m lam g hg p := by
  unfold mWidth
  have hc_ne0 : ENNReal.ofReal (c ^ m) ≠ 0 := by simp [pow_pos hc m]
  rw [ENNReal.mul_iInf_of_ne hc_ne0 ENNReal.ofReal_ne_top]
  refine iInf_mono fun N => ?_
  rw [ENNReal.mul_iInf_of_ne hc_ne0 ENNReal.ofReal_ne_top]
  refine iInf_mono fun L => ?_
  rw [ENNReal.mul_iInf_of_ne hc_ne0 ENNReal.ofReal_ne_top]
  refine iInf_mono fun X => ?_
  rw [ENNReal.mul_iInf_of_ne hc_ne0 ENNReal.ofReal_ne_top]
  refine iInf_mono fun Φ => ?_
  rw [ENNReal.mul_iInf_of_ne hc_ne0 ENNReal.ofReal_ne_top]
  refine iInf_mono' fun hsw => ?_
  -- Show `IsMSweepout m p lam g' hg' X Φ` from `IsMSweepout m p lam g hg X Φ`.
  have hsw' : IsMSweepout m p lam g' hg' X Φ := by
    refine ⟨hsw.1, ?_, ?_⟩
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := ENNReal.ofReal (c ^ m)) ENNReal.ofReal_ne_top hsw.2.1) ?_
      refine iSup_le fun x => (rectChain_mass_le_mul hg hg' hc.le hcomp (Φ x).1.1).trans ?_
      exact mul_le_mul_right (le_iSup (fun y : X.carrier => (Φ y).1.mass g hg) x) _
    · -- No mass concentration transfers because `riemDist g ≤ c₁ * riemDist g'` and weight scales by `c^m`.
      have hdist : ∀ z y : M, riemDist g z y ≤ ENNReal.ofReal c₁ * riemDist g' z y :=
        fun z y => riemDist_le hc₁ hcomp₁ z y
      have hwt : ∀ (T : Mod2Cycle m M) (B : Set M), MeasurableSet[borel M] B →
          cycleWeight g' hg' T B ≤ ENNReal.ofReal (c ^ m) * cycleWeight g hg T B := by
        intro T B hB
        rcases T with ⟨S, _⟩
        induction S using Quotient.ind with
        | _ R =>
          have hpt : Continuous (Plane.pt : Plane n M → M) := by
            let A := canonicalAmbient M
            have h1 : Continuous (fun P : Plane n M => A.e.1 P.pt) :=
              continuous_fst.comp (continuous_planeEmbed A)
            have h3 : Continuous (fun P : Plane n M => A.ρ (A.e.1 P.pt)) :=
              A.smooth.continuousOn.comp_continuous h1 fun P => A.subset_O (A.range_subset ⟨P.pt, rfl⟩)
            simpa [A.retract] using h3
          have hBm : MeasurableSet (Plane.pt ⁻¹' B) := hpt.measurable hB
          change (R.varifold g') (Plane.pt ⁻¹' B) ≤
            ENNReal.ofReal (c ^ m) * (R.varifold g) (Plane.pt ⁻¹' B)
          rw [RectRep.varifold, RectRep.varifold, Measure.sum_apply _ hBm, Measure.sum_apply _ hBm,
            ← ENNReal.tsum_mul_left]
          exact ENNReal.tsum_le_tsum fun j =>
            pieceVarifold_le_mul hg hg' hc.le hcomp (R.piece j) _ hBm
      -- Monotonicity of ball radius under `c₁` scaling:
      have hlim : Tendsto (fun r : ℝ≥0∞ => ENNReal.ofReal (c ^ m) *
          ⨆ (x : X.carrier) (z : M), cycleWeight g hg (Φ x).1
            {y : M | riemDist g z y < ENNReal.ofReal c₁ * r}) (𝓝[>] 0) (𝓝 0) := by
        have hmul_r : Tendsto (fun r : ℝ≥0∞ => ENNReal.ofReal c₁ * r) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h1 : Tendsto (fun r : ℝ≥0∞ => ENNReal.ofReal c₁ * r) (𝓝 0)
                (𝓝 (ENNReal.ofReal c₁ * 0)) :=
              ENNReal.Tendsto.const_mul tendsto_id (Or.inr ENNReal.ofReal_ne_top)
            simpa using h1.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          · filter_upwards [self_mem_nhdsWithin] with r hr
            exact ENNReal.mul_pos (by simp [hc₁]) (ne_of_gt hr)
        have hcomp_t := hsw.2.2.comp hmul_r
        have hsc := ENNReal.Tendsto.const_mul hcomp_t (a := ENNReal.ofReal (c ^ m))
          (Or.inr ENNReal.ofReal_ne_top)
        simpa using hsc
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
      intro r
      refine iSup_le fun x => iSup_le fun z => ?_
      have hsub : {y : M | riemDist g' z y < r} ⊆ {y : M | riemDist g z y < ENNReal.ofReal c₁ * r} := by
        intro y hy
        exact lt_of_le_of_lt (hdist z y)
          (ENNReal.mul_lt_mul_right (by simp [hc₁]) ENNReal.ofReal_ne_top hy)
      have hle_meas : ∀ (T : Mod2Cycle m M) (S : Set (Plane n M)),
          (T.varifold g' hg') S ≤ ENNReal.ofReal (c ^ m) * (T.varifold g hg) S := by
        intro T S
        have hle_m : T.varifold g' hg' ≤ ENNReal.ofReal (c ^ m) • T.varifold g hg := by
          refine Measure.le_iff.2 fun A hA => ?_
          rcases T with ⟨R_q, _⟩
          induction R_q using Quotient.ind with
          | _ R =>
            change (R.varifold g') A ≤ ENNReal.ofReal (c ^ m) * (R.varifold g) A
            rw [RectRep.varifold, RectRep.varifold, Measure.sum_apply _ hA, Measure.sum_apply _ hA,
              ← ENNReal.tsum_mul_left]
            exact ENNReal.tsum_le_tsum fun j =>
              pieceVarifold_le_mul hg hg' hc.le hcomp (R.piece j) A hA
        exact hle_m S
      calc cycleWeight g' hg' (Φ x).1 {y : M | riemDist g' z y < r}
          ≤ ENNReal.ofReal (c ^ m) * cycleWeight g hg (Φ x).1 {y : M | riemDist g' z y < r} :=
              hle_meas (Φ x).1 _
        _ ≤ ENNReal.ofReal (c ^ m) * cycleWeight g hg (Φ x).1 {y : M | riemDist g z y < ENNReal.ofReal c₁ * r} :=
              mul_le_mul_right (measure_mono (preimage_mono hsub)) _
        _ ≤ ENNReal.ofReal (c ^ m) * ⨆ x', ⨆ z', cycleWeight g hg (Φ x').1 {y : M | riemDist g z' y < ENNReal.ofReal c₁ * r} :=
              mul_le_mul_right (le_iSup_of_le x (le_iSup (fun z' => cycleWeight g hg (Φ x).1 {y : M | riemDist g z' y < ENNReal.ofReal c₁ * r}) z)) _
  refine ⟨hsw', ?_⟩
  refine iSup_le fun x => ?_
  exact (rectChain_mass_le_mul hg hg' hc.le hcomp (Φ x).1.1).trans
    (mul_le_mul_right (le_iSup (fun y : X.carrier => (Φ y).1.mass g hg) x) _)

/-- **Property (P) monotonicity:** `\omega_1^m(g) ≤ \omega_p^m(g)` for every `p ≥ 1`,
because every `p`-sweepout is a `1`-sweepout. -/
theorem mWidth_one_le {lam : Cocycle (ZeroCycleComp m M) (n - m)}
    (g : SymTensor n M) (hg : g ∈ Met n M) {p : ℕ} (hp : 1 ≤ p) :
    mWidth m lam g hg 1 ≤ mWidth m lam g hg p := by
  unfold mWidth
  refine iInf_mono fun N => iInf_mono fun L => iInf_mono fun X => iInf_mono fun Φ => ?_
  refine iInf_mono' fun hsw => ?_
  have hcoc : IsCocycle (cochainPullback Φ lam.1) := by
    unfold IsCocycle
    rw [← cochainPullback_coboundary, lam.2]
    funext σ; rfl
  exact ⟨⟨hasNonzeroCupPow_of_le hcoc hp hsw.1, hsw.2.1, hsw.2.2⟩, le_rfl⟩

/-- **Local Lipschitzness of `\omega_p^m(γ t)` along smooth paths:** there exist
`ε > 0` and `L ≥ 0` (independent of `p`) such that `γ t ∈ Met n M` for `|t - t₀| < ε`, and for
every `p` with `\omega_p^m(γ t₀) < ⊤`, `\omega_p^m(γ t) < ⊤` and
`|(\omega_p^m(γ t')).toReal - (\omega_p^m(γ t)).toReal| ≤ L * (\omega_p^m(γ t₀)).toReal * |t' - t|`. -/
theorem exists_lipschitz_mWidth {lam : Cocycle (ZeroCycleComp m M) (n - m)}
    {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') {t₀ : ℝ} (h₀ : γ t₀ ∈ Met n M) :
    ∃ ε > 0, ∃ L : ℝ, 0 ≤ L ∧ ∃ hmet : ∀ t, |t - t₀| < ε → γ t ∈ Met n M,
      ∀ p : ℕ, mWidth m lam (γ t₀) h₀ p ≠ ⊤ →
        (∀ t (ht : |t - t₀| < ε), mWidth m lam (γ t) (hmet t ht) p ≠ ⊤) ∧
        ∀ t t' (ht : |t - t₀| < ε) (ht' : |t' - t₀| < ε),
          |(mWidth m lam (γ t') (hmet t' ht') p).toReal -
            (mWidth m lam (γ t) (hmet t ht) p).toReal| ≤
            L * (mWidth m lam (γ t₀) h₀ p).toReal * |t' - t| := by
  obtain ⟨ε₁, hε₁, L, hL, hmet₁, hcomp⟩ := exists_comparison_path hγ h₀
  obtain ⟨ε, hε, hεε₁, hεL⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ L * (2 * ε) ≤ 1 := by
    refine ⟨min ε₁ (1 / (2 * (L + 1))), by positivity, min_le_left _ _, ?_⟩
    calc L * (2 * min ε₁ (1 / (2 * (L + 1)))) ≤ L * (2 * (1 / (2 * (L + 1)))) := by
          gcongr; exact min_le_right _ _
      _ = L / (L + 1) := by field_simp
      _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hmet : ∀ t, |t - t₀| < ε → γ t ∈ Met n M := fun t ht => hmet₁ t (ht.trans_le hεε₁)
  have hw : ∀ t t' (ht : |t - t₀| < ε) (ht' : |t' - t₀| < ε) p,
      mWidth m lam (γ t') (hmet t' ht') p ≤
        ENNReal.ofReal ((1 + L * |t' - t|) ^ m) * mWidth m lam (γ t) (hmet t ht) p := by
    intro t t' ht ht' p
    have h1 : 0 < 1 + L * |t' - t| := by positivity
    refine mWidth_le_mul (hmet t ht) (hmet t' ht') h1
      (hcomp t t' (ht.trans_le hεε₁) (ht'.trans_le hεε₁)) h1 ?_ p
    rw [abs_sub_comm t' t]
    exact hcomp t' t (ht'.trans_le hεε₁) (ht.trans_le hεε₁)
  have hsmall : ∀ t t', |t - t₀| < ε → |t' - t₀| < ε → L * |t' - t| ≤ 1 := by
    intro t t' ht ht'
    refine le_trans ?_ hεL
    gcongr
    have h1 := abs_sub_le t' t₀ t
    rw [abs_sub_comm t₀ t] at h1
    linarith
  have h00 : |t₀ - t₀| < ε := by simpa using hε
  refine ⟨ε, hε, 2 ^ m * L * 2 ^ m, by positivity, hmet, fun p hp => ?_⟩
  have hfin : ∀ t (ht : |t - t₀| < ε), mWidth m lam (γ t) (hmet t ht) p ≠ ⊤ := fun t ht =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp) (hw t₀ t h00 ht p)
  have hbd : ∀ t (ht : |t - t₀| < ε),
      (mWidth m lam (γ t) (hmet t ht) p).toReal ≤ 2 ^ m * (mWidth m lam (γ t₀) h₀ p).toReal := by
    intro t ht
    have h1 := hw t₀ t h00 ht p
    have h2 : (mWidth m lam (γ t) (hmet t ht) p).toReal ≤
        (1 + L * |t - t₀|) ^ m * (mWidth m lam (γ t₀) h₀ p).toReal := by
      have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
    refine h2.trans ?_
    gcongr
    linarith [hsmall t₀ t h00 ht]
  have hup : ∀ t t' (ht : |t - t₀| < ε) (ht' : |t' - t₀| < ε),
      (mWidth m lam (γ t') (hmet t' ht') p).toReal - (mWidth m lam (γ t) (hmet t ht) p).toReal ≤
        2 ^ m * L * 2 ^ m * (mWidth m lam (γ t₀) h₀ p).toReal * |t' - t| := by
    intro t t' ht ht'
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin t ht))
      (hw t t' ht ht' p)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    have h2 := Continuity.one_add_pow_le (by positivity) (hsmall t t' ht ht') m
    have h3 : (mWidth m lam (γ t') (hmet t' ht') p).toReal ≤
        (1 + 2 ^ m * (L * |t' - t|)) * (mWidth m lam (γ t) (hmet t ht) p).toReal :=
      h1.trans (mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg)
    have h4 : 2 ^ m * (L * |t' - t|) * (mWidth m lam (γ t) (hmet t ht) p).toReal ≤
        2 ^ m * (L * |t' - t|) * (2 ^ m * (mWidth m lam (γ t₀) h₀ p).toReal) :=
      mul_le_mul_of_nonneg_left (hbd t ht) (by positivity)
    linarith
  refine ⟨hfin, fun t t' ht ht' => abs_le.2 ⟨?_, hup t t' ht ht'⟩⟩
  have h1 := hup t' t ht' ht
  rw [abs_sub_comm t t'] at h1
  linarith

/-- **Continuity of `\omega_p^m`** along converging sequences of metrics in `Met n M`. -/
theorem tendsto_mWidth {lam : Cocycle (ZeroCycleComp m M) (n - m)}
    {s : ℕ → SymTensor n M} {g : SymTensor n M} (hs_met : ∀ j, s j ∈ Met n M)
    (hg : g ∈ Met n M) (hs : Tendsto s atTop (𝓝 g)) {p : ℕ} (hp : mWidth m lam g hg p ≠ ⊤) :
    Tendsto (fun j => mWidth m lam (s j) (hs_met j) p) atTop (𝓝 (mWidth m lam g hg p)) := by
  have hcomp : ∀ c : ℝ, 1 < c → ∀ᶠ j in atTop,
      mWidth m lam (s j) (hs_met j) p ≤ ENNReal.ofReal c ^ m * mWidth m lam g hg p ∧
        mWidth m lam g hg p ≤ ENNReal.ofReal c ^ m * mWidth m lam (s j) (hs_met j) p := by
    intro c hc
    have hc0 : 0 < c := one_pos.trans hc
    filter_upwards [hs.eventually (Continuity.eventually_comparable hg hc)] with j hj
    have hpow : ENNReal.ofReal (c ^ m) = ENNReal.ofReal c ^ m := ENNReal.ofReal_pow hc0.le m
    exact ⟨hpow ▸ mWidth_le_mul hg (hs_met j) hc0 (fun x v => (hj x v).1) hc0 (fun x v => (hj x v).2) p,
      hpow ▸ mWidth_le_mul (hs_met j) hg hc0 (fun x v => (hj x v).2) hc0 (fun x v => (hj x v).1) p⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨c, hc, hca⟩ := Continuity.exists_one_lt_mul_lt ha.ne_top ha m
    filter_upwards [hcomp c hc] with j hj
    by_contra hle
    refine absurd (hj.2.trans ?_) (not_le.2 hca)
    gcongr
    exact not_lt.1 hle
  · obtain ⟨c, hc, hca⟩ := Continuity.exists_one_lt_mul_lt hp ha m
    filter_upwards [hcomp c hc] with j hj
    exact hj.1.trans_lt hca

end MinimalEquidistribution
