/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.VarifoldCompactness
public import MinimalEquidistribution.Proofs.Mod2CycleAdd
public import DistinctAreas.Geometry.AmbientPos
public import DistinctAreas.Geometry.VariedVarifold
public import DistinctAreas.Surface.GramLemmas
public import DistinctAreas.Width.Limits
public import Mathlib.Analysis.Matrix.Normed

/-!
# Ambient Block-Diagonal Determinant Identity, Equation `(3)`, and Weak-* Closedness of Stationarity

We prove the elementary ambient linear-algebra identity: for any subspace `W ≤ Eu N'` with
orthogonal projection matrix `Q = linMat W.starProjection` and any symmetric `N' × N'` matrices
`G` (positive definite) and `K`,
`det (Q K Q + (1 - Q) G (1 - Q)) / det (Q G Q + (1 - Q) G (1 - Q)) = det (K|_W) / det (G|_W)`.

From this single `C^∞` ambient formula we immediately deduce:
1. **`first_variation_eq_3` (Equation `(3)`):** uniform `O((t - t₀)²)` Taylor expansion
   of `\mathbf M_{γ(t)}(T)` around `t = t₀` for any smooth path `HasPathDeriv γ γ'` and every
   mod-2 cycle `T`.
2. **`planeJacobian_C2_expansion`:** uniform `C^2` expansion of `s ↦ planeJacobian g (Φ s) P`
   and `s ↦ ∫ P, planeJacobian g (Φ s) P ∂V` for any smooth `1`-parameter variation `Φ : ℝ × M → M`
   with `Φ (0, x) = x`.
3. **`isStationary_of_varifoldTendsto`, `isStationaryIn_of_varifoldTendsto`,
   `isStableIn_of_varifoldTendsto`:** weak-* closedness of stationarity and stability.
4. **`isMVarifold_of_varifoldTendsto`:** weak-* closedness of `IsMVarifold m`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal Matrix Matrix.Norms.Elementwise RealInnerProductSpace
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Part 1: Ambient block-diagonal determinant ratio identity -/

private theorem dotProduct_mulVec_left_fv {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (x y : Fin k → ℝ) :
    dotProduct (M.mulVec x) y = dotProduct x (Mᵀ.mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem dotProduct_block_add {N' : ℕ} (Q A G : Matrix (Fin N') (Fin N') ℝ)
    (hQ_symm : Qᵀ = Q) (x y : Fin N' → ℝ) :
    dotProduct x ((Q * A * Q + (1 - Q) * G * (1 - Q)).mulVec y) =
      dotProduct (Q.mulVec x) (A.mulVec (Q.mulVec y)) +
      dotProduct ((1 - Q).mulVec x) (G.mulVec ((1 - Q).mulVec y)) := by
  have h1Q_symm : (1 - Q)ᵀ = 1 - Q := by rw [Matrix.transpose_sub, Matrix.transpose_one, hQ_symm]
  rw [Matrix.add_mulVec, dotProduct_add]
  congr 1
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    calc dotProduct x (Q.mulVec (A.mulVec (Q.mulVec y)))
        = dotProduct x (Qᵀ.mulVec (A.mulVec (Q.mulVec y))) := by rw [hQ_symm]
      _ = dotProduct (Q.mulVec x) (A.mulVec (Q.mulVec y)) := (dotProduct_mulVec_left_fv Q x _).symm
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    calc dotProduct x ((1 - Q).mulVec (G.mulVec ((1 - Q).mulVec y)))
        = dotProduct x ((1 - Q)ᵀ.mulVec (G.mulVec ((1 - Q).mulVec y))) := by rw [h1Q_symm]
      _ = dotProduct ((1 - Q).mulVec x) (G.mulVec ((1 - Q).mulVec y)) :=
          (dotProduct_mulVec_left_fv (1 - Q) x _).symm

set_option maxHeartbeats 600000 in
/-- **Block-diagonal determinant ratio identity:**
For any subspace `W ≤ Eu N'`, `Q = linMat W.starProjection`, symmetric `G` (positive definite)
and `K : Matrix (Fin N') (Fin N') ℝ`, and any basis `v : Fin d → W` (`d = finrank ℝ W`),
`det (Q * K * Q + (1 - Q) * G * (1 - Q)) / det (Q * G * Q + (1 - Q) * G * (1 - Q)) =
  det (Matrix.of (fun i j => (v i).ofLp ⬝ᵥ K.mulVec (v j).ofLp)) /
  det (Matrix.of (fun i j => (v i).ofLp ⬝ᵥ G.mulVec (v j).ofLp))`,
and the denominator is strictly positive. -/
theorem det_block_proj_ratio {N' d : ℕ} (W : Submodule ℝ (Eu N'))
    (G K : Matrix (Fin N') (Fin N') ℝ) (hG_symm : Gᵀ = G)
    (hG_pos : ∀ u : Fin N' → ℝ, u ≠ 0 → 0 < dotProduct u (G.mulVec u))
    (v : Fin d → Eu N') (hv_mem : ∀ i, v i ∈ W) (hv_li : LinearIndependent ℝ v)
    (hd : Module.finrank ℝ W = d) :
    let Q : Matrix (Fin N') (Fin N') ℝ := linMat W.starProjection
    0 < (Q * G * Q + (1 - Q) * G * (1 - Q)).det ∧
    (Q * K * Q + (1 - Q) * G * (1 - Q)).det / (Q * G * Q + (1 - Q) * G * (1 - Q)).det =
      (Matrix.of (fun i j : Fin d => dotProduct (v i).ofLp (K.mulVec (v j).ofLp))).det /
      (Matrix.of (fun i j : Fin d => dotProduct (v i).ofLp (G.mulVec (v j).ofLp))).det := by
  intro Q
  let d' : ℕ := Module.finrank ℝ Wᗮ
  let bW : OrthonormalBasis (Fin d) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hd)
  let bO : OrthonormalBasis (Fin d') ℝ Wᗮ := stdOrthonormalBasis ℝ Wᗮ
  let e_sum : (W × Wᗮ) ≃ₗ[ℝ] Eu N' := W.prodEquivOfIsCompl Wᗮ W.isCompl_orthogonal
  let b : Module.Basis (Fin d ⊕ Fin d') ℝ (Eu N') := (bW.toBasis.prod bO.toBasis).map e_sum
  have hb_inl : ∀ i : Fin d, b (Sum.inl i) = (bW i : Eu N') := fun i => by
    simp only [b, e_sum, Module.Basis.map_apply, Module.Basis.prod_apply, OrthonormalBasis.coe_toBasis]
    change (W.subtype.coprod Wᗮ.subtype) (bW i, 0) = ↑(bW i); simp
  have hb_inr : ∀ j : Fin d', b (Sum.inr j) = (bO j : Eu N') := fun j => by
    simp only [b, e_sum, Module.Basis.map_apply, Module.Basis.prod_apply, OrthonormalBasis.coe_toBasis]
    change (W.subtype.coprod Wᗮ.subtype) (0, bO j) = ↑(bO j); simp
  have hcard : Fintype.card (Fin d ⊕ Fin d') = N' := by
    have h1 := Module.finrank_eq_card_basis b
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.symm
  let eIdx : Fin d ⊕ Fin d' ≃ Fin N' := Fintype.equivFinOfCardEq hcard
  let U : Matrix (Fin N') (Fin d ⊕ Fin d') ℝ := Matrix.of fun r α => (b α).ofLp r
  have hU_mul : ∀ (M : Matrix (Fin N') (Fin N') ℝ) (α β : Fin d ⊕ Fin d'),
      (Uᵀ * M * U) α β = dotProduct (b α).ofLp (M.mulVec (b β).ofLp) := fun M α β => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have hQ_apply : ∀ u : Eu N', Q.mulVec u.ofLp = (W.starProjection u).ofLp := fun u => by
    ext r
    simp only [Q, linMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hu : u = ∑ j : Fin N', u j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [EuclideanSpace.single, Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have h1Q_apply : ∀ u : Eu N', (1 - Q).mulVec u.ofLp = (u - W.starProjection u).ofLp := fun u => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hQ_apply u]; rfl
  have hQ_inl : ∀ i : Fin d, Q.mulVec (b (Sum.inl i)).ofLp = (b (Sum.inl i)).ofLp := fun i => by
    rw [hQ_apply, hb_inl i, Submodule.starProjection_eq_self_iff.2 (bW i).2]
  have hQ_inr : ∀ j : Fin d', Q.mulVec (b (Sum.inr j)).ofLp = 0 := fun j => by
    rw [hQ_apply, hb_inr j, (Submodule.starProjection_apply_eq_zero_iff W).2 (bO j).2]; rfl
  have h1Q_inl : ∀ i : Fin d, (1 - Q).mulVec (b (Sum.inl i)).ofLp = 0 := fun i => by
    rw [h1Q_apply, hb_inl i, Submodule.starProjection_eq_self_iff.2 (bW i).2, sub_self]; rfl
  have h1Q_inr : ∀ j : Fin d', (1 - Q).mulVec (b (Sum.inr j)).ofLp = (b (Sum.inr j)).ofLp := fun j => by
    rw [h1Q_apply, hb_inr j, (Submodule.starProjection_apply_eq_zero_iff W).2 (bO j).2, sub_zero]
  have hQ_symm : Qᵀ = Q := by
    ext r s
    simp only [Q, Matrix.transpose_apply, linMat, Matrix.of_apply]
    have h1 := Submodule.inner_starProjection_left_eq_right W
      (EuclideanSpace.single r (1 : ℝ)) (EuclideanSpace.single s (1 : ℝ))
    have heval : ∀ (a : Fin N') (u : Eu N'),
        inner ℝ (EuclideanSpace.single a (1 : ℝ)) u = u.ofLp a := fun a u => by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.single, Pi.single_apply]
    have hL : inner ℝ (W.starProjection (EuclideanSpace.single r (1 : ℝ))) (EuclideanSpace.single s (1 : ℝ)) =
        (W.starProjection (EuclideanSpace.single r (1 : ℝ))).ofLp s := by
      rw [real_inner_comm]; exact heval s _
    have hR : inner ℝ (EuclideanSpace.single r (1 : ℝ)) (W.starProjection (EuclideanSpace.single s (1 : ℝ))) =
        (W.starProjection (EuclideanSpace.single s (1 : ℝ))).ofLp r := heval r _
    rw [hL, hR] at h1
    exact h1
  have hblock : ∀ (A : Matrix (Fin N') (Fin N') ℝ),
      Uᵀ * (Q * A * Q + (1 - Q) * G * (1 - Q)) * U =
        Matrix.fromBlocks
          (Matrix.of fun i j : Fin d => dotProduct (b (Sum.inl i)).ofLp (A.mulVec (b (Sum.inl j)).ofLp))
          0 0
          (Matrix.of fun i j : Fin d' => dotProduct (b (Sum.inr i)).ofLp (G.mulVec (b (Sum.inr j)).ofLp)) := by
    intro A
    ext α β
    rw [hU_mul, dotProduct_block_add Q A G hQ_symm]
    cases α with
    | inl i =>
      cases β with
      | inl j => simp [hQ_inl, h1Q_inl]
      | inr j => simp [hQ_inl, hQ_inr, h1Q_inl]
    | inr i =>
      cases β with
      | inl j => simp [hQ_inr, h1Q_inl, h1Q_inr]
      | inr j => simp [hQ_inr, h1Q_inr]
  let U_sq : Matrix (Fin N') (Fin N') ℝ := U.submatrix id eIdx.symm
  have hU_orth : U_sqᵀ * U_sq = 1 := by
    ext i j
    have h1 : (U_sqᵀ * U_sq) i j = inner ℝ (b (eIdx.symm i)) (b (eIdx.symm j)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, U_sq, Matrix.submatrix_apply, id_eq, U,
        Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [h1]
    have horth : Orthonormal ℝ b := by
      rw [orthonormal_iff_ite]
      intro α β
      cases α with
      | inl i₁ =>
        cases β with
        | inl i₂ =>
          rw [hb_inl, hb_inl]
          simpa using (orthonormal_iff_ite.1 bW.orthonormal) i₁ i₂
        | inr j₂ =>
          rw [hb_inl, hb_inr]
          have h0 : inner ℝ (bW i₁ : Eu N') (bO j₂ : Eu N') = 0 :=
            Submodule.inner_right_of_mem_orthogonal (bW i₁).2 (bO j₂).2
          simpa using h0
      | inr j₁ =>
        cases β with
        | inl i₂ =>
          rw [hb_inr, hb_inl, real_inner_comm]
          have h0 : inner ℝ (bW i₂ : Eu N') (bO j₁ : Eu N') = 0 :=
            Submodule.inner_right_of_mem_orthogonal (bW i₂).2 (bO j₁).2
          simpa using h0
        | inr j₂ =>
          rw [hb_inr, hb_inr]
          simpa using (orthonormal_iff_ite.1 bO.orthonormal) j₁ j₂
    rw [orthonormal_iff_ite.1 horth, Matrix.one_apply]
    simp [eIdx.symm.injective.eq_iff]
  have hdet_Usq : U_sq.det ^ 2 = 1 := by
    calc U_sq.det ^ 2 = U_sqᵀ.det * U_sq.det := by rw [sq, Matrix.det_transpose]
      _ = (U_sqᵀ * U_sq).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hU_orth, Matrix.det_one]
  have hdet_conj : ∀ (M : Matrix (Fin N') (Fin N') ℝ),
      M.det = (Uᵀ * M * U).det := fun M => by
    have hreidx : U_sqᵀ * M * U_sq = (Uᵀ * M * U).submatrix eIdx.symm eIdx.symm := by
      ext i j; simp [Matrix.mul_apply, U_sq]
    have h1 : (U_sqᵀ * M * U_sq).det = M.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      calc U_sq.det * M.det * U_sq.det = U_sq.det ^ 2 * M.det := by ring
        _ = M.det := by rw [hdet_Usq, one_mul]
    rw [← h1, hreidx, Matrix.det_submatrix_equiv_self]
  let GW : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => dotProduct (b (Sum.inl i)).ofLp (G.mulVec (b (Sum.inl j)).ofLp)
  let KW : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => dotProduct (b (Sum.inl i)).ofLp (K.mulVec (b (Sum.inl j)).ofLp)
  let GO : Matrix (Fin d') (Fin d') ℝ := Matrix.of fun i j => dotProduct (b (Sum.inr i)).ofLp (G.mulVec (b (Sum.inr j)).ofLp)
  have hdet_K : (Q * K * Q + (1 - Q) * G * (1 - Q)).det = KW.det * GO.det := by
    rw [hdet_conj, hblock K, Matrix.det_fromBlocks_zero₂₁]
  have hdet_G : (Q * G * Q + (1 - Q) * G * (1 - Q)).det = GW.det * GO.det := by
    rw [hdet_conj, hblock G, Matrix.det_fromBlocks_zero₂₁]
  have hpos_det_sub : ∀ {p : ℕ} (f : Fin p → Eu N'), LinearIndependent ℝ f →
      0 < (Matrix.of fun i j : Fin p => dotProduct (f i).ofLp (G.mulVec (f j).ofLp)).det := by
    intro p f hf
    let Mf : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => dotProduct (f i).ofLp (G.mulVec (f j).ofLp)
    have hMf_herm : Mf.IsHermitian := by
      rw [Matrix.IsHermitian]
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Mf, Matrix.of_apply]
      rw [dotProduct_comm, dotProduct_mulVec_left_fv, hG_symm]
    have hMf_pos : ∀ a : Fin p → ℝ, a ≠ 0 → 0 < dotProduct a (Mf.mulVec a) := by
      intro a ha
      let u : Eu N' := ∑ i : Fin p, a i • f i
      have hu_ne : u.ofLp ≠ 0 := by
        intro h0
        have hu0 : u = 0 := by ext r; exact congrFun h0 r
        have hlin := Fintype.linearIndependent_iff.1 hf a hu0
        exact ha (funext hlin)
      have hquad' : dotProduct a (Mf.mulVec a) = dotProduct u.ofLp (G.mulVec u.ofLp) := by
        have hu_of : u.ofLp = ∑ i : Fin p, a i • (f i).ofLp := by ext r; simp [u]
        rw [hu_of, Matrix.mulVec_sum, dotProduct_sum]
        simp_rw [Matrix.mulVec_smul, dotProduct_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul]
        have hLHS : dotProduct a (Mf.mulVec a) = ∑ i : Fin p, ∑ j : Fin p, a i * (Mf i j * a j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [hLHS, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Mf, Matrix.of_apply]; ring
      rw [hquad']
      exact hG_pos u.ofLp hu_ne
    rw [hMf_herm.det_eq_prod_eigenvalues]
    refine Finset.prod_pos fun i _ => ?_
    let ev := hMf_herm.eigenvectorBasis i
    have hev_ne : (ev : Fin p → ℝ) ≠ 0 := by
      intro h0
      have hnorm : ‖ev‖ = 1 := hMf_herm.eigenvectorBasis.orthonormal.1 i
      have hev0 : ev = 0 := by ext r; exact congrFun h0 r
      rw [hev0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hnorm : dotProduct (ev : Fin p → ℝ) ev = 1 := by
      have h1 : inner ℝ ev ev = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, hMf_herm.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa using h1
    have h1 := hMf_pos ev hev_ne
    rw [hMf_herm.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at h1
    exact h1
  have hGW_pos : 0 < GW.det := hpos_det_sub (fun i => b (Sum.inl i))
    (b.linearIndependent.comp Sum.inl Sum.inl_injective)
  have hGO_pos : 0 < GO.det := hpos_det_sub (fun j => b (Sum.inr j))
    (b.linearIndependent.comp Sum.inr Sum.inr_injective)
  refine ⟨by rw [hdet_G]; exact mul_pos hGW_pos hGO_pos, ?_⟩
  rw [hdet_K, hdet_G, mul_div_mul_right _ _ hGO_pos.ne']
  by_cases hd0 : d = 0
  · subst hd0; simp
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
  let vW : Fin d → W := fun i => ⟨v i, hv_mem i⟩
  have hvW_li : LinearIndependent ℝ vW := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.1 hv_li c
    have h1 := congrArg (Subtype.val : W → Eu N') hc
    simpa [vW] using h1
  let bV : Module.Basis (Fin d) ℝ W :=
    basisOfLinearIndependentOfCardEqFinrank hvW_li (by rw [Fintype.card_fin, hd])
  let βK : LinearMap.BilinForm ℝ W :=
    LinearMap.mk₂ ℝ (fun x y => dotProduct (x : Eu N').ofLp (K.mulVec (y : Eu N').ofLp))
      (fun x₁ x₂ y => by simp [add_dotProduct])
      (fun c x y => by simp [smul_dotProduct])
      (fun x y₁ y₂ => by simp [Matrix.mulVec_add, dotProduct_add])
      (fun c x y => by simp [Matrix.mulVec_smul, dotProduct_smul])
  let βG : LinearMap.BilinForm ℝ W :=
    LinearMap.mk₂ ℝ (fun x y => dotProduct (x : Eu N').ofLp (G.mulVec (y : Eu N').ofLp))
      (fun x₁ x₂ y => by simp [add_dotProduct])
      (fun c x y => by simp [smul_dotProduct])
      (fun x y₁ y₂ => by simp [Matrix.mulVec_add, dotProduct_add])
      (fun c x y => by simp [Matrix.mulVec_smul, dotProduct_smul])
  have hEq := gram_det_div_eq bV bW.toBasis βK βG
  have hL : (Matrix.of fun i j : Fin d => βK (bW.toBasis i) (bW.toBasis j)) = KW := by
    ext i j; simp [βK, KW, hb_inl]
  have hR : (Matrix.of fun i j : Fin d => βG (bW.toBasis i) (bW.toBasis j)) = GW := by
    ext i j; simp [βG, GW, hb_inl]
  have hLV : (Matrix.of fun i j : Fin d => βK (bV i) (bV j)) =
      Matrix.of (fun i j : Fin d => dotProduct (v i).ofLp (K.mulVec (v j).ofLp)) := by
    ext i j; simp only [Matrix.of_apply, βK, bV, LinearMap.mk₂_apply, coe_basisOfLinearIndependentOfCardEqFinrank, vW]
  have hRV : (Matrix.of fun i j : Fin d => βG (bV i) (bV j)) =
      Matrix.of (fun i j : Fin d => dotProduct (v i).ofLp (G.mulVec (v j).ofLp)) := by
    ext i j; simp only [Matrix.of_apply, βG, bV, LinearMap.mk₂_apply, coe_basisOfLinearIndependentOfCardEqFinrank, vW]
  rw [hL, hR, hLV, hRV] at hEq
  exact hEq

/-! ### Part 2: Ambient evaluation on tangent vectors & smooth matrix/determinant calculus -/

private theorem dρ_mfderiv_e (A : Ambient M) (x : M) (u : TangentSpace (𝓡 n) x) :
    A.dρ (A.e.1 x) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u) = u := by
  have hcomp : A.ρ ∘ A.e.1 = id := funext A.retract
  have hmd1 : MDifferentiableAt (𝓡 A.N) (𝓡 n) A.ρ (A.e.1 x) :=
    (A.smooth.contMDiffAt (A.isOpen.mem_nhds (A.subset_O (A.range_subset ⟨x, rfl⟩)))).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 x := A.e.2.1.mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 A.N) (I'' := 𝓡 n) x hmd1 hmd2
  rw [hcomp, mfderiv_id] at h1
  exact congrArg (fun L => L u) h1.symm

private theorem fderiv_q_mfderiv_e (A : Ambient M) (x : M) (u : TangentSpace (𝓡 n) x) :
    fderiv ℝ A.q (A.e.1 x) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u) = 0 := by
  have hxO : A.e.1 x ∈ A.O := A.subset_O (A.range_subset ⟨x, rfl⟩)
  have hcd_eρ : ContDiffOn ℝ ∞ (A.e.1 ∘ A.ρ) A.O :=
    (contMDiffOn_iff_contDiffOn (f := A.e.1 ∘ A.ρ)).1 (A.e.2.1.comp_contMDiffOn A.smooth)
  have hdiff_eρ : DifferentiableAt ℝ (A.e.1 ∘ A.ρ) (A.e.1 x) :=
    (hcd_eρ.contDiffAt (A.isOpen.mem_nhds hxO)).differentiableAt (by simp)
  have hfq : fderiv ℝ A.q (A.e.1 x) =
      ContinuousLinearMap.id ℝ (Eu A.N) - fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 x) := by
    have hq_eq : A.q = fun z => z - (A.e.1 ∘ A.ρ) z := rfl
    rw [hq_eq]
    exact (hasFDerivAt_id (A.e.1 x)).sub hdiff_eρ.hasFDerivAt |>.fderiv
  let du : Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u
  change fderiv ℝ A.q (A.e.1 x) du = 0
  rw [hfq, sub_apply, ContinuousLinearMap.id_apply]
  have hmd_eρ : mfderiv (𝓡 A.N) (𝓡 A.N) (A.e.1 ∘ A.ρ) (A.e.1 x) = fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 x) :=
    mfderiv_eu hdiff_eρ
  have hmd1 : MDifferentiableAt (𝓡 A.N) (𝓡 A.N) (A.e.1 ∘ A.ρ) (A.e.1 x) := hdiff_eρ.mdifferentiableAt
  have hmd2 : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 x := A.e.2.1.mdifferentiableAt (by simp)
  have hcomp_id : (A.e.1 ∘ A.ρ) ∘ A.e.1 = A.e.1 := funext fun y => by simp [A.retract]
  have h1 := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 A.N) (I'' := 𝓡 A.N) x hmd1 hmd2
  rw [hcomp_id, hmd_eρ] at h1
  have h2 := congrArg (fun L => L u) h1.symm
  change fderiv ℝ (A.e.1 ∘ A.ρ) (A.e.1 x) du = du at h2
  rw [h2, sub_self]

private theorem bil_metric_mfderiv_e (A : Ambient M) (g : SymTensor n M) (x : M)
    (u v : TangentSpace (𝓡 n) x) :
    BForm.bil (A.metric g (A.e.1 x)) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u)
      (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x v) = g.1 x u v := by
  let du : Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u
  let dv : Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x v
  change BForm.bil (A.metric g (A.e.1 x)) du dv = g.1 x u v
  rw [A.bil_metric_of_mem g (A.range_subset ⟨x, rfl⟩), A.retract x,
    dρ_mfderiv_e, dρ_mfderiv_e, fderiv_q_mfderiv_e, inner_zero_left, add_zero]

private theorem bil_tensor_mfderiv_e (A : Ambient M) (k : SymTensor n M) (x : M)
    (u v : TangentSpace (𝓡 n) x) :
    BForm.bil (A.tensor k (A.e.1 x)) (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u)
      (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x v) = k.1 x u v := by
  let du : Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u
  let dv : Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x v
  change BForm.bil (A.tensor k (A.e.1 x)) du dv = k.1 x u v
  rw [A.bil_tensor_of_mem k (A.range_subset ⟨x, rfl⟩), A.retract x,
    dρ_mfderiv_e, dρ_mfderiv_e]

private theorem stdMat_dotProduct {N' : ℕ} (B : BForm (Eu N')) (u v : Eu N') :
    dotProduct u.ofLp ((stdMat B).mulVec v.ofLp) = BForm.bil B u v := by
  have hu := eu_eq_sum_single u
  have hv := eu_eq_sum_single v
  conv_rhs => rw [hu, map_sum, sum_apply]
  have h1 : ∀ i : Fin N', BForm.bil B (u i • EuclideanSpace.single i (1 : ℝ)) v =
      u i * ∑ j : Fin N', (stdMat B) i j * v j := fun i => by
    rw [map_smul, smul_apply, smul_eq_mul]
    congr 1
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  simp_rw [h1]
  rfl

private theorem stdMat_metric_symm (A : Ambient M) (g : SymTensor n M) (z : Eu A.N) :
    (stdMat (A.metric g z))ᵀ = stdMat (A.metric g z) := by
  ext i j
  exact A.bil_metric_symm g z _ _

private theorem stdMat_metric_pos (A : Ambient M) {g : SymTensor n M} (hg : g ∈ Met n M)
    (z : Eu A.N) :
    ∀ u : Fin A.N → ℝ, u ≠ 0 → 0 < dotProduct u ((stdMat (A.metric g z)).mulVec u) := by
  obtain ⟨c, hc, hpos⟩ := A.exists_metric_pos hg
  intro u hu
  let v : Eu A.N := WithLp.toLp 2 u
  have hv_ne : v ≠ 0 := fun h0 => hu (funext fun i => congrArg (fun w : Eu A.N => w i) h0)
  have h1 : dotProduct u ((stdMat (A.metric g z)).mulVec u) = BForm.bil (A.metric g z) v v :=
    stdMat_dotProduct (A.metric g z) v v
  rw [h1]
  exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.2 hv_ne))) (hpos z v)

private theorem contDiff_stdMat {N' : ℕ} :
    ContDiff ℝ ∞ (stdMat (N := N')) := by
  let L : BForm (Eu N') →ₗ[ℝ] Matrix (Fin N') (Fin N') ℝ :=
    { toFun := stdMat
      map_add' := fun A B => by ext i j; simp [stdMat]
      map_smul' := fun c A => by ext i j; simp [stdMat] }
  exact L.toContinuousLinearMap.contDiff

private theorem contDiff_linMat {N' : ℕ} :
    ContDiff ℝ ∞ (linMat (N := N')) := by
  let L : (Eu N' →L[ℝ] Eu N') →ₗ[ℝ] Matrix (Fin N') (Fin N') ℝ :=
    { toFun := linMat
      map_add' := fun A B => by ext i j; simp [linMat]
      map_smul' := fun c A => by ext i j; simp [linMat] }
  exact L.toContinuousLinearMap.contDiff

private noncomputable def matToPiCLE {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ ≃L[ℝ] (ι → ι → ℝ) :=
  (LinearEquiv.ofBijective
    ({ toFun := fun M i j => M i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Matrix ι ι ℝ →ₗ[ℝ] (ι → ι → ℝ))
    ⟨fun _ _ h => by ext i j; exact congrFun (congrFun h i) j,
     fun f => ⟨Matrix.of f, rfl⟩⟩).toContinuousLinearEquiv

private theorem contDiff_matrix_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ContDiff ℝ ∞ (fun M : Matrix ι ι ℝ => M i j) := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff

private theorem contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : ℝ))
  | @insert a s ha ih =>
    have hEq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem contDiff_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ContDiff ℝ ∞ (Matrix.det : Matrix ι ι ℝ → ℝ) := by
  have hEq : (Matrix.det : Matrix ι ι ℝ → ℝ) =
      fun M => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, M (σ i) i := by
    funext M; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  refine ContDiff.sum fun σ _ => ContDiff.mul contDiff_const <|
    contDiff_finset_prod Finset.univ (fun i (M : Matrix ι ι ℝ) => M (σ i) i)
      fun i _ => contDiff_matrix_entry (σ i) i

private theorem contDiff_matrix_mul {N' : ℕ} :
    ContDiff ℝ ∞ (fun p : Matrix (Fin N') (Fin N') ℝ × Matrix (Fin N') (Fin N') ℝ => p.1 * p.2) := by
  have hpi : ContDiff ℝ ∞ (fun p : Matrix (Fin N') (Fin N') ℝ × Matrix (Fin N') (Fin N') ℝ =>
      matToPiCLE (p.1 * p.2)) := by
    rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
    change ContDiff ℝ ∞ fun p : Matrix (Fin N') (Fin N') ℝ × Matrix (Fin N') (Fin N') ℝ =>
      ∑ k : Fin N', p.1 i k * p.2 k j
    exact ContDiff.sum fun k _ => ContDiff.mul
      ((contDiff_matrix_entry i k).comp contDiff_fst)
      ((contDiff_matrix_entry k j).comp contDiff_snd)
  have hEq : (fun p : Matrix (Fin N') (Fin N') ℝ × Matrix (Fin N') (Fin N') ℝ => p.1 * p.2) =
      fun p => matToPiCLE.symm (matToPiCLE (p.1 * p.2)) :=
    funext fun p => (matToPiCLE.symm_apply_apply (p.1 * p.2)).symm
  rw [hEq]
  exact matToPiCLE.symm.toContinuousLinearMap.contDiff.comp hpi

private theorem contDiff_matrix_transpose {N' : ℕ} :
    ContDiff ℝ ∞ (Matrix.transpose : Matrix (Fin N') (Fin N') ℝ → Matrix (Fin N') (Fin N') ℝ) := by
  let L : Matrix (Fin N') (Fin N') ℝ →ₗ[ℝ] Matrix (Fin N') (Fin N') ℝ :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
  exact L.toContinuousLinearMap.contDiff

/-- Elementary uniform order-2 Taylor remainder via FTC twice on `[t₀ - δ, t₀ + δ] × K`. -/
private theorem exists_uniform_taylor2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} {U : Set (ℝ × E)} (hU : IsOpen U) {K : Set E} (hK : IsCompact K)
    {t₀ : ℝ} (hsub : ({t₀} : Set ℝ) ×ˢ K ⊆ U) (hF : ContDiffOn ℝ ∞ F U) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ Icc (t₀ - δ) (t₀ + δ) ×ˢ K ⊆ U ∧
      ContinuousOn (fun x => deriv (fun s => F (s, x)) t₀) K ∧
      ∀ x ∈ K, ∀ t : ℝ, |t - t₀| ≤ δ →
        |F (t, x) - F (t₀, x) - (t - t₀) * deriv (fun s => F (s, x)) t₀| ≤ C * (t - t₀) ^ 2 := by
  classical
  -- Tube lemma: find `δ > 0` with `Icc (t₀ - δ) (t₀ + δ) ×ˢ K ⊆ U`.
  have htube : ∃ δ > 0, Icc (t₀ - δ) (t₀ + δ) ×ˢ K ⊆ U := by
    have hcov : ∀ x ∈ K, ∃ r > 0, Metric.ball t₀ r ×ˢ Metric.ball x r ⊆ U := fun x hx => by
      have hmem : (t₀, x) ∈ U := hsub ⟨mem_singleton t₀, hx⟩
      obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.1 hU (t₀, x) hmem
      refine ⟨r, hr, fun p hp => hbr ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hp.1 hp.2
    choose r hr hbr using hcov
    obtain ⟨t, ht_sub, ht_cov⟩ := hK.elim_nhds_subcover
      (fun x => if hx : x ∈ K then Metric.ball x (r x hx) else univ)
      (fun x hx => by simp only [hx, ↓reduceDIte]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr x hx)))
    rcases t.eq_empty_or_nonempty with rfl | hne
    · refine ⟨1, one_pos, fun p hp => ?_⟩
      have h1 := ht_cov hp.2
      rw [mem_iUnion₂] at h1
      rcases h1 with ⟨_, hmem, _⟩
      exact (Finset.notMem_empty _ hmem).elim
    · let rmin := t.inf' hne fun x => if hx : x ∈ K then r x hx else 1
      have hrmin : 0 < rmin := by
        rw [Finset.lt_inf'_iff]; intro x hx
        simp only [ht_sub x hx, ↓reduceDIte]; exact hr x (ht_sub x hx)
      refine ⟨rmin / 2, half_pos hrmin, fun p hp => ?_⟩
      have hcov_p := ht_cov hp.2
      simp only [mem_iUnion, exists_prop] at hcov_p
      obtain ⟨x, hxt, hpx⟩ := hcov_p
      have hxK : x ∈ K := ht_sub x hxt
      simp only [hxK, ↓reduceDIte] at hpx
      have hρle : rmin ≤ r x hxK := by
        have h1 := Finset.inf'_le (f := fun y => if hy : y ∈ K then r y hy else 1) hxt
        simpa only [hxK, ↓reduceDIte] using h1
      have hp1 : p.1 ∈ Metric.ball t₀ (r x hxK) := by
        rw [Metric.mem_ball, Real.dist_eq]
        have habs : |p.1 - t₀| ≤ rmin / 2 := abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
        linarith [hρle]
      exact hbr x hxK ⟨hp1, hpx⟩
  obtain ⟨δ, hδ, hIcc⟩ := htube
  -- Define `F₁(s, x) = ∂_s F(s, x)` and `F₂(s, x) = ∂_s² F(s, x)` via `fderiv ℝ`.
  let e₁ : ℝ × E := (1, 0)
  let F₁ : ℝ × E → ℝ := fun p => fderiv ℝ F p e₁
  let F₂ : ℝ × E → ℝ := fun p => fderiv ℝ F₁ p e₁
  have hF₁_cd : ContDiffOn ℝ ∞ F₁ U := by
    have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ F U) U := hF.fderivWithin hU.uniqueDiffOn (by simp)
    have hfd' : ContDiffOn ℝ ∞ (fderiv ℝ F) U :=
      hfd.congr fun p hp => (fderivWithin_of_isOpen hU hp).symm
    exact (ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.comp_contDiffOn hfd'
  have hF₂_cd : ContDiffOn ℝ ∞ F₂ U := by
    have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ F₁ U) U := hF₁_cd.fderivWithin hU.uniqueDiffOn (by simp)
    have hfd' : ContDiffOn ℝ ∞ (fderiv ℝ F₁) U :=
      hfd.congr fun p hp => (fderivWithin_of_isOpen hU hp).symm
    exact (ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.comp_contDiffOn hfd'
  have hderiv1 : ∀ (s : ℝ) (x : E), (s, x) ∈ U → HasDerivAt (fun t => F (t, x)) (F₁ (s, x)) s := fun s x hp => by
    have hdiff : DifferentiableAt ℝ F (s, x) := (hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t => (t, x)) e₁ s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt s hline
  have hderiv2 : ∀ (s : ℝ) (x : E), (s, x) ∈ U → HasDerivAt (fun t => F₁ (t, x)) (F₂ (s, x)) s := fun s x hp => by
    have hdiff : DifferentiableAt ℝ F₁ (s, x) := (hF₁_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t => (t, x)) e₁ s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt s hline
  have hF₁_eq : ∀ x ∈ K, deriv (fun s => F (s, x)) t₀ = F₁ (t₀, x) := fun x hx =>
    (hderiv1 t₀ x (hsub ⟨mem_singleton t₀, hx⟩)).deriv
  have hcont1 : ContinuousOn (fun x => deriv (fun s => F (s, x)) t₀) K := by
    have h1 : ContinuousOn (fun x => F₁ (t₀, x)) K :=
      hF₁_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx => hsub ⟨mem_singleton t₀, hx⟩
    exact h1.congr hF₁_eq
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hF₂_cd.continuousOn.mono hIcc)
  refine ⟨δ, hδ, max M₂ 0, le_max_right _ _, hIcc, hcont1, fun x hx t ht => ?_⟩
  have hM : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ), ‖F₂ (s, x)‖ ≤ max M₂ 0 := fun s hs =>
    (hM₂ (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)
  have huIcc_sub : ∀ s, |s - t₀| ≤ δ → uIcc t₀ s ⊆ Icc (t₀ - δ) (t₀ + δ) := fun s hs u hu => by
    have hs1 : t₀ - δ ≤ s ∧ s ≤ t₀ + δ := by
      have h1 := abs_le.1 hs; exact ⟨by linarith, by linarith⟩
    have hu1 := Set.mem_uIcc.1 hu
    rcases hu1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hF₁_bd : ∀ s ∈ uIcc t₀ t, ‖F₁ (s, x) - F₁ (t₀, x)‖ ≤ max M₂ 0 * |s - t₀| := fun s hs => by
    have hs_Icc : s ∈ Icc (t₀ - δ) (t₀ + δ) := huIcc_sub t ht hs
    have hs_abs : |s - t₀| ≤ δ := abs_le.2 ⟨by linarith [hs_Icc.1], by linarith [hs_Icc.2]⟩
    have hcont2 : ContinuousOn (fun u => F₂ (u, x)) (uIcc t₀ s) :=
      (hF₂_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu => hIcc ⟨huIcc_sub s hs_abs hu, hx⟩)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hderiv2 u x (hIcc ⟨huIcc_sub s hs_abs hu, hx⟩))
      (hcont2.intervalIntegrable)
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
      hM u (huIcc_sub s hs_abs (uIoc_subset_uIcc hu))
  have hcont1_s : ContinuousOn (fun s => F₁ (s, x) - F₁ (t₀, x)) (uIcc t₀ t) :=
    (hF₁_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => hIcc ⟨huIcc_sub t ht hs, hx⟩).sub continuousOn_const
  have hftc1 : ∫ s in t₀..t, (F₁ (s, x) - F₁ (t₀, x)) =
      F (t, x) - F (t₀, x) - (t - t₀) * F₁ (t₀, x) := by
    have hint1 : IntervalIntegrable (fun s => F₁ (s, x)) volume t₀ t :=
      (hF₁_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => hIcc ⟨huIcc_sub t ht hs, hx⟩).intervalIntegrable
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hderiv1 s x (hIcc ⟨huIcc_sub t ht hs, hx⟩)) hint1
    rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const, h1,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [hF₁_eq x hx, ← Real.norm_eq_abs, ← hftc1]
  have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (C := max M₂ 0 * |t - t₀|)
    fun s hs => (hF₁_bd s (uIoc_subset_uIcc hs)).trans <|
      mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)) (le_max_right _ _)
  calc ‖∫ s in t₀..t, (F₁ (s, x) - F₁ (t₀, x))‖
      ≤ max M₂ 0 * |t - t₀| * |t - t₀| := hbd_int
    _ = max M₂ 0 * (t - t₀) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Elementary uniform order-3 Taylor remainder via FTC thrice on `[t₀ - δ, t₀ + δ] × K`,
also exposing the continuous first and second `t`-derivatives on `Icc (t₀ - δ) (t₀ + δ) × K`. -/
private theorem exists_uniform_taylor3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} {U : Set (ℝ × E)} (hU : IsOpen U) {K : Set E} (hK : IsCompact K)
    {t₀ : ℝ} (hsub : ({t₀} : Set ℝ) ×ˢ K ⊆ U) (hF : ContDiffOn ℝ ∞ F U) :
    ∃ (δ : ℝ) (F₁ F₂ : ℝ × E → ℝ) (M₁ M₂ M₃ : ℝ),
      0 < δ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      Icc (t₀ - δ) (t₀ + δ) ×ˢ K ⊆ U ∧
      ContinuousOn F₁ (Icc (t₀ - δ) (t₀ + δ) ×ˢ K) ∧
      ContinuousOn F₂ (Icc (t₀ - δ) (t₀ + δ) ×ˢ K) ∧
      (∀ x ∈ K, ∀ s ∈ Icc (t₀ - δ) (t₀ + δ),
        HasDerivAt (fun t => F (t, x)) (F₁ (s, x)) s ∧
        HasDerivAt (fun t => F₁ (t, x)) (F₂ (s, x)) s ∧
        ‖F₁ (s, x)‖ ≤ M₁ ∧ ‖F₂ (s, x)‖ ≤ M₂) ∧
      (∀ x ∈ K, ∀ t : ℝ, |t - t₀| ≤ δ →
        |F (t, x) - F (t₀, x) - (t - t₀) * F₁ (t₀, x) - ((t - t₀) ^ 2 / 2) * F₂ (t₀, x)| ≤
          M₃ * |t - t₀| ^ 3) := by
  obtain ⟨δ, hδ, _, _, hIcc, _, _⟩ := exists_uniform_taylor2 hU hK hsub hF
  let e₁ : ℝ × E := (1, 0)
  let F₁ : ℝ × E → ℝ := fun p => fderiv ℝ F p e₁
  let F₂ : ℝ × E → ℝ := fun p => fderiv ℝ F₁ p e₁
  let F₃ : ℝ × E → ℝ := fun p => fderiv ℝ F₂ p e₁
  have hF₁_cd : ContDiffOn ℝ ∞ F₁ U := by
    have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ F U) U := hF.fderivWithin hU.uniqueDiffOn (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.comp_contDiffOn
      (hfd.congr fun p hp => (fderivWithin_of_isOpen hU hp).symm)
  have hF₂_cd : ContDiffOn ℝ ∞ F₂ U := by
    have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ F₁ U) U := hF₁_cd.fderivWithin hU.uniqueDiffOn (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.comp_contDiffOn
      (hfd.congr fun p hp => (fderivWithin_of_isOpen hU hp).symm)
  have hF₃_cd : ContDiffOn ℝ ∞ F₃ U := by
    have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ F₂ U) U := hF₂_cd.fderivWithin hU.uniqueDiffOn (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ e₁).contDiff.comp_contDiffOn
      (hfd.congr fun p hp => (fderivWithin_of_isOpen hU hp).symm)
  have hderiv1 : ∀ (s : ℝ) (x : E), (s, x) ∈ U → HasDerivAt (fun t => F (t, x)) (F₁ (s, x)) s := fun s x hp => by
    simpa [Function.comp_def] using
      ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have hderiv2 : ∀ (s : ℝ) (x : E), (s, x) ∈ U → HasDerivAt (fun t => F₁ (t, x)) (F₂ (s, x)) s := fun s x hp => by
    simpa [Function.comp_def] using
      ((hF₁_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have hderiv3 : ∀ (s : ℝ) (x : E), (s, x) ∈ U → HasDerivAt (fun t => F₂ (t, x)) (F₃ (s, x)) s := fun s x hp => by
    simpa [Function.comp_def] using
      ((hF₂_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn (hF₁_cd.continuousOn.mono hIcc)
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn (hF₂_cd.continuousOn.mono hIcc)
  obtain ⟨M₃, hM₃⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn (hF₃_cd.continuousOn.mono hIcc)
  refine ⟨δ, F₁, F₂, max M₁ 0, max M₂ 0, max M₃ 0, hδ, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, hIcc, hF₁_cd.continuousOn.mono hIcc, hF₂_cd.continuousOn.mono hIcc,
    fun x hx s hs => ⟨hderiv1 s x (hIcc ⟨hs, hx⟩), hderiv2 s x (hIcc ⟨hs, hx⟩),
      (hM₁ (s, x) ⟨hs, hx⟩).trans (le_max_left _ _), (hM₂ (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)⟩,
    fun x hx t ht => ?_⟩
  have huIcc_sub : ∀ s, |s - t₀| ≤ δ → uIcc t₀ s ⊆ Icc (t₀ - δ) (t₀ + δ) := fun s hs u hu => by
    have hs1 : t₀ - δ ≤ s ∧ s ≤ t₀ + δ := by
      have h1 := abs_le.1 hs; exact ⟨by linarith, by linarith⟩
    rcases Set.mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hF₂_bd : ∀ u ∈ uIcc t₀ t, ‖F₂ (u, x) - F₂ (t₀, x)‖ ≤ max M₃ 0 * |u - t₀| := fun u hu => by
    have hu_Icc : u ∈ Icc (t₀ - δ) (t₀ + δ) := huIcc_sub t ht hu
    have hu_abs : |u - t₀| ≤ δ := abs_le.2 ⟨by linarith [hu_Icc.1], by linarith [hu_Icc.2]⟩
    have hcont3 : ContinuousOn (fun v => F₃ (v, x)) (uIcc t₀ u) :=
      hF₃_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun v hv => hIcc ⟨huIcc_sub u hu_abs hv, hx⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v hv => hderiv3 v x (hIcc ⟨huIcc_sub u hu_abs hv, hx⟩)) hcont3.intervalIntegrable
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun v hv =>
      (hM₃ (v, x) ⟨huIcc_sub u hu_abs (uIoc_subset_uIcc hv), hx⟩).trans (le_max_left _ _)
  have hF₁_bd : ∀ s ∈ uIcc t₀ t,
      ‖F₁ (s, x) - F₁ (t₀, x) - (s - t₀) * F₂ (t₀, x)‖ ≤ max M₃ 0 * |s - t₀| ^ 2 := fun s hs => by
    have hs_Icc : s ∈ Icc (t₀ - δ) (t₀ + δ) := huIcc_sub t ht hs
    have hs_abs : |s - t₀| ≤ δ := abs_le.2 ⟨by linarith [hs_Icc.1], by linarith [hs_Icc.2]⟩
    have hcont2 : ContinuousOn (fun u => F₂ (u, x)) (uIcc t₀ s) :=
      hF₂_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu => hIcc ⟨huIcc_sub s hs_abs hu, hx⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hderiv2 u x (hIcc ⟨huIcc_sub s hs_abs hu, hx⟩)) hcont2.intervalIntegrable
    have hsub_int : ∫ u in t₀..s, (F₂ (u, x) - F₂ (t₀, x)) =
        F₁ (s, x) - F₁ (t₀, x) - (s - t₀) * F₂ (t₀, x) := by
      rw [intervalIntegral.integral_sub hcont2.intervalIntegrable intervalIntegrable_const,
        hftc, intervalIntegral.integral_const, smul_eq_mul]
    rw [← hsub_int]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := max M₃ 0 * |s - t₀|)
      fun u hu => (hF₂_bd u (Set.uIcc_subset_uIcc_left hs (uIoc_subset_uIcc hu))).trans <|
        mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hu)) (le_max_right _ _)
    calc ‖∫ u in t₀..s, (F₂ (u, x) - F₂ (t₀, x))‖
        ≤ max M₃ 0 * |s - t₀| * |s - t₀| := h1
      _ = max M₃ 0 * |s - t₀| ^ 2 := by ring
  have hcont1 : ContinuousOn (fun s => F₁ (s, x)) (uIcc t₀ t) :=
    hF₁_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => hIcc ⟨huIcc_sub t ht hs, hx⟩
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hderiv1 s x (hIcc ⟨huIcc_sub t ht hs, hx⟩)) hcont1.intervalIntegrable
  have hlin_int : ∫ s in t₀..t, (s - t₀) * F₂ (t₀, x) = ((t - t₀) ^ 2 / 2) * F₂ (t₀, x) := by
    have hd : ∀ s ∈ uIcc t₀ t, HasDerivAt (fun u => ((u - t₀) ^ 2 / 2) * F₂ (t₀, x))
        ((s - t₀) * F₂ (t₀, x)) s := fun s _ => by
      have h1 := ((((hasDerivAt_id s).sub_const t₀).pow 2).div_const 2).mul_const (F₂ (t₀, x))
      exact h1.congr_deriv (by simp only [id_eq]; ring)
    have hc : ContinuousOn (fun s => (s - t₀) * F₂ (t₀, x)) (uIcc t₀ t) :=
      ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    ring
  have htot : ∫ s in t₀..t, (F₁ (s, x) - F₁ (t₀, x) - (s - t₀) * F₂ (t₀, x)) =
      F (t, x) - F (t₀, x) - (t - t₀) * F₁ (t₀, x) - ((t - t₀) ^ 2 / 2) * F₂ (t₀, x) := by
    have hint1 : IntervalIntegrable (fun s => F₁ (s, x)) volume t₀ t := hcont1.intervalIntegrable
    have hint_lin : IntervalIntegrable (fun s => (s - t₀) * F₂ (t₀, x)) volume t₀ t :=
      ((continuousOn_id.sub continuousOn_const).mul continuousOn_const).intervalIntegrable
    rw [intervalIntegral.integral_sub (hint1.sub intervalIntegrable_const) hint_lin,
      intervalIntegral.integral_sub hint1 intervalIntegrable_const,
      hftc1, intervalIntegral.integral_const, smul_eq_mul, hlin_int]
  rw [← Real.norm_eq_abs, ← htot]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := max M₃ 0 * |t - t₀| ^ 2)
    fun s hs => (hF₁_bd s (uIoc_subset_uIcc hs)).trans <|
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)) 2)
        (le_max_right _ _)
  calc ‖∫ s in t₀..t, (F₁ (s, x) - F₁ (t₀, x) - (s - t₀) * F₂ (t₀, x))‖
      ≤ max M₃ 0 * |t - t₀| ^ 2 * |t - t₀| := h1
    _ = max M₃ 0 * |t - t₀| ^ 3 := by ring

/-! ### Part 3: Equation `(3)` (`first_variation_eq_3`) -/

/-- Derivative of `t ↦ (M t).det` for any differentiable matrix path `M : ℝ → Matrix ι ι ℝ`. -/
private theorem hasDerivAt_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {K : Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (K i j) t₀) (hdet : (M t₀).det ≠ 0) :
    HasDerivAt (fun t => (M t).det) ((M t₀).det * ((M t₀)⁻¹ * K).trace) t₀ := by
  have hcd : ContDiff ℝ ∞ (Matrix.det : Matrix ι ι ℝ → ℝ) := contDiff_matrix_det
  have hf : HasFDerivAt (Matrix.det : Matrix ι ι ℝ → ℝ) (fderiv ℝ Matrix.det (M t₀)) (M t₀) :=
    (hcd.differentiable (by simp) (M t₀)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => M t₀ + s • K) K 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const K).const_add (M t₀)
    have h2 : HasDerivAt (fun s : ℝ => M t₀ + s • K) ((1 : ℝ) • K) 0 := h1
    exact h2.congr_deriv (one_smul ℝ K)
  have hf0 : HasFDerivAt (Matrix.det : Matrix ι ι ℝ → ℝ) (fderiv ℝ Matrix.det (M t₀)) (M t₀ + (0 : ℝ) • K) := by
    simpa only [zero_smul, add_zero] using hf
  have hcomp_line := hf0.comp_hasDerivAt 0 hline
  have hval : fderiv ℝ Matrix.det (M t₀) K = (M t₀).det * ((M t₀)⁻¹ * K).trace :=
    hcomp_line.unique (hasDerivAt_det_line hdet K)
  have hM_pi : HasDerivAt (fun t => matToPiCLE (M t)) (matToPiCLE K) t₀ :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hM i j
  have hM' : HasDerivAt M K t₀ := by
    have h2 := matToPiCLE.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hM_pi
    have hEq1 : (fun t => matToPiCLE.symm (matToPiCLE (M t))) = M :=
      funext fun t => matToPiCLE.symm_apply_apply (M t)
    have hEq2 : matToPiCLE.symm (matToPiCLE K) = K := matToPiCLE.symm_apply_apply K
    change HasDerivAt (fun t => matToPiCLE.symm (matToPiCLE (M t))) (matToPiCLE.symm (matToPiCLE K)) t₀ at h2
    rwa [hEq1, hEq2] at h2
  exact (hf.comp_hasDerivAt t₀ hM').congr_deriv hval

private theorem finrank_ambient_image (A : Ambient M) (P : Plane n M) :
    Module.finrank ℝ (A.e.image P) = Module.finrank ℝ P.dir := by
  let L : P.dir →ₗ[ℝ] Eu A.N := (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt).toLinearMap.comp P.dir.subtype
  have hL_inj : Function.Injective L := (A.e.2.2.2 P.pt).comp Subtype.val_injective
  have hrange : LinearMap.range L = A.e.image P := by
    ext v; constructor
    · rintro ⟨⟨w, hw⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hL_inj]

set_option maxHeartbeats 600000 in
/-- **Equation `(3)`:** Uniform first variation of cycle mass along any smooth path of
metrics `HasPathDeriv γ γ'` with `γ t₀ ∈ Met n M`: there exist `δ > 0` and `C ≥ 0` (independent
of the cycle `T`) such that for all `|t - t₀| ≤ δ` and all `T : Mod2Cycle m M`,
`|\mathbf M_{γ(t)}(T) - \mathbf M_{γ(t₀)}(T) - (t - t₀) D_{γ'(t₀)}(|T|_{γ(t₀)})| ≤ C (t - t₀)² \mathbf M_{γ(t₀)}(T)`. -/
theorem first_variation_eq_3 {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ')
    {t₀ : ℝ} (h0 : γ t₀ ∈ Met n M) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ hmet : ∀ t, |t - t₀| ≤ δ → γ t ∈ Met n M,
      ∀ (t : ℝ) (ht : |t - t₀| ≤ δ) (T : Mod2Cycle m M),
        |(T.mass (γ t) (hmet t ht)).toReal - (T.mass (γ t₀) h0).toReal -
          (t - t₀) * massDerivative (γ t₀) (γ' t₀) (T.varifold (γ t₀) h0)| ≤
          C * (t - t₀) ^ 2 * (T.mass (γ t₀) h0).toReal := by
  let A := canonicalAmbient M
  -- Compact image of `Plane n M` inside `Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ`:
  let emb : Plane n M → Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ :=
    fun P => (A.e.1 P.pt, linMat (A.e.image P).starProjection)
  have hemb_cont : Continuous emb :=
    (continuous_fst.comp (continuous_planeEmbed A)).prodMk
      (contDiff_linMat.continuous.comp (continuous_snd.comp (continuous_planeEmbed A)))
  let K : Set (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) := range emb
  have hK : IsCompact K := isCompact_range hemb_cont
  -- Smooth ambient numerator/denominator/ratio functions on `ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)`:
  let G₀ : Eu A.N → Matrix (Fin A.N) (Fin A.N) ℝ := fun z => stdMat (A.metric (γ t₀) z)
  let G_t : ℝ × Eu A.N → Matrix (Fin A.N) (Fin A.N) ℝ := fun p => stdMat (A.tensor (γ p.1) p.2)
  let num : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) → ℝ := fun p =>
    (p.2.2 * G_t (p.1, p.2.1) * p.2.2 + (1 - p.2.2) * G₀ p.2.1 * (1 - p.2.2)).det
  let den : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) → ℝ := fun p =>
    (p.2.2 * G₀ p.2.1 * p.2.2 + (1 - p.2.2) * G₀ p.2.1 * (1 - p.2.2)).det
  have hG₀_cd : ContDiff ℝ ∞ G₀ :=
    contDiff_stdMat.comp ((A.contDiff_tensor hγ.smooth).comp
      (contDiff_const.prodMk contDiff_id) |>.add A.contDiff_normal)
  have hGt_cd : ContDiff ℝ ∞ G_t :=
    contDiff_stdMat.comp (A.contDiff_tensor hγ.smooth)
  have hnum_cd : ContDiff ℝ ∞ num := by
    have hQ : ContDiff ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => p.2.2) :=
      contDiff_snd.comp contDiff_snd
    have h1Q : ContDiff ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => 1 - p.2.2) :=
      contDiff_const.sub hQ
    have hG : ContDiff ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => G_t (p.1, p.2.1)) :=
      hGt_cd.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    have hG0 : ContDiff ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => G₀ p.2.1) :=
      hG₀_cd.comp (contDiff_fst.comp contDiff_snd)
    have h1 := contDiff_matrix_mul.comp ((contDiff_matrix_mul.comp (hQ.prodMk hG)).prodMk hQ)
    have h2 := contDiff_matrix_mul.comp ((contDiff_matrix_mul.comp (h1Q.prodMk hG0)).prodMk h1Q)
    exact contDiff_matrix_det.comp (h1.add h2)
  have hden_cd : ContDiff ℝ ∞ den := by
    have hQ : ContDiff ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => p.2.2) :=
      contDiff_snd.comp contDiff_snd
    have h1Q : ContDiff ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => 1 - p.2.2) :=
      contDiff_const.sub hQ
    have hG0 : ContDiff ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => G₀ p.2.1) :=
      hG₀_cd.comp (contDiff_fst.comp contDiff_snd)
    have h1 := contDiff_matrix_mul.comp ((contDiff_matrix_mul.comp (hQ.prodMk hG0)).prodMk hQ)
    have h2 := contDiff_matrix_mul.comp ((contDiff_matrix_mul.comp (h1Q.prodMk hG0)).prodMk h1Q)
    exact contDiff_matrix_det.comp (h1.add h2)
  let U : Set (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) := {p | 0 < num p ∧ 0 < den p}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hnum_cd.continuous).inter (isOpen_lt continuous_const hden_cd.continuous)
  let F : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) → ℝ := fun p => √(num p / den p)
  have hF_cd : ContDiffOn ℝ ∞ F U := by
    have hdiv : ContDiffOn ℝ ∞ (fun p => num p / den p) U :=
      hnum_cd.contDiffOn.div hden_cd.contDiffOn fun p (hp : 0 < num p ∧ 0 < den p) => hp.2.ne'
    exact ContDiffOn.sqrt hdiv fun p (hp : 0 < num p ∧ 0 < den p) => (div_pos hp.1 hp.2).ne'
  -- Block-ratio identity on every plane `P : Plane n M`:
  have hratio : ∀ (t : ℝ) (P : Plane n M),
      0 < den (t, emb P) ∧
      num (t, emb P) / den (t, emb P) =
        (gram (γ t) P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)).det /
        (gram (γ t₀) P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)).det := by
    intro t P
    let W := A.e.image P
    let d := Module.finrank ℝ P.dir
    let bP := Module.finBasis ℝ P.dir
    let v : Fin d → Eu A.N := fun i => mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt (bP i)
    have hv_mem : ∀ i, v i ∈ W := fun i => ⟨bP i, (bP i).2, rfl⟩
    have hv_li : LinearIndependent ℝ v := by
      have h1 : LinearIndependent ℝ (fun i => (bP i : TangentSpace (𝓡 n) P.pt)) :=
        bP.linearIndependent.map' P.dir.subtype P.dir.ker_subtype
      exact h1.map' (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt).toLinearMap
        (LinearMap.ker_eq_bot.2 (A.e.2.2.2 P.pt))
    have hd : Module.finrank ℝ W = d := finrank_ambient_image A P
    have hblk := det_block_proj_ratio W (G₀ (A.e.1 P.pt)) (G_t (t, A.e.1 P.pt))
      (stdMat_metric_symm A (γ t₀) (A.e.1 P.pt)) (stdMat_metric_pos A h0 (A.e.1 P.pt))
      v hv_mem hv_li hd
    have hK_eq : (Matrix.of fun i j : Fin d => dotProduct (v i).ofLp ((G_t (t, A.e.1 P.pt)).mulVec (v j).ofLp)) =
        gram (γ t) P.pt fun i => (bP i : TangentSpace (𝓡 n) P.pt) := by
      ext i j
      simp only [Matrix.of_apply, gram, G_t]
      rw [stdMat_dotProduct (A.tensor (γ t) (A.e.1 P.pt)) (v i) (v j)]
      exact bil_tensor_mfderiv_e A (γ t) P.pt (bP i) (bP j)
    have hG_eq : (Matrix.of fun i j : Fin d => dotProduct (v i).ofLp ((G₀ (A.e.1 P.pt)).mulVec (v j).ofLp)) =
        gram (γ t₀) P.pt fun i => (bP i : TangentSpace (𝓡 n) P.pt) := by
      ext i j
      simp only [Matrix.of_apply, gram, G₀]
      rw [stdMat_dotProduct (A.metric (γ t₀) (A.e.1 P.pt)) (v i) (v j)]
      exact bil_metric_mfderiv_e A (γ t₀) P.pt (bP i) (bP j)
    rw [hK_eq, hG_eq] at hblk
    exact hblk
  have hsub : ({t₀} : Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨t, x⟩ ⟨ht, ⟨P, rfl⟩⟩
    have ht' : t = t₀ := mem_singleton_iff.1 ht
    rw [ht']
    have h1 := hratio t₀ P
    have hden_pos : 0 < den (t₀, emb P) := h1.1
    have hgram_pos : 0 < (gram (γ t₀) P.pt fun i =>
        (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)).det :=
      det_gram_pos h0 P.pt
        ((Module.finBasis ℝ P.dir).linearIndependent.map' P.dir.subtype P.dir.ker_subtype)
    have hnum_eq : num (t₀, emb P) = den (t₀, emb P) := by
      have hdiv1 : num (t₀, emb P) / den (t₀, emb P) = 1 := by
        rw [h1.2, div_self hgram_pos.ne']
      exact (div_eq_one_iff_eq hden_pos.ne').1 hdiv1
    exact ⟨hnum_eq.symm ▸ hden_pos, hden_pos⟩
  obtain ⟨δ₁, hδ₁, C, hC0, hIcc, _, hTaylor⟩ := exists_uniform_taylor2 hU_open hK hsub hF_cd
  obtain ⟨δ₂, hδ₂, _, _, hmet₂, _⟩ := exists_comparison_path hγ h0
  let δ := min δ₁ (δ₂ / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hδ₂)
  have hmet : ∀ t, |t - t₀| ≤ δ → γ t ∈ Met n M := fun t ht =>
    hmet₂ t ((ht.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂))
  -- Identify `F (t₀, emb P) = 1` and `deriv (fun s => F (s, emb P)) t₀ = planeTrace (γ t₀) (γ' t₀) P / 2`:
  have hF0 : ∀ P : Plane n M, F (t₀, emb P) = 1 := fun P => by
    have hgram_pos : 0 < (gram (γ t₀) P.pt fun i =>
        (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)).det :=
      det_gram_pos h0 P.pt
        ((Module.finBasis ℝ P.dir).linearIndependent.map' P.dir.subtype P.dir.ker_subtype)
    simp only [F, (hratio t₀ P).2, div_self hgram_pos.ne', Real.sqrt_one]
  have hF'_eq : ∀ P : Plane n M,
      deriv (fun s => F (s, emb P)) t₀ = planeTrace (γ t₀) (γ' t₀) P / 2 := fun P => by
    let bP := Module.finBasis ℝ P.dir
    let Mpath : ℝ → Matrix (Fin (Module.finrank ℝ P.dir)) (Fin (Module.finrank ℝ P.dir)) ℝ :=
      fun s => gram (γ s) P.pt fun i => (bP i : TangentSpace (𝓡 n) P.pt)
    let Kmat : Matrix (Fin (Module.finrank ℝ P.dir)) (Fin (Module.finrank ℝ P.dir)) ℝ :=
      gram (γ' t₀) P.pt fun i => (bP i : TangentSpace (𝓡 n) P.pt)
    have hMpath : ∀ i j, HasDerivAt (fun s => Mpath s i j) (Kmat i j) t₀ := fun i j =>
      hγ.hasDerivAt t₀ P.pt (bP i : TangentSpace (𝓡 n) P.pt) (bP j : TangentSpace (𝓡 n) P.pt)
    have hdet0_pos : 0 < (Mpath t₀).det :=
      det_gram_pos h0 P.pt (bP.linearIndependent.map' P.dir.subtype P.dir.ker_subtype)
    have hd_det := hasDerivAt_matrix_det hMpath hdet0_pos.ne'
    have hd_div := hd_det.div_const (Mpath t₀).det
    have hval1 : (Mpath t₀).det / (Mpath t₀).det = 1 := div_self hdet0_pos.ne'
    have hd_sqrt : HasDerivAt (fun s => √((Mpath s).det / (Mpath t₀).det))
        (planeTrace (γ t₀) (γ' t₀) P / 2) t₀ := by
      have h1 := hd_div.sqrt (by rw [hval1]; exact one_ne_zero)
      refine h1.congr_deriv ?_
      rw [mul_div_cancel_left₀ _ hdet0_pos.ne', hval1, Real.sqrt_one, mul_one]; rfl
    have hEq_fun : (fun s => F (s, emb P)) = fun s => √((Mpath s).det / (Mpath t₀).det) :=
      funext fun s => by simp only [F, (hratio s P).2, Mpath, bP]
    rw [hEq_fun]
    exact hd_sqrt.deriv
  -- Area-density multiplicative relation: `areaDensity (γ t) Fp y = F (t, emb (tangentPlaneMap Fp y)) * areaDensity (γ t₀) Fp y`!
  have hdens_eq : ∀ (t : ℝ) (ht : |t - t₀| ≤ δ) {Fp : Eu m → M} {Kp : Set (Eu m)}
      (hpiece : IsC1Piece m M Fp Kp) (y : Eu m) (hy : y ∈ Kp),
      areaDensity (γ t) Fp y = F (t, emb (tangentPlaneMap Fp y)) * areaDensity (γ t₀) Fp y := by
    intro t ht Fp Kp hpiece y hy
    rcases hpiece with ⟨_, _, _, _, _, _, _, _, hdF⟩
    have hinj : Function.Injective (mfderiv (𝓡 m) (𝓡 n) Fp y) := hdF y (subset_closure hy)
    let P : Plane n M := tangentPlaneMap Fp y
    let v : Fin m → TangentSpace (𝓡 n) (Fp y) :=
      fun i => mfderiv (𝓡 m) (𝓡 n) Fp y (EuclideanSpace.single i (1 : ℝ))
    have hv_mem : ∀ i, v i ∈ P.dir := fun i => ⟨EuclideanSpace.single i (1 : ℝ), rfl⟩
    let bV : Module.Basis (Fin m) ℝ P.dir :=
      ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis).map
        (LinearEquiv.ofInjective (mfderiv (𝓡 m) (𝓡 n) Fp y).toLinearMap hinj)
    let bP := Module.finBasis ℝ P.dir
    let βt : LinearMap.BilinForm ℝ P.dir :=
      (formAt (γ t) (Fp y)).comp P.dir.subtype P.dir.subtype
    let β0 : LinearMap.BilinForm ℝ P.dir :=
      (formAt (γ t₀) (Fp y)).comp P.dir.subtype P.dir.subtype
    have hEq := gram_det_div_eq bV bP βt β0
    have hG0_pos : 0 < (gram (γ t₀) (Fp y) v).det :=
      det_gram_pos h0 (Fp y) (linearIndependent_unit.map' (mfderiv (𝓡 m) (𝓡 n) Fp y).toLinearMap
        (LinearMap.ker_eq_bot.2 hinj))
    have hGt_pos : 0 < (gram (γ t) (Fp y) v).det :=
      det_gram_pos (hmet t ht) (Fp y) (linearIndependent_unit.map' (mfderiv (𝓡 m) (𝓡 n) Fp y).toLinearMap
        (LinearMap.ker_eq_bot.2 hinj))
    have hF_val : F (t, emb P) = √((gram (γ t) (Fp y) v).det / (gram (γ t₀) (Fp y) v).det) := by
      simp only [F, (hratio t P).2]
      congr 1
      have h1 : (Matrix.of fun i j => βt (bP i) (bP j)) =
          gram (γ t) P.pt fun i => (bP i : TangentSpace (𝓡 n) P.pt) := rfl
      have h2 : (Matrix.of fun i j => β0 (bP i) (bP j)) =
          gram (γ t₀) P.pt fun i => (bP i : TangentSpace (𝓡 n) P.pt) := rfl
      have hbV : ∀ i : Fin m, (bV i).1 = v i := fun i => by
        change (mfderiv (𝓡 m) (𝓡 n) Fp y) ((EuclideanSpace.basisFun (Fin m) ℝ) i) = v i
        rw [EuclideanSpace.basisFun_apply]
      have h3 : (Matrix.of fun i j => βt (bV i) (bV j)) = gram (γ t) (Fp y) v := by
        ext i j; change (γ t).1 (Fp y) (bV i).1 (bV j).1 = (γ t).1 (Fp y) (v i) (v j); rw [hbV, hbV]
      have h4 : (Matrix.of fun i j => β0 (bV i) (bV j)) = gram (γ t₀) (Fp y) v := by
        ext i j; change (γ t₀).1 (Fp y) (bV i).1 (bV j).1 = (γ t₀).1 (Fp y) (v i) (v j); rw [hbV, hbV]
      rw [← h1, ← h2, hEq, h3, h4]
    rw [hF_val, areaDensity, areaDensity, Real.sqrt_div hGt_pos.le,
      div_mul_cancel₀ _ (Real.sqrt_pos.2 hG0_pos).ne']
  -- Integrate `F (t, emb P)` over any `T.varifold (γ t₀) h0`:
  have hmass_eq : ∀ (t : ℝ) (ht : |t - t₀| ≤ δ) (T : Mod2Cycle m M),
      (T.mass (γ t) (hmet t ht)).toReal = ∫ P, F (t, emb P) ∂(T.varifold (γ t₀) h0) := by
    intro t ht T
    have hF_cont : Continuous (fun P : Plane n M => F (t, emb P)) :=
      (hF_cd.continuousOn.mono hIcc).comp_continuous (continuous_const.prodMk hemb_cont) fun P =>
        ⟨⟨by linarith [(abs_le.1 (ht.trans (min_le_left _ _))).1],
          by linarith [(abs_le.1 (ht.trans (min_le_left _ _))).2]⟩, ⟨P, rfl⟩⟩
    have hF_nn : ∀ P : Plane n M, 0 ≤ F (t, emb P) := fun _ => Real.sqrt_nonneg _
    have hV_fin : (T.varifold (γ t₀) h0) univ ≠ ⊤ := T.1.varifold_univ_ne_top (γ t₀) h0
    haveI : IsFiniteMeasure (T.varifold (γ t₀) h0) := ⟨hV_fin.lt_top⟩
    have hF_int : Integrable (fun P : Plane n M => F (t, emb P)) (T.varifold (γ t₀) h0) :=
      hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlint : T.mass (γ t) (hmet t ht) =
        ∫⁻ P, ENNReal.ofReal (F (t, emb P)) ∂(T.varifold (γ t₀) h0) := by
      have hmass_S : ∀ S : RectChain m M,
          S.mass (γ t) (hmet t ht) = ∫⁻ P, ENNReal.ofReal (F (t, emb P)) ∂(S.varifold (γ t₀) h0) := by
        intro S
        induction S using Quotient.ind with
        | _ R =>
          change (R.varifold (γ t)) univ = ∫⁻ P, ENNReal.ofReal (F (t, emb P)) ∂(R.varifold (γ t₀))
          rw [RectRep.varifold, RectRep.varifold, Measure.sum_apply _ MeasurableSet.univ,
            lintegral_sum_measure]
          refine tsum_congr fun j => ?_
          have hp := R.piece j
          change (Measure.map (tangentPlaneMap (R.F j))
            ((volume.restrict (R.K j)).withDensity fun y => ENNReal.ofReal (areaDensity (γ t) (R.F j) y))) univ =
            ∫⁻ P, ENNReal.ofReal (F (t, emb P)) ∂(Measure.map (tangentPlaneMap (R.F j))
              ((volume.restrict (R.K j)).withDensity fun y => ENNReal.ofReal (areaDensity (γ t₀) (R.F j) y)))
          have harea_cont : ContinuousOn (fun y => ENNReal.ofReal (areaDensity (γ t₀) (R.F j) y)) (R.K j) := by
            rcases hp with ⟨_, _, _, O, hO, hclO, _, hC1, _⟩
            have heF_cd : ContDiffOn ℝ 1 (A.e.1 ∘ R.F j) O :=
              (contMDiffOn_iff_contDiffOn (f := A.e.1 ∘ R.F j)).1
                ((A.e.2.1.of_le (by simp)).comp_contMDiffOn hC1)
            have hfd_cont : ContinuousOn (fderiv ℝ (A.e.1 ∘ R.F j)) O :=
              (heF_cd.continuousOn_fderivWithin hO.uniqueDiffOn (by simp)).congr
                fun z hz => (fderivWithin_of_isOpen hO hz).symm
            have hG_cont : ContinuousOn (fun y => stdMat (A.metric (γ t₀) (A.e.1 (R.F j y)))) O :=
              hG₀_cd.continuous.comp_continuousOn heF_cd.continuousOn
            have hgram_eq : ∀ y ∈ O,
                gram (γ t₀) (R.F j y) (fun i => mfderiv (𝓡 m) (𝓡 n) (R.F j) y (EuclideanSpace.single i (1 : ℝ))) =
                  Matrix.of fun a b => dotProduct
                    (fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single a (1 : ℝ))).ofLp
                    ((stdMat (A.metric (γ t₀) (A.e.1 (R.F j y)))).mulVec
                      (fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single b (1 : ℝ))).ofLp) := by
              intro y hy
              have hmdF : MDifferentiableAt (𝓡 m) (𝓡 n) (R.F j) y :=
                (hC1.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)
              have hmde : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 (R.F j y) :=
                A.e.2.1.mdifferentiableAt (by simp)
              have hdiff : DifferentiableAt ℝ (A.e.1 ∘ R.F j) y :=
                (heF_cd.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
              have hcomp : fderiv ℝ (A.e.1 ∘ R.F j) y =
                  (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (R.F j y)).comp (mfderiv (𝓡 m) (𝓡 n) (R.F j) y) := by
                rw [← mfderiv_eu hdiff]; exact mfderiv_comp y hmde hmdF
              ext a b
              simp only [gram, Matrix.of_apply, hcomp]
              let va : Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (R.F j y) (mfderiv (𝓡 m) (𝓡 n) (R.F j) y (EuclideanSpace.single a (1 : ℝ)))
              let vb : Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (R.F j y) (mfderiv (𝓡 m) (𝓡 n) (R.F j) y (EuclideanSpace.single b (1 : ℝ)))
              change (γ t₀).1 (R.F j y) _ _ = dotProduct va.ofLp ((stdMat (A.metric (γ t₀) (A.e.1 (R.F j y)))).mulVec vb.ofLp)
              rw [stdMat_dotProduct]
              exact (bil_metric_mfderiv_e A (γ t₀) (R.F j y) _ _).symm
            have hgram_cont : ContinuousOn (fun y => gram (γ t₀) (R.F j y)
                (fun i => mfderiv (𝓡 m) (𝓡 n) (R.F j) y (EuclideanSpace.single i (1 : ℝ)))) O := by
              refine ContinuousOn.congr (f := fun y => Matrix.of fun a b => dotProduct
                (fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single a (1 : ℝ))).ofLp
                ((stdMat (A.metric (γ t₀) (A.e.1 (R.F j y)))).mulVec
                  (fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single b (1 : ℝ))).ofLp)) ?_ hgram_eq
              have hpi_cont : ContinuousOn (fun y => matToPiCLE (Matrix.of fun a b => dotProduct
                  (fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single a (1 : ℝ))).ofLp
                  ((stdMat (A.metric (γ t₀) (A.e.1 (R.F j y)))).mulVec
                    (fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single b (1 : ℝ))).ofLp))) O := by
                rw [continuousOn_pi]; intro a; rw [continuousOn_pi]; intro b
                have hva : ContinuousOn (fun y => fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single a (1 : ℝ))) O :=
                  (ContinuousLinearMap.apply ℝ (Eu A.N) (EuclideanSpace.single a (1 : ℝ))).continuous.comp_continuousOn hfd_cont
                have hvb : ContinuousOn (fun y => fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single b (1 : ℝ))) O :=
                  (ContinuousLinearMap.apply ℝ (Eu A.N) (EuclideanSpace.single b (1 : ℝ))).continuous.comp_continuousOn hfd_cont
                have hdot : ContinuousOn (fun y => ∑ r : Fin A.N,
                    (fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single a (1 : ℝ))).ofLp r *
                      ∑ s : Fin A.N, stdMat (A.metric (γ t₀) (A.e.1 (R.F j y))) r s *
                        (fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single b (1 : ℝ))).ofLp s) O :=
                  continuousOn_finset_sum _ fun r _ =>
                    (((continuous_apply r).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hva).mul <|
                      continuousOn_finset_sum _ fun s _ =>
                        ((contDiff_matrix_entry r s).continuous.comp_continuousOn hG_cont).mul
                          (((continuous_apply s).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hvb)
                exact hdot
              have hEq_mat : (fun y => Matrix.of fun a b => dotProduct
                  (fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single a (1 : ℝ))).ofLp
                  ((stdMat (A.metric (γ t₀) (A.e.1 (R.F j y)))).mulVec
                    (fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single b (1 : ℝ))).ofLp)) =
                  fun y => matToPiCLE.symm (matToPiCLE (Matrix.of fun a b => dotProduct
                    (fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single a (1 : ℝ))).ofLp
                    ((stdMat (A.metric (γ t₀) (A.e.1 (R.F j y)))).mulVec
                      (fderiv ℝ (A.e.1 ∘ R.F j) y (EuclideanSpace.single b (1 : ℝ))).ofLp))) :=
                funext fun _ => (matToPiCLE.symm_apply_apply _).symm
              rw [hEq_mat]
              exact matToPiCLE.symm.continuous.comp_continuousOn hpi_cont
            exact (ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp contDiff_matrix_det.continuous)).comp_continuousOn
              (hgram_cont.mono (subset_closure.trans hclO))
          have hmeas_F : Measurable (fun P : Plane n M => ENNReal.ofReal (F (t, emb P))) :=
            (ENNReal.continuous_ofReal.comp hF_cont).measurable
          have hmeas_comp : AEMeasurable (fun y => ENNReal.ofReal (F (t, emb (tangentPlaneMap (R.F j) y))))
              (volume.restrict (R.K j)) :=
            hmeas_F.comp_aemeasurable (hp.continuousOn_tangentPlaneMap.aemeasurable hp.1)
          rw [Measure.map_apply_of_aemeasurable (hp.aemeasurable_tangentPlaneMap (γ t)) MeasurableSet.univ,
            preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            lintegral_map' hmeas_F.aemeasurable (hp.aemeasurable_tangentPlaneMap (γ t₀))]
          rw [lintegral_withDensity_eq_lintegral_mul₀' (harea_cont.aemeasurable hp.1)
            (hmeas_comp.mono_ac (withDensity_absolutelyContinuous _ _))]
          refine setLIntegral_congr_fun hp.1 fun y hy => ?_
          rw [Pi.mul_apply, hdens_eq t ht hp y hy, ENNReal.ofReal_mul (hF_nn _), mul_comm]
      exact hmass_S T.1
    rw [hlint, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF_nn) hF_int.aestronglyMeasurable]
  refine ⟨δ, hδ, C, hC0, hmet, fun t ht T => ?_⟩
  have hV_fin : (T.varifold (γ t₀) h0) univ ≠ ⊤ := T.1.varifold_univ_ne_top (γ t₀) h0
  have : IsFiniteMeasure (T.varifold (γ t₀) h0) := ⟨hV_fin.lt_top⟩
  have hF_cont : Continuous (fun P : Plane n M => F (t, emb P)) :=
    (hF_cd.continuousOn.mono hIcc).comp_continuous (continuous_const.prodMk hemb_cont) fun P =>
      ⟨⟨by linarith [(abs_le.1 (ht.trans (min_le_left _ _))).1],
        by linarith [(abs_le.1 (ht.trans (min_le_left _ _))).2]⟩, ⟨P, rfl⟩⟩
  have hF_int : Integrable (fun P : Plane n M => F (t, emb P)) (T.varifold (γ t₀) h0) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htr_cont : Continuous (fun P : Plane n M => planeTrace (γ t₀) (γ' t₀) P / 2) :=
    (continuous_planeTrace h0 (fun P => isUnit_iff_ne_zero.2
      (det_gram_pos h0 P.pt ((Module.finBasis ℝ P.dir).linearIndependent.map'
        P.dir.subtype P.dir.ker_subtype)).ne') (γ' t₀)).div_const 2
  have htr_int : Integrable (fun P : Plane n M => planeTrace (γ t₀) (γ' t₀) P / 2)
      (T.varifold (γ t₀) h0) :=
    htr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hmass_eq t ht T]
  have hmass0 : (T.mass (γ t₀) h0).toReal = ∫ _P, (1 : ℝ) ∂(T.varifold (γ t₀) h0) := by
    simp [Mod2Cycle.mass, RectChain.mass, Mod2Cycle.varifold, measureReal_def]
  have hdiff : ∫ P, F (t, emb P) ∂(T.varifold (γ t₀) h0) - (T.mass (γ t₀) h0).toReal -
      (t - t₀) * massDerivative (γ t₀) (γ' t₀) (T.varifold (γ t₀) h0) =
      ∫ P, (F (t, emb P) - 1 - (t - t₀) * (planeTrace (γ t₀) (γ' t₀) P / 2))
        ∂(T.varifold (γ t₀) h0) := by
    rw [hmass0, massDerivative, ← integral_const_mul]
    have h1 := (integral_sub hF_int (integrable_const (1 : ℝ))).symm
    have h2 := (integral_sub (hF_int.sub (integrable_const (1 : ℝ))) (htr_int.const_mul (t - t₀))).symm
    exact (congrArg (· - _) h1).trans h2
  rw [hdiff, ← Real.norm_eq_abs]
  have hbd : ∀ P : Plane n M,
      ‖F (t, emb P) - 1 - (t - t₀) * (planeTrace (γ t₀) (γ' t₀) P / 2)‖ ≤ C * (t - t₀) ^ 2 := fun P => by
    rw [Real.norm_eq_abs, ← hF0 P, ← hF'_eq P]
    exact hTaylor (emb P) ⟨P, rfl⟩ t (ht.trans (min_le_left _ _))
  calc ‖∫ P, (F (t, emb P) - 1 - (t - t₀) * (planeTrace (γ t₀) (γ' t₀) P / 2))
          ∂(T.varifold (γ t₀) h0)‖
      ≤ (C * (t - t₀) ^ 2) * (T.varifold (γ t₀) h0).real univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall hbd)
    _ = C * (t - t₀) ^ 2 * (T.mass (γ t₀) h0).toReal := by
        simp [Mod2Cycle.mass, RectChain.mass, Mod2Cycle.varifold, measureReal_def]

/-! ### Part 4: Uniform `C²` expansion of `planeJacobian` & weak-* closedness -/

set_option maxHeartbeats 1200000 in
/-- **Uniform `C²` expansion of `planeJacobian`:** for any `g ∈ Met n M` and smooth `1`-parameter
variation `Φ : ℝ × M → M` with `Φ (0, x) = x`, there exist `δ > 0`, `C ≥ 0`, and continuous
functions `J₁ J₂ : Plane n M → ℝ` such that for every finite measure `V` on `Plane n M`:
1. `HasDerivAt (fun s => ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) (∫ P, J₁ P ∂V) 0`;
2. `HasDerivAt (deriv fun s => ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) (∫ P, J₂ P ∂V) 0`;
3. `|(∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) - V.real univ - s * (∫ P, J₁ P ∂V) -
     (s^2 / 2) * (∫ P, J₂ P ∂V)| ≤ C * |s|^3 * V.real univ` for `|s| ≤ δ`. -/
theorem planeJacobian_C2_expansion (g : SymTensor n M) (hg : g ∈ Met n M)
    (Φ : ℝ × M → M) (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ) (hΦ0 : ∀ x, Φ (0, x) = x) :
    ∃ (δ C : ℝ) (J₁ J₂ : Plane n M → ℝ),
      0 < δ ∧ 0 ≤ C ∧ Continuous J₁ ∧ Continuous J₂ ∧
      (∀ (V : Measure (Plane n M)), V univ ≠ ⊤ →
        HasDerivAt (fun s => ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) (∫ P, J₁ P ∂V) 0 ∧
        HasDerivAt (deriv fun s => ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) (∫ P, J₂ P ∂V) 0 ∧
        ∀ s : ℝ, |s| ≤ δ →
          |(∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) - V.real univ -
            s * (∫ P, J₁ P ∂V) - (s ^ 2 / 2) * (∫ P, J₂ P ∂V)| ≤
            C * |s| ^ 3 * V.real univ) := by
  let A := canonicalAmbient M
  let emb : Plane n M → Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ :=
    fun P => (A.e.1 P.pt, linMat (A.e.image P).starProjection)
  have hemb_cont : Continuous emb :=
    (continuous_fst.comp (continuous_planeEmbed A)).prodMk
      (contDiff_linMat.continuous.comp (continuous_snd.comp (continuous_planeEmbed A)))
  let K : Set (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) := range emb
  have hK : IsCompact K := isCompact_range hemb_cont
  -- Ambient lift `Ψ (s, z) = A.e.1 (Φ (s, A.ρ z))` on `univ ×ˢ A.O`:
  let Ψ : ℝ × Eu A.N → Eu A.N := fun p => A.e.1 (Φ (p.1, A.ρ p.2))
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ (univ ×ˢ A.O) := by
    have hmd : ContMDiffOn (𝓘(ℝ).prod (𝓡 A.N)) (𝓡 A.N) ∞ Ψ (univ ×ˢ A.O) := by
      have h1 : ContMDiffOn (𝓘(ℝ).prod (𝓡 A.N)) (𝓘(ℝ).prod (𝓡 n)) ∞
          (fun p : ℝ × Eu A.N => (p.1, A.ρ p.2)) (univ ×ˢ A.O) :=
        contMDiffOn_fst.prodMk (A.smooth.comp contMDiffOn_snd fun _ hp => hp.2)
      exact A.e.2.1.comp_contMDiffOn (hΦ.comp_contMDiffOn h1)
    have hmd' : ContMDiffOn (𝓘(ℝ, ℝ × Eu A.N)) (𝓘(ℝ, Eu A.N)) ∞ Ψ (univ ×ˢ A.O) := by
      rw [contMDiffOn_iff] at hmd ⊢
      simpa using hmd
    exact (contMDiffOn_iff_contDiffOn (f := Ψ)).1 hmd'
  let D : ℝ × Eu A.N → Matrix (Fin A.N) (Fin A.N) ℝ :=
    fun p => linMat ((fderiv ℝ Ψ p).comp (ContinuousLinearMap.inr ℝ ℝ (Eu A.N)))
  have hD_cd : ContDiffOn ℝ ∞ D (univ ×ˢ A.O) := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) (univ ×ˢ A.O) :=
      (hΨ_cd.fderivWithin (isOpen_univ.prod A.isOpen).uniqueDiffOn (by simp)).congr
        fun p hp => (fderivWithin_of_isOpen (isOpen_univ.prod A.isOpen) hp).symm
    exact contDiff_linMat.comp_contDiffOn (hfd.clm_comp contDiffOn_const)
  let G_mat : Eu A.N → Matrix (Fin A.N) (Fin A.N) ℝ := fun z => stdMat (A.metric g z)
  have hG_cd : ContDiff ℝ ∞ G_mat := by
    have hconst : IsSmoothPath (fun _ : ℝ => g) := by simpa using isSmoothPath_line g 0
    exact contDiff_stdMat.comp ((A.contDiff_tensor hconst).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id) |>.add A.contDiff_normal)
  let K_mat : ℝ × Eu A.N → Matrix (Fin A.N) (Fin A.N) ℝ :=
    fun p => (D p)ᵀ * G_mat (Ψ p) * D p
  have hK_cd : ContDiffOn ℝ ∞ K_mat (univ ×ˢ A.O) := by
    have h1 := contDiff_matrix_mul.comp_contDiffOn
      ((contDiff_matrix_transpose.comp_contDiffOn hD_cd).prodMk (hG_cd.comp_contDiffOn hΨ_cd))
    exact contDiff_matrix_mul.comp_contDiffOn (h1.prodMk hD_cd)
  let num : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) → ℝ := fun p =>
    (p.2.2 * K_mat (p.1, p.2.1) * p.2.2 + (1 - p.2.2) * G_mat p.2.1 * (1 - p.2.2)).det
  let den : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) → ℝ := fun p =>
    (p.2.2 * G_mat p.2.1 * p.2.2 + (1 - p.2.2) * G_mat p.2.1 * (1 - p.2.2)).det
  let U₀ : Set (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) := {p | p.2.1 ∈ A.O}
  have hU₀_open : IsOpen U₀ := A.isOpen.preimage (continuous_fst.comp continuous_snd)
  have hnum_cd : ContDiffOn ℝ ∞ num U₀ := by
    have hQ : ContDiffOn ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => p.2.2) U₀ :=
      (contDiff_snd.comp contDiff_snd).contDiffOn
    have h1Q : ContDiffOn ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => 1 - p.2.2) U₀ :=
      contDiffOn_const.sub hQ
    have hKm : ContDiffOn ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => K_mat (p.1, p.2.1)) U₀ :=
      hK_cd.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn fun p hp => ⟨trivial, hp⟩
    have hGm : ContDiffOn ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => G_mat p.2.1) U₀ :=
      (hG_cd.comp (contDiff_fst.comp contDiff_snd)).contDiffOn
    have h1 := contDiff_matrix_mul.comp_contDiffOn
      ((contDiff_matrix_mul.comp_contDiffOn (hQ.prodMk hKm)).prodMk hQ)
    have h2 := contDiff_matrix_mul.comp_contDiffOn
      ((contDiff_matrix_mul.comp_contDiffOn (h1Q.prodMk hGm)).prodMk h1Q)
    exact contDiff_matrix_det.comp_contDiffOn (h1.add h2)
  have hden_cd : ContDiffOn ℝ ∞ den U₀ := by
    have hQ : ContDiffOn ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => p.2.2) U₀ :=
      (contDiff_snd.comp contDiff_snd).contDiffOn
    have h1Q : ContDiffOn ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => 1 - p.2.2) U₀ :=
      contDiffOn_const.sub hQ
    have hGm : ContDiffOn ℝ ∞ (fun p : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) => G_mat p.2.1) U₀ :=
      (hG_cd.comp (contDiff_fst.comp contDiff_snd)).contDiffOn
    have h1 := contDiff_matrix_mul.comp_contDiffOn
      ((contDiff_matrix_mul.comp_contDiffOn (hQ.prodMk hGm)).prodMk hQ)
    have h2 := contDiff_matrix_mul.comp_contDiffOn
      ((contDiff_matrix_mul.comp_contDiffOn (h1Q.prodMk hGm)).prodMk h1Q)
    exact contDiff_matrix_det.comp_contDiffOn (h1.add h2)
  let U : Set (ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ)) := U₀ ∩ {p | 0 < num p ∧ 0 < den p}
  have hU_open : IsOpen U := by
    have h1 : IsOpen (U₀ ∩ {p | 0 < num p}) := hnum_cd.continuousOn.isOpen_inter_preimage hU₀_open isOpen_Ioi
    have h2 : IsOpen (U₀ ∩ {p | 0 < den p}) := hden_cd.continuousOn.isOpen_inter_preimage hU₀_open isOpen_Ioi
    have hEq : U = (U₀ ∩ {p | 0 < num p}) ∩ (U₀ ∩ {p | 0 < den p}) := by ext p; simp [U]; tauto
    rw [hEq]; exact h1.inter h2
  let F : ℝ × (Eu A.N × Matrix (Fin A.N) (Fin A.N) ℝ) → ℝ := fun p => √(num p / den p)
  have hF_cd : ContDiffOn ℝ ∞ F U := by
    have hdiv : ContDiffOn ℝ ∞ (fun p => num p / den p) U :=
      (hnum_cd.mono inter_subset_left).div (hden_cd.mono inter_subset_left)
        fun p (hp : p ∈ U₀ ∧ 0 < num p ∧ 0 < den p) => hp.2.2.ne'
    exact ContDiffOn.sqrt hdiv fun p (hp : p ∈ U₀ ∧ 0 < num p ∧ 0 < den p) => (div_pos hp.2.1 hp.2.2).ne'
  -- Key identity: `D (s, A.e.1 x) * (d(A.e.1)_x u) = d(A.e.1)_{Φ(s,x)} (d(Φ_s)_x u)`!
  have hD_apply : ∀ (s : ℝ) (x : M) (u : TangentSpace (𝓡 n) x),
      (D (s, A.e.1 x)).mulVec (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u).ofLp =
        (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (Φ (s, x)) (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (s, y)) x u)).ofLp := by
    intro s x u
    have hlin : ∀ (L : Eu A.N →L[ℝ] Eu A.N) (w : Eu A.N),
        (linMat L).mulVec w.ofLp = (L w).ofLp := fun L w => by
      ext r
      simp only [linMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hw := eu_eq_sum_single w
      conv_rhs => rw [hw, map_sum]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    let du : Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x u
    change (linMat ((fderiv ℝ Ψ (s, A.e.1 x)).comp (ContinuousLinearMap.inr ℝ ℝ (Eu A.N)))).mulVec du.ofLp = _
    rw [hlin]
    have hxO : (s, A.e.1 x) ∈ univ ×ˢ A.O := ⟨trivial, A.subset_O (A.range_subset ⟨x, rfl⟩)⟩
    have hdiffΨ : DifferentiableAt ℝ Ψ (s, A.e.1 x) :=
      (hΨ_cd.contDiffAt ((isOpen_univ.prod A.isOpen).mem_nhds hxO)).differentiableAt (by simp)
    have hinr_d : HasFDerivAt (fun z : Eu A.N => (s, z)) (ContinuousLinearMap.inr ℝ ℝ (Eu A.N)) (A.e.1 x) :=
      (hasFDerivAt_const s (A.e.1 x)).prodMk (hasFDerivAt_id (A.e.1 x))
    have hslice : fderiv ℝ (fun z => Ψ (s, z)) (A.e.1 x) =
        (fderiv ℝ Ψ (s, A.e.1 x)).comp (ContinuousLinearMap.inr ℝ ℝ (Eu A.N)) :=
      (hdiffΨ.hasFDerivAt.comp (A.e.1 x) hinr_d).fderiv
    rw [← hslice]
    have hdiff_s : DifferentiableAt ℝ (fun z => Ψ (s, z)) (A.e.1 x) :=
      (hdiffΨ.hasFDerivAt.comp (A.e.1 x) hinr_d).differentiableAt
    have hmfe : mfderiv (𝓡 A.N) (𝓡 A.N) (fun z => Ψ (s, z)) (A.e.1 x) =
        fderiv ℝ (fun z => Ψ (s, z)) (A.e.1 x) := mfderiv_eu hdiff_s
    rw [← hmfe]
    have hcomp_eq : (fun z => Ψ (s, z)) ∘ A.e.1 = A.e.1 ∘ (fun y => Φ (s, y)) := by
      funext y; simp [Ψ, A.retract]
    have hmd1 : MDifferentiableAt (𝓡 A.N) (𝓡 A.N) (fun z => Ψ (s, z)) (A.e.1 x) := hdiff_s.mdifferentiableAt
    have hmd2 : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 x := A.e.2.1.mdifferentiableAt (by simp)
    have hmdΦs : MDifferentiableAt (𝓡 n) (𝓡 n) (fun y => Φ (s, y)) x :=
      (hΦ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have hmd_e : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 (Φ (s, x)) := A.e.2.1.mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 A.N) (I'' := 𝓡 A.N) x hmd1 hmd2
    have h2 := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 n) (I'' := 𝓡 A.N) x hmd_e hmdΦs
    rw [hcomp_eq] at h1
    have h3 : ((mfderiv (𝓡 A.N) (𝓡 A.N) (fun z => Ψ (s, z)) (A.e.1 x)).comp
        (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 x)) u =
        ((mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (Φ (s, x))).comp
        (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (s, y)) x)) u :=
      congrArg (fun L => L u) (h1.symm.trans h2)
    exact congrArg WithLp.ofLp h3
  -- Block-ratio identity on every plane `P`: `F (s, emb P) = planeJacobian g (fun x => Φ (s, x)) P`!
  have hratio : ∀ (s : ℝ) (P : Plane n M),
      0 < den (s, emb P) ∧ F (s, emb P) = planeJacobian g (fun x => Φ (s, x)) P := by
    intro s P
    let W := A.e.image P
    let d := Module.finrank ℝ P.dir
    let bP := Module.finBasis ℝ P.dir
    let v : Fin d → Eu A.N := fun i => mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt (bP i)
    have hv_mem : ∀ i, v i ∈ W := fun i => ⟨bP i, (bP i).2, rfl⟩
    have hv_li : LinearIndependent ℝ v :=
      (bP.linearIndependent.map' P.dir.subtype P.dir.ker_subtype).map'
        (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt).toLinearMap (LinearMap.ker_eq_bot.2 (A.e.2.2.2 P.pt))
    have hd : Module.finrank ℝ W = d := finrank_ambient_image A P
    have hblk := det_block_proj_ratio W (G_mat (A.e.1 P.pt)) (K_mat (s, A.e.1 P.pt))
      (stdMat_metric_symm A g (A.e.1 P.pt)) (stdMat_metric_pos A hg (A.e.1 P.pt))
      v hv_mem hv_li hd
    have hK_eq : (Matrix.of fun i j : Fin d => dotProduct (v i).ofLp ((K_mat (s, A.e.1 P.pt)).mulVec (v j).ofLp)) =
        gram g (Φ (s, P.pt)) fun i => mfderiv (𝓡 n) (𝓡 n) (fun x => Φ (s, x)) P.pt (bP i) := by
      ext i j
      simp only [Matrix.of_apply, gram, K_mat]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← dotProduct_mulVec_left_fv (D (s, A.e.1 P.pt))]
      have hdi := hD_apply s P.pt (bP i)
      have hdj := hD_apply s P.pt (bP j)
      change dotProduct ((D (s, A.e.1 P.pt)).mulVec (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt (bP i)).ofLp)
          ((G_mat (Ψ (s, A.e.1 P.pt))).mulVec ((D (s, A.e.1 P.pt)).mulVec (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt (bP j)).ofLp)) = _
      rw [hdi, hdj]
      have hΨ_pt : Ψ (s, A.e.1 P.pt) = A.e.1 (Φ (s, P.pt)) := by simp [Ψ, A.retract]
      rw [hΨ_pt]
      let wi : Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (Φ (s, P.pt)) (mfderiv (𝓡 n) (𝓡 n) (fun x => Φ (s, x)) P.pt (bP i))
      let wj : Eu A.N := mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (Φ (s, P.pt)) (mfderiv (𝓡 n) (𝓡 n) (fun x => Φ (s, x)) P.pt (bP j))
      change dotProduct wi.ofLp ((stdMat (A.metric g (A.e.1 (Φ (s, P.pt))))).mulVec wj.ofLp) = _
      rw [stdMat_dotProduct]
      exact bil_metric_mfderiv_e A g (Φ (s, P.pt)) _ _
    have hG_eq : (Matrix.of fun i j : Fin d => dotProduct (v i).ofLp ((G_mat (A.e.1 P.pt)).mulVec (v j).ofLp)) =
        gram g P.pt fun i => (bP i : TangentSpace (𝓡 n) P.pt) := by
      ext i j
      simp only [Matrix.of_apply, gram, G_mat]
      rw [stdMat_dotProduct (A.metric g (A.e.1 P.pt)) (v i) (v j)]
      exact bil_metric_mfderiv_e A g P.pt (bP i) (bP j)
    rw [hK_eq, hG_eq] at hblk
    exact ⟨hblk.1, by change √(num (s, emb P) / den (s, emb P)) = _; rw [hblk.2]; rfl⟩
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨s, x⟩ ⟨hs, ⟨P, rfl⟩⟩
    have hs' : s = 0 := mem_singleton_iff.1 hs
    rw [hs']
    have hden_pos := (hratio 0 P).1
    have hJ0 : planeJacobian g (fun x => Φ (0, x)) P = 1 := by
      have hEq : (fun x => Φ (0, x)) = id := funext hΦ0
      rw [hEq]
      simp only [planeJacobian, mfderiv_id, ContinuousLinearMap.id_apply, id_eq]
      have hpos : 0 < (gram g P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)).det :=
        det_gram_pos hg P.pt
          ((Module.finBasis ℝ P.dir).linearIndependent.map' P.dir.subtype P.dir.ker_subtype)
      rw [div_self hpos.ne', Real.sqrt_one]
    have hF0 : F (0, emb P) = 1 := (hratio 0 P).2.trans hJ0
    have hnum_pos : 0 < num (0, emb P) := by
      have h1 : num (0, emb P) / den (0, emb P) = 1 := by
        have hsq := congrArg (fun r => r ^ 2) hF0
        have hnn : 0 ≤ num (0, emb P) / den (0, emb P) := by
          by_contra hlt; push Not at hlt
          have h0 : √(num (0, emb P) / den (0, emb P)) = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
          dsimp only [F] at hF0; linarith
        simpa [F, Real.sq_sqrt hnn] using hsq
      have h2 := (div_eq_one_iff_eq hden_pos.ne').1 h1
      exact h2.symm ▸ hden_pos
    exact ⟨A.subset_O (A.range_subset ⟨P.pt, rfl⟩), hnum_pos, hden_pos⟩
  obtain ⟨δ, F₁, F₂, M₁, M₂, M₃, hδ, hM₁, hM₂, hM₃, hIcc, hF₁_cont, hF₂_cont, hderivs, hT3⟩ :=
    exists_uniform_taylor3 hU_open hK hsub hF_cd
  have hJ₁_cont : Continuous (fun P : Plane n M => F₁ (0, emb P)) :=
    hF₁_cont.comp_continuous (continuous_const.prodMk hemb_cont) fun P =>
      ⟨⟨by linarith, by linarith⟩, ⟨P, rfl⟩⟩
  have hJ₂_cont : Continuous (fun P : Plane n M => F₂ (0, emb P)) :=
    hF₂_cont.comp_continuous (continuous_const.prodMk hemb_cont) fun P =>
      ⟨⟨by linarith, by linarith⟩, ⟨P, rfl⟩⟩
  refine ⟨δ, M₃, fun P => F₁ (0, emb P), fun P => F₂ (0, emb P), hδ, hM₃, hJ₁_cont, hJ₂_cont,
    fun V hV_fin => ?_⟩
  have : IsFiniteMeasure V := ⟨hV_fin.lt_top⟩
  have hF_eq_J : ∀ s P, F (s, emb P) = planeJacobian g (fun x => Φ (s, x)) P :=
    fun s P => (hratio s P).2
  -- First derivative at EVERY `s ∈ (-δ, δ)`:
  have hderiv_all : ∀ s ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun t => ∫ P, planeJacobian g (fun x => Φ (t, x)) P ∂V)
        (∫ P, F₁ (s, emb P) ∂V) s := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hball_sub : Metric.ball (0 : ℝ) δ ⊆ Icc (0 - δ) (0 + δ) := fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact ⟨by linarith [(abs_le.1 ht.le).1], by linarith [(abs_le.1 ht.le).2]⟩
    have hcont_t : ∀ t ∈ Metric.ball (0 : ℝ) δ, Continuous (fun P : Plane n M => F (t, emb P)) := fun t ht =>
      (hF_cd.continuousOn.mono hIcc).comp_continuous (continuous_const.prodMk hemb_cont)
        fun P => ⟨hball_sub ht, ⟨P, rfl⟩⟩
    have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := V)
      (F := fun t P => F (t, emb P)) (F' := fun t P => F₁ (t, emb P)) (bound := fun _ => M₁)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero]; exact hs)))
      (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero]; exact hs)))
        fun t ht => (hcont_t t ht).aestronglyMeasurable)
      ((hcont_t s (Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero]; exact hs))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hF₁_cont.comp_continuous (continuous_const.prodMk hemb_cont)
        fun P => ⟨hball_sub (Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero]; exact hs)), ⟨P, rfl⟩⟩).aestronglyMeasurable)
      (Eventually.of_forall fun P t ht => (hderivs (emb P) ⟨P, rfl⟩ t (hball_sub ht)).2.2.1)
      (integrable_const M₁)
      (Eventually.of_forall fun P t ht => (hderivs (emb P) ⟨P, rfl⟩ t (hball_sub ht)).1)
    simpa only [hF_eq_J] using h1.2
  -- Second derivative at `s = 0`:
  have hderiv2_zero : HasDerivAt (deriv fun t => ∫ P, planeJacobian g (fun x => Φ (t, x)) P ∂V)
      (∫ P, F₂ (0, emb P) ∂V) 0 := by
    have hball_sub : Metric.ball (0 : ℝ) δ ⊆ Icc (0 - δ) (0 + δ) := fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact ⟨by linarith [(abs_le.1 ht.le).1], by linarith [(abs_le.1 ht.le).2]⟩
    have hcont1_t : ∀ t ∈ Metric.ball (0 : ℝ) δ, Continuous (fun P : Plane n M => F₁ (t, emb P)) := fun t ht =>
      hF₁_cont.comp_continuous (continuous_const.prodMk hemb_cont) fun P => ⟨hball_sub ht, ⟨P, rfl⟩⟩
    have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := V)
      (F := fun t P => F₁ (t, emb P)) (F' := fun t P => F₂ (t, emb P)) (bound := fun _ => M₂)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        fun t ht => (hcont1_t t ht).aestronglyMeasurable)
      (hJ₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hJ₂_cont.aestronglyMeasurable
      (Eventually.of_forall fun P t ht => (hderivs (emb P) ⟨P, rfl⟩ t (hball_sub ht)).2.2.2)
      (integrable_const M₂)
      (Eventually.of_forall fun P t ht => (hderivs (emb P) ⟨P, rfl⟩ t (hball_sub ht)).2.1)
    refine h2.2.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with s hs
    exact (hderiv_all s hs).deriv
  refine ⟨hderiv_all 0 (Metric.mem_ball_self hδ), hderiv2_zero, fun s hs => ?_⟩
  have hs_Icc : s ∈ Icc (0 - δ) (0 + δ) := ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩
  have hFs_cont : Continuous (fun P : Plane n M => F (s, emb P)) :=
    (hF_cd.continuousOn.mono hIcc).comp_continuous (continuous_const.prodMk hemb_cont) fun P => ⟨hs_Icc, ⟨P, rfl⟩⟩
  have hFs_int : Integrable (fun P : Plane n M => F (s, emb P)) V :=
    hFs_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ₁_int : Integrable (fun P : Plane n M => F₁ (0, emb P)) V :=
    hJ₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ₂_int : Integrable (fun P : Plane n M => F₂ (0, emb P)) V :=
    hJ₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF0_one : ∀ P : Plane n M, F (0, emb P) = 1 := fun P => by
    rw [hF_eq_J 0 P]
    have hEq : (fun x => Φ (0, x)) = id := funext hΦ0
    rw [hEq]
    simp only [planeJacobian, mfderiv_id, ContinuousLinearMap.id_apply, id_eq]
    have hpos : 0 < (gram g P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)).det :=
      det_gram_pos hg P.pt
        ((Module.finBasis ℝ P.dir).linearIndependent.map' P.dir.subtype P.dir.ker_subtype)
    rw [div_self hpos.ne', Real.sqrt_one]
  have hVreal : V.real univ = ∫ _P, (1 : ℝ) ∂V := by simp [measureReal_def]
  have hdiff : (∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) - V.real univ -
      s * (∫ P, F₁ (0, emb P) ∂V) - (s ^ 2 / 2) * (∫ P, F₂ (0, emb P) ∂V) =
      ∫ P, (F (s, emb P) - 1 - s * F₁ (0, emb P) - (s ^ 2 / 2) * F₂ (0, emb P)) ∂V := by
    simp_rw [← hF_eq_J s]
    rw [hVreal, ← integral_const_mul, ← integral_const_mul]
    have h1 := (integral_sub hFs_int (integrable_const (1 : ℝ))).symm
    have h2 := (integral_sub (hFs_int.sub (integrable_const (1 : ℝ))) (hJ₁_int.const_mul s)).symm
    have h3 := (integral_sub ((hFs_int.sub (integrable_const (1 : ℝ))).sub (hJ₁_int.const_mul s))
      (hJ₂_int.const_mul (s ^ 2 / 2))).symm
    have h12 : ∫ P, F (s, emb P) ∂V - ∫ _P, (1 : ℝ) ∂V - ∫ P, s * F₁ (0, emb P) ∂V =
        ∫ P, (F (s, emb P) - 1 - s * F₁ (0, emb P)) ∂V :=
      (congrArg (· - _) h1).trans h2
    exact (congrArg (· - _) h12).trans h3
  rw [hdiff, ← Real.norm_eq_abs]
  have hbd : ∀ P : Plane n M,
      ‖F (s, emb P) - 1 - s * F₁ (0, emb P) - (s ^ 2 / 2) * F₂ (0, emb P)‖ ≤ M₃ * |s| ^ 3 := fun P => by
    rw [Real.norm_eq_abs, ← hF0_one P]
    simpa [sub_zero] using hT3 (emb P) ⟨P, rfl⟩ s (by simpa using hs)
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall hbd)

/-! ### Part 5: Weak-* closedness of `IsMVarifold`, `IsStationaryIn`, `IsStationary`, `IsStableIn` -/

/-- `P ↦ finrank ℝ P.dir` is continuous on `Plane n M` (via `trace (A.e.image P).starProjection`). -/
theorem continuous_plane_finrank :
    Continuous (fun P : Plane n M => (Module.finrank ℝ P.dir : ℝ)) := by
  let A := canonicalAmbient M
  have htr_cont : Continuous (fun T : Eu A.N →L[ℝ] Eu A.N =>
      LinearMap.trace ℝ (Eu A.N) T.toLinearMap) := by
    let L : (Eu A.N →L[ℝ] Eu A.N) →ₗ[ℝ] ℝ :=
      { toFun := fun T => LinearMap.trace ℝ (Eu A.N) T.toLinearMap
        map_add' := fun T₁ T₂ => map_add (LinearMap.trace ℝ (Eu A.N)) _ _
        map_smul' := fun c T => map_smul (LinearMap.trace ℝ (Eu A.N)) c _ }
    exact L.continuous_of_finiteDimensional
  have h1 : Continuous (fun P : Plane n M =>
      LinearMap.trace ℝ (Eu A.N) (A.e.image P).starProjection.toLinearMap) :=
    htr_cont.comp (continuous_snd.comp (continuous_planeEmbed A))
  refine h1.congr fun P => ?_
  have htr_fin : LinearMap.trace ℝ (Eu A.N) (A.e.image P).starProjection.toLinearMap =
      (Module.finrank ℝ (A.e.image P) : ℝ) := by
    let W := A.e.image P
    let bW := stdOrthonormalBasis ℝ W
    let bO := stdOrthonormalBasis ℝ Wᗮ
    let e_sum : (W × Wᗮ) ≃ₗ[ℝ] Eu A.N := W.prodEquivOfIsCompl Wᗮ W.isCompl_orthogonal
    let b : Module.Basis (Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ Wᗮ)) ℝ (Eu A.N) :=
      (bW.toBasis.prod bO.toBasis).map e_sum
    change LinearMap.trace ℝ (Eu A.N) W.starProjection.toLinearMap = (Module.finrank ℝ W : ℝ)
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
    have hL : ∀ i, (b.repr (W.starProjection (b (Sum.inl i)))) (Sum.inl i) = 1 := fun i => by
      have hbi : b (Sum.inl i) = (bW i : Eu A.N) := by
        simp only [b, e_sum, Module.Basis.map_apply, Module.Basis.prod_apply, OrthonormalBasis.coe_toBasis]
        change (W.subtype.coprod Wᗮ.subtype) (bW i, 0) = ↑(bW i); simp
      rw [hbi, Submodule.starProjection_eq_self_iff.2 (bW i).2, ← hbi, b.repr_self, Finsupp.single_eq_same]
    have hR : ∀ j, (b.repr (W.starProjection (b (Sum.inr j)))) (Sum.inr j) = 0 := fun j => by
      have hbj : b (Sum.inr j) = (bO j : Eu A.N) := by
        simp only [b, e_sum, Module.Basis.map_apply, Module.Basis.prod_apply, OrthonormalBasis.coe_toBasis]
        change (W.subtype.coprod Wᗮ.subtype) (0, bO j) = ↑(bO j); simp
      rw [hbj, (Submodule.starProjection_apply_eq_zero_iff W).2 (bO j).2, map_zero, Finsupp.zero_apply]
    simp only [ContinuousLinearMap.coe_coe, hL, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_zero, add_zero]
  rw [htr_fin, finrank_ambient_image A P]

/-- Weak-* closedness of `IsMVarifold m`. -/
theorem isMVarifold_of_varifoldTendsto {V : ℕ → Measure (Plane n M)} {W : Measure (Plane n M)}
    (hlim : VarifoldTendsto V W) (hW_fin : W univ ≠ ⊤) (hV : ∀ j, IsMVarifold m (V j)) :
    IsMVarifold m W := by
  refine ⟨hW_fin, ?_⟩
  let S : Set (Plane n M) := {P : Plane n M | Module.finrank ℝ P.dir ≠ m}
  have hS_clopen : IsClopen S := by
    have hEq2 : S = (fun P : Plane n M => (Module.finrank ℝ P.dir : ℝ)) ⁻¹'
        (Iio ((m : ℝ) - 1 / 2) ∪ Ioi ((m : ℝ) + 1 / 2)) := by
      ext P; simp only [S, mem_ofPred_eq, mem_preimage, mem_union, mem_Iio, mem_Ioi]
      constructor
      · intro hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; have : (Module.finrank ℝ P.dir : ℝ) + 1 ≤ m := by exact_mod_cast hlt
          linarith
        · right; have : (m : ℝ) + 1 ≤ Module.finrank ℝ P.dir := by exact_mod_cast hgt
          linarith
      · rintro (hlt | hgt) hEq
        · rw [hEq] at hlt; linarith
        · rw [hEq] at hgt; linarith
    have hEq3 : S = (fun P : Plane n M => (Module.finrank ℝ P.dir : ℝ)) ⁻¹'
        (Iic ((m : ℝ) - 1 / 2) ∪ Ici ((m : ℝ) + 1 / 2)) := by
      ext P; simp only [S, mem_ofPred_eq, mem_preimage, mem_union, mem_Iic, mem_Ici]
      constructor
      · intro hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; have : (Module.finrank ℝ P.dir : ℝ) + 1 ≤ m := by exact_mod_cast hlt
          linarith
        · right; have : (m : ℝ) + 1 ≤ Module.finrank ℝ P.dir := by exact_mod_cast hgt
          linarith
      · rintro (hle | hge) hEq
        · rw [hEq] at hle; linarith
        · rw [hEq] at hge; linarith
    refine ⟨?_, ?_⟩
    · rw [hEq3]; exact (isClosed_Iic.union isClosed_Ici).preimage continuous_plane_finrank
    · rw [hEq2]; exact (isOpen_Iio.union isOpen_Ioi).preimage continuous_plane_finrank
  classical
  have hind_cont : Continuous (S.indicator (fun _ : Plane n M => (1 : ℝ))) := by
    rw [continuous_def]
    intro U hU
    by_cases h0 : (0 : ℝ) ∈ U <;> by_cases h1 : (1 : ℝ) ∈ U
    · convert isOpen_univ; ext P; by_cases hP : P ∈ S <;> simp [hP, h0, h1]
    · convert hS_clopen.isClosed.isOpen_compl; ext P; by_cases hP : P ∈ S <;> simp [hP, h0, h1]
    · convert hS_clopen.isOpen; ext P; by_cases hP : P ∈ S <;> simp [hP, h0, h1]
    · convert isOpen_empty; ext P; by_cases hP : P ∈ S <;> simp [hP, h0, h1]
  let φ : BoundedContinuousFunction (Plane n M) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨S.indicator (fun _ => (1 : ℝ)), hind_cont⟩
  have hlim_φ := hlim φ
  have hV0 : ∀ j, ∫ P, φ P ∂(V j) = 0 := fun j => by
    have h1 : ∀ᵐ P ∂(V j), φ P = 0 := by
      have hmem : ∀ᵐ P ∂(V j), P ∉ S := by
        rw [ae_iff]; simpa [Set.compl_def] using (hV j).2
      filter_upwards [hmem] with P hP
      change S.indicator (fun _ => (1 : ℝ)) P = 0
      exact Set.indicator_of_notMem hP _
    exact integral_eq_zero_of_ae h1
  have hW_int : ∫ P, φ P ∂W = 0 := by
    have hconst : Tendsto (fun j => ∫ P, φ P ∂(V j)) atTop (𝓝 0) := by
      simp_rw [hV0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim_φ hconst
  have hWS : ∫ P, φ P ∂W = W.real S := by
    change ∫ P, S.indicator (fun _ => (1 : ℝ)) P ∂W = W.real S
    rw [integral_indicator hS_clopen.isOpen.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  rw [hWS, measureReal_def] at hW_int
  have hWS_ne_top : W S ≠ ⊤ := ne_top_of_le_ne_top hW_fin (measure_mono (subset_univ S))
  exact (ENNReal.toReal_eq_zero_iff (W S)).1 hW_int |>.resolve_right hWS_ne_top

/-- Weak-* closedness of `IsStationaryIn g U`. -/
theorem isStationaryIn_of_varifoldTendsto {g : SymTensor n M} (hg : g ∈ Met n M) {U : Set M}
    {V : ℕ → Measure (Plane n M)} {W : Measure (Plane n M)}
    (hlim : VarifoldTendsto V W) (hW_fin : W univ ≠ ⊤)
    (hV_fin : ∀ j, (V j) univ ≠ ⊤) (hV_stat : ∀ j, IsStationaryIn g U (V j)) :
    IsStationaryIn g U W := by
  intro Φ K hΦ hΦ0 hK hKU hsupp
  obtain ⟨_, _, J₁, _, _, _, hJ₁_cont, _, hexp⟩ := planeJacobian_C2_expansion g hg Φ hΦ hΦ0
  have hW_d := (hexp W hW_fin).1
  have hV_zero : ∀ j, ∫ P, J₁ P ∂(V j) = 0 := fun j =>
    ((hexp (V j) (hV_fin j)).1).unique (hV_stat j Φ K hΦ hΦ0 hK hKU hsupp)
  have hW_zero : ∫ P, J₁ P ∂W = 0 := by
    have h1 := hlim (BoundedContinuousFunction.mkOfCompact ⟨J₁, hJ₁_cont⟩)
    have h2 : Tendsto (fun j => ∫ P, J₁ P ∂(V j)) atTop (𝓝 0) := by
      simp_rw [hV_zero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  rwa [hW_zero] at hW_d

/-- Weak-* closedness of `IsStationary g`. -/
theorem isStationary_of_varifoldTendsto {g : SymTensor n M} (hg : g ∈ Met n M)
    {V : ℕ → Measure (Plane n M)} {W : Measure (Plane n M)}
    (hlim : VarifoldTendsto V W) (hW_fin : W univ ≠ ⊤)
    (hV_stat : ∀ j, IsStationary g (V j)) :
    IsStationary g W := by
  refine ⟨hW_fin, fun Φ hΦ hΦ0 => ?_⟩
  obtain ⟨_, _, J₁, _, _, _, hJ₁_cont, _, hexp⟩ := planeJacobian_C2_expansion g hg Φ hΦ hΦ0
  have hW_d := (hexp W hW_fin).1
  have hV_zero : ∀ j, ∫ P, J₁ P ∂(V j) = 0 := fun j =>
    ((hexp (V j) (hV_stat j).1).1).unique ((hV_stat j).2 Φ hΦ hΦ0)
  have hW_zero : ∫ P, J₁ P ∂W = 0 := by
    have h1 := hlim (BoundedContinuousFunction.mkOfCompact ⟨J₁, hJ₁_cont⟩)
    have h2 : Tendsto (fun j => ∫ P, J₁ P ∂(V j)) atTop (𝓝 0) := by
      simp_rw [hV_zero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  rwa [hW_zero] at hW_d

/-- Weak-* closedness of `IsStableIn g U`. -/
theorem isStableIn_of_varifoldTendsto {g : SymTensor n M} (hg : g ∈ Met n M) {U : Set M}
    {V : ℕ → Measure (Plane n M)} {W : Measure (Plane n M)}
    (hlim : VarifoldTendsto V W) (hW_fin : W univ ≠ ⊤)
    (hV_fin : ∀ j, (V j) univ ≠ ⊤) (hV_stab : ∀ j, IsStableIn g U (V j)) :
    IsStableIn g U W := by
  refine ⟨isStationaryIn_of_varifoldTendsto hg hlim hW_fin hV_fin fun j => (hV_stab j).1, ?_⟩
  intro Φ K hΦ hΦ0 hK hKU hsupp
  obtain ⟨_, _, _, J₂, _, _, _, hJ₂_cont, hexp⟩ := planeJacobian_C2_expansion g hg Φ hΦ hΦ0
  have hW_d2 := (hexp W hW_fin).2.1
  have hV_nn : ∀ j, 0 ≤ ∫ P, J₂ P ∂(V j) := fun j => by
    obtain ⟨d₂, hd₂0, hd₂⟩ := (hV_stab j).2 Φ K hΦ hΦ0 hK hKU hsupp
    have hEq := ((hexp (V j) (hV_fin j)).2.1).unique hd₂
    linarith
  have hW_nn : 0 ≤ ∫ P, J₂ P ∂W :=
    ge_of_tendsto (hlim (BoundedContinuousFunction.mkOfCompact ⟨J₂, hJ₂_cont⟩)) (Eventually.of_forall hV_nn)
  exact ⟨∫ P, J₂ P ∂W, hW_nn, hW_d2⟩

/-- Equivalence between `IsStationary g V` and `V univ ≠ ⊤ ∧ IsStationaryIn g univ V`. -/
theorem isStationary_iff_isStationaryIn_univ (g : SymTensor n M) (V : Measure (Plane n M)) :
    IsStationary g V ↔ V univ ≠ ⊤ ∧ IsStationaryIn g univ V := by
  constructor
  · rintro ⟨hfin, hstat⟩
    exact ⟨hfin, fun Φ _ hΦ hΦ0 _ _ _ => hstat Φ hΦ hΦ0⟩
  · rintro ⟨hfin, hstat⟩
    exact ⟨hfin, fun Φ hΦ hΦ0 => hstat Φ univ hΦ hΦ0 isCompact_univ Subset.rfl fun _ _ h => (h (mem_univ _)).elim⟩

end MinimalEquidistribution
