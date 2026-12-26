/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.CycleAlgebra
public import MinimalEquidistribution.Proofs.RiemDist
public import DistinctAreas.Geometry.PlaneTrace
public import DistinctAreas.Width.Comparison
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Mod-2 Cycle Addition (`AddCommGroup (Mod2Cycle m M)`) and Mass of Disjoint Sums

We prove that mod-2 integral `m`-cycles `Mod2Cycle m M` form a mod-2 abelian group under
`S + T = S Δ T` (with `S + S = 0`, `-S = S`), and that `IsMod2Boundary` is closed under addition
and implies `IsMod2Cycle`:
1. **`ambientMetric`:** the Euclidean pullback metric `g_amb(x)(v, w) = ⟨de(x) v, de(x) w⟩`
   belongs to `Met n M`.
2. **`abs_alternating_le_opNorm_mul_sqrt_det`:** for any continuous alternating `k`-form `f` on
   `Eu N'` and `v : Fin k → Eu N'`, `|f v| ≤ ‖f‖ * √(det (⟨v_i, v_j⟩))`.
3. **`IntRectCurrent.eval_add`:** `(I₁.add I₂).eval η = I₁.eval η + I₂.eval η` for every
   smooth compactly supported test form `η : TestForm A.N k`.
4. **`hausdorffArea_image_c1Piece_le`:** for any `C¹` piece `(F, K)` and metric `g ∈ Met n M`,
   `hausdorffArea (riemDist g) k (F '' K) ≤ 2^(k + 1) * (pieceVarifold g F K) univ`.
5. **`RepresentsMod2.add`:** if `I₁` represents `T₁` and `I₂` represents `T₂`, then `I₁.add I₂`
   represents `T₁ + T₂`.
6. **`AddCommGroup (Mod2Cycle m M)`**, **`IsMod2Boundary.add`**, **`IsMod2Boundary.isMod2Cycle`**,
   and **`Mod2Cycle.mass_add_sum_disjoint`**.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal symmDiff RealInnerProductSpace Matrix
open MeasureTheory Set Filter Bundle

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Part 1: Ambient pullback Riemannian metric `ambientMetric` -/

set_option maxHeartbeats 600000 in
/-- The smooth Riemannian metric on `M` induced by pulling back the Euclidean inner product
along an ambient embedding `A : Ambient M`. -/
noncomputable def ambientMetric (A : Ambient M) : SymTensor n M :=
  let Γ : (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ :=
    fun x => ((innerSL ℝ : Eu A.N →L[ℝ] Eu A.N →L[ℝ] ℝ).bilinearComp (A.de x) (A.de x) : Bil n)
  have hsmooth : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Bil n)) ∞
      (fun x : M => TotalSpace.mk' (Bil n)
        (E := fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y →L[ℝ] ℝ)
        x (Γ x)) := by
    have hprod : ContMDiff (𝓘(ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, Bil n)) ∞
        (fun z : ℝ × M => TotalSpace.mk' (Bil n)
          (E := fun y : M => TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y →L[ℝ] ℝ)
          z.2 (Γ z.2)) := by
      rw [contMDiff_section_iff (fun _ => Γ)]
      intro p
      let φ := chartAt (Eu n) p
      have hopen : IsOpen φ.target := φ.open_target
      have heφ : ContDiffOn ℝ ∞ (A.e.1 ∘ φ.symm) φ.target := by
        have h1 : ContMDiffOn (𝓡 n) (𝓡 A.N) ∞ (A.e.1 ∘ φ.symm) φ.target :=
          A.e.2.1.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 n))
        exact (contMDiffOn_iff_contDiffOn (f := A.e.1 ∘ φ.symm)).1 h1
      have hL : ContDiffOn ℝ ∞ (fderiv ℝ (A.e.1 ∘ φ.symm)) φ.target := by
        have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ (A.e.1 ∘ φ.symm) φ.target) φ.target :=
          heφ.fderivWithin hopen.uniqueDiffOn (by simp)
        exact h1.congr fun y hy => (fderivWithin_of_isOpen hopen hy).symm
      have hbil : ContDiffOn ℝ ∞
          (fun y : Eu n => ((innerSL ℝ : Eu A.N →L[ℝ] Eu A.N →L[ℝ] ℝ).bilinearComp
            (fderiv ℝ (A.e.1 ∘ φ.symm) y) (fderiv ℝ (A.e.1 ∘ φ.symm) y) : Bil n)) φ.target := by
        rw [contDiffOn_clm_apply]
        intro v
        rw [contDiffOn_clm_apply]
        intro w
        have h1 : ContDiffOn ℝ ∞ (fun y : Eu n => fderiv ℝ (A.e.1 ∘ φ.symm) y v) φ.target :=
          hL.clm_apply contDiffOn_const
        have h2 : ContDiffOn ℝ ∞ (fun y : Eu n => fderiv ℝ (A.e.1 ∘ φ.symm) y w) φ.target :=
          hL.clm_apply contDiffOn_const
        exact h1.inner ℝ h2
      have hEq : ∀ z ∈ (univ : Set ℝ) ×ˢ φ.target,
          pull (chartD p z.2) (Γ (φ.symm z.2)) =
            ((innerSL ℝ : Eu A.N →L[ℝ] Eu A.N →L[ℝ] ℝ).bilinearComp
              (fderiv ℝ (A.e.1 ∘ φ.symm) z.2) (fderiv ℝ (A.e.1 ∘ φ.symm) z.2) : Bil n) := by
        intro z hz
        have hy : z.2 ∈ φ.target := hz.2
        have hcd : A.de (φ.symm z.2) ∘L chartD p z.2 = fderiv ℝ (A.e.1 ∘ φ.symm) z.2 := by
          have hmd1 : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 (φ.symm z.2) :=
            A.e.2.1.mdifferentiableAt (by simp)
          have hmd2 : MDifferentiableAt (𝓡 n) (𝓡 n) φ.symm z.2 :=
            (contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) |>.contMDiffAt (hopen.mem_nhds hy)).mdifferentiableAt (by simp)
          have hcomp := mfderiv_comp (I := 𝓡 n) (I' := 𝓡 n) (I'' := 𝓡 A.N) z.2 hmd1 hmd2
          have hdiff : DifferentiableAt ℝ (A.e.1 ∘ φ.symm) z.2 :=
            (heφ.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by simp)
          rw [← mfderiv_eu hdiff, hcomp]
          rfl
        apply ContinuousLinearMap.ext; intro v
        apply ContinuousLinearMap.ext; intro w
        simp only [pull_apply, Γ, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
        have hv : A.de (φ.symm z.2) (chartD p z.2 v) = fderiv ℝ (A.e.1 ∘ φ.symm) z.2 v :=
          congrArg (fun L => L v) hcd
        have hw : A.de (φ.symm z.2) (chartD p z.2 w) = fderiv ℝ (A.e.1 ∘ φ.symm) z.2 w :=
          congrArg (fun L => L w) hcd
        rw [hv, hw]
      exact (hbil.comp contDiffOn_snd fun _ hz => hz.2).congr hEq
    exact hprod.comp (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)
  ⟨⟨Γ, hsmooth⟩, fun x v w => by
    change inner ℝ (A.de x v) (A.de x w) = inner ℝ (A.de x w) (A.de x v)
    exact real_inner_comm _ _⟩

theorem ambientMetric_apply (A : Ambient M) (x : M) (v w : TangentSpace (𝓡 n) x) :
    (ambientMetric A).1 x v w = inner ℝ (A.de x v) (A.de x w) := rfl

theorem ambientMetric_mem_Met (A : Ambient M) : ambientMetric A ∈ Met n M := by
  intro x v hv
  rw [ambientMetric_apply, real_inner_self_eq_norm_sq]
  have hne : A.de x v ≠ 0 := fun h0 => hv (A.e.2.2.2 x (by change A.de x v = A.de x 0; rw [h0, map_zero]))
  exact sq_pos_of_pos (norm_pos_iff.2 hne)

/-! ### Part 2: Alternating-form Gram-determinant bound -/

/-- For any continuous alternating `k`-form `f` on `Eu N'` and vectors `v : Fin k → Eu N'`,
`|f v| ≤ ‖f‖ * √(det (⟨v i, v j⟩))`. -/
theorem abs_alternating_le_opNorm_mul_sqrt_det {k N' : ℕ}
    (f : Eu N' [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → Eu N') :
    |f v| ≤ ‖f‖ * √(Matrix.det (Matrix.of (fun i j : Fin k => inner ℝ (v i) (v j)))) := by
  by_cases hli : LinearIndependent ℝ v
  · let W : Submodule ℝ (Eu N') := Submodule.span ℝ (Set.range v)
    let bv : Module.Basis (Fin k) ℝ W := Module.Basis.span hli
    have hfin : Module.finrank ℝ W = k := by
      rw [Module.finrank_eq_card_basis bv, Fintype.card_fin]
    let u : OrthonormalBasis (Fin k) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hfin)
    let fW : W [⋀^Fin k]→ₗ[ℝ] ℝ := f.toAlternatingMap.compLinearMap W.subtype
    let vw : Fin k → W := fun i => ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hdet_eq : f v = f (fun i => (u i : Eu N')) * Matrix.det (u.toBasis.toMatrix vw) := by
      have h1 := congrArg (fun g : W [⋀^Fin k]→ₗ[ℝ] ℝ => g vw)
        (AlternatingMap.eq_smul_basis_det u.toBasis fW)
      simpa [fW, vw, Module.Basis.det_apply, smul_eq_mul] using h1
    let A : Matrix (Fin k) (Fin k) ℝ := u.toBasis.toMatrix vw
    have hgram : Aᵀ * A = Matrix.of (fun i j : Fin k => inner ℝ (v i) (v j)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, A]
      have hrepr : ∀ (l : Fin k) (r : Fin k), u.toBasis.toMatrix vw r l = inner ℝ (u r) (vw l) := fun l r => by
        rw [Module.Basis.toMatrix_apply, u.coe_toBasis_repr_apply, u.repr_apply_apply]
      simp_rw [hrepr]
      have hinner : ∑ r : Fin k, inner ℝ (u r) (vw i) * inner ℝ (u r) (vw j) = inner ℝ (vw i) (vw j) := by
        have h1 := u.sum_inner_mul_inner (vw i) (vw j)
        simpa [real_inner_comm] using h1
      exact hinner
    have hdet_sq : (Matrix.det A) ^ 2 = Matrix.det (Matrix.of (fun i j : Fin k => inner ℝ (v i) (v j))) := by
      calc (Matrix.det A) ^ 2 = Matrix.det Aᵀ * Matrix.det A := by rw [sq, Matrix.det_transpose]
        _ = Matrix.det (Aᵀ * A) := (Matrix.det_mul Aᵀ A).symm
        _ = Matrix.det (Matrix.of (fun i j : Fin k => inner ℝ (v i) (v j))) := by rw [hgram]
    have habs_det : |Matrix.det A| = √(Matrix.det (Matrix.of (fun i j : Fin k => inner ℝ (v i) (v j)))) := by
      rw [← hdet_sq, Real.sqrt_sq_eq_abs]
    have hfu : |f (fun i => (u i : Eu N'))| ≤ ‖f‖ := by
      have h1 := f.le_opNorm (fun i => (u i : Eu N'))
      have hprod : ∏ i : Fin k, ‖(u i : Eu N')‖ = 1 :=
        Finset.prod_eq_one fun i _ => u.orthonormal.1 i
      simpa [Real.norm_eq_abs, hprod] using h1
    rw [hdet_eq, abs_mul, habs_det]
    exact mul_le_mul_of_nonneg_right hfu (Real.sqrt_nonneg _)
  · have hfv : f v = 0 := by
      rw [Fintype.linearIndependent_iff] at hli
      push Not at hli
      obtain ⟨c, hc_sum, i₀, hi₀⟩ := hli
      have hv_eq : v i₀ = ∑ j ∈ Finset.univ.erase i₀, (-(c j) / c i₀) • v j := by
        have h1 : c i₀ • v i₀ + ∑ j ∈ Finset.univ.erase i₀, c j • v j = 0 := by
          rw [Finset.add_sum_erase Finset.univ (fun j => c j • v j) (Finset.mem_univ i₀)]
          exact hc_sum
        have h2 : c i₀ • v i₀ = ∑ j ∈ Finset.univ.erase i₀, (-(c j)) • v j := by
          rw [eq_neg_of_add_eq_zero_left h1, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [neg_smul]
        have h3 := congrArg ((c i₀)⁻¹ • ·) h2
        rw [inv_smul_smul₀ hi₀, Finset.smul_sum] at h3
        rw [h3]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, div_eq_inv_mul]
      have hupd : v = Function.update v i₀ (∑ j ∈ Finset.univ.erase i₀, (-(c j) / c i₀) • v j) := by
        rw [← hv_eq, Function.update_eq_self]
      rw [hupd]
      change f.toAlternatingMap (Function.update v i₀ _) = 0
      rw [f.toAlternatingMap.map_update_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [f.toAlternatingMap.map_update_smul]
      have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      have h0 : f.toAlternatingMap (Function.update v i₀ (v j)) = 0 :=
        f.toAlternatingMap.map_eq_zero_of_eq _ (i := i₀) (j := j)
          (by rw [Function.update_self, Function.update_of_ne hne]) hne.symm
      rw [h0, smul_zero]
    rw [hfv, abs_zero]
    exact mul_nonneg (norm_nonneg f) (Real.sqrt_nonneg _)

/-! ### Part 3: Additivity of `IntRectCurrent.eval` on `TestForm` -/

/-- For any `I : IntRectCurrent A k` and test form `η : TestForm A.N k`, the series defining
`I.eval η.1` is summable. -/
theorem IntRectCurrent.summable_eval {k : ℕ} (I : IntRectCurrent (canonicalAmbient M) k)
    (η : TestForm (canonicalAmbient M).N k) :
    Summable fun j : ℕ => (I.θ j : ℝ) * ∫ y in I.K j,
      η.1 ((canonicalAmbient M).e.1 (I.F j y)) (fun i =>
        mfderiv (𝓡 k) (𝓡 (canonicalAmbient M).N) ((canonicalAmbient M).e.1 ∘ I.F j) y
          (EuclideanSpace.single i (1 : ℝ))) := by
  let A := canonicalAmbient M
  let g := ambientMetric A
  have hg : g ∈ Met n M := ambientMetric_mem_Met A
  obtain ⟨C_η, hCη⟩ := η.2.1.continuous.bounded_above_of_compact_support η.2.2
  let M_η : ℝ := max C_η 0
  have hMη_nn : 0 ≤ M_η := le_max_right _ _
  have hη_bd : ∀ z, ‖η.1 z‖ ≤ M_η := fun z => (hCη z).trans (le_max_left _ _)
  have hterm_le : ∀ j : ℕ, ‖(I.θ j : ℝ) * ∫ y in I.K j,
      η.1 (A.e.1 (I.F j y)) (fun i =>
        mfderiv (𝓡 k) (𝓡 A.N) (A.e.1 ∘ I.F j) y (EuclideanSpace.single i (1 : ℝ)))‖ ≤
      M_η * ((Int.natAbs (I.θ j) : ℝ≥0∞) * (pieceVarifold g (I.F j) (I.K j)) univ).toReal := by
    intro j
    by_cases hθ0 : I.θ j = 0
    · simp [hθ0]
    · rcases I.piece j with ⟨hKm, _, _, O, hO, hclO, _, hC1, _⟩
      have hKsubO : I.K j ⊆ O := subset_closure.trans hclO
      have hpt_bd : ∀ y ∈ I.K j, ‖η.1 (A.e.1 (I.F j y)) (fun i =>
          mfderiv (𝓡 k) (𝓡 A.N) (A.e.1 ∘ I.F j) y (EuclideanSpace.single i (1 : ℝ)))‖ ≤
          M_η * areaDensity g (I.F j) y := by
        intro y hy
        rw [Real.norm_eq_abs]
        let w : Fin k → TangentSpace (𝓡 n) (I.F j y) := fun i =>
          mfderiv (𝓡 k) (𝓡 n) (I.F j) y (EuclideanSpace.single i (1 : ℝ))
        have hcomp_v : ∀ i : Fin k, mfderiv (𝓡 k) (𝓡 A.N) (A.e.1 ∘ I.F j) y (EuclideanSpace.single i (1 : ℝ)) =
            A.de (I.F j y) (w i) := fun i => by
          have hdy : MDifferentiableAt (𝓡 k) (𝓡 n) (I.F j) y :=
            (hC1.contMDiffAt (hO.mem_nhds (hKsubO hy))).mdifferentiableAt (by simp)
          have hde : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 (I.F j y) := A.e.2.1.mdifferentiableAt (by simp)
          rw [mfderiv_comp y hde hdy]; rfl
        simp_rw [hcomp_v]
        have halt := abs_alternating_le_opNorm_mul_sqrt_det (η.1 (A.e.1 (I.F j y)))
          (fun i => A.de (I.F j y) (w i))
        have hgram_eq : Matrix.of (fun i l : Fin k => inner ℝ (A.de (I.F j y) (w i)) (A.de (I.F j y) (w l))) =
            gram g (I.F j y) w := by
          ext i l; exact (ambientMetric_apply A _ _ _).symm
        rw [hgram_eq] at halt
        exact halt.trans (mul_le_mul_of_nonneg_right (hη_bd _) (Real.sqrt_nonneg _))
      have h1 : (1 : ℝ≥0∞) ≤ (Int.natAbs (I.θ j) : ℝ≥0∞) := by
        exact_mod_cast Int.natAbs_pos.2 hθ0
      have hpf : (pieceVarifold g (I.F j) (I.K j)) univ ≠ ⊤ :=
        ne_top_of_le_ne_top (ne_top_of_le_ne_top (I.finite g hg) (ENNReal.le_tsum j))
          (by calc (pieceVarifold g (I.F j) (I.K j)) univ
                = 1 * (pieceVarifold g (I.F j) (I.K j)) univ := (one_mul _).symm
              _ ≤ (Int.natAbs (I.θ j) : ℝ≥0∞) * (pieceVarifold g (I.F j) (I.K j)) univ := by gcongr)
      have hEq_pv : (pieceVarifold g (I.F j) (I.K j)) univ =
          ∫⁻ y in I.K j, ENNReal.ofReal (areaDensity g (I.F j) y) := by
        change (Measure.map (tangentPlaneMap (I.F j))
          ((volume.restrict (I.K j)).withDensity fun y => ENNReal.ofReal (areaDensity g (I.F j) y))) univ = _
        rw [Measure.map_apply_of_aemeasurable ((I.piece j).aemeasurable_tangentPlaneMap g)
          MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ]
      have hnn_ad : ∀ y, 0 ≤ areaDensity g (I.F j) y := fun _ => Real.sqrt_nonneg _
      have hint_ad : Integrable (fun y => areaDensity g (I.F j) y) (volume.restrict (I.K j)) := by
        have hcont_ad : ContinuousOn (areaDensity g (I.F j)) O :=
          continuousOn_areaDensity_of_C1 g hO hC1
        have hmeas_ad : AEStronglyMeasurable (areaDensity g (I.F j)) (volume.restrict (I.K j)) :=
          (hcont_ad.mono hKsubO).aestronglyMeasurable hKm
        refine ⟨hmeas_ad, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn_ad), ← hEq_pv]
        exact hpf.lt_top
      have hint_eq : ∫ y in I.K j, areaDensity g (I.F j) y =
          ((pieceVarifold g (I.F j) (I.K j)) univ).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn_ad)
          hint_ad.aestronglyMeasurable, hEq_pv]
      have hnorm_int : ‖∫ y in I.K j, η.1 (A.e.1 (I.F j y)) (fun i =>
          mfderiv (𝓡 k) (𝓡 A.N) (A.e.1 ∘ I.F j) y (EuclideanSpace.single i (1 : ℝ)))‖ ≤
          M_η * ((pieceVarifold g (I.F j) (I.K j)) univ).toReal := by
        calc ‖∫ y in I.K j, _‖
            ≤ ∫ y in I.K j, ‖η.1 (A.e.1 (I.F j y)) (fun i =>
                mfderiv (𝓡 k) (𝓡 A.N) (A.e.1 ∘ I.F j) y (EuclideanSpace.single i (1 : ℝ)))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ y in I.K j, M_η * areaDensity g (I.F j) y := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (hint_ad.const_mul M_η) ?_
              filter_upwards [ae_restrict_mem hKm] with y hy using hpt_bd y hy
          _ = M_η * ((pieceVarifold g (I.F j) (I.K j)) univ).toReal := by
              rw [integral_const_mul, hint_eq]
      rw [norm_mul, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
        ENNReal.toReal_mul, ENNReal.toReal_natCast]
      calc ((Int.natAbs (I.θ j) : ℕ) : ℝ) * ‖∫ y in I.K j, _‖
          ≤ ((Int.natAbs (I.θ j) : ℕ) : ℝ) * (M_η * ((pieceVarifold g (I.F j) (I.K j)) univ).toReal) :=
            mul_le_mul_of_nonneg_left hnorm_int (Nat.cast_nonneg _)
        _ = M_η * (((Int.natAbs (I.θ j) : ℕ) : ℝ) * ((pieceVarifold g (I.F j) (I.K j)) univ).toReal) := by
            ring
  have hsum_dom : Summable fun j : ℕ =>
      M_η * ((Int.natAbs (I.θ j) : ℝ≥0∞) * (pieceVarifold g (I.F j) (I.K j)) univ).toReal :=
    (ENNReal.summable_toReal (I.finite g hg)).mul_left M_η
  exact Summable.of_norm_bounded hsum_dom hterm_le

/-- Additivity of `IntRectCurrent.eval` on test forms. -/
theorem IntRectCurrent.eval_add {k : ℕ} (I₁ I₂ : IntRectCurrent (canonicalAmbient M) k)
    (η : TestForm (canonicalAmbient M).N k) :
    (I₁.add I₂).eval η.1 = I₁.eval η.1 + I₂.eval η.1 := by
  let A := canonicalAmbient M
  let a : ℕ → ℝ := fun j => (I₁.θ j : ℝ) * ∫ y in I₁.K j,
    η.1 (A.e.1 (I₁.F j y)) (fun i =>
      mfderiv (𝓡 k) (𝓡 A.N) (A.e.1 ∘ I₁.F j) y (EuclideanSpace.single i (1 : ℝ)))
  let b : ℕ → ℝ := fun j => (I₂.θ j : ℝ) * ∫ y in I₂.K j,
    η.1 (A.e.1 (I₂.F j y)) (fun i =>
      mfderiv (𝓡 k) (𝓡 A.N) (A.e.1 ∘ I₂.F j) y (EuclideanSpace.single i (1 : ℝ)))
  have ha : Summable a := I₁.summable_eval η
  have hb : Summable b := I₂.summable_eval η
  let c : ℕ → ℝ := fun j => if j % 2 = 0 then a (j / 2) else b (j / 2)
  have hterm : ∀ j : ℕ, ((I₁.add I₂).θ j : ℝ) * ∫ y in (I₁.add I₂).K j,
      η.1 (A.e.1 ((I₁.add I₂).F j y)) (fun i =>
        mfderiv (𝓡 k) (𝓡 A.N) (A.e.1 ∘ (I₁.add I₂).F j) y (EuclideanSpace.single i (1 : ℝ))) = c j := fun j => by
    by_cases hmod : j % 2 = 0
    · have hF : (I₁.add I₂).F j = I₁.F (j / 2) := by simp [IntRectCurrent.add, hmod]
      have hK : (I₁.add I₂).K j = I₁.K (j / 2) := by simp [IntRectCurrent.add, hmod]
      have hθ : (I₁.add I₂).θ j = I₁.θ (j / 2) := by simp [IntRectCurrent.add, hmod]
      rw [hF, hK, hθ]; simp [c, a, hmod]
    · have hF : (I₁.add I₂).F j = I₂.F (j / 2) := by simp [IntRectCurrent.add, hmod]
      have hK : (I₁.add I₂).K j = I₂.K (j / 2) := by simp [IntRectCurrent.add, hmod]
      have hθ : (I₁.add I₂).θ j = I₂.θ (j / 2) := by simp [IntRectCurrent.add, hmod]
      rw [hF, hK, hθ]; simp [c, b, hmod]
  change ∑' j, _ = (∑' j, a j) + ∑' j, b j
  have htsum_eq : (∑' j : ℕ, ((I₁.add I₂).θ j : ℝ) * ∫ y in (I₁.add I₂).K j,
      η.1 (A.e.1 ((I₁.add I₂).F j y)) (fun i =>
        mfderiv (𝓡 k) (𝓡 A.N) (A.e.1 ∘ (I₁.add I₂).F j) y (EuclideanSpace.single i (1 : ℝ)))) =
      ∑' j : ℕ, c j := tsum_congr hterm
  rw [htsum_eq]
  have hc_even : Summable fun i : ℕ => c (2 * i) := by
    refine ha.congr fun i => ?_
    have h1 : (2 * i) % 2 = 0 := by omega
    have h2 : (2 * i) / 2 = i := by omega
    simp [c, h1, h2]
  have hc_odd : Summable fun i : ℕ => c (2 * i + 1) := by
    refine hb.congr fun i => ?_
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp [c, h1, h2]
  have hsplit := tsum_even_add_odd hc_even hc_odd
  rw [← hsplit]
  congr 1
  · refine tsum_congr fun i => ?_
    have h1 : (2 * i) % 2 = 0 := by omega
    have h2 : (2 * i) / 2 = i := by omega
    simp [c, h1, h2]
  · refine tsum_congr fun i => ?_
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp [c, h1, h2]

/-! ### Part 4: Hausdorff area bound for `C¹` pieces and `RepresentsMod2.add` -/

theorem hausdorffArea_empty {X : Type} (d : X → X → ℝ≥0∞) (k : ℕ) :
    hausdorffArea d k ∅ = 0 := by
  unfold hausdorffArea
  have h0 : ⨆ (r : ℝ≥0∞) (_ : 0 < r), ⨅ (t : ℕ → Set X) (_ : ∅ ⊆ ⋃ i, t i)
      (_ : ∀ i, setDiam d (t i) ≤ r), ∑' i, ⨆ _ : (t i).Nonempty, setDiam d (t i) ^ k = 0 := by
    refine le_antisymm (iSup₂_le fun r _ => ?_) bot_le
    refine iInf_le_of_le (fun _ => ∅) (iInf_le_of_le (empty_subset _) (iInf_le_of_le ?_ ?_))
    · intro _; simp [setDiam]
    · simp
  rw [h0, mul_zero]

/-- Countable subadditivity of `hausdorffArea`. -/
theorem hausdorffArea_iUnion_le {X : Type} (d : X → X → ℝ≥0∞) (k : ℕ) (S : ℕ → Set X) :
    hausdorffArea d k (⋃ j, S j) ≤ ∑' j, hausdorffArea d k (S j) := by
  let c : ℝ≥0∞ := Measure.addHaarScalarFactor (volume : Measure (Eu k)) (Measure.hausdorffMeasure k)
  change c * _ ≤ ∑' j, c * _
  rw [ENNReal.tsum_mul_left]
  gcongr
  refine iSup₂_le fun r hr => ?_
  have hstep : ∀ j : ℕ, ⨅ (t : ℕ → Set X) (_ : S j ⊆ ⋃ i, t i) (_ : ∀ i, setDiam d (t i) ≤ r),
      ∑' i, ⨆ _ : (t i).Nonempty, setDiam d (t i) ^ k ≤
      ⨆ (r' : ℝ≥0∞) (_ : 0 < r'),
        ⨅ (t : ℕ → Set X) (_ : S j ⊆ ⋃ i, t i) (_ : ∀ i, setDiam d (t i) ≤ r'),
          ∑' i, ⨆ _ : (t i).Nonempty, setDiam d (t i) ^ k := fun j =>
    le_iSup₂ (f := fun r' (_ : 0 < r') =>
      ⨅ (t : ℕ → Set X) (_ : S j ⊆ ⋃ i, t i) (_ : ∀ i, setDiam d (t i) ≤ r'),
        ∑' i, ⨆ _ : (t i).Nonempty, setDiam d (t i) ^ k) r hr
  refine le_trans ?_ (ENNReal.tsum_le_tsum hstep)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  have hfin_j : ∀ j : ℕ, (⨅ (t : ℕ → Set X) (_ : S j ⊆ ⋃ i, t i) (_ : ∀ i, setDiam d (t i) ≤ r),
      ∑' i, ⨆ _ : (t i).Nonempty, setDiam d (t i) ^ k) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top hfin.ne (ENNReal.le_tsum (f := fun a =>
      ⨅ (t : ℕ → Set X) (_ : S a ⊆ ⋃ i, t i) (_ : ∀ i, setDiam d (t i) ≤ r),
        ∑' i, ⨆ _ : (t i).Nonempty, setDiam d (t i) ^ k) j)
  have hpick : ∀ j : ℕ, ∃ t : ℕ → Set X, (S j ⊆ ⋃ i, t i) ∧ (∀ i, setDiam d (t i) ≤ r) ∧
      (∑' i, ⨆ _ : (t i).Nonempty, setDiam d (t i) ^ k) ≤
        (⨅ (t' : ℕ → Set X) (_ : S j ⊆ ⋃ i, t' i) (_ : ∀ i, setDiam d (t' i) ≤ r),
          ∑' i, ⨆ _ : (t' i).Nonempty, setDiam d (t' i) ^ k) + (ε : ℝ≥0∞) / 2 ^ (j + 1) := by
    intro j
    have hpos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 ^ (j + 1) :=
      ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    have hlt : (⨅ (t' : ℕ → Set X) (_ : S j ⊆ ⋃ i, t' i) (_ : ∀ i, setDiam d (t' i) ≤ r),
        ∑' i, ⨆ _ : (t' i).Nonempty, setDiam d (t' i) ^ k) <
        (⨅ (t' : ℕ → Set X) (_ : S j ⊆ ⋃ i, t' i) (_ : ∀ i, setDiam d (t' i) ≤ r),
          ∑' i, ⨆ _ : (t' i).Nonempty, setDiam d (t' i) ^ k) + (ε : ℝ≥0∞) / 2 ^ (j + 1) :=
      ENNReal.lt_add_right (hfin_j j) hpos.ne'
    obtain ⟨t, ht⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hcov, ht⟩ := iInf_lt_iff.1 ht
    obtain ⟨hdiam, hle⟩ := iInf_lt_iff.1 ht
    exact ⟨t, hcov, hdiam, hle.le⟩
  choose t ht_cov ht_diam ht_le using hpick
  let e := Nat.pairEquiv
  let T : ℕ → Set X := fun m => t (e.symm m).1 (e.symm m).2
  have hT_cov : (⋃ j, S j) ⊆ ⋃ m, T m := by
    rintro x hx
    rcases mem_iUnion.1 hx with ⟨j, hxj⟩
    rcases mem_iUnion.1 (ht_cov j hxj) with ⟨i, hxi⟩
    exact mem_iUnion.2 ⟨e (j, i), by simpa [T] using hxi⟩
  have hT_diam : ∀ m, setDiam d (T m) ≤ r := fun m => ht_diam _ _
  refine le_trans (iInf_le _ T) ?_
  refine le_trans (iInf_le _ hT_cov) ?_
  refine le_trans (iInf_le _ hT_diam) ?_
  have hreidx : (∑' m : ℕ, ⨆ _ : (T m).Nonempty, setDiam d (T m) ^ k) =
      ∑' j : ℕ, ∑' i : ℕ, ⨆ _ : (t j i).Nonempty, setDiam d (t j i) ^ k := by
    rw [e.symm.tsum_eq (fun p : ℕ × ℕ => ⨆ _ : (t p.1 p.2).Nonempty, setDiam d (t p.1 p.2) ^ k)]
    exact ENNReal.tsum_prod (f := fun j i => ⨆ _ : (t j i).Nonempty, setDiam d (t j i) ^ k)
  rw [hreidx]
  calc ∑' j : ℕ, ∑' i : ℕ, ⨆ _ : (t j i).Nonempty, setDiam d (t j i) ^ k
      ≤ ∑' j : ℕ, ((⨅ (t' : ℕ → Set X) (_ : S j ⊆ ⋃ i, t' i) (_ : ∀ i, setDiam d (t' i) ≤ r),
          ∑' i, ⨆ _ : (t' i).Nonempty, setDiam d (t' i) ^ k) + (ε : ℝ≥0∞) / 2 ^ (j + 1)) :=
        ENNReal.tsum_le_tsum ht_le
    _ = (∑' j : ℕ, ⨅ (t' : ℕ → Set X) (_ : S j ⊆ ⋃ i, t' i) (_ : ∀ i, setDiam d (t' i) ≤ r),
          ∑' i, ⨆ _ : (t' i).Nonempty, setDiam d (t' i) ^ k) +
        ∑' j : ℕ, (ε : ℝ≥0∞) / 2 ^ (j + 1) := ENNReal.tsum_add
    _ ≤ (∑' j : ℕ, ⨅ (t' : ℕ → Set X) (_ : S j ⊆ ⋃ i, t' i) (_ : ∀ i, setDiam d (t' i) ≤ r),
          ∑' i, ⨆ _ : (t' i).Nonempty, setDiam d (t' i) ^ k) + (ε : ℝ≥0∞) := by
        gcongr
        have hgeo : ∑' j : ℕ, (ε : ℝ≥0∞) / 2 ^ (j + 1) = (ε : ℝ≥0∞) := by
          have h1 : ∀ j : ℕ, (ε : ℝ≥0∞) / 2 ^ (j + 1) = (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ j := fun j => by
            rw [div_eq_mul_inv, pow_succ, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              ENNReal.inv_pow]; ring
          simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          have h2 : (2⁻¹ : ℝ≥0∞) * (1 - 2⁻¹)⁻¹ = 1 := by
            have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
              rw [ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 (by norm_num : (2 : ℝ≥0∞) ≠ 0))]
              rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
            rw [hsub, inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
          rw [mul_assoc, h2, mul_one]
        exact hgeo.le

/-- `hausdorffArea` of a union of two sets. -/
theorem hausdorffArea_union_le {X : Type} (d : X → X → ℝ≥0∞) (k : ℕ) (A B : Set X) :
    hausdorffArea d k (A ∪ B) ≤ hausdorffArea d k A + hausdorffArea d k B := by
  let S : ℕ → Set X := fun j => if j = 0 then A else if j = 1 then B else ∅
  have hsub : A ∪ B ⊆ ⋃ j, S j := by
    rintro x (hx | hx)
    · exact mem_iUnion.2 ⟨0, hx⟩
    · exact mem_iUnion.2 ⟨1, hx⟩
  refine (hausdorffArea_mono d k hsub).trans ((hausdorffArea_iUnion_le d k S).trans ?_)
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp [S]
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [S, hj.1, hj.2, hausdorffArea_empty]

/-- On `Eu k`, `hausdorffArea edist k A = volume A`. -/
theorem hausdorffArea_edist_eq_volume {k : ℕ} (A : Set (Eu k)) :
    hausdorffArea (edist : Eu k → Eu k → ℝ≥0∞) k A = volume A := by
  have huniq : (volume : Measure (Eu k)) =
      (Measure.addHaarScalarFactor (volume : Measure (Eu k)) (Measure.hausdorffMeasure (k : ℝ)) : ℝ≥0∞) •
        Measure.hausdorffMeasure (k : ℝ) :=
    Measure.isAddLeftInvariant_eq_smul (volume : Measure (Eu k)) (Measure.hausdorffMeasure (k : ℝ))
  have hval : volume A =
      (Measure.addHaarScalarFactor (volume : Measure (Eu k)) (Measure.hausdorffMeasure (k : ℝ)) : ℝ≥0∞) *
        Measure.hausdorffMeasure (k : ℝ) A := by
    simpa [Measure.smul_apply, smul_eq_mul] using congrArg (fun μ : Measure (Eu k) => μ A) huniq
  rw [hval]
  unfold hausdorffArea
  congr 1
  rw [Measure.hausdorffMeasure_apply]
  have hdiam : ∀ s : Set (Eu k), setDiam (edist : Eu k → Eu k → ℝ≥0∞) s = Metric.ediam s := fun _ => rfl
  have hrpow : ∀ x : ℝ≥0∞, x ^ (k : ℝ) = x ^ k := fun x => ENNReal.rpow_natCast x k
  simp_rw [hdiam, hrpow]

/-- Lipschitz pushforward bound for `hausdorffArea`: if `f : Eu k → X` satisfies
`d (f x) (f y) ≤ C * edist x y` for all `x, y ∈ E`, then
`hausdorffArea d k (f '' E) ≤ C ^ k * volume E`. -/
theorem hausdorffArea_image_le_of_lip {X : Type} {d : X → X → ℝ≥0∞} {k : ℕ}
    {f : Eu k → X} {E : Set (Eu k)} {C : ℝ≥0∞} (hC0 : C ≠ 0) (hCt : C ≠ ⊤)
    (hlip : ∀ x ∈ E, ∀ y ∈ E, d (f x) (f y) ≤ C * edist x y) :
    hausdorffArea d k (f '' E) ≤ C ^ k * volume E := by
  rw [← hausdorffArea_edist_eq_volume E]
  have hCk0 : C ^ k ≠ 0 := pow_ne_zero k hC0
  have hCkt : C ^ k ≠ ⊤ := ENNReal.pow_ne_top hCt
  unfold hausdorffArea
  rw [mul_left_comm]
  gcongr
  refine iSup₂_le fun r hr => ?_
  have hr' : 0 < r / C := ENNReal.div_pos hr.ne' hCt
  refine le_trans ?_ (mul_le_mul_right (le_iSup₂ (f := fun (r' : ℝ≥0∞) (_ : 0 < r') =>
    ⨅ (t : ℕ → Set (Eu k)) (_ : E ⊆ ⋃ i, t i) (_ : ∀ i, setDiam edist (t i) ≤ r'),
      ∑' i, ⨆ _ : (t i).Nonempty, setDiam edist (t i) ^ k) (r / C) hr') _)
  simp_rw [ENNReal.mul_iInf_of_ne hCk0 hCkt]
  refine le_iInf fun t => le_iInf fun hE => le_iInf fun hd => ?_
  let t' : ℕ → Set X := fun i => f '' (t i ∩ E)
  have hcov' : f '' E ⊆ ⋃ i, t' i := by
    rintro _ ⟨x, hxE, rfl⟩
    rcases mem_iUnion.1 (hE hxE) with ⟨i, hxi⟩
    exact mem_iUnion.2 ⟨i, x, ⟨hxi, hxE⟩, rfl⟩
  have hdiam_le : ∀ i, setDiam d (t' i) ≤ C * setDiam edist (t i) := fun i => by
    refine iSup₂_le fun u hu => iSup₂_le fun v hv => ?_
    rcases hu with ⟨x, ⟨hxt, hxE⟩, rfl⟩
    rcases hv with ⟨y, ⟨hyt, hyE⟩, rfl⟩
    have hxy : edist x y ≤ setDiam edist (t i) :=
      (le_iSup₂ (f := fun y (_ : y ∈ t i) => edist x y) y hyt).trans
        (le_iSup₂ (f := fun x (_ : x ∈ t i) => ⨆ y ∈ t i, edist x y) x hxt)
    exact (hlip x hxE y hyE).trans (by gcongr)
  have hd' : ∀ i, setDiam d (t' i) ≤ r := fun i =>
    (hdiam_le i).trans ((by gcongr; exact hd i : C * setDiam edist (t i) ≤ C * (r / C)).trans
      ENNReal.mul_div_le)
  have hinf_le : (⨅ (t₀ : ℕ → Set X) (_ : f '' E ⊆ ⋃ i, t₀ i) (_ : ∀ i, setDiam d (t₀ i) ≤ r),
      ∑' i, ⨆ _ : (t₀ i).Nonempty, setDiam d (t₀ i) ^ k) ≤
      ∑' i, ⨆ _ : (t' i).Nonempty, setDiam d (t' i) ^ k :=
    iInf_le_of_le t' (iInf_le_of_le hcov' (iInf_le _ hd'))
  refine hinf_le.trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => iSup_le fun hi => ?_
  have hne : (t i).Nonempty := by
    rcases hi with ⟨_, ⟨x, ⟨hxt, _⟩, _⟩⟩; exact ⟨x, hxt⟩
  rw [iSup_pos hne, ← mul_pow]
  exact pow_le_pow_left₀ zero_le (hdiam_le i) k

/-- Chain-rule velocity of a `C¹` piece composed with a `flatRamp` straight line. -/
private theorem mfderiv_comp_flatRamp_line {k : ℕ} {F : Eu k → M} {O : Set (Eu k)}
    (hO : IsOpen O) (hC1 : ContMDiffOn (𝓡 k) (𝓡 n) 1 F O)
    {y z : Eu k} {t : ℝ} (htO : y + flatRamp t • (z - y) ∈ O) :
    mfderiv 𝓘(ℝ) (𝓡 n) (fun s : ℝ => F (y + flatRamp s • (z - y))) t 1 =
      (3 * hermiteRampDeriv (3 * t - 1)) •
        mfderiv (𝓡 k) (𝓡 n) F (y + flatRamp t • (z - y)) (z - y) := by
  let α : ℝ → Eu k := fun s => y + flatRamp s • (z - y)
  have hα_d : HasDerivAt α ((3 * hermiteRampDeriv (3 * t - 1)) • (z - y)) t :=
    ((hasDerivAt_flatRamp t).smul_const (z - y)).const_add y
  have hF_d : MDifferentiableAt (𝓡 k) (𝓡 n) F (α t) :=
    (hC1.contMDiffAt (hO.mem_nhds htO)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓡 k) (I'' := 𝓡 n) t hF_d
    hα_d.differentiableAt.mdifferentiableAt
  change mfderiv 𝓘(ℝ) (𝓡 n) (F ∘ α) t 1 = _
  rw [h1]
  have h2 : (mfderiv 𝓘(ℝ) (𝓡 k) α t : ℝ →L[ℝ] Eu k) (1 : ℝ) =
      (3 * hermiteRampDeriv (3 * t - 1)) • (z - y) := by
    have h3 : (mfderiv 𝓘(ℝ) (𝓡 k) α t : ℝ →L[ℝ] Eu k) = fderiv ℝ α t := mfderiv_eq_fderiv
    have h4 : (mfderiv 𝓘(ℝ) (𝓡 k) α t : ℝ →L[ℝ] Eu k) =
        ContinuousLinearMap.toSpanSingleton ℝ ((3 * hermiteRampDeriv (3 * t - 1)) • (z - y)) :=
      h3.trans hα_d.hasFDerivAt.fderiv
    have h5 := congrFun (congrArg DFunLike.coe h4) (1 : ℝ)
    have h6 : (ContinuousLinearMap.toSpanSingleton ℝ ((3 * hermiteRampDeriv (3 * t - 1)) • (z - y)) :
        ℝ →L[ℝ] Eu k) (1 : ℝ) = (3 * hermiteRampDeriv (3 * t - 1)) • (z - y) := by simp
    exact h5.trans h6
  change (mfderiv (𝓡 k) (𝓡 n) F (α t)) ((mfderiv 𝓘(ℝ) (𝓡 k) α t : ℝ →L[ℝ] Eu k) (1 : ℝ)) = _
  rw [h2]
  exact ContinuousLinearMap.map_smul (mfderiv (𝓡 k) (𝓡 n) F (α t)) _ _

private theorem dotProduct_mulVec_left {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (x y : Fin k → ℝ) :
    dotProduct (M.mulVec x) y = dotProduct x (Mᵀ.mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem bil_smul_smul_self (B : Eu n →L[ℝ] Eu n →L[ℝ] ℝ) (c : ℝ) (v : Eu n) :
    B (c • v) (c • v) = c ^ 2 * B v v := by
  simp only [map_smul, smul_apply, smul_eq_mul]; ring

private theorem riemDist_le_of_ball_quad_le {k : ℕ} (g : SymTensor n M)
    {F : Eu k → M} {O : Set (Eu k)} (hO : IsOpen O) (hC1 : ContMDiffOn (𝓡 k) (𝓡 n) 1 F O)
    {a : Eu k} {ρ : ℝ} (hballO : Metric.ball a ρ ⊆ O)
    (Tlin : Eu k →ₗ[ℝ] Eu k)
    (hquad : ∀ w ∈ Metric.ball a ρ, ∀ v : Eu k,
      g.1 (F w) (mfderiv (𝓡 k) (𝓡 n) F w v) (mfderiv (𝓡 k) (𝓡 n) F w v) ≤ 4 * ‖Tlin v‖ ^ 2)
    {y z : Eu k} (hy : y ∈ Metric.ball a ρ) (hz : z ∈ Metric.ball a ρ) :
    riemDist g (F y) (F z) ≤ (2 : ℝ≥0∞) * edist (Tlin y) (Tlin z) := by
  let α : ℝ → Eu k := fun t => y + flatRamp t • (z - y)
  have hα_ball : ∀ t : ℝ, α t ∈ Metric.ball a ρ := fun t => by
    have h0 : 0 ≤ flatRamp t := hermiteRamp_nonneg (3 * t - 1)
    have h1 : flatRamp t ≤ 1 := hermiteRamp_le_one (3 * t - 1)
    have hconv : α t = (1 - flatRamp t) • y + flatRamp t • z := by
      simp only [α, sub_smul, one_smul, smul_sub]; abel
    rw [hconv]
    exact (convex_ball a ρ) hy hz (sub_nonneg.2 h1) h0 (by ring)
  have hα_cd : ContDiff ℝ 1 α :=
    contDiff_const.add (contDiff_flatRamp.smul contDiff_const)
  have hγ_c1 : ContMDiff 𝓘(ℝ) (𝓡 n) 1 (F ∘ α) :=
    hC1.comp_contMDiff hα_cd.contMDiff fun t => hballO (hα_ball t)
  have hγ0 : (F ∘ α) 0 = F y := by
    simp [α, flatRamp_eq_zero (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hγ1 : (F ∘ α) 1 = F z := by
    simp [α, flatRamp_eq_one (by norm_num : (2 / 3 : ℝ) ≤ 1)]
  unfold riemDist
  refine (iInf₂_le (F ∘ α) ⟨hγ_c1, hγ0, hγ1⟩).trans ?_
  unfold pathLength
  have hspeed_le : ∀ t ∈ Icc (0 : ℝ) 1,
      ENNReal.ofReal √(g.1 ((F ∘ α) t) (mfderiv 𝓘(ℝ) (𝓡 n) (F ∘ α) t 1)
        (mfderiv 𝓘(ℝ) (𝓡 n) (F ∘ α) t 1)) ≤
      ENNReal.ofReal (3 * hermiteRampDeriv (3 * t - 1)) * ENNReal.ofReal (2 * ‖Tlin (z - y)‖) := by
    intro t _
    let v : TangentSpace (𝓡 n) (F (α t)) := mfderiv (𝓡 k) (𝓡 n) F (α t) (z - y)
    have hcomp : mfderiv 𝓘(ℝ) (𝓡 n) (F ∘ α) t 1 =
        (3 * hermiteRampDeriv (3 * t - 1)) • v :=
      mfderiv_comp_flatRamp_line hO hC1 (hballO (hα_ball t))
    rw [hcomp, Function.comp_apply]
    have hbil : g.1 (F (α t)) ((3 * hermiteRampDeriv (3 * t - 1)) • v)
        ((3 * hermiteRampDeriv (3 * t - 1)) • v) =
        (3 * hermiteRampDeriv (3 * t - 1)) ^ 2 * g.1 (F (α t)) v v :=
      bil_smul_smul_self (g.1 (F (α t))) (3 * hermiteRampDeriv (3 * t - 1)) v
    rw [hbil]
    have hder_nn : 0 ≤ 3 * hermiteRampDeriv (3 * t - 1) := by
      have h1 : 0 ≤ hermiteRampDeriv (3 * t - 1) := by
        unfold hermiteRampDeriv; split_ifs <;> nlinarith
      linarith
    rw [← ENNReal.ofReal_mul hder_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbd := hquad (α t) (hα_ball t) (z - y)
    calc √((3 * hermiteRampDeriv (3 * t - 1)) ^ 2 * g.1 (F (α t)) v v)
        ≤ √((3 * hermiteRampDeriv (3 * t - 1)) ^ 2 * (4 * ‖Tlin (z - y)‖ ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbd (sq_nonneg _))
      _ = (3 * hermiteRampDeriv (3 * t - 1)) * (2 * ‖Tlin (z - y)‖) := by
          rw [show (3 * hermiteRampDeriv (3 * t - 1)) ^ 2 * (4 * ‖Tlin (z - y)‖ ^ 2) =
            ((3 * hermiteRampDeriv (3 * t - 1)) * (2 * ‖Tlin (z - y)‖)) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
  refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hspeed_le)).trans ?_
  have hc_ramp : Continuous (fun t : ℝ => 3 * hermiteRampDeriv (3 * t - 1)) :=
    continuous_const.mul (continuous_hermiteRampDeriv.comp
      ((continuous_const.mul continuous_id).sub continuous_const))
  have hm_ramp : Measurable (fun t : ℝ => ENNReal.ofReal (3 * hermiteRampDeriv (3 * t - 1))) :=
    (ENNReal.continuous_ofReal.comp hc_ramp).measurable
  rw [lintegral_mul_const (ENNReal.ofReal (2 * ‖Tlin (z - y)‖)) hm_ramp]
  have hint_ramp : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (3 * hermiteRampDeriv (3 * t - 1)) = 1 := by
    have hftc : ∫ t in (0 : ℝ)..1, 3 * hermiteRampDeriv (3 * t - 1) = 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_flatRamp t)
        (hc_ramp.intervalIntegrable 0 1), flatRamp_eq_one (by norm_num : (2 / 3 : ℝ) ≤ 1),
        flatRamp_eq_zero (by norm_num : (0 : ℝ) ≤ 1 / 3), sub_zero]
    have hnn : ∀ t : ℝ, 0 ≤ 3 * hermiteRampDeriv (3 * t - 1) := fun t => by
      have h1 : 0 ≤ hermiteRampDeriv (3 * t - 1) := by
        unfold hermiteRampDeriv; split_ifs <;> nlinarith
      linarith
    rw [setLIntegral_congr Ioc_ae_eq_Icc.symm,
      ← ofReal_integral_eq_lintegral_ofReal (hc_ramp.integrableOn_Ioc) (Eventually.of_forall hnn),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), hftc, ENNReal.ofReal_one]
  rw [hint_ramp, one_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [edist_dist, dist_eq_norm, map_sub, norm_sub_rev]

set_option maxHeartbeats 600000 in
/-- **Uniform Hausdorff-area bound for any `C¹` embedded `k`-piece:**
`hausdorffArea (riemDist g) k (F '' K) ≤ 2 ^ (k + 1) * (pieceVarifold g F K) univ`. -/
theorem hausdorffArea_image_c1Piece_le {k : ℕ} (g : SymTensor n M) (hg : g ∈ Met n M)
    {F : Eu k → M} {K : Set (Eu k)} (h : IsC1Piece k M F K) :
    hausdorffArea (riemDist g) k (F '' K) ≤
      (2 : ℝ≥0∞) ^ (k + 1) * (pieceVarifold g F K) univ := by
  classical
  rcases h with ⟨hKm, hFim, hInj, O, hO, hclO, hcomp, hC1, hdF⟩
  have hcont_ad : ContinuousOn (areaDensity g F) O := continuousOn_areaDensity_of_C1 g hO hC1
  have hloc : ∀ a ∈ closure K, ∃ ρ > 0, Metric.ball a ρ ⊆ O ∧
      ∀ E : Set (Eu k), MeasurableSet E → E ⊆ K ∩ Metric.ball a ρ →
        hausdorffArea (riemDist g) k (F '' E) ≤
          (2 : ℝ≥0∞) ^ (k + 1) * ∫⁻ y in E, ENNReal.ofReal (areaDensity g F y) := by
    intro a ha
    let w_a : Fin k → TangentSpace (𝓡 n) (F a) := fun i =>
      mfderiv (𝓡 k) (𝓡 n) F a (EuclideanSpace.single i (1 : ℝ))
    let Ga : Matrix (Fin k) (Fin k) ℝ := gram g (F a) w_a
    have hGa_herm : Ga.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; exact g.2 (F a) (w_a j) (w_a i)
    have hGa_quad : ∀ v : Eu k,
        dotProduct v.ofLp (Ga.mulVec v.ofLp) =
          g.1 (F a) (mfderiv (𝓡 k) (𝓡 n) F a v) (mfderiv (𝓡 k) (𝓡 n) F a v) := fun v => by
      have hv_sum : v = ∑ i : Fin k, v i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [EuclideanSpace.single, Pi.single_apply]
      have hmf_sum : mfderiv (𝓡 k) (𝓡 n) F a v = ∑ i : Fin k, v i • w_a i := by
        let L : Eu k →L[ℝ] TangentSpace (𝓡 n) (F a) := mfderiv (𝓡 k) (𝓡 n) F a
        change L v = ∑ i : Fin k, v i • L (EuclideanSpace.single i (1 : ℝ))
        conv_lhs => rw [hv_sum]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul L _ _
      rw [hmf_sum]
      have hbil_sum : ∀ (u₁ u₂ : Fin k → TangentSpace (𝓡 n) (F a)),
          g.1 (F a) (∑ i : Fin k, u₁ i) (∑ j : Fin k, u₂ j) =
            ∑ i : Fin k, ∑ j : Fin k, g.1 (F a) (u₁ i) (u₂ j) := fun u₁ u₂ => by
        rw [map_sum (g.1 (F a))]
        rw [FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ => map_sum (g.1 (F a) (u₁ i)) _ _
      rw [hbil_sum]
      simp only [dotProduct, Matrix.mulVec, Ga, gram, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsm : g.1 (F a) (v.ofLp i • w_a i) (v.ofLp j • w_a j) =
          v.ofLp i * (v.ofLp j * g.1 (F a) (w_a i) (w_a j)) := by
        rw [ContinuousLinearMap.map_smul (g.1 (F a)), smul_apply,
          ContinuousLinearMap.map_smul (g.1 (F a) (w_a i)), smul_eq_mul, smul_eq_mul]
      rw [hsm]; ring
    have hGa_pos : ∀ u : Fin k → ℝ, u ≠ 0 → 0 < dotProduct u (Ga.mulVec u) := fun u hu => by
      let v : Eu k := WithLp.toLp 2 u
      have hv_ne : v ≠ 0 := fun h0 => hu (congrArg WithLp.ofLp h0)
      have hdv_ne : mfderiv (𝓡 k) (𝓡 n) F a v ≠ 0 := fun h0 =>
        hv_ne ((hdF a ha) (by rw [h0]; exact (map_zero _).symm))
      have h1 := hGa_quad v
      have hpos := hg (F a) _ hdv_ne
      rwa [← h1] at hpos
    let U : Matrix (Fin k) (Fin k) ℝ := (hGa_herm.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
    let lam : Fin k → ℝ := hGa_herm.eigenvalues
    have hU_mul : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hGa_herm.eigenvectorUnitary
    have hU_mul' : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hGa_herm.eigenvectorUnitary
    have hGa_spec : Ga = U * Matrix.diagonal lam * Uᵀ := by
      have h1 := hGa_herm.spectral_theorem
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h1
    have hU_spec : Uᵀ * Ga * U = Matrix.diagonal lam := by
      calc Uᵀ * Ga * U = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by
            rw [hGa_spec]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal lam := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    have hlam_pos : ∀ i : Fin k, 0 < lam i := fun i => by
      let ei : Fin k → ℝ := Pi.single i 1
      have hUei_ne : U.mulVec ei ≠ 0 := by
        intro h0
        have h1 : (Uᵀ * U).mulVec ei = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
        rw [hU_mul, Matrix.one_mulVec] at h1
        have h2 := congrFun h1 i; simp [ei] at h2
      have hquad : dotProduct (U.mulVec ei) (Ga.mulVec (U.mulVec ei)) = lam i := by
        have h1 : dotProduct (U.mulVec ei) (Ga.mulVec (U.mulVec ei)) =
            dotProduct ei ((Uᵀ * Ga * U).mulVec ei) := by
          rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h1, hU_spec]
        simp only [Matrix.mulVec_diagonal, dotProduct, ei, Pi.single_apply, mul_ite, mul_one,
          mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← hquad]; exact hGa_pos _ hUei_ne
    let S : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i => √(lam i)) * Uᵀ
    have hSTS : Sᵀ * S = Ga := by
      calc Sᵀ * S = U * (Matrix.diagonal (fun i => √(lam i)) * Matrix.diagonal (fun i => √(lam i))) * Uᵀ := by
            simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
              Matrix.mul_assoc]
        _ = U * Matrix.diagonal lam * Uᵀ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            congr 1; funext i; exact Real.mul_self_sqrt (hlam_pos i).le
        _ = Ga := hGa_spec.symm
    have hS_det : |S.det| = areaDensity g F a := by
      have h1 : S.det ^ 2 = Ga.det := by
        calc S.det ^ 2 = Sᵀ.det * S.det := by rw [sq, Matrix.det_transpose]
          _ = (Sᵀ * S).det := (Matrix.det_mul Sᵀ S).symm
          _ = Ga.det := by rw [hSTS]
      rw [← Real.sqrt_sq_eq_abs, h1]; rfl
    let Tlin : Eu k →ₗ[ℝ] Eu k :=
      { toFun := fun v => WithLp.toLp 2 (S.mulVec v.ofLp)
        map_add' := fun u v => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun r v => by ext i; simp [Matrix.mulVec_smul] }
    have hT_norm_sq : ∀ v : Eu k, ‖Tlin v‖ ^ 2 =
        g.1 (F a) (mfderiv (𝓡 k) (𝓡 n) F a v) (mfderiv (𝓡 k) (𝓡 n) F a v) := fun v => by
      rw [← hGa_quad v, ← hSTS, ← real_inner_self_eq_norm_sq]
      simp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
      rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec]
    have hT_det : |LinearMap.det Tlin| = areaDensity g F a := by
      have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin k) ℝ).toBasis Tlin = S := by
        ext i j
        simp [LinearMap.toMatrix_apply, Tlin]
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis, hmat, hS_det]
    have had_pos : 0 < areaDensity g F a := areaDensity_pos hg (hdF a ha)
    have hnhds1 : ∀ᶠ w in 𝓝 a, areaDensity g F a ≤ 2 * areaDensity g F w := by
      have hc : ContinuousAt (areaDensity g F) a := hcont_ad.continuousAt (hO.mem_nhds (hclO ha))
      filter_upwards [hc (Ioi_mem_nhds (half_lt_self had_pos))] with w hw
      simp only [mem_preimage, mem_Ioi] at hw
      linarith
    have hnhds2 : ∀ᶠ w in 𝓝 a, ∀ v : Eu k,
        g.1 (F w) (mfderiv (𝓡 k) (𝓡 n) F w v) (mfderiv (𝓡 k) (𝓡 n) F w v) ≤ 4 * ‖Tlin v‖ ^ 2 := by
      by_cases hSph : (Metric.sphere (0 : Eu k) 1).Nonempty
      · let A := canonicalAmbient M
        have heF : ContDiffOn ℝ 1 (A.e.1 ∘ F) O :=
          (contMDiffOn_iff_contDiffOn (f := A.e.1 ∘ F)).1 ((A.e.2.1.of_le (by simp)).comp_contMDiffOn hC1)
        have hd_cont : ContinuousOn (fderiv ℝ (A.e.1 ∘ F)) O :=
          (heF.continuousOn_fderivWithin hO.uniqueDiffOn (by decide)).congr fun w hw =>
            (fderivWithin_of_isOpen hO hw).symm
        let Φ : Eu k × Eu k → ℝ := fun p =>
          BForm.bil (A.tensor g (A.e.1 (F p.1))) (fderiv ℝ (A.e.1 ∘ F) p.1 p.2)
            (fderiv ℝ (A.e.1 ∘ F) p.1 p.2) - 4 * ‖Tlin p.2‖ ^ 2
        have hΦ_eq : ∀ w ∈ O, ∀ v : Eu k,
            Φ (w, v) = g.1 (F w) (mfderiv (𝓡 k) (𝓡 n) F w v) (mfderiv (𝓡 k) (𝓡 n) F w v) - 4 * ‖Tlin v‖ ^ 2 := by
          intro w hw v
          have hdw : MDifferentiableAt (𝓡 k) (𝓡 n) F w :=
            (hC1.contMDiffAt (hO.mem_nhds hw)).mdifferentiableAt (by simp)
          have hde : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 (F w) := A.e.2.1.mdifferentiableAt (by simp)
          have hdiff : DifferentiableAt ℝ (A.e.1 ∘ F) w :=
            (heF.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)
          have hcomp : fderiv ℝ (A.e.1 ∘ F) w v = A.de (F w) (mfderiv (𝓡 k) (𝓡 n) F w v) := by
            rw [← mfderiv_eu hdiff, mfderiv_comp w hde hdw]; rfl
          dsimp only [Φ]
          rw [hcomp]
          exact congrArg (· - 4 * ‖Tlin v‖ ^ 2) (A.bil_tensor_de g (F w) _ _)
        have hΦ_cont : ContinuousOn Φ (O ×ˢ univ) := by
          have hB : ContinuousOn (fun p : Eu k × Eu k => BForm.bil (A.tensor g (A.e.1 (F p.1)))) (O ×ˢ univ) :=
            (BForm.bil.continuous.comp (A.continuous_tensor g)).comp_continuousOn
              (heF.continuousOn.comp continuousOn_fst fun _ hp => hp.1)
          have hL : ContinuousOn (fun p : Eu k × Eu k => fderiv ℝ (A.e.1 ∘ F) p.1 p.2) (O ×ˢ univ) :=
            (hd_cont.comp continuousOn_fst fun _ hp => hp.1).clm_apply continuousOn_snd
          have hT_cont : Continuous (fun v : Eu k => ‖Tlin v‖ ^ 2) :=
            (Tlin.continuous_of_finiteDimensional.norm.pow 2)
          exact ((hB.clm_apply hL).clm_apply hL).sub
            (continuousOn_const.mul (hT_cont.continuousOn.comp continuousOn_snd fun _ _ => mem_univ _))
        have hΦ_neg : ∀ v ∈ Metric.sphere (0 : Eu k) 1, Φ (a, v) < 0 := by
          intro v hv
          rw [hΦ_eq a (hclO ha) v, ← hT_norm_sq v]
          have hne : v ≠ 0 := by
            intro h0; rw [h0, Metric.mem_sphere, dist_self] at hv; norm_num at hv
          have hpos : 0 < ‖Tlin v‖ ^ 2 := by
            rw [hT_norm_sq v]; exact hg (F a) _ (fun h0 => hne ((hdF a ha) (by rw [h0]; exact (map_zero _).symm)))
          linarith
        have hopen_neg : ∀ v ∈ Metric.sphere (0 : Eu k) 1,
            ∃ Uv ∈ 𝓝 a, ∃ Vv ∈ 𝓝 v, ∀ w ∈ Uv, ∀ u ∈ Vv, Φ (w, u) < 0 := fun v hv => by
          have hc : ContinuousAt Φ (a, v) :=
            hΦ_cont.continuousAt ((hO.prod isOpen_univ).mem_nhds ⟨hclO ha, mem_univ _⟩)
          have hmem : {p : Eu k × Eu k | Φ p < 0} ∈ 𝓝 (a, v) := hc (Iio_mem_nhds (hΦ_neg v hv))
          rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
          obtain ⟨Uv, hUv, Vv, hVv, hsub⟩ := hmem
          exact ⟨Uv, hUv, Vv, hVv, fun w hw u hu => hsub ⟨hw, hu⟩⟩
        choose Uv hUv Vv hVv hUV using hopen_neg
        obtain ⟨t, htS, ht_cov⟩ := (isCompact_sphere (0 : Eu k) 1).elim_nhds_subcover
          (fun v => if hv : v ∈ Metric.sphere (0 : Eu k) 1 then Vv v hv else univ)
          (fun v hv => by simp only [hv, ↓reduceDIte]; exact hVv v hv)
        have hU_nhds : (O ∩ ⋂ v ∈ t, if hv : v ∈ Metric.sphere (0 : Eu k) 1 then Uv v hv else univ) ∈ 𝓝 a :=
          Filter.inter_mem (hO.mem_nhds (hclO ha))
            ((Filter.biInter_finset_mem t).2 fun v _ => by
              split_ifs with hv; exact hUv v hv; exact Filter.univ_mem)
        filter_upwards [hU_nhds] with w ⟨hwO, hwU⟩ v
        by_cases hv0 : v = 0
        · subst hv0
          have h0 : mfderiv (𝓡 k) (𝓡 n) F w (0 : Eu k) = 0 := map_zero _
          rw [h0, map_zero, map_zero]
          change (0 : ℝ) ≤ 4 * ‖(0 : Eu k)‖ ^ 2
          positivity
        · have hn_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
          let u : Eu k := ‖v‖⁻¹ • v
          have huS : u ∈ Metric.sphere (0 : Eu k) 1 := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ hn_pos.ne']
          have hcov := ht_cov huS
          simp only [mem_iUnion, exists_prop] at hcov
          obtain ⟨v₀, hv₀t, huV⟩ := hcov
          have hv₀S : v₀ ∈ Metric.sphere (0 : Eu k) 1 := htS v₀ hv₀t
          simp only [hv₀S, ↓reduceDIte] at huV
          have hwUv : w ∈ Uv v₀ hv₀S := by
            have h1 := mem_iInter₂.1 hwU v₀ hv₀t
            simp only [hv₀S, ↓reduceDIte] at h1
            exact h1
          have hneg := hUV v₀ hv₀S w hwUv u huV
          rw [hΦ_eq w hwO u] at hneg
          have hscale_g : g.1 (F w) (mfderiv (𝓡 k) (𝓡 n) F w u) (mfderiv (𝓡 k) (𝓡 n) F w u) =
              (‖v‖ ^ 2)⁻¹ * g.1 (F w) (mfderiv (𝓡 k) (𝓡 n) F w v) (mfderiv (𝓡 k) (𝓡 n) F w v) := by
            have hmu : mfderiv (𝓡 k) (𝓡 n) F w u = ‖v‖⁻¹ • mfderiv (𝓡 k) (𝓡 n) F w v :=
              ContinuousLinearMap.map_smul (mfderiv (𝓡 k) (𝓡 n) F w) ‖v‖⁻¹ v
            rw [hmu, ContinuousLinearMap.map_smul (g.1 (F w)), smul_apply,
              ContinuousLinearMap.map_smul (g.1 (F w) _), smul_eq_mul, smul_eq_mul]
            field_simp [hn_pos.ne']
          have hscale_T : ‖Tlin u‖ ^ 2 = (‖v‖ ^ 2)⁻¹ * ‖Tlin v‖ ^ 2 := by
            have hTu : Tlin u = ‖v‖⁻¹ • Tlin v := Tlin.map_smul ‖v‖⁻¹ v
            rw [hTu, norm_smul, norm_inv, norm_norm, mul_pow, inv_pow]
          rw [hscale_g, hscale_T] at hneg
          have hsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hn_pos
          have h1 : (‖v‖ ^ 2)⁻¹ * g.1 (F w) (mfderiv (𝓡 k) (𝓡 n) F w v) (mfderiv (𝓡 k) (𝓡 n) F w v) ≤
              (‖v‖ ^ 2)⁻¹ * (4 * ‖Tlin v‖ ^ 2) := by linarith
          exact (mul_le_mul_iff_right₀ (inv_pos.2 hsq)).1 h1
      · filter_upwards [hO.mem_nhds (hclO ha)] with w _ v
        have hv0 : v = 0 := by
          by_contra hne
          have hp : 0 < ‖v‖ := norm_pos_iff.2 hne
          exact hSph ⟨‖v‖⁻¹ • v, by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ hp.ne']⟩
        subst hv0
        have h0 : mfderiv (𝓡 k) (𝓡 n) F w (0 : Eu k) = 0 := map_zero _
        rw [h0, map_zero, map_zero]
        change (0 : ℝ) ≤ 4 * ‖(0 : Eu k)‖ ^ 2
        positivity
    have hcomb : (O ∩ {w | areaDensity g F a ≤ 2 * areaDensity g F w} ∩
        {w | ∀ v : Eu k, g.1 (F w) (mfderiv (𝓡 k) (𝓡 n) F w v) (mfderiv (𝓡 k) (𝓡 n) F w v) ≤
          4 * ‖Tlin v‖ ^ 2}) ∈ 𝓝 a :=
      Filter.inter_mem (Filter.inter_mem (hO.mem_nhds (hclO ha)) hnhds1) hnhds2
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hcomb
    refine ⟨ρ, hρ, fun w hw => (hball hw).1.1, fun E hEm hEK => ?_⟩
    have hlip_ball : ∀ y ∈ Metric.ball a ρ, ∀ z ∈ Metric.ball a ρ,
        riemDist g (F y) (F z) ≤ (2 : ℝ≥0∞) * edist (Tlin y) (Tlin z) := fun y hy z hz =>
      riemDist_le_of_ball_quad_le g hO hC1 (fun w hw => (hball hw).1.1) Tlin
        (fun w hw => (hball hw).2) hy hz
    have hT_inj : Function.Injective Tlin := by
      intro u v huv
      have h0 : Tlin (u - v) = 0 := by rw [map_sub, huv, sub_self]
      have hsq := hT_norm_sq (u - v)
      rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
      have hdv : mfderiv (𝓡 k) (𝓡 n) F a (u - v) = 0 := by
        by_contra hne
        exact (hg (F a) _ hne).ne hsq
      have huv0 : u - v = 0 := hdF a ha (by rw [hdv]; exact (map_zero _).symm)
      exact sub_eq_zero.1 huv0
    have hT_bij : Function.Bijective Tlin := ⟨hT_inj, LinearMap.injective_iff_surjective.1 hT_inj⟩
    let Teq : Eu k ≃ₗ[ℝ] Eu k := LinearEquiv.ofBijective Tlin hT_bij
    have hEq_img : F '' E = (F ∘ Teq.symm) '' (Tlin '' E) := by
      ext x; simp only [mem_image, Function.comp_apply]
      constructor
      · rintro ⟨y, hyE, rfl⟩; exact ⟨Tlin y, ⟨y, hyE, rfl⟩, by simp [Teq]⟩
      · rintro ⟨_, ⟨y, hyE, rfl⟩, rfl⟩; exact ⟨y, hyE, by simp [Teq]⟩
    rw [hEq_img]
    have hlip_T : ∀ u ∈ Tlin '' E, ∀ v ∈ Tlin '' E,
        riemDist g ((F ∘ Teq.symm) u) ((F ∘ Teq.symm) v) ≤ (2 : ℝ≥0∞) * edist u v := by
      rintro _ ⟨y, hyE, rfl⟩ _ ⟨z, hzE, rfl⟩
      simpa [Teq] using hlip_ball y (hEK hyE).2 z (hEK hzE).2
    calc hausdorffArea (riemDist g) k ((F ∘ Teq.symm) '' (Tlin '' E))
        ≤ (2 : ℝ≥0∞) ^ k * volume (Tlin '' E) :=
          hausdorffArea_image_le_of_lip (by norm_num) ENNReal.ofNat_ne_top hlip_T
      _ = (2 : ℝ≥0∞) ^ k * (ENNReal.ofReal |LinearMap.det Tlin| * volume E) := by
          rw [Measure.addHaar_image_linearMap volume Tlin E]
      _ = (2 : ℝ≥0∞) ^ k * (ENNReal.ofReal (areaDensity g F a) * volume E) := by rw [hT_det]
      _ ≤ (2 : ℝ≥0∞) ^ k * (2 * ∫⁻ y in E, ENNReal.ofReal (areaDensity g F y)) := by
          refine mul_le_mul_right ?_ _
          rw [← setLIntegral_const, ← lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
          refine setLIntegral_mono_ae' hEm (Eventually.of_forall fun y hy => ?_)
          have h2eq : (2 : ℝ≥0∞) * ENNReal.ofReal (areaDensity g F y) =
              ENNReal.ofReal (2 * areaDensity g F y) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
          rw [h2eq]
          exact ENNReal.ofReal_le_ofReal (hball (hEK hy).2).1.2
      _ = (2 : ℝ≥0∞) ^ (k + 1) * ∫⁻ y in E, ENNReal.ofReal (areaDensity g F y) := by
          rw [pow_succ]; ring
  choose ρ hρ hρO hρ_bd using hloc
  obtain ⟨t, ht_sub, ht_cov⟩ := hcomp.elim_nhds_subcover
    (fun a => if ha : a ∈ closure K then Metric.ball a (ρ a ha) else univ)
    (fun a ha => by simp only [ha, ↓reduceDIte]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hρ a ha)))
  let N_t := t.card
  let e_t : Fin N_t ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let B_i : Fin N_t → Set (Eu k) := fun i => Metric.ball (e_t i).1 (ρ (e_t i).1 (ht_sub (e_t i).1 (e_t i).2))
  let E_i : Fin N_t → Set (Eu k) := fun i => (K ∩ B_i i) \ ⋃ (j : Fin N_t) (_ : j < i), B_i j
  have hE_meas : ∀ i, MeasurableSet (E_i i) := fun i =>
    (hKm.inter Metric.isOpen_ball.measurableSet).diff
      (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet)
  have hE_sub : ∀ i, E_i i ⊆ K ∩ B_i i := fun i => Set.sdiff_subset
  have hE_disj : Pairwise fun i j : Fin N_t => Disjoint (E_i i) (E_i j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hyj.2 (mem_iUnion₂.2 ⟨i, hlt, hyi.1.2⟩)
    · exact hyi.2 (mem_iUnion₂.2 ⟨j, hgt, hyj.1.2⟩)
  have hE_union : ⋃ i : Fin N_t, E_i i = K := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hy⟩; exact hy.1.1
    · intro hyK
      have hcov := ht_cov (subset_closure hyK)
      simp only [mem_iUnion, exists_prop] at hcov
      obtain ⟨a, hat, hya⟩ := hcov
      have ha_cl : a ∈ closure K := ht_sub a hat
      simp only [ha_cl, ↓reduceDIte] at hya
      let S_y : Finset (Fin N_t) := Finset.univ.filter fun i => y ∈ B_i i
      have hSy_ne : S_y.Nonempty := ⟨e_t.symm ⟨a, hat⟩, by
        simp only [S_y, Finset.mem_filter, Finset.mem_univ, true_and, B_i, Equiv.apply_symm_apply]
        exact hya⟩
      let i₀ := S_y.min' hSy_ne
      have hi₀_mem : y ∈ B_i i₀ := (Finset.mem_filter.1 (Finset.min'_mem S_y hSy_ne)).2
      refine ⟨i₀, ⟨hyK, hi₀_mem⟩, fun hy_prev => ?_⟩
      rcases mem_iUnion₂.1 hy_prev with ⟨j, hji, hyj⟩
      have hle : i₀ ≤ j := Finset.min'_le S_y j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hyj⟩)
      exact not_lt_of_ge hle hji
  have hF_cov : F '' K ⊆ ⋃ i : Fin N_t, F '' E_i i := by
    rw [← image_iUnion, hE_union]
  have hfin_sub : ∀ (s : Finset (Fin N_t)),
      hausdorffArea (riemDist g) k (⋃ i ∈ s, F '' E_i i) ≤
        ∑ i ∈ s, hausdorffArea (riemDist g) k (F '' E_i i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty, nonpos_iff_eq_zero]
      exact hausdorffArea_empty (riemDist g) k
    | @insert i s hi ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
      exact (hausdorffArea_union_le _ _ _ _).trans (add_le_add_right ih _)
  have hpv_eq : (pieceVarifold g F K) univ = ∫⁻ y in K, ENNReal.ofReal (areaDensity g F y) := by
    change (Measure.map (tangentPlaneMap F)
      ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g F y))) univ = _
    rw [Measure.map_apply_of_aemeasurable ((IsC1Piece.aemeasurable_tangentPlaneMap
      ⟨hKm, hFim, hInj, O, hO, hclO, hcomp, hC1, hdF⟩) g) MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [hpv_eq]
  calc hausdorffArea (riemDist g) k (F '' K)
      ≤ hausdorffArea (riemDist g) k (⋃ i ∈ (Finset.univ : Finset (Fin N_t)), F '' E_i i) := by
        refine hausdorffArea_mono _ _ (hF_cov.trans ?_)
        intro x hx; rcases mem_iUnion.1 hx with ⟨i, hi⟩; exact mem_iUnion₂.2 ⟨i, Finset.mem_univ i, hi⟩
    _ ≤ ∑ i : Fin N_t, hausdorffArea (riemDist g) k (F '' E_i i) := hfin_sub Finset.univ
    _ ≤ ∑ i : Fin N_t, (2 : ℝ≥0∞) ^ (k + 1) * ∫⁻ y in E_i i, ENNReal.ofReal (areaDensity g F y) :=
        Finset.sum_le_sum fun i _ => hρ_bd (e_t i).1 (ht_sub _ (e_t i).2) (E_i i) (hE_meas i) (hE_sub i)
    _ = (2 : ℝ≥0∞) ^ (k + 1) * ∑ i : Fin N_t, ∫⁻ y in E_i i, ENNReal.ofReal (areaDensity g F y) := by
        rw [Finset.mul_sum]
    _ = (2 : ℝ≥0∞) ^ (k + 1) * ∫⁻ y in K, ENNReal.ofReal (areaDensity g F y) := by
        congr 1
        rw [← hE_union, lintegral_iUnion hE_meas hE_disj, tsum_fintype]

set_option maxHeartbeats 400000 in
/-- For any integer rectifiable current `I`, the set of points covered by infinitely many
nonzero-multiplicity pieces has `hausdorffArea = 0`. -/
theorem hausdorffArea_infCovered_eq_zero {k : ℕ} (I : IntRectCurrent (canonicalAmbient M) k)
    (g : SymTensor n M) (hg : g ∈ Met n M) :
    hausdorffArea (riemDist g) k
      {x : M | ({j : ℕ | I.θ j ≠ 0 ∧ x ∈ I.F j '' I.K j}).Infinite} = 0 := by
  let S_inf : Set M := {x : M | ({j : ℕ | I.θ j ≠ 0 ∧ x ∈ I.F j '' I.K j}).Infinite}
  obtain ⟨f, hf_eq⟩ : ∃ f : ℕ → ℝ≥0∞,
      ∀ j, f j = (Int.natAbs (I.θ j) : ℝ≥0∞) * (pieceVarifold g (I.F j) (I.K j)) univ :=
    ⟨_, fun _ => rfl⟩
  have hf_fin : (∑' j, f j) ≠ ⊤ := by simp_rw [hf_eq]; exact I.finite g hg
  have hle_tail : ∀ N : ℕ, hausdorffArea (riemDist g) k S_inf ≤
      (2 : ℝ≥0∞) ^ (k + 1) * ∑' j : ℕ, f (j + N) := by
    intro N
    let U : ℕ → Set M := fun j => if I.θ (j + N) ≠ 0 then I.F (j + N) '' I.K (j + N) else ∅
    have hsub : S_inf ⊆ ⋃ j, U j := by
      intro x hx
      obtain ⟨j, ⟨hθ, hxj⟩, hjN⟩ := hx.exists_gt N
      exact mem_iUnion.2 ⟨j - N, by
        have hEq : j - N + N = j := by omega
        simp [U, hEq, hθ, hxj]⟩
    refine (hausdorffArea_mono _ _ hsub).trans ((hausdorffArea_iUnion_le _ _ U).trans ?_)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun j => ?_
    dsimp only [U]
    split_ifs with hθ
    · have h1 : (1 : ℝ≥0∞) ≤ (Int.natAbs (I.θ (j + N)) : ℝ≥0∞) := by
        exact_mod_cast Int.natAbs_pos.2 hθ
      have hle_f : (pieceVarifold g (I.F (j + N)) (I.K (j + N))) univ ≤ f (j + N) := by
        rw [hf_eq]
        calc (pieceVarifold g (I.F (j + N)) (I.K (j + N))) univ
            = 1 * (pieceVarifold g (I.F (j + N)) (I.K (j + N))) univ := (one_mul _).symm
          _ ≤ (Int.natAbs (I.θ (j + N)) : ℝ≥0∞) * (pieceVarifold g (I.F (j + N)) (I.K (j + N))) univ := by gcongr
      exact (hausdorffArea_image_c1Piece_le g hg (I.piece (j + N))).trans (by gcongr)
    · rw [hausdorffArea_empty]; exact bot_le
  have hsum_real : Summable fun j : ℕ => (f j).toReal := ENNReal.summable_toReal hf_fin
  have hlim_real : Tendsto (fun N : ℕ => ∑' j : ℕ, (f (j + N)).toReal) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun j => (f j).toReal)
  have hEq_ofReal : ∀ N : ℕ, ∑' j : ℕ, f (j + N) = ENNReal.ofReal (∑' j : ℕ, (f (j + N)).toReal) := by
    intro N
    have hfin_j : ∀ j : ℕ, f (j + N) ≠ ⊤ := fun j => ne_top_of_le_ne_top hf_fin (ENNReal.le_tsum (j + N))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg)
      ((summable_nat_add_iff N).2 hsum_real)]
    exact tsum_congr fun j => (ENNReal.ofReal_toReal (hfin_j j)).symm
  have hmul_lim : Tendsto (fun N : ℕ => (2 : ℝ≥0∞) ^ (k + 1) * ∑' j : ℕ, f (j + N)) atTop (𝓝 0) := by
    have hmul_real : Tendsto (fun N : ℕ => (2 : ℝ) ^ (k + 1) * ∑' j : ℕ, (f (j + N)).toReal) atTop (𝓝 0) := by
      have h0 : (2 : ℝ) ^ (k + 1) * 0 = 0 := mul_zero _
      rw [← h0]
      exact hlim_real.const_mul ((2 : ℝ) ^ (k + 1))
    have hEq2 : ∀ N : ℕ, (2 : ℝ≥0∞) ^ (k + 1) * ∑' j : ℕ, f (j + N) =
        ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * ∑' j : ℕ, (f (j + N)).toReal) := fun N => by
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := pow_nonneg zero_le_two (k + 1)
      rw [hEq_ofReal N, ENNReal.ofReal_mul h2nn, ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat]
    have hfun : (fun N : ℕ => (2 : ℝ≥0∞) ^ (k + 1) * ∑' j : ℕ, f (j + N)) =
        fun N => ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * ∑' j : ℕ, (f (j + N)).toReal) := funext hEq2
    rw [hfun, ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmul_real
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hmul_lim hle_tail) bot_le

/-- If `I₁` represents `T₁` and `I₂` represents `T₂` mod 2, then `I₁.add I₂` represents `T₁ + T₂`. -/
theorem RepresentsMod2.add {k : ℕ} {I₁ I₂ : IntRectCurrent (canonicalAmbient M) k}
    {T₁ T₂ : RectChain k M} (h₁ : RepresentsMod2 I₁ T₁) (h₂ : RepresentsMod2 I₂ T₂) :
    RepresentsMod2 (I₁.add I₂) (T₁ + T₂) := by
  classical
  rcases h₁ with ⟨R₁, rfl, hR₁⟩
  rcases h₂ with ⟨R₂, rfl, hR₂⟩
  refine ⟨R₁.symmDiff R₂, rfl, fun g hg => ?_⟩
  let Inf₁ : Set M := {x : M | ({j : ℕ | I₁.θ j ≠ 0 ∧ x ∈ I₁.F j '' I₁.K j}).Infinite}
  let Inf₂ : Set M := {x : M | ({j : ℕ | I₂.θ j ≠ 0 ∧ x ∈ I₂.F j '' I₂.K j}).Infinite}
  have hsd_sub : (I₁.add I₂).oddCarrier ∆ (I₁.oddCarrier ∆ I₂.oddCarrier) ⊆ Inf₁ ∪ Inf₂ := by
    intro x hx
    by_contra hnot
    rcases not_or.1 hnot with ⟨hfin1, hfin2⟩
    have hfin1' : ({j : ℕ | I₁.θ j ≠ 0 ∧ x ∈ I₁.F j '' I₁.K j}).Finite := Set.not_infinite.1 hfin1
    have hfin2' : ({j : ℕ | I₂.θ j ≠ 0 ∧ x ∈ I₂.F j '' I₂.K j}).Finite := Set.not_infinite.1 hfin2
    have hfin_add : ({j : ℕ | (I₁.add I₂).θ j ≠ 0 ∧ x ∈ (I₁.add I₂).F j '' (I₁.add I₂).K j}).Finite := by
      have hsub_u : {j : ℕ | (I₁.add I₂).θ j ≠ 0 ∧ x ∈ (I₁.add I₂).F j '' (I₁.add I₂).K j} ⊆
          ((fun i => 2 * i) '' {i : ℕ | I₁.θ i ≠ 0 ∧ x ∈ I₁.F i '' I₁.K i}) ∪
          ((fun i => 2 * i + 1) '' {i : ℕ | I₂.θ i ≠ 0 ∧ x ∈ I₂.F i '' I₂.K i}) := by
        intro j ⟨hθ, hxj⟩
        by_cases hmod : j % 2 = 0
        · left; refine ⟨j / 2, ?_, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)⟩
          simpa [IntRectCurrent.add, hmod] using And.intro hθ hxj
        · right; refine ⟨j / 2, ?_, ?_⟩
          · simpa [IntRectCurrent.add, hmod] using And.intro hθ hxj
          · change 2 * (j / 2) + 1 = j
            have hdm : 2 * (j / 2) + j % 2 = j := Nat.div_add_mod j 2
            have hmod1 : j % 2 = 1 := by omega
            omega
      exact ((hfin1'.image _).union (hfin2'.image _)).subset hsub_u
    have hsum_add : (∑' j : ℕ, if x ∈ (I₁.add I₂).F j '' (I₁.add I₂).K j then (I₁.add I₂).θ j else 0) =
        (∑' i : ℕ, if x ∈ I₁.F i '' I₁.K i then I₁.θ i else 0) +
        (∑' i : ℕ, if x ∈ I₂.F i '' I₂.K i then I₂.θ i else 0) := by
      let f₁ : ℕ → ℤ := fun i => if x ∈ I₁.F i '' I₁.K i then I₁.θ i else 0
      let f₂ : ℕ → ℤ := fun i => if x ∈ I₂.F i '' I₂.K i then I₂.θ i else 0
      have hs1 : (Function.support f₁).Finite := hfin1'.subset fun i hi => by
        simp only [Function.mem_support, f₁, ne_eq] at hi
        split_ifs at hi with hxi
        · exact ⟨hi, hxi⟩
        · exact absurd rfl hi
      have hs2 : (Function.support f₂).Finite := hfin2'.subset fun i hi => by
        simp only [Function.mem_support, f₂, ne_eq] at hi
        split_ifs at hi with hxi
        · exact ⟨hi, hxi⟩
        · exact absurd rfl hi
      let f12 : ℕ → ℤ := fun j => if x ∈ (I₁.add I₂).F j '' (I₁.add I₂).K j then (I₁.add I₂).θ j else 0
      have hfeven : ∀ i : ℕ, f12 (2 * i) = f₁ i := fun i => by
        have h1 : (2 * i) % 2 = 0 := by omega
        have h2 : (2 * i) / 2 = i := by omega
        simp [f12, f₁, IntRectCurrent.add, h1, h2]
      have hfodd : ∀ i : ℕ, f12 (2 * i + 1) = f₂ i := fun i => by
        have h1 : (2 * i + 1) % 2 = 1 := by omega
        have h2 : (2 * i + 1) / 2 = i := by omega
        simp [f12, f₂, IntRectCurrent.add, h1, h2]
      let S1 := hs1.toFinset
      let S2 := hs2.toFinset
      let S12 := (S1.image (fun i => 2 * i)) ∪ (S2.image (fun i => 2 * i + 1))
      have htsum1 : ∑' i, f₁ i = ∑ i ∈ S1, f₁ i :=
        tsum_eq_sum fun i hi => by by_contra hne; exact hi (hs1.mem_toFinset.2 hne)
      have htsum2 : ∑' i, f₂ i = ∑ i ∈ S2, f₂ i :=
        tsum_eq_sum fun i hi => by by_contra hne; exact hi (hs2.mem_toFinset.2 hne)
      have htsum12 : ∑' j, f12 j = ∑ j ∈ S12, f12 j :=
        tsum_eq_sum fun j hj => by
          by_contra hne
          by_cases hmod : j % 2 = 0
          · apply hj
            have hEq : 2 * (j / 2) = j := by omega
            have hmem1 : j / 2 ∈ S1 := hs1.mem_toFinset.2 (by
              change f₁ (j / 2) ≠ 0; rw [← hfeven (j / 2), hEq]; exact hne)
            exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j / 2, hmem1, hEq⟩)
          · apply hj
            have hEq : 2 * (j / 2) + 1 = j := by omega
            have hmem2 : j / 2 ∈ S2 := hs2.mem_toFinset.2 (by
              change f₂ (j / 2) ≠ 0; rw [← hfodd (j / 2), hEq]; exact hne)
            exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j / 2, hmem2, hEq⟩)
      have hdisj_img : Disjoint (S1.image fun i => 2 * i) (S2.image fun i => 2 * i + 1) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        rcases Finset.mem_image.1 h1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.1 h2 with ⟨b, _, hab⟩
        omega
      change ∑' j, f12 j = (∑' i, f₁ i) + ∑' i, f₂ i
      rw [htsum12, htsum1, htsum2, Finset.sum_union hdisj_img,
        Finset.sum_image (fun a _ b _ h => by omega),
        Finset.sum_image (fun a _ b _ h => by omega)]
      simp_rw [hfeven, hfodd]
    have hiff : x ∈ (I₁.add I₂).oddCarrier ↔ x ∈ I₁.oddCarrier ∆ I₂.oddCarrier := by
      simp only [IntRectCurrent.oddCarrier, mem_ofPred_eq, mem_symmDiff, hfin_add, hfin1', hfin2',
        true_and, hsum_add, Int.odd_add, ← Int.not_odd_iff_even]
      tauto
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hiff.1 h1)
    · exact h2 (hiff.2 h1)
  have hcar_sd : (R₁.symmDiff R₂).carrier = R₁.carrier ∆ R₂.carrier := by
    ext x
    constructor
    · rintro hx
      rcases mem_iUnion.1 hx with ⟨j, y, hy, rfl⟩
      by_cases hmod : j % 2 = 0
      · have hF : (R₁.symmDiff R₂).F j = R₁.F (j / 2) := by
          simp [RectRep.symmDiff, RectRep.restrict, hmod]
        have hK : (R₁.symmDiff R₂).K j = R₁.K (j / 2) ∩ R₁.F (j / 2) ⁻¹' R₂.carrierᶜ := by
          simp [RectRep.symmDiff, RectRep.restrict, hmod]
        rw [hK] at hy
        rw [hF]
        exact Or.inl ⟨mem_iUnion.2 ⟨j / 2, y, hy.1, rfl⟩, hy.2⟩
      · have hF : (R₁.symmDiff R₂).F j = R₂.F (j / 2) := by
          simp [RectRep.symmDiff, RectRep.restrict, hmod]
        have hK : (R₁.symmDiff R₂).K j = R₂.K (j / 2) ∩ R₂.F (j / 2) ⁻¹' R₁.carrierᶜ := by
          simp [RectRep.symmDiff, RectRep.restrict, hmod]
        rw [hK] at hy
        rw [hF]
        exact Or.inr ⟨mem_iUnion.2 ⟨j / 2, y, hy.1, rfl⟩, hy.2⟩
    · rintro (⟨hx1, hx2⟩ | ⟨hx2, hx1⟩)
      · rcases mem_iUnion.1 hx1 with ⟨i, y, hy, rfl⟩
        have h1 : (2 * i) % 2 = 0 := by omega
        have h2 : (2 * i) / 2 = i := by omega
        have hF : (R₁.symmDiff R₂).F (2 * i) = R₁.F i := by
          simp [RectRep.symmDiff, RectRep.restrict, h1, h2]
        have hK : (R₁.symmDiff R₂).K (2 * i) = R₁.K i ∩ R₁.F i ⁻¹' R₂.carrierᶜ := by
          simp [RectRep.symmDiff, RectRep.restrict, h1, h2]
        exact mem_iUnion.2 ⟨2 * i, y, by rw [hK]; exact ⟨hy, hx2⟩, by rw [hF]⟩
      · rcases mem_iUnion.1 hx2 with ⟨i, y, hy, rfl⟩
        have h1 : (2 * i + 1) % 2 = 1 := by omega
        have h2 : (2 * i + 1) / 2 = i := by omega
        have hF : (R₁.symmDiff R₂).F (2 * i + 1) = R₂.F i := by
          simp [RectRep.symmDiff, RectRep.restrict, h1, h2]
        have hK : (R₁.symmDiff R₂).K (2 * i + 1) = R₂.K i ∩ R₂.F i ⁻¹' R₁.carrierᶜ := by
          simp [RectRep.symmDiff, RectRep.restrict, h1, h2]
        exact mem_iUnion.2 ⟨2 * i + 1, y, by rw [hK]; exact ⟨hy, hx1⟩, by rw [hF]⟩
  have htri : (R₁.symmDiff R₂).carrier ∆ (I₁.add I₂).oddCarrier ⊆
      (R₁.carrier ∆ I₁.oddCarrier) ∪ (R₂.carrier ∆ I₂.oddCarrier) ∪ (Inf₁ ∪ Inf₂) := by
    rw [hcar_sd]
    intro x hx
    by_cases h1 : x ∈ R₁.carrier ∆ I₁.oddCarrier
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ∈ R₂.carrier ∆ I₂.oddCarrier
      · exact Or.inl (Or.inr h2)
      · refine Or.inr (hsd_sub ?_)
        simp only [mem_symmDiff] at hx h1 h2 ⊢
        tauto
  refine le_antisymm ((hausdorffArea_mono _ _ htri).trans ?_) bot_le
  calc hausdorffArea (riemDist g) k
        ((R₁.carrier ∆ I₁.oddCarrier) ∪ (R₂.carrier ∆ I₂.oddCarrier) ∪ (Inf₁ ∪ Inf₂))
      ≤ hausdorffArea (riemDist g) k ((R₁.carrier ∆ I₁.oddCarrier) ∪ (R₂.carrier ∆ I₂.oddCarrier)) +
        hausdorffArea (riemDist g) k (Inf₁ ∪ Inf₂) := hausdorffArea_union_le _ _ _ _
    _ ≤ (hausdorffArea (riemDist g) k (R₁.carrier ∆ I₁.oddCarrier) +
          hausdorffArea (riemDist g) k (R₂.carrier ∆ I₂.oddCarrier)) +
        (hausdorffArea (riemDist g) k Inf₁ + hausdorffArea (riemDist g) k Inf₂) :=
        add_le_add (hausdorffArea_union_le _ _ _ _) (hausdorffArea_union_le _ _ _ _)
    _ = 0 := by
        rw [hR₁ g hg, hR₂ g hg, hausdorffArea_infCovered_eq_zero I₁ g hg,
          hausdorffArea_infCovered_eq_zero I₂ g hg]
        simp

/-! ### Part 5: `IsMod2Cycle.add`, `IsMod2Boundary.add`, and `AddCommGroup (Mod2Cycle m M)` -/

theorem IsMod2Cycle.zero : IsMod2Cycle (0 : RectChain m M) := fun _ => by
  refine ⟨IntRectCurrent.zero _ m, IntRectCurrent.zero _ (m - 1), ?_, fun α => ?_⟩
  · refine ⟨RectRep.zero m M, rfl, fun g _ => ?_⟩
    have hcar : (RectRep.zero m M).carrier = ∅ := by simp [RectRep.carrier, RectRep.zero]
    have hodd : (IntRectCurrent.zero (canonicalAmbient M) m).oddCarrier = ∅ :=
      IntRectCurrent.oddCarrier_eq_empty_of_theta_zero _ (fun _ => rfl)
    rw [hcar, hodd, symmDiff_self]
    exact hausdorffArea_empty (riemDist g) m
  · simp [IntRectCurrent.eval, IntRectCurrent.zero]

/-- Exterior derivative of a `TestForm` is a `TestForm`. -/
noncomputable def TestForm.extDerivForm {N' k : ℕ} (η : TestForm N' k) : TestForm N' (k + 1) :=
  ⟨testDifferential η, by
    have hcd : ContDiff ℝ ∞ (extDeriv η.1) := by
      have h1 : extDeriv η.1 =
          fun x => ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eu N') ℝ (fderiv ℝ η.1 x) :=
        rfl
      rw [h1]
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eu N') ℝ).contDiff.comp
        (η.2.1.fderiv_right (m := ∞) (by simp))
    have hsupp : HasCompactSupport (extDeriv η.1) := by
      have h1 : extDeriv η.1 =
          fun x => ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eu N') ℝ (fderiv ℝ η.1 x) :=
        rfl
      rw [h1]
      exact (η.2.2.fderiv ℝ).comp_left (map_zero _)
    exact ⟨hcd, hsupp⟩⟩

/-- Cast a `TestForm` along an equality of degrees. -/
noncomputable def TestForm.castDegree {N' k₁ k₂ : ℕ} (h : k₁ = k₂) (η : TestForm N' k₁) :
    TestForm N' k₂ :=
  ⟨fun x => h ▸ η.1 x, by subst h; exact η.2⟩

/-- Negating multiplicities of an integer rectifiable current. -/
def IntRectCurrent.neg {A : Ambient M} {k : ℕ} (I : IntRectCurrent A k) : IntRectCurrent A k where
  F := I.F
  K := I.K
  θ := fun j => -(I.θ j)
  piece := I.piece
  finite := fun g hg => by
    have h1 : ∀ j, Int.natAbs (-(I.θ j)) = Int.natAbs (I.θ j) := fun j => Int.natAbs_neg _
    simpa [h1] using I.finite g hg

theorem IntRectCurrent.eval_neg {A : Ambient M} {k : ℕ} (I : IntRectCurrent A k)
    (η : Eu A.N → Eu A.N [⋀^Fin k]→L[ℝ] ℝ) :
    I.neg.eval η = -(I.eval η) := by
  unfold eval neg
  simp only [Int.cast_neg, neg_mul, tsum_neg]

theorem IsMod2Cycle.add {S T : RectChain m M} (hS : IsMod2Cycle S) (hT : IsMod2Cycle T) :
    IsMod2Cycle (S + T) := fun hm => by
  obtain ⟨IS, IRS, hrepS, hbdS⟩ := hS hm
  obtain ⟨IT, IRT, hrepT, hbdT⟩ := hT hm
  refine ⟨IS.add IT, IRS.add IRT, hrepS.add hrepT, fun α => ?_⟩
  let dα : TestForm (canonicalAmbient M).N m :=
    (TestForm.extDerivForm α).castDegree (by omega : m - 1 + 1 = m)
  have h1 := IS.eval_add IT dα
  have h2 := IRS.eval_add IRT α
  change (IS.add IT).eval dα.1 = 2 * (IRS.add IRT).eval α.1
  rw [h1, h2]
  dsimp only [dα, TestForm.castDegree, TestForm.extDerivForm]
  rw [hbdS α, hbdT α]; ring

/-- Mod-2 boundary is closed under addition. -/
theorem IsMod2Boundary.add {Q₁ Q₂ : RectChain (m + 1) M} {T₁ T₂ : RectChain m M}
    (h₁ : IsMod2Boundary Q₁ T₁) (h₂ : IsMod2Boundary Q₂ T₂) :
    IsMod2Boundary (Q₁ + Q₂) (T₁ + T₂) := by
  rcases h₁ with ⟨IQ₁, IT₁, IR₁, hQ₁, hT₁, hev₁, hIR₁⟩
  rcases h₂ with ⟨IQ₂, IT₂, IR₂, hQ₂, hT₂, hev₂, hIR₂⟩
  refine ⟨IQ₁.add IQ₂, IT₁.add IT₂, IR₁.add IR₂, hQ₁.add hQ₂, hT₁.add hT₂, fun η => ?_, fun hm => ?_⟩
  · have hQ := IQ₁.eval_add IQ₂ (TestForm.extDerivForm η)
    have hT := IT₁.eval_add IT₂ η
    have hR := IR₁.eval_add IR₂ η
    change (IQ₁.add IQ₂).eval (TestForm.extDerivForm η).1 =
      (IT₁.add IT₂).eval η.1 + 2 * (IR₁.add IR₂).eval η.1
    rw [hQ, hT, hR]
    dsimp only [TestForm.extDerivForm]
    rw [hev₁ η, hev₂ η]; ring
  · obtain ⟨IRb₁, h₁b⟩ := hIR₁ hm
    obtain ⟨IRb₂, h₂b⟩ := hIR₂ hm
    refine ⟨IRb₁.add IRb₂, fun α => ?_⟩
    let dα : TestForm (canonicalAmbient M).N m :=
      (TestForm.extDerivForm α).castDegree (by omega : m - 1 + 1 = m)
    have hR := IR₁.eval_add IR₂ dα
    have hRb := IRb₁.eval_add IRb₂ α
    change (IR₁.add IR₂).eval dα.1 = (IRb₁.add IRb₂).eval α.1
    rw [hR, hRb]
    dsimp only [dα, TestForm.castDegree, TestForm.extDerivForm]
    rw [h₁b α, h₂b α]

/-- Every mod-2 boundary is a mod-2 cycle (`∂(∂ Q) = 0 mod 2` via `extDeriv_extDeriv = 0`). -/
theorem IsMod2Boundary.isMod2Cycle {Q : RectChain (m + 1) M} {T : RectChain m M}
    (h : IsMod2Boundary Q T) : IsMod2Cycle T := by
  cases m with
  | zero => intro hm; omega
  | succ m' =>
    intro hm
    rcases h with ⟨IQ, IT, IR, _, hT, hev, hIR⟩
    obtain ⟨IRb, hRb⟩ := hIR hm
    refine ⟨IT, IRb.neg, hT, fun α => ?_⟩
    let dα : TestForm (canonicalAmbient M).N (m' + 1) := TestForm.extDerivForm α
    have hdd : extDeriv dα.1 = 0 := extDeriv_extDeriv α.2.1 (by simp)
    have hQ0 : IQ.eval (extDeriv dα.1) = 0 := by
      rw [hdd]
      unfold IntRectCurrent.eval
      have hterm0 : ∀ j : ℕ, (IQ.θ j : ℝ) * ∫ y in IQ.K j,
          (0 : Eu (canonicalAmbient M).N → Eu (canonicalAmbient M).N [⋀^Fin (m' + 1 + 1)]→L[ℝ] ℝ)
            ((canonicalAmbient M).e.1 (IQ.F j y))
            (fun i => mfderiv (𝓡 (m' + 1 + 1)) (𝓡 (canonicalAmbient M).N)
              ((canonicalAmbient M).e.1 ∘ IQ.F j) y (EuclideanSpace.single i (1 : ℝ))) = 0 := fun j => by
        have hzero : (fun y : Eu (m' + 1 + 1) =>
            (0 : Eu (canonicalAmbient M).N → Eu (canonicalAmbient M).N [⋀^Fin (m' + 1 + 1)]→L[ℝ] ℝ)
              ((canonicalAmbient M).e.1 (IQ.F j y))
              (fun i => mfderiv (𝓡 (m' + 1 + 1)) (𝓡 (canonicalAmbient M).N)
                ((canonicalAmbient M).e.1 ∘ IQ.F j) y (EuclideanSpace.single i (1 : ℝ)))) = 0 :=
          funext fun _ => rfl
        rw [hzero]; simp
      simp_rw [hterm0]
      exact tsum_zero
    have hstep := hev dα
    rw [testDifferential, hQ0] at hstep
    have hRstep : IR.eval dα.1 = IRb.eval α.1 := hRb α
    rw [hRstep] at hstep
    rw [IntRectCurrent.eval_neg]
    change IT.eval dα.1 = 2 * -(IRb.eval α.1)
    linarith

namespace Mod2Cycle

noncomputable instance : Zero (Mod2Cycle m M) := ⟨⟨RectChain.zero m M, IsMod2Cycle.zero⟩⟩
noncomputable instance : Add (Mod2Cycle m M) := ⟨fun S T => ⟨S.1 + T.1, S.2.add T.2⟩⟩
noncomputable instance : Neg (Mod2Cycle m M) := ⟨id⟩
noncomputable instance : Sub (Mod2Cycle m M) := ⟨fun S T => ⟨S.1 + T.1, S.2.add T.2⟩⟩

@[simp] theorem val_zero : ((0 : Mod2Cycle m M).1 : RectChain m M) = RectChain.zero m M := rfl
@[simp] theorem val_add (S T : Mod2Cycle m M) : (S + T).1 = S.1 + T.1 := rfl
@[simp] theorem val_sub (S T : Mod2Cycle m M) : (S - T).1 = S.1 - T.1 := rfl
@[simp] theorem val_neg (S : Mod2Cycle m M) : (-S).1 = S.1 := rfl

noncomputable instance : AddCommGroup (Mod2Cycle m M) where
  add := (· + ·)
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero := 0
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel a := Subtype.ext (RectChain.add_self a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)

theorem val_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Mod2Cycle m M) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add, ih]

/-- **Equation (9) on `Mod2Cycle`:** mass of a sum of perturbations supported in
pairwise disjoint open sets `U_i`. -/
theorem mass_add_sum_disjoint {ι : Type*} [DecidableEq ι] (g : SymTensor n M) (hg : g ∈ Met n M)
    (T₀ : Mod2Cycle m M) (I : Finset ι) (U : ι → Set M) (hU : ∀ i ∈ I, IsOpen (U i))
    (hdisj : (I : Set ι).PairwiseDisjoint U)
    (D : ι → Mod2Cycle m M) (hD : ∀ i ∈ I, (D i).1.support ⊆ U i) :
    (T₀ + ∑ i ∈ I, D i).mass g hg =
      (T₀.1.restrict (⋃ i ∈ I, U i)ᶜ
        (MeasurableSet.biUnion I.countable_toSet fun i hi => (hU i hi).measurableSet).compl).mass g hg +
      ∑ i ∈ I.attach, ((T₀ + D i.1).1.restrict (U i.1) (hU i.1 i.2).measurableSet).mass g hg := by
  have h1 := RectChain.mass_add_sum_disjoint g hg T₀.1 I U hU hdisj (fun i => (D i).1) hD
  have hval : (T₀ + ∑ i ∈ I, D i).1 = T₀.1 + ∑ i ∈ I, (D i).1 := by
    rw [val_add, val_finsetSum]
  change (T₀ + ∑ i ∈ I, D i).1.mass g hg = _
  rw [hval]
  exact h1

end Mod2Cycle

end MinimalEquidistribution
