/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Surface.AreaGeom

/-!
# Pull-back tensors and projections onto normal spaces

A smooth map `F : S → ℝ^N` and a smooth field of scalar products on `ℝ^N` along `F` give a smooth
symmetric tensor on `S`. If this tensor is a metric, then the orthogonal projections onto the normal
spaces of `F` form a smooth function.
-/

@[expose] public section

open scoped Manifold ContDiff Topology Matrix
open MeasureTheory Set Filter

namespace DistinctAreas

namespace AreaAux

variable {m N : ℕ} {S : ClosedManifold m} (B : Ambient S)

/-- The pull-back of a smooth field of scalar products along a smooth map is a smooth tensor. -/
theorem exists_pullback {F : S → Eu N} (hF : ContMDiff (𝓡 m) (𝓡 N) ∞ F)
    {b : S → BForm (Eu N)} (hb : ContMDiff (𝓡 m) 𝓘(ℝ, BForm (Eu N)) ∞ b)
    (hs : ∀ x v w, BForm.bil (b x) v w = BForm.bil (b x) w v) :
    ∃ h : SymTensor m S, ∀ (x : S) (v w : Eu m), form h x v w =
      BForm.bil (b x) (dS F x v) (dS F x w) := by
  let DF : S → Eu m →L[ℝ] Eu N := dS F
  let Γ : S → Bil m := fun x =>
    (BForm.bil (b x) : Eu N →L[ℝ] Eu N →L[ℝ] ℝ).bilinearComp (DF x) (DF x)
  have key : ∀ p : S, ContDiffOn ℝ ∞ (fun z : ℝ × Eu m => pull (chartD p z.2)
      (Γ ((chartAt (Eu m) p).symm z.2))) (univ ×ˢ (chartAt (Eu m) p).target) := by
    intro p
    have h3 : ContDiffOn ℝ ∞ (F ∘ (chartAt (Eu m) p).symm) (chartAt (Eu m) p).target :=
      fun y hy => (contDiffAt_comp_chart_symm S hF p hy).contDiffWithinAt
    have h4 : ContDiffOn ℝ ∞ (fderiv ℝ (F ∘ (chartAt (Eu m) p).symm)) (chartAt (Eu m) p).target :=
      h3.fderiv_of_isOpen (chartAt (Eu m) p).open_target (by simp)
    have h5 : ContDiffOn ℝ ∞ (b ∘ (chartAt (Eu m) p).symm) (chartAt (Eu m) p).target :=
      fun y hy => (contDiffAt_comp_chart_symm S hb p hy).contDiffWithinAt
    have h6 : ∀ y ∈ (chartAt (Eu m) p).target, ∀ v : Eu m,
        DF ((chartAt (Eu m) p).symm y) (chartD p y v) =
          fderiv ℝ (F ∘ (chartAt (Eu m) p).symm) y v := by
      intro y hy v
      have h7 : MDifferentiableAt (𝓡 m) (𝓡 m) (chartAt (Eu m) p).symm y :=
        (contMDiffOn_chart_symm (I := 𝓡 m) (n := ∞).contMDiffAt
          ((chartAt (Eu m) p).open_target.mem_nhds hy)).mdifferentiableAt (by simp)
      have h8 : MDifferentiableAt (𝓡 m) (𝓡 N) F ((chartAt (Eu m) p).symm y) :=
        (hF _).mdifferentiableAt (by simp)
      have h9 := mfderiv_comp y h8 h7
      rw [← mfderiv_flat]
      exact (DFunLike.congr_fun h9 v).symm
    have h2 : ContDiffOn ℝ ∞ (fun y => pull (chartD p y) (Γ ((chartAt (Eu m) p).symm y)))
        (chartAt (Eu m) p).target := by
      rw [contDiffOn_clm_apply]
      intro v
      rw [contDiffOn_clm_apply]
      intro w
      have h10 : ContDiffOn ℝ ∞ (fun y => BForm.bil (b ((chartAt (Eu m) p).symm y))
          (fderiv ℝ (F ∘ (chartAt (Eu m) p).symm) y v)
          (fderiv ℝ (F ∘ (chartAt (Eu m) p).symm) y w)) (chartAt (Eu m) p).target :=
        (((BForm.bil (V := Eu N)).contDiff.comp_contDiffOn h5).clm_apply
          (h4.clm_apply contDiffOn_const)).clm_apply (h4.clm_apply contDiffOn_const)
      refine h10.congr fun y hy => ?_
      rw [← h6 y hy v, ← h6 y hy w]
      rfl
    exact h2.comp contDiffOn_snd fun z hz => hz.2
  have h1 := (contMDiff_section_iff (M := S) fun _ x => Γ x).2 key
  exact ⟨⟨⟨fun x => Γ x, h1.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)⟩,
    fun x v w => hs x _ _⟩, fun x v w => rfl⟩

/-- The projection for a scalar product `b`, vectors `T a` and coefficients `g`. -/
noncomputable def projOp {K : ℕ} (q : BForm (Eu N) × (Fin K → Eu N) × (Fin K → Fin K → ℝ)) :
    Eu N →L[ℝ] Eu N :=
  ContinuousLinearMap.id ℝ (Eu N) - ∑ a, ∑ a', q.2.2 a a' •
    (BForm.bil q.1 (q.2.1 a)).smulRight (q.2.1 a')

/-- The values of the projection. -/
theorem projOp_apply {K : ℕ} (q : BForm (Eu N) × (Fin K → Eu N) × (Fin K → Fin K → ℝ))
    (w : Eu N) : projOp q w =
      w - ∑ a, ∑ a', q.2.2 a a' • BForm.bil q.1 (q.2.1 a) w • q.2.1 a' := by
  simp [projOp, sum_apply]

/-- The projection depends smoothly on its data. -/
theorem contDiff_projOp {K : ℕ} : ContDiff ℝ ∞ (projOp (N := N) (K := K)) := by
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [projOp_apply]
  have h1 : ∀ a, ContDiff ℝ ∞ fun q : BForm (Eu N) × (Fin K → Eu N) × (Fin K → Fin K → ℝ) =>
      q.2.1 a := fun a => contDiff_pi.1 (contDiff_fst.comp contDiff_snd) a
  have h2 : ∀ a a', ContDiff ℝ ∞ fun q : BForm (Eu N) × (Fin K → Eu N) × (Fin K → Fin K → ℝ) =>
      q.2.2 a a' := fun a a' =>
        contDiff_pi.1 (contDiff_pi.1 (contDiff_snd.comp contDiff_snd) a) a'
  have h3 : ContDiff ℝ ∞ fun q : BForm (Eu N) × (Fin K → Eu N) × (Fin K → Fin K → ℝ) =>
      BForm.bil q.1 := (BForm.bil (V := Eu N)).contDiff.comp contDiff_fst
  exact contDiff_const.sub (ContDiff.sum fun a _ => ContDiff.sum fun a' _ =>
    (h2 a a').smul (((h3.clm_apply (h1 a)).clm_apply contDiff_const).smul (h1 a')))

variable {h : SymTensor m S} (hh : h ∈ Met m S) (F : Smth S (Eu N)) (b : Smth S (BForm (Eu N)))
  (hs : ∀ x v w, BForm.bil (b x) v w = BForm.bil (b x) w v)
  (hF : ∀ (x : S) (v w : Eu m), form h x v w =
      BForm.bil (b x) (dS F x v) (dS F x w))

/-- The properties of the orthogonal projection onto the normal space at `x`. -/
def IsNormalProj (x : S) (P : Eu N →L[ℝ] Eu N) : Prop :=
  (∀ v : Eu m, P (dS F x v) = 0) ∧
    (∀ (v : Eu m) (w : Eu N), BForm.bil (b x) (dS F x v) (P w) = 0) ∧
    ∀ w : Eu N, (∀ v : Eu m, BForm.bil (b x) (dS F x v) w = 0) → P w = w

include B hh hF

/-- The matrix of the metric is the Gram matrix of the derivatives of `F`. -/
theorem matH_inv_mul (x : S) : (matH h x)⁻¹ * (Matrix.of fun i j => BForm.bil (b x)
    (dS F x (EuclideanSpace.single i (1 : ℝ)))
    (dS F x (EuclideanSpace.single j (1 : ℝ)))) = 1 := by
  have h1 : (Matrix.of fun i j => BForm.bil (b x)
      (dS F x (EuclideanSpace.single i (1 : ℝ)))
      (dS F x (EuclideanSpace.single j (1 : ℝ)))) = matH h x := by
    ext i j
    exact (hF x _ _).symm
  rw [h1, Matrix.inv_eq_left_inv (inv_matG_mul B hh x)]
  exact inv_matG_mul B hh x

include hs

/-- The decomposition of a vector into its normal part and its tangential part. -/
theorem exists_decomposition (x : S) (w : Eu N) :
    ∃ v : Eu m, ∀ v' : Eu m, BForm.bil (b x) (dS F x v')
      (w - dS F x v) = 0 := by
  have h1 := projection_formula (BForm.bil (b x)) (hs x)
    (fun i => dS F x (EuclideanSpace.single i (1 : ℝ)))
    (matH_inv_mul B hh F b hF x)
  let DF : Eu m →L[ℝ] Eu N := dS F x
  let v : Eu m := ∑ i, ∑ j, (matH h x)⁻¹ i j •
    BForm.bil (b x) (DF (EuclideanSpace.single i (1 : ℝ))) w • EuclideanSpace.single j (1 : ℝ)
  have h2 : DF v = ∑ i, ∑ j, (matH h x)⁻¹ i j •
      BForm.bil (b x) (DF (EuclideanSpace.single i (1 : ℝ))) w •
        DF (EuclideanSpace.single j (1 : ℝ)) := by
    simp only [v, map_sum, map_smul]
  refine ⟨v, fun v' => ?_⟩
  change BForm.bil (b x) (DF v') (w - DF v) = 0
  rw [map_sum_single DF v']
  simp only [map_sum, map_smul, sum_apply, smul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_sub, h2]
  have h3 := (h1 k).2 w
  rw [show BForm.bil (b x) (DF (EuclideanSpace.single k (1 : ℝ))) (∑ i, ∑ j, (matH h x)⁻¹ i j •
      BForm.bil (b x) (DF (EuclideanSpace.single i (1 : ℝ))) w •
        DF (EuclideanSpace.single j (1 : ℝ))) =
      BForm.bil (b x) (DF (EuclideanSpace.single k (1 : ℝ))) w from h3, sub_self, smul_zero]

/-- The scalar product is the sum of the scalar products of the normal and the tangential parts. -/
theorem bil_normalProj {x : S} {P : Eu N →L[ℝ] Eu N} (hP : IsNormalProj F b x P) (v w : Eu N) :
    BForm.bil (b x) (P v) (P w) + BForm.bil (b x) (v - P v) (w - P w) = BForm.bil (b x) v w := by
  have h1 : ∀ w : Eu N, ∃ u : Eu m, w - P w = dS F x u := by
    intro w
    obtain ⟨u, hu⟩ := exists_decomposition B hh F b hs hF x w
    refine ⟨u, ?_⟩
    have h2 := hP.2.2 _ hu
    rw [map_sub, hP.1 u, sub_zero] at h2
    rw [h2, sub_sub_cancel]
  obtain ⟨u, hu⟩ := h1 v
  obtain ⟨u', hu'⟩ := h1 w
  have h3 : BForm.bil (b x) (v - P v) (P w) = 0 := by rw [hu]; exact hP.2.1 u w
  have h4 : BForm.bil (b x) (P v) (w - P w) = 0 := by rw [hs, hu']; exact hP.2.1 u' v
  have h5 : BForm.bil (b x) v w =
      BForm.bil (b x) (P v + (v - P v)) (P w + (w - P w)) := by
    rw [add_sub_cancel, add_sub_cancel]
  rw [h5]
  simp only [map_add, add_apply]
  rw [h3, h4]
  ring

/-- **The projections onto the normal spaces form a smooth function.** -/
theorem exists_projection : ∃ P : Smth S (Eu N →L[ℝ] Eu N), ∀ x, IsNormalProj F b x (P x) := by
  have h1 : ContMDiff (𝓡 m) 𝓘(ℝ, Fin B.N → Fin B.N → ℝ) ∞
      fun x : S => fun a a' => (matG B h (emb B x))⁻¹ a a' := by
    have h2 : ContDiff ℝ ∞ fun z : Eu B.N => fun a a' => (matG B h z)⁻¹ a a' :=
      contDiff_pi.2 fun a => contDiff_pi.2 fun a' => contDiff_inv (fun c d =>
        (((BForm.bil (V := Eu B.N)).contDiff.comp (contDiff_metric B h)).clm_apply
          contDiff_const).clm_apply contDiff_const) (matG_det_ne_zero B hh) a a'
    exact h2.comp_contMDiff B.e.2.1
  have h2 : ContMDiff (𝓡 m) 𝓘(ℝ, Eu N →L[ℝ] Eu N) ∞ fun x : S =>
      projOp (b x, B.D F x, fun a a' => (matG B h (emb B x))⁻¹ a a') :=
    contDiff_projOp.comp_contMDiff
      (b.contMDiff.prodMk_space ((B.contMDiff_D F.contMDiff).prodMk_space h1))
  refine ⟨⟨_, h2⟩, fun x => ?_⟩
  let t : Fin m → Eu N := fun i =>
    dS F x (EuclideanSpace.single i (1 : ℝ))
  have h3 : ∀ w : Eu N, projOp (b x, B.D F x, fun a a' => (matG B h (emb B x))⁻¹ a a') w =
      w - ∑ i, ∑ j, (matH h x)⁻¹ i j • BForm.bil (b x) (t i) w • t j := by
    intro w
    rw [projOp_apply]
    congr 1
    exact sum_frame B hh ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Eu N →L[ℝ] Eu N) ∘L
      (BForm.bil (b x)).flip w) F.contMDiff F.contMDiff x
  have h4 := projection_formula (BForm.bil (b x)) (hs x) t (matH_inv_mul B hh F b hF x)
  have h5 : ∀ v : Eu m, dS F x v = ∑ i, v i • t i := fun v =>
    map_sum_single (dS F x) v
  refine ⟨fun v => ?_, fun v w => ?_, fun w hw => ?_⟩
  · change projOp _ _ = 0
    rw [h5, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, h3, (h4 k).1, sub_self, smul_zero]
  · change BForm.bil (b x) _ (projOp _ _) = 0
    rw [h5, map_sum, sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, smul_apply, h3, map_sub, (h4 k).2, sub_self, smul_zero]
  · change projOp _ _ = w
    rw [h3]
    have h6 : ∀ i, BForm.bil (b x) (t i) w = 0 := fun i => hw _
    simp [h6]

end AreaAux

end DistinctAreas
