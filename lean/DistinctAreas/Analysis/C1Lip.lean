/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.Superposition

/-!
# Maps that are bounded and Lipschitz together with their derivative

On bounded sets the superposition operators, and all functionals that are built from them, are
bounded and Lipschitz, and so are their derivatives. This gives the uniform Lipschitz bound in the
time that the compactness theorem in `Analysis/Proper` needs.
-/

@[expose] public section

open scoped ContDiff Topology BoundedContinuousFunction
open Set Metric

set_option linter.unusedSectionVars false

namespace DistinctAreas

section Def

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `f` is bounded and Lipschitz on the set `s`. -/
def BLip (f : E → F) (s : Set E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ s, ‖f x‖ ≤ C) ∧ ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x - y‖

/-- `f` is differentiable at the points of `s`, and `f` and its derivative are bounded and Lipschitz
on `s`. -/
def C1Lip (f : E → F) (s : Set E) : Prop :=
  BLip f s ∧ BLip (fderiv ℝ f) s ∧ ∀ x ∈ s, DifferentiableAt ℝ f x

end Def

section Rules

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {s : Set E}

theorem BLip.congr {f g : E → F} (hf : BLip f s) (h : ∀ x ∈ s, g x = f x) : BLip g s := by
  obtain ⟨C, h0, h1, h2⟩ := hf
  exact ⟨C, h0, fun x hx => by rw [h x hx]; exact h1 x hx,
    fun x hx y hy => by rw [h x hx, h y hy]; exact h2 x hx y hy⟩

theorem blip_const (c : F) : BLip (fun _ : E => c) s :=
  ⟨‖c‖, norm_nonneg c, fun _ _ => le_rfl, fun x _ y _ => by
    simp only [sub_self, norm_zero]; positivity⟩

/-- A bounded linear map is bounded and Lipschitz on bounded sets. -/
theorem blip_clm (L : E →L[ℝ] F) (hs : Bornology.IsBounded s) : BLip L s := by
  obtain ⟨R, hR⟩ := hs.exists_norm_le
  refine ⟨‖L‖ * max R 1, by positivity, fun x hx => ?_, fun x _ y _ => ?_⟩
  · exact L.le_opNorm_of_le ((hR x hx).trans (le_max_left _ _))
  · rw [← map_sub]
    refine (L.le_opNorm _).trans ?_
    gcongr
    exact le_mul_of_one_le_right (norm_nonneg _) (le_max_right _ _)

/-- The composition of two bounded Lipschitz maps. -/
theorem BLip.comp {g : F → G} {f : E → F} {t : Set F} (hg : BLip g t) (hf : BLip f s)
    (hst : MapsTo f s t) : BLip (g ∘ f) s := by
  obtain ⟨C, hC, h1, h2⟩ := hg
  obtain ⟨D, hD, -, h4⟩ := hf
  refine ⟨C * max D 1, by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · exact (h1 _ (hst hx)).trans (le_mul_of_one_le_right hC (le_max_right _ _))
  · calc ‖g (f x) - g (f y)‖ ≤ C * ‖f x - f y‖ := h2 _ (hst hx) _ (hst hy)
      _ ≤ C * (D * ‖x - y‖) := by gcongr; exact h4 x hx y hy
      _ ≤ C * max D 1 * ‖x - y‖ := by
        rw [mul_assoc]; gcongr; exact le_max_left _ _

/-- The sum of two bounded Lipschitz maps. -/
theorem BLip.add {f g : E → F} (hf : BLip f s) (hg : BLip g s) : BLip (fun x => f x + g x) s := by
  obtain ⟨C, hC, h1, h2⟩ := hf
  obtain ⟨D, hD, h3, h4⟩ := hg
  refine ⟨C + D, by positivity,
    fun x hx => (norm_add_le _ _).trans (add_le_add (h1 x hx) (h3 x hx)),
    fun x hx y hy => ?_⟩
  calc ‖f x + g x - (f y + g y)‖ = ‖(f x - f y) + (g x - g y)‖ := by congr 1; abel
    _ ≤ C * ‖x - y‖ + D * ‖x - y‖ :=
      (norm_add_le _ _).trans (add_le_add (h2 x hx y hy) (h4 x hx y hy))
    _ = _ := by ring

theorem BLip.prodMk {f : E → F} {g : E → G} (hf : BLip f s) (hg : BLip g s) :
    BLip (fun x => (f x, g x)) s := by
  obtain ⟨C, hC, h1, h2⟩ := hf
  obtain ⟨D, hD, h3, h4⟩ := hg
  refine ⟨max C D, le_max_of_le_left hC, fun x hx => max_le_max (h1 x hx) (h3 x hx),
    fun x hx y hy => ?_⟩
  refine max_le ((h2 x hx y hy).trans ?_) ((h4 x hx y hy).trans ?_)
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

/-- A bounded bilinear map of two bounded Lipschitz maps. -/
theorem BLip.bilinear (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} (hf : BLip f s)
    (hg : BLip g s) : BLip (fun x => B (f x) (g x)) s := by
  obtain ⟨C, hC, h1, h2⟩ := hf
  obtain ⟨D, hD, h3, h4⟩ := hg
  refine ⟨2 * (‖B‖ * C * D), by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have h5 := B.le_of_opNorm₂_le_of_le le_rfl (h1 x hx) (h3 x hx)
    have : 0 ≤ ‖B‖ * C * D := by positivity
    linarith
  · have e : B (f x) (g x) - B (f y) (g y) = B (f x - f y) (g x) + B (f y) (g x - g y) := by
      simp
    rw [e]
    calc ‖B (f x - f y) (g x) + B (f y) (g x - g y)‖
        ≤ ‖B‖ * (C * ‖x - y‖) * D + ‖B‖ * C * (D * ‖x - y‖) :=
          (norm_add_le _ _).trans (add_le_add
            (B.le_of_opNorm₂_le_of_le le_rfl (h2 x hx y hy) (h3 x hx))
            (B.le_of_opNorm₂_le_of_le le_rfl (h1 y hy) (h4 x hx y hy)))
      _ = _ := by ring

theorem C1Lip.congr_deriv {f : E → F} {f' : E → E →L[ℝ] F} (hf : BLip f s) (hf' : BLip f' s)
    (h : ∀ x ∈ s, HasFDerivAt f (f' x) x) : C1Lip f s :=
  ⟨hf, hf'.congr fun x hx => (h x hx).fderiv, fun x hx => (h x hx).differentiableAt⟩

/-- A bounded linear map is bounded and Lipschitz on bounded sets, together with its derivative. -/
theorem c1lip_clm (L : E →L[ℝ] F) (hs : Bornology.IsBounded s) : C1Lip L s :=
  C1Lip.congr_deriv (blip_clm L hs) (blip_const L) fun _ _ => L.hasFDerivAt

/-- The sum of two maps that are bounded and Lipschitz together with their derivatives. -/
theorem C1Lip.add {f g : E → F} (hf : C1Lip f s) (hg : C1Lip g s) :
    C1Lip (fun x => f x + g x) s :=
  C1Lip.congr_deriv (hf.1.add hg.1) (hf.2.1.add hg.2.1) fun x hx =>
    (hf.2.2 x hx).hasFDerivAt.add (hg.2.2 x hx).hasFDerivAt

theorem C1Lip.prodMk {f : E → F} {g : E → G} (hf : C1Lip f s) (hg : C1Lip g s) :
    C1Lip (fun x => (f x, g x)) s := by
  let P : (E →L[ℝ] F) × (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] F × G) :=
    ((ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv :
      ((E →L[ℝ] F) × (E →L[ℝ] G)) ≃L[ℝ] (E →L[ℝ] F × G))
  have h1 : BLip (fun x => P (fderiv ℝ f x, fderiv ℝ g x)) s := by
    obtain ⟨C, hC, h2, h3⟩ := hf.2.1.prodMk hg.2.1
    have hP : ∀ z, ‖P z‖ = ‖z‖ := (ContinuousLinearMap.prodₗᵢ ℝ).norm_map
    exact ⟨C, hC, fun x hx => (hP _).trans_le (h2 x hx),
      fun x hx y hy => by rw [← map_sub, hP]; exact h3 x hx y hy⟩
  exact C1Lip.congr_deriv (hf.1.prodMk hg.1) h1 fun x hx =>
    (hf.2.2 x hx).hasFDerivAt.prodMk (hg.2.2 x hx).hasFDerivAt

/-- The composition of two maps that are bounded and Lipschitz together with their derivatives. -/
theorem C1Lip.comp {g : F → G} {f : E → F} {t : Set F} (hg : C1Lip g t) (hf : C1Lip f s)
    (hst : MapsTo f s t) : C1Lip (g ∘ f) s :=
  C1Lip.congr_deriv (hg.1.comp hf.1 hst)
    (BLip.bilinear (ContinuousLinearMap.compL ℝ E F G) (hg.2.1.comp hf.1 hst) hf.2.1)
    fun x hx => (hg.2.2 _ (hst hx)).hasFDerivAt.comp x (hf.2.2 x hx).hasFDerivAt

/-- A bounded bilinear map of two maps that are bounded and Lipschitz together with their
derivatives. -/
theorem C1Lip.bilinear (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} (hf : C1Lip f s)
    (hg : C1Lip g s) : C1Lip (fun x => B (f x) (g x)) s := by
  have h1 : BLip (fun x => (ContinuousLinearMap.compL ℝ E G H (B (f x))) (fderiv ℝ g x) +
      (ContinuousLinearMap.compL ℝ E F H (B.flip (g x))) (fderiv ℝ f x)) s := by
    refine BLip.add ?_ ?_
    · exact BLip.bilinear ((ContinuousLinearMap.compL ℝ E G H) ∘L B) hf.1 hg.2.1
    · exact BLip.bilinear ((ContinuousLinearMap.compL ℝ E F H) ∘L B.flip) hg.1 hf.2.1
  refine C1Lip.congr_deriv (BLip.bilinear B hf.1 hg.1) h1 fun x hx => ?_
  have h2 := B.hasFDerivAt_of_bilinear (hf.2.2 x hx).hasFDerivAt (hg.2.2 x hx).hasFDerivAt
  convert h2 using 1
  ext v
  simp [ContinuousLinearMap.precompR, ContinuousLinearMap.precompL]

end Rules

section Superposition

variable {Z : Type*} [TopologicalSpace Z] {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Superposition with a `C¹` map is bounded and Lipschitz on balls. -/
theorem blip_superpose {G : V → W} (hG : ContDiff ℝ 1 G) (R : ℝ) :
    BLip (superpose (Z := Z) hG.continuous) (closedBall 0 R) := by
  obtain ⟨C, hC, h1⟩ := exists_bound_comp hG.continuous R
  obtain ⟨D, hD, h2⟩ := exists_bound_comp (hG.continuous_fderiv one_ne_zero) R
  refine ⟨max C D, le_max_of_le_left hC, fun h hh => ?_, fun h hh k hk => ?_⟩
  · have hh' : ‖h‖ ≤ R := by simpa using hh
    refine (BoundedContinuousFunction.norm_le (le_max_of_le_left hC)).2 fun z => ?_
    exact (h1 _ ((h.norm_coe_le_norm z).trans hh')).trans (le_max_left _ _)
  · have hh' : ‖h‖ ≤ R := by simpa using hh
    have hk' : ‖k‖ ≤ R := by simpa using hk
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
    have h3 := (convex_closedBall (0 : V) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := G)
      (C := D) (fun v _ => (hG.differentiable one_ne_zero) v)
      (fun v hv => h2 v (by simpa using hv))
      (show k z ∈ closedBall (0 : V) R by simpa using (k.norm_coe_le_norm z).trans hk')
      (show h z ∈ closedBall (0 : V) R by simpa using (h.norm_coe_le_norm z).trans hh')
    calc ‖G (h z) - G (k z)‖ ≤ D * ‖h z - k z‖ := h3
      _ ≤ max C D * ‖h - k‖ := by
        gcongr
        · exact le_max_right _ _
        · exact (h - k).norm_coe_le_norm z

/-- Superposition with a smooth map is bounded and Lipschitz on balls, together with its
derivative. -/
theorem c1lip_superpose {G : V → W} (hG : ContDiff ℝ ∞ G) (R : ℝ) :
    C1Lip (superpose (Z := Z) hG.continuous) (closedBall 0 R) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ G) := (hG.fderiv_right (m := ∞) (by simp)).of_le (by simp)
  have h2 := (blip_clm (applyBounded Z V W) (isBounded_closedBall (x := 0)
    (r := (blip_superpose (Z := Z) h1 R).choose))).comp (blip_superpose (Z := Z) h1 R)
    fun h hh => by simpa using (blip_superpose (Z := Z) h1 R).choose_spec.2.1 h hh
  exact C1Lip.congr_deriv (blip_superpose (hG.of_le (by simp)) R) h2 fun h _ =>
    hasFDerivAt_superpose (hG.of_le (by simp)) h

end Superposition

end DistinctAreas
