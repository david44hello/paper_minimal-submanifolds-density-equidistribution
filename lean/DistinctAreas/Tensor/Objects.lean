/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Tensor.Coord

/-!
# Tensors and functions are spaces of smooth objects

The coordinate expressions of smooth functions and of smooth symmetric 2-tensors on a closed
manifold fulfil `IsRep`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Bundle

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- A function that is smooth in the time and the point is smooth in the point. -/
theorem contDiffOn_slice {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × Eu n → G} {U : Set (Eu n)} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun y => f (t, y)) U :=
  hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨mem_univ _, hy⟩

/-- The coordinate expression of a function. -/
noncomputable def funRep (u : SmoothFun n M) (p : M) (y : Eu n) : ℝ :=
  u ((chartAt (Eu n) p).symm y)

/-- Smooth functions are a space of smooth objects. -/
theorem isRep_smoothFun : IsRep (funRep (n := n) (M := M)) where
  add _ _ _ _ := rfl
  smul _ _ _ _ := rfl
  ext s t hst := by
    ext x
    have h1 := hst x (chartAt (Eu n) x x) (mem_chart_target _ x)
    unfold funRep at h1
    rwa [(chartAt (Eu n) x).left_inv (mem_chart_source _ x)] at h1
  smooth s p := by
    have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ fun z : ℝ × M => s z.2 :=
      s.contMDiff.comp contMDiff_snd
    exact contDiffOn_slice ((contMDiff_prod_iff _).1 h1 p) 0
  change p q := by
    refine ⟨fun _ => ContinuousLinearMap.id ℝ ℝ, contDiffOn_const, fun s y hy => ?_⟩
    have h1 : (chartAt (Eu n) q).symm (transition p q y) = (chartAt (Eu n) p).symm y :=
      (chartAt (Eu n) q).left_inv hy.2
    simp [funRep, h1]
  sum a κ _ hsm := by
    have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ fun z : ℝ × M => ∑' j, a j z.1 • κ j z.2 :=
      (contMDiff_prod_iff _).2 hsm
    exact ⟨fun t => ⟨fun x => ∑' j, a j t • κ j x,
      h1.comp (contMDiff_const.prodMk contMDiff_id)⟩, fun _ _ _ _ => rfl⟩

/-- The coordinate expression at the centre of a chart is the tensor itself. -/
theorem coord_self (k : SymTensor n M) (x : M) :
    SymTensor.coord k x (chartAt (Eu n) x x) = form k x := by
  rw [coord_eq, chartD_self, pull_id, (chartAt (Eu n) x).left_inv (mem_chart_source _ x)]

/-- The value of a bilinear form on two vectors, as a linear map in the form. -/
noncomputable def evalBil (v w : Eu n) : Bil n →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ w) ∘L (ContinuousLinearMap.apply ℝ (Eu n →L[ℝ] ℝ) v)

theorem evalBil_apply (v w : Eu n) (b : Bil n) : evalBil v w b = b v w := rfl

theorem form_add (k l : SymTensor n M) (x : M) : form (k + l) x = form k x + form l x := rfl

theorem form_smul (c : ℝ) (k : SymTensor n M) (x : M) : form (c • k) x = c • form k x := rfl

theorem form_symm (k : SymTensor n M) (x : M) (v w : Eu n) : form k x v w = form k x w v :=
  k.2 x v w

/-- Two tensors with the same bilinear forms are equal. -/
theorem SymTensor.ext_form {k l : SymTensor n M} (h : ∀ x, form k x = form l x) : k = l :=
  Subtype.ext (ContMDiffSection.ext h)

/-- Smooth symmetric 2-tensors are a space of smooth objects. -/
theorem isRep_symTensor : IsRep (SymTensor.coord (n := n) (M := M)) where
  add s t p y := by simp only [coord_eq, form_add, map_add]
  smul c s p y := by simp only [coord_eq, form_smul, map_smul]
  ext s t hst := by
    refine SymTensor.ext_form fun x => ?_
    rw [← coord_self, ← coord_self]
    exact hst x _ (mem_chart_target _ x)
  smooth s p := by
    have h1 := (contMDiff_section_iff (M := M) fun _ x => s.1 x).1
      (s.1.contMDiff.comp contMDiff_snd) p
    exact contDiffOn_slice h1 0
  change p q := by
    refine ⟨fun y => pull (fderiv ℝ (transition p q) y), contDiffOn_pull
      ((contDiffOn_transition p q).fderiv_of_isOpen (isOpen_overlap p q) (by simp)),
      fun s y hy => ?_⟩
    have h1 : (chartAt (Eu n) q).symm (transition p q y) = (chartAt (Eu n) p).symm y :=
      (chartAt (Eu n) q).left_inv hy.2
    rw [coord_eq, coord_eq, h1, chartD_change p q hy, pull_comp]
  sum a κ hs hsm := by
    have hform : ∀ t x, Summable fun j => a j t • form (κ j) x := by
      intro t x
      have h1 := hs t x (chartAt (Eu n) x x) (mem_chart_target _ x)
      simpa only [coord_self] using h1
    let Γ : ℝ → M → Bil n := fun t x => ∑' j, a j t • form (κ j) x
    have hΓ : ∀ t p y, pull (chartD p y) (Γ t ((chartAt (Eu n) p).symm y)) =
        ∑' j, a j t • SymTensor.coord (κ j) p y := by
      intro t p y
      rw [(pull (chartD p y)).map_tsum (hform t _)]
      refine tsum_congr fun j => ?_
      rw [map_smul, coord_eq]
    have h1 := (contMDiff_section_iff (M := M) Γ).2 fun p => (hsm p).congr fun z _ => hΓ z.1 p z.2
    have h2 : ∀ t (x : M) (v w : Eu n), Γ t x v w = Γ t x w v := by
      intro t x v w
      rw [← evalBil_apply v w, ← evalBil_apply w v, (evalBil v w).map_tsum (hform t x),
        (evalBil w v).map_tsum (hform t x)]
      refine tsum_congr fun j => ?_
      rw [map_smul, map_smul, evalBil_apply, evalBil_apply, form_symm]
    exact ⟨fun t => ⟨⟨fun x => Γ t x, h1.comp (contMDiff_const.prodMk contMDiff_id)⟩, h2 t⟩,
      fun t p y _ => hΓ t p y⟩

end DistinctAreas
