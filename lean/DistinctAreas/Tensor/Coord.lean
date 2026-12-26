/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Paper.Statements
public import DistinctAreas.Tensor.Rep

/-!
# Tensors and functions in coordinates

The coordinate expressions of smooth symmetric 2-tensors and of smooth functions fulfil the
assumptions of `IsRep`, and smoothness of a path can be checked on the coordinate expressions.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Bundle

namespace DistinctAreas

/-- The bilinear forms on `ℝ^n`. -/
abbrev Bil (n : ℕ) := Eu n →L[ℝ] Eu n →L[ℝ] ℝ

variable {n : ℕ}

section Instances

set_option synthInstance.maxHeartbeats 400000

noncomputable instance : NormedAddCommGroup (Bil n) := inferInstance

noncomputable instance : NormedSpace ℝ (Bil n) := inferInstance

noncomputable instance : AddCommGroup (Bil n) := inferInstance

noncomputable instance : Module ℝ (Bil n) := inferInstance

instance : FiniteDimensional ℝ (Bil n) := inferInstance

noncomputable instance : NormedAddCommGroup (Bil n →L[ℝ] Bil n) := inferInstance

noncomputable instance : NormedSpace ℝ (Bil n →L[ℝ] Bil n) := inferInstance

end Instances

/-- The pull-back of bilinear forms under a linear map. -/
noncomputable def pull (D : Eu n →L[ℝ] Eu n) : Bil n →L[ℝ] Bil n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b => b.bilinearComp D D
      map_add' := fun a b => by ext; simp
      map_smul' := fun c b => by ext; simp }

@[simp]
theorem pull_apply (D : Eu n →L[ℝ] Eu n) (b : Bil n) (v w : Eu n) :
    pull D b v w = b (D v) (D w) := rfl

theorem pull_comp (D A : Eu n →L[ℝ] Eu n) (b : Bil n) : pull (D ∘L A) b = pull A (pull D b) := rfl

theorem pull_id (b : Bil n) : pull (ContinuousLinearMap.id ℝ (Eu n)) b = b := rfl

/-- The pull-back depends smoothly on the linear map. -/
theorem contDiffOn_pull {U : Set (Eu n)} {A : Eu n → Eu n →L[ℝ] Eu n} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun y => pull (A y)) U := by
  rw [contDiffOn_clm_apply]
  intro b
  rw [contDiffOn_clm_apply]
  intro v
  rw [contDiffOn_clm_apply]
  intro w
  have h1 : ContDiffOn ℝ ∞ (fun y => A y v) U := hA.clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun y => A y w) U := hA.clm_apply contDiffOn_const
  exact ((b.contDiff.comp_contDiffOn h1)).clm_apply h2

variable {M : ClosedManifold n}

/-- The derivative of the inverse chart. -/
noncomputable def chartD (p : M) (y : Eu n) : Eu n →L[ℝ] Eu n :=
  mfderiv (𝓡 n) (𝓡 n) (chartAt (Eu n) p).symm y

/-- A tensor as a map into the bilinear forms on `ℝ^n`, without the bundle. -/
def form (k : SymTensor n M) (x : M) : Bil n := k.1 x

/-- The coordinate expression of a tensor is the pull-back under the derivative of the inverse
chart. -/
theorem coord_eq (k : SymTensor n M) (p : M) (y : Eu n) :
    SymTensor.coord k p y = pull (chartD p y) (form k ((chartAt (Eu n) p).symm y)) := rfl

theorem symm_trivialization (p x : M) (hx : x ∈ (chartAt (Eu n) p).source) (v : Eu n) :
    (trivializationAt (Eu n) (TangentSpace (𝓡 n) : M → Type) p).symm x v =
      chartD p (chartAt (Eu n) p x) v := by
  have hD := TangentBundle.symmL_trivializationAt (I := 𝓡 n) hx
  have hb : x ∈ (trivializationAt (Eu n) (TangentSpace (𝓡 n) : M → Type) p).baseSet := by
    simpa using hx
  have h1 := DFunLike.congr_fun hD v
  have h2 : mfderivWithin (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (range (𝓡 n))
      (extChartAt (𝓡 n) p x) =
      mfderiv (𝓡 n) (𝓡 n) (chartAt (Eu n) p).symm (chartAt (Eu n) p x) := by
    simp only [mfld_simps, mfderivWithin_univ]
    rfl
  rw [h2] at h1
  exact (Trivialization.symmL_apply (R := ℝ) _ hb v).symm.trans h1

/-- The bundle coordinates of a bilinear form are its pull-back under the inverse chart. -/
theorem trivialization_eq (p x : M) (hx : x ∈ (chartAt (Eu n) p).source)
    (b : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    (trivializationAt (Bil n)
      (fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) p
      ⟨x, b⟩).2 = pull (chartD p (chartAt (Eu n) p x)) b := by
  have hb : x ∈ (trivializationAt (Eu n) (TangentSpace (𝓡 n) : M → Type) p).baseSet := by
    simpa using hx
  ext v w
  have h1 := inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ) (ϕ := b) (v := v) (w := w)
    hb hb (mem_univ _)
  refine h1.trans ?_
  rw [symm_trivialization p x hx, symm_trivialization p x hx]
  simp
  rfl

/-- The derivative of the inverse chart is a coordinate change of the tangent bundle. -/
theorem chartD_eq (p x : M) (hx : x ∈ (chartAt (Eu n) p).source) :
    chartD p (chartAt (Eu n) p x) = tangentCoordChange (𝓡 n) p x x := by
  have hb : x ∈ (trivializationAt (Eu n) (TangentSpace (𝓡 n) : M → Type) p).baseSet := by
    simpa using hx
  ext1 v
  rw [← symm_trivialization p x hx]
  exact (Trivialization.symmL_apply (R := ℝ) _ hb v).symm.trans
    (DFunLike.congr_fun (TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡 n) hx) v)

/-- At the centre of a chart the derivative of the inverse chart is the identity. -/
theorem chartD_self (p : M) : chartD p (chartAt (Eu n) p p) = ContinuousLinearMap.id ℝ (Eu n) := by
  rw [chartD_eq p p (mem_chart_source _ p)]
  ext1 v
  exact tangentCoordChange_self (I := 𝓡 n) (by simp)

/-- The chain rule for the inverse charts. -/
theorem chartD_change (p q : M) {y : Eu n} (hy : y ∈ overlap p q) :
    chartD p y = chartD q (transition p q y) ∘L fderiv ℝ (transition p q) y := by
  obtain ⟨hy1, hy2⟩ := hy
  set x : M := (chartAt (Eu n) p).symm y with hx
  have hxp : x ∈ (chartAt (Eu n) p).source := (chartAt (Eu n) p).map_target hy1
  have hxq : x ∈ (chartAt (Eu n) q).source := hy2
  have hyx : y = chartAt (Eu n) p x := ((chartAt (Eu n) p).right_inv hy1).symm
  have h1 : chartD p y = tangentCoordChange (𝓡 n) p x x := by
    rw [hyx]; exact chartD_eq p x hxp
  have h2 : chartD q (transition p q y) = tangentCoordChange (𝓡 n) q x x := chartD_eq q x hy2
  have h3 : fderiv ℝ (transition p q) y = tangentCoordChange (𝓡 n) p q x := by
    rw [tangentCoordChange_def]
    simp only [mfld_simps, fderivWithin_univ]
    rw [← hyx]
    rfl
  rw [h1, h2, h3]
  ext1 v
  exact (tangentCoordChange_comp (I := 𝓡 n) (by simp [hxp, hxq])).symm

/-- Smoothness in the time and in a point of `M` can be checked in a chart. -/
theorem contMDiffAt_prod_iff {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (w : ℝ × M → G)
    (t : ℝ) {p x : M} (hx : x ∈ (chartAt (Eu n) p).source) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, G) ∞ w (t, x) ↔
      ContDiffAt ℝ ∞ (fun z : ℝ × Eu n => w (z.1, (chartAt (Eu n) p).symm z.2))
        (t, chartAt (Eu n) p x) := by
  have hl : (chartAt (Eu n) p).symm (chartAt (Eu n) p x) = x := (chartAt (Eu n) p).left_inv hx
  constructor
  · intro h
    rw [← contMDiffAt_iff_contDiffAt]
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × Eu n) (𝓘(ℝ).prod (𝓡 n)) ∞
        (fun z : ℝ × Eu n => (z.1, (chartAt (Eu n) p).symm z.2)) (t, chartAt (Eu n) p x) := by
      refine ContMDiffAt.prodMk contDiffAt_fst.contMDiffAt ?_
      have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (Eu n) p).symm (chartAt (Eu n) p x) :=
        contMDiffOn_chart_symm.contMDiffAt
          ((chartAt (Eu n) p).open_target.mem_nhds ((chartAt (Eu n) p).map_source hx))
      exact ContMDiffAt.comp (t, chartAt (Eu n) p x) h2 contDiffAt_snd.contMDiffAt
    refine ContMDiffAt.comp (t, chartAt (Eu n) p x) (g := w) ?_ h1
    simpa only [hl] using h
  · intro h
    have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ × Eu n) ∞
        (fun z : ℝ × M => (z.1, chartAt (Eu n) p z.2)) (t, x) := by
      refine ContMDiffAt.prodMk_space contMDiffAt_fst ?_
      have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (Eu n) p) x :=
        contMDiffOn_chart.contMDiffAt ((chartAt (Eu n) p).open_source.mem_nhds hx)
      exact ContMDiffAt.comp (t, x) h2 contMDiffAt_snd
    refine (ContMDiffAt.comp (t, x) h.contMDiffAt h1).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ z : ℝ × M in 𝓝 (t, x), z.2 ∈ (chartAt (Eu n) p).source :=
      continuousAt_snd.eventually ((chartAt (Eu n) p).open_source.mem_nhds hx)
    filter_upwards [h2] with z hz
    simp [(chartAt (Eu n) p).left_inv hz]

/-- Smoothness of a function of the time and a point of `M` in charts. -/
theorem contMDiff_prod_iff {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (w : ℝ × M → G) :
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, G) ∞ w ↔ ∀ p : M,
      ContDiffOn ℝ ∞ (fun z : ℝ × Eu n => w (z.1, (chartAt (Eu n) p).symm z.2))
        (univ ×ˢ (chartAt (Eu n) p).target) := by
  constructor
  · rintro h p ⟨t, y⟩ ⟨-, hy⟩
    have h1 := (contMDiffAt_prod_iff w t ((chartAt (Eu n) p).map_target hy)).1 (h _)
    rw [(chartAt (Eu n) p).right_inv hy] at h1
    exact h1.contDiffWithinAt
  · rintro h ⟨t, x⟩
    refine (contMDiffAt_prod_iff w t (mem_chart_source (Eu n) x)).2 ((h x).contDiffAt ?_)
    exact (isOpen_univ.prod (chartAt (Eu n) x).open_target).mem_nhds
      ⟨mem_univ _, mem_chart_target _ _⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- Smoothness of a time dependent section of bilinear forms in charts. -/
theorem contMDiff_section_iff
    (Γ : ℝ → (x : M) → TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, Bil n)) ∞
      (fun z : ℝ × M => TotalSpace.mk' (Bil n)
        (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)
        z.2 (Γ z.1 z.2)) ↔ ∀ p : M,
      ContDiffOn ℝ ∞ (fun z : ℝ × Eu n => pull (chartD p z.2)
        (Γ z.1 ((chartAt (Eu n) p).symm z.2))) (univ ×ˢ (chartAt (Eu n) p).target) := by
  have key : ∀ (p x : M) (t : ℝ), x ∈ (chartAt (Eu n) p).source →
      (ContMDiffAt (𝓘(ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, Bil n)) ∞
        (fun z : ℝ × M => TotalSpace.mk' (Bil n)
          (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)
          z.2 (Γ z.1 z.2)) (t, x) ↔
      ContDiffAt ℝ ∞ (fun z : ℝ × Eu n => pull (chartD p z.2)
        (Γ z.1 ((chartAt (Eu n) p).symm z.2))) (t, chartAt (Eu n) p x)) := by
    intro p x t hx
    let e := trivializationAt (Bil n)
      (fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) p
    have hes : (TotalSpace.mk' (Bil n)
        (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)
        x (Γ t x)) ∈ e.source := by
      simp only [e, hom_trivializationAt_source]
      simpa using hx
    refine (e.contMDiffAt_iff (f := fun z : ℝ × M => TotalSpace.mk' (Bil n)
      (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)
      z.2 (Γ z.1 z.2)) (x₀ := (t, x)) hes).trans ?_
    refine (and_iff_right contMDiffAt_snd).trans ?_
    refine (contMDiffAt_prod_iff _ t hx).trans ?_
    have h2 : ∀ᶠ z : ℝ × Eu n in 𝓝 (t, chartAt (Eu n) p x), z.2 ∈ (chartAt (Eu n) p).target :=
      continuousAt_snd.eventually
        ((chartAt (Eu n) p).open_target.mem_nhds ((chartAt (Eu n) p).map_source hx))
    have h4 : ∀ᶠ z : ℝ × Eu n in 𝓝 (t, chartAt (Eu n) p x),
        (e (TotalSpace.mk' (Bil n)
          (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)
          ((chartAt (Eu n) p).symm z.2) (Γ z.1 ((chartAt (Eu n) p).symm z.2)))).2 =
        pull (chartD p z.2) (Γ z.1 ((chartAt (Eu n) p).symm z.2)) := by
      filter_upwards [h2] with z hz
      have h3 := trivialization_eq p _ ((chartAt (Eu n) p).map_target hz)
        (Γ z.1 ((chartAt (Eu n) p).symm z.2))
      rw [(chartAt (Eu n) p).right_inv hz] at h3
      exact h3
    exact ⟨fun h => h.congr_of_eventuallyEq (h4.mono fun _ hz => hz.symm),
      fun h => h.congr_of_eventuallyEq h4⟩
  constructor
  · rintro h p ⟨t, y⟩ ⟨-, hy⟩
    have h1 := (key p _ t ((chartAt (Eu n) p).map_target hy)).1 (h _)
    rw [(chartAt (Eu n) p).right_inv hy] at h1
    exact h1.contDiffWithinAt
  · rintro h ⟨t, x⟩
    refine (key x x t (mem_chart_source (Eu n) x)).2 ((h x).contDiffAt ?_)
    exact (isOpen_univ.prod (chartAt (Eu n) x).open_target).mem_nhds
      ⟨mem_univ _, mem_chart_target _ _⟩

end DistinctAreas
