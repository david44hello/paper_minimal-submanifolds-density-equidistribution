/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Defs.All

/-!
# Nearest points

A closed manifold in `ℝ^N` is a smooth retract of a neighbourhood. A smooth family of maps near an
immersion of a closed manifold can be written, after a change of the parameter, as a family of
normal graphs over the immersion.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open Set

namespace DistinctAreas

/-- The **implicit function theorem** in the form used here. If `f (x₀, y₀) = 0` and the partial
derivative of `f` in the second variable is invertible, the zeros of `f` near `(x₀, y₀)` are the
graph of a function that is smooth near `x₀`. -/
theorem exists_implicit_solution {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (f : E₁ × E₂ → G) (x₀ : E₁) (y₀ : E₂)
    (hf : ∀ᶠ v in 𝓝 (x₀, y₀), ContDiffAt ℝ ∞ f v) (h0 : f (x₀, y₀) = 0)
    (L : E₂ ≃L[ℝ] G) (hL : HasFDerivAt (fun y => f (x₀, y)) (L : E₂ →L[ℝ] G) y₀) :
    ∃ r : E₁ → E₂, (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ r x) ∧ r x₀ = y₀ ∧
      ∀ᶠ v in 𝓝 (x₀, y₀), (f v = 0 ↔ v.2 = r v.1) := by
  have hu := hf.self_of_nhds
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hinv : (fderiv ℝ f (x₀, y₀) ∘L .inr ℝ E₁ E₂) = (L : E₂ →L[ℝ] G) := by
    have h1 : HasFDerivAt (fun y => f (x₀, y)) (fderiv ℝ f (x₀, y₀) ∘L .inr ℝ E₁ E₂) y₀ :=
      (hu.differentiableAt hne).hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀)
    exact h1.unique hL
  have hev : ∀ᶠ v in 𝓝 (x₀, y₀), (fderiv ℝ f v ∘L .inr ℝ E₁ E₂).IsInvertible := by
    have hd : ContinuousAt (fderiv ℝ f) (x₀, y₀) :=
      (hu.fderiv_right (m := 0) (by simp)).continuousAt
    have hc : ContinuousAt (fun v => fderiv ℝ f v ∘L .inr ℝ E₁ E₂) (x₀, y₀) :=
      hd.clm_comp continuousAt_const
    have h2 := L.nhds
    rw [← hinv] at h2
    filter_upwards [hc h2] with v hv using hv
  set r := hu.implicitFunction hne (hev.self_of_nhds) with hr
  have hr0 : r x₀ = y₀ := hu.implicitFunction_apply_self hne (hev.self_of_nhds)
  have hrs : ContDiffAt ℝ ∞ r x₀ := hu.contDiffAt_implicitFunction hne (hev.self_of_nhds)
  have hiff : ∀ᶠ v in 𝓝 (x₀, y₀), (f v = 0 ↔ v.2 = r v.1) := by
    filter_upwards [hu.eventually_apply_eq_iff_implicitFunction hne (hev.self_of_nhds)] with v hv
    rw [h0] at hv
    exact hv.trans eq_comm
  refine ⟨r, ?_, hr0, hiff⟩
  have ht : Filter.Tendsto (fun x => (x, r x)) (𝓝 x₀) (𝓝 (x₀, y₀)) := by
    have := (continuousAt_id (x := x₀)).prodMk hrs.continuousAt
    simpa [ContinuousAt, hr0] using this
  filter_upwards [ht hf, ht hev, ht hiff.eventually_nhds] with x h1 h2 h3
  have h1' : ContDiffAt ℝ ∞ f (x, r x) := h1
  have h2' : (fderiv ℝ f (x, r x) ∘L .inr ℝ E₁ E₂).IsInvertible := h2
  have h3' : ∀ᶠ v in 𝓝 (x, r x), (f v = 0 ↔ v.2 = r v.1) := h3
  have hz : f (x, r x) = 0 := h3'.self_of_nhds.2 rfl
  have hs0 : h1'.implicitFunction hne h2' x = r x := h1'.implicitFunction_apply_self hne h2'
  have hss := h1'.contDiffAt_implicitFunction hne h2'
  have ht' : Filter.Tendsto (fun y => (y, h1'.implicitFunction hne h2' y)) (𝓝 x)
      (𝓝 (x, r x)) := by
    have := (continuousAt_id (x := x)).prodMk hss.continuousAt
    simpa [ContinuousAt, hs0] using this
  refine hss.congr_of_eventuallyEq ?_
  filter_upwards [ht' h3', h1'.eventually_apply_implicitFunction hne h2'] with y h4 h5
  exact (h4.1 (h5.trans hz)).symm

/-- The linear map `v ↦ (w ↦ a v (D w))`. -/
noncomputable def pairing {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (D : E →L[ℝ] V) (a : V →L[ℝ] V →L[ℝ] ℝ) :
    V →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E V ℝ).flip D).comp a

@[simp]
theorem pairing_apply {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (D : E →L[ℝ] V) (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V)
    (w : E) : pairing D a v w = a v (D w) := rfl

/-- The pairing depends smoothly on its data. -/
theorem contDiffAt_pairing {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : X → E →L[ℝ] V} {a : X → V →L[ℝ] V →L[ℝ] ℝ} {x : X} (hD : ContDiffAt ℝ ∞ D x)
    (ha : ContDiffAt ℝ ∞ a x) : ContDiffAt ℝ ∞ (fun x => pairing (D x) (a x)) x :=
  ((ContinuousLinearMap.contDiff _).contDiffAt.comp x hD).clm_comp ha

/-- For an injective linear map `D` and a scalar product `a`, the Gram form `(u, w) ↦ a (D u) (D w)`
is an isomorphism of `E` onto its dual space. -/
theorem exists_pairing_equiv {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] (D : E →L[ℝ] V)
    (hD : Function.Injective D) (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : ∀ v, v ≠ 0 → 0 < a v v) :
    ∃ L : E ≃L[ℝ] (E →L[ℝ] ℝ), (L : E →L[ℝ] E →L[ℝ] ℝ) = pairing D a ∘L D := by
  have hinj : Function.Injective (pairing D a ∘L D).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hne
    have h1 : D w ≠ 0 := fun h => hne (hD (h.trans (map_zero D).symm))
    have h2 : (pairing D a ∘L D) w w = 0 := by
      have : (pairing D a ∘L D) w = 0 := hw
      rw [this]; rfl
    exact (ha _ h1).ne' h2
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hinj hdim).toContinuousLinearEquiv, ?_⟩
  ext w v
  rfl

section Charts

variable {m : ℕ} (S : ClosedManifold m)

/-- A smooth function in a chart is smooth on the target of the chart. -/
theorem contDiffAt_comp_chart_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : S → V}
    (hh : ContMDiff (𝓡 m) 𝓘(ℝ, V) ∞ h) (x₀ : S) {u : Eu m}
    (hu : u ∈ (chartAt (Eu m) x₀).target) :
    ContDiffAt ℝ ∞ (h ∘ (chartAt (Eu m) x₀).symm) u :=
  contMDiffAt_iff_contDiffAt.1 ((hh.comp_contMDiffOn contMDiffOn_chart_symm).contMDiffAt
    ((chartAt (Eu m) x₀).open_target.mem_nhds hu))

/-- The derivative of a function on a manifold in terms of the derivative in a chart. -/
theorem mfderiv_eq_chart {N : ℕ} {h : S → Eu N} (hh : ContMDiff (𝓡 m) (𝓡 N) ∞ h) (x₀ : S) {x : S}
    (hx : x ∈ (chartAt (Eu m) x₀).source) :
    ∃ T : TangentSpace (𝓡 m) x →L[ℝ] Eu m, Function.Bijective T ∧
      ∀ v, mfderiv (𝓡 m) (𝓡 N) h x v =
        fderiv ℝ (h ∘ (chartAt (Eu m) x₀).symm) (chartAt (Eu m) x₀ x) (T v) := by
  have hd := mdifferentiable_chart (I := 𝓡 m) x₀
  refine ⟨mfderiv (𝓡 m) (𝓡 m) (chartAt (Eu m) x₀) x, hd.mfderiv_bijective hx, fun v => ?_⟩
  have h1 : h =ᶠ[𝓝 x] (h ∘ (chartAt (Eu m) x₀).symm) ∘ chartAt (Eu m) x₀ := by
    filter_upwards [(chartAt (Eu m) x₀).open_source.mem_nhds hx] with y hy
    simp [(chartAt (Eu m) x₀).left_inv hy]
  have h2 : DifferentiableAt ℝ (h ∘ (chartAt (Eu m) x₀).symm) (chartAt (Eu m) x₀ x) :=
    (contDiffAt_comp_chart_symm S hh x₀ ((chartAt (Eu m) x₀).map_source hx)).differentiableAt
      (by simp)
  have h3 : MDifferentiableAt (𝓡 m) (𝓡 m) (chartAt (Eu m) x₀) x := hd.mdifferentiableAt hx
  have h4 := mfderiv_comp x (I' := 𝓡 m) (I'' := 𝓡 N) h2.mdifferentiableAt h3
  rw [h1.mfderiv_eq, h4, mfderiv_eq_fderiv]
  rfl

end Charts

/-- The vector `z - f x` is orthogonal for the scalar product `A x` to the image of the derivative
of `f` at `x`. -/
def IsNormalAt {m N : ℕ} {S : ClosedManifold m} (A : S → Eu N →L[ℝ] Eu N →L[ℝ] ℝ) (f : S → Eu N)
    (z : Eu N) (x : S) : Prop :=
  ∀ v : TangentSpace (𝓡 m) x, A x (mfderiv (𝓡 m) (𝓡 N) f x v) (z - f x) = 0

section Local

variable {m N : ℕ} (S : ClosedManifold m) {A : S → Eu N →L[ℝ] Eu N →L[ℝ] ℝ} {f : S → Eu N}

/-- The form `(v, w) ↦ A (v, df w)` in the chart at `x₀`. -/
noncomputable def chartPairing (A : S → Eu N →L[ℝ] Eu N →L[ℝ] ℝ) (f : S → Eu N) (x₀ : S)
    (u : Eu m) : Eu N →L[ℝ] Eu m →L[ℝ] ℝ :=
  pairing (fderiv ℝ (f ∘ (chartAt (Eu m) x₀).symm) u) (A ((chartAt (Eu m) x₀).symm u))

/-- The form in the chart is smooth. -/
theorem contDiffAt_chartPairing (hf : ContMDiff (𝓡 m) (𝓡 N) ∞ f)
    (hA : ContMDiff (𝓡 m) 𝓘(ℝ, Eu N →L[ℝ] Eu N →L[ℝ] ℝ) ∞ A) (x₀ : S) {u : Eu m}
    (hu : u ∈ (chartAt (Eu m) x₀).target) : ContDiffAt ℝ ∞ (chartPairing S A f x₀) u :=
  contDiffAt_pairing ((contDiffAt_comp_chart_symm S hf x₀ hu).fderiv_right (by simp))
    (contDiffAt_comp_chart_symm S hA x₀ hu)

/-- Orthogonality in a chart. -/
theorem isNormalAt_iff_chart (hf : ContMDiff (𝓡 m) (𝓡 N) ∞ f)
    (hsymm : ∀ x v w, A x v w = A x w v) (x₀ : S) {x : S}
    (hx : x ∈ (chartAt (Eu m) x₀).source) (z : Eu N) :
    IsNormalAt A f z x ↔ chartPairing S A f x₀ (chartAt (Eu m) x₀ x) (z - f x) = 0 := by
  obtain ⟨T, hT, hTv⟩ := mfderiv_eq_chart S hf x₀ hx
  have key : ∀ v, A x (mfderiv (𝓡 m) (𝓡 N) f x v) (z - f x) =
      chartPairing S A f x₀ (chartAt (Eu m) x₀ x) (z - f x) (T v) := by
    intro v
    rw [hTv v, hsymm, chartPairing, pairing_apply, (chartAt (Eu m) x₀).left_inv hx]
  constructor
  · intro h
    ext w
    obtain ⟨v, rfl⟩ := hT.2 w
    exact (key v).symm.trans (h v)
  · intro h v
    refine (key v).trans ?_
    rw [h]
    rfl

/-- The Gram form of an immersion in a chart is an isomorphism onto the dual space. -/
theorem exists_chartPairing_equiv (hf : ContMDiff (𝓡 m) (𝓡 N) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 N) f x))
    (hpos : ∀ x v, v ≠ 0 → 0 < A x v v) (x₀ : S) :
    ∃ L : Eu m ≃L[ℝ] (Eu m →L[ℝ] ℝ), (L : Eu m →L[ℝ] Eu m →L[ℝ] ℝ) =
      chartPairing S A f x₀ (chartAt (Eu m) x₀ x₀) ∘L
        fderiv ℝ (f ∘ (chartAt (Eu m) x₀).symm) (chartAt (Eu m) x₀ x₀) := by
  refine exists_pairing_equiv _ ?_ _ (hpos _)
  obtain ⟨T, hT, hTv⟩ := mfderiv_eq_chart S hf x₀ (mem_chart_source (Eu m) x₀)
  intro w₁ w₂ hw
  obtain ⟨v₁, rfl⟩ := hT.2 w₁
  obtain ⟨v₂, rfl⟩ := hT.2 w₂
  rw [← hTv, ← hTv] at hw
  rw [hi x₀ hw]

/-- **Local nearest points.** Let `f : S → ℝ^N` be a smooth immersion of a closed manifold, with a
smooth field `A` of scalar products on `ℝ^N` along `S`. Near `(f x₀, x₀)` the pairs `(z, x)` with
`z - f x` orthogonal to the immersion `f` at `x` are the graph of a smooth function of `z`. -/
theorem exists_local_foot (hf : ContMDiff (𝓡 m) (𝓡 N) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 N) f x))
    (hA : ContMDiff (𝓡 m) 𝓘(ℝ, Eu N →L[ℝ] Eu N →L[ℝ] ℝ) ∞ A)
    (hsymm : ∀ x v w, A x v w = A x w v) (hpos : ∀ x v, v ≠ 0 → 0 < A x v v) (x₀ : S) :
    ∃ r : Eu N → S, (∀ᶠ z in 𝓝 (f x₀), ContMDiffAt (𝓡 N) (𝓡 m) ∞ r z) ∧ r (f x₀) = x₀ ∧
      ∀ᶠ q : Eu N × S in 𝓝 (f x₀, x₀), (IsNormalAt A f q.1 q.2 ↔ q.2 = r q.1) := by
  set φ := chartAt (Eu m) x₀ with hφ
  set g : Eu m → Eu N := f ∘ φ.symm with hg
  have hx₀ : x₀ ∈ φ.source := mem_chart_source (Eu m) x₀
  have hu₀ : φ x₀ ∈ φ.target := φ.map_source hx₀
  have hg₀ : g (φ x₀) = f x₀ := by simp [hg, φ.left_inv hx₀]
  obtain ⟨L, hL⟩ := exists_chartPairing_equiv S (A := A) hf hi hpos x₀
  have hsm : ∀ v : Eu N × Eu m, v.2 ∈ φ.target →
      ContDiffAt ℝ ∞ (fun v : Eu N × Eu m => chartPairing S A f x₀ v.2 (v.1 - g v.2)) v := by
    intro v hv
    exact ((contDiffAt_chartPairing S hf hA x₀ hv).comp v contDiffAt_snd).clm_apply
      (contDiffAt_fst.sub ((contDiffAt_comp_chart_symm S hf x₀ hv).comp v contDiffAt_snd))
  obtain ⟨r, hr, hr₀, hiff⟩ := exists_implicit_solution
    (fun v : Eu N × Eu m => chartPairing S A f x₀ v.2 (v.1 - g v.2)) (f x₀) (φ x₀)
    (by
      filter_upwards [(φ.open_target.preimage continuous_snd).mem_nhds
        (show (f x₀, φ x₀) ∈ Prod.snd ⁻¹' φ.target from hu₀)] with v hv using hsm v hv)
    (by simp [hg₀])
    (L.trans (ContinuousLinearEquiv.neg ℝ))
    (by
      have h1 := ((contDiffAt_chartPairing S hf hA x₀ hu₀).differentiableAt
        (by simp)).hasFDerivAt
      have h2 := ((contDiffAt_comp_chart_symm S hf x₀ hu₀).differentiableAt
        (by simp)).hasFDerivAt
      have h3 := h1.clm_apply (h2.const_sub (f x₀))
      rw [← hφ, ← hg] at hL h3
      rw [hg₀, sub_self] at h3
      convert h3 using 1
      ext w v
      have h4 := congrArg (fun K : Eu m →L[ℝ] Eu m →L[ℝ] ℝ => K w v) hL
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h4
      simp [h4])
  have hrt : ∀ᶠ z in 𝓝 (f x₀), r z ∈ φ.target :=
    hr.self_of_nhds.continuousAt (φ.open_target.mem_nhds (by rw [hr₀]; exact hu₀))
  refine ⟨fun z => φ.symm (r z), ?_, by simp [hr₀, φ.left_inv hx₀], ?_⟩
  · filter_upwards [hr, hrt] with z h1 h2
    exact (contMDiffOn_chart_symm.contMDiffAt (φ.open_target.mem_nhds h2)).comp z
      h1.contMDiffAt
  · have ht : Filter.Tendsto (fun q : Eu N × S => (q.1, φ q.2)) (𝓝 (f x₀, x₀))
        (𝓝 (f x₀, φ x₀)) :=
      continuousAt_fst.prodMk ((φ.continuousAt hx₀).comp (x := (f x₀, x₀)) continuousAt_snd)
    filter_upwards [ht hiff, continuousAt_fst (p := (f x₀, x₀)) hrt,
      continuousAt_snd (p := (f x₀, x₀)) (φ.open_source.mem_nhds hx₀)] with q h1 h2 h3
    have h1' : chartPairing S A f x₀ (φ q.2) (q.1 - g (φ q.2)) = 0 ↔ φ q.2 = r q.1 := h1
    have h2' : r q.1 ∈ φ.target := h2
    have h3' : q.2 ∈ φ.source := h3
    have h4 : g (φ q.2) = f q.2 := by simp [hg, φ.left_inv h3']
    rw [h4] at h1'
    rw [isNormalAt_iff_chart S hf hsymm x₀ h3', ← hφ, h1']
    constructor
    · intro h
      rw [← h, φ.left_inv h3']
    · intro h
      rw [h, φ.right_inv h2']

/-- **Local normal graphs.** Let `f` and `A` be as in `exists_local_foot`. For a smooth family `F`
with `F (0, ·) = f` the solutions `y` of the condition that `F (t, y) - f x` is orthogonal to `f` at
`x` are near `(0, x₀, x₀)` the graph of a smooth function of `(t, x)`. -/
theorem exists_local_graph (hf : ContMDiff (𝓡 m) (𝓡 N) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 N) f x))
    (hA : ContMDiff (𝓡 m) 𝓘(ℝ, Eu N →L[ℝ] Eu N →L[ℝ] ℝ) ∞ A)
    (hsymm : ∀ x v w, A x v w = A x w v) (hpos : ∀ x v, v ≠ 0 → 0 < A x v v)
    {F : ℝ × S → Eu N} (hF : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 N) ∞ F)
    (hF₀ : ∀ y, F (0, y) = f y) (x₀ : S) :
    ∃ r : ℝ × S → S, (∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ r p) ∧
      r (0, x₀) = x₀ ∧ ∀ᶠ q : (ℝ × S) × S in 𝓝 (((0 : ℝ), x₀), x₀),
        (IsNormalAt A f (F (q.1.1, q.2)) q.1.2 ↔ q.2 = r q.1) := by
  set φ := chartAt (Eu m) x₀ with hφ
  set g : Eu m → Eu N := f ∘ φ.symm with hg
  have hx₀ : x₀ ∈ φ.source := mem_chart_source (Eu m) x₀
  have hu₀ : φ x₀ ∈ φ.target := φ.map_source hx₀
  have hg₀ : g (φ x₀) = f x₀ := by simp [hg, φ.left_inv hx₀]
  obtain ⟨L, hL⟩ := exists_chartPairing_equiv S (A := A) hf hi hpos x₀
  have hG : ∀ v : ℝ × Eu m, v.2 ∈ φ.target →
      ContDiffAt ℝ ∞ (fun v : ℝ × Eu m => F (v.1, φ.symm v.2)) v := by
    intro v hv
    refine contMDiffAt_iff_contDiffAt.1 (hF.contMDiffAt.comp v (ContMDiffAt.prodMk ?_ ?_))
    · exact contDiffAt_fst.contMDiffAt
    · exact (contMDiffOn_chart_symm.contMDiffAt (φ.open_target.mem_nhds hv)).comp v
        contDiffAt_snd.contMDiffAt
  have hsm : ∀ v : (ℝ × Eu m) × Eu m, v.1.2 ∈ φ.target → v.2 ∈ φ.target →
      ContDiffAt ℝ ∞ (fun v : (ℝ × Eu m) × Eu m =>
        chartPairing S A f x₀ v.1.2 (F (v.1.1, φ.symm v.2) - g v.1.2)) v := by
    intro v hv hv'
    have h1 : ContDiffAt ℝ ∞ (fun v : (ℝ × Eu m) × Eu m => v.1.2) v :=
      contDiffAt_snd.comp v contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun v : (ℝ × Eu m) × Eu m => (v.1.1, v.2)) v :=
      (contDiffAt_fst.comp v contDiffAt_fst).prodMk contDiffAt_snd
    exact ((contDiffAt_chartPairing S hf hA x₀ hv).comp v h1).clm_apply
      (((hG (v.1.1, v.2) hv').comp v h2).sub
        ((contDiffAt_comp_chart_symm S hf x₀ hv).comp v h1))
  obtain ⟨r, hr, hr₀, hiff⟩ := exists_implicit_solution
    (fun v : (ℝ × Eu m) × Eu m =>
      chartPairing S A f x₀ v.1.2 (F (v.1.1, φ.symm v.2) - g v.1.2)) (0, φ x₀) (φ x₀)
    (by
      have h1 : ∀ᶠ v : (ℝ × Eu m) × Eu m in 𝓝 ((0, φ x₀), φ x₀), v.1.2 ∈ φ.target :=
        (φ.open_target.preimage (continuous_snd.comp continuous_fst)).mem_nhds hu₀
      have h2 : ∀ᶠ v : (ℝ × Eu m) × Eu m in 𝓝 ((0, φ x₀), φ x₀), v.2 ∈ φ.target :=
        (φ.open_target.preimage continuous_snd).mem_nhds hu₀
      filter_upwards [h1, h2] with v hv hv' using hsm v hv hv')
    (by simp [hF₀, hg₀, φ.left_inv hx₀])
    L
    (by
      have h2 := ((contDiffAt_comp_chart_symm S hf x₀ hu₀).differentiableAt
        (by simp)).hasFDerivAt
      have h3 := (chartPairing S A f x₀ (φ x₀)).hasFDerivAt.comp (φ x₀)
        (h2.sub_const (g (φ x₀)))
      rw [hL]
      simp only [hF₀]
      exact h3)
  have hrt : ∀ᶠ p in 𝓝 ((0 : ℝ), φ x₀), r p ∈ φ.target :=
    hr.self_of_nhds.continuousAt (φ.open_target.mem_nhds (by rw [hr₀]; exact hu₀))
  have htp : Filter.Tendsto (fun p : ℝ × S => (p.1, φ p.2)) (𝓝 ((0 : ℝ), x₀))
      (𝓝 ((0 : ℝ), φ x₀)) :=
    continuousAt_fst.prodMk ((φ.continuousAt hx₀).comp (x := ((0 : ℝ), x₀)) continuousAt_snd)
  have hsrc : ∀ᶠ p : ℝ × S in 𝓝 ((0 : ℝ), x₀), p.2 ∈ φ.source :=
    continuousAt_snd (p := ((0 : ℝ), x₀)) (φ.open_source.mem_nhds hx₀)
  refine ⟨fun p => φ.symm (r (p.1, φ p.2)), ?_, by simp [hr₀, φ.left_inv hx₀], ?_⟩
  · filter_upwards [htp hr, htp hrt, hsrc] with p h1 h2 h3
    have h1' : ContDiffAt ℝ ∞ r (p.1, φ p.2) := h1
    have h2' : r (p.1, φ p.2) ∈ φ.target := h2
    have h4 : ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ × Eu m) ∞
        (fun p : ℝ × S => (p.1, φ p.2)) p :=
      contMDiffAt_fst.prodMk_space
        ((contMDiffOn_chart.contMDiffAt (φ.open_source.mem_nhds h3)).comp p contMDiffAt_snd)
    exact (contMDiffOn_chart_symm.contMDiffAt (φ.open_target.mem_nhds h2')).comp p
      (h1'.contMDiffAt.comp p h4)
  · have ht : Filter.Tendsto (fun q : (ℝ × S) × S => ((q.1.1, φ q.1.2), φ q.2))
        (𝓝 (((0 : ℝ), x₀), x₀)) (𝓝 (((0 : ℝ), φ x₀), φ x₀)) := by
      rw [nhds_prod_eq, nhds_prod_eq (x := ((0 : ℝ), φ x₀))]
      exact htp.prodMap (φ.continuousAt hx₀)
    have hfst : Filter.Tendsto (fun q : (ℝ × S) × S => q.1) (𝓝 (((0 : ℝ), x₀), x₀))
        (𝓝 ((0 : ℝ), x₀)) := continuousAt_fst
    have hsnd : ∀ᶠ q : (ℝ × S) × S in 𝓝 (((0 : ℝ), x₀), x₀), q.2 ∈ φ.source :=
      continuousAt_snd (p := (((0 : ℝ), x₀), x₀)) (φ.open_source.mem_nhds hx₀)
    filter_upwards [ht hiff, hfst (htp hrt), hfst hsrc, hsnd] with q h1 h2 h3 h5
    have h1' : chartPairing S A f x₀ (φ q.1.2) (F (q.1.1, φ.symm (φ q.2)) - g (φ q.1.2)) = 0 ↔
      φ q.2 = r (q.1.1, φ q.1.2) := h1
    have h2' : r (q.1.1, φ q.1.2) ∈ φ.target := h2
    have h3' : q.1.2 ∈ φ.source := h3
    have h4 : g (φ q.1.2) = f q.1.2 := by simp [hg, φ.left_inv h3']
    rw [h4, φ.left_inv h5] at h1'
    rw [isNormalAt_iff_chart S hf hsymm x₀ h3', ← hφ, h1']
    constructor
    · intro h
      rw [← h, φ.left_inv h5]
    · intro h
      rw [h, φ.right_inv h2']

end Local

section Patch

variable {m : ℕ} {S : Type} [MetricSpace S] [CompactSpace S] [ChartedSpace (Eu m) S]

/-- **Patching, uniqueness.** If the relation `P t x y` is near each point `(0, x₀, x₀)` the graph
of a function of `(t, x)`, then for small `t` a point `y` near `x` with `P t x y` is unique. The
bound does not depend on `x`. -/
theorem exists_uniform_unique (P : ℝ → S → S → Prop)
    (h : ∀ x₀ : S, ∃ r : ℝ × S → S, ∀ᶠ q : (ℝ × S) × S in 𝓝 (((0 : ℝ), x₀), x₀),
      (P q.1.1 q.1.2 q.2 ↔ q.2 = r q.1)) :
    ∃ δ > (0 : ℝ), ∀ t x y y', |t| < δ → dist x y < δ → dist x y' < δ → P t x y → P t x y' →
      y = y' := by
  have key : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set S), ∀ t y y', |t| < s → dist x y < s →
      dist x y' < s → P t x y → P t x y' → y = y' := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x₀ _ => ?_
    obtain ⟨r, hr⟩ := h x₀
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hr
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ / 2, by positivity, fun {z} hz t y y' ht hy hy' h1 h2 => ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hz
    have hz1 : z.1 < δ / 2 := (le_abs_self _).trans_lt hz.1
    have hd : ∀ y, dist z.2 y < z.1 → dist (((t, z.2), y) : (ℝ × S) × S) ((0, x₀), x₀) < δ := by
      intro y hy
      have h3 : dist y x₀ ≤ dist z.2 y + dist z.2 x₀ := dist_triangle_left _ _ _
      have h4 : dist z.2 x₀ < δ / 2 := hz.2
      simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    exact ((hb (hd y hy)).1 h1).trans ((hb (hd y' hy')).1 h2).symm
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨δ / 2, by positivity, fun t x y y' => hb ?_ x (mem_univ x) t y y'⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

/-- **Patching, existence.** If the relation `P t x y` is near each point `(0, x₀, x₀)` the graph of
a smooth function of `(t, x)`, then for small `t` there are, near every `(t, x)`, smooth solutions
`y` of `P t x y` as close to `x` as we want. -/
theorem exists_uniform_solution (P : ℝ → S → S → Prop)
    (h : ∀ x₀ : S, ∃ r : ℝ × S → S,
      (∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ r p) ∧ r (0, x₀) = x₀ ∧
      ∀ᶠ q : (ℝ × S) × S in 𝓝 (((0 : ℝ), x₀), x₀), (P q.1.1 q.1.2 q.2 ↔ q.2 = r q.1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ t, |t| < ε → ∀ x : S, ∃ r : ℝ × S → S,
      ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ r (t, x) ∧
      ∀ᶠ p in 𝓝 (t, x), dist p.2 (r p) < δ ∧ P p.1 p.2 (r p) := by
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set S), ∃ r : ℝ × S → S,
      ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ r (t, x) ∧
      ∀ᶠ p in 𝓝 (t, x), dist p.2 (r p) < δ ∧ P p.1 p.2 (r p) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x₀ _ => ?_
    obtain ⟨r, hr, hr₀, hiff⟩ := h x₀
    have hc : ContinuousAt r (0, x₀) := hr.self_of_nhds.continuousAt
    have ht : Filter.Tendsto (fun p => (p, r p)) (𝓝 ((0 : ℝ), x₀)) (𝓝 (((0 : ℝ), x₀), x₀)) := by
      have := (continuousAt_id (x := ((0 : ℝ), x₀))).prodMk hc
      simpa [ContinuousAt, hr₀] using this
    have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), P p.1 p.2 (r p) :=
      (ht.eventually hiff).mono fun p hp => hp.2 rfl
    have h2 : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), dist p.2 (r p) < δ := by
      have h3 : ContinuousAt (fun p : ℝ × S => dist p.2 (r p)) (0, x₀) := continuousAt_snd.dist hc
      exact h3 (gt_mem_nhds (by simpa [hr₀] using hδ))
    filter_upwards [hr, (h2.and h1).eventually_nhds] with p h3 h4 using ⟨r, h3, h4⟩
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 key
  exact ⟨ε, hε, fun t ht x => hb (by simpa [Real.dist_eq] using ht) x (mem_univ x)⟩

omit [CompactSpace S] in
/-- **Patching.** If for small `t` the solutions `y` of `P t x y` near `x` are unique, and if there
are smooth local solutions near `x`, then the solutions near the diagonal form for small `t` a
smooth family of maps of the compact manifold. -/
theorem exists_smooth_solution (P : ℝ → S → S → Prop) {δ ε : ℝ} (hεδ : ε ≤ δ)
    (hu : ∀ t x y y', |t| < δ → dist x y < δ → dist x y' < δ → P t x y → P t x y' → y = y')
    (hs : ∀ t, |t| < ε → ∀ x : S, ∃ r : ℝ × S → S,
      ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ r (t, x) ∧
      ∀ᶠ p in 𝓝 (t, x), dist p.2 (r p) < δ ∧ P p.1 p.2 (r p)) :
    ∃ Ψ : ℝ × S → S, ∀ t, |t| < ε → ∀ x, ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ Ψ (t, x) ∧
      dist x (Ψ (t, x)) < δ ∧ P t x (Ψ (t, x)) := by
  have hex : ∀ p : ℝ × S, ∃ y, |p.1| < ε → dist p.2 y < δ ∧ P p.1 p.2 y := by
    intro p
    by_cases hp : |p.1| < ε
    · obtain ⟨r, -, hr⟩ := hs p.1 hp p.2
      exact ⟨r p, fun _ => hr.self_of_nhds⟩
    · exact ⟨p.2, fun h => absurd h hp⟩
  choose Ψ hΨ using hex
  refine ⟨Ψ, fun t ht x => ⟨?_, hΨ (t, x) ht⟩⟩
  obtain ⟨r, hr, hr'⟩ := hs t ht x
  refine hr.congr_of_eventuallyEq ?_
  have ht' : ∀ᶠ p : ℝ × S in 𝓝 (t, x), |p.1| < ε :=
    (continuous_abs.comp continuous_fst).continuousAt (gt_mem_nhds ht)
  filter_upwards [hr', ht'] with p h1 h2
  exact hu p.1 p.2 _ _ (h2.trans_le hεδ) (hΨ p h2).1 h1.1 (hΨ p h2).2 h1.2

end Patch

/-- The Euclidean scalar product of `ℝ^N`. -/
noncomputable def euclideanForm (N : ℕ) : Eu N →L[ℝ] Eu N →L[ℝ] ℝ := innerSL ℝ

theorem euclideanForm_apply {N : ℕ} (v w : Eu N) : euclideanForm N v w = inner ℝ v w := rfl

/-- If `e x` is a point of the image of `e` nearest to `z`, then `z - e x` is orthogonal to the
image of the derivative of `e` at `x`. -/
theorem isNormalAt_of_nearest {n N : ℕ} (M : ClosedManifold n) {e : M → Eu N}
    (he : ContMDiff (𝓡 n) (𝓡 N) ∞ e) {z : Eu N} {x : M}
    (hmin : ∀ y, dist z (e x) ≤ dist z (e y)) : IsNormalAt (fun _ => euclideanForm N) e z x := by
  have hx := mem_chart_source (Eu n) x
  obtain ⟨T, -, hTv⟩ := mfderiv_eq_chart M he x hx
  intro v
  rw [hTv v]
  set φ := chartAt (Eu n) x
  have h1 := ((contDiffAt_comp_chart_symm M he x (φ.map_source hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hgx : (e ∘ φ.symm) (φ x) = e x := by simp [φ.left_inv hx]
  have h2 := (h1.const_sub z).norm_sq
  have h3 : IsLocalMin (fun u => ‖z - (e ∘ φ.symm) u‖ ^ 2) (φ x) := by
    refine Filter.Eventually.of_forall fun u => ?_
    have h4 := hmin (φ.symm u)
    rw [dist_eq_norm, dist_eq_norm] at h4
    simp only [hgx]
    exact pow_le_pow_left₀ (norm_nonneg _) h4 2
  have h5 := congrArg (fun K : Eu n →L[ℝ] ℝ => K (T v)) (h3.hasFDerivAt_eq_zero h2)
  rw [hgx] at h5
  rw [euclideanForm_apply, real_inner_comm, inner_sub_left]
  simp at h5
  linarith

/-- A closed manifold has an embedding in some `ℝ^N` and a smooth retraction of a neighbourhood of
the image. -/
theorem exists_embedding_retraction {n : ℕ} (M : ClosedManifold n) :
    ∃ (N : ℕ) (e : EuclideanEmbedding n M N) (O : Set (Eu N)) (ρ : Eu N → M),
      IsOpen O ∧ range e.1 ⊆ O ∧ ContMDiffOn (𝓡 N) (𝓡 n) ∞ ρ O ∧ ∀ p, ρ (e.1 p) = p := by
  obtain ⟨N, e, he, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  have hex : ∀ z : Eu N, ∃ x : M, ∀ y, dist z (e x) ≤ dist z (e y) := fun z => by
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := M))
      (continuous_const.dist he.continuous (f := fun _ => z)).continuousOn
    exact ⟨x, fun y => hx (mem_univ y)⟩
  choose ρ hρ using hex
  have hρe : ∀ p, ρ (e p) = p := fun p => by
    have h1 := hρ (e p) p
    rw [dist_self] at h1
    exact (hemb.injective (dist_le_zero.1 h1)).symm
  refine ⟨N, ⟨e, he, hemb.injective, hinj⟩,
    {z | ∀ᶠ w in 𝓝 z, ContMDiffAt (𝓡 N) (𝓡 n) ∞ ρ w}, ρ, isOpen_setOfPred_eventually_nhds, ?_,
    fun z hz => (Filter.Eventually.self_of_nhds hz).contMDiffWithinAt, hρe⟩
  rintro _ ⟨x₀, rfl⟩
  obtain ⟨r, hr, -, hiff⟩ := exists_local_foot M (A := fun _ => euclideanForm N) he hinj
    contMDiff_const (fun _ v w => (real_inner_comm w v))
    (fun _ v hv => real_inner_self_pos.2 hv) x₀
  have hc : Filter.Tendsto ρ (𝓝 (e x₀)) (𝓝 x₀) := by
    rw [hemb.isInducing.tendsto_nhds_iff, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun z => 2 * dist z (e x₀)) (fun _ => dist_nonneg) (fun z => ?_) ?_
    · have h1 : dist (e (ρ z)) (e x₀) ≤ dist z (e (ρ z)) + dist z (e x₀) :=
        dist_triangle_left _ _ _
      have h2 := hρ z x₀
      simp only [Function.comp_apply]
      linarith
    · have h1 : Continuous fun z => 2 * dist z (e x₀) := by fun_prop
      simpa using h1.tendsto (e x₀)
  have hloc : ∀ᶠ z in 𝓝 (e x₀), ρ z = r z :=
    ((Filter.tendsto_id.prodMk_nhds hc).eventually hiff).mono fun z hz =>
      hz.1 (isNormalAt_of_nearest M he (hρ z))
  change ∀ᶠ z in 𝓝 (e x₀), ContMDiffAt (𝓡 N) (𝓡 n) ∞ ρ z
  filter_upwards [hr, hloc.eventually_nhds] with z h1 h2 using h1.congr_of_eventuallyEq h2

/-- **Normal graphs.** Let `F t : S → ℝ^N` be a smooth family of maps of a closed manifold, `F 0` an
immersion, and `A x` a smooth field of scalar products on `ℝ^N` along `S`. For small `t` there are
diffeomorphisms `Ψ t` of `S`, smooth also in `t`, with `Ψ 0 = id`, such that `F t (Ψ t x) - F 0 x`
is orthogonal for `A x` to the image of the derivative of `F 0` at `x`. -/
theorem exists_normal_graph {m N : ℕ} (S : ClosedManifold m) (F : ℝ × S → Eu N)
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 N) ∞ F)
    (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 N) (fun y => F (0, y)) x))
    (A : S → Eu N →L[ℝ] Eu N →L[ℝ] ℝ)
    (hA : ContMDiff (𝓡 m) 𝓘(ℝ, Eu N →L[ℝ] Eu N →L[ℝ] ℝ) ∞ A)
    (hsymm : ∀ x v w, A x v w = A x w v) (hpos : ∀ x v, v ≠ 0 → 0 < A x v v) :
    ∃ ε > (0 : ℝ), ∃ Ψ : ℝ × S → S,
      ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ Ψ (Ioo (-ε) ε ×ˢ univ) ∧ (∀ x, Ψ (0, x) = x) ∧
      (∀ t ∈ Ioo (-ε) ε, ∃ ψ : S ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ S, ∀ x, ψ x = Ψ (t, x)) ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ x, ∀ v : TangentSpace (𝓡 m) x,
        A x (mfderiv (𝓡 m) (𝓡 N) (fun y => F (0, y)) x v) (F (t, Ψ (t, x)) - F (0, x)) = 0 := by
  have := Manifold.metrizableSpace (𝓡 m) S
  let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  set f : S → Eu N := fun y => F (0, y) with hfdef
  have hf : ContMDiff (𝓡 m) (𝓡 N) ∞ f := hF.comp (contMDiff_const.prodMk contMDiff_id)
  -- the two relations: `y` as a function of `(t, x)` and `x` as a function of `(t, y)`
  have h₁ := exists_local_graph S hf hi hA hsymm hpos hF fun _ => rfl
  have h₂ : ∀ y₀ : S, ∃ r : ℝ × S → S,
      (∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ContMDiffAt (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ r p) ∧ r (0, y₀) = y₀ ∧
      ∀ᶠ q : (ℝ × S) × S in 𝓝 (((0 : ℝ), y₀), y₀),
        (IsNormalAt A f (F (q.1.1, q.1.2)) q.2 ↔ q.2 = r q.1) := by
    intro y₀
    obtain ⟨r, hr, hr₀, hiff⟩ := exists_local_foot S hf hi hA hsymm hpos y₀
    have hc : Filter.Tendsto F (𝓝 ((0 : ℝ), y₀)) (𝓝 (f y₀)) := hF.continuous.tendsto _
    refine ⟨fun p => r (F p), ?_, hr₀, ?_⟩
    · filter_upwards [hc.eventually hr] with p hp using hp.comp p hF.contMDiffAt
    · have ht : Filter.Tendsto (fun q : (ℝ × S) × S => (F q.1, q.2)) (𝓝 (((0 : ℝ), y₀), y₀))
          (𝓝 (f y₀, y₀)) := by
        rw [nhds_prod_eq, nhds_prod_eq (x := f y₀)]
        exact hc.prodMap Filter.tendsto_id
      exact ht.eventually hiff
  obtain ⟨δ₁, hδ₁, hu₁⟩ := exists_uniform_unique (fun t x y => IsNormalAt A f (F (t, y)) x)
    fun x₀ => (h₁ x₀).imp fun _ h => h.2.2
  obtain ⟨δ₂, hδ₂, hu₂⟩ := exists_uniform_unique (fun t y x => IsNormalAt A f (F (t, y)) x)
    fun x₀ => (h₂ x₀).imp fun _ h => h.2.2
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨ε₁, hε₁, hs₁⟩ :=
    exists_uniform_solution (fun t x y => IsNormalAt A f (F (t, y)) x) h₁ hδ
  obtain ⟨ε₂, hε₂, hs₂⟩ :=
    exists_uniform_solution (fun t y x => IsNormalAt A f (F (t, y)) x) h₂ hδ
  set δ := min δ₁ δ₂
  set ε := min (min ε₁ ε₂) δ
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) hδ
  have hεδ : ε ≤ δ := min_le_right _ _
  have hε₁' : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂' : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hu₁' : ∀ t x y y', |t| < δ → dist x y < δ → dist x y' < δ →
      IsNormalAt A f (F (t, y)) x → IsNormalAt A f (F (t, y')) x → y = y' :=
    fun t x y y' h1 h2 h3 => hu₁ t x y y' (h1.trans_le (min_le_left _ _))
      (h2.trans_le (min_le_left _ _)) (h3.trans_le (min_le_left _ _))
  have hu₂' : ∀ t y x x', |t| < δ → dist y x < δ → dist y x' < δ →
      IsNormalAt A f (F (t, y)) x → IsNormalAt A f (F (t, y)) x' → x = x' :=
    fun t x y y' h1 h2 h3 => hu₂ t x y y' (h1.trans_le (min_le_right _ _))
      (h2.trans_le (min_le_right _ _)) (h3.trans_le (min_le_right _ _))
  obtain ⟨Ψ, hΨ⟩ := exists_smooth_solution (fun t x y => IsNormalAt A f (F (t, y)) x) hεδ hu₁'
    fun t ht => hs₁ t (ht.trans_le hε₁')
  obtain ⟨Θ, hΘ⟩ := exists_smooth_solution (fun t y x => IsNormalAt A f (F (t, y)) x) hεδ hu₂'
    fun t ht => hs₂ t (ht.trans_le hε₂')
  refine ⟨ε, hε, Ψ, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, -⟩
    exact (hΨ t (abs_lt.2 ht) x).1.contMDiffWithinAt
  · intro x
    have h0 : |(0 : ℝ)| < ε := by simpa using hε
    refine hu₁' 0 x _ x (h0.trans_le hεδ) (hΨ 0 h0 x).2.1 (by simpa using hδ) (hΨ 0 h0 x).2.2 ?_
    intro v
    simp [hfdef]
  · intro t ht
    have ht' : |t| < ε := abs_lt.2 ht
    have hι : ContMDiff (𝓡 m) (𝓘(ℝ).prod (𝓡 m)) ∞ fun x : S => (t, x) :=
      contMDiff_const.prodMk contMDiff_id
    refine ⟨⟨⟨fun x => Ψ (t, x), fun y => Θ (t, y), fun x => ?_, fun y => ?_⟩, ?_, ?_⟩,
      fun x => rfl⟩
    · obtain ⟨-, h1, h2⟩ := hΨ t ht' x
      obtain ⟨-, h3, h4⟩ := hΘ t ht' (Ψ (t, x))
      exact hu₂' t (Ψ (t, x)) _ x (ht'.trans_le hεδ) h3 (by rwa [dist_comm]) h4 h2
    · obtain ⟨-, h1, h2⟩ := hΘ t ht' y
      obtain ⟨-, h3, h4⟩ := hΨ t ht' (Θ (t, y))
      exact hu₁' t (Θ (t, y)) _ y (ht'.trans_le hεδ) h3 (by rwa [dist_comm]) h4 h2
    · exact fun x => (hΨ t ht' x).1.comp x hι.contMDiffAt
    · exact fun y => (hΘ t ht' y).1.comp y hι.contMDiffAt
  · intro t ht x v
    exact (hΨ t (abs_lt.2 ht) x).2.2 v

end DistinctAreas
