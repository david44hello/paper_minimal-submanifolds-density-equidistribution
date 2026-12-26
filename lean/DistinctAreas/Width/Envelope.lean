/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.Assembly

/-!
# The derivative of a mass that is only a function of the time

Let `γ` be a smooth path of metrics and `ζ` a real function. For almost every `t` at which `ζ` is
differentiable, every element of `S_m(γ t)` with the mass `ζ t` has the derivative of mass `ζ' t` in
the direction of the path. This is the first step in the proof of Theorem 1.3 (b), by Lemma 4.1.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

/-- **Lemma 4.1 for sums of charts.** For almost every `t` at which `ζ` is differentiable, critical
points of finitely many charts whose values add up to `ζ t` have time derivatives that add up to
`ζ' t`. -/
theorem volume_sum_eq_zero {N : ℕ} (C : Fin N → SmoothChart) (ζ : ℝ → ℝ) :
    volume {t : ℝ | DifferentiableAt ℝ ζ t ∧ ∃ v d : Fin N → ℝ,
      (∀ a, (C a).Represents t (v a) (d a)) ∧ ∑ a, v a = ζ t ∧ ∑ a, d a ≠ deriv ζ t} = 0 := by
  classical
  let X := ∀ a, EuclideanSpace ℝ (Fin (C a).q)
  let e := toEuclidean (E := X)
  let pr : ∀ a, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) →L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin (C a).q) := fun a =>
    (ContinuousLinearMap.fst ℝ ℝ _).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun a => EuclideanSpace ℝ (Fin (C a).q)) a) ∘L
        (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) →L[ℝ] X) ∘L
        ContinuousLinearMap.snd ℝ ℝ _)
  let W : Set (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ X))) := ⋂ a, pr a ⁻¹' (C a).W
  have hW : IsOpen W := isOpen_iInter_of_finite fun a => (C a).isOpen.preimage (pr a).continuous
  let L : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ X)) → ℝ := fun p => ∑ a, (C a).L (pr a p)
  have hL : ContDiffOn ℝ ∞ L W := by
    refine ContDiffOn.sum fun a _ => ?_
    exact (C a).smooth.comp (pr a).contDiff.contDiffOn fun p hp => mem_iInter.1 hp a
  refine measure_mono_null ?_ (volume_sard_rough _ W hW L hL ζ)
  rintro t ⟨hz, v, d, hrep, hv, hd⟩
  choose x hxW hxv hxc hxd using hrep
  refine ⟨hz, e x, ?_, ?_, ?_, ?_⟩
  · exact mem_iInter.2 fun a => by simpa [pr] using hxW a
  all_goals
    have hpr : ∀ a, pr a (t, e x) = (t, x a) := fun a => by simp [pr]
  all_goals
    have hder : ∀ w, fderiv ℝ L (t, e x) w = ∑ a, fderiv ℝ (C a).L (t, x a) (pr a w) := by
      intro w
      have h1 : ∀ a, HasFDerivAt (fun p => (C a).L (pr a p))
          (fderiv ℝ (C a).L (t, x a) ∘L pr a) (t, e x) := by
        intro a
        have h2 : HasFDerivAt (C a).L (fderiv ℝ (C a).L (t, x a)) (pr a (t, e x)) := by
          rw [hpr]
          exact (((C a).smooth.contDiffAt ((C a).isOpen.mem_nhds (hxW a))).differentiableAt
            (by simp)).hasFDerivAt
        exact h2.comp _ (pr a).hasFDerivAt
      have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => h1 a
      rw [show L = fun p => ∑ a, (C a).L (pr a p) from rfl, h3.fderiv]
      simp
  · intro y
    rw [hder]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : pr a (0, y) = (0, (e.symm y) a) := by simp [pr]
    rw [this, hxc a]
  · change ∑ a, (C a).L (pr a (t, e x)) = ζ t
    simp_rw [hpr, hxv]
    exact hv
  · rw [hder]
    have : ∀ a, pr a (1, 0) = (1, 0) := fun a => by
      change ((1 : ℝ), (e.symm 0) a) = _
      rw [map_zero]
      rfl
    simp_rw [this, hxd]
    exact hd

variable {n : ℕ} {M : ClosedManifold n}

/-- A smooth path of tensors is continuous for the `C^∞` topology. -/
theorem HasPathDeriv.continuous {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') :
    Continuous γ :=
  isRep_symTensor.continuous_path rfl ((isSmoothPath_iff γ).1 hγ.smooth)

/-- The time derivative of a smooth path of tensors is continuous for the `C^∞` topology. -/
theorem HasPathDeriv.continuous_deriv {γ γ' : ℝ → SymTensor n M} (hγ : HasPathDeriv γ γ') :
    Continuous γ' :=
  isRep_symTensor.continuous_path rfl ((isSmoothPath_iff γ').1 hγ.smooth_deriv)

/-- **The derivative of the mass along a path.** Let `γ` be a smooth path of tensors and `ζ` a real
function. For almost every `t`, if `γ t` is a metric, `ζ` is differentiable at `t`, and `V` is an
element of `S_m(γ t)` with the mass `ζ t`, then the derivative of the mass of `V` in the direction
`γ' t` is `ζ' t`. -/
theorem ae_massDerivative_eq {m : ℕ} (hmod : HasModels M m) {γ γ' : ℝ → SymTensor n M}
    (hγ : HasPathDeriv γ γ') (ζ : ℝ → ℝ) :
    ∀ᵐ t : ℝ, γ t ∈ Met n M → DifferentiableAt ℝ ζ t → ∀ V ∈ stationaryClass (γ t) m,
      V.real univ = ζ t → massDerivative (γ t) (γ' t) V = deriv ζ t := by
  obtain ⟨A, hA⟩ := hmod
  choose C hC using fun j => (A j).exists_countable_charts hγ hγ.continuous
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null (ι := Σ r : ℕ, (Fin r → ℕ) × (Fin r → ℕ))
    fun x => volume_sum_eq_zero (fun a => C (x.2.1 a) (x.2.2 a)) ζ)
  intro t ht
  simp only [mem_ofPred_eq, not_forall] at ht
  obtain ⟨htM, hz, V, hV, hVz, hne⟩ := ht
  obtain ⟨r, j, v, d, hr, hv, hd⟩ := hA (γ t) htM V hV
  choose hdom u hu hval hder using hr
  choose l hl using fun a => hC (j a) t (hdom a) htM (u a) (hu a)
  refine mem_iUnion.2 ⟨⟨r, j, l⟩, hz, v, fun a => d a (γ' t), fun a => ?_, ?_, ?_⟩
  · have := hl a
    rwa [hval a, hder a] at this
  · rw [← hv, hVz]
  · rw [← hd]
    exact hne

end DistinctAreas
