/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.Families
public import DistinctAreas.Geometry.VariedVarifold

/-!
# Corollary 1.2, parts (a) and (d)

Both parts are about a metric `g` with the property (1), `HasIndependentMasses g`. By Theorem 1.1
almost every metric has this property.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n} {g : SymTensor n M}

/-- **Corollary 1.2 (a).** Let `g` have the property (1). Two elements of
`S_1(g) ∪ ... ∪ S_{n-1}(g)` with the same mass are equal. The two dimensions may be different. -/
theorem eq_of_mass_eq (hg : HasIndependentMasses g) {V W : Measure (Plane n M)}
    (hV : ∃ m, 1 ≤ m ∧ m ≤ n - 1 ∧ V ∈ stationaryClass g m)
    (hW : ∃ m, 1 ≤ m ∧ m ≤ n - 1 ∧ W ∈ stationaryClass g m) (h : V univ = W univ) : V = W := by
  have hVf : IsFiniteMeasure V := by
    obtain ⟨m, -, -, hm⟩ := hV
    exact ⟨lt_top_iff_ne_top.2 (isIntegralVarifold_of_mem hm).1⟩
  have hWf : IsFiniteMeasure W := by
    obtain ⟨m, -, -, hm⟩ := hW
    exact ⟨lt_top_iff_ne_top.2 (isIntegralVarifold_of_mem hm).1⟩
  have h1 := hg 2 ![V, W] ![1, -1] (Fin.forall_fin_two.2 ⟨hV, hW⟩)
    (by simp [Fin.sum_univ_two, measureReal_def, h])
  ext A hA
  have h2 := h1 A hA
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_one,
    Rat.cast_neg, one_mul, neg_mul] at h2
  have h3 : V.real A = W.real A := by linarith
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top V A) (measure_ne_top W A)).1 h3

/-- The mass of an immersed varifold is the area of the immersion. -/
theorem immersedVarifold_real_univ {m : ℕ} {S : ClosedManifold m} {f : S → M}
    (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f) (hi : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) :
    (immersedVarifold g S f).real univ = (areaMeasure g S f).real univ := by
  unfold immersedVarifold
  rw [measureReal_def, Measure.map_apply (measurable_tangentPlane hf hi) MeasurableSet.univ,
    preimage_univ, measureReal_def]

/-- The varifold of a closed minimal immersion of dimension `m ≥ 1` belongs to `S_m(g)`. For `m = 1`
this says that it is a nonzero stationary integral varifold. -/
theorem immersedVarifold_mem {m : ℕ} (hg : g ∈ Met n M) {S : ClosedManifold m} {f : S → M}
    (hf : IsMinimalImmersion g S f) : immersedVarifold g S f ∈ stationaryClass g m := by
  by_cases hm : m = 1
  · subst hm
    have h1 : immersedVarifold g S f ≠ 0 := by
      intro h0
      have h2 := area_pos_of_immersion hg hf.smooth hf.immersion
      have h3 := immersedVarifold_real_univ (g := g) hf.smooth hf.immersion
      rw [h0] at h3
      simp only [measureReal_def, Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero] at h3
      exact h2.ne h3
    simpa [stationaryClass] using
      ⟨h1, isIntegralVarifold_immersedVarifold g hf.smooth hf.immersion,
        isStationary_immersedVarifold hg hf⟩
  · simp only [stationaryClass, ite_eq_right hm, mem_ofPred_eq]
    exact ⟨S, f, hf, rfl⟩

/-- **Corollary 1.2 (d).** Let `g` have the property (1), and let `f_τ`, `0 ≤ τ ≤ 1`, be a smooth
family of closed minimal immersions of a manifold of dimension `1 ≤ m ≤ n - 1`. Then the varifold of
`f_τ` does not depend on `τ`. -/
theorem immersedVarifold_family_const {m : ℕ} (hgM : g ∈ Met n M) (hg : HasIndependentMasses g)
    (h1 : 1 ≤ m) (hmn : m ≤ n - 1) {S : ClosedManifold m} {f : ℝ × S → M}
    (hf : ContMDiffOn (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ f (Icc 0 1 ×ˢ univ))
    (hmin : ∀ τ ∈ Icc (0 : ℝ) 1, IsMinimalImmersion g S fun x => f (τ, x)) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      immersedVarifold g S (fun x => f (τ, x)) = immersedVarifold g S fun x => f (τ', x) := by
  -- the family runs through `[0, 1]` as `τ = sin² s`, for all real times `s`
  have hθ : ∀ s : ℝ, Real.sin s ^ 2 ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨sq_nonneg _, Real.sin_sq_le_one s⟩
  have hG : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ fun p : ℝ × S => f (Real.sin p.1 ^ 2, p.2) := by
    have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)) ∞
        fun p : ℝ × S => (Real.sin p.1 ^ 2, p.2) :=
      (((Real.contDiff_sin.pow 2).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
    rw [← contMDiffOn_univ] at h2 ⊢
    exact hf.comp h2 fun p _ => ⟨hθ p.1, mem_univ _⟩
  let a : ℝ → ℝ := fun s => (areaMeasure g S fun x => f (Real.sin s ^ 2, x)).real univ
  have ha : ∀ s, HasDerivAt a 0 s := by
    intro s
    have h3 := (hmin _ (hθ s)).critical (fun p => f (Real.sin (s + p.1) ^ 2, p.2))
      (hG.comp ((((contDiff_const.add contDiff_id).contMDiff).comp
        contMDiff_fst).prodMk contMDiff_snd : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)) ∞
          fun p : ℝ × S => (s + p.1, p.2))) fun x => by simp
    have h4 : HasDerivAt (fun r => a (s + r)) 0 0 := h3
    have h4' : HasDerivAt (fun r => a (s + r)) 0 (s - s) := by rwa [sub_self]
    have h5 := h4'.comp_sub_const s s
    simpa using h5
  have hconst : ∀ s s', a s = a s' := fun s s' =>
    is_const_of_deriv_eq_zero (fun s => (ha s).differentiableAt) (fun s => (ha s).deriv) s s'
  have hsurj : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ s, Real.sin s ^ 2 = τ := fun τ hτ =>
    ⟨Real.arcsin √τ, by
      rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg τ]) (Real.sqrt_le_one.2 hτ.2),
        Real.sq_sqrt hτ.1]⟩
  intro τ hτ τ' hτ'
  obtain ⟨s, rfl⟩ := hsurj τ hτ
  obtain ⟨s', rfl⟩ := hsurj τ' hτ'
  have hs := hmin _ hτ
  have hs' := hmin _ hτ'
  refine eq_of_mass_eq hg ⟨m, h1, hmn, immersedVarifold_mem hgM hs⟩
    ⟨m, h1, hmn, immersedVarifold_mem hgM hs'⟩ ?_
  have h6 := hconst s s'
  have h7 := (immersedVarifold_real_univ (g := g) hs.smooth hs.immersion).trans
    (h6.trans (immersedVarifold_real_univ (g := g) hs'.smooth hs'.immersion).symm)
  exact (ENNReal.toReal_eq_toReal_iff'
    (isIntegralVarifold_immersedVarifold g hs.smooth hs.immersion).1
    (isIntegralVarifold_immersedVarifold g hs'.smooth hs'.immersion).1).1 h7

end DistinctAreas
