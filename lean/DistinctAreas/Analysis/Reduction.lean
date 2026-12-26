/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# Reduction of a variational problem to finitely many parameters

This is the abstract form of Lemma 2.3 of the paper for `m ≥ 2`. A smooth function `A (t, u)` on an
open set of `ℝ × U`, `U` a Banach space, has a smooth gradient `H (t, u)` in a second Banach space.
If the derivative of `H (t₀, ·)` at a zero `u₀` is a Fredholm operator, then all zeros of `H` near
`(t₀, u₀)` are described by the critical points of one smooth function `L (t, x)` of `t` and
finitely many real parameters `x`.
-/

@[expose] public section

open scoped ContDiff Topology
open Filter ContinuousLinearMap

namespace DistinctAreas

section Implicit

variable {X U G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The implicit function theorem with smoothness in a whole neighbourhood of the base point. -/
theorem exists_smooth_implicit {Ψ : X × U → G} {z₀ : X × U} {O : Set (X × U)} (hO : IsOpen O)
    (hz : z₀ ∈ O) (hΨ : ContDiffOn ℝ ∞ Ψ O) (h0 : Ψ z₀ = 0)
    (hinv : (fderiv ℝ Ψ z₀ ∘L .inr ℝ X U).IsInvertible) :
    ∃ ψ : X → U, ψ z₀.1 = z₀.2 ∧ (∀ᶠ x in 𝓝 z₀.1, ContDiffAt ℝ ∞ ψ x) ∧
      (∀ᶠ z in 𝓝 z₀, Ψ z = 0 → ψ z.1 = z.2) := by
  have hat : ∀ z ∈ O, ContDiffAt ℝ ∞ Ψ z := fun z hzO => hΨ.contDiffAt (hO.mem_nhds hzO)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  set ψ := (hat z₀ hz).implicitFunction hn hinv with hψ
  have hself : ψ z₀.1 = z₀.2 := (hat z₀ hz).implicitFunction_apply_self hn hinv
  have hiff := (hat z₀ hz).eventually_apply_eq_iff_implicitFunction hn hinv
  have hzero := (hat z₀ hz).eventually_apply_implicitFunction hn hinv
  have hsm : ContDiffAt ℝ ∞ ψ z₀.1 := (hat z₀ hz).contDiffAt_implicitFunction hn hinv
  refine ⟨ψ, hself, ?_, ?_⟩
  · have hcont : ∀ᶠ x in 𝓝 z₀.1, ContinuousAt ψ x := by
      have h1 : ContDiffAt ℝ 1 ψ z₀.1 := hsm.of_le (by simp)
      filter_upwards [h1.eventually (by simp)] with x hx using hx.continuousAt
    have hpair : Tendsto (fun x => (x, ψ x)) (𝓝 z₀.1) (𝓝 z₀) := by
      have := (continuousAt_id (x := z₀.1)).prodMk hsm.continuousAt
      simpa [ContinuousAt, hself] using this
    have hopen : ∀ᶠ z in 𝓝 z₀, z ∈ O ∧ (fderiv ℝ Ψ z ∘L .inr ℝ X U).IsInvertible := by
      refine Filter.Eventually.and (hO.mem_nhds hz) ?_
      have hc : ContinuousAt (fun z => fderiv ℝ Ψ z ∘L .inr ℝ X U) z₀ := by
        have h1 : ContinuousAt (fderiv ℝ Ψ) z₀ :=
          ((hat z₀ hz).fderiv_right (m := 0) (by simp)).continuousAt
        exact h1.clm_comp continuousAt_const
      obtain ⟨M, hM⟩ := hinv
      have hnh : Set.range ((↑) : (U ≃L[ℝ] G) → U →L[ℝ] G) ∈ 𝓝 (fderiv ℝ Ψ z₀ ∘L .inr ℝ X U) := by
        rw [← hM]; exact ContinuousLinearEquiv.nhds M
      filter_upwards [hc hnh] with z hz'
      obtain ⟨N, hN⟩ := hz'
      exact ⟨N, hN⟩
    filter_upwards [hcont, hpair.eventually hopen, hzero, hzero.eventually_nhds]
      with x hcx hOx hx0 hxev
    have hat' := hat _ hOx.1
    have hiff' := hat'.eventually_apply_eq_iff_implicitFunction hn hOx.2
    have hsm' := hat'.contDiffAt_implicitFunction hn hOx.2
    have hpair' : Tendsto (fun y => (y, ψ y)) (𝓝 x) (𝓝 (x, ψ x)) :=
      (continuousAt_id (x := x)).prodMk hcx
    refine hsm'.congr_of_eventuallyEq ?_
    filter_upwards [hpair'.eventually hiff', hxev] with y hy hy0
    exact (hy.1 (hy0.trans hx0.symm)).symm
  · filter_upwards [hiff] with z hz' hz0
    exact hz'.1 (hz0.trans h0.symm)

end Implicit

variable {U F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Reduction to finitely many parameters.** Let `U` and `F` be Banach spaces. Let `A` and `H` be
smooth on an open set `O` of `ℝ × U`, and let `H` be the gradient of `A` in `u` for a continuous
bilinear pairing `B`. Let `H (t₀, u₀) = 0`, and let the derivative of `H (t₀, ·)` at `u₀` be a
Fredholm operator. Then there are a number `q`, an open set `W` of `ℝ × ℝ^q` and a smooth function
`L` on `W` such that every zero `(t, u)` of `H` near `(t₀, u₀)` gives a point `(t, x)` of `W` with
`∂L/∂x = 0`, `L = A (t, u)` and `∂L/∂t = ∂A/∂t`. -/
theorem exists_finite_reduction (A : ℝ × U → ℝ) (H : ℝ × U → F) (B : F →L[ℝ] U →L[ℝ] ℝ)
    {O : Set (ℝ × U)} (hO : IsOpen O) (hA : ContDiffOn ℝ ∞ A O) (hH : ContDiffOn ℝ ∞ H O)
    (hgrad : ∀ p ∈ O, ∀ v : U, fderiv ℝ A p (0, v) = B (H p) v)
    {t₀ : ℝ} {u₀ : U} (hp : (t₀, u₀) ∈ O) (hz : H (t₀, u₀) = 0)
    (hfred : (fderiv ℝ H (t₀, u₀) ∘L .inr ℝ ℝ U).IsFredholm) :
    ∃ (q : ℕ) (W : Set (ℝ × EuclideanSpace ℝ (Fin q))) (L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ),
      IsOpen W ∧ ContDiffOn ℝ ∞ L W ∧
      ∀ᶠ p in 𝓝 (t₀, u₀), H p = 0 → ∃ x, (p.1, x) ∈ W ∧ L (p.1, x) = A p ∧
        (∀ y, fderiv ℝ L (p.1, x) (0, y) = 0) ∧
        fderiv ℝ L (p.1, x) (1, 0) = fderiv ℝ A p (1, 0) := by
  set J := fderiv ℝ H (t₀, u₀) ∘L .inr ℝ ℝ U with hJ
  have : FiniteDimensional ℝ J.ker := hfred.finite_ker
  obtain ⟨Q, hQ⟩ : J.ker.ClosedComplemented := .of_finiteDimensional _
  obtain ⟨P, hP⟩ : J.range.ClosedComplemented := hfred.closedComplemented_range
  have : CompleteSpace J.range := hfred.isClosed_range.completeSpace_coe
  let e := toEuclidean (E := J.ker)
  let X := EuclideanSpace ℝ (Fin (Module.finrank ℝ J.ker))
  let Ψ : (ℝ × X) × U → J.ker × J.range :=
    fun z => (Q (z.2 - u₀) - e.symm z.1.2, P (H (z.1.1, z.2)))
  let ι : (ℝ × X) × U →L[ℝ] ℝ × U := ((fst ℝ ℝ X) ∘L (fst ℝ (ℝ × X) U)).prod (snd ℝ (ℝ × X) U)
  let O' : Set ((ℝ × X) × U) := ι ⁻¹' O
  have hO' : IsOpen O' := hO.preimage ι.continuous
  have hz₀ : (((t₀, 0), u₀) : (ℝ × X) × U) ∈ O' := hp
  have hHι : ContDiffOn ℝ ∞ (fun z => H (ι z)) O' :=
    hH.comp ι.contDiff.contDiffOn (fun z hz => hz)
  have hΨ : ContDiffOn ℝ ∞ Ψ O' := by
    refine ContDiffOn.prodMk ?_ (P.contDiff.comp_contDiffOn hHι)
    exact ContDiff.contDiffOn (by fun_prop)
  have hΨ0 : Ψ ((t₀, 0), u₀) = 0 := by simp [Ψ, hz]
  have hder : fderiv ℝ Ψ ((t₀, 0), u₀) ∘L .inr ℝ (ℝ × X) U = Q.prod (P ∘L J) := by
    have h1 : HasFDerivAt H (fderiv ℝ H (t₀, u₀)) (ι ((t₀, 0), u₀)) :=
      ((hH.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h2 := P.hasFDerivAt.comp _ (h1.comp _ ι.hasFDerivAt)
    have h3 : HasFDerivAt (fun z : (ℝ × X) × U => Q (z.2 - u₀) - e.symm z.1.2)
        (Q ∘L snd ℝ (ℝ × X) U - (e.symm : X →L[ℝ] J.ker) ∘L (snd ℝ ℝ X) ∘L (fst ℝ (ℝ × X) U))
        ((t₀, 0), u₀) := by
      refine HasFDerivAt.sub ?_ ?_
      · exact Q.hasFDerivAt.comp _ ((snd ℝ (ℝ × X) U).hasFDerivAt.sub_const u₀)
      · exact ((e.symm : X →L[ℝ] J.ker) ∘L (snd ℝ ℝ X) ∘L (fst ℝ (ℝ × X) U)).hasFDerivAt
    have h4 : fderiv ℝ Ψ ((t₀, 0), u₀) = _ := (h3.prodMk h2).fderiv
    rw [h4]
    refine ContinuousLinearMap.ext fun v => Prod.ext ?_ rfl
    change Q v - e.symm (0 : X) = Q v
    rw [map_zero, sub_zero]
  have hinv : (fderiv ℝ Ψ ((t₀, 0), u₀) ∘L .inr ℝ (ℝ × X) U).IsInvertible := by
    rw [hder]
    have hinj : (Q.prod (P ∘L J)).ker = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have hv1 : Q v = 0 := congrArg Prod.fst hv
      have hv2 : P (J v) = 0 := congrArg Prod.snd hv
      have hJv : J v = 0 := by
        have := hP ⟨J v, LinearMap.mem_range_self _ v⟩
        rw [hv2] at this
        exact (congrArg Subtype.val this).symm
      have := hQ ⟨v, hJv⟩
      rw [hv1] at this
      exact (congrArg Subtype.val this).symm
    have hsurj : (Q.prod (P ∘L J)).range = ⊤ := by
      rw [LinearMap.range_eq_top]
      rintro ⟨k, ⟨g, w, rfl⟩⟩
      refine ⟨w - Q w + k, Prod.ext ?_ ?_⟩
      · simp [hQ]
      · have hk : J (k : U) = 0 := k.2
        have hw : J (Q w : U) = 0 := (Q w).2
        have := hP ⟨J w, LinearMap.mem_range_self _ w⟩
        simpa [hk, hw] using this
    exact ⟨ContinuousLinearEquiv.ofBijective _ hinj hsurj, by ext v <;> simp⟩
  obtain ⟨ψ, hψ0, hψs, hψu⟩ := exists_smooth_implicit hO' hz₀ hΨ hΨ0 hinv
  have hψc : ContinuousAt ψ (t₀, 0) := hψs.self_of_nhds.continuousAt
  have hev : ∀ᶠ x in 𝓝 ((t₀, 0) : ℝ × X), ContDiffAt ℝ ∞ ψ x ∧ (x.1, ψ x) ∈ O := by
    refine hψs.and ?_
    have : Tendsto (fun x : ℝ × X => (x.1, ψ x)) (𝓝 (t₀, 0)) (𝓝 (t₀, u₀)) := by
      have := (continuousAt_fst (p := ((t₀, 0) : ℝ × X))).prodMk hψc
      simpa [ContinuousAt, hψ0] using this
    exact this (hO.mem_nhds hp)
  obtain ⟨W, hWsub, hWo, hW0⟩ := eventually_nhds_iff.1 hev
  have hAd : ∀ p ∈ O, HasFDerivAt A (fderiv ℝ A p) p := fun p hp' =>
    ((hA.contDiffAt (hO.mem_nhds hp')).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, W, fun x => A (x.1, ψ x), hWo, ?_, ?_⟩
  · intro x hx
    have h1 := hWsub x hx
    exact ((hA.contDiffAt (hO.mem_nhds h1.2)).comp x
      (contDiffAt_fst.prodMk h1.1)).contDiffWithinAt
  · have hlift : Tendsto (fun p : ℝ × U => (((p.1, e (Q (p.2 - u₀))), p.2) : (ℝ × X) × U))
        (𝓝 (t₀, u₀)) (𝓝 ((t₀, 0), u₀)) := by
      have : Continuous fun p : ℝ × U => (((p.1, e (Q (p.2 - u₀))), p.2) : (ℝ × X) × U) := by
        fun_prop
      simpa using this.tendsto (t₀, u₀)
    have hW : ∀ᶠ p : ℝ × U in 𝓝 (t₀, u₀), ((p.1, e (Q (p.2 - u₀))) : ℝ × X) ∈ W :=
      (continuous_fst.tendsto _ |>.comp hlift).eventually (hWo.mem_nhds hW0)
    filter_upwards [hlift.eventually hψu, hW] with p hpu hpW hp0
    have hu : ψ (p.1, e (Q (p.2 - u₀))) = p.2 := hpu (by simp [Ψ, hp0])
    have hpe : (p.1, ψ (p.1, e (Q (p.2 - u₀)))) = p := by rw [hu]
    refine ⟨e (Q (p.2 - u₀)), hpW, congrArg A hpe, ?_⟩
    have h1 := hWsub _ hpW
    have hpO : p ∈ O := hpe ▸ h1.2
    have hψd := (h1.1.differentiableAt (by simp)).hasFDerivAt
    have hAp : HasFDerivAt A (fderiv ℝ A p)
        ((p.1, e (Q (p.2 - u₀))).1, ψ (p.1, e (Q (p.2 - u₀)))) := by
      exact hpe.symm ▸ hAd p hpO
    have hL := hAp.comp (p.1, e (Q (p.2 - u₀)))
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((p.1, e (Q (p.2 - u₀))) : ℝ × X))).prodMk hψd)
    have hkey : ∀ (s : ℝ) (v : U), fderiv ℝ A p (s, v) = fderiv ℝ A p (s, 0) := by
      intro s v
      have : ((s, v) : ℝ × U) = (s, 0) + (0, v) := by simp
      rw [this, map_add, hgrad p hpO v, hp0]
      simp
    have hL' : ∀ (s : ℝ) (y : X),
        fderiv ℝ (fun x : ℝ × X => A (x.1, ψ x)) (p.1, e (Q (p.2 - u₀))) (s, y) =
          fderiv ℝ A p (s, 0) := by
      intro s y
      have := congrArg (fun T => T (s, y)) hL.fderiv
      refine this.trans ?_
      simpa using hkey s _
    refine ⟨fun y => ?_, ?_⟩
    · rw [hL' 0 y]
      exact map_zero _
    · rw [hL' 1 0]

end DistinctAreas
