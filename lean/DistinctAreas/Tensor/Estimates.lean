/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# Calculus estimates for the `C^∞` topology

Bounds for all derivatives under a change of coordinates and under multiplication with a cut-off
function, smoothness of series of functions on open sets, and continuity of the derivatives of a
function that depends smoothly on a parameter.
-/

@[expose] public section

open scoped ContDiff Topology Nat
open Set Filter

namespace DistinctAreas

/-- Every natural number is at most the smoothness order `∞`. -/
theorem natCast_le_infty (m : ℕ) : (m : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

section Estimates

variable {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivatives up to a given order of a smooth function are bounded near a point. -/
theorem exists_bound_iteratedFDeriv {g : X → F} {U : Set X} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {y₀ : X} (hy : y₀ ∈ U) (l : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ y in 𝓝 y₀, ∀ i ≤ l, ‖iteratedFDeriv ℝ i g y‖ ≤ A := by
  have hpos : ∀ i, 0 ≤ ‖iteratedFDeriv ℝ i g y₀‖ + 1 := fun i => by positivity
  refine ⟨1 + ∑ i ∈ Finset.range (l + 1), (‖iteratedFDeriv ℝ i g y₀‖ + 1),
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hpos i), ?_⟩
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ i ∈ Finset.range (l + 1),
      ‖iteratedFDeriv ℝ i g y‖ < ‖iteratedFDeriv ℝ i g y₀‖ + 1 := by
    rw [Filter.eventually_all_finset]
    intro i _
    have h2 : ContinuousAt (iteratedFDeriv ℝ i g) y₀ :=
      (hg.contDiffAt (hU.mem_nhds hy)).continuousAt_iteratedFDeriv (natCast_le_infty _)
    exact h2.norm.eventually_lt continuousAt_const (by simp)
  filter_upwards [h1] with y hy1 i hi
  have hi' : i ∈ Finset.range (l + 1) := Finset.mem_range.2 (by omega)
  have h3 := Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i g y₀‖ + 1)
    (fun i _ => hpos i) hi'
  have h4 := hy1 i hi'
  linarith

/-- **Change of coordinates.** If `f y = Θ y (h (ψ y))` with fixed smooth `Θ` and `ψ`, then the
derivatives of `f` near a point are bounded by the derivatives of `h`, uniformly in `h`. -/
theorem exists_bound_change {Θ : X → F →L[ℝ] F} {ψ : X → Y} {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hΘ : ContDiffOn ℝ ∞ Θ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hUV : MapsTo ψ U V) {y₀ : X} (hy : y₀ ∈ U) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 y₀, ∀ (f : X → F) (h : Y → F) (B : ℝ), ContDiffOn ℝ ∞ h V →
      (∀ z ∈ U, f z = Θ z (h (ψ z))) → (∀ i ≤ l, ‖iteratedFDeriv ℝ i h (ψ y)‖ ≤ B) →
      ‖iteratedFDeriv ℝ l f y‖ ≤ C * B := by
  obtain ⟨A, hA, hA'⟩ := exists_bound_iteratedFDeriv hU hΘ hy l
  obtain ⟨D, hD, hD'⟩ := exists_bound_iteratedFDeriv hU hψ hy l
  refine ⟨∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * A * (((l - i)! : ℝ) * D ^ (l - i)),
    Finset.sum_nonneg fun i _ => by positivity, ?_⟩
  filter_upwards [hA', hD', hU.mem_nhds hy] with y h1 h2 hyU f h B hh hf hB
  have hUu := hU.uniqueDiffOn (𝕜 := ℝ)
  have hcomp : ContDiffOn ℝ ∞ (h ∘ ψ) U := hh.comp hψ hUV
  have h3 : iteratedFDeriv ℝ l f y = iteratedFDerivWithin ℝ l (fun z => Θ z ((h ∘ ψ) z)) U y := by
    rw [← iteratedFDerivWithin_of_isOpen l hU hyU]
    exact iteratedFDerivWithin_congr (fun z hz => hf z hz) hyU l
  rw [h3, Finset.sum_mul]
  refine (norm_iteratedFDerivWithin_clm_apply hΘ hcomp hUu hyU (natCast_le_infty _)).trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ l := by have := Finset.mem_range.1 hi; omega
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  have h4 : ‖iteratedFDerivWithin ℝ i Θ U y‖ ≤ A := by
    rw [iteratedFDerivWithin_of_isOpen i hU hyU]; exact h1 i hi'
  have h5 : ‖iteratedFDerivWithin ℝ (l - i) (h ∘ ψ) U y‖ ≤ (l - i)! * B * D ^ (l - i) := by
    refine norm_iteratedFDerivWithin_comp_le (N := ∞) hh hψ (natCast_le_infty _)
      hV.uniqueDiffOn hUu hUV hyU (fun m hm => ?_) fun m hm1 hm => ?_
    · rw [iteratedFDerivWithin_of_isOpen m hV (hUV hyU)]
      exact hB m (by omega)
    · rw [iteratedFDerivWithin_of_isOpen m hU hyU]
      exact (h2 m (by omega)).trans (le_self_pow₀ hD (by omega))
  calc (l.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i Θ U y‖ *
        ‖iteratedFDerivWithin ℝ (l - i) (h ∘ ψ) U y‖
      ≤ (l.choose i : ℝ) * A * ((l - i)! * B * D ^ (l - i)) := by gcongr
    _ = _ := by ring

/-- A smooth function on an open set times a cut-off function supported there is smooth. -/
theorem contDiff_cutoff {χ : X → ℝ} {h : X → F} {U : Set X} (hU : IsOpen U)
    (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ U) (hh : ContDiffOn ℝ ∞ h U) :
    ContDiff ℝ ∞ fun y => χ y • h y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hh.contDiffAt (hU.mem_nhds (hsupp hy)))
  · have h1 : (fun y => χ y • h y) =ᶠ[𝓝 y] fun _ => (0 : F) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-- The derivatives of `χ h` for a fixed cut-off function `χ` are bounded by the derivatives of `h`
on the support of `χ`, uniformly in `h`. -/
theorem exists_bound_cutoff {χ : X → ℝ} {U : Set X} (hU : IsOpen U)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ U) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : X → F) (B : ℝ), 0 ≤ B → ContDiffOn ℝ ∞ h U →
      (∀ i ≤ k, ∀ y ∈ tsupport χ, ‖iteratedFDeriv ℝ i h y‖ ≤ B) →
      ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i (fun y => χ y • h y) y‖ ≤ C * B := by
  have h1 : ∀ i, ∃ A, ∀ y, ‖iteratedFDeriv ℝ i χ y‖ ≤ A := fun i =>
    (hχ.continuous_iteratedFDeriv (natCast_le_infty _)).bounded_above_of_compact_support
      (hχc.iteratedFDeriv i)
  choose A hA using h1
  have hA0 : ∀ i, 0 ≤ A i := fun i => (norm_nonneg _).trans (hA i 0)
  let C : ℕ → ℝ := fun i => ∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) * A m
  have hC0 : ∀ i, 0 ≤ C i := fun i => Finset.sum_nonneg fun m _ => mul_nonneg (by simp) (hA0 m)
  refine ⟨∑ i ∈ Finset.range (k + 1), C i, Finset.sum_nonneg fun i _ => hC0 i, ?_⟩
  intro h B hB hh hbound i hi y
  have h2 : C i ≤ ∑ i ∈ Finset.range (k + 1), C i :=
    Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_range.2 (by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 hB)
  by_cases hy : y ∈ tsupport χ
  · have hyU := hsupp hy
    rw [← iteratedFDerivWithin_of_isOpen i hU hyU, Finset.sum_mul]
    refine (norm_iteratedFDerivWithin_smul_le hχ.contDiffOn hh hU.uniqueDiffOn hyU
      (natCast_le_infty _)).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [iteratedFDerivWithin_of_isOpen m hU hyU, iteratedFDerivWithin_of_isOpen (i - m) hU hyU]
    have h3 := hA m y
    have h4 := hbound (i - m) (by omega) y hy
    have h5 := hA0 m
    gcongr
  · have h1 : (fun y => χ y • h y) =ᶠ[𝓝 y] fun _ => (0 : F) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
    have h3 : iteratedFDeriv ℝ i (fun y => χ y • h y) y = 0 := by
      rw [(h1.iteratedFDeriv ℝ i).eq_of_nhds]
      simp [iteratedFDeriv_fun_zero]
    rw [h3, norm_zero]
    exact mul_nonneg (hC0 i) hB

/-- The derivatives of `a(t) H(y)` as a function of `(t, y)`. -/
theorem norm_iteratedFDeriv_smul_prod_le {a : ℝ → ℝ} {H : X → F} (ha : ContDiff ℝ ∞ a)
    (hH : ContDiff ℝ ∞ H) {k : ℕ} {A B : ℝ} (hA : ∀ i ≤ k, ∀ t, ‖iteratedFDeriv ℝ i a t‖ ≤ A)
    (hB : ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i H y‖ ≤ B) (z : ℝ × X) :
    ‖iteratedFDeriv ℝ k (fun z : ℝ × X => a z.1 • H z.2) z‖ ≤ 2 ^ k * (A * B) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _) 0)
  have h1 : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun z : ℝ × X => a z.1) z‖ ≤ A := by
    intro i hi
    have h2 := (ContinuousLinearMap.fst ℝ ℝ X).iteratedFDeriv_comp_right ha z (i := i)
      (natCast_le_infty _)
    change ‖iteratedFDeriv ℝ i (a ∘ (ContinuousLinearMap.fst ℝ ℝ X)) z‖ ≤ A
    rw [h2]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hA i hi _)
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_fst_le ℝ ℝ X
  have h3 : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun z : ℝ × X => H z.2) z‖ ≤ B := by
    intro i hi
    have h2 := (ContinuousLinearMap.snd ℝ ℝ X).iteratedFDeriv_comp_right hH z (i := i)
      (natCast_le_infty _)
    change ‖iteratedFDeriv ℝ i (H ∘ (ContinuousLinearMap.snd ℝ ℝ X)) z‖ ≤ B
    rw [h2]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hB i hi _)
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_snd_le ℝ ℝ X
  refine (norm_iteratedFDeriv_smul_le (N := ∞) (ha.comp contDiff_fst) (hH.comp contDiff_snd) z
    (natCast_le_infty _)).trans ?_
  have h4 : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun z : ℝ × X => a z.1) z‖ *
      ‖iteratedFDeriv ℝ (k - i) (fun z : ℝ × X => H z.2) z‖ ≤ (k.choose i : ℝ) * (A * B) := by
    intro i hi
    have hi' : i ≤ k := by have := Finset.mem_range.1 hi; omega
    have h5 := h1 i hi'
    have h6 := h3 (k - i) (by omega)
    rw [mul_assoc]
    gcongr
  refine (Finset.sum_le_sum h4).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  congr 1
  exact_mod_cast Nat.sum_range_choose k

/-- **Derivatives with a parameter.** If `f (t, y)` is smooth, then the derivatives in `y` depend
continuously on `t`, uniformly for `y` in a compact set. -/
theorem tendstoUniformlyOn_iteratedFDeriv {f : ℝ × X → F} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) (l : ℕ)
    (t₀ : ℝ) :
    TendstoUniformlyOn (fun (t : ℝ) (y : X) => iteratedFDeriv ℝ l (fun y => f (t, y)) y)
      (iteratedFDeriv ℝ l fun y => f (t₀, y)) (𝓝 t₀) K := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  let L : X →L[ℝ] ℝ × X := ContinuousLinearMap.inr ℝ ℝ X
  have h1 : ∀ (t : ℝ), ∀ y ∈ U, iteratedFDeriv ℝ l (fun y => f (t, y)) y =
      (iteratedFDeriv ℝ l f (t, y)).compContinuousLinearMap fun _ => L := by
    intro t y hy
    let g : ℝ × X → F := fun z => f ((t, 0) + z)
    have hg : ContDiffOn ℝ ∞ g (univ ×ˢ U) :=
      hf.comp (contDiffOn_const.add contDiffOn_id) fun z hz => by simpa using hz.2
    have h2 : L ⁻¹' ((univ : Set ℝ) ×ˢ U) = U := by ext z; simp [L]
    have h3 := L.iteratedFDerivWithin_comp_right hg hO.uniqueDiffOn
      (by rw [h2]; exact hU.uniqueDiffOn) (x := y) (by simpa [L] using hy) (i := l)
      (natCast_le_infty _)
    have h4 : (g ∘ L) = fun y => f (t, y) := by funext z; simp [g, L]
    have h5 : L y ∈ (univ : Set ℝ) ×ˢ U := by simpa [L] using hy
    rw [h2, h4, iteratedFDerivWithin_of_isOpen l hU hy, iteratedFDerivWithin_of_isOpen l hO h5]
      at h3
    rw [h3, iteratedFDeriv_comp_add_left]
    congr 2
    simp [L]
  have h2 : ContinuousOn (fun z : ℝ × X =>
      (iteratedFDeriv ℝ l f z).compContinuousLinearMap fun _ => L) (univ ×ˢ U) := by
    have h3 : ContinuousOn (iteratedFDeriv ℝ l f) (univ ×ˢ U) :=
      ContinuousOn.continuousOn_iteratedFDeriv hf hO (natCast_le_infty _)
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := F) fun _ : Fin l => L).continuous
      |>.comp_continuousOn h3
  have h3 : ContinuousOn (Function.uncurry fun (t : ℝ) (y : X) =>
      iteratedFDeriv ℝ l (fun y => f (t, y)) y) (univ ×ˢ K) :=
    (h2.mono (prod_mono le_rfl hKU)).congr fun z hz => h1 z.1 z.2 (hKU hz.2)
  intro u hu
  obtain ⟨v, hv, hv'⟩ := hK.mem_uniformity_of_prod h3 (mem_univ t₀)
    (tendsto_swap_uniformity hu)
  rw [nhdsWithin_univ] at hv
  filter_upwards [hv] with t ht y hy
  exact hv' t ht y hy

variable [FiniteDimensional ℝ X]

/-- Near a point of an open set there is a cut-off function supported in the set. -/
theorem exists_cutoff {U : Set X} (hU : IsOpen U) {y₀ : X} (hy : y₀ ∈ U) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ᶠ y in 𝓝 y₀, χ y = 1 := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU y₀ hy
  let f : ContDiffBump y₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, f.eventuallyEq_one⟩
  rw [f.tsupport_eq]
  exact (Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hrU

variable [CompleteSpace F]

/-- **Smooth series.** A series `∑ a_j(t) h_j(y)` whose derivatives have summable bounds on
compact sets is smooth in `(t, y)`. -/
theorem contDiffOn_tsum_smul {U : Set X} (hU : IsOpen U) {a : ℕ → ℝ → ℝ} {h : ℕ → X → F}
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hh : ∀ j, ContDiffOn ℝ ∞ (h j) U)
    (hb : ∀ K ⊆ U, IsCompact K → ∀ k : ℕ, ∃ A B : ℕ → ℝ, Summable (fun j => A j * B j) ∧
      ∀ j, 0 ≤ B j ∧ ∀ i ≤ k, (∀ t, ‖iteratedFDeriv ℝ i (a j) t‖ ≤ A j) ∧
        ∀ y ∈ K, ‖iteratedFDeriv ℝ i (h j) y‖ ≤ B j) :
    ContDiffOn ℝ ∞ (fun z : ℝ × X => ∑' j, a j z.1 • h j z.2) (univ ×ˢ U) := by
  rintro ⟨t₀, y₀⟩ ⟨-, hy⟩
  obtain ⟨χ, hχ, hχc, hsupp, hχ1⟩ := exists_cutoff hU hy
  let H : ℕ → X → F := fun j y => χ y • h j y
  have hH : ∀ j, ContDiff ℝ ∞ (H j) := fun j => contDiff_cutoff hU hχ hsupp (hh j)
  choose A B hsum hAB using hb (tsupport χ) hsupp hχc
  choose C hC hCb using exists_bound_cutoff (F := F) hU hχ hχc hsupp
  have hsm : ContDiff ℝ ∞ fun z : ℝ × X => ∑' j, a j z.1 • H j z.2 := by
    refine contDiff_tsum (v := fun k j => 2 ^ k * (C k * (A k j * B k j)))
      (fun j => ((ha j).comp contDiff_fst).smul ((hH j).comp contDiff_snd))
      (fun k _ => ((hsum k).mul_left _).mul_left _) fun k j z _ => ?_
    have h1 := norm_iteratedFDeriv_smul_prod_le (ha j) (hH j) (k := k) (A := A k j)
      (B := C k * B k j) (fun i hi => ((hAB k j).2 i hi).1)
      (hCb k (h j) (B k j) (hAB k j).1 (hh j) fun i hi => ((hAB k j).2 i hi).2) z
    refine h1.trans (le_of_eq ?_)
    ring
  refine ContDiffAt.contDiffWithinAt (hsm.contDiffAt.congr_of_eventuallyEq ?_)
  have h2 : ∀ᶠ z : ℝ × X in 𝓝 (t₀, y₀), χ z.2 = 1 := continuousAt_snd.eventually hχ1
  filter_upwards [h2] with z hz
  simp [H, hz]

/-- The derivatives of a series of functions with summable bounds on compact sets. -/
theorem norm_iteratedFDeriv_tsum_le {U : Set X} (hU : IsOpen U) {h : ℕ → X → F}
    (hh : ∀ j, ContDiffOn ℝ ∞ (h j) U)
    (hb : ∀ K ⊆ U, IsCompact K → ∀ k : ℕ, ∃ B : ℕ → ℝ, Summable B ∧
      ∀ j, 0 ≤ B j ∧ ∀ i ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ i (h j) y‖ ≤ B j)
    {y₀ : X} (hy : y₀ ∈ U) (l : ℕ) {B₀ : ℕ → ℝ} (hB₀ : Summable B₀)
    (hB : ∀ j, ‖iteratedFDeriv ℝ l (h j) y₀‖ ≤ B₀ j) :
    ‖iteratedFDeriv ℝ l (fun y => ∑' j, h j y) y₀‖ ≤ ∑' j, B₀ j := by
  obtain ⟨χ, hχ, hχc, hsupp, hχ1⟩ := exists_cutoff hU hy
  let H : ℕ → X → F := fun j y => χ y • h j y
  have hH : ∀ j, ContDiff ℝ ∞ (H j) := fun j => contDiff_cutoff hU hχ hsupp (hh j)
  choose B hsum hAB using hb (tsupport χ) hsupp hχc
  choose C hC hCb using exists_bound_cutoff (F := F) hU hχ hχc hsupp
  have h1 := iteratedFDeriv_tsum_apply (N := ⊤) (v := fun k j => C k * B k j) hH
    (fun k _ => (hsum k).mul_left _)
    (fun k j z _ => hCb k (h j) (B k j) (hAB k j).1 (hh j) (hAB k j).2 k le_rfl z)
    (k := l) le_top y₀
  have h2 : (fun y => ∑' j, h j y) =ᶠ[𝓝 y₀] fun y => ∑' j, H j y := by
    filter_upwards [hχ1] with z hz
    simp [H, hz]
  have h3 : ∀ j, iteratedFDeriv ℝ l (H j) y₀ = iteratedFDeriv ℝ l (h j) y₀ := by
    intro j
    refine Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ l)
    filter_upwards [hχ1] with z hz
    simp [H, hz]
  rw [(h2.iteratedFDeriv ℝ l).eq_of_nhds, h1]
  simp_rw [h3]
  exact tsum_of_norm_bounded hB₀.hasSum hB

end Estimates

end DistinctAreas
