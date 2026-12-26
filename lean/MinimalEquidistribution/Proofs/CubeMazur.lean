/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Analysis.Probe
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Finite-dimensional Mazur, Rademacher, and 1D Lipschitz FTC on boxes in `ℝ^R` and `Cube`

This self-contained analysis module powers the shy-complement proofs of Theorems 1.1 and 1.5 in
Section 5 of the paper:
* **`cubeMeasure_eq_zero_of_slices`:** via `splitCube R : Cube ≃ᵐ (Fin R → unitInterval) × Cube`,
  a measurable subset `S ⊆ Cube` has `cubeMeasure S = 0` as soon as for every fixed tail `y : Cube`
  the `R`-dimensional slice `{x ∈ [0,1]^R : (x, y) ∈ S}` has `volume`-measure zero in `Fin R → ℝ`.
* **`ae_mazur_grad_on_box`:** on a compact box `B = ∏_{i : Fin R} [a_i, b_i] ⊆ (Fin R → ℝ)` with
  `a_i < b_i`, if `h_p : (Fin R → ℝ) → ℝ` are uniformly bounded and uniformly `L`-Lipschitz on `B`
  and converge pointwise on `B` to `f`, then for every `j : ℕ` there exists a sequence of finite
  convex combinations `∑_{a} θ_{k,a} • ∇ h_{p_{k,a}}` (`p_{k,a} ≥ j`) converging pointwise to `∇ f`
  for `volume`-almost every `x ∈ B` (in every coordinate `i : Fin R`), and simultaneously `f` and
  every `h_p` are Fréchet differentiable at `x ∈ U = ∏ (a_i, b_i)`.
-/

@[expose] public section

open scoped Topology ENNReal NNReal InnerProductSpace
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

/-! ### Part 1: Splitting `Cube = ℕ → unitInterval` into `(Fin R → unitInterval) × Cube` -/

/-- Clamp a real number into `unitInterval = [0, 1]`. -/
def clampUnit (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

@[simp] theorem clampUnit_coe_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (clampUnit t : ℝ) = t := by
  simp [clampUnit, min_eq_right h1, max_eq_right h0]

theorem continuous_clampUnit : Continuous clampUnit :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

/-- Measurable equivalence splitting `Cube = ℕ → unitInterval` into the first `R` coordinates and
the tail `k ↦ w (k + R)`. -/
def splitCube (R : ℕ) : Cube ≃ᵐ (Fin R → unitInterval) × Cube where
  toFun w := (fun i : Fin R => w i.1, fun k => w (k + R))
  invFun p := fun k => if hk : k < R then p.1 ⟨k, hk⟩ else p.2 (k - R)
  left_inv w := by
    funext k; dsimp only; split_ifs with hk
    · rfl
    · congr 1; omega
  right_inv p := by
    ext k
    · simp [k.2]
    · have hnot : ¬ (k + R < R) := by omega
      simp [hnot]
  measurable_toFun :=
    Measurable.prodMk (Measurable.of_eval fun i : Fin R => measurable_pi_apply i.1)
      (Measurable.of_eval fun k : ℕ => measurable_pi_apply (k + R))
  measurable_invFun := by
    refine Measurable.of_eval fun k : ℕ => ?_
    change Measurable fun p : (Fin R → unitInterval) × Cube =>
      if h : k < R then p.1 ⟨k, h⟩ else p.2 (k - R)
    by_cases hk : k < R
    · simp only [hk, ↓reduceDIte]
      exact (measurable_pi_apply (⟨k, hk⟩ : Fin R)).comp measurable_fst
    · simp only [hk, ↓reduceDIte]
      exact (measurable_pi_apply (k - R)).comp measurable_snd

/-- `splitCube R` is measure-preserving from `cubeMeasure` to `(Measure.pi volume).prod cubeMeasure`. -/
theorem measurePreserving_splitCube (R : ℕ) :
    MeasurePreserving (splitCube R) cubeMeasure
      ((Measure.pi fun _ : Fin R => (volume : Measure unitInterval)).prod cubeMeasure) := by
  refine ⟨(splitCube R).measurable, ?_⟩
  have hback : ((Measure.pi fun _ : Fin R => (volume : Measure unitInterval)).prod cubeMeasure).map
      (splitCube R).symm = cubeMeasure := by
    refine Measure.eq_infinitePi (μ := fun _ : ℕ => (volume : Measure unitInterval)) fun s t ht => ?_
    let s₁ : Set (Fin R → unitInterval) := Set.pi (Finset.univ.filter fun i : Fin R => i.1 ∈ s)
      fun i => t i.1
    let s₂ : Set Cube := Set.pi (s.filter (fun k => ¬ k < R) |>.image (· - R)) fun k => t (k + R)
    have hpre : (splitCube R).symm ⁻¹' (Set.pi (s : Set ℕ) t) = s₁ ×ˢ s₂ := by
      ext ⟨x, y⟩
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, s₁, s₂, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, fun k ⟨m, ⟨hm, hnot⟩, hmk⟩ => ?_⟩
        · have h1 := h i.1 hi; simpa [splitCube, i.2] using h1
        · have h1 := h m hm
          have hmk' : k + R = m := by omega
          subst hmk'
          have hnot' : ¬ k + R < R := by omega
          simpa [splitCube, hnot'] using h1
      · rintro ⟨h1, h2⟩ k hk
        by_cases hlt : k < R
        · simpa [splitCube, hlt] using h1 ⟨k, hlt⟩ hk
        · have h3 := h2 (k - R) ⟨k, ⟨hk, hlt⟩, rfl⟩
          have hadd : k - R + R = k := by omega
          rw [hadd] at h3
          simpa [splitCube, hlt] using h3
    rw [Measure.map_apply (splitCube R).symm.measurable (MeasurableSet.pi s.countable_toSet fun k _ => ht k),
      hpre, Measure.prod_prod]
    have hvol1 : (Measure.pi fun _ : Fin R => (volume : Measure unitInterval)) s₁ =
        ∏ i ∈ Finset.univ.filter (fun i : Fin R => i.1 ∈ s), (volume : Measure unitInterval) (t i.1) := by
      have hs1_eq : s₁ = Set.pi univ (fun i : Fin R => if i.1 ∈ s then t i.1 else univ) := by
        ext x
        simp only [s₁, Set.mem_pi, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_univ, true_implies]
        constructor
        · intro h i; split_ifs with hi
          · exact h i hi
          · trivial
        · intro h i hi; have := h i; rwa [ite_eq_left hi] at this
      rw [hs1_eq, Measure.pi_pi,
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin R => i.1 ∈ s)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin R => i.1 ∈ s),
          (volume : Measure unitInterval) (if i.1 ∈ s then t i.1 else univ) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin R => i.1 ∈ s), (volume : Measure unitInterval) (t i.1) :=
        Finset.prod_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_filter.1 hi).2]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin R => ¬ i.1 ∈ s),
          (volume : Measure unitInterval) (if i.1 ∈ s then t i.1 else univ) = 1 :=
        Finset.prod_eq_one fun i hi => by
          rw [ite_eq_right (Finset.mem_filter.1 hi).2, measure_univ]
      rw [h1, h2, mul_one]
    have hvol2 : cubeMeasure s₂ =
        ∏ k ∈ (s.filter fun k => ¬ k < R).image (· - R), (volume : Measure unitInterval) (t (k + R)) := by
      unfold cubeMeasure
      rw [Measure.infinitePi_pi _ fun k _ => ht (k + R)]
    rw [hvol1, hvol2]
    have hprod1 : (∏ i ∈ Finset.univ.filter (fun i : Fin R => i.1 ∈ s),
        (volume : Measure unitInterval) (t i.1)) =
        ∏ k ∈ s.filter (· < R), (volume : Measure unitInterval) (t k) := by
      cases R with
      | zero => simp
      | succ R' =>
        refine Finset.prod_nbij' (fun i => i.1)
          (fun k => if hk : k < R' + 1 then ⟨k, hk⟩ else ⟨0, Nat.zero_lt_succ R'⟩) ?_ ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).2, i.2⟩
        · intro k hk
          rcases Finset.mem_filter.1 hk with ⟨hks, hlt⟩
          simp only [hlt, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; exact hks
        · intro i _; simp [i.2]
        · intro k hk; simp [(Finset.mem_filter.1 hk).2]
        · intro _ _; rfl
    have hprod2 : (∏ k ∈ (s.filter fun k => ¬ k < R).image (· - R),
        (volume : Measure unitInterval) (t (k + R))) =
        ∏ k ∈ s.filter (fun k => ¬ k < R), (volume : Measure unitInterval) (t k) := by
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hnot := (Finset.mem_filter.1 hk).2
        have hadd : k - R + R = k := by omega
        rw [hadd]
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.1 ha).2
        have hb' := (Finset.mem_filter.1 hb).2
        dsimp only at hab
        omega
    rw [hprod1, hprod2, Finset.prod_filter_mul_prod_filter_not]
  have hid : (splitCube R : Cube → _) ∘ (splitCube R).symm = id := by
    funext p; exact (splitCube R).apply_symm_apply p
  calc Measure.map (splitCube R) cubeMeasure
      = Measure.map (splitCube R)
          (((Measure.pi fun _ : Fin R => (volume : Measure unitInterval)).prod cubeMeasure).map
            (splitCube R).symm) := by rw [hback]
    _ = ((Measure.pi fun _ : Fin R => (volume : Measure unitInterval)).prod cubeMeasure).map
          ((splitCube R : Cube → _) ∘ (splitCube R).symm) :=
        Measure.map_map (splitCube R).measurable (splitCube R).symm.measurable
    _ = (Measure.pi fun _ : Fin R => (volume : Measure unitInterval)).prod cubeMeasure := by
        rw [hid, Measure.map_id]

/-- Pushforward of `volume.restrict ([0, 1]^R)` under coordinatewise `clampUnit` equals
`Measure.pi fun _ : Fin R => (volume : Measure unitInterval)`. -/
theorem map_clampUnit_pi (R : ℕ) :
    ((volume : Measure (Fin R → ℝ)).restrict (Set.pi univ fun _ : Fin R => Icc (0 : ℝ) 1)).map
      (fun x : Fin R → ℝ => fun i : Fin R => clampUnit (x i)) =
      Measure.pi fun _ : Fin R => (volume : Measure unitInterval) := by
  -- Use `Measure.pi_eq` on measurable rectangles `Set.pi univ s`.
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hmeas : Measurable (fun x : Fin R → ℝ => fun i : Fin R => clampUnit (x i)) :=
    Measurable.of_eval fun i : Fin R => continuous_clampUnit.measurable.comp (measurable_pi_apply i)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
    Measure.restrict_apply ((MeasurableSet.univ_pi hs).preimage hmeas)]
  have hEq : ((fun x : Fin R → ℝ => fun i : Fin R => clampUnit (x i)) ⁻¹' Set.pi univ s) ∩
      Set.pi univ (fun _ : Fin R => Icc (0 : ℝ) 1) =
      Set.pi univ (fun i : Fin R => (Subtype.val : unitInterval → ℝ) '' s i) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_image]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine ⟨clampUnit (x i), h1 i, clampUnit_coe_of_mem (h2 i).1 (h2 i).2⟩
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rcases h i with ⟨u, hu, hux⟩
        have hcu : clampUnit (x i) = u := by
          ext; rw [← hux]; exact clampUnit_coe_of_mem u.2.1 u.2.2
        rwa [hcu]
      · rcases h i with ⟨u, _, hux⟩
        rw [← hux]; exact u.2
  rw [hEq, MeasureTheory.volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [unitInterval.volume_def]
  have hemb : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [Measure.comap_apply Subtype.val Subtype.val_injective (fun t ht => hemb.measurableSet_image.2 ht)
    _ (hs i)]

/-- **Slicing criterion on `Cube`:** a measurable set `S ⊆ Cube` has `cubeMeasure S = 0` if for
every tail `y : Cube`, the `R`-dimensional slice in `[0, 1]^R ⊆ (Fin R → ℝ)` has `volume` zero. -/
theorem cubeMeasure_eq_zero_of_slices {R : ℕ} {S : Set Cube} (hS : MeasurableSet S)
    (hslice : ∀ y : Cube,
      volume {x : Fin R → ℝ | (∀ i : Fin R, x i ∈ Icc (0 : ℝ) 1) ∧
        (splitCube R).symm (fun i => clampUnit (x i), y) ∈ S} = 0) :
    cubeMeasure S = 0 := by
  let μ_fin : Measure (Fin R → unitInterval) :=
    Measure.pi fun _ : Fin R => (volume : Measure unitInterval)
  have hmp := measurePreserving_splitCube R
  have hpre_meas : MeasurableSet ((splitCube R).symm ⁻¹' S) := (splitCube R).symm.measurable hS
  have h1 : cubeMeasure S = (μ_fin.prod cubeMeasure) ((splitCube R).symm ⁻¹' S) := by
    rw [← hmp.map_eq, Measure.map_apply (splitCube R).measurable hpre_meas]
    congr 1; ext w; simp
  rw [h1, Measure.prod_apply_symm hpre_meas]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hpre_meas) |>.2 ?_
  refine Eventually.of_forall fun y => ?_
  change μ_fin ((fun x => (x, y)) ⁻¹' ((splitCube R).symm ⁻¹' S)) = 0
  rw [show μ_fin = Measure.pi fun _ : Fin R => (volume : Measure unitInterval) from rfl,
    ← map_clampUnit_pi R]
  have hmeas_c : Measurable (fun x : Fin R → ℝ => fun i : Fin R => clampUnit (x i)) :=
    Measurable.of_eval fun i : Fin R => continuous_clampUnit.measurable.comp (measurable_pi_apply i)
  have hsec_meas : MeasurableSet ((fun x => (x, y)) ⁻¹' ((splitCube R).symm ⁻¹' S)) :=
    hpre_meas.preimage (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hmeas_c hsec_meas, Measure.restrict_apply (hmeas_c hsec_meas)]
  have hEq : ((fun x : Fin R → ℝ => fun i : Fin R => clampUnit (x i)) ⁻¹'
      ((fun x => (x, y)) ⁻¹' ((splitCube R).symm ⁻¹' S))) ∩
      Set.pi univ (fun _ : Fin R => Icc (0 : ℝ) 1) =
      {x : Fin R → ℝ | (∀ i : Fin R, x i ∈ Icc (0 : ℝ) 1) ∧
        (splitCube R).symm (fun i => clampUnit (x i), y) ∈ S} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_ofPred_eq]
    exact and_comm
  rw [hEq]
  exact hslice y

/-! ### Part 2: 1D Lipschitz FTC, Dynkin `π`-`λ`, Weak Convergence, and Mazur on a box in `Fin R → ℝ` -/

/-- Coordinate partial derivative `∂_i g(x)` on `Fin R → ℝ`. -/
noncomputable def partialDeriv {R : ℕ} (i : Fin R) (g : (Fin R → ℝ) → ℝ) (x : Fin R → ℝ) : ℝ :=
  deriv (fun t : ℝ => g (Function.update x i t)) (x i)

theorem partialDeriv_eq_fderiv {R : ℕ} {i : Fin R} {g : (Fin R → ℝ) → ℝ} {x : Fin R → ℝ}
    (hd : DifferentiableAt ℝ g x) :
    partialDeriv i g x = fderiv ℝ g x (Pi.single i (1 : ℝ)) := by
  have hupd : HasDerivAt (fun t : ℝ => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst hji
      have hEq : (fun t : ℝ => Function.update x j t j) = fun t => t := by funext t; simp
      rw [hEq, Pi.single_eq_same]
      exact hasDerivAt_id' (x j)
    · have hEq : (fun t : ℝ => Function.update x i t j) = fun _ => x j := by
        funext t; exact Function.update_of_ne hji t x
      rw [hEq, Pi.single_eq_of_ne hji]
      exact hasDerivAt_const (x i) (x j)
  have hcomp : HasDerivAt (fun t : ℝ => g (Function.update x i t))
      (fderiv ℝ g x (Pi.single i (1 : ℝ))) (x i) := by
    have h0 : Function.update x i (x i) = x := Function.update_eq_self i x
    have hfd : HasFDerivAt g (fderiv ℝ g x) (Function.update x i (x i)) := by
      rw [h0]; exact hd.hasFDerivAt
    exact hfd.comp_hasDerivAt (x i) hupd
  exact hcomp.deriv

theorem abs_partialDeriv_le_of_lip {R : ℕ} {i : Fin R} {g : (Fin R → ℝ) → ℝ} {L : ℝ≥0}
    {B : Set (Fin R → ℝ)} (hLip : LipschitzOnWith L g B) {x : Fin R → ℝ} (hx : B ∈ 𝓝 x) :
    |partialDeriv i g x| ≤ L := by
  by_cases hd : DifferentiableAt ℝ (fun t : ℝ => g (Function.update x i t)) (x i)
  · have hupd_cont : Continuous (fun t : ℝ => Function.update x i t) :=
      continuous_pi fun j => by
        by_cases hji : j = i
        · subst hji
          have hEq : (fun t : ℝ => Function.update x j t j) = fun t => t := by funext t; simp
          rw [hEq]; exact continuous_id
        · have hEq : (fun t : ℝ => Function.update x i t j) = fun _ => x j := by
            funext t; exact Function.update_of_ne hji t x
          rw [hEq]; exact continuous_const
    have hnhds : ∀ᶠ t in 𝓝 (x i), Function.update x i t ∈ B := by
      have h0 : Function.update x i (x i) = x := Function.update_eq_self i x
      exact hupd_cont.continuousAt.eventually (by dsimp only; rw [h0]; exact hx)
    have hslope : Tendsto (fun t => ‖slope (fun s => g (Function.update x i s)) (x i) t‖)
        (𝓝[≠] (x i)) (𝓝 |partialDeriv i g x|) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).norm
      simpa [Real.norm_eq_abs, partialDeriv] using h1
    refine le_of_tendsto hslope ?_
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ht hne
    rw [slope_def_field, Real.norm_eq_abs, abs_div, Function.update_eq_self]
    have hdist : |g (Function.update x i t) - g x| ≤ L * |t - x i| := by
      have h1 := hLip.dist_le_mul (Function.update x i t) ht x (mem_of_mem_nhds hx)
      rw [Real.dist_eq] at h1
      have h2 : dist (Function.update x i t) x ≤ |t - x i| := by
        rw [dist_pi_le_iff (abs_nonneg _)]
        intro j
        by_cases hji : j = i
        · subst hji; simp [Real.dist_eq]
        · simp [Function.update_of_ne hji]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 L.2)
    have hne_pos : 0 < |t - x i| := abs_pos.2 (sub_ne_zero.2 hne)
    exact (div_le_iff₀ hne_pos).2 hdist
  · change |deriv (fun t : ℝ => g (Function.update x i t)) (x i)| ≤ L
    rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
    exact L.2

/-- Measurability of `x ↦ partialDeriv i g x` for a continuous function `g : (Fin R → ℝ) → ℝ`. -/
theorem measurable_partialDeriv {R : ℕ} (i : Fin R) {g : (Fin R → ℝ) → ℝ} (hg : Continuous g) :
    Measurable (partialDeriv i g) := by
  have hcont : Continuous (fun p : (Fin R → ℝ) × ℝ => g (Function.update p.1 i p.2)) :=
    hg.comp (continuous_pi fun j => by
      by_cases hji : j = i
      · subst hji
        have hEq : (fun p : (Fin R → ℝ) × ℝ => Function.update p.1 j p.2 j) = Prod.snd := by
          funext p; simp
        rw [hEq]; exact continuous_snd
      · have hEq : (fun p : (Fin R → ℝ) × ℝ => Function.update p.1 i p.2 j) = fun p => p.1 j := by
          funext p; exact Function.update_of_ne hji p.2 p.1
        rw [hEq]; exact (continuous_apply j).comp continuous_fst)
  have hparam : Measurable (fun p : (Fin R → ℝ) × ℝ =>
      deriv (fun t : ℝ => g (Function.update p.1 i t)) p.2) :=
    measurable_deriv_with_param (f := fun x t => g (Function.update x i t)) hcont
  exact hparam.comp (measurable_id.prodMk (measurable_pi_apply i))

/-- **1D Lipschitz FTC on a sub-box** `Q = ∏_k [c_k, d_k] ⊆ B = ∏_k [a_k, b_k]` in
`Fin (R' + 1) → ℝ`: for `g` `L`-Lipschitz on `B` and `i : Fin (R' + 1)`,
`∫ x in Q, partialDeriv i g x = ∫ y in Q', (g (i.insertNth (d i) y) - g (i.insertNth (c i) y))`. -/
theorem integral_partialDeriv_box {R' : ℕ} (i : Fin (R' + 1))
    {a b c d : Fin (R' + 1) → ℝ} (hcd : ∀ k, c k ≤ d k)
    (hsub : ∀ k, Icc (c k) (d k) ⊆ Icc (a k) (b k))
    {L : ℝ≥0} {g : (Fin (R' + 1) → ℝ) → ℝ}
    (hg_cont : Continuous g)
    (hLip : LipschitzOnWith L g (Set.pi univ fun k => Icc (a k) (b k))) :
    ∫ x in Set.pi univ (fun k => Icc (c k) (d k)), partialDeriv i g x =
      ∫ y in Set.pi univ (fun k : Fin R' => Icc (c (i.succAbove k)) (d (i.succAbove k))),
        (g (i.insertNth (d i) y) - g (i.insertNth (c i) y)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R' + 1) => ℝ) i
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (R' + 1) => ℝ) i
  let Q : Set (Fin (R' + 1) → ℝ) := Set.pi univ fun k => Icc (c k) (d k)
  let Q' : Set (Fin R' → ℝ) := Set.pi univ fun k => Icc (c (i.succAbove k)) (d (i.succAbove k))
  have hpre : e ⁻¹' (Icc (c i) (d i) ×ˢ Q') = Q := by
    ext x
    simp only [mem_preimage, mem_prod, Q, Q', Set.mem_pi, mem_univ, true_implies, e,
      MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨h1, h2⟩ k
      refine i.succAboveCases ?_ ?_ k
      · exact h1
      · intro j; exact h2 j
    · intro h
      exact ⟨h i, fun j => h (i.succAbove j)⟩
  have hQ_eq : ∫ x in Q, partialDeriv i g x =
      ∫ p in Icc (c i) (d i) ×ˢ Q', partialDeriv i g (e.symm p) := by
    have hmp' := hmp.symm
    have heq := hmp'.setIntegral_preimage_emb e.symm.measurableEmbedding (partialDeriv i g) Q
    have hpre' : e.symm ⁻¹' Q = Icc (c i) (d i) ×ˢ Q' := by
      ext p; rw [mem_preimage, ← hpre, mem_preimage, e.apply_symm_apply]
    rw [hpre'] at heq
    exact heq.symm
  rw [hQ_eq]
  -- Fubini on `Icc (c i) (d i) ×ˢ Q'`.
  have hmeas_pd : Measurable (fun p : ℝ × (Fin R' → ℝ) => partialDeriv i g (e.symm p)) :=
    (measurable_partialDeriv i hg_cont).comp e.symm.measurable
  have hQ'_meas : MeasurableSet Q' := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hfin_Icc : IsFiniteMeasure (volume.restrict (Icc (c i) (d i))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hfin_Q' : IsFiniteMeasure (volume.restrict Q') := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, MeasureTheory.volume_pi_pi]
    exact ENNReal.prod_lt_top fun k _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  -- Bound `|partialDeriv i g (e.symm p)| ≤ L` on `Ioo (c i) (d i) ×ˢ Q'` (which is a.e. equal to `Icc ×ˢ Q'`).
  have hae_bd : ∀ᵐ p ∂((volume.restrict (Icc (c i) (d i))).prod (volume.restrict Q')),
      ‖partialDeriv i g (e.symm p)‖ ≤ (L : ℝ) := by
    have hline : ∀ y ∈ Q', LipschitzOnWith L (fun t : ℝ => g (Fin.insertNth (α := fun _ => ℝ) i t y)) (Icc (c i) (d i)) := by
      intro y hy
      refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ => ?_
      have hm1 : Fin.insertNth (α := fun _ => ℝ) i t₁ y ∈ Set.pi univ fun k => Icc (a k) (b k) := fun k _ => by
        by_cases hki : k = i
        · subst hki; simpa using hsub k ht₁
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simpa using hsub (i.succAbove j) (hy j (mem_univ j))
      have hm2 : Fin.insertNth (α := fun _ => ℝ) i t₂ y ∈ Set.pi univ fun k => Icc (a k) (b k) := fun k _ => by
        by_cases hki : k = i
        · subst hki; simpa using hsub k ht₂
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simpa using hsub (i.succAbove j) (hy j (mem_univ j))
      have h1 := hLip.dist_le_mul _ hm1 _ hm2
      have hd : dist (Fin.insertNth (α := fun _ => ℝ) i t₁ y) (Fin.insertNth (α := fun _ => ℝ) i t₂ y) ≤ dist t₁ t₂ := by
        rw [dist_pi_le_iff dist_nonneg]
        intro k
        by_cases hki : k = i
        · subst hki; simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simp
      exact h1.trans (mul_le_mul_of_nonneg_left hd L.2)
    have hmeas_set : MeasurableSet (Ioo (c i) (d i) ×ˢ Q') := measurableSet_Ioo.prod hQ'_meas
    have hdiff_null : ((volume.restrict (Icc (c i) (d i))).prod (volume.restrict Q'))
        ((Ioo (c i) (d i) ×ˢ Q')ᶜ) = 0 := by
      rw [Measure.prod_restrict, Measure.restrict_apply hmeas_set.compl]
      have hsub_compl : (Ioo (c i) (d i) ×ˢ Q')ᶜ ∩ (Icc (c i) (d i) ×ˢ Q') ⊆
          ({c i, d i} : Set ℝ) ×ˢ Q' := by
        rintro ⟨t, y⟩ ⟨hnot, ht, hy⟩
        refine ⟨?_, hy⟩
        by_contra hne
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
        exact hnot ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩, hy⟩
      refine measure_mono_null hsub_compl ?_
      rw [Measure.prod_prod]
      have h0 : volume ({c i, d i} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      rw [h0, zero_mul]
    have hae_ioo : ∀ᵐ p ∂((volume.restrict (Icc (c i) (d i))).prod (volume.restrict Q')),
        p ∈ Ioo (c i) (d i) ×ˢ Q' := by
      rw [ae_iff]; exact hdiff_null
    filter_upwards [hae_ioo] with ⟨t, y⟩ ⟨ht, hy⟩
    rw [Real.norm_eq_abs]
    have heq_fn : (fun s : ℝ => g (Function.update (e.symm (t, y)) i s)) =
        fun s : ℝ => g (Fin.insertNth (α := fun _ => ℝ) i s y) := by
      funext s; congr 1
      change Function.update (Fin.insertNth (α := fun _ => ℝ) i t y) i s =
        Fin.insertNth (α := fun _ => ℝ) i s y
      ext k
      by_cases hki : k = i
      · subst hki; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simp
    have hpd_eq : partialDeriv i g (e.symm (t, y)) =
        deriv (fun s => g (Fin.insertNth (α := fun _ => ℝ) i s y)) t := by
      unfold partialDeriv
      rw [heq_fn]
      have hcoord : e.symm (t, y) i = t := by simp [e]
      rw [hcoord]
    rw [hpd_eq]
    by_cases hdt : DifferentiableAt ℝ (fun s => g (i.insertNth s y)) t
    · have hslope := (hasDerivAt_iff_tendsto_slope.1 hdt.hasDerivAt).norm
      refine le_of_tendsto hslope ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht), self_mem_nhdsWithin] with s hs hne
      rw [slope_def_field, Real.norm_eq_abs, abs_div]
      have h1 := (hline y hy).dist_le_mul s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)
      rw [Real.dist_eq, Real.dist_eq] at h1
      exact (div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hne))).2 h1
    · rw [deriv_zero_of_not_differentiableAt hdt, abs_zero]; exact L.2
  have hint : Integrable (fun p : ℝ × (Fin R' → ℝ) => partialDeriv i g (e.symm p))
      ((volume.restrict (Icc (c i) (d i))).prod (volume.restrict Q')) :=
    Integrable.of_bound hmeas_pd.aestronglyMeasurable L hae_bd
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint]
  refine setIntegral_congr_fun hQ'_meas fun y hy => ?_
  have heq_t : ∀ t : ℝ, partialDeriv i g (e.symm (t, y)) =
      deriv (fun s => g (Fin.insertNth (α := fun _ => ℝ) i s y)) t := by
    intro t
    unfold partialDeriv
    have hcoord : e.symm (t, y) i = t := by simp [e]
    rw [hcoord]
    congr 1; funext s; congr 1
    change Function.update (Fin.insertNth (α := fun _ => ℝ) i t y) i s =
      Fin.insertNth (α := fun _ => ℝ) i s y
    ext k
    by_cases hki : k = i
    · subst hki; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      simp
  simp_rw [heq_t]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hcd i)]
  have hlip_y : LipschitzOnWith L (fun s : ℝ => g (Fin.insertNth (α := fun _ => ℝ) i s y)) (uIcc (c i) (d i)) := by
    rw [uIcc_of_le (hcd i)]
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ => ?_
    have hm1 : Fin.insertNth (α := fun _ => ℝ) i t₁ y ∈ Set.pi univ fun k => Icc (a k) (b k) := fun k _ => by
      by_cases hki : k = i
      · subst hki; simpa using hsub k ht₁
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simpa using hsub (i.succAbove j) (hy j (mem_univ j))
    have hm2 : Fin.insertNth (α := fun _ => ℝ) i t₂ y ∈ Set.pi univ fun k => Icc (a k) (b k) := fun k _ => by
      by_cases hki : k = i
      · subst hki; simpa using hsub k ht₂
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        simpa using hsub (i.succAbove j) (hy j (mem_univ j))
    have h1 := hLip.dist_le_mul _ hm1 _ hm2
    have hd : dist (Fin.insertNth (α := fun _ => ℝ) i t₁ y) (Fin.insertNth (α := fun _ => ℝ) i t₂ y) ≤ dist t₁ t₂ := by
      rw [dist_pi_le_iff dist_nonneg]
      intro k
      by_cases hki : k = i
      · subst hki; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki; simp
    exact h1.trans (mul_le_mul_of_nonneg_left hd L.2)
  exact hlip_y.absolutelyContinuousOnInterval.integral_deriv_eq_sub

/-- **Weak convergence of partial derivatives on every measurable set `A ⊆ Fin R → ℝ`:**
if `h p` are continuous, uniformly bounded by `M`, uniformly `L`-Lipschitz on the box
`B = ∏ [a_k, b_k]`, and converge pointwise on `B` to continuous `f`, then for every `i : Fin R`
and every measurable set `A`, `∫ x in A ∩ B, ∂_i (h p) x → ∫ x in A ∩ B, ∂_i f x`. -/
theorem tendsto_setIntegral_partialDeriv {R : ℕ} (i : Fin R)
    {a b : Fin R → ℝ} (hab : ∀ k, a k < b k)
    {L : ℝ≥0} {M : ℝ} {h : ℕ → (Fin R → ℝ) → ℝ} {f : (Fin R → ℝ) → ℝ}
    (hh_cont : ∀ p, Continuous (h p)) (hf_cont : Continuous f)
    (hh_lip : ∀ p, LipschitzOnWith L (h p) (Set.pi univ fun k => Icc (a k) (b k)))
    (hf_lip : LipschitzOnWith L f (Set.pi univ fun k => Icc (a k) (b k)))
    (hh_bd : ∀ p, ∀ x ∈ Set.pi univ (fun k => Icc (a k) (b k)), |h p x| ≤ M)
    (hlim : ∀ x ∈ Set.pi univ (fun k => Icc (a k) (b k)), Tendsto (fun p => h p x) atTop (𝓝 (f x)))
    {A : Set (Fin R → ℝ)} (hA : MeasurableSet A) :
    Tendsto (fun p => ∫ x in A, partialDeriv i (h p) x ∂(volume.restrict (Set.pi univ fun k => Icc (a k) (b k))))
      atTop (𝓝 (∫ x in A, partialDeriv i f x ∂(volume.restrict (Set.pi univ fun k => Icc (a k) (b k))))) := by
  cases R with
  | zero => exact Fin.elim0 i
  | succ R' =>
    let B : Set (Fin (R' + 1) → ℝ) := Set.pi univ fun k => Icc (a k) (b k)
    let U : Set (Fin (R' + 1) → ℝ) := Set.pi univ fun k => Ioo (a k) (b k)
    let μB : Measure (Fin (R' + 1) → ℝ) := volume.restrict B
    have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hU_open : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    have hU_sub_B : U ⊆ B := fun x hx k _ => Ioo_subset_Icc_self (hx k (mem_univ k))
    have hfin_B : IsFiniteMeasure μB := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, MeasureTheory.volume_pi_pi]
      exact ENNReal.prod_lt_top fun k _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    -- `B \ U` has `volume` zero (finite union of coordinate boundary faces).
    have hBU_null : volume (B \ U) = 0 := by
      have hsub : B \ U ⊆ ⋃ k : Fin (R' + 1),
          ({x : Fin (R' + 1) → ℝ | x k = a k} ∪ {x : Fin (R' + 1) → ℝ | x k = b k}) := by
        intro x ⟨hxB, hxU⟩
        simp only [U, Set.mem_pi, mem_univ, true_implies, not_forall] at hxU
        obtain ⟨k, hk⟩ := hxU
        refine mem_iUnion.2 ⟨k, ?_⟩
        have hm := hxB k (mem_univ k)
        rcases lt_or_eq_of_le hm.1 with h1 | h1
        · rcases lt_or_eq_of_le hm.2 with h2 | h2
          · exact absurd ⟨h1, h2⟩ hk
          · exact Or.inr h2
        · exact Or.inl h1.symm
      refine measure_mono_null hsub (measure_iUnion_null fun k => measure_union_null ?_ ?_)
      · let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R' + 1) => ℝ) k
        have hmpk := volume_preserving_piFinSuccAbove (fun _ : Fin (R' + 1) => ℝ) k
        have hEq : {x : Fin (R' + 1) → ℝ | x k = a k} = ek ⁻¹' ({a k} ×ˢ univ) := by ext x; simp [ek]
        rw [hEq, hmpk.measure_preimage_emb ek.measurableEmbedding, Measure.volume_eq_prod,
          Measure.prod_prod]
        simp
      · let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R' + 1) => ℝ) k
        have hmpk := volume_preserving_piFinSuccAbove (fun _ : Fin (R' + 1) => ℝ) k
        have hEq : {x : Fin (R' + 1) → ℝ | x k = b k} = ek ⁻¹' ({b k} ×ˢ univ) := by ext x; simp [ek]
        rw [hEq, hmpk.measure_preimage_emb ek.measurableEmbedding, Measure.volume_eq_prod,
          Measure.prod_prod]
        simp
    have hae_U : ∀ᵐ x ∂μB, x ∈ U := by
      rw [ae_restrict_iff' hB_meas, ae_iff]
      have hEq : {x | ¬ (x ∈ B → x ∈ U)} = B \ U := by ext x; simp [not_imp]
      rw [hEq]; exact hBU_null
    have hae_bd_h : ∀ p, ∀ᵐ x ∂μB, ‖partialDeriv i (h p) x‖ ≤ (L : ℝ) := fun p => by
      filter_upwards [hae_U] with x hx
      rw [Real.norm_eq_abs]
      exact abs_partialDeriv_le_of_lip (hh_lip p) (Filter.mem_of_superset (hU_open.mem_nhds hx) hU_sub_B)
    have hae_bd_f : ∀ᵐ x ∂μB, ‖partialDeriv i f x‖ ≤ (L : ℝ) := by
      filter_upwards [hae_U] with x hx
      rw [Real.norm_eq_abs]
      exact abs_partialDeriv_le_of_lip hf_lip (Filter.mem_of_superset (hU_open.mem_nhds hx) hU_sub_B)
    have hint_h : ∀ p, Integrable (partialDeriv i (h p)) μB := fun p =>
      Integrable.of_bound (measurable_partialDeriv i (hh_cont p)).aestronglyMeasurable L (hae_bd_h p)
    have hint_f : Integrable (partialDeriv i f) μB :=
      Integrable.of_bound (measurable_partialDeriv i hf_cont).aestronglyMeasurable L hae_bd_f
    -- Base case: closed box `Q = ∏ [c k, d k]`.
    have hbox : ∀ c d : Fin (R' + 1) → ℝ,
        Tendsto (fun p => ∫ x in Set.pi univ (fun k => Icc (c k) (d k)), partialDeriv i (h p) x ∂μB)
          atTop (𝓝 (∫ x in Set.pi univ (fun k => Icc (c k) (d k)), partialDeriv i f x ∂μB)) := by
      intro c d
      let Q : Set (Fin (R' + 1) → ℝ) := Set.pi univ fun k => Icc (c k) (d k)
      have hQB : Q ∩ B = Set.pi univ (fun k => Icc (max (a k) (c k)) (min (b k) (d k))) := by
        ext x
        simp only [Q, B, mem_inter_iff, Set.mem_pi, mem_univ, true_implies, mem_Icc, max_le_iff,
          le_min_iff]
        exact ⟨fun ⟨h1, h2⟩ k => ⟨⟨(h2 k).1, (h1 k).1⟩, ⟨(h2 k).2, (h1 k).2⟩⟩,
          fun h => ⟨fun k => ⟨(h k).1.2, (h k).2.2⟩, fun k => ⟨(h k).1.1, (h k).2.1⟩⟩⟩
      have hres : ∀ g : (Fin (R' + 1) → ℝ) → ℝ, ∫ x in Q, g x ∂μB = ∫ x in Q ∩ B, g x := fun g => by
        rw [Measure.restrict_restrict (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
      change Tendsto (fun p => ∫ x in Q, partialDeriv i (h p) x ∂μB) atTop
        (𝓝 (∫ x in Q, partialDeriv i f x ∂μB))
      simp_rw [hres, hQB]
      by_cases hle : ∀ k, max (a k) (c k) ≤ min (b k) (d k)
      · have hsub : ∀ k, Icc (max (a k) (c k)) (min (b k) (d k)) ⊆ Icc (a k) (b k) :=
          fun k x hx => ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
        simp_rw [integral_partialDeriv_box i hle hsub (hh_cont _) (hh_lip _),
          integral_partialDeriv_box i hle hsub hf_cont hf_lip]
        let Q' : Set (Fin R' → ℝ) := Set.pi univ fun k : Fin R' =>
          Icc (max (a (i.succAbove k)) (c (i.succAbove k)))
            (min (b (i.succAbove k)) (d (i.succAbove k)))
        have hfin_Q' : IsFiniteMeasure (volume.restrict Q') := by
          refine ⟨?_⟩
          rw [Measure.restrict_apply_univ, MeasureTheory.volume_pi_pi]
          exact ENNReal.prod_lt_top fun k _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
        have hmem_end : ∀ y ∈ Q', ∀ t ∈ Icc (max (a i) (c i)) (min (b i) (d i)),
            Fin.insertNth (α := fun _ => ℝ) i t y ∈ B := fun y hy t ht k _ => by
          by_cases hki : k = i
          · subst hki; simpa using hsub k ht
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
            simpa using hsub (i.succAbove j) (hy j (mem_univ j))
        have hins_cont : ∀ t : ℝ, Continuous (fun y : Fin R' → ℝ => Fin.insertNth (α := fun _ => ℝ) i t y) := fun t =>
          continuous_pi fun k => by
            by_cases hki : k = i
            · subst hki
              have hEq : (fun y : Fin R' → ℝ => Fin.insertNth (α := fun _ => ℝ) k t y k) = fun _ => t := by
                funext y; simp
              rw [hEq]; exact continuous_const
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
              have hEq : (fun y : Fin R' → ℝ => Fin.insertNth (α := fun _ => ℝ) i t y (i.succAbove j)) =
                  fun y => y j := by funext y; simp
              rw [hEq]; exact continuous_apply j
        refine tendsto_integral_of_dominated_convergence (fun _ => 2 * max M 0)
          (fun p => (((hh_cont p).comp (hins_cont _)).sub ((hh_cont p).comp (hins_cont _))).aestronglyMeasurable)
          (integrable_const _) (fun p => ?_) ?_
        · rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
          refine Eventually.of_forall fun y hy => ?_
          rw [Real.norm_eq_abs]
          have h1 := hh_bd p _ (hmem_end y hy _ ⟨hle i, le_rfl⟩)
          have h2 := hh_bd p _ (hmem_end y hy _ ⟨le_rfl, hle i⟩)
          have h3 := (abs_sub _ _).trans (add_le_add h1 h2)
          linarith [le_max_left M 0]
        · rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
          refine Eventually.of_forall fun y hy => ?_
          exact (hlim _ (hmem_end y hy _ ⟨hle i, le_rfl⟩)).sub
            (hlim _ (hmem_end y hy _ ⟨le_rfl, hle i⟩))
      · push Not at hle
        obtain ⟨k₀, hk₀⟩ := hle
        have hemp : Set.pi univ (fun k => Icc (max (a k) (c k)) (min (b k) (d k))) = ∅ := by
          ext x; simp only [Set.mem_pi, mem_univ, true_implies, mem_Icc, mem_empty_iff_false, iff_false,
            not_forall]
          exact ⟨k₀, fun h => by linarith [h.1, h.2]⟩
        simp [hemp]
    -- Apply Dynkin's `π`-`λ` theorem (`MeasurableSpace.induction_on_inter`)!
    let C : Set (Set (Fin (R' + 1) → ℝ)) :=
      {S | ∃ c d : Fin (R' + 1) → ℝ, S = Set.pi univ fun k => Icc (c k) (d k)}
    have hC_pi : IsPiSystem C := by
      rintro S₁ ⟨c₁, d₁, rfl⟩ S₂ ⟨c₂, d₂, rfl⟩ _
      refine ⟨fun k => max (c₁ k) (c₂ k), fun k => min (d₁ k) (d₂ k), ?_⟩
      ext x
      simp only [mem_inter_iff, Set.mem_pi, mem_univ, true_implies, mem_Icc, max_le_iff, le_min_iff]
      exact ⟨fun ⟨h1, h2⟩ k => ⟨⟨(h1 k).1, (h2 k).1⟩, ⟨(h1 k).2, (h2 k).2⟩⟩,
        fun h => ⟨fun k => ⟨(h k).1.1, (h k).2.1⟩, fun k => ⟨(h k).1.2, (h k).2.2⟩⟩⟩
    have hC_gen : (inferInstance : MeasurableSpace (Fin (R' + 1) → ℝ)) =
        MeasurableSpace.generateFrom C := by
      let C0 : Set (Set ℝ) := {S : Set ℝ | ∃ (l u : ℝ), l ≤ u ∧ Icc l u = S}
      have hIcc : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom C0 := by
        rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Icc ℝ]
      have hspan : ∀ _ : Fin (R' + 1), IsCountablySpanning C0 := by
        intro _
        refine ⟨fun n => Icc (-(n : ℝ)) (n : ℝ), fun n => ⟨-(n : ℝ), n, by linarith, rfl⟩, ?_⟩
        ext x; simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_gt |x|
        exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
      have hpi_eq := generateFrom_pi_eq (α := fun _ : Fin (R' + 1) => ℝ) (C := fun _ => C0) hspan
      have hinst : (inferInstance : MeasurableSpace (Fin (R' + 1) → ℝ)) =
          @MeasurableSpace.pi (Fin (R' + 1)) (fun _ => ℝ) (fun _ => MeasurableSpace.generateFrom C0) := by
        change MeasurableSpace.pi = _; congr 1; funext _; exact hIcc
      rw [hinst, hpi_eq]
      refine le_antisymm ?_ ?_
      · refine MeasurableSpace.generateFrom_le fun S hS => ?_
        rcases hS with ⟨t, ht, rfl⟩
        choose c d _ hcd using ht
        refine MeasurableSpace.measurableSet_generateFrom ⟨fun k => c k (mem_univ k),
          fun k => d k (mem_univ k), ?_⟩
        ext x
        simp only [Set.mem_pi, mem_univ, true_implies]
        exact forall_congr' fun k => by rw [hcd k (mem_univ k)]
      · refine MeasurableSpace.generateFrom_le fun S hS => ?_
        rcases hS with ⟨c, d, rfl⟩
        by_cases hle : ∀ k, c k ≤ d k
        · exact MeasurableSpace.measurableSet_generateFrom
            ⟨fun k => Icc (c k) (d k), fun k _ => ⟨c k, d k, hle k, rfl⟩, rfl⟩
        · push Not at hle
          obtain ⟨k₀, hk₀⟩ := hle
          have hemp : Set.pi univ (fun k => Icc (c k) (d k)) = ∅ := by
            ext x; simp only [Set.mem_pi, mem_univ, true_implies, mem_Icc, mem_empty_iff_false,
              iff_false, not_forall]
            exact ⟨k₀, fun h => by linarith [h.1, h.2]⟩
          rw [hemp]
          exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
    refine MeasurableSpace.induction_on_inter hC_gen hC_pi ?_ ?_ ?_ ?_ A hA
    · have h0 : ∀ g : (Fin (R' + 1) → ℝ) → ℝ, ∫ x in (∅ : Set _), g x ∂μB = 0 := fun g => by
        rw [Measure.restrict_empty, integral_zero_measure]
      change Tendsto (fun p => ∫ x in (∅ : Set _), partialDeriv i (h p) x ∂μB) atTop
        (𝓝 (∫ x in (∅ : Set _), partialDeriv i f x ∂μB))
      simp_rw [h0]
      exact tendsto_const_nhds
    · rintro S ⟨c, d, rfl⟩; exact hbox c d
    · intro S hS hlimS
      have huniv : Tendsto (fun p => ∫ x in univ, partialDeriv i (h p) x ∂μB)
          atTop (𝓝 (∫ x in univ, partialDeriv i f x ∂μB)) := by
        have h1 := hbox a b
        have heq_u : ∀ g : (Fin (R' + 1) → ℝ) → ℝ, ∫ x in univ, g x ∂μB = ∫ x in B, g x ∂μB := by
          intro g; rw [Measure.restrict_univ, Measure.restrict_restrict hB_meas, inter_self]
        simpa only [heq_u] using h1
      have hcompl : ∀ g : (Fin (R' + 1) → ℝ) → ℝ, Integrable g μB →
          ∫ x in Sᶜ, g x ∂μB = (∫ x in univ, g x ∂μB) - ∫ x in S, g x ∂μB := by
        intro g hg
        rw [Measure.restrict_univ, eq_sub_iff_add_eq, add_comm, integral_add_compl hS hg]
      change Tendsto (fun p => ∫ x in Sᶜ, partialDeriv i (h p) x ∂μB) atTop
        (𝓝 (∫ x in Sᶜ, partialDeriv i f x ∂μB))
      simp_rw [hcompl _ (hint_h _), hcompl _ hint_f]
      exact huniv.sub hlimS
    · intro S hdisj hSm hlimS
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htail_lim : Tendsto (fun K : ℕ => μB.real (⋃ k ∈ Set.Ici K, S k)) atTop (𝓝 0) := by
        have hanti : Antitone (fun K : ℕ => ⋃ k ∈ Set.Ici K, S k) := fun K₁ K₂ h12 =>
          biUnion_subset_biUnion_left fun k hk => le_trans h12 hk
        have hemp : (⋂ K : ℕ, ⋃ k ∈ Set.Ici K, S k) = ∅ := by
          ext x
          simp only [mem_iInter, mem_iUnion, mem_Ici, mem_empty_iff_false, iff_false, not_forall]
          by_contra hall
          push Not at hall
          obtain ⟨k₀, _, hx₀⟩ := hall 0
          obtain ⟨k₁, hk₁, hx₁⟩ := hall (k₀ + 1)
          have hne : k₀ ≠ k₁ := by omega
          exact Set.disjoint_left.1 (hdisj hne) hx₀ hx₁
        have h1 := tendsto_measure_iInter_atTop (μ := μB) (fun K => (MeasurableSet.biUnion
          (to_countable _) fun k _ => hSm k).nullMeasurableSet) hanti ⟨0, measure_ne_top μB _⟩
        rw [hemp, measure_empty] at h1
        have h2 := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h1
        rw [ENNReal.toReal_zero] at h2
        exact h2.congr fun K => by rw [measureReal_def]; rfl
      have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 htail_lim) (ε / (3 * ((L : ℝ) + 1))) (by positivity)
      have hK_bd : μB.real (⋃ k ∈ Set.Ici K, S k) < ε / (3 * ((L : ℝ) + 1)) := by
        have h1 := hK K le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
        exact h1
      -- Finite prefix `⋃ k < K, S k`:
      have hpref_lim : Tendsto (fun p => ∑ k ∈ Finset.range K, ∫ x in S k, partialDeriv i (h p) x ∂μB)
          atTop (𝓝 (∑ k ∈ Finset.range K, ∫ x in S k, partialDeriv i f x ∂μB)) :=
        tendsto_finsetSum _ fun k _ => hlimS k
      obtain ⟨P, hP⟩ := (Metric.tendsto_atTop.1 hpref_lim) (ε / 3) (by positivity)
      refine ⟨P, fun p hp => ?_⟩
      have hsplit : ∀ g : (Fin (R' + 1) → ℝ) → ℝ, Integrable g μB →
          ∫ x in ⋃ k, S k, g x ∂μB =
            (∑ k ∈ Finset.range K, ∫ x in S k, g x ∂μB) +
            ∫ x in ⋃ k ∈ Set.Ici K, S k, g x ∂μB := by
        intro g hg
        have hunion : (⋃ k, S k) = (⋃ k ∈ Finset.range K, S k) ∪ (⋃ k ∈ Set.Ici K, S k) := by
          ext x; simp only [mem_iUnion, mem_union, Finset.mem_range, mem_Ici]
          constructor
          · rintro ⟨k, hk⟩
            by_cases hlt : k < K
            · exact Or.inl ⟨k, hlt, hk⟩
            · exact Or.inr ⟨k, not_lt.1 hlt, hk⟩
          · rintro (⟨k, _, hk⟩ | ⟨k, _, hk⟩) <;> exact ⟨k, hk⟩
        have hdisj_split : Disjoint (⋃ k ∈ Finset.range K, S k) (⋃ k ∈ Set.Ici K, S k) := by
          rw [Set.disjoint_left]
          intro x h1 h2
          simp only [mem_iUnion, Finset.mem_range, mem_Ici] at h1 h2
          rcases h1 with ⟨k₁, hk₁, hx₁⟩
          rcases h2 with ⟨k₂, hk₂, hx₂⟩
          exact Set.disjoint_left.1 (hdisj (by omega)) hx₁ hx₂
        rw [hunion, setIntegral_union hdisj_split (MeasurableSet.biUnion (to_countable _) fun k _ => hSm k)
          hg.integrableOn hg.integrableOn,
          integral_biUnion_finset (Finset.range K) (fun k _ => hSm k)
            (fun k₁ _ k₂ _ hne => hdisj hne) (fun k _ => hg.integrableOn)]
      have htail_bd : ∀ g : (Fin (R' + 1) → ℝ) → ℝ, (∀ᵐ x ∂μB, ‖g x‖ ≤ (L : ℝ)) →
          |∫ x in ⋃ k ∈ Set.Ici K, S k, g x ∂μB| < ε / 3 := by
        intro g hg_bd
        have h1 : |∫ x in ⋃ k ∈ Set.Ici K, S k, g x ∂μB| ≤
            (L : ℝ) * μB.real (⋃ k ∈ Set.Ici K, S k) := by
          have := norm_setIntegral_le_of_norm_le_const_ae (μ := μB)
            (s := ⋃ k ∈ Set.Ici K, S k) (C := (L : ℝ)) (measure_ne_top μB _).lt_top
            (ae_restrict_of_ae hg_bd)
          simpa [Real.norm_eq_abs, mul_comm] using this
        have h2 : (L : ℝ) * μB.real (⋃ k ∈ Set.Ici K, S k) ≤
            ((L : ℝ) + 1) * μB.real (⋃ k ∈ Set.Ici K, S k) :=
          mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
        have h3 : ((L : ℝ) + 1) * μB.real (⋃ k ∈ Set.Ici K, S k) <
            ((L : ℝ) + 1) * (ε / (3 * ((L : ℝ) + 1))) :=
          mul_lt_mul_of_pos_left hK_bd hL1
        have h4 : ((L : ℝ) + 1) * (ε / (3 * ((L : ℝ) + 1))) = ε / 3 := by field_simp
        linarith
      rw [hsplit _ (hint_h p), hsplit _ hint_f, Real.dist_eq]
      have hmid := hP p hp
      rw [Real.dist_eq] at hmid
      have ht1 := htail_bd _ (hae_bd_h p)
      have ht2 := htail_bd _ hae_bd_f
      have htri : |((∑ k ∈ Finset.range K, ∫ x in S k, partialDeriv i (h p) x ∂μB) +
            ∫ x in ⋃ k ∈ Set.Ici K, S k, partialDeriv i (h p) x ∂μB) -
          ((∑ k ∈ Finset.range K, ∫ x in S k, partialDeriv i f x ∂μB) +
            ∫ x in ⋃ k ∈ Set.Ici K, S k, partialDeriv i f x ∂μB)| ≤
          |(∑ k ∈ Finset.range K, ∫ x in S k, partialDeriv i (h p) x ∂μB) -
            (∑ k ∈ Finset.range K, ∫ x in S k, partialDeriv i f x ∂μB)| +
          |∫ x in ⋃ k ∈ Set.Ici K, S k, partialDeriv i (h p) x ∂μB| +
          |∫ x in ⋃ k ∈ Set.Ici K, S k, partialDeriv i f x ∂μB| := by
        have hsub_eq : ((∑ k ∈ Finset.range K, ∫ x in S k, partialDeriv i (h p) x ∂μB) +
              ∫ x in ⋃ k ∈ Set.Ici K, S k, partialDeriv i (h p) x ∂μB) -
            ((∑ k ∈ Finset.range K, ∫ x in S k, partialDeriv i f x ∂μB) +
              ∫ x in ⋃ k ∈ Set.Ici K, S k, partialDeriv i f x ∂μB) =
            ((∑ k ∈ Finset.range K, ∫ x in S k, partialDeriv i (h p) x ∂μB) -
              (∑ k ∈ Finset.range K, ∫ x in S k, partialDeriv i f x ∂μB)) +
            ((∫ x in ⋃ k ∈ Set.Ici K, S k, partialDeriv i (h p) x ∂μB) -
              (∫ x in ⋃ k ∈ Set.Ici K, S k, partialDeriv i f x ∂μB)) := by ring
        rw [hsub_eq]
        linarith [abs_add_le
          ((∑ k ∈ Finset.range K, ∫ x in S k, partialDeriv i (h p) x ∂μB) -
            (∑ k ∈ Finset.range K, ∫ x in S k, partialDeriv i f x ∂μB))
          ((∫ x in ⋃ k ∈ Set.Ici K, S k, partialDeriv i (h p) x ∂μB) -
            (∫ x in ⋃ k ∈ Set.Ici K, S k, partialDeriv i f x ∂μB)),
          abs_sub (∫ x in ⋃ k ∈ Set.Ici K, S k, partialDeriv i (h p) x ∂μB)
            (∫ x in ⋃ k ∈ Set.Ici K, S k, partialDeriv i f x ∂μB)]
      linarith

/-- **Mazur + Rademacher on a compact box `B = ∏_{k : Fin R} [a k, b k]`:**
Given continuous functions `h p, f : (Fin R → ℝ) → ℝ` that are uniformly bounded by `M` and
uniformly `L`-Lipschitz on `B`, with `h p x → f x` for all `x ∈ B`, for every `j : ℕ` there exists
a sequence of finite convex combinations `(N_k, p_k, θ_k)` with `p_k a ≥ j` such that for
`volume`-almost every `x ∈ B`:
1. `x ∈ ∏ (a k, b k)`;
2. `f` and every `h p` are Fréchet differentiable at `x`;
3. for every `i : Fin R`, `∑ a, θ_k a * fderiv ℝ (h (p_k a)) x (Pi.single i 1) → fderiv ℝ f x (Pi.single i 1)`. -/
theorem ae_mazur_grad_on_box {R : ℕ} {a b : Fin R → ℝ} (hab : ∀ k, a k < b k)
    {L : ℝ≥0} {M : ℝ} {h : ℕ → (Fin R → ℝ) → ℝ} {f : (Fin R → ℝ) → ℝ}
    (hh_cont : ∀ p, Continuous (h p)) (hf_cont : Continuous f)
    (hh_lip : ∀ p, LipschitzOnWith L (h p) (Set.pi univ fun k => Icc (a k) (b k)))
    (hf_lip : LipschitzOnWith L f (Set.pi univ fun k => Icc (a k) (b k)))
    (hh_bd : ∀ p, ∀ x ∈ Set.pi univ (fun k => Icc (a k) (b k)), |h p x| ≤ M)
    (hlim : ∀ x ∈ Set.pi univ (fun k => Icc (a k) (b k)), Tendsto (fun p => h p x) atTop (𝓝 (f x)))
    (j : ℕ) :
    ∃ (N : ℕ → ℕ) (p_idx : ∀ k, Fin (N k) → ℕ) (θ : ∀ k, Fin (N k) → ℝ),
      (∀ k, 1 ≤ N k) ∧ (∀ k a, j ≤ p_idx k a) ∧
      (∀ k a, 0 ≤ θ k a) ∧ (∀ k, ∑ a : Fin (N k), θ k a = 1) ∧
      ∀ᵐ x ∂(volume.restrict (Set.pi univ fun k => Icc (a k) (b k))),
        (∀ k : Fin R, x k ∈ Ioo (a k) (b k)) ∧
        DifferentiableAt ℝ f x ∧ (∀ p, DifferentiableAt ℝ (h p) x) ∧
        ∀ i : Fin R,
          Tendsto (fun k => ∑ c : Fin (N k), θ k c * fderiv ℝ (h (p_idx k c)) x (Pi.single i 1))
            atTop (𝓝 (fderiv ℝ f x (Pi.single i 1))) := by
  classical
  let B : Set (Fin R → ℝ) := Set.pi univ fun k => Icc (a k) (b k)
  let U : Set (Fin R → ℝ) := Set.pi univ fun k => Ioo (a k) (b k)
  let μB : Measure (Fin R → ℝ) := volume.restrict B
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hU_open : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hU_sub_B : U ⊆ B := fun x hx k _ => Ioo_subset_Icc_self (hx k (mem_univ k))
  have hfin_B : IsFiniteMeasure μB := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, MeasureTheory.volume_pi_pi]
    exact ENNReal.prod_lt_top fun k _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  -- Step 1: `x ∈ U` a.e. on `B`, and Rademacher gives Fréchet differentiability of `f` and all `h p` a.e. on `B`.
  have hae_U : ∀ᵐ x ∂μB, x ∈ U := by
    cases R with
    | zero =>
      exact Eventually.of_forall fun x k => Fin.elim0 k
    | succ R' =>
      rw [ae_restrict_iff' hB_meas, ae_iff]
      have hEq : {x : Fin (R' + 1) → ℝ | ¬ (x ∈ B → x ∈ U)} = B \ U := by ext x; simp [not_imp]
      rw [hEq]
      have hsub : B \ U ⊆ ⋃ k : Fin (R' + 1),
          ({x : Fin (R' + 1) → ℝ | x k = a k} ∪ {x : Fin (R' + 1) → ℝ | x k = b k}) := by
        intro x ⟨hxB, hxU⟩
        simp only [U, Set.mem_pi, mem_univ, true_implies, not_forall] at hxU
        obtain ⟨k, hk⟩ := hxU
        refine mem_iUnion.2 ⟨k, ?_⟩
        have hm := hxB k (mem_univ k)
        rcases lt_or_eq_of_le hm.1 with h1 | h1
        · rcases lt_or_eq_of_le hm.2 with h2 | h2
          · exact absurd ⟨h1, h2⟩ hk
          · exact Or.inr h2
        · exact Or.inl h1.symm
      refine measure_mono_null hsub (measure_iUnion_null fun k => measure_union_null ?_ ?_)
      · let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R' + 1) => ℝ) k
        have hmpk := volume_preserving_piFinSuccAbove (fun _ : Fin (R' + 1) => ℝ) k
        have hEq' : {x : Fin (R' + 1) → ℝ | x k = a k} = ek ⁻¹' ({a k} ×ˢ univ) := by ext x; simp [ek]
        rw [hEq', hmpk.measure_preimage_emb ek.measurableEmbedding, Measure.volume_eq_prod,
          Measure.prod_prod]; simp
      · let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R' + 1) => ℝ) k
        have hmpk := volume_preserving_piFinSuccAbove (fun _ : Fin (R' + 1) => ℝ) k
        have hEq' : {x : Fin (R' + 1) → ℝ | x k = b k} = ek ⁻¹' ({b k} ×ˢ univ) := by ext x; simp [ek]
        rw [hEq', hmpk.measure_preimage_emb ek.measurableEmbedding, Measure.volume_eq_prod,
          Measure.prod_prod]; simp
  have hae_diff_f : ∀ᵐ x ∂μB, DifferentiableAt ℝ f x := by
    have hrad := hf_lip.ae_differentiableWithinAt hB_meas (μ := volume)
    filter_upwards [hae_U, hrad] with x hxU hdw
    exact hdw.differentiableAt (Filter.mem_of_superset (hU_open.mem_nhds hxU) hU_sub_B)
  have hae_diff_h : ∀ᵐ x ∂μB, ∀ p, DifferentiableAt ℝ (h p) x := by
    rw [ae_all_iff]
    intro p
    have hrad := (hh_lip p).ae_differentiableWithinAt hB_meas (μ := volume)
    filter_upwards [hae_U, hrad] with x hxU hdw
    exact hdw.differentiableAt (Filter.mem_of_superset (hU_open.mem_nhds hxU) hU_sub_B)
  -- Step 2: Embed `∂_i (h p)` and `∂_i f` into the Hilbert space `H := PiLp 2 (Fin R → Lp ℝ 2 μB)`.
  have hmem_h : ∀ p (i : Fin R), MemLp (partialDeriv i (h p)) 2 μB := fun p i =>
    MemLp.of_bound (measurable_partialDeriv i (hh_cont p)).aestronglyMeasurable L (by
      filter_upwards [hae_U] with x hx
      rw [Real.norm_eq_abs]
      exact abs_partialDeriv_le_of_lip (hh_lip p) (Filter.mem_of_superset (hU_open.mem_nhds hx) hU_sub_B))
  have hmem_f : ∀ (i : Fin R), MemLp (partialDeriv i f) 2 μB := fun i =>
    MemLp.of_bound (measurable_partialDeriv i hf_cont).aestronglyMeasurable L (by
      filter_upwards [hae_U] with x hx
      rw [Real.norm_eq_abs]
      exact abs_partialDeriv_le_of_lip hf_lip (Filter.mem_of_superset (hU_open.mem_nhds hx) hU_sub_B))
  let H := PiLp 2 fun _ : Fin R => Lp ℝ 2 μB
  let u_seq : ℕ → H := fun p => WithLp.toLp 2 fun i : Fin R => (hmem_h p i).toLp (partialDeriv i (h p))
  let u_lim : H := WithLp.toLp 2 fun i : Fin R => (hmem_f i).toLp (partialDeriv i f)
  -- Step 3: Weak convergence `⟪ψ, u_seq p⟫ → ⟪ψ, u_lim⟫` for every `ψ : H`.
  have hweak_coord : ∀ (i : Fin R) (ψ : Lp ℝ 2 μB),
      Tendsto (fun p => inner ℝ ψ ((hmem_h p i).toLp (partialDeriv i (h p))))
        atTop (𝓝 (inner ℝ ψ ((hmem_f i).toLp (partialDeriv i f)))) := by
    intro i ψ
    -- Uniform `L^2` bound on `(hmem_h p i).toLp`.
    have hnorm_bd : ∀ p, ‖(hmem_h p i).toLp (partialDeriv i (h p))‖ ≤
        (L : ℝ) * √(μB.real univ) := by
      intro p
      have hsq : ‖(hmem_h p i).toLp (partialDeriv i (h p))‖ ^ 2 ≤ ((L : ℝ) * √(μB.real univ)) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, Real.sq_sqrt measureReal_nonneg]
        have h1 : ∫ x, inner ℝ ((hmem_h p i).toLp (partialDeriv i (h p)) x)
            ((hmem_h p i).toLp (partialDeriv i (h p)) x) ∂μB ≤ ∫ _x, (L : ℝ) ^ 2 ∂μB := by
          refine integral_mono_ae (L2.integrable_inner _ _) (integrable_const _) ?_
          filter_upwards [(hmem_h p i).coeFn_toLp, hae_U] with x hx1 hx2
          rw [hx1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
          have hbd := abs_partialDeriv_le_of_lip (i := i) (hh_lip p)
            (Filter.mem_of_superset (hU_open.mem_nhds hx2) hU_sub_B)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
        refine h1.trans_eq ?_
        rw [integral_const, smul_eq_mul, mul_comm]
      exact le_of_sq_le_sq hsq (by positivity)
    let C_L2 : ℝ := max ((L : ℝ) * √(μB.real univ))
      ‖(hmem_f i).toLp (partialDeriv i f)‖ + 1
    have hC_pos : 0 < C_L2 := by
      have : 0 ≤ ‖(hmem_f i).toLp (partialDeriv i f)‖ := norm_nonneg _
      linarith [le_max_right ((L : ℝ) * √(μB.real univ))
        ‖(hmem_f i).toLp (partialDeriv i f)‖]
    -- Show the set of `g : Lp ℝ 2 μB` with `⟪g, u_p i⟫ → ⟪g, u i⟫` is closed and contains `Lp.simpleFunc`!
    let Good : Set (Lp ℝ 2 μB) := {g | Tendsto (fun p => inner ℝ g ((hmem_h p i).toLp (partialDeriv i (h p))))
      atTop (𝓝 (inner ℝ g ((hmem_f i).toLp (partialDeriv i f))))}
    have hGood_closed : IsClosed Good := by
      rw [← closure_subset_iff_isClosed]
      intro g hg
      change Tendsto (fun p => inner ℝ g ((hmem_h p i).toLp (partialDeriv i (h p))))
        atTop (𝓝 (inner ℝ g ((hmem_f i).toLp (partialDeriv i f))))
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨g₀, hg₀_mem, hg₀_dist⟩ := Metric.mem_closure_iff.1 hg (ε / (3 * C_L2)) (by positivity)
      obtain ⟨P, hP⟩ := (Metric.tendsto_atTop.1 hg₀_mem) (ε / 3) (by positivity)
      refine ⟨P, fun p hp => ?_⟩
      have h1 : |inner ℝ g ((hmem_h p i).toLp (partialDeriv i (h p))) -
          inner ℝ g₀ ((hmem_h p i).toLp (partialDeriv i (h p)))| ≤
          ‖g - g₀‖ * C_L2 := by
        rw [← inner_sub_left]
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        linarith [hnorm_bd p, le_max_left ((L : ℝ) * √(μB.real univ))
          ‖(hmem_f i).toLp (partialDeriv i f)‖]
      have h2 : |inner ℝ g ((hmem_f i).toLp (partialDeriv i f)) -
          inner ℝ g₀ ((hmem_f i).toLp (partialDeriv i f))| ≤
          ‖g - g₀‖ * C_L2 := by
        rw [← inner_sub_left]
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        linarith [le_max_right ((L : ℝ) * √(μB.real univ))
          ‖(hmem_f i).toLp (partialDeriv i f)‖]
      have hd : ‖g - g₀‖ * C_L2 < ε / 3 := by
        rw [dist_eq_norm] at hg₀_dist
        have := mul_lt_mul_of_pos_right hg₀_dist hC_pos
        have hEq : ε / (3 * C_L2) * C_L2 = ε / 3 := by field_simp
        linarith
      have hmid := hP p hp
      rw [Real.dist_eq] at hmid ⊢
      have htri : |inner ℝ g ((hmem_h p i).toLp (partialDeriv i (h p))) -
            inner ℝ g ((hmem_f i).toLp (partialDeriv i f))| ≤
          |inner ℝ g ((hmem_h p i).toLp (partialDeriv i (h p))) -
            inner ℝ g₀ ((hmem_h p i).toLp (partialDeriv i (h p)))| +
          |inner ℝ g₀ ((hmem_h p i).toLp (partialDeriv i (h p))) -
            inner ℝ g₀ ((hmem_f i).toLp (partialDeriv i f))| +
          |inner ℝ g ((hmem_f i).toLp (partialDeriv i f)) -
            inner ℝ g₀ ((hmem_f i).toLp (partialDeriv i f))| := by
        have h1' := abs_sub_le (inner ℝ g ((hmem_h p i).toLp (partialDeriv i (h p))))
          (inner ℝ g₀ ((hmem_h p i).toLp (partialDeriv i (h p))))
          (inner ℝ g ((hmem_f i).toLp (partialDeriv i f)))
        have h2' := abs_sub_le (inner ℝ g₀ ((hmem_h p i).toLp (partialDeriv i (h p))))
          (inner ℝ g₀ ((hmem_f i).toLp (partialDeriv i f)))
          (inner ℝ g ((hmem_f i).toLp (partialDeriv i f)))
        rw [abs_sub_comm (inner ℝ g₀ ((hmem_f i).toLp (partialDeriv i f)))] at h2'
        linarith
      linarith
    have hGood_sf : ∀ s : Lp.simpleFunc ℝ 2 μB, (s : Lp ℝ 2 μB) ∈ Good := by
      intro s
      refine Lp.simpleFunc.induction (E := ℝ) (p := 2) (μ := μB)
        (P := fun s : Lp.simpleFunc ℝ 2 μB => (s : Lp ℝ 2 μB) ∈ Good)
        (by norm_num) (by norm_num) ?_ ?_ s
      · intro c A hA hA_fin
        change Tendsto (fun p => inner ℝ (indicatorConstLp 2 hA hA_fin.ne c)
            ((hmem_h p i).toLp (partialDeriv i (h p))))
          atTop (𝓝 (inner ℝ (indicatorConstLp 2 hA hA_fin.ne c)
            ((hmem_f i).toLp (partialDeriv i f))))
        have hinner_eq : ∀ (g : (Fin R → ℝ) → ℝ) (hg : MemLp g 2 μB),
            inner ℝ (indicatorConstLp 2 hA hA_fin.ne c) (hg.toLp g) = c * ∫ x in A, g x ∂μB := by
          intro g hg
          rw [L2.inner_def]
          have hae : ∀ᵐ x ∂μB,
              inner ℝ (indicatorConstLp 2 hA hA_fin.ne c x) (hg.toLp g x) =
                A.indicator (fun x => c * g x) x := by
            filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hA_fin.ne) (c := c),
              hg.coeFn_toLp] with x h1 h2
            rw [h1, h2]
            by_cases hxA : x ∈ A
            · simp [hxA, mul_comm]
            · simp [hxA]
          rw [integral_congr_ae hae, integral_indicator hA, integral_const_mul]
        simp_rw [hinner_eq _ (hmem_h _ i), hinner_eq _ (hmem_f i)]
        exact (tendsto_setIntegral_partialDeriv i hab hh_cont hf_cont hh_lip hf_lip hh_bd hlim hA).const_mul c
      · intro f₁ f₂ hf₁m hf₂m _ hf₁ hf₂
        change Tendsto (fun p => inner ℝ ((hf₁m.toLp f₁ : Lp ℝ 2 μB) + (hf₂m.toLp f₂ : Lp ℝ 2 μB))
            ((hmem_h p i).toLp (partialDeriv i (h p))))
          atTop (𝓝 (inner ℝ ((hf₁m.toLp f₁ : Lp ℝ 2 μB) + (hf₂m.toLp f₂ : Lp ℝ 2 μB))
            ((hmem_f i).toLp (partialDeriv i f))))
        simp_rw [inner_add_left]
        exact hf₁.add hf₂
    have hdense : Dense (Lp.simpleFunc ℝ 2 μB : Set (Lp ℝ 2 μB)) :=
      Lp.simpleFunc.dense (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    have hsub : (Lp.simpleFunc ℝ 2 μB : Set (Lp ℝ 2 μB)) ⊆ Good :=
      fun g hg => hGood_sf ⟨g, hg⟩
    have hcl : closure (Lp.simpleFunc ℝ 2 μB : Set (Lp ℝ 2 μB)) ⊆ Good :=
      closure_minimal hsub hGood_closed
    rw [hdense.closure_eq] at hcl
    exact hcl (mem_univ ψ)
  -- Step 4: Mazur's lemma via Hahn--Banach + `InnerProductSpace.toDual ℝ H`:
  -- `u_lim ∈ closure (convexHull ℝ {u_seq p | j ≤ p})`.
  have hmazur : u_lim ∈ closure (convexHull ℝ {u_seq p | p ≥ j}) := by
    by_contra hnot
    have hconv : Convex ℝ (closure (convexHull ℝ {u_seq p | p ≥ j})) :=
      (convex_convexHull ℝ _).closure
    obtain ⟨φ, c, hφu, hφK⟩ := geometric_hahn_banach_point_closed hconv isClosed_closure hnot
    let ψ : H := (InnerProductSpace.toDual ℝ H).symm φ
    have hφ_eq : ∀ v : H, φ v = ∑ i : Fin R, inner ℝ (ψ.ofLp i) (v.ofLp i) := by
      intro v
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := φ) (x := v),
        PiLp.inner_apply]
    have hlim_φ : Tendsto (fun p => φ (u_seq p)) atTop (𝓝 (φ u_lim)) := by
      simp_rw [hφ_eq]
      exact tendsto_finsetSum _ fun i _ => hweak_coord i (ψ.ofLp i)
    have hge : c ≤ φ u_lim := ge_of_tendsto hlim_φ (eventually_atTop.2 ⟨j, fun p hp =>
      le_of_lt (hφK (u_seq p) (subset_closure (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)))⟩)
    linarith
  -- Step 5: Pick for each `k : ℕ` a finite convex combination `v_k` of `{u_seq p | p ≥ j}` with
  -- `‖v_k - u_lim‖ < (1 / 2)^k`.
  have hex_k : ∀ k : ℕ, ∃ (Nk : ℕ) (pk : Fin Nk → ℕ) (θk : Fin Nk → ℝ),
      1 ≤ Nk ∧ (∀ a, j ≤ pk a) ∧ (∀ a, 0 ≤ θk a) ∧ (∑ a, θk a = 1) ∧
      ‖(∑ a : Fin Nk, θk a • u_seq (pk a)) - u_lim‖ < (1 / 2 : ℝ) ^ k := by
    intro k
    obtain ⟨v, hv_hull, hv_dist⟩ := Metric.mem_closure_iff.1 hmazur ((1 / 2 : ℝ) ^ k) (by positivity)
    rw [convexHull_eq] at hv_hull
    rcases hv_hull with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
    have ht_ne : t.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hw1
      exact zero_ne_one hw1
    let e : Fin t.card ≃ t := t.equivFin.symm
    have hz' : ∀ a : Fin t.card, ∃ p ≥ j, u_seq p = z (e a) := fun a => hz (e a) (e a).2
    choose pk hpk_ge hpk_eq using hz'
    refine ⟨t.card, pk, fun a => w (e a), Finset.card_pos.2 ht_ne, hpk_ge,
      fun a => hw0 (e a) (e a).2, ?_, ?_⟩
    · rw [← hw1]
      exact Fintype.sum_equiv e (fun a => w (e a)) (fun b => w b) (fun _ => rfl) |>.trans
        (Finset.sum_coe_sort t w)
    · have hsum_eq : (∑ a : Fin t.card, w (e a) • u_seq (pk a)) = t.centerMass w z := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
        have h1 : (∑ a : Fin t.card, w (e a) • u_seq (pk a)) =
            ∑ a : Fin t.card, w (e a) • z (e a) :=
          Finset.sum_congr rfl fun a _ => by rw [hpk_eq a]
        rw [h1]
        exact (Fintype.sum_equiv e (fun a => w (e a) • z (e a)) (fun b => w b • z b) (fun _ => rfl)).trans
          (Finset.sum_coe_sort t (fun b => w b • z b))
      rw [hsum_eq, ← dist_eq_norm, dist_comm]
      exact hv_dist
  choose N p_idx θ hN1 hp_ge hθ0 hθ1 hdist_k using hex_k
  -- Step 6: Borel--Cantelli (`lintegral_tsum`): `∑' k, ∫⁻ x ∂μB, |v_k i x - u_lim i x|² < ⊤`,
  -- so for `μB`-a.e. `x`, `v_k i x → u_lim i x` for every `i : Fin R`!
  have hae_conv : ∀ᵐ x ∂μB, ∀ i : Fin R,
      Tendsto (fun k => ∑ c : Fin (N k), θ k c * partialDeriv i (h (p_idx k c)) x)
        atTop (𝓝 (partialDeriv i f x)) := by
    rw [ae_all_iff]
    intro i
    let diff : ℕ → (Fin R → ℝ) → ℝ := fun k x =>
      (∑ c : Fin (N k), θ k c * partialDeriv i (h (p_idx k c)) x) - partialDeriv i f x
    have hdiff_meas : ∀ k, Measurable (diff k) := fun k =>
      (Finset.measurable_sum _ fun c _ =>
        measurable_const.mul (measurable_partialDeriv i (hh_cont (p_idx k c)))).sub
        (measurable_partialDeriv i hf_cont)
    have hlint_k : ∀ k, ∫⁻ x, ENNReal.ofReal ((diff k x) ^ 2) ∂μB ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
      intro k
      let v_Lp : Lp ℝ 2 μB :=
        (∑ c : Fin (N k), θ k c • (hmem_h (p_idx k c) i).toLp (partialDeriv i (h (p_idx k c)))) -
        (hmem_f i).toLp (partialDeriv i f)
      have hv_norm : ‖v_Lp‖ < (1 / 2 : ℝ) ^ k := by
        have hcomp : ‖v_Lp‖ ≤ ‖(∑ c : Fin (N k), θ k c • u_seq (p_idx k c)) - u_lim‖ := by
          have hveq : v_Lp = ((∑ c : Fin (N k), θ k c • u_seq (p_idx k c)) - u_lim).ofLp i := by
            dsimp only [v_Lp, u_seq, u_lim]
            rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_toLp]
            congr 1
          rw [hveq]
          exact PiLp.norm_apply_le _ i
        exact hcomp.trans_lt (hdist_k k)
      have hae_v : ∀ᵐ x ∂μB, v_Lp x = diff k x := by
        have hsum_ae : ∀ᵐ x ∂μB,
            (∑ c : Fin (N k), θ k c • (hmem_h (p_idx k c) i).toLp (partialDeriv i (h (p_idx k c)))) x =
            ∑ c : Fin (N k), θ k c * partialDeriv i (h (p_idx k c)) x := by
          have hfin_ae : ∀ᵐ x ∂μB, ∀ c : Fin (N k),
              (θ k c • (hmem_h (p_idx k c) i).toLp (partialDeriv i (h (p_idx k c)))) x =
              θ k c * partialDeriv i (h (p_idx k c)) x := by
            rw [ae_all_iff]
            intro c
            filter_upwards [Lp.coeFn_smul (θ k c) ((hmem_h (p_idx k c) i).toLp _),
              (hmem_h (p_idx k c) i).coeFn_toLp] with x h1 h2
            rw [h1, Pi.smul_apply, smul_eq_mul, h2]
          filter_upwards [Lp.coeFn_finsetSum Finset.univ
            (fun c : Fin (N k) => θ k c • (hmem_h (p_idx k c) i).toLp (partialDeriv i (h (p_idx k c)))),
            hfin_ae] with x h1 h2
          rw [h1, Finset.sum_apply]
          exact Finset.sum_congr rfl fun c _ => h2 c
        filter_upwards [Lp.coeFn_sub
            (∑ c : Fin (N k), θ k c • (hmem_h (p_idx k c) i).toLp (partialDeriv i (h (p_idx k c))))
            ((hmem_f i).toLp (partialDeriv i f)),
          hsum_ae, (hmem_f i).coeFn_toLp] with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
      have hsq : ∫⁻ x, ENNReal.ofReal ((diff k x) ^ 2) ∂μB = ENNReal.ofReal (‖v_Lp‖ ^ 2) := by
        have hint_sq : Integrable (fun x => (diff k x) ^ 2) μB := by
          have h1 : Integrable (fun x => inner ℝ (v_Lp x) (v_Lp x)) μB :=
            L2.integrable_inner v_Lp v_Lp
          refine h1.congr (hae_v.mono fun x hx => ?_)
          dsimp only
          rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        have hnorm_eq : ∫ x, (diff k x) ^ 2 ∂μB = ‖v_Lp‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae (hae_v.mono fun x hx => ?_)
          dsimp only
          rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [← hnorm_eq, ofReal_integral_eq_lintegral_ofReal hint_sq
          (Eventually.of_forall fun _ => sq_nonneg _)]
      rw [hsq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [← hpow]
      exact pow_le_pow_left₀ (norm_nonneg _) hv_norm.le 2
    have hsum_lt_top : ∫⁻ x, (∑' k : ℕ, ENNReal.ofReal ((diff k x) ^ 2)) ∂μB < ⊤ := by
      rw [lintegral_tsum fun k => ((hdiff_meas k).pow_const 2).ennreal_ofReal.aemeasurable]
      calc ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal ((diff k x) ^ 2) ∂μB
          ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := ENNReal.tsum_le_tsum hlint_k
        _ = ENNReal.ofReal (∑' k : ℕ, (1 / 4 : ℝ) ^ k) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ x ∂μB, (∑' k : ℕ, ENNReal.ofReal ((diff k x) ^ 2)) ≠ ⊤ :=
      ae_lt_top (Measurable.tsum fun k => ((hdiff_meas k).pow_const 2).ennreal_ofReal)
        hsum_lt_top.ne |>.mono fun _ hx => hx.ne
    filter_upwards [hae_fin] with x hx
    have hsum_r : Summable fun k : ℕ => (diff k x) ^ 2 :=
      ENNReal.summable_toReal hx |>.congr fun k => ENNReal.toReal_ofReal (sq_nonneg _)
    have hsq0 : Tendsto (fun k => (diff k x) ^ 2) atTop (𝓝 0) := hsum_r.tendsto_atTop_zero
    have habs0 : Tendsto (fun k => |diff k x|) atTop (𝓝 0) := by
      have h1 := hsq0.sqrt
      simpa [Real.sqrt_sq_eq_abs] using h1
    have h0 : Tendsto (fun k => diff k x) atTop (𝓝 0) :=
      (tendsto_zero_iff_abs_tendsto_zero _).2 habs0
    have hadd := h0.add_const (partialDeriv i f x)
    simpa [diff] using hadd
  refine ⟨N, p_idx, θ, hN1, hp_ge, hθ0, hθ1, ?_⟩
  filter_upwards [hae_U, hae_diff_f, hae_diff_h, hae_conv] with x hxU hdf hdh hconv
  refine ⟨fun k => hxU k (mem_univ k), hdf, hdh, fun i => ?_⟩
  have h1 := hconv i
  rw [partialDeriv_eq_fderiv hdf] at h1
  refine h1.congr fun k => Finset.sum_congr rfl fun c _ => ?_
  rw [partialDeriv_eq_fderiv (hdh (p_idx k c))]

end MinimalEquidistribution
