/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.NearestPoint

/-!
# A version of Sard's theorem in which one of the two functions is not smooth

This is Lemma 4.1 of the paper: for a smooth function `L (t, x)` on an open subset of `ℝ × ℝ^q` and
an arbitrary real function `w₀`, the times `t` at which `w₀` is differentiable and for which
`L (t, ·)` has a critical point `x` with `L (t, x) = w₀ t` and `∂L/∂t (t, x) ≠ w₀' t` form a null
set. With `w₀ = 0` it contains Lemma 2.5.

The proof is by induction on `q`. If a derivative of `L` in `x` of some order vanishes at `(t, x)`
and one of its own derivatives in `x` does not, then the implicit function theorem reduces `q` by
one. If all derivatives in `x` vanish, then `|s - t| ≤ C |y - x|^{q+1}` for all such points `(s, y)`
near `(t, x)`, so these times form a null set.
-/

@[expose] public section

open scoped ContDiff Topology NNReal ENNReal
open MeasureTheory Set

namespace DistinctAreas

/-- A zero at which a real function has a nonzero derivative is isolated among its zeros.
Consequently, there are only countably many such zeros. -/
private lemma countable_regular_zeros (f : ℝ → ℝ) :
    Set.Countable {t : ℝ | f t = 0 ∧
      ∃ a : ℝ, HasDerivAt f a t ∧ a ≠ 0} := by
  classical
  let S : Set ℝ :=
    {t : ℝ | f t = 0 ∧ ∃ a : ℝ, HasDerivAt f a t ∧ a ≠ 0}
  have hinterval (t : S) :
      ∃ p : ℚ × ℚ,
        (p.1 : ℝ) < (t : ℝ) ∧ (t : ℝ) < (p.2 : ℝ) ∧
        ∀ u : ℝ, u ∈ S →
          (p.1 : ℝ) < u → u < (p.2 : ℝ) → u = (t : ℝ) := by
    rcases t.property with ⟨ht, a, hd, ha⟩
    have hi :
        {u : ℝ | f u = 0 → u = (t : ℝ)} ∈ 𝓝 (t : ℝ) := by
      have hn : ∀ᶠ u in 𝓝[≠] (t : ℝ), f u ≠ 0 := by
        simpa only [ht] using hd.eventually_ne ha
      rw [eventually_nhdsWithin_iff] at hn
      filter_upwards [hn] with u hu
      intro hfu
      by_contra hut
      exact hu hut hfu
    rcases Metric.mem_nhds_iff.mp hi with ⟨ε, hε, hball⟩
    rcases exists_rat_btwn
        (show (t : ℝ) - ε < (t : ℝ) by linarith) with
      ⟨a, ha, hat⟩
    rcases exists_rat_btwn
        (show (t : ℝ) < (t : ℝ) + ε by linarith) with
      ⟨b, htb, hb⟩
    refine ⟨(a, b), hat, htb, ?_⟩
    intro u hu hau hub
    have hdist : dist u (t : ℝ) < ε := by
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    exact hball hdist hu.1
  choose p hp using hinterval
  have hp_inj : Function.Injective p := by
    intro t u htu
    apply Subtype.ext
    have huL : ((p t).1 : ℝ) < (u : ℝ) := by
      rw [htu]
      exact (hp u).1
    have huR : (u : ℝ) < ((p t).2 : ℝ) := by
      rw [htu]
      exact (hp u).2.1
    exact ((hp t).2.2 (u : ℝ) u.property huL huR).symm
  let : Countable S := hp_inj.countable
  change S.Countable
  exact Set.countable_coe_iff.mp inferInstance

/-- Two real functions have equal derivatives almost everywhere on the set where they agree
and are both differentiable. No regularity away from that set is required. -/
private lemma volume_transverse_coincidences (f g : ℝ → ℝ) :
    volume {t : ℝ | DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧
      f t = g t ∧ deriv f t ≠ deriv g t} = 0 := by
  have hsub :
      {t : ℝ | DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧
        f t = g t ∧ deriv f t ≠ deriv g t} ⊆
      {t : ℝ | f t - g t = 0 ∧
        ∃ a : ℝ, HasDerivAt (fun s : ℝ => f s - g s) a t ∧ a ≠ 0} := by
    rintro t ⟨hf, hg, hfg, hne⟩
    exact ⟨sub_eq_zero.mpr hfg, deriv f t - deriv g t,
      hf.hasDerivAt.sub hg.hasDerivAt, sub_ne_zero.mpr hne⟩
  exact measure_mono_null hsub
    ((countable_regular_zeros (fun t : ℝ => f t - g t)).measure_zero volume)

/-- Critical witnesses lying on countably many differentiable sections contribute a null set.

The sections need only be differentiable at the points being counted. In particular, a local
implicit-function section may be extended arbitrarily outside its domain. -/
private lemma volume_sard_rough_sections
    (q : ℕ)
    (W : Set (ℝ × EuclideanSpace ℝ (Fin q))) (hW : IsOpen W)
    (L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ) (hL : ContDiffOn ℝ ∞ L W)
    (w₀ : ℝ → ℝ) (b : ℕ → ℝ → EuclideanSpace ℝ (Fin q)) :
    volume {t : ℝ | DifferentiableAt ℝ w₀ t ∧
      ∃ n : ℕ, DifferentiableAt ℝ (b n) t ∧ (t, b n t) ∈ W ∧
        (∀ y, fderiv ℝ L (t, b n t) (0, y) = 0) ∧
        L (t, b n t) = w₀ t ∧
        fderiv ℝ L (t, b n t) (1, 0) ≠ deriv w₀ t} = 0 := by
  let A (n : ℕ) : Set ℝ :=
    {t : ℝ |
      DifferentiableAt ℝ (fun s : ℝ => L (s, b n s)) t ∧
      DifferentiableAt ℝ w₀ t ∧
      L (t, b n t) = w₀ t ∧
      deriv (fun s : ℝ => L (s, b n s)) t ≠ deriv w₀ t}
  have hA (n : ℕ) : volume (A n) = 0 :=
    volume_transverse_coincidences (fun s : ℝ => L (s, b n s)) w₀
  have hnull : volume (⋃ n : ℕ, A n) = 0 :=
    measure_iUnion_null hA
  refine measure_mono_null ?_ hnull
  rintro t ⟨hwt, n, hbn, hmem, hcrit, heq, hne⟩
  refine mem_iUnion_of_mem n ?_
  have hdL : DifferentiableAt ℝ L (t, b n t) :=
    (hL.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hmem)
  have hchain :
      HasDerivAt (fun s : ℝ => L (s, b n s))
        (fderiv ℝ L (t, b n t) (1, deriv (b n) t)) t := by
    exact hdL.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk hbn.hasDerivAt)
  have hvalue :
      fderiv ℝ L (t, b n t) (1, deriv (b n) t) =
        fderiv ℝ L (t, b n t) (1, 0) := by
    calc
      fderiv ℝ L (t, b n t) (1, deriv (b n) t) =
          fderiv ℝ L (t, b n t) ((1, 0) + (0, deriv (b n) t)) := by
            simp
      _ = fderiv ℝ L (t, b n t) (1, 0) +
          fderiv ℝ L (t, b n t) (0, deriv (b n) t) :=
        map_add _ _ _
      _ = fderiv ℝ L (t, b n t) (1, 0) := by
        rw [hcrit (deriv (b n) t), add_zero]
  have hslice :
      HasDerivAt (fun s : ℝ => L (s, b n s))
        (fderiv ℝ L (t, b n t) (1, 0)) t := by
    simpa only [hvalue] using hchain
  refine ⟨hslice.differentiableAt, hwt, heq, ?_⟩
  simpa only [hslice.deriv] using hne

/-- The zero-dimensional case reduces to transverse coincidences of real functions. -/
private lemma volume_sard_rough_zero
    (W : Set (ℝ × EuclideanSpace ℝ (Fin 0))) (hW : IsOpen W)
    (L : ℝ × EuclideanSpace ℝ (Fin 0) → ℝ) (hL : ContDiffOn ℝ ∞ L W)
    (w₀ : ℝ → ℝ) :
    volume {t : ℝ | DifferentiableAt ℝ w₀ t ∧ ∃ x, (t, x) ∈ W ∧
      (∀ y, fderiv ℝ L (t, x) (0, y) = 0) ∧ L (t, x) = w₀ t ∧
      fderiv ℝ L (t, x) (1, 0) ≠ deriv w₀ t} = 0 := by
  refine measure_mono_null ?_
    (volume_transverse_coincidences
      (fun s : ℝ => L (s, (0 : EuclideanSpace ℝ (Fin 0)))) w₀)
  rintro t ⟨hwt, x, hx, _hcrit, heq, hne⟩
  have hx0 : x = 0 := Subsingleton.elim _ _
  subst x
  have hdL : DifferentiableAt ℝ L (t, (0 : EuclideanSpace ℝ (Fin 0))) :=
    (hL.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)
  have hslice :
      HasDerivAt (fun s : ℝ => L (s, (0 : EuclideanSpace ℝ (Fin 0))))
        (fderiv ℝ L (t, 0) (1, 0)) t := by
    exact hdL.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk
        (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 0))))
  refine ⟨hslice.differentiableAt, hwt, heq, ?_⟩
  simpa only [hslice.deriv] using hne

/-- A continuous linear functional which vanishes on the spatial directions depends only
on the time coordinate. -/
private lemma critical_linearMap_apply_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : (ℝ × X) →L[ℝ] ℝ)
    (hA : ∀ y : X, A (0, y) = 0) (v : ℝ × X) :
    A v = v.1 * A (1, 0) := by
  have hv : v = v.1 • (1, (0 : X)) + (0, v.2) := by
    apply Prod.ext <;> simp
  calc
    A v = A (v.1 • (1, (0 : X)) + (0, v.2)) := congrArg A hv
    _ = v.1 • A (1, 0) + A (0, v.2) := by
      rw [map_add, map_smul]
    _ = v.1 * A (1, 0) := by
      simp only [hA, add_zero, smul_eq_mul]

/-- Restriction to a differentiable parametrization preserving the time direction preserves
spatial criticality and the time derivative at a spatial critical point. -/
private lemma sard_rough_pullback_critical
    (q r : ℕ)
    (L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ)
    (Φ : ℝ × EuclideanSpace ℝ (Fin r) →
      ℝ × EuclideanSpace ℝ (Fin q))
    (z : ℝ × EuclideanSpace ℝ (Fin r))
    (hL : DifferentiableAt ℝ L (Φ z))
    (hΦ : DifferentiableAt ℝ Φ z)
    (htime : ∀ v : ℝ × EuclideanSpace ℝ (Fin r),
      (fderiv ℝ Φ z v).1 = v.1)
    (hcrit : ∀ y, fderiv ℝ L (Φ z) (0, y) = 0) :
    (∀ y, fderiv ℝ (fun a => L (Φ a)) z (0, y) = 0) ∧
      fderiv ℝ (fun a => L (Φ a)) z (1, 0) =
        fderiv ℝ L (Φ z) (1, 0) := by
  have hchain :
      fderiv ℝ (fun a => L (Φ a)) z =
        (fderiv ℝ L (Φ z)).comp (fderiv ℝ Φ z) :=
    (hL.hasFDerivAt.comp z hΦ.hasFDerivAt).fderiv
  have hformula (v : ℝ × EuclideanSpace ℝ (Fin r)) :
      fderiv ℝ (fun a => L (Φ a)) z v =
        v.1 * fderiv ℝ L (Φ z) (1, 0) := by
    calc
      fderiv ℝ (fun a => L (Φ a)) z v =
          fderiv ℝ L (Φ z) (fderiv ℝ Φ z v) := by
            rw [hchain]
            rfl
      _ = (fderiv ℝ Φ z v).1 * fderiv ℝ L (Φ z) (1, 0) :=
        critical_linearMap_apply_eq _ hcrit _
      _ = v.1 * fderiv ℝ L (Φ z) (1, 0) := by
        rw [htime v]
  constructor
  · intro y
    simpa using hformula (0, y)
  · simpa using hformula (1, 0)

/-- The induction hypothesis in dimension `r` handles the critical witnesses on one smooth chart of
dimension `r + 1`. Only the fact that the derivative of the chart preserves the time coordinate is
used. -/
private lemma volume_sard_rough_chart
    (q r : ℕ)
    (W : Set (ℝ × EuclideanSpace ℝ (Fin q))) (hW : IsOpen W)
    (L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ) (hL : ContDiffOn ℝ ∞ L W)
    (w₀ : ℝ → ℝ)
    (U : Set (ℝ × EuclideanSpace ℝ (Fin r))) (hU : IsOpen U)
    (Φ : ℝ × EuclideanSpace ℝ (Fin r) →
      ℝ × EuclideanSpace ℝ (Fin q))
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hmaps : MapsTo Φ U W)
    (htime : ∀ z ∈ U, ∀ v : ℝ × EuclideanSpace ℝ (Fin r),
      (fderiv ℝ Φ z v).1 = v.1)
    (hsmall : ∀ F : ℝ × EuclideanSpace ℝ (Fin r) → ℝ,
      ContDiffOn ℝ ∞ F U →
      volume {t : ℝ | DifferentiableAt ℝ w₀ t ∧ ∃ y, (t, y) ∈ U ∧
        (∀ v, fderiv ℝ F (t, y) (0, v) = 0) ∧ F (t, y) = w₀ t ∧
        fderiv ℝ F (t, y) (1, 0) ≠ deriv w₀ t} = 0) :
    volume {t : ℝ | DifferentiableAt ℝ w₀ t ∧ ∃ y, (t, y) ∈ U ∧
      (∀ v, fderiv ℝ L (Φ (t, y)) (0, v) = 0) ∧
      L (Φ (t, y)) = w₀ t ∧
      fderiv ℝ L (Φ (t, y)) (1, 0) ≠ deriv w₀ t} = 0 := by
  have hnull := hsmall (fun z => L (Φ z)) (hL.comp hΦ hmaps)
  refine measure_mono_null ?_ hnull
  rintro t ⟨hwt, y, hy, hcrit, heq, hne⟩
  have hdL : DifferentiableAt ℝ L (Φ (t, y)) :=
    (hL.differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds (hmaps hy))
  have hdΦ : DifferentiableAt ℝ Φ (t, y) :=
    (hΦ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  rcases sard_rough_pullback_critical q r L Φ (t, y)
      hdL hdΦ (htime (t, y) hy) hcrit with ⟨hcrit', htime'⟩
  refine ⟨hwt, y, hy, hcrit', heq, ?_⟩
  simpa only [htime'] using hne

/-- Local nullity of the image of an arbitrary set implies global nullity when the
domain is second countable. Neither the set nor its image needs to be measurable,
and the map need not be continuous. -/
private lemma volume_image_eq_zero_of_locally_eq_zero
    {A : Type*} [TopologicalSpace A] [SecondCountableTopology A]
    (S : Set A) (p : A → ℝ)
    (hlocal : ∀ z ∈ S, ∃ U : Set A,
      U ∈ 𝓝[S] z ∧ volume (p '' (S ∩ U)) = 0) :
    volume (p '' S) = 0 := by
  classical
  choose U hU hnull using fun z : S => hlocal z z.property
  have hnhds (z : S) :
      ((↑) : S → A) ⁻¹' U z ∈ 𝓝 z :=
    preimage_coe_mem_nhds_subtype.2 (hU z)
  rcases countable_cover_nhds hnhds with ⟨C, hC, hcover⟩
  let : Countable C := hC.to_subtype
  have hnull_union :
      volume (⋃ c : C, p '' (S ∩ U c.1)) = 0 :=
    measure_iUnion_null (fun c : C => hnull c.1)
  refine measure_mono_null ?_ hnull_union
  rintro y ⟨z, hz, rfl⟩
  have hzcover :
      (⟨z, hz⟩ : S) ∈ ⋃ c ∈ C, ((↑) : S → A) ⁻¹' U c := by
    rw [hcover]
    exact Set.mem_univ _
  rcases mem_iUnion.mp hzcover with ⟨c, hc⟩
  rcases mem_iUnion.mp hc with ⟨hcC, hzc⟩
  exact mem_iUnion_of_mem ⟨c, hcC⟩ ⟨z, ⟨hz, hzc⟩, rfl⟩

/-- A real-valued Hölder map with exponent greater than the dimension of its domain
has image of zero one-dimensional Hausdorff measure, even on an arbitrary subset. -/
private lemma hausdorffMeasure_one_image_eq_zero_of_holder
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {C r : ℝ≥0} {f : X → ℝ} {S : Set X}
    (hf : HolderOnWith C r f S)
    (hr : (Module.finrank ℝ X : ℝ) < (r : ℝ)) :
    (MeasureTheory.Measure.hausdorffMeasure 1 : Measure ℝ) (f '' S) = 0 := by
  have hrpos : 0 < r := by
    have h : (0 : ℝ) < (r : ℝ) :=
      lt_of_le_of_lt (Nat.cast_nonneg (Module.finrank ℝ X)) hr
    exact_mod_cast h
  have hnull :
      (MeasureTheory.Measure.hausdorffMeasure (r : ℝ) : Measure X) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt hr
  apply le_antisymm ?_ bot_le
  simpa [hnull] using
    (hf.hausdorffMeasure_image_le hrpos (d := (1 : ℝ)) (by norm_num))

/-- An arbitrary set of times has zero one-dimensional Hausdorff measure if its spatial
encoding admits a Hölder inverse whose exponent exceeds the spatial dimension.

No measurability or continuity of the encoding itself is required. -/
private lemma hausdorffMeasure_one_eq_zero_of_holder_inverse
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (S : Set ℝ) (x : ℝ → X) (p : X → ℝ)
    {C r : ℝ≥0}
    (hp : ∀ t ∈ S, p (x t) = t)
    (hh : HolderOnWith C r p (x '' S))
    (hr : (Module.finrank ℝ X : ℝ) < (r : ℝ)) :
    (MeasureTheory.Measure.hausdorffMeasure 1 : Measure ℝ) S = 0 := by
  have hsub : S ⊆ p '' (x '' S) := by
    intro t ht
    exact ⟨x t, ⟨t, ht, rfl⟩, hp t ht⟩
  exact measure_mono_null hsub
    (hausdorffMeasure_one_image_eq_zero_of_holder hh hr)

/-- The inverse-Hölder criterion expressed in terms of Lebesgue outer measure. -/
private lemma volume_eq_zero_of_holder_inverse
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (S : Set ℝ) (x : ℝ → X) (p : X → ℝ)
    {C r : ℝ≥0}
    (hp : ∀ t ∈ S, p (x t) = t)
    (hh : HolderOnWith C r p (x '' S))
    (hr : (Module.finrank ℝ X : ℝ) < (r : ℝ)) :
    volume S = 0 := by
  simpa using
    (hausdorffMeasure_one_eq_zero_of_holder_inverse S x p hp hh hr)

/-- A pairwise inverse-Hölder estimate already supplies both injectivity of the encoding
and a Hölder inverse on its image. No inverse needs to be included in the hypotheses. -/
private lemma volume_eq_zero_of_holder_encoding
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (S : Set ℝ) (x : ℝ → X)
    {C r : ℝ≥0}
    (hbound : ∀ s ∈ S, ∀ t ∈ S,
      edist s t ≤ (C : ℝ≥0∞) * edist (x s) (x t) ^ (r : ℝ))
    (hr : (Module.finrank ℝ X : ℝ) < (r : ℝ)) :
    volume S = 0 := by
  classical
  have hrpos : (0 : ℝ) < (r : ℝ) :=
    lt_of_le_of_lt (Nat.cast_nonneg (Module.finrank ℝ X)) hr
  have hinj : Set.InjOn x S := by
    intro s hs t ht hxt
    have h := hbound s hs t ht
    rw [hxt, edist_self, ENNReal.zero_rpow_of_pos hrpos, mul_zero] at h
    exact edist_eq_zero.mp (le_antisymm h bot_le)
  let p : X → ℝ := fun y =>
    if hy : ∃ t : ℝ, t ∈ S ∧ x t = y then Classical.choose hy else 0
  have hp (t : ℝ) (ht : t ∈ S) : p (x t) = t := by
    have he : ∃ s : ℝ, s ∈ S ∧ x s = x t := ⟨t, ht, rfl⟩
    have hs := Classical.choose_spec he
    dsimp only [p]
    rw [dite_eq_left he]
    exact hinj hs.1 ht hs.2
  have hh : HolderOnWith C r p (x '' S) := by
    intro a ha b hb
    rcases ha with ⟨s, hs, rfl⟩
    rcases hb with ⟨t, ht, rfl⟩
    simpa only [hp s hs, hp t ht] using hbound s hs t ht
  exact volume_eq_zero_of_holder_inverse S x p hp hh hr

/-- Pointwise inverse-Hölder estimates, local in the time coordinate, imply nullity
when the exponent is strictly greater than the spatial dimension.

The natural-number parameter simultaneously bounds the constant and the reciprocal
of the time radius. The encoding itself need not be continuous or measurable. -/
private lemma volume_eq_zero_of_pointwise_holder_encoding
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (S : Set ℝ) (x : ℝ → X) {r : ℝ≥0}
    (hlocal : ∀ t ∈ S, ∃ n : ℕ, ∀ s ∈ S,
      dist s t < ((n : ℝ) + 1)⁻¹ →
        edist s t ≤ (((n : ℝ≥0) + 1) : ℝ≥0∞) *
          edist (x s) (x t) ^ (r : ℝ))
    (hr : (Module.finrank ℝ X : ℝ) < (r : ℝ)) :
    volume S = 0 := by
  let T (n : ℕ) : Set ℝ :=
    {t | t ∈ S ∧ ∀ s ∈ S,
      dist s t < ((n : ℝ) + 1)⁻¹ →
        edist s t ≤ (((n : ℝ≥0) + 1) : ℝ≥0∞) *
          edist (x s) (x t) ^ (r : ℝ)}
  have hT (n : ℕ) : volume (T n) = 0 := by
    have hloc : ∀ t ∈ T n, ∃ U : Set ℝ,
        U ∈ 𝓝[T n] t ∧
          volume ((fun s : ℝ => s) '' (T n ∩ U)) = 0 := by
      intro t _ht
      let δ : ℝ := ((n : ℝ) + 1)⁻¹ / 2
      have hδ : 0 < δ := by
        dsimp only [δ]
        positivity
      refine ⟨Metric.ball t δ, ?_, ?_⟩
      · exact mem_nhdsWithin_of_mem_nhds
          (Metric.mem_nhds_iff.mpr ⟨δ, hδ, Subset.rfl⟩)
      · have hnull : volume (T n ∩ Metric.ball t δ) = 0 := by
          apply volume_eq_zero_of_holder_encoding
            (T n ∩ Metric.ball t δ) x
            (C := (n : ℝ≥0) + 1) (r := r) ?_ hr
          intro a ha b hb
          have hab : dist a b < ((n : ℝ) + 1)⁻¹ := by
            calc
              dist a b ≤ dist a t + dist b t := dist_triangle_right a b t
              _ < δ + δ :=
                add_lt_add (Metric.mem_ball.mp ha.2) (Metric.mem_ball.mp hb.2)
              _ = ((n : ℝ) + 1)⁻¹ := by
                dsimp only [δ]
                ring
          exact hb.1.2 a ha.1.1 hab
        refine measure_mono_null ?_ hnull
        rintro s ⟨a, ha, rfl⟩
        exact ha
    have hnull :=
      volume_image_eq_zero_of_locally_eq_zero (T n) (fun s : ℝ => s) hloc
    refine measure_mono_null ?_ hnull
    intro s hs
    exact ⟨s, hs, rfl⟩
  have hcover : S ⊆ ⋃ n : ℕ, T n := by
    intro t ht
    rcases hlocal t ht with ⟨n, hn⟩
    exact mem_iUnion_of_mem n ⟨ht, hn⟩
  exact measure_mono_null hcover (measure_iUnion_null hT)

/-- Iterated spatial directional derivatives, indexed by words. -/
private noncomputable def sardSpatialWord {q : ℕ}
    (L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ) :
    List (Fin q) → (ℝ × EuclideanSpace ℝ (Fin q)) → ℝ
  | [] => L
  | i :: a => fun p =>
      fderiv ℝ (sardSpatialWord L a) p (0, EuclideanSpace.single i 1)


/-- Every word derivative remains smooth on the original open domain. -/
private lemma sardSpatialWord_contDiffOn
    {q : ℕ}
    (W : Set (ℝ × EuclideanSpace ℝ (Fin q))) (hW : IsOpen W)
    (L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ)
    (hL : ContDiffOn ℝ ∞ L W) (a : List (Fin q)) :
    ContDiffOn ℝ ∞ (sardSpatialWord L a) W := by
  induction a with
  | nil =>
      exact hL
  | cons i a ih =>
      change ContDiffOn ℝ ∞
        (fun p => fderiv ℝ (sardSpatialWord L a) p
          (0, EuclideanSpace.single i 1)) W
      exact
        ((contDiffOn_infty_iff_fderiv_of_isOpen hW).mp ih).2.clm_apply
          contDiffOn_const

/-- Spatial criticality gives vanishing for every one-letter word. -/
private lemma sardSpatialWord_singleton
    {q : ℕ}
    (L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin q))
    (hcrit : ∀ y, fderiv ℝ L p (0, y) = 0) (i : Fin q) :
    sardSpatialWord L [i] p = 0 := by
  change fderiv ℝ L p (0, EuclideanSpace.single i 1) = 0
  exact hcrit _

/-- If one-letter words vanish, either a nonempty zero word has a nonzero extension,
or every nonempty word vanishes. This is a purely combinatorial alternative. -/
private lemma sard_word_zero_or_regular
    {ι : Type*} (D : List ι → ℝ)
    (hone : ∀ i : ι, D [i] = 0) :
    (∃ (a : List ι) (i : ι),
      a ≠ [] ∧ D a = 0 ∧ D (i :: a) ≠ 0) ∨
      ∀ a : List ι, a ≠ [] → D a = 0 := by
  classical
  by_cases hreg :
      ∃ (a : List ι) (i : ι),
        a ≠ [] ∧ D a = 0 ∧ D (i :: a) ≠ 0
  · exact Or.inl hreg
  · refine Or.inr ?_
    intro a
    induction a with
    | nil =>
        intro ha
        exact (ha rfl).elim
    | cons i a ih =>
        intro _ha
        by_cases ha : a = []
        · subst a
          exact hone i
        · by_contra hne
          exact hreg ⟨a, i, ha, ih ha, hne⟩

/-- A ball in the product metric is stable under exchanging spatial coordinates
between two of its points. -/
private lemma sard_spatial_swap_mem_ball
    {X : Type*} [PseudoMetricSpace X]
    (z : ℝ × X) (ρ : ℝ) {t s : ℝ} {x y : X}
    (hx : (t, x) ∈ Metric.ball z ρ)
    (hy : (s, y) ∈ Metric.ball z ρ) :
    (t, y) ∈ Metric.ball z ρ := by
  change max (dist t z.1) (dist x z.2) < ρ at hx
  change max (dist s z.1) (dist y z.2) < ρ at hy
  change max (dist t z.1) (dist y z.2) < ρ
  exact max_lt_iff.mpr ⟨(max_lt_iff.mp hx).1, (max_lt_iff.mp hy).2⟩

/-- On a compact subset of the smooth domain, all spatial words of a fixed length
have a common nonnegative bound.

The finite family is indexed by functions `Fin n → Fin q`, avoiding any choice
of an enumeration of the words. -/
private lemma sardSpatialWord_bound_on_compact
    {q : ℕ}
    (W : Set (ℝ × EuclideanSpace ℝ (Fin q))) (hW : IsOpen W)
    (L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ)
    (hL : ContDiffOn ℝ ∞ L W)
    (K : Set (ℝ × EuclideanSpace ℝ (Fin q)))
    (hK : IsCompact K) (hKW : K ⊆ W) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : List (Fin q), a.length = n →
        ∀ p ∈ K, ‖sardSpatialWord L a p‖ ≤ C := by
  classical
  have hb (a : Fin n → Fin q) :
      ∃ B : ℝ, ∀ p ∈ K,
        ‖sardSpatialWord L (List.ofFn a) p‖ ≤ B := by
    exact hK.exists_bound_of_continuousOn
      ((sardSpatialWord_contDiffOn W hW L hL (List.ofFn a)).continuousOn.mono hKW)
  choose B hB using hb
  let C : ℝ := ∑ a : Fin n → Fin q, max (B a) 0
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact Finset.sum_nonneg (fun a _ => le_max_right (B a) 0)
  refine ⟨C, hC, ?_⟩
  intro a ha p hp
  have hcode (b : Fin n → Fin q) :
      ‖sardSpatialWord L (List.ofFn b) p‖ ≤ C := by
    calc
      ‖sardSpatialWord L (List.ofFn b) p‖ ≤ B b := hB b p hp
      _ ≤ max (B b) 0 := le_max_left _ _
      _ ≤ C := by
        exact Finset.single_le_sum
          (fun c _ => le_max_right (B c) 0)
          (Finset.mem_univ b)
  subst n
  simpa using hcode (fun i : Fin a.length => a[i.1])

/-- The doubled-ball hypothesis supplies a uniform bound for every spatial word
of a prescribed length on the closed smaller ball. -/
private lemma sardSpatialWord_bound_on_ball
    {q : ℕ}
    (W : Set (ℝ × EuclideanSpace ℝ (Fin q))) (hW : IsOpen W)
    (L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ)
    (hL : ContDiffOn ℝ ∞ L W)
    (z : ℝ × EuclideanSpace ℝ (Fin q))
    (r : ℝ) (hr : 0 < r)
    (hball : Metric.ball z (2 * r) ⊆ W) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : List (Fin q), a.length = n →
        ∀ p ∈ Metric.closedBall z r, ‖sardSpatialWord L a p‖ ≤ C := by
  refine sardSpatialWord_bound_on_compact W hW L hL
    (Metric.closedBall z r) (isCompact_closedBall z r) ?_ n
  intro p hp
  apply hball
  have hp' : dist p z ≤ r := Metric.mem_closedBall.mp hp
  exact Metric.mem_ball.mpr (by linarith)

/-- A set of times is null if it is null near every witness. -/
private lemma volume_eq_zero_of_local_witness {q : ℕ} (S : Set (ℝ × EuclideanSpace ℝ (Fin q)))
    (h : ∀ z ∈ S, ∃ U ∈ 𝓝 z, volume {t : ℝ | ∃ x, (t, x) ∈ S ∩ U} = 0) :
    volume {t : ℝ | ∃ x, (t, x) ∈ S} = 0 := by
  have h1 := volume_image_eq_zero_of_locally_eq_zero S Prod.fst fun z hz => by
    obtain ⟨U, hU, h0⟩ := h z hz
    refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, measure_mono_null ?_ h0⟩
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p.2, hp⟩
  refine measure_mono_null ?_ h1
  rintro t ⟨x, hx⟩
  exact ⟨(t, x), hx, rfl⟩

/-- A vector of `ℝ^q` is the sum of its coordinates times the unit vectors. -/
private lemma eq_sum_single {q : ℕ} (v : EuclideanSpace ℝ (Fin q)) :
    v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
  have h := (EuclideanSpace.basisFun (Fin q) ℝ).sum_repr v
  simpa using h.symm

/-- If all spatial derivatives of `L` vanish at `(t, x)`, then `L` and its spatial derivatives
change between `(t, x)` and `(t, x')` by at most a constant times any given power of `|x' - x|`. -/
private lemma flat_bound {q : ℕ} {W : Set (ℝ × EuclideanSpace ℝ (Fin q))} (hW : IsOpen W)
    {L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ} (hL : ContDiffOn ℝ ∞ L W)
    {z : ℝ × EuclideanSpace ℝ (Fin q)} {r : ℝ} (hr : Metric.closedBall z r ⊆ W) (k : ℕ) :
    ∀ a : List (Fin q), ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x x' : EuclideanSpace ℝ (Fin q)),
      (t, x) ∈ Metric.closedBall z r → (t, x') ∈ Metric.closedBall z r →
      (∀ b : List (Fin q), b ≠ [] → sardSpatialWord L b (t, x) = 0) →
      |sardSpatialWord L a (t, x') - sardSpatialWord L a (t, x)| ≤ C * ‖x' - x‖ ^ k := by
  induction k with
  | zero =>
    intro a
    obtain ⟨C, hC⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn
      ((sardSpatialWord_contDiffOn W hW L hL a).continuousOn.mono hr)
    refine ⟨|C| + |C|, by positivity, fun t x x' hx hx' _ => ?_⟩
    have h1 := (hC _ hx).trans (le_abs_self C)
    have h2 := (hC _ hx').trans (le_abs_self C)
    rw [Real.norm_eq_abs] at h1 h2
    rw [pow_zero, mul_one]
    exact (abs_sub _ _).trans (add_le_add h2 h1)
  | succ k ih =>
    intro a
    choose C hC0 hC using fun i => ih (i :: a)
    have hCs : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC0 i
    refine ⟨∑ i, C i, hCs, fun t x x' hx hx' hflat => ?_⟩
    have hsub : ∀ y ∈ segment ℝ x x', (t, y) ∈ Metric.closedBall z r := by
      intro y hy
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hx hx' ⊢
      exact ⟨hx.1, (convex_closedBall z.2 r).segment_subset hx.2 hx'.2 hy⟩
    have hd : ∀ y ∈ segment ℝ x x', HasFDerivWithinAt (fun y => sardSpatialWord L a (t, y))
        ((fderiv ℝ (sardSpatialWord L a) (t, y)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin q)))) (segment ℝ x x') y := by
      intro y hy
      have h1 : DifferentiableAt ℝ (sardSpatialWord L a) (t, y) :=
        ((sardSpatialWord_contDiffOn W hW L hL a).differentiableOn (by simp)).differentiableAt
          (hW.mem_nhds (hr (hsub y hy)))
      exact (h1.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)).hasFDerivWithinAt
    have hb : ∀ y ∈ segment ℝ x x', ‖(fderiv ℝ (sardSpatialWord L a) (t, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin q)))‖
          ≤ (∑ i, C i) * ‖x' - x‖ ^ k := by
      intro y hy
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hv : (fderiv ℝ (sardSpatialWord L a) (t, y)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin q))) v
            = ∑ i, v i * sardSpatialWord L (i :: a) (t, y) := by
        conv_lhs => rw [eq_sum_single v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        rfl
      have hw : ∀ i, |sardSpatialWord L (i :: a) (t, y)| ≤ C i * ‖x' - x‖ ^ k := by
        intro i
        have h1 := hC i t x y hx (hsub y hy) hflat
        rw [hflat (i :: a) (by simp), sub_zero] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_of_mem_segment hy) k) (hC0 i))
      rw [hv, Real.norm_eq_abs]
      calc |∑ i, v i * sardSpatialWord L (i :: a) (t, y)|
          ≤ ∑ i, |v i * sardSpatialWord L (i :: a) (t, y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ‖v‖ * (C i * ‖x' - x‖ ^ k) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (PiLp.norm_apply_le v i) (hw i) (abs_nonneg _) (norm_nonneg _)
        _ = (∑ i, C i) * ‖x' - x‖ ^ k * ‖v‖ := by
            rw [← Finset.mul_sum, ← Finset.sum_mul]
            ring
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb (convex_segment x x')
      (left_mem_segment ℝ x x') (right_mem_segment ℝ x x')
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_of_eq (by ring))

/-- The estimate behind the flat case. If `L` is flat at `(t, x t)` and `∂L/∂t` differs from the
derivative of `w₀`, then for times `s` near `t` the distance `|s - t|` is at most a constant times
`|x s - x t|^{q+1}`. -/
private lemma flat_time_bound {q : ℕ} {W : Set (ℝ × EuclideanSpace ℝ (Fin q))} (hW : IsOpen W)
    {L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ} (hL : ContDiffOn ℝ ∞ L W) {w₀ : ℝ → ℝ}
    {z : ℝ × EuclideanSpace ℝ (Fin q)} {r : ℝ} (hr0 : 0 < r) (hr : Metric.closedBall z r ⊆ W)
    {S : Set ℝ} {x : ℝ → EuclideanSpace ℝ (Fin q)}
    (hS : ∀ s ∈ S, (s, x s) ∈ Metric.closedBall z r ∧ L (s, x s) = w₀ s)
    {t : ℝ} (ht : t ∈ S) (hwt : DifferentiableAt ℝ w₀ t)
    (hflat : ∀ b : List (Fin q), b ≠ [] → sardSpatialWord L b (t, x t) = 0)
    (hne : fderiv ℝ L (t, x t) (1, 0) ≠ deriv w₀ t) :
    ∃ n : ℕ, ∀ s ∈ S, dist s t < ((n : ℝ) + 1)⁻¹ →
      dist s t ≤ ((n : ℝ) + 1) * dist (x s) (x t) ^ (q + 1) := by
  obtain ⟨C, hC0, hC⟩ := flat_bound hW hL hr (q + 2) []
  set A := fderiv ℝ L (t, x t) (1, 0) with hA
  have hd : 0 < |A - deriv w₀ t| := abs_pos.2 (sub_ne_zero.2 hne)
  set d := |A - deriv w₀ t| with hddef
  have hε : 0 < d / 4 := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1
    ((hasDerivAt_iff_isLittleO.1 hwt.hasDerivAt).def hε)
  have hstrict : HasStrictFDerivAt L (fderiv ℝ L (t, x t)) (t, x t) :=
    (hL.contDiffAt (hW.mem_nhds (hr (hS t ht).1))).hasStrictFDerivAt (by simp)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1 (hstrict.isLittleO.def hε)
  obtain ⟨n, hn⟩ := exists_nat_gt (δ₁⁻¹ + δ₂⁻¹ + (δ₂⁻¹) ^ (q + 1) + 4 * C * r / d)
  have p1 : 0 < δ₁⁻¹ := inv_pos.2 hδ₁
  have p2 : 0 < δ₂⁻¹ := inv_pos.2 hδ₂
  have p3 : 0 < (δ₂⁻¹) ^ (q + 1) := pow_pos p2 _
  have p4 : 0 ≤ 4 * C * r / d := by positivity
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnδ₁ : ((n : ℝ) + 1)⁻¹ < δ₁ := inv_lt_of_inv_lt₀ hδ₁ (by linarith)
  have hnδ₂ : ((n : ℝ) + 1)⁻¹ < δ₂ := inv_lt_of_inv_lt₀ hδ₂ (by linarith)
  refine ⟨n, fun s hs hst => ?_⟩
  set ρ := dist (x s) (x t) with hρ
  have hρ0 : 0 ≤ ρ := dist_nonneg
  by_cases hcase : ρ < δ₂
  · have b1 := h1 (hst.trans hnδ₁)
    have b2 := @h2 ((s, x s), (t, x s)) (by
      simp only [Prod.dist_eq, dist_self]
      exact max_lt (max_lt (hst.trans hnδ₂) hcase) (max_lt hδ₂ hcase))
    have hBs := (hS s hs).1
    have hBt := (hS t ht).1
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hBs hBt
    have hBst : (t, x s) ∈ Metric.closedBall z r := by
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
      exact ⟨hBt.1, hBs.2⟩
    have b3 := hC t (x t) (x s) (hS t ht).1 hBst hflat
    change |L (t, x s) - L (t, x t)| ≤ _ at b3
    have hρ2 : ρ ≤ 2 * r := by
      have := dist_triangle_right (x s) (x t) z.2
      linarith [hBs.2, hBt.2]
    have hsub : ((s, x s) : ℝ × EuclideanSpace ℝ (Fin q)) - (t, x s) = (s - t) • (1, 0) := by
      ext <;> simp
    simp only [hsub, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs] at b1 b2
    have hone : ‖((1, 0) : ℝ × EuclideanSpace ℝ (Fin q))‖ = 1 := by simp [Prod.norm_def]
    rw [hone, mul_one, (hS s hs).2] at b2
    rw [(hS t ht).2, ← dist_eq_norm] at b3
    have hdist : dist s t = |s - t| := Real.dist_eq s t
    have key : d * |s - t| ≤ 2 * (d / 4 * |s - t|) + C * ρ ^ (q + 2) := by
      have e1 : (s - t) * (A - deriv w₀ t) = (w₀ s - w₀ t - (s - t) * deriv w₀ t)
          - (w₀ s - L (t, x s) - (s - t) * A) - (L (t, x s) - w₀ t) := by ring
      calc d * |s - t| = |(s - t) * (A - deriv w₀ t)| := by rw [abs_mul, mul_comm]
        _ ≤ |w₀ s - w₀ t - (s - t) * deriv w₀ t| + |w₀ s - L (t, x s) - (s - t) * A|
            + |L (t, x s) - w₀ t| := by
            rw [e1]
            exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ ≤ _ := by linarith
    have hpow : C * ρ ^ (q + 2) ≤ C * (2 * r) * ρ ^ (q + 1) := by
      rw [pow_succ ρ (q + 1), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC0
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hρ2 (pow_nonneg hρ0 _)
    have hmain : |s - t| ≤ 4 * C * r / d * ρ ^ (q + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      linarith
    rw [hdist]
    refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 _))
    linarith
  · have h3 : δ₂ ^ (q + 1) ≤ ρ ^ (q + 1) := pow_le_pow_left₀ hδ₂.le (not_lt.1 hcase) _
    have h4 : 1 ≤ ((n : ℝ) + 1) * δ₂ ^ (q + 1) := by
      have h5 : (δ₂⁻¹) ^ (q + 1) * δ₂ ^ (q + 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hδ₂.ne', one_pow]
      rw [← h5]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hδ₂.le _)
    have h6 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact hst.le.trans (h6.trans (h4.trans (mul_le_mul_of_nonneg_left h3 hn0.le)))

/-- **The flat case.** The times with a witness at which all spatial derivatives of `L` vanish form
a null set. -/
private lemma volume_flat {q : ℕ} (W : Set (ℝ × EuclideanSpace ℝ (Fin q))) (hW : IsOpen W)
    (L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ) (hL : ContDiffOn ℝ ∞ L W) (w₀ : ℝ → ℝ) :
    volume {t : ℝ | ∃ x, (t, x) ∈ {p : ℝ × EuclideanSpace ℝ (Fin q) |
      DifferentiableAt ℝ w₀ p.1 ∧ p ∈ W ∧
      (∀ b : List (Fin q), b ≠ [] → sardSpatialWord L b p = 0) ∧ L p = w₀ p.1 ∧
      fderiv ℝ L p (1, 0) ≠ deriv w₀ p.1}} = 0 := by
  refine volume_eq_zero_of_local_witness _ fun z hz => ?_
  obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hz.2.1)
  refine ⟨Metric.closedBall z r, Metric.closedBall_mem_nhds z hr0, ?_⟩
  set S : Set ℝ := {t : ℝ | ∃ x, (t, x) ∈ {p : ℝ × EuclideanSpace ℝ (Fin q) |
      DifferentiableAt ℝ w₀ p.1 ∧ p ∈ W ∧
      (∀ b : List (Fin q), b ≠ [] → sardSpatialWord L b p = 0) ∧ L p = w₀ p.1 ∧
      fderiv ℝ L p (1, 0) ≠ deriv w₀ p.1} ∩ Metric.closedBall z r} with hSdef
  have hex : ∀ t ∈ S, ∃ x, (t, x) ∈ {p : ℝ × EuclideanSpace ℝ (Fin q) |
      DifferentiableAt ℝ w₀ p.1 ∧ p ∈ W ∧
      (∀ b : List (Fin q), b ≠ [] → sardSpatialWord L b p = 0) ∧ L p = w₀ p.1 ∧
      fderiv ℝ L p (1, 0) ≠ deriv w₀ p.1} ∩ Metric.closedBall z r := fun t ht => ht
  choose! x hx using hex
  refine volume_eq_zero_of_pointwise_holder_encoding S x (r := ((q + 1 : ℕ) : ℝ≥0)) ?_ ?_
  · intro t ht
    obtain ⟨⟨hwt, _, hflat, _, hne⟩, _⟩ := hx t ht
    obtain ⟨n, hn⟩ := flat_time_bound hW hL hr0 hr (S := S) (x := x)
      (fun s hs => ⟨(hx s hs).2, (hx s hs).1.2.2.2.1⟩) ht hwt hflat hne
    refine ⟨n, fun s hs hst => ?_⟩
    have h1 := ENNReal.ofReal_le_ofReal (hn s hs hst)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow dist_nonneg, ← edist_dist,
      ← edist_dist] at h1
    have h2 : ENNReal.ofReal ((n : ℝ) + 1) = (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.ofReal, Real.toNNReal_add (by positivity) (by positivity)]
      simp
    have h3 : (((q + 1 : ℕ) : ℝ≥0) : ℝ) = ((q + 1 : ℕ) : ℝ) := by simp
    rw [h3, ENNReal.rpow_natCast]
    rw [h2] at h1
    simpa using h1
  · rw [finrank_euclideanSpace_fin]
    simp

/-- The splitting of `ℝ^{r+1}` into the coordinate with index `i` and the other coordinates. -/
private lemma exists_split {r : ℕ} (i : Fin (r + 1)) :
    ∃ (J : ℝ × EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + 1)))
      (P : EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin r)),
      (∀ x, J (P x) = x) ∧ J (1, 0) = EuclideanSpace.single i 1 := by
  let J : ℝ × EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r + 1)) :=
    { toFun := fun v => v.1 • EuclideanSpace.single i (1 : ℝ)
        + ∑ j, v.2 j • EuclideanSpace.single (i.succAbove j) (1 : ℝ)
      map_add' := fun v w => by
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c v => by
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, smul_add, Finset.smul_sum] }
  let P : EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin r) :=
    { toFun := fun x => (x i, WithLp.toLp 2 fun j => x (i.succAbove j))
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
  refine ⟨LinearMap.toContinuousLinearMap J, LinearMap.toContinuousLinearMap P, fun x => ?_, ?_⟩
  · change x i • EuclideanSpace.single i (1 : ℝ)
      + ∑ j, x (i.succAbove j) • EuclideanSpace.single (i.succAbove j) (1 : ℝ) = x
    conv_rhs => rw [eq_sum_single x, Fin.sum_univ_succAbove _ i]
  · change (1 : ℝ) • EuclideanSpace.single i (1 : ℝ)
      + ∑ j, (0 : EuclideanSpace ℝ (Fin r)) j • EuclideanSpace.single (i.succAbove j) (1 : ℝ) = _
    simp

/-- **The regular case.** If the theorem holds in dimension `r`, then in dimension `r + 1` the times
with a witness at which one spatial derivative `D_a L` vanishes and `∂_i D_a L` does not vanish form
a null set: near such a witness the zeros of `D_a L` are a graph over the other `r` coordinates. -/
private lemma volume_regular {r : ℕ}
    (ih : ∀ U : Set (ℝ × EuclideanSpace ℝ (Fin r)), IsOpen U →
      ∀ F : ℝ × EuclideanSpace ℝ (Fin r) → ℝ, ContDiffOn ℝ ∞ F U → ∀ w₀ : ℝ → ℝ,
      volume {t : ℝ | DifferentiableAt ℝ w₀ t ∧ ∃ y, (t, y) ∈ U ∧
        (∀ v, fderiv ℝ F (t, y) (0, v) = 0) ∧ F (t, y) = w₀ t ∧
        fderiv ℝ F (t, y) (1, 0) ≠ deriv w₀ t} = 0)
    (W : Set (ℝ × EuclideanSpace ℝ (Fin (r + 1)))) (hW : IsOpen W)
    (L : ℝ × EuclideanSpace ℝ (Fin (r + 1)) → ℝ) (hL : ContDiffOn ℝ ∞ L W) (w₀ : ℝ → ℝ)
    (a : List (Fin (r + 1))) (i : Fin (r + 1)) :
    volume {t : ℝ | ∃ x, (t, x) ∈ {p : ℝ × EuclideanSpace ℝ (Fin (r + 1)) |
      DifferentiableAt ℝ w₀ p.1 ∧ p ∈ W ∧
      (sardSpatialWord L a p = 0 ∧ sardSpatialWord L (i :: a) p ≠ 0) ∧
      (∀ y, fderiv ℝ L p (0, y) = 0) ∧ L p = w₀ p.1 ∧
      fderiv ℝ L p (1, 0) ≠ deriv w₀ p.1}} = 0 := by
  refine volume_eq_zero_of_local_witness _ fun z hz => ?_
  obtain ⟨_, hzW, ⟨hz0, hz1⟩, _⟩ := hz
  obtain ⟨J, P, hJP, hJi⟩ := exists_split i
  have hD := sardSpatialWord_contDiffOn W hW L hL a
  -- the map that puts the coordinates together
  let G : (ℝ × EuclideanSpace ℝ (Fin r)) × ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin (r + 1)) :=
    ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin r))).comp
      (ContinuousLinearMap.fst ℝ (ℝ × EuclideanSpace ℝ (Fin r)) ℝ)).prod
    (J.comp ((ContinuousLinearMap.snd ℝ (ℝ × EuclideanSpace ℝ (Fin r)) ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin r))).comp
        (ContinuousLinearMap.fst ℝ (ℝ × EuclideanSpace ℝ (Fin r)) ℝ))))
  have hG : ∀ v, G v = (v.1.1, J (v.2, v.1.2)) := fun v => rfl
  -- the coordinates of a point
  let R : ℝ × EuclideanSpace ℝ (Fin (r + 1)) → (ℝ × EuclideanSpace ℝ (Fin r)) × ℝ :=
    fun p => ((p.1, (P p.2).2), (P p.2).1)
  have hR : Continuous R := by fun_prop
  have hGR : ∀ p, G (R p) = p := fun p => by
    rw [hG]
    exact Prod.ext rfl (hJP p.2)
  have hf : ∀ᶠ v in 𝓝 ((R z).1, (R z).2),
      ContDiffAt ℝ ∞ (fun v => sardSpatialWord L a (G v)) v := by
    have h1 : G ⁻¹' W ∈ 𝓝 (R z) :=
      G.continuous.continuousAt.preimage_mem_nhds (by rw [hGR]; exact hW.mem_nhds hzW)
    filter_upwards [h1] with v hv
    exact (hD.contDiffAt (hW.mem_nhds hv)).comp v G.contDiff.contDiffAt
  have hder : HasDerivAt (fun s => sardSpatialWord L a (G ((R z).1, s)))
      (sardSpatialWord L (i :: a) z) (R z).2 := by
    have h1 : HasDerivAt (fun s : ℝ => G ((R z).1, s)) (G (0, 1)) (R z).2 :=
      G.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    have h2 : G (0, 1) = (0, EuclideanSpace.single i 1) := by
      rw [hG]
      exact Prod.ext rfl hJi
    have h3 : HasFDerivAt (sardSpatialWord L a) (fderiv ℝ (sardSpatialWord L a) z)
        (G ((R z).1, (R z).2)) := by
      rw [show G ((R z).1, (R z).2) = z from hGR z]
      exact ((hD.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hzW)).hasFDerivAt
    rw [h2] at h1
    exact h3.comp_hasDerivAt _ h1
  obtain ⟨ξ, hξ, hξ0, hiff⟩ := exists_implicit_solution
    (fun v => sardSpatialWord L a (G v)) (R z).1 (R z).2 hf
    (by change sardSpatialWord L a (G (R z)) = 0; rw [hGR, hz0])
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hz1)) (by
      have h1 := hder.hasFDerivAt
      convert h1 using 1
      ext
      simp)
  -- the chart
  let Φ : ℝ × EuclideanSpace ℝ (Fin r) → ℝ × EuclideanSpace ℝ (Fin (r + 1)) := fun y => G (y, ξ y)
  have hΦW : ∀ᶠ y in 𝓝 (R z).1, Φ y ∈ W := by
    have h1 : ContinuousAt Φ (R z).1 :=
      G.continuous.continuousAt.comp (continuousAt_id.prodMk hξ.self_of_nhds.continuousAt)
    refine h1.preimage_mem_nhds (hW.mem_nhds ?_)
    change G ((R z).1, ξ (R z).1) ∈ W
    rw [hξ0]
    change G (R z) ∈ W
    rwa [hGR]
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (hξ.and hΦW)
  have hΦ : ∀ y ∈ U, ContDiffAt ℝ ∞ Φ y := fun y hy =>
    G.contDiff.contDiffAt.comp y (contDiffAt_id.prodMk (hU y hy).1)
  have hchart := volume_sard_rough_chart (r + 1) r W hW L hL w₀ U hUo Φ
    (fun y hy => (hΦ y hy).contDiffWithinAt) (fun y hy => (hU y hy).2) (fun y hy v => by
      have h1 : HasFDerivAt Φ (fderiv ℝ Φ y) y :=
        ((hΦ y hy).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun y => (Φ y).1)
          ((ContinuousLinearMap.fst ℝ ℝ _).comp (fderiv ℝ Φ y)) y :=
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (r + 1)))).hasFDerivAt
          (x := Φ y)).comp y h1
      have h3 : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin r) => y.1)
          (ContinuousLinearMap.fst ℝ ℝ _) y := hasFDerivAt_fst
      exact congrArg (fun T => T v) (h2.unique h3))
    (fun F hF => ih U hUo F hF w₀)
  have hV : ∀ᶠ p in 𝓝 z, (R p).1 ∈ U ∧
      (sardSpatialWord L a (G (R p)) = 0 ↔ (R p).2 = ξ (R p).1) := by
    have h1 : ∀ᶠ v in 𝓝 (R z), v.1 ∈ U :=
      continuousAt_fst.preimage_mem_nhds (hUo.mem_nhds hzU)
    exact hR.continuousAt.eventually (h1.and hiff)
  refine ⟨_, hV, measure_mono_null ?_ hchart⟩
  rintro t ⟨x, ⟨hwt, _, ⟨h0, _⟩, hcrit, heq, hne⟩, hUt, hit⟩
  have hs : (R (t, x)).2 = ξ (R (t, x)).1 := hit.1 (by rw [hGR]; exact h0)
  have hΦt : Φ (t, (P x).2) = (t, x) := by
    change G ((R (t, x)).1, ξ (R (t, x)).1) = (t, x)
    rw [← hs]
    exact hGR (t, x)
  exact ⟨hwt, (P x).2, hUt, by rwa [hΦt], by rwa [hΦt], by rwa [hΦt]⟩

/-- **Lemma 4.1.** Let `L (t, x)` be smooth on an open set `W` of `ℝ × ℝ^q`, and let `w₀` be a real
function. The set of all `t` at which `w₀` is differentiable and for which there is an `x` with
`∂L/∂x (t, x) = 0`, `L (t, x) = w₀ t` and `∂L/∂t (t, x) ≠ w₀' t` has measure zero. -/
theorem volume_sard_rough (q : ℕ) (W : Set (ℝ × EuclideanSpace ℝ (Fin q))) (hW : IsOpen W)
    (L : ℝ × EuclideanSpace ℝ (Fin q) → ℝ) (hL : ContDiffOn ℝ ∞ L W) (w₀ : ℝ → ℝ) :
    volume {t : ℝ | DifferentiableAt ℝ w₀ t ∧ ∃ x, (t, x) ∈ W ∧
      (∀ y, fderiv ℝ L (t, x) (0, y) = 0) ∧ L (t, x) = w₀ t ∧
      fderiv ℝ L (t, x) (1, 0) ≠ deriv w₀ t} = 0 := by
  induction q generalizing w₀ with
  | zero => exact volume_sard_rough_zero W hW L hL w₀
  | succ r ih =>
    have hA := measure_iUnion_null fun c : List (Fin (r + 1)) × Fin (r + 1) =>
      volume_regular (fun U hU F hF w => ih U hU F hF w) W hW L hL w₀ c.1 c.2
    refine measure_mono_null ?_ (measure_union_null hA (volume_flat W hW L hL w₀))
    rintro t ⟨hd, x, hx, hc, he, hn⟩
    rcases sard_word_zero_or_regular (fun a => sardSpatialWord L a (t, x))
      (fun i => sardSpatialWord_singleton L _ hc i) with ⟨a, i, _, h1, h2⟩ | h
    · exact Or.inl (mem_iUnion.2 ⟨(a, i), x, hd, hx, ⟨h1, h2⟩, hc, he, hn⟩)
    · exact Or.inr ⟨x, hd, hx, h, he, hn⟩

end DistinctAreas
