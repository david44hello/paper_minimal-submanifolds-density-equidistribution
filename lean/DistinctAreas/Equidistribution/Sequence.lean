/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# From a condition on all linear combinations to one sequence of indices

Let `x r p` be bounded sequences of real numbers and `w p > 0` weights. If no finite linear
combination of the sequences is eventually bounded below by a positive number, then there are
indices `P i → ∞` for which all weighted averages of the `x r (P i)` tend to zero.

The proof is a greedy choice. Fix positive coefficients `c r`, so small that the bilinear form
`⟨u, v⟩ = ∑ r, c r * (u r * v r)` converges on the compact box `K = {u | ∀ r, |u r| ≤ C r}`. By
compactness there is for every level `n` a finite set `F n` of indices `p > n` such that every
`u ∈ K` has some `p ∈ F n` with `⟨u, x p⟩ < 1 / (n + 1)`. If `S` is the weighted sum so far and `T`
the total weight so far, then `S / T ∈ K`, and the next index is taken from `F n` with
`⟨S / T, x p⟩ < 1 / (n + 1)`. The level `n` depends on `T` only, and it grows so slowly that the
weights on `F n` are at most `T / (n + 1)`. Then `⟨S, S⟩` increases in one step by at most
`2 / (n + 1)` times the increase of `T ^ 2`, and therefore `⟨S, S⟩ / T ^ 2` tends to zero.
-/

@[expose] public section

open scoped Topology
open Set Filter

namespace DistinctAreas

namespace Sequence2

/-- The coefficient of the coordinate `r` in the bilinear form `pair`. -/
noncomputable def coef (C : ℕ → ℝ) (r : ℕ) : ℝ := (1 / 2) ^ r / (C r ^ 2 + 1)

/-- The bilinear form `∑ r, c r * (u r * v r)` with the coefficients `coef C`. -/
noncomputable def pair (C u v : ℕ → ℝ) : ℝ := ∑' r, coef C r * (u r * v r)

lemma coef_pos (C : ℕ → ℝ) (r : ℕ) : 0 < coef C r := by
  unfold coef; positivity

lemma norm_coef_mul_le {C : ℕ → ℝ} {r : ℕ} {s t : ℝ} (hs : |s| ≤ C r) (ht : |t| ≤ C r) :
    ‖coef C r * (s * t)‖ ≤ (1 / 2) ^ r := by
  have hst : |s| * |t| ≤ C r * C r :=
    mul_le_mul hs ht (abs_nonneg t) ((abs_nonneg s).trans hs)
  have hcoef : coef C r * (C r ^ 2 + 1) = (1 / 2) ^ r := by
    unfold coef; field_simp
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (coef_pos C r), abs_mul, ← hcoef]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (coef_pos C r).le

lemma summable_pair {C u v : ℕ → ℝ} (hu : ∀ r, |u r| ≤ C r) (hv : ∀ r, |v r| ≤ C r) :
    Summable fun r => coef C r * (u r * v r) :=
  Summable.of_norm_bounded summable_geometric_two fun r => norm_coef_mul_le (hu r) (hv r)

lemma pair_le_two {C u v : ℕ → ℝ} (hu : ∀ r, |u r| ≤ C r) (hv : ∀ r, |v r| ≤ C r) :
    pair C u v ≤ 2 :=
  (le_abs_self _).trans
    (tsum_of_norm_bounded hasSum_geometric_two fun r => norm_coef_mul_le (hu r) (hv r))

lemma pair_self_nonneg (C u : ℕ → ℝ) : 0 ≤ pair C u u :=
  tsum_nonneg fun r => mul_nonneg (coef_pos C r).le (mul_self_nonneg _)

lemma coef_mul_sq_le_pair {C u : ℕ → ℝ} (hu : ∀ r, |u r| ≤ C r) (r : ℕ) :
    coef C r * (u r * u r) ≤ pair C u u :=
  (summable_pair hu hu).le_tsum r fun i _ => mul_nonneg (coef_pos C i).le (mul_self_nonneg _)

/-- `pair` is homogeneous of degree two on the diagonal. -/
lemma pair_smul (C u : ℕ → ℝ) (T : ℝ) :
    pair C (fun r => T * u r) (fun r => T * u r) = T ^ 2 * pair C u u := by
  unfold pair
  rw [← tsum_mul_left]
  exact tsum_congr fun r => by ring

/-- One step: the change of `⟨S, S⟩` when `a * y` is added to `S = T * u`. -/
lemma pair_add_le {C u y : ℕ → ℝ} {T a : ℝ} (hu : ∀ r, |u r| ≤ C r) (hy : ∀ r, |y r| ≤ C r) :
    pair C (fun r => T * u r + a * y r) (fun r => T * u r + a * y r) ≤
      pair C (fun r => T * u r) (fun r => T * u r) + 2 * a * T * pair C u y + 2 * a ^ 2 := by
  have hsum := (((summable_pair hu hu).hasSum.mul_left (T ^ 2)).add
    ((summable_pair hu hy).hasSum.mul_left (2 * a * T))).add
    ((summable_pair hy hy).hasSum.mul_left (a ^ 2))
  have heq : pair C (fun r => T * u r + a * y r) (fun r => T * u r + a * y r) =
      T ^ 2 * pair C u u + 2 * a * T * pair C u y + a ^ 2 * pair C y y := by
    unfold pair
    rw [← hsum.tsum_eq]
    exact tsum_congr fun r => by ring
  rw [heq, pair_smul]
  nlinarith [mul_le_mul_of_nonneg_left (pair_le_two hy hy) (sq_nonneg a)]

/-- The hypothesis on finite linear combinations gives the same for the infinite sum `pair`. -/
lemma exists_pair_lt {x : ℕ → ℕ → ℝ} {C : ℕ → ℝ} (hx : ∀ r p, |x r p| ≤ C r)
    (h : ∀ (R : ℕ) (a : Fin R → ℝ), ∀ ε > 0, ∀ j : ℕ, ∃ p, j ≤ p ∧ ∑ r, a r * x r p < ε)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) {u : ℕ → ℝ} (hu : ∀ r, |u r| ≤ C r) :
    ∃ p, n ≤ p ∧ pair C u (fun r => x r p) < ε := by
  obtain ⟨R, hR⟩ := ((tendsto_sum_nat_add fun r : ℕ => (1 / 2 : ℝ) ^ r).eventually_lt_const
    (half_pos hε)).exists
  obtain ⟨p, hnp, hp⟩ := h R (fun r => coef C r * u r) (ε / 2) (half_pos hε) n
  refine ⟨p, hnp, ?_⟩
  have hsum := summable_pair hu fun r => hx r p
  have htail : ∑' r, coef C (r + R) * (u (r + R) * x (r + R) p) ≤ ∑' r, (1 / 2 : ℝ) ^ (r + R) :=
    ((summable_nat_add_iff R).2 hsum).tsum_le_tsum
      (fun r => (le_abs_self _).trans (norm_coef_mul_le (hu _) (hx _ p)))
      ((summable_nat_add_iff R).2 summable_geometric_two)
  have hhead : ∑ r ∈ Finset.range R, coef C r * (u r * x r p) < ε / 2 := by
    rw [Finset.sum_range]
    simpa only [mul_assoc] using hp
  have hsplit := hsum.sum_add_tsum_nat_add R
  unfold pair
  linarith

/-- **Finitely many indices suffice** for all points of the box, by compactness. -/
lemma exists_finset {x : ℕ → ℕ → ℝ} {C : ℕ → ℝ} (hx : ∀ r p, |x r p| ≤ C r)
    (h : ∀ (R : ℕ) (a : Fin R → ℝ), ∀ ε > 0, ∀ j : ℕ, ∃ p, j ≤ p ∧ ∑ r, a r * x r p < ε)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ F : Finset ℕ, (∀ p ∈ F, n ≤ p) ∧
      ∀ u : ℕ → ℝ, (∀ r, |u r| ≤ C r) → ∃ p ∈ F, pair C u (fun r => x r p) < ε := by
  have hK : IsCompact {u : ℕ → ℝ | ∀ r, |u r| ≤ C r} := by
    have hbox : {u : ℕ → ℝ | ∀ r, |u r| ≤ C r} = Set.pi univ fun r => Icc (-C r) (C r) := by
      ext u
      simp only [Set.mem_ofPred_eq,Set.mem_pi, mem_univ, true_imp_iff, mem_Icc, abs_le]
    rw [hbox]
    exact isCompact_univ_pi fun r => isCompact_Icc
  have hcont : ∀ p, ContinuousOn (fun u : ℕ → ℝ => pair C u fun r => x r p)
      {u : ℕ → ℝ | ∀ r, |u r| ≤ C r} := fun p =>
    continuousOn_tsum (fun r => (by fun_prop : Continuous fun u : ℕ → ℝ =>
      coef C r * (u r * x r p)).continuousOn) summable_geometric_two
      fun r u hu => norm_coef_mul_le (hu r) (hx r p)
  choose! q hq using fun (u : ℕ → ℝ) (hu : ∀ r, |u r| ≤ C r) => exists_pair_lt hx h hε n hu
  obtain ⟨t, htK, ht⟩ := hK.elim_nhdsWithin_subcover
    (fun u => {v | pair C v (fun r => x r (q u)) < ε})
    fun u hu => (hcont (q u) u hu).eventually_lt_const (hq u hu).2
  refine ⟨t.image q, fun p hp => ?_, fun u hu => ?_⟩
  · obtain ⟨u, hut, rfl⟩ := Finset.mem_image.1 hp
    exact (hq u (htK u hut)).1
  · obtain ⟨v, hvt, hv⟩ := mem_iUnion₂.1 (ht hu)
    exact ⟨q v, Finset.mem_image_of_mem q hvt, hv⟩

/-- A level function that tends to infinity so slowly that `A (L T) ≤ T` for large `T`. -/
lemma exists_level (A : ℕ → ℝ) :
    ∃ L : ℝ → ℕ, Tendsto L atTop atTop ∧ (∀ᶠ T in atTop, A (L T) ≤ T) ∧ ∀ T, L T ≤ ⌈T⌉₊ := by
  classical
  refine ⟨fun T => Nat.findGreatest (fun n => A n ≤ T) ⌈T⌉₊, ?_, ?_, fun T => Nat.findGreatest_le _⟩
  · refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop (A N), eventually_ge_atTop (N : ℝ)] with T h1 h2
    exact Nat.le_findGreatest (Nat.cast_le.1 (h2.trans (Nat.le_ceil T))) h1
  · filter_upwards [eventually_ge_atTop (A 0)] with T h1
    exact Nat.findGreatest_spec (P := fun n => A n ≤ T) (Nat.zero_le _) h1

/-- A sequence whose next member is a given function of the weighted sums of the earlier members. -/
lemma exists_greedy (w : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (pick : (ℕ → ℝ) → ℝ → ℕ) :
    ∃ P : ℕ → ℕ, ∀ k, P k = pick (fun r => ∑ i ∈ Finset.range k, w (P i) * x r (P i))
      (∑ i ∈ Finset.range k, w (P i)) := by
  let next : (ℕ → ℝ) × ℝ → (ℕ → ℝ) × ℝ := fun s =>
    (fun r => s.1 r + w (pick s.1 s.2) * x r (pick s.1 s.2), s.2 + w (pick s.1 s.2))
  let st : ℕ → (ℕ → ℝ) × ℝ := fun k => next^[k] (fun _ => 0, 0)
  have hsucc : ∀ k, st (k + 1) = next (st k) := fun k => Function.iterate_succ_apply' next k _
  have hst : ∀ k, st k =
      (fun r => ∑ i ∈ Finset.range k, w (pick (st i).1 (st i).2) * x r (pick (st i).1 (st i).2),
        ∑ i ∈ Finset.range k, w (pick (st i).1 (st i).2)) := by
    intro k
    induction k with
    | zero => simp [st]
    | succ k ih =>
      rw [hsucc]
      simp only [Finset.sum_range_succ]
      refine Prod.ext (funext fun r => ?_) ?_
      · exact congrArg (· + w (pick (st k).1 (st k).2) * x r (pick (st k).1 (st k).2))
          (congrFun (congrArg Prod.fst ih) r)
      · exact congrArg (· + w (pick (st k).1 (st k).2)) (congrArg Prod.snd ih)
  exact ⟨fun k => pick (st k).1 (st k).2, fun k =>
    congrArg₂ pick (congrArg Prod.fst (hst k)) (congrArg Prod.snd (hst k))⟩

/-- If the increments of `a ≥ 0` are at most `ε k` times those of `b`, where `ε → 0` and `b`
increases to infinity, then `a / b` tends to zero. -/
lemma tendsto_div_zero {a b ε : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : Monotone b)
    (hb' : Tendsto b atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, a (k + 1) - a k ≤ ε k * (b (k + 1) - b k)) :
    Tendsto (fun k => a k / b k) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [hb'.eventually_gt_atTop 0] with k hk
    exact hc.trans_le (div_nonneg (ha k) hk.le)
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (hε.eventually_le_const (half_pos hc)))
    have key : ∀ k, N ≤ k → a k - c / 2 * b k ≤ a N - c / 2 * b N := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
        have h1 := (hN k hk).1
        have h2 := mul_le_mul_of_nonneg_right (hN k hk).2 (sub_nonneg.2 (hb (Nat.le_succ k)))
        simp only [Nat.succ_eq_add_one] at h2
        linarith
    filter_upwards [hb'.eventually_gt_atTop 0,
      hb'.eventually_gt_atTop ((a N - c / 2 * b N) / (c / 2)), eventually_ge_atTop N]
      with k h0 h1 hk
    rw [div_lt_iff₀ h0]
    have h2 := (div_lt_iff₀ (half_pos hc)).1 h1
    linarith [key k hk]

/-- Sums of positive numbers `w (P i)` tend to infinity, if indices `P i` belonging to bounded
partial sums stay in a finite set. -/
lemma tendsto_sum_atTop {w : ℕ → ℝ} {P : ℕ → ℕ} (hP : ∀ i, 0 < w (P i)) (G : ℝ → Finset ℕ)
    (hG : ∀ B k, ∑ i ∈ Finset.range k, w (P i) ≤ B → P k ∈ G B) :
    Tendsto (fun k => ∑ i ∈ Finset.range k, w (P i)) atTop atTop := by
  have hmono : Monotone fun k => ∑ i ∈ Finset.range k, w (P i) :=
    monotone_nat_of_le_succ fun k => by
      rw [Finset.sum_range_succ]; linarith [hP k]
  refine (tendsto_atTop_of_monotone hmono).resolve_right ?_
  rintro ⟨B, hB⟩
  have hmem : ∀ k, P k ∈ (G B).filter fun p => 0 < w p := fun k =>
    Finset.mem_filter.2 ⟨hG B k (hmono.ge_of_tendsto hB k), hP k⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ w ⟨P 0, hmem 0⟩
  have hdiff : Tendsto (fun k => w (P k)) atTop (𝓝 0) := by
    have := ((tendsto_add_atTop_iff_nat 1).2 hB).sub hB
    simpa [Finset.sum_range_succ] using this
  exact absurd (ge_of_tendsto' hdiff fun k => hmin _ (hmem k))
    (not_le.2 (Finset.mem_filter.1 hp).2)

/-- The weighted average of numbers of absolute value at most `c` has absolute value at most `c`. -/
lemma abs_average_le {v y : ℕ → ℝ} {c : ℝ} (hv : ∀ i, 0 < v i) (hy : ∀ i, |y i| ≤ c) (k : ℕ) :
    |(∑ i ∈ Finset.range k, v i * y i) / ∑ i ∈ Finset.range k, v i| ≤ c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hy 0)
  have hT : 0 ≤ ∑ i ∈ Finset.range k, v i := Finset.sum_nonneg fun i _ => (hv i).le
  rw [abs_div, abs_of_nonneg hT]
  refine div_le_of_le_mul₀ hT hc ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_pos (hv i), mul_comm c]
  exact mul_le_mul_of_nonneg_left (hy i) (hv i).le

/-- The greedy sequence, with all its properties: `L k` is the level of the step `k`. -/
lemma exists_sequence {w : ℕ → ℝ} (hw : ∀ p, 1 ≤ p → 0 < w p) {x : ℕ → ℕ → ℝ}
    {C : ℕ → ℝ} (hx : ∀ r p, |x r p| ≤ C r)
    (h : ∀ (R : ℕ) (a : Fin R → ℝ), ∀ ε > 0, ∀ j : ℕ, ∃ p, j ≤ p ∧ ∑ r, a r * x r p < ε) :
    ∃ (P L : ℕ → ℕ), Tendsto L atTop atTop ∧ (∀ k, L k + 1 ≤ P k) ∧
      Tendsto (fun k => ∑ i ∈ Finset.range k, w (P i)) atTop atTop ∧
      (∀ᶠ k in atTop, w (P k) ≤ 1 / ((L k : ℝ) + 1) * ∑ i ∈ Finset.range k, w (P i)) ∧
      ∀ k, pair C (fun r => (∑ i ∈ Finset.range k, w (P i) * x r (P i)) /
        ∑ i ∈ Finset.range k, w (P i)) (fun r => x r (P k)) < 1 / ((L k : ℝ) + 1) := by
  classical
  choose F hF hFu using fun n : ℕ =>
    exists_finset hx h (ε := 1 / ((n : ℝ) + 1)) (by positivity) (n + 1)
  have hbdd : ∀ n, ∃ W, ∀ p ∈ F n, w p ≤ W := fun n => by
    obtain ⟨W, hW⟩ := ((F n).image w).exists_le
    exact ⟨W, fun p hp => hW _ (Finset.mem_image_of_mem w hp)⟩
  choose W hW using hbdd
  obtain ⟨L, hL, hLA, hLceil⟩ := exists_level fun n => W n * ((n : ℝ) + 1)
  have hC : ∀ r, 0 ≤ C r := fun r => (abs_nonneg _).trans (hx r 0)
  have hpick : ∀ (s : ℕ → ℝ) (T : ℝ), ∃ p ∈ F (L T), (∀ r, |s r / T| ≤ C r) →
      pair C (fun r => s r / T) (fun r => x r p) < 1 / ((L T : ℝ) + 1) := by
    intro s T
    by_cases hs : ∀ r, |s r / T| ≤ C r
    · obtain ⟨p, hp, hlt⟩ := hFu (L T) _ hs
      exact ⟨p, hp, fun _ => hlt⟩
    · obtain ⟨p, hp, -⟩ := hFu (L T) (fun _ => 0) (by simpa using hC)
      exact ⟨p, hp, fun hs' => absurd hs' hs⟩
  choose pick hpickF hpick using hpick
  obtain ⟨P, hP⟩ := exists_greedy w x pick
  have hPF : ∀ k, P k ∈ F (L (∑ i ∈ Finset.range k, w (P i))) := fun k => by
    have := hpickF (fun r => ∑ i ∈ Finset.range k, w (P i) * x r (P i))
      (∑ i ∈ Finset.range k, w (P i))
    rwa [← hP k] at this
  have hwP : ∀ k, 0 < w (P k) := fun k => hw _ ((Nat.le_add_left 1 _).trans (hF _ _ (hPF k)))
  have hT : Tendsto (fun k => ∑ i ∈ Finset.range k, w (P i)) atTop atTop := by
    refine tendsto_sum_atTop hwP (fun B => (Finset.range (⌈B⌉₊ + 1)).biUnion F) fun B k hk => ?_
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2
      (Nat.lt_succ_of_le ((hLceil _).trans (Nat.ceil_mono hk))), hPF k⟩
  refine ⟨P, fun k => L (∑ i ∈ Finset.range k, w (P i)), hL.comp hT, fun k => hF _ _ (hPF k), hT,
    ?_, fun k => ?_⟩
  · filter_upwards [hT.eventually hLA] with k hk
    have hpos : (0 : ℝ) < (L (∑ i ∈ Finset.range k, w (P i)) : ℝ) + 1 := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_right (hW _ _ (hPF k)) hpos.le).trans hk
  · have := hpick (fun r => ∑ i ∈ Finset.range k, w (P i) * x r (P i))
      (∑ i ∈ Finset.range k, w (P i))
      fun r => abs_average_le hwP (fun i => hx r (P i)) k
    rwa [← hP k] at this

end Sequence2

open Sequence2 in
/-- **One sequence of indices.** Let `|x r p| ≤ C r` and `w p > 0` for `p ≥ 1`. Assume that for
every finite linear combination, every `ε > 0` and every `j` there is an index `p ≥ j` at which the
combination is smaller than `ε`. Then there are `P i ≥ 1` with `P i → ∞` such that for every `r` the
averages of `x r (P 0), ..., x r (P (q - 1))` with the weights `w (P i)` tend to zero. -/
theorem exists_averaging_sequence {w : ℕ → ℝ} (hw : ∀ p, 1 ≤ p → 0 < w p) {x : ℕ → ℕ → ℝ}
    {C : ℕ → ℝ} (hx : ∀ r p, |x r p| ≤ C r)
    (h : ∀ (R : ℕ) (a : Fin R → ℝ), ∀ ε > 0, ∀ j : ℕ, ∃ p, j ≤ p ∧ ∑ r, a r * x r p < ε) :
    ∃ P : ℕ → ℕ, (∀ i, 1 ≤ P i) ∧ Tendsto P atTop atTop ∧
      ∀ r, Tendsto (fun q : ℕ => (∑ i ∈ Finset.range q, w (P i) * x r (P i)) /
        ∑ i ∈ Finset.range q, w (P i)) atTop (𝓝 0) := by
  obtain ⟨P, L, hL, hLP, hT, hwT, hpair⟩ := exists_sequence hw hx h
  have hP1 : ∀ i, 1 ≤ P i := fun i => (Nat.le_add_left 1 _).trans (hLP i)
  refine ⟨P, hP1, tendsto_atTop_mono (fun k => (Nat.le_succ _).trans (hLP k)) hL, ?_⟩
  have hwP : ∀ k, 0 < w (P k) := fun k => hw _ (hP1 k)
  set T : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, w (P i) with hTdef
  set u : ℕ → ℕ → ℝ := fun k r => (∑ i ∈ Finset.range k, w (P i) * x r (P i)) / T k with hudef
  have hu : ∀ k r, |u k r| ≤ C r := fun k r => abs_average_le hwP (fun i => hx r (P i)) k
  have hT0 : ∀ k, 0 ≤ T k := fun k => Finset.sum_nonneg fun i _ => (hwP i).le
  have hTs : ∀ k, T (k + 1) = T k + w (P k) := fun k => Finset.sum_range_succ _ k
  have hS : ∀ k r, T k * u k r = ∑ i ∈ Finset.range k, w (P i) * x r (P i) := by
    intro k r
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [hTdef]
    · have hpos : 0 < T k := Finset.sum_pos (fun i _ => hwP i) (Finset.nonempty_range_iff.2 hk.ne')
      exact mul_div_cancel₀ _ hpos.ne'
  have hSs : ∀ k, (fun r => T (k + 1) * u (k + 1) r) =
      fun r => T k * u k r + w (P k) * x r (P k) := fun k => funext fun r => by
    rw [hS, hS, Finset.sum_range_succ]
  -- the quotient of the two quadratic quantities tends to zero
  have hlim : Tendsto (fun k => pair C (fun r => T k * u k r) (fun r => T k * u k r) / T k ^ 2)
      atTop (𝓝 0) := by
    have hε : Tendsto (fun k => 2 * (1 / ((L k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hL).const_mul 2
    refine tendsto_div_zero (fun k => pair_self_nonneg _ _) ?_
      ((tendsto_pow_atTop two_ne_zero).comp hT) hε ?_
    · refine monotone_nat_of_le_succ fun k => ?_
      exact pow_le_pow_left₀ (hT0 k) (by rw [hTs]; linarith [hwP k]) 2
    · filter_upwards [hwT] with k hk
      have h1 := pair_add_le (T := T k) (a := w (P k)) (hu k) fun r => hx r (P k)
      have h2 := hpair k
      have h3 : 0 < 1 / ((L k : ℝ) + 1) := by positivity
      rw [hSs, hTs]
      set e : ℝ := 1 / ((L k : ℝ) + 1)
      have h4 : w (P k) * T k * pair C (u k) (fun r => x r (P k)) ≤ w (P k) * T k * e :=
        mul_le_mul_of_nonneg_left h2.le (mul_nonneg (hwP k).le (hT0 k))
      have h5 : w (P k) * w (P k) ≤ w (P k) * (e * T k) :=
        mul_le_mul_of_nonneg_left hk (hwP k).le
      have h6 : 0 ≤ e * w (P k) ^ 2 := by positivity
      nlinarith
  intro r
  have hsq : Tendsto (fun k => √((coef C r)⁻¹ *
      (pair C (fun r => T k * u k r) (fun r => T k * u k r) / T k ^ 2))) atTop (𝓝 0) := by
    simpa using (hlim.const_mul (coef C r)⁻¹).sqrt
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [hT.eventually_gt_atTop 0] with k hk
  refine Real.abs_le_sqrt ?_
  have hk' : T k ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hk)
  rw [pair_smul, mul_div_cancel_left₀ _ hk', inv_mul_eq_div, le_div_iff₀ (coef_pos C r)]
  have := coef_mul_sq_le_pair (hu k) r
  change u k r ^ 2 * coef C r ≤ _
  linarith

end DistinctAreas
