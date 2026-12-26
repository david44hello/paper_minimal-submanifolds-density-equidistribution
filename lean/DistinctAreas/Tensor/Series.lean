/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Tensor.Rep

/-!
# Random series and smooth paths

For a space of smooth objects with the `C^∞` topology: it is a second countable topological vector
space, a series of objects with summable seminorms has a sum, every sequence has a random series,
smooth paths are continuous, and a convergent sequence has a fast subsequence on a smooth path.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

namespace IsRep

variable {n : ℕ} {M : ClosedManifold n} {S F : Type} [AddCommGroup S] [Module ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {rep : S → M → Eu n → F} (h : IsRep rep)

include h

section Topology

variable [t : TopologicalSpace S] (ht : t = smoothTopology rep)

include ht

theorem isTopologicalAddGroup : IsTopologicalAddGroup S := by
  obtain ⟨Q, -, -, hw, -⟩ := h.exists_seminorms
  rw [← ht] at hw
  exact hw.isTopologicalAddGroup

theorem continuousSMul : ContinuousSMul ℝ S := by
  obtain ⟨Q, -, -, hw, -⟩ := h.exists_seminorms
  rw [← ht] at hw
  exact hw.continuousSMul

theorem secondCountable : SecondCountableTopology S := by
  subst ht
  obtain ⟨Q, -, -, -, hc⟩ := h.exists_seminorms
  exact hc

omit [FiniteDimensional ℝ F] in
/-- Convergence in the `C^∞` topology in terms of the derivatives in charts. -/
theorem tendsto_nhds_iff {α : Type*} {f : α → S} {l : Filter α} {s : S} :
    Tendsto f l (𝓝 s) ↔
      ∀ (p : M) (j : ℕ), ∀ L ⊆ (chartAt (Eu n) p).target, IsCompact L → ∀ ε > 0,
        ∀ᶠ a in l, ∀ y ∈ L, ‖iteratedFDeriv ℝ j (rep (f a - s) p) y‖ < ε := by
  subst ht
  exact h.tendsto_iff

omit [FiniteDimensional ℝ F] in
/-- Smooth paths are continuous in the `C^∞` topology. -/
theorem continuous_path {γ : ℝ → S} (hγ : IsRepPath rep γ) : Continuous γ := by
  rw [continuous_iff_continuousAt]
  intro t₀
  refine (h.tendsto_nhds_iff ht).2 fun p j L hL hLc ε hε => ?_
  have h1 := tendstoUniformlyOn_iteratedFDeriv (chartAt (Eu n) p).open_target (hγ p) hLc hL j t₀
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 ε hε] with r hr y hy
  rw [h.iteratedFDeriv_sub _ _ (hL hy), ← dist_eq_norm, dist_comm]
  exact hr y hy

end Topology

/-- The sum of a series of objects with summable seminorms and smooth coefficients is a smooth
path. -/
theorem exists_sum_path {Q : ℕ → Seminorm ℝ S}
    (hQ : ∀ (p : M) (l : ℕ), ∀ L ⊆ (chartAt (Eu n) p).target, IsCompact L →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ∀ y ∈ L, ∀ m, l ≤ m → ‖iteratedFDeriv ℝ l (rep s p) y‖ ≤ C * Q m s)
    {a : ℕ → ℝ → ℝ} (ha : ∀ j, ContDiff ℝ ∞ (a j)) (κ : ℕ → S) {A : ℕ → ℕ → ℝ}
    (hA : ∀ k j, ∀ i ≤ k, ∀ t, ‖iteratedFDeriv ℝ i (a j) t‖ ≤ A k j)
    (hsum : ∀ k, Summable fun j => A k j * Q k (κ j)) :
    ∃ γ : ℝ → S, IsRepPath rep γ ∧ ∀ t p, ∀ y ∈ (chartAt (Eu n) p).target,
      HasSum (fun j => a j t • rep (κ j) p y) (rep (γ t) p y) := by
  have hb : ∀ p, ∀ K ⊆ (chartAt (Eu n) p).target, IsCompact K → ∀ k : ℕ, ∃ A' B : ℕ → ℝ,
      Summable (fun j => A' j * B j) ∧ ∀ j, 0 ≤ B j ∧ ∀ i ≤ k,
        (∀ t, ‖iteratedFDeriv ℝ i (a j) t‖ ≤ A' j) ∧
        ∀ y ∈ K, ‖iteratedFDeriv ℝ i (rep (κ j) p) y‖ ≤ B j := by
    intro p K hK hKc k
    choose C hC hCb using fun l => hQ p l K hK hKc
    have hC' : 0 ≤ ∑ i ∈ Finset.range (k + 1), C i := Finset.sum_nonneg fun i _ => hC i
    refine ⟨A k, fun j => (∑ i ∈ Finset.range (k + 1), C i) * Q k (κ j), ?_, fun j =>
      ⟨mul_nonneg hC' (apply_nonneg _ _), fun i hi => ⟨hA k j i hi, fun y hy => ?_⟩⟩⟩
    · refine ((hsum k).mul_left (∑ i ∈ Finset.range (k + 1), C i)).congr fun j => ?_
      ring
    · refine (hCb i (κ j) y hy k hi).trans (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _))
      exact Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range.2 (by omega))
  have hs : ∀ t p, ∀ y ∈ (chartAt (Eu n) p).target, Summable fun j => a j t • rep (κ j) p y := by
    intro t p y hy
    obtain ⟨A', B, hAB, hB⟩ := hb p {y} (by simpa using hy) isCompact_singleton 0
    refine Summable.of_norm_bounded hAB fun j => ?_
    have h1 := ((hB j).2 0 le_rfl).1 t
    have h2 := ((hB j).2 0 le_rfl).2 y rfl
    rw [norm_iteratedFDeriv_zero] at h1 h2
    rw [norm_smul]
    have h3 := (norm_nonneg _).trans h1
    gcongr
  have hc : ∀ p, ContDiffOn ℝ ∞ (fun z : ℝ × Eu n => ∑' j, a j z.1 • rep (κ j) p z.2)
      (univ ×ˢ (chartAt (Eu n) p).target) := fun p =>
    have := FiniteDimensional.complete ℝ F
    contDiffOn_tsum_smul (chartAt (Eu n) p).open_target ha (fun j => h.smooth (κ j) p) (hb p)
  obtain ⟨γ, hγ⟩ := h.sum a κ hs hc
  refine ⟨γ, fun p => (hc p).congr fun z hz => hγ z.1 p z.2 hz.2, fun t p y hy => ?_⟩
  rw [hγ t p y hy]
  exact (hs t p y hy).hasSum

omit h [FiniteDimensional ℝ F] in
/-- A sequence that is eventually bounded by `2^{-j}` is summable. -/
theorem summable_of_eventually_le {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) {k : ℕ}
    (hk : ∀ j, k ≤ j → f j ≤ (1 / 2) ^ j) : Summable f := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun j => (1 / 2 : ℝ) ^ j)
    summable_geometric_two ?_
  filter_upwards [eventually_ge_atTop k] with j hj
  rw [Real.norm_of_nonneg (hf j)]
  exact hk j hj

/-- **Random series.** Every sequence of objects has a random series. -/
theorem hasRandomSeries [t : TopologicalSpace S] (ht : t = smoothTopology rep) (κ : ℕ → S) :
    HasRandomSeries κ := by
  obtain ⟨Q, hmono, hQ, -, -⟩ := h.exists_seminorms
  let c : ℕ → ℝ := fun j => (1 / 2) ^ j / (1 + Q j (κ j))
  have hq : ∀ k s, 0 ≤ Q k s := fun k s => apply_nonneg _ _
  have hc : ∀ j, 0 < c j := fun j => div_pos (by positivity) (by linarith [hq j (κ j)])
  have hsum : ∀ k, Summable fun j => c j * Q k (κ j) := by
    intro k
    refine summable_of_eventually_le (fun j => mul_nonneg (hc j).le (hq _ _)) (k := k)
      fun j hj => ?_
    have h1 : Q k (κ j) ≤ 1 + Q j (κ j) := by linarith [hmono hj (κ j)]
    calc c j * Q k (κ j) ≤ c j * (1 + Q j (κ j)) := mul_le_mul_of_nonneg_left h1 (hc j).le
      _ = (1 / 2) ^ j := div_mul_cancel₀ _ (by linarith [hq j (κ j)])
  have hex : ∀ w : Cube, ∃ s : S, ∀ p, ∀ y ∈ (chartAt (Eu n) p).target,
      HasSum (fun j => (c j * (w j : ℝ)) • rep (κ j) p y) (rep s p y) := by
    intro w
    have hw : ∀ j, ‖c j * (w j : ℝ)‖ ≤ c j := by
      intro j
      rw [Real.norm_of_nonneg (mul_nonneg (hc j).le (w j).2.1)]
      exact mul_le_of_le_one_right (hc j).le (w j).2.2
    have hA : ∀ k j : ℕ, ∀ i ≤ k, ∀ t : ℝ,
        ‖iteratedFDeriv ℝ i (fun _ : ℝ => c j * (w j : ℝ)) t‖ ≤ c j := by
      intro k j i _ t
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [norm_iteratedFDeriv_zero]
        exact hw j
      · rw [iteratedFDeriv_const_of_ne (by omega)]
        simpa using (hc j).le
    obtain ⟨γ, -, hγ⟩ := h.exists_sum_path hQ (a := fun j _ => c j * (w j : ℝ))
      (fun j => contDiff_const) κ (A := fun _ j => c j) hA hsum
    exact ⟨γ 0, hγ 0⟩
  choose T hT using hex
  refine ⟨c, T, ?_, fun j => (hc j).ne', fun j w s => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro w₀
    refine (h.tendsto_nhds_iff ht).2 fun p l L hL hLc ε hε => ?_
    obtain ⟨C, hC, hCb⟩ := hQ p l L hL hLc
    let G : Cube → ℝ := fun w => ∑' j, |(w j : ℝ) - w₀ j| * (c j * Q l (κ j))
    have hle : ∀ (w : Cube) j, |(w j : ℝ) - w₀ j| ≤ 1 := by
      intro w j
      rw [abs_le]
      constructor <;> linarith [(w j).2.1, (w j).2.2, (w₀ j).2.1, (w₀ j).2.2]
    have hterm : ∀ (k : ℕ) (w : Cube) j,
        |(w j : ℝ) - w₀ j| * (c j * Q k (κ j)) ≤ c j * Q k (κ j) := fun k w j =>
      mul_le_of_le_one_left (mul_nonneg (hc j).le (hq _ _)) (hle w j)
    have hnn : ∀ (k : ℕ) (w : Cube) j, 0 ≤ |(w j : ℝ) - w₀ j| * (c j * Q k (κ j)) :=
      fun k w j => mul_nonneg (abs_nonneg _) (mul_nonneg (hc j).le (hq _ _))
    have hG : Continuous G := by
      refine continuous_tsum (fun j => ?_) (hsum l) fun j w => ?_
      · have h1 : Continuous fun w : Cube => (w j : ℝ) :=
          continuous_subtype_val.comp (continuous_apply j)
        exact ((h1.sub continuous_const).abs).mul continuous_const
      · rw [Real.norm_of_nonneg (hnn l w j)]
        exact hterm l w j
    have hG0 : G w₀ = 0 := by simp [G]
    have hev : ∀ᶠ w in 𝓝 w₀, G w < ε / (C + 1) := by
      have h1 := hG.tendsto w₀
      rw [hG0] at h1
      exact h1.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev] with w hw y hy
    let H : ℕ → Eu n → F := fun j => rep ((c j * ((w j : ℝ) - w₀ j)) • κ j) p
    have hHn : ∀ (i j : ℕ), ∀ y ∈ (chartAt (Eu n) p).target, ‖iteratedFDeriv ℝ i (H j) y‖ =
        c j * |(w j : ℝ) - w₀ j| * ‖iteratedFDeriv ℝ i (rep (κ j) p) y‖ := by
      intro i j y hy
      change ‖iteratedFDeriv ℝ i (rep ((c j * ((w j : ℝ) - w₀ j)) • κ j) p) y‖ = _
      rw [h.iteratedFDeriv_smul _ _ hy, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hc j)]
    have hrep : ∀ z ∈ (chartAt (Eu n) p).target, rep (T w - T w₀) p z = ∑' j, H j z := by
      intro z hz
      rw [h.sub, ← ((hT w p z hz).sub (hT w₀ p z hz)).tsum_eq]
      refine tsum_congr fun j => ?_
      rw [← sub_smul, ← mul_sub]
      exact (h.smul _ _ _ _).symm
    have hev2 : rep (T w - T w₀) p =ᶠ[𝓝 y] fun z => ∑' j, H j z := by
      filter_upwards [(chartAt (Eu n) p).open_target.mem_nhds (hL hy)] with z hz
      exact hrep z hz
    rw [(hev2.iteratedFDeriv ℝ l).eq_of_nhds]
    have := FiniteDimensional.complete ℝ F
    have hfin : ‖iteratedFDeriv ℝ l (fun z => ∑' j, H j z) y‖ ≤
        ∑' j, C * (|(w j : ℝ) - w₀ j| * (c j * Q l (κ j))) := by
      refine norm_iteratedFDeriv_tsum_le (chartAt (Eu n) p).open_target
        (fun j => h.smooth _ p) (fun K hK hKc k => ?_) (hL hy) l ?_ fun j => ?_
      · choose C' hC' hCb' using fun l => hQ p l K hK hKc
        refine ⟨fun j => (∑ i ∈ Finset.range (k + 1), C' i) *
          (|(w j : ℝ) - w₀ j| * (c j * Q k (κ j))), ?_, fun j => ⟨?_, fun i hi z hz => ?_⟩⟩
        · exact (Summable.of_nonneg_of_le (hnn k w) (hterm k w) (hsum k)).mul_left _
        · exact mul_nonneg (Finset.sum_nonneg fun i _ => hC' i) (hnn k w j)
        · rw [hHn i j z (hK hz)]
          have h1 := hCb' i (κ j) z hz k hi
          have h2 : C' i ≤ ∑ i ∈ Finset.range (k + 1), C' i :=
            Finset.single_le_sum (fun i _ => hC' i) (Finset.mem_range.2 (by omega))
          have h3 : ‖iteratedFDeriv ℝ i (rep (κ j) p) z‖ ≤
              (∑ i ∈ Finset.range (k + 1), C' i) * Q k (κ j) :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (hq _ _))
          calc c j * |(w j : ℝ) - w₀ j| * ‖iteratedFDeriv ℝ i (rep (κ j) p) z‖
              ≤ c j * |(w j : ℝ) - w₀ j| * ((∑ i ∈ Finset.range (k + 1), C' i) * Q k (κ j)) :=
                mul_le_mul_of_nonneg_left h3 (mul_nonneg (hc j).le (abs_nonneg _))
            _ = _ := by ring
      · exact (Summable.of_nonneg_of_le (hnn l w) (hterm l w) (hsum l)).mul_left _
      · rw [hHn l j y (hL hy)]
        calc c j * |(w j : ℝ) - w₀ j| * ‖iteratedFDeriv ℝ l (rep (κ j) p) y‖
            ≤ c j * |(w j : ℝ) - w₀ j| * (C * Q l (κ j)) :=
              mul_le_mul_of_nonneg_left (hCb (κ j) y hy l le_rfl)
                (mul_nonneg (hc j).le (abs_nonneg _))
          _ = _ := by ring
    rw [tsum_mul_left] at hfin
    have h4 : 0 ≤ G w := tsum_nonneg fun j => hnn l w j
    have h5 : (C + 1) * G w < ε := by
      rw [lt_div_iff₀ (by positivity)] at hw
      linarith
    refine hfin.trans_lt ?_
    change C * G w < ε
    linarith
  · refine h.ext _ _ fun p y hy => ?_
    have h1 := hT (Function.update w j s) p y hy
    have h2 := (hT (Function.update w j 0) p y hy).add
      (hasSum_ite_eq j ((c j * (s : ℝ)) • rep (κ j) p y))
    rw [h.add, h.smul]
    refine h1.unique (h2.congr_fun fun i => ?_)
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

/-- **Curve lemma.** Every subsequence of a convergent sequence that runs fast enough lies on a
smooth path, at the times `2^{-j}`, with the limit at the time `0`. -/
theorem exists_path [t : TopologicalSpace S] (ht : t = smoothTopology rep) {s : ℕ → S} {g : S}
    (hs : Tendsto s atTop (𝓝 g)) :
    ∃ ν : ℕ → ℕ, ∀ φ : ℕ → ℕ, (∀ j, ν j ≤ φ j) →
      ∃ γ : ℝ → S, IsRepPath rep γ ∧ (∀ j, γ ((1 / 2) ^ j) = s (φ j)) ∧ γ 0 = g := by
  obtain ⟨Q, hmono, hQ, hw, -⟩ := h.exists_seminorms
  rw [← ht] at hw
  have hq : ∀ k s, 0 ≤ Q k s := fun k s => apply_nonneg _ _
  have hp : ∀ j : ℕ, 0 < (1 / 2 : ℝ) ^ j := fun j => by positivity
  let η : ∀ j : ℕ, ContDiffBump ((1 / 2 : ℝ) ^ j) := fun j =>
    ⟨(1 / 2) ^ j / 4, (1 / 2) ^ j / 2, by linarith [hp j], by linarith [hp j]⟩
  have hη1 : ∀ j, η j ((1 / 2) ^ j) = 1 := fun j =>
    (η j).one_of_mem_closedBall (Metric.mem_closedBall_self (η j).rIn_pos.le)
  have hη2 : ∀ i j, i ≠ j → η j ((1 / 2) ^ i) = 0 := by
    intro i j hij
    refine (η j).zero_of_le_dist ?_
    change (1 / 2 : ℝ) ^ j / 2 ≤ |(1 / 2) ^ i - (1 / 2) ^ j|
    rcases lt_or_gt_of_ne hij with h1 | h1
    · have h2 : (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ (i + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
      rw [pow_succ] at h2
      refine le_trans ?_ (le_abs_self _)
      linarith [hp j]
    · have h2 : (1 / 2 : ℝ) ^ i ≤ (1 / 2) ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
      rw [pow_succ] at h2
      refine le_trans ?_ (neg_le_abs _)
      linarith [hp j]
  have hη0 : ∀ j, η j 0 = 0 := by
    intro j
    refine (η j).zero_of_le_dist ?_
    change (1 / 2 : ℝ) ^ j / 2 ≤ |0 - (1 / 2) ^ j|
    rw [zero_sub, abs_neg, abs_of_pos (hp j)]
    linarith [hp j]
  have hηs : ∀ j, ContDiff ℝ ∞ (η j) := fun j => (η j).contDiff
  have hbd : ∀ i j : ℕ, ∃ A, ∀ t, ‖iteratedFDeriv ℝ i (η j) t‖ ≤ A := fun i j =>
    ((hηs j).continuous_iteratedFDeriv (natCast_le_infty _)).bounded_above_of_compact_support
      ((η j).hasCompactSupport.iteratedFDeriv i)
  choose A₀ hA₀ using hbd
  have hA₀n : ∀ i j, 0 ≤ A₀ i j := fun i j => (norm_nonneg _).trans (hA₀ i j 0)
  let A : ℕ → ℕ → ℝ := fun k j => ∑ i ∈ Finset.range (k + 1), A₀ i j
  have hAn : ∀ k j, 0 ≤ A k j := fun k j => Finset.sum_nonneg fun i _ => hA₀n i j
  have hA : ∀ k j, ∀ i ≤ k, ∀ t, ‖iteratedFDeriv ℝ i (η j) t‖ ≤ A k j := fun k j i hi t =>
    (hA₀ i j t).trans (Finset.single_le_sum (f := fun i => A₀ i j) (fun i _ => hA₀n i j)
      (Finset.mem_range.2 (by omega)))
  have hAm : ∀ k j, k ≤ j → A k j ≤ A j j := fun k j hkj =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => hA₀n i j
  have hν : ∀ j : ℕ, ∃ N, ∀ i, N ≤ i → Q j (s i - g) < (1 / 2) ^ j / (1 + A j j) := fun j =>
    (hw.tendsto_nhds_atTop s g).1 hs j _ (div_pos (hp j) (by linarith [hAn j j]))
  choose ν hν using hν
  refine ⟨ν, fun φ hφ => ?_⟩
  obtain ⟨σ, hσ, hσs⟩ := h.exists_sum_path hQ (a := fun j => η j) hηs (fun j => s (φ j) - g) hA
    fun k => by
      refine summable_of_eventually_le (fun j => mul_nonneg (hAn k j) (hq _ _)) (k := k)
        fun j hj => ?_
      have h1 := hν j (φ j) (hφ j)
      rw [lt_div_iff₀ (by linarith [hAn j j])] at h1
      calc A k j * Q k (s (φ j) - g) ≤ (1 + A j j) * Q j (s (φ j) - g) :=
            mul_le_mul (by linarith [hAm k j hj]) (hmono hj _) (hq _ _) (by linarith [hAn j j])
        _ ≤ (1 / 2) ^ j := by linarith
  refine ⟨fun t => g + σ t, fun p => ?_, fun i => ?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × Eu n => rep g p z.2)
        (univ ×ˢ (chartAt (Eu n) p).target) :=
      (h.smooth g p).comp contDiffOn_snd fun z hz => hz.2
    exact (h1.add (hσ p)).congr fun z _ => h.add _ _ _ _
  · refine h.ext _ _ fun p y hy => ?_
    have h1 := hσs ((1 / 2) ^ i) p y hy
    have h2 := hasSum_single (f := fun j => η j ((1 / 2) ^ i) • rep (s (φ j) - g) p y) i
      fun j hj => by simp only [hη2 i j (Ne.symm hj), zero_smul]
    rw [h.add, h1.unique h2, hη1, one_smul, h.sub, add_sub_cancel]
  · refine h.ext _ _ fun p y hy => ?_
    have h1 := hσs 0 p y hy
    simp only [hη0, zero_smul] at h1
    rw [h.add, h1.unique hasSum_zero, add_zero]

end IsRep

end DistinctAreas
