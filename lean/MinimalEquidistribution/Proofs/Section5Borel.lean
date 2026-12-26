/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.Section3
public import DistinctAreas.Equidistribution.Sequence
public import DistinctAreas.Tensor.Topology

/-!
# Section 5 (Part 1): Borelness of `\mathcal G`, Averaged Equidistribution (Lemma 5.1),
Weight Equidistribution, and Density (Corollary 1.3)

We prove:
* **`isBorel_equidistGoodSet` (Lemma 5.1, part 1):** `\mathcal G = equidistGoodSet m lam κ` is a
  Borel subset of `SymTensor n M`. Using Carathéodory's theorem (`caratheodory_eu`) in `Eu R`, we
  characterize `\mathcal G` as a countable `⋂_{j,R,K} ⋃_l` of sets `approxGood j l R K` involving
  `(R + 1)`-term convex combinations of width realizers; each `approxGood j l R K` is relatively
  closed in `Met n M` by `Lemma 2.1 (C)` and `tendsto_mWidth`.
* **`equidist_of_mem_goodSet` (Lemma 5.1, part 2):** for every `g ∈ \mathcal G`, there exist
  `p_i → ∞` and `V_i ∈ \mathcal S_{p_i}^m(g)` satisfying averaged equidistribution `(1)`
  (`IsAveragedEquidistributed m g V`), via `DistinctAreas.exists_averaging_sequence` and
  `DistinctAreas.exists_dense_near`.
* **`isWeightEquidistributed_of_averaged` (Theorem 1.1, sentence 2):** averaged equidistribution
  for continuous symmetric `2`-tensors implies weak convergence of average weights
  (`IsWeightEquidistributed g V`), by testing on `k = φ • g`.
* **`dense_supports_of_weightEquidistributed` (Corollary 1.3):** weight equidistribution implies
  density of `⋃_i \operatorname{spt}\|V_i\|` in `M`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Helper lemmas for `normalizeVarifold`, `traceDiscrepancy`, and `discrepancy` -/

/-- `Plane.pt : Plane n M → M` is continuous. -/
theorem continuous_planePt : Continuous (Plane.pt : Plane n M → M) := by
  let A := canonicalAmbient M
  have h1 : Continuous (fun P : Plane n M => A.e.1 P.pt) :=
    continuous_fst.comp (continuous_planeEmbed A)
  have h3 : Continuous (fun P : Plane n M => A.ρ (A.e.1 P.pt)) :=
    A.smooth.continuousOn.comp_continuous h1 fun P => A.subset_O (A.range_subset ⟨P.pt, rfl⟩)
  simpa [A.retract] using h3

/-- Normalized varifold integral equals integral divided by real total mass. -/
theorem integral_normalizeVarifold {V : Measure (Plane n M)} (_hV0 : 0 < V univ)
    (_hVfin : V univ ≠ ⊤) (f : Plane n M → ℝ) :
    ∫ P, f P ∂(normalizeVarifold V) = (∫ P, f P ∂V) / V.real univ := by
  unfold normalizeVarifold
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div, measureReal_def]

/-- `traceDiscrepancy` on a normalized finite nonzero varifold. -/
theorem traceDiscrepancy_normalize_eq {g k : SymTensor n M} {V : Measure (Plane n M)}
    (hV0 : 0 < V univ) (hVfin : V univ ≠ ⊤) :
    traceDiscrepancy m g k (normalizeVarifold V) =
      (∫ P, planeTrace g k P ∂V) / V.real univ -
        (m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
          ∫ x, planeTrace g k ⟨x, ⊤⟩ ∂(areaMeasure g M id)) := by
  rw [traceDiscrepancy, integral_normalizeVarifold hV0 hVfin]

/-- `traceDiscrepancy` on a finite convex combination of normalized finite nonzero varifolds. -/
theorem traceDiscrepancy_convex_sum {g : SymTensor n M} (hg : g ∈ Met n M) (k : SymTensor n M)
    {L : ℕ} (V : Fin L → Measure (Plane n M)) (θ : Fin L → ℝ)
    (hV0 : ∀ a, 0 < (V a) univ) (hVfin : ∀ a, (V a) univ ≠ ⊤)
    (hθ0 : ∀ a, 0 ≤ θ a) (hθ1 : ∑ a, θ a = 1) :
    traceDiscrepancy m g k (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (V a)) =
      ∑ a, θ a * traceDiscrepancy m g k (normalizeVarifold (V a)) := by
  have hint_norm : ∀ a : Fin L, Integrable (planeTrace g k) (normalizeVarifold (V a)) := by
    intro a
    have : IsFiniteMeasure (V a) := ⟨(hVfin a).lt_top⟩
    have hfin_n : IsFiniteMeasure (normalizeVarifold (V a)) := by
      refine ⟨?_⟩
      unfold normalizeVarifold
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (hV0 a).ne' (hVfin a)]
      exact ENNReal.one_lt_top
    exact integrable_planeTrace hg (isUnit_planeGram_det hg) k (normalizeVarifold (V a))
  have hint_smul : ∀ a : Fin L,
      Integrable (planeTrace g k) (ENNReal.ofReal (θ a) • normalizeVarifold (V a)) :=
    fun a => (hint_norm a).smul_measure ENNReal.ofReal_ne_top
  have hsum_int :
      ∫ P, planeTrace g k P ∂(∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (V a)) =
        ∑ a, θ a * ∫ P, planeTrace g k P ∂(normalizeVarifold (V a)) := by
    rw [integral_finsetSum_measure (fun a _ => hint_smul a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hθ0 a), smul_eq_mul]
  unfold traceDiscrepancy
  rw [hsum_int]
  set c : ℝ := (m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
    ∫ x, planeTrace g k ⟨x, ⊤⟩ ∂(areaMeasure g M id))
  calc (∑ a, θ a * ∫ P, planeTrace g k P ∂(normalizeVarifold (V a))) - c
      = (∑ a, θ a * ∫ P, planeTrace g k P ∂(normalizeVarifold (V a))) - (∑ a, θ a) * c := by
        rw [hθ1, one_mul]
    _ = ∑ a, θ a * ((∫ P, planeTrace g k P ∂(normalizeVarifold (V a))) - c) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring

/-- Summability of the series defining `discrepancy`. -/
theorem summable_discrepancy (κ : ℕ → SymTensor n M) (g : SymTensor n M)
    (μ : Measure (Plane n M)) :
    Summable fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) * min 1 |traceDiscrepancy m g (κ i) μ| := by
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _)))
    (fun i => mul_le_of_le_one_right (by positivity) (min_le_left _ _)) ?_
  have h1 : Summable fun i : ℕ => (1 / 2 : ℝ) ^ i := summable_geometric_two
  exact (h1.mul_left (1 / 2 : ℝ)).congr fun i => by ring

/-- Small `discrepancy` controls the first `R` trace discrepancies. -/
theorem abs_traceDiscrepancy_le_of_discrepancy {κ : ℕ → SymTensor n M} {g : SymTensor n M}
    {μ : Measure (Plane n M)} {R K : ℕ}
    (h : discrepancy m κ g μ < (1 / 2 : ℝ) ^ (R + 1) / ((K : ℝ) + 1)) (i : Fin R) :
    |traceDiscrepancy m g (κ i) μ| ≤ 1 / ((K : ℝ) + 1) := by
  have hterm : (1 / 2 : ℝ) ^ (i.1 + 1) * min 1 |traceDiscrepancy m g (κ i) μ| ≤
      discrepancy m κ g μ :=
    (summable_discrepancy (m := m) κ g μ).le_tsum i.1 fun j _ =>
      mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg _))
  have hpow : (1 / 2 : ℝ) ^ (R + 1) ≤ (1 / 2 : ℝ) ^ (i.1 + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpos_i : (0 : ℝ) < (1 / 2 : ℝ) ^ (i.1 + 1) := by positivity
  have hlt : (1 / 2 : ℝ) ^ (i.1 + 1) * min 1 |traceDiscrepancy m g (κ i) μ| <
      (1 / 2 : ℝ) ^ (i.1 + 1) * (1 / ((K : ℝ) + 1)) := by
    calc (1 / 2 : ℝ) ^ (i.1 + 1) * min 1 |traceDiscrepancy m g (κ i) μ|
        ≤ discrepancy m κ g μ := hterm
      _ < (1 / 2 : ℝ) ^ (R + 1) / ((K : ℝ) + 1) := h
      _ = (1 / 2 : ℝ) ^ (R + 1) * (1 / ((K : ℝ) + 1)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ (i.1 + 1) * (1 / ((K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
  have hmin : min 1 |traceDiscrepancy m g (κ i) μ| < 1 / ((K : ℝ) + 1) :=
    lt_of_mul_lt_mul_left hlt hpos_i.le
  have hk1 : 1 / ((K : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  by_cases hle1 : |traceDiscrepancy m g (κ i) μ| ≤ 1
  · rw [min_eq_right hle1] at hmin; exact hmin.le
  · push Not at hle1
    rw [min_eq_left hle1.le] at hmin
    linarith

/-- Uniform bound on the first `R` trace discrepancies bounds `discrepancy` by `ε + 2^{-R}`. -/
theorem discrepancy_le_of_bound {κ : ℕ → SymTensor n M} {g : SymTensor n M}
    {μ : Measure (Plane n M)} {R : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i : Fin R, |traceDiscrepancy m g (κ i) μ| ≤ ε) :
    discrepancy m κ g μ ≤ ε + (1 / 2 : ℝ) ^ R := by
  have hs := summable_discrepancy (m := m) κ g μ
  unfold discrepancy
  rw [← hs.sum_add_tsum_nat_add R]
  have hhead : ∑ i ∈ Finset.range R, (1 / 2 : ℝ) ^ (i + 1) *
      min 1 |traceDiscrepancy m g (κ i) μ| ≤ ε := by
    calc ∑ i ∈ Finset.range R, (1 / 2 : ℝ) ^ (i + 1) * min 1 |traceDiscrepancy m g (κ i) μ|
        ≤ ∑ i ∈ Finset.range R, (1 / 2 : ℝ) ^ (i + 1) * ε := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (min_le_right _ _).trans (h ⟨i, Finset.mem_range.1 hi⟩)
      _ = (∑ i ∈ Finset.range R, (1 / 2 : ℝ) ^ (i + 1)) * ε := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε
          have hsum1 : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) = 1 := by
            have h2 : ∑' i : ℕ, (1 / 2 : ℝ) ^ i = 2 := tsum_geometric_two
            calc ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)
                = ∑' i : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := by
                  refine tsum_congr fun i => by ring
              _ = (1 / 2 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := tsum_mul_left
              _ = 1 := by rw [h2]; norm_num
          have hsum_s : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) :=
            (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr fun i => by rw [pow_succ, mul_comm]
          exact (hsum_s.sum_le_tsum (Finset.range R) fun i _ => by positivity).trans_eq hsum1
      _ = ε := one_mul ε
  have htail : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + R + 1) * min 1 |traceDiscrepancy m g (κ (i + R)) μ| ≤
      (1 / 2 : ℝ) ^ R := by
    have hgeo : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (i + R + 1) := by
      refine (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ (R + 1))).congr fun i => ?_
      rw [← pow_add]; ring_nf
    calc ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + R + 1) * min 1 |traceDiscrepancy m g (κ (i + R)) μ|
        ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + R + 1) :=
          Summable.tsum_le_tsum (fun i => mul_le_of_le_one_right (by positivity) (min_le_left _ _))
            (hs.comp_injective (add_left_injective R)) hgeo
      _ = (1 / 2 : ℝ) ^ R * (1 / 2 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
          rw [← tsum_mul_left]
          refine tsum_congr fun i => by rw [pow_add, pow_add, pow_one]; ring
      _ = (1 / 2 : ℝ) ^ R := by rw [tsum_geometric_two]; ring
  linarith

/-! ### Part 1: Borelness of `equidistGoodSet m lam κ` (Lemma 5.1, first half) -/

/-- Auxiliary finite-dimensional closed approximation set `approxGood` for Borelness:
`(R + 1)`-term convex combinations of width realizers with `p_a ∈ [max 1 j, l]` and
`|τ_i| ≤ 1 / (K + 1)` for `i < R`. -/
def approxGood (m : ℕ) (lam : Cocycle (ZeroCycleComp m M) (n - m)) (κ : ℕ → SymTensor n M)
    (j l R K : ℕ) : Set (SymTensor n M) :=
  {g | ∃ hg : g ∈ Met n M,
    ∃ (p : Fin (R + 1) → ℕ) (V : Fin (R + 1) → Measure (Plane n M)) (θ : Fin (R + 1) → ℝ),
      (∀ a, j ≤ p a ∧ 1 ≤ p a ∧ p a ≤ l ∧ V a ∈ widthRealizerSet m lam (p a) g hg) ∧
      (∀ a, 0 ≤ θ a) ∧ (∑ a, θ a = 1) ∧
      ∀ i : Fin R,
        |∑ a, θ a * traceDiscrepancy m g (κ i) (normalizeVarifold (V a))| ≤ 1 / ((K : ℝ) + 1)}

/-- Simultaneous subsequence extraction for finitely many sequences of width realizers along
converging metrics `s ν → g`. -/
lemma exists_subseq_widthRealizers (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1)
    (hM : ConnectedSpace M) {lam : Cocycle (ZeroCycleComp m M) (n - m)}
    (hgen : IsWidthGenerator n m M lam) (hC : Lemma_2_1_C_Stmt (m := m) M)
    {s : ℕ → SymTensor n M} {g : SymTensor n M} (hs_met : ∀ ν, s ν ∈ Met n M)
    (hg : g ∈ Met n M) (hs : Tendsto s atTop (𝓝 g))
    {N : ℕ} (p : Fin N → ℕ) (hp : ∀ a, 1 ≤ p a)
    (V : ℕ → Fin N → Measure (Plane n M))
    (hV : ∀ ν a, V ν a ∈ widthRealizerSet m lam (p a) (s ν) (hs_met ν)) :
    ∃ (φ : ℕ → ℕ) (W : Fin N → Measure (Plane n M)), StrictMono φ ∧
      ∀ a, W a ∈ widthRealizerSet m lam (p a) g hg ∧
        VarifoldTendsto (fun ν => V (φ ν) a) (W a) := by
  induction N generalizing s with
  | zero =>
    exact ⟨id, Fin.elim0, strictMono_id, fun a => a.elim0⟩
  | succ N ih =>
    -- First extract a subsequence for `Fin.castSucc` indices `0, ..., N - 1`.
    obtain ⟨φ₁, W₁, hφ₁, hW₁⟩ := ih hs_met hs (fun a => p a.castSucc) (fun a => hp a.castSucc)
      (fun ν a => V ν a.castSucc) (fun ν a => hV ν a.castSucc)
    -- Next apply `Lemma 2.1 (C)` along `φ₁` for the last coordinate `Fin.last N`.
    let pL := p (Fin.last N)
    have hpL : 1 ≤ pL := hp (Fin.last N)
    have hw_pos : 0 < mWidth m lam g hg pL :=
      lt_of_lt_of_le (hgen.2 g hg).1 (mWidth_one_le g hg hpL)
    have hw_fin : mWidth m lam g hg pL ≠ ⊤ := (hgen.2 g hg).2 pL hpL
    have hw_real_pos : 0 < (mWidth m lam g hg pL).toReal := ENNReal.toReal_pos hw_pos.ne' hw_fin
    have htw : Tendsto (fun ν => (mWidth m lam (s (φ₁ ν)) (hs_met (φ₁ ν)) pL).toReal) atTop
        (𝓝 (mWidth m lam g hg pL).toReal) := by
      have h1 := tendsto_mWidth (lam := lam) (fun ν => hs_met (φ₁ ν)) hg
        (hs.comp hφ₁.tendsto_atTop) hw_fin
      exact (ENNReal.continuousAt_toReal hw_fin).tendsto.comp h1
    -- Eventually the widths lie in `[w/2, 2w]`.
    have hev : ∀ᶠ ν in atTop,
        (mWidth m lam g hg pL).toReal / 2 ≤
          (mWidth m lam (s (φ₁ ν)) (hs_met (φ₁ ν)) pL).toReal ∧
        (mWidth m lam (s (φ₁ ν)) (hs_met (φ₁ ν)) pL).toReal ≤
          2 * (mWidth m lam g hg pL).toReal := by
      have hlo := htw.eventually (Ioi_mem_nhds (by linarith : (mWidth m lam g hg pL).toReal / 2 < _))
      have hhi := htw.eventually (Iio_mem_nhds (by linarith : _ < 2 * (mWidth m lam g hg pL).toReal))
      filter_upwards [hlo, hhi] with ν h1 h2 using ⟨h1.le, h2.le⟩
    rw [eventually_atTop] at hev
    obtain ⟨M₀, hM₀⟩ := hev
    let ψ : ℕ → ℕ := fun ν => φ₁ (ν + M₀)
    have hψ : StrictMono ψ := hφ₁.comp fun a b hab => Nat.add_lt_add_right hab M₀
    have htw_ψ : Tendsto (fun ν => (mWidth m lam (s (ψ ν)) (hs_met (ψ ν)) pL).toReal) atTop
        (𝓝 (mWidth m lam g hg pL).toReal) :=
      htw.comp (tendsto_add_atTop_nat M₀)
    set w0 : ℝ := (mWidth m lam g hg pL).toReal
    have hw0_pos : 0 < w0 := hw_real_pos
    obtain ⟨φ₂, WL, hφ₂, hWL_adm, hWL_lim, hWL_mass⟩ :=
      hC h2 h1 hmn hM pL hpL (fun ν => s (ψ ν)) g (fun ν => hs_met (ψ ν)) hg
        (hs.comp hψ.tendsto_atTop) (fun ν => V (ψ ν) (Fin.last N))
        (w0 / 2) (2 * w0) (half_pos hw0_pos) (by linarith [hw0_pos]) fun ν => by
          have hmem := hV (ψ ν) (Fin.last N)
          have hfin : (V (ψ ν) (Fin.last N)) univ ≠ ⊤ := by
            rw [hmem.2]; exact (hgen.2 _ _).2 pL hpL
          have hreal : (V (ψ ν) (Fin.last N)).real univ =
              (mWidth m lam (s (ψ ν)) (hs_met (ψ ν)) pL).toReal := by
            rw [measureReal_def, hmem.2]
          refine ⟨hmem.1, hfin, ?_, ?_⟩
          · rw [hreal]; exact (hM₀ (ν + M₀) (Nat.le_add_left M₀ ν)).1
          · rw [hreal]; exact (hM₀ (ν + M₀) (Nat.le_add_left M₀ ν)).2
    have hWL_fin : WL univ ≠ ⊤ := (admissibleVarifolds_subset_IV hWL_adm).2.1.1
    have hWL_real : WL.real univ = (mWidth m lam g hg pL).toReal := by
      have h1 : Tendsto (fun ν => (V (ψ (φ₂ ν)) (Fin.last N)).real univ) atTop
          (𝓝 (mWidth m lam g hg pL).toReal) := by
        refine (htw_ψ.comp hφ₂.tendsto_atTop).congr fun ν => ?_
        rw [measureReal_def, (hV (ψ (φ₂ ν)) (Fin.last N)).2]
        rfl
      exact tendsto_nhds_unique hWL_mass h1
    have hWL_univ : WL univ = mWidth m lam g hg pL := by
      rwa [measureReal_def, ENNReal.toReal_eq_toReal_iff' hWL_fin hw_fin] at hWL_real
    refine ⟨ψ ∘ φ₂, Fin.snoc W₁ WL, hψ.comp hφ₂, fun a => ?_⟩
    refine Fin.lastCases ?_ ?_ a
    · simp only [Fin.snoc_last]
      exact ⟨⟨hWL_adm, hWL_univ⟩, hWL_lim⟩
    · intro b
      simp only [Fin.snoc_castSucc]
      have hsub : StrictMono (fun ν => φ₂ ν + M₀) :=
        StrictMono.comp (fun a b hab => Nat.add_lt_add_right hab M₀) hφ₂
      refine ⟨(hW₁ b).1, ?_⟩
      intro f
      exact ((hW₁ b).2 f).comp hsub.tendsto_atTop

/-- Each `approxGood j l R K` is relatively closed in `Met n M`. -/
theorem approxGood_relClosed (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1) (hM : ConnectedSpace M)
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} (hgen : IsWidthGenerator n m M lam)
    (hC : Lemma_2_1_C_Stmt (m := m) M) (κ : ℕ → SymTensor n M) (j l R K : ℕ) :
    ∃ C : Set (SymTensor n M), IsClosed C ∧ approxGood m lam κ j l R K = C ∩ Met n M := by
  have : FirstCountableTopology (SymTensor n M) :=
    @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ secondCountable_symTensor
  refine ⟨closure (approxGood m lam κ j l R K), isClosed_closure, ?_⟩
  ext g
  constructor
  · intro hg
    exact ⟨subset_closure hg, hg.1⟩
  · rintro ⟨hg_cl, hg_met⟩
    rw [mem_closure_iff_seq_limit] at hg_cl
    obtain ⟨s, hs_mem, hs_lim⟩ := hg_cl
    have hs_met : ∀ ν, s ν ∈ Met n M := fun ν => (hs_mem ν).1
    choose _ p_seq V_seq θ_seq hp_seq hθ0_seq hθ1_seq hbd_seq using hs_mem
    -- Step 1: `p_seq ν` takes values in the finite type `Fin (R + 1) → Fin (l + 1)`, so pass to a
    -- subsequence where `p_seq` is constant!
    let pFin : ℕ → (Fin (R + 1) → Fin (l + 1)) := fun ν a =>
      ⟨p_seq ν a, Nat.lt_succ_of_le (hp_seq ν a).2.2.1⟩
    obtain ⟨p₀_fin, hinf⟩ := Finite.exists_infinite_fiber pFin
    have hfreq : ∃ᶠ ν in atTop, pFin ν = p₀_fin := by
      rw [Filter.frequently_atTop]
      intro N
      have hnot : ¬ (pFin ⁻¹' {p₀_fin} ⊆ Set.Iio N) := fun hsub =>
        hinf.not_finite ((Set.finite_Iio N).subset hsub)
      rw [Set.not_subset] at hnot
      obtain ⟨ν, hν_mem, hν_ge⟩ := hnot
      exact ⟨ν, not_lt.1 hν_ge, hν_mem⟩
    obtain ⟨φ₀, hφ₀, hφ₀_eq⟩ := extraction_of_frequently_atTop hfreq
    let p : Fin (R + 1) → ℕ := fun a => (p₀_fin a).1
    have hp_eq : ∀ ν a, p_seq (φ₀ ν) a = p a := fun ν a => by
      have h1 := congrFun (hφ₀_eq ν) a
      exact congrArg Fin.val h1
    have hp_bounds : ∀ a, j ≤ p a ∧ 1 ≤ p a ∧ p a ≤ l := fun a => by
      have h1 := hp_seq (φ₀ 0) a
      rw [hp_eq 0 a] at h1
      exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
    -- Step 2: `θ_seq (φ₀ ν)` lies in the compact simplex, so extract a convergent subsequence `φ₁`.
    let S : Set (Fin (R + 1) → ℝ) := {w | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1}
    have hS_compact : IsCompact S := by
      have hS_closed : IsClosed S := by
        have hEq : S = (⋂ a : Fin (R + 1), {w : Fin (R + 1) → ℝ | (0 : ℝ) ≤ w a}) ∩
            {w : Fin (R + 1) → ℝ | ∑ a : Fin (R + 1), w a = 1} := by ext w; simp [S]
        rw [hEq]
        exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
          (isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)
      refine (isCompact_univ_pi fun _ : Fin (R + 1) => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
        hS_closed fun w hw a _ => ⟨hw.1 a, ?_⟩
      have hle : w a ≤ ∑ b, w b := Finset.single_le_sum (fun b _ => hw.1 b) (Finset.mem_univ a)
      linarith [hw.2]
    obtain ⟨θ, hθ_mem, φ₁, hφ₁, hθ_lim⟩ :=
      hS_compact.isSeqCompact fun ν => ⟨hθ0_seq (φ₀ ν), hθ1_seq (φ₀ ν)⟩
    -- Step 3: extract a simultaneous convergent subsequence `φ₂` of `V_seq (φ₀ (φ₁ ν)) a`.
    let ψ := φ₀ ∘ φ₁
    have hψ : StrictMono ψ := hφ₀.comp hφ₁
    have hV_ψ : ∀ ν a, V_seq (ψ ν) a ∈ widthRealizerSet m lam (p a) (s (ψ ν)) (hs_met (ψ ν)) := by
      intro ν a
      have h1 := (hp_seq (ψ ν) a).2.2.2
      dsimp only [ψ, Function.comp_apply] at h1 ⊢
      rwa [hp_eq (φ₁ ν) a] at h1
    obtain ⟨φ₂, W, hφ₂, hW⟩ := exists_subseq_widthRealizers h2 h1 hmn hM hgen hC
      (fun ν => hs_met (ψ ν)) hg_met (hs_lim.comp hψ.tendsto_atTop) p (fun a => (hp_bounds a).2.1)
      (fun ν => V_seq (ψ ν)) hV_ψ
    -- Step 4: pass to the limit in the trace discrepancies along `ψ ∘ φ₂`.
    refine ⟨hg_met, p, W, θ, fun a => ⟨(hp_bounds a).1, (hp_bounds a).2.1, (hp_bounds a).2.2, (hW a).1⟩,
      hθ_mem.1, hθ_mem.2, fun i => ?_⟩
    let ρ := ψ ∘ φ₂
    have hρ : StrictMono ρ := hψ.comp hφ₂
    have hs_ρ : Tendsto (fun ν => s (ρ ν)) atTop (𝓝 g) := hs_lim.comp hρ.tendsto_atTop
    have hvol_tr := tendsto_integral_trace (fun ν => hs_met (ρ ν)) hg_met hs_ρ
      (tendsto_const_nhds (x := κ i))
    have hlim_sum : Tendsto (fun ν => ∑ a : Fin (R + 1),
        θ_seq (ρ ν) a * traceDiscrepancy m (s (ρ ν)) (κ i) (normalizeVarifold (V_seq (ρ ν) a)))
        atTop (𝓝 (∑ a : Fin (R + 1),
        θ a * traceDiscrepancy m g (κ i) (normalizeVarifold (W a)))) := by
      refine tendsto_finsetSum _ fun a _ => ?_
      have hθ_a : Tendsto (fun ν => θ_seq (ρ ν) a) atTop (𝓝 (θ a)) :=
        ((continuous_apply a).tendsto θ).comp (hθ_lim.comp hφ₂.tendsto_atTop)
      have hW_pos : 0 < (W a) univ := by
        rw [(hW a).1.2]
        exact lt_of_lt_of_le (hgen.2 g hg_met).1 (mWidth_one_le g hg_met (hp_bounds a).2.1)
      have hW_fin : (W a) univ ≠ ⊤ := by
        rw [(hW a).1.2]; exact (hgen.2 g hg_met).2 (p a) (hp_bounds a).2.1
      have hV_pos : ∀ ν, 0 < (V_seq (ρ ν) a) univ := fun ν => by
        dsimp only [ρ, Function.comp_apply]
        rw [(hV_ψ (φ₂ ν) a).2]
        exact lt_of_lt_of_le (hgen.2 _ _).1 (mWidth_one_le _ _ (hp_bounds a).2.1)
      have hV_fin : ∀ ν, (V_seq (ρ ν) a) univ ≠ ⊤ := fun ν => by
        dsimp only [ρ, Function.comp_apply]
        rw [(hV_ψ (φ₂ ν) a).2]; exact (hgen.2 _ _).2 (p a) (hp_bounds a).2.1
      have hmass_deriv : Tendsto (fun ν => massDerivative (s (ρ ν)) (κ i) (V_seq (ρ ν) a)) atTop
          (𝓝 (massDerivative g (κ i) (W a))) :=
        (hW a).2.tendsto_massDerivative hV_fin hW_fin (fun ν => hs_met (ρ ν)) hg_met hs_ρ
          tendsto_const_nhds
      have hint_trace : Tendsto (fun ν => ∫ P, planeTrace (s (ρ ν)) (κ i) P ∂(V_seq (ρ ν) a)) atTop
          (𝓝 (∫ P, planeTrace g (κ i) P ∂(W a))) := by
        have h1 := hmass_deriv.const_mul 2
        refine h1.congr' (Eventually.of_forall fun ν => ?_) |>.trans ?_
        · rw [massDerivative, integral_div]; ring
        · rw [massDerivative, integral_div, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
      have hmass_lim : Tendsto (fun ν => (V_seq (ρ ν) a).real univ) atTop (𝓝 ((W a).real univ)) := by
        have hmw_fin : mWidth m lam g hg_met (p a) ≠ ⊤ :=
          (hgen.2 g hg_met).2 (p a) (hp_bounds a).2.1
        have h1 := (ENNReal.continuousAt_toReal hmw_fin).tendsto.comp
          (tendsto_mWidth (lam := lam) (fun ν => hs_met (ρ ν)) hg_met hs_ρ hmw_fin)
        refine h1.congr' (Eventually.of_forall fun ν => ?_) |>.trans ?_
        · dsimp only [ρ, Function.comp_apply]
          rw [measureReal_def, (hV_ψ (φ₂ ν) a).2]
        · rw [measureReal_def, (hW a).1.2]
      have hW_real_pos : 0 < (W a).real univ := by
        rw [measureReal_def]; exact ENNReal.toReal_pos hW_pos.ne' hW_fin
      have hmean_lim : Tendsto (fun ν => (m : ℝ) / (n : ℝ) *
          ((1 / totalVolume (s (ρ ν))) *
            ∫ x, planeTrace (s (ρ ν)) (κ i) ⟨x, ⊤⟩ ∂(areaMeasure (s (ρ ν)) M id))) atTop
          (𝓝 ((m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
            ∫ x, planeTrace g (κ i) ⟨x, ⊤⟩ ∂(areaMeasure g M id)))) :=
        ((tendsto_const_nhds.div hvol_tr.1 (totalVolume_pos hg_met).ne').mul hvol_tr.2).const_mul _
      have htd : Tendsto (fun ν => traceDiscrepancy m (s (ρ ν)) (κ i)
          (normalizeVarifold (V_seq (ρ ν) a))) atTop
          (𝓝 (traceDiscrepancy m g (κ i) (normalizeVarifold (W a)))) := by
        have hsub := (hint_trace.div hmass_lim hW_real_pos.ne').sub hmean_lim
        refine hsub.congr' (Eventually.of_forall fun ν => ?_) |>.trans ?_
        · exact (traceDiscrepancy_normalize_eq (hV_pos ν) (hV_fin ν)).symm
        · rw [traceDiscrepancy_normalize_eq hW_pos hW_fin]
      exact hθ_a.mul htd
    exact le_of_tendsto hlim_sum.abs (Eventually.of_forall fun ν => hbd_seq (ρ ν) i)

/-- **Lemma 5.1 (Part 1, Borelness):** `\mathcal G = equidistGoodSet m lam κ` is a
Borel subset of `SymTensor n M`. -/
theorem isBorel_equidistGoodSet (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1)
    (hM : ConnectedSpace M) {lam : Cocycle (ZeroCycleComp m M) (n - m)}
    (hgen : IsWidthGenerator n m M lam) (hC : Lemma_2_1_C_Stmt (m := m) M)
    (κ : ℕ → SymTensor n M) :
    MeasurableSet[borel (SymTensor n M)] (equidistGoodSet m lam κ) := by
  have hchar : equidistGoodSet m lam κ =
      ⋂ j : ℕ, ⋂ R : ℕ, ⋂ K : ℕ, ⋃ l : ℕ, approxGood m lam κ j l R K := by
    ext g
    simp only [mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨hg, hgood⟩ j R K
      obtain ⟨L, p, V, θ, hL1, hpV, hθ0, hθ1, hdisc⟩ :=
        hgood j ((1 / 2 : ℝ) ^ (R + 1) / ((K : ℝ) + 1)) (by positivity)
      have hV0 : ∀ a, 0 < (V a) univ := fun a => by
        rw [(hpV a).2.2.2]
        exact lt_of_lt_of_le (hgen.2 g hg).1 (mWidth_one_le g hg (hpV a).2.1)
      have hVfin : ∀ a, (V a) univ ≠ ⊤ := fun a => by
        rw [(hpV a).2.2.2]; exact (hgen.2 g hg).2 (p a) (hpV a).2.1
      let l : ℕ := max j (Finset.univ.sup p)
      let Kset : Set (Eu R) := {y : Eu R | ∃ p₀ : ℕ, j ≤ p₀ ∧ 1 ≤ p₀ ∧ p₀ ≤ l ∧
        ∃ W ∈ widthRealizerSet m lam p₀ g hg,
          ∀ i : Fin R, y i = traceDiscrepancy m g (κ i) (normalizeVarifold W)}
      let yOf : Fin L → Eu R := fun a =>
        WithLp.toLp 2 fun i : Fin R => traceDiscrepancy m g (κ i) (normalizeVarifold (V a))
      have hyOf_mem : ∀ a, yOf a ∈ Kset := fun a =>
        ⟨p a, (hpV a).1, (hpV a).2.1, le_trans (Finset.le_sup (Finset.mem_univ a)) (le_max_right _ _),
          V a, (hpV a).2.2, fun _ => rfl⟩
      have hKne : Kset.Nonempty := ⟨yOf ⟨0, by omega⟩, hyOf_mem ⟨0, by omega⟩⟩
      let x : Eu R := ∑ a : Fin L, θ a • yOf a
      have hx_conv : x ∈ convexHull ℝ Kset :=
        (convex_convexHull ℝ Kset).sum_mem (fun a _ => hθ0 a) hθ1 fun a _ =>
          subset_convexHull ℝ Kset (hyOf_mem a)
      obtain ⟨w, y, hw0, hw1, hyK, hsum⟩ := caratheodory_eu hKne hx_conv
      choose p' hp'j hp'1 hp'l W' hW' hyW' using hyK
      refine ⟨l, hg, p', W', w, fun a => ⟨hp'j a, hp'1 a, hp'l a, hW' a⟩, hw0, hw1, fun i => ?_⟩
      have hcoord : ∑ a : Fin (R + 1), w a * traceDiscrepancy m g (κ i) (normalizeVarifold (W' a)) =
          traceDiscrepancy m g (κ i) (∑ a : Fin L, ENNReal.ofReal (θ a) • normalizeVarifold (V a)) := by
        rw [traceDiscrepancy_convex_sum hg (κ i) V θ hV0 hVfin hθ0 hθ1]
        have hxi := congrArg (fun z : Eu R => z i) hsum
        have hL_eval : (∑ a : Fin (R + 1), w a • y a) i =
            ∑ a : Fin (R + 1), w a * traceDiscrepancy m g (κ i) (normalizeVarifold (W' a)) := by
          simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun a _ => by rw [← hyW' a i]
        have hR_eval : x i = ∑ a : Fin L, θ a * traceDiscrepancy m g (κ i) (normalizeVarifold (V a)) := by
          simp [x, yOf]
        rw [← hL_eval, hxi, hR_eval]
      rw [hcoord]
      exact abs_traceDiscrepancy_le_of_discrepancy hdisc i
    · intro hall
      obtain ⟨l₀, hg, -⟩ := hall 0 0 0
      refine ⟨hg, fun j η hη => ?_⟩
      -- Choose `R` with `(1/2)^R < η / 2` and `K` with `1 / (K + 1) < η / 2`.
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hη)
      obtain ⟨l, _, p, V, θ, hpV, hθ0, hθ1, hbd⟩ := hall j R K
      have hV0 : ∀ a, 0 < (V a) univ := fun a => by
        rw [(hpV a).2.2.2.2]
        exact lt_of_lt_of_le (hgen.2 g hg).1 (mWidth_one_le g hg (hpV a).2.1)
      have hVfin : ∀ a, (V a) univ ≠ ⊤ := fun a => by
        rw [(hpV a).2.2.2.2]; exact (hgen.2 g hg).2 (p a) (hpV a).2.1
      refine ⟨R + 1, p, V, θ, Nat.succ_pos R,
        fun a => ⟨(hpV a).1, (hpV a).2.1, (hpV a).2.2.2⟩, hθ0, hθ1, ?_⟩
      have hdisc_le := discrepancy_le_of_bound (m := m) (κ := κ) (g := g)
        (μ := ∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (V a)) (R := R)
        (ε := 1 / ((K : ℝ) + 1)) (by positivity) fun i => by
          rw [traceDiscrepancy_convex_sum hg (κ i) V θ hV0 hVfin hθ0 hθ1]
          exact hbd i
      linarith
  rw [hchar]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun R =>
    MeasurableSet.iInter fun K => MeasurableSet.iUnion fun l => ?_
  obtain ⟨C, hC_closed, hEq⟩ := approxGood_relClosed h2 h1 hmn hM hgen hC κ j l R K
  rw [hEq]
  let : MeasurableSpace (SymTensor n M) := borel (SymTensor n M)
  have : BorelSpace (SymTensor n M) := ⟨rfl⟩
  exact hC_closed.measurableSet.inter isOpen_Met.measurableSet

/-! ### Part 2: Averaged Equidistribution from `\mathcal G` (Lemma 5.1, second half) -/

/-- **Lemma 5.1 (Part 2, Averaged equidistribution):**
For every `g ∈ equidistGoodSet m lam κ` (where `κ` is dense in `SymTensor n M`), there exist
`p : ℕ → ℕ` with `p_i → ∞` and `V_i ∈ \mathcal S_{p_i}^m(g)` satisfying averaged equidistribution `(1)`
for every continuous symmetric `2`-tensor `k`. -/
theorem equidist_of_mem_goodSet (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1)
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} (hgen : IsWidthGenerator n m M lam)
    {κ : ℕ → SymTensor n M} (hκ : DenseRange κ)
    {g : SymTensor n M} (hg_good : g ∈ equidistGoodSet m lam κ) :
    ∃ (p : ℕ → ℕ) (V : ℕ → Measure (Plane n M)),
      (∀ i, 1 ≤ p i ∧ V i ∈ widthRealizerSet m lam (p i) g hg_good.1) ∧
      Tendsto p atTop atTop ∧
      IsAveragedEquidistributed m g V := by
  classical
  rcases hg_good with ⟨hg, hgood⟩
  -- For each level `s : ℕ`, choose a finite convex combination of width realizers with `p ≥ s + 1`
  -- and discrepancy `< (1/2)^(s+1) / (s + 1)`.
  have hex : ∀ s : ℕ, ∃ (L : ℕ) (p : Fin L → ℕ) (V : Fin L → Measure (Plane n M)) (θ : Fin L → ℝ),
      1 ≤ L ∧
      (∀ a, s + 1 ≤ p a ∧ 1 ≤ p a ∧ V a ∈ widthRealizerSet m lam (p a) g hg) ∧
      (∀ a, 0 ≤ θ a) ∧ (∑ a, θ a = 1) ∧
      discrepancy m κ g (∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (V a)) <
        (1 / 2 : ℝ) ^ (s + 1) / ((s : ℝ) + 1) :=
    fun s => hgood (s + 1) ((1 / 2 : ℝ) ^ (s + 1) / ((s : ℝ) + 1)) (by positivity)
  choose L_blk p_blk V_blk θ_blk hL_pos hpV_blk hθ0_blk hθ1_blk hdisc_blk using hex
  -- Flatten the countable collection of blocks `(s, a)` into a single pool `q ↦ (p_pool q, V_pool q)`.
  let offset : ℕ → ℕ := fun s => ∑ t ∈ Finset.range s, L_blk t
  have hoffset_strict : StrictMono offset := strictMono_nat_of_lt_succ fun s => by
    simp only [offset, Finset.sum_range_succ]
    have := hL_pos s; omega
  have hoffset_loc : ∀ q : ℕ, ∃ s : ℕ, offset s ≤ q ∧ q < offset (s + 1) := by
    intro q
    have hex_gt : ∃ s, q < offset s := ⟨q + 1, lt_of_lt_of_le (Nat.lt_succ_self q)
      (hoffset_strict.id_le (q + 1))⟩
    let s₀ := Nat.find hex_gt
    have hs₀_lt : q < offset s₀ := Nat.find_spec hex_gt
    have hs₀_pos : 0 < s₀ := by
      by_contra h0
      have hs0 : s₀ = 0 := by omega
      rw [hs0] at hs₀_lt
      simp [offset] at hs₀_lt
    refine ⟨s₀ - 1, ?_, by rwa [Nat.sub_add_cancel hs₀_pos]⟩
    by_contra hlt
    exact Nat.find_min hex_gt (Nat.sub_lt hs₀_pos Nat.one_pos) (not_le.1 hlt)
  choose blk_of hblk_le hblk_lt using hoffset_loc
  have hblk_idx : ∀ q : ℕ, q - offset (blk_of q) < L_blk (blk_of q) := fun q => by
    have h1 := hblk_lt q
    have h2 := hblk_le q
    dsimp only [offset] at h1 h2 ⊢
    rw [Finset.sum_range_succ] at h1
    omega
  have hblk_at : ∀ (s : ℕ) (a : Fin (L_blk s)),
      blk_of (offset s + a.1) = s ∧ (offset s + a.1) - offset s = a.1 := by
    intro s a
    have hlo : offset s ≤ offset s + a.1 := Nat.le_add_right _ _
    have hhi : offset s + a.1 < offset (s + 1) := by
      simp only [offset, Finset.sum_range_succ]; omega
    have hs_eq : blk_of (offset s + a.1) = s := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : offset (blk_of (offset s + a.1) + 1) ≤ offset s :=
          hoffset_strict.monotone hlt
        linarith [hblk_lt (offset s + a.1)]
      · have h1 : offset (s + 1) ≤ offset (blk_of (offset s + a.1)) :=
          hoffset_strict.monotone hgt
        linarith [hblk_le (offset s + a.1)]
    exact ⟨hs_eq, Nat.add_sub_cancel_left _ _⟩
  let p_pool : ℕ → ℕ := fun q => p_blk (blk_of q) ⟨q - offset (blk_of q), hblk_idx q⟩
  let V_pool : ℕ → Measure (Plane n M) := fun q => V_blk (blk_of q) ⟨q - offset (blk_of q), hblk_idx q⟩
  have hpV_pool : ∀ q, blk_of q + 1 ≤ p_pool q ∧ 1 ≤ p_pool q ∧
      V_pool q ∈ widthRealizerSet m lam (p_pool q) g hg :=
    fun q => hpV_blk (blk_of q) ⟨q - offset (blk_of q), hblk_idx q⟩
  have hpool_at : ∀ (s : ℕ) (a : Fin (L_blk s)),
      p_pool (offset s + a.1) = p_blk s a ∧ V_pool (offset s + a.1) = V_blk s a := by
    intro s a
    obtain ⟨h1, h2⟩ := hblk_at s a
    refine ⟨?_, ?_⟩
    · dsimp only [p_pool]
      generalize_proofs pf
      revert pf; rw [h1, h2]; intro pf; rfl
    · dsimp only [V_pool]
      generalize_proofs pf
      revert pf; rw [h1, h2]; intro pf; rfl
  have hV_pool_pos : ∀ q, 0 < (V_pool q) univ := fun q => by
    rw [(hpV_pool q).2.2.2]
    exact lt_of_lt_of_le (hgen.2 g hg).1 (mWidth_one_le g hg (hpV_pool q).2.1)
  have hV_pool_fin : ∀ q, (V_pool q) univ ≠ ⊤ := fun q => by
    rw [(hpV_pool q).2.2.2]; exact (hgen.2 g hg).2 (p_pool q) (hpV_pool q).2.1
  -- Set weights `w q = (V_pool q).real univ` and discrepancies `x r q`.
  let w : ℕ → ℝ := fun q => (V_pool q).real univ
  let x : ℕ → ℕ → ℝ := fun r q => traceDiscrepancy m g (κ r) (normalizeVarifold (V_pool q))
  have hw_pos : ∀ q, 1 ≤ q → 0 < w q := fun q _ => by
    dsimp only [w]; rw [measureReal_def]; exact ENNReal.toReal_pos (hV_pool_pos q).ne' (hV_pool_fin q)
  -- Uniform bound `|x r q| ≤ C r` for each `r`.
  have hx_bdd : ∀ r : ℕ, ∃ C : ℝ, ∀ q : ℕ, |x r q| ≤ C := by
    intro r
    obtain ⟨C₀, hC₀⟩ := Density.exists_abs_planeTrace_le hg (κ r)
    have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ ⟨Classical.arbitrary M, ⊤⟩)
    refine ⟨C₀ + |(m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
      ∫ z, planeTrace g (κ r) ⟨z, ⊤⟩ ∂(areaMeasure g M id))|, fun q => ?_⟩
    simp only [x]
    rw [traceDiscrepancy_normalize_eq (hV_pool_pos q) (hV_pool_fin q)]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    have hVq_pos : 0 < (V_pool q).real univ := by
      rw [measureReal_def]; exact ENNReal.toReal_pos (hV_pool_pos q).ne' (hV_pool_fin q)
    rw [abs_div, abs_of_pos hVq_pos, div_le_iff₀ hVq_pos]
    have : IsFiniteMeasure (V_pool q) := ⟨(hV_pool_fin q).lt_top⟩
    calc |∫ P, planeTrace g (κ r) P ∂(V_pool q)|
        ≤ ∫ P, |planeTrace g (κ r) P| ∂(V_pool q) := abs_integral_le_integral_abs
      _ ≤ ∫ _P, C₀ ∂(V_pool q) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const C₀) (Eventually.of_forall hC₀)
      _ = C₀ * (V_pool q).real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  choose C hC_bd using hx_bdd
  -- Convex-combination pigeonhole: for every finite linear combination `a : Fin R → ℝ`, `ε > 0`, `j`,
  -- some `q ≥ j` satisfies `∑ r, a r * x r q < ε`.
  have hlin : ∀ (R : ℕ) (a : Fin R → ℝ), ∀ ε > 0, ∀ j : ℕ, ∃ q, j ≤ q ∧ ∑ r, a r * x r q < ε := by
    intro R a ε hε j
    let A : ℝ := ∑ r : Fin R, |a r|
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨S₀, hS₀⟩ := exists_nat_gt (A / ε)
    let s : ℕ := max (max j R) S₀
    have hs_j : j ≤ offset s := (le_trans (le_max_left j R) (le_max_left _ S₀)).trans
      (hoffset_strict.id_le s)
    have hs_R : R ≤ s := le_trans (le_max_right j R) (le_max_left _ S₀)
    have hS_lt : A / ((s : ℝ) + 1) < ε := by
      have hs_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hs_pos]
      have h1 : A / ε < (s : ℝ) + 1 :=
        hS₀.trans_le (by exact_mod_cast (le_max_right _ S₀).trans (Nat.le_succ s))
      rwa [div_lt_iff₀ hε, mul_comm] at h1
    have hdisc_s := hdisc_blk s
    have hV0_s : ∀ b, 0 < (V_blk s b) univ := fun b => by
      rw [(hpV_blk s b).2.2.2]
      exact lt_of_lt_of_le (hgen.2 g hg).1 (mWidth_one_le g hg (hpV_blk s b).2.1)
    have hVfin_s : ∀ b, (V_blk s b) univ ≠ ⊤ := fun b => by
      rw [(hpV_blk s b).2.2.2]; exact (hgen.2 g hg).2 (p_blk s b) (hpV_blk s b).2.1
    have havg_lt : ∑ b : Fin (L_blk s), θ_blk s b *
        (∑ r : Fin R, a r * traceDiscrepancy m g (κ r) (normalizeVarifold (V_blk s b))) < ε := by
      have hswap : ∑ b : Fin (L_blk s), θ_blk s b *
          (∑ r : Fin R, a r * traceDiscrepancy m g (κ r) (normalizeVarifold (V_blk s b))) =
          ∑ r : Fin R, a r * traceDiscrepancy m g (κ r)
            (∑ b, ENNReal.ofReal (θ_blk s b) • normalizeVarifold (V_blk s b)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [traceDiscrepancy_convex_sum hg (κ r) (V_blk s) (θ_blk s) hV0_s hVfin_s
          (hθ0_blk s) (hθ1_blk s), Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hswap]
      calc ∑ r : Fin R, a r * traceDiscrepancy m g (κ r)
              (∑ b, ENNReal.ofReal (θ_blk s b) • normalizeVarifold (V_blk s b))
          ≤ ∑ r : Fin R, |a r * traceDiscrepancy m g (κ r)
              (∑ b, ENNReal.ofReal (θ_blk s b) • normalizeVarifold (V_blk s b))| :=
            Finset.sum_le_sum fun r _ => le_abs_self _
        _ ≤ ∑ r : Fin R, |a r| * (1 / ((s : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact abs_traceDiscrepancy_le_of_discrepancy hdisc_s ⟨r.1, lt_of_lt_of_le r.2 hs_R⟩
        _ = A / ((s : ℝ) + 1) := by rw [← Finset.sum_mul]; ring
        _ < ε := hS_lt
    -- Pigeonhole over the convex combination `θ_blk s`.
    have hex_b : ∃ b : Fin (L_blk s),
        ∑ r : Fin R, a r * traceDiscrepancy m g (κ r) (normalizeVarifold (V_blk s b)) < ε := by
      by_contra hall
      push Not at hall
      have hge : ε ≤ ∑ b : Fin (L_blk s), θ_blk s b *
          (∑ r : Fin R, a r * traceDiscrepancy m g (κ r) (normalizeVarifold (V_blk s b))) := by
        calc ε = (∑ b : Fin (L_blk s), θ_blk s b) * ε := by rw [hθ1_blk s, one_mul]
          _ = ∑ b : Fin (L_blk s), θ_blk s b * ε := Finset.sum_mul _ _ _
          _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hall b) (hθ0_blk s b)
      linarith
    obtain ⟨b, hb⟩ := hex_b
    refine ⟨offset s + b.1, hs_j.trans (Nat.le_add_right _ _), ?_⟩
    simpa [x, (hpool_at s b).2] using hb
  -- Apply `DistinctAreas.exists_averaging_sequence`!
  obtain ⟨P, hP1, hP_inf, hP_avg⟩ := exists_averaging_sequence hw_pos hC_bd hlin
  refine ⟨fun i => p_pool (P i), fun i => V_pool (P i),
    fun i => ⟨(hpV_pool (P i)).2.1, (hpV_pool (P i)).2.2⟩, ?_, ?_⟩
  · -- `p_pool (P i) → ∞` because `blk_of q → ∞` as `q → ∞`.
    have hblk_inf : Tendsto blk_of atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      refine ⟨offset B, fun q hq => ?_⟩
      by_contra hlt
      have hle : offset (blk_of q + 1) ≤ offset B := hoffset_strict.monotone (not_le.1 hlt)
      linarith [hblk_lt q]
    exact tendsto_atTop_mono (fun i => (Nat.le_succ _).trans (hpV_pool (P i)).1) (hblk_inf.comp hP_inf)
  · -- Upgrade from dense `κ r` to every `k : ContinuousTensor M` via `exists_dense_near`.
    intro k
    have havg_κ : ∀ r : ℕ, Tendsto (fun q : ℕ =>
        (∑ i ∈ Finset.range q, ∫ P', planeTrace g (κ r) P' ∂(V_pool (P i))) /
          (∑ i ∈ Finset.range q, (V_pool (P i)).real univ)) atTop
        (𝓝 ((m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
          ∫ z, planeTrace g (κ r) ⟨z, ⊤⟩ ∂(areaMeasure g M id)))) := by
      intro r
      set c : ℝ := (m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
        ∫ z, planeTrace g (κ r) ⟨z, ⊤⟩ ∂(areaMeasure g M id))
      have h1 := (hP_avg r).add_const c
      rw [zero_add] at h1
      refine h1.congr' (eventually_atTop.2 ⟨1, fun q hq => ?_⟩)
      have hTpos : 0 < ∑ i ∈ Finset.range q, w (P i) :=
        Finset.sum_pos (fun i _ => hw_pos (P i) (hP1 i)) (Finset.nonempty_range_iff.2 (by omega))
      have hnum : ∑ i ∈ Finset.range q, w (P i) * x r (P i) =
          (∑ i ∈ Finset.range q, ∫ P', planeTrace g (κ r) P' ∂(V_pool (P i))) -
            (∑ i ∈ Finset.range q, w (P i)) * c := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [x, w]
        rw [traceDiscrepancy_normalize_eq (hV_pool_pos (P i)) (hV_pool_fin (P i)), mul_sub,
          mul_div_cancel₀ _ (hw_pos (P i) (hP1 i)).ne']
      rw [hnum, sub_div, mul_div_cancel_left₀ _ hTpos.ne', sub_add_cancel]
    -- `ε/3` argument with `exists_dense_near`.
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr⟩ := exists_dense_near hκ hg k (by positivity : (0 : ℝ) < ε / 3)
    obtain ⟨Q, hQ⟩ := (Metric.tendsto_atTop.1 (havg_κ r)) (ε / 3) (by positivity)
    refine ⟨max Q 1, fun q hq => ?_⟩
    have hq1 : 1 ≤ q := le_trans (le_max_right Q 1) hq
    have hqQ : Q ≤ q := le_trans (le_max_left Q 1) hq
    have hTpos : 0 < ∑ i ∈ Finset.range q, (V_pool (P i)).real univ :=
      Finset.sum_pos (fun i _ => hw_pos (P i) (hP1 i)) (Finset.nonempty_range_iff.2 (by omega))
    -- Difference between `k` and `κ r` on the varifold average is ≤ `ε / 3`.
    have hdiff_V : |(∑ i ∈ Finset.range q, ∫ P', k.trace g P' ∂(V_pool (P i))) /
          (∑ i ∈ Finset.range q, (V_pool (P i)).real univ) -
        (∑ i ∈ Finset.range q, ∫ P', planeTrace g (κ r) P' ∂(V_pool (P i))) /
          (∑ i ∈ Finset.range q, (V_pool (P i)).real univ)| ≤ ε / 3 := by
      rw [← sub_div, abs_div, abs_of_pos hTpos, div_le_iff₀ hTpos, ← Finset.sum_sub_distrib]
      calc |∑ i ∈ Finset.range q, ((∫ P', k.trace g P' ∂(V_pool (P i))) -
              (∫ P', planeTrace g (κ r) P' ∂(V_pool (P i))))|
          ≤ ∑ i ∈ Finset.range q, |(∫ P', k.trace g P' ∂(V_pool (P i))) -
              (∫ P', planeTrace g (κ r) P' ∂(V_pool (P i)))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range q, (ε / 3) * (V_pool (P i)).real univ := by
            refine Finset.sum_le_sum fun i _ => ?_
            have : IsFiniteMeasure (V_pool (P i)) := ⟨(hV_pool_fin (P i)).lt_top⟩
            obtain ⟨hk_cont, Ck, hCk⟩ := k.continuous_trace hg
            have hk_int : Integrable (k.trace g) (V_pool (P i)) :=
              Integrable.of_bound hk_cont.aestronglyMeasurable Ck
                (Eventually.of_forall fun P' => by simpa [Real.norm_eq_abs] using hCk P')
            have hκ_int : Integrable (planeTrace g (κ r)) (V_pool (P i)) :=
              integrable_planeTrace hg (isUnit_planeGram_det hg) (κ r) (V_pool (P i))
            rw [← integral_sub hk_int hκ_int]
            calc |∫ P', (k.trace g P' - planeTrace g (κ r) P') ∂(V_pool (P i))|
                ≤ ∫ P', |k.trace g P' - planeTrace g (κ r) P'| ∂(V_pool (P i)) :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _P', (ε / 3) ∂(V_pool (P i)) :=
                  integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                    (integrable_const _) (Eventually.of_forall hr)
              _ = (ε / 3) * (V_pool (P i)).real univ := by rw [integral_const, smul_eq_mul, mul_comm]
        _ = (ε / 3) * ∑ i ∈ Finset.range q, (V_pool (P i)).real univ := (Finset.mul_sum _ _ _).symm
    -- Difference between `k` and `κ r` on the volume mean is ≤ `(m/n) * (ε/3) ≤ ε/3`.
    have hdiff_M : |(m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
          ∫ z, k.trace g ⟨z, ⊤⟩ ∂(areaMeasure g M id)) -
        (m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
          ∫ z, planeTrace g (κ r) ⟨z, ⊤⟩ ∂(areaMeasure g M id))| ≤ ε / 3 := by
      have : IsFiniteMeasure (areaMeasure g M id) :=
        ⟨(areaMeasure_univ_ne_top g M contMDiff_id).lt_top⟩
      have hvol_pos : 0 < totalVolume g := totalVolume_pos hg
      have hk_int : Integrable (fun z : M => k.trace g ⟨z, ⊤⟩) (areaMeasure g M id) :=
        ((k.continuous_trace hg).1.comp continuous_topPlane).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hκ_int : Integrable (fun z : M => planeTrace g (κ r) ⟨z, ⊤⟩) (areaMeasure g M id) :=
        integrable_topTrace hg (κ r)
      have hmn_le : (m : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < n))]
        exact_mod_cast (by omega : m ≤ n)
      have hmn_nn : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
      have h1 : |∫ z, (k.trace g ⟨z, ⊤⟩ - planeTrace g (κ r) ⟨z, ⊤⟩) ∂(areaMeasure g M id)| ≤
          (ε / 3) * totalVolume g := by
        calc |∫ z, (k.trace g ⟨z, ⊤⟩ - planeTrace g (κ r) ⟨z, ⊤⟩) ∂(areaMeasure g M id)|
            ≤ ∫ z, |k.trace g ⟨z, ⊤⟩ - planeTrace g (κ r) ⟨z, ⊤⟩| ∂(areaMeasure g M id) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _z, (ε / 3) ∂(areaMeasure g M id) :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_const _) (Eventually.of_forall fun z => hr ⟨z, ⊤⟩)
          _ = (ε / 3) * totalVolume g := by rw [integral_const, smul_eq_mul, totalVolume, mul_comm]
      have hEq : (m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
            ∫ z, k.trace g ⟨z, ⊤⟩ ∂(areaMeasure g M id)) -
          (m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
            ∫ z, planeTrace g (κ r) ⟨z, ⊤⟩ ∂(areaMeasure g M id)) =
          (m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
            ∫ z, (k.trace g ⟨z, ⊤⟩ - planeTrace g (κ r) ⟨z, ⊤⟩) ∂(areaMeasure g M id)) := by
        rw [integral_sub hk_int hκ_int]; ring
      rw [hEq, abs_mul, abs_of_nonneg hmn_nn, abs_mul, abs_of_pos (one_div_pos.2 hvol_pos)]
      calc (m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
            |∫ z, (k.trace g ⟨z, ⊤⟩ - planeTrace g (κ r) ⟨z, ⊤⟩) ∂(areaMeasure g M id)|)
          ≤ 1 * ((1 / totalVolume g) * ((ε / 3) * totalVolume g)) := by
            refine mul_le_mul hmn_le (mul_le_mul_of_nonneg_left h1 (by positivity))
              (by positivity) zero_le_one
        _ = ε / 3 := by field_simp
    have hmid := hQ q hqQ
    rw [Real.dist_eq] at hmid ⊢
    calc |(∑ i ∈ Finset.range q, ∫ P', k.trace g P' ∂(V_pool (P i))) /
            (∑ i ∈ Finset.range q, (V_pool (P i)).real univ) -
          (m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
            ∫ z, k.trace g ⟨z, ⊤⟩ ∂(areaMeasure g M id))|
        ≤ |(∑ i ∈ Finset.range q, ∫ P', k.trace g P' ∂(V_pool (P i))) /
            (∑ i ∈ Finset.range q, (V_pool (P i)).real univ) -
          (∑ i ∈ Finset.range q, ∫ P', planeTrace g (κ r) P' ∂(V_pool (P i))) /
            (∑ i ∈ Finset.range q, (V_pool (P i)).real univ)| +
          |(∑ i ∈ Finset.range q, ∫ P', planeTrace g (κ r) P' ∂(V_pool (P i))) /
            (∑ i ∈ Finset.range q, (V_pool (P i)).real univ) -
          (m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
            ∫ z, planeTrace g (κ r) ⟨z, ⊤⟩ ∂(areaMeasure g M id))| +
          |(m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
            ∫ z, planeTrace g (κ r) ⟨z, ⊤⟩ ∂(areaMeasure g M id)) -
          (m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
            ∫ z, k.trace g ⟨z, ⊤⟩ ∂(areaMeasure g M id))| := by
          have htri1 := abs_sub_le
            ((∑ i ∈ Finset.range q, ∫ P', k.trace g P' ∂(V_pool (P i))) /
              (∑ i ∈ Finset.range q, (V_pool (P i)).real univ))
            ((∑ i ∈ Finset.range q, ∫ P', planeTrace g (κ r) P' ∂(V_pool (P i))) /
              (∑ i ∈ Finset.range q, (V_pool (P i)).real univ))
            ((m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
              ∫ z, k.trace g ⟨z, ⊤⟩ ∂(areaMeasure g M id)))
          have htri2 := abs_sub_le
            ((∑ i ∈ Finset.range q, ∫ P', planeTrace g (κ r) P' ∂(V_pool (P i))) /
              (∑ i ∈ Finset.range q, (V_pool (P i)).real univ))
            ((m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
              ∫ z, planeTrace g (κ r) ⟨z, ⊤⟩ ∂(areaMeasure g M id)))
            ((m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
              ∫ z, k.trace g ⟨z, ⊤⟩ ∂(areaMeasure g M id)))
          linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by rw [abs_sub_comm] at hdiff_M; linarith
      _ = ε := by ring

/-! ### Part 3: Weight Equidistribution (Theorem 1.1 sentence 2) and Density (Corollary 1.3) -/

/-- Multiplying a metric `g` by a continuous scalar function `φ : C(M, ℝ)` gives a
`ContinuousTensor M` whose trace on any `d`-dimensional plane `P` is `d * φ P.pt`. -/
noncomputable def smulContinuousTensor (φ : C(M, ℝ)) (g : SymTensor n M) : ContinuousTensor M where
  form x := φ x • g.1 x
  symm x v w := by simp [g.2 x v w]
  continuous := by
    have hφ : ContMDiff (𝓡 n) 𝓘(ℝ) 0 φ := contMDiff_zero_iff.2 φ.continuous
    have hg : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Eu n →L[ℝ] Eu n →L[ℝ] ℝ)) 0
        (fun x : M => Bundle.TotalSpace.mk' (Eu n →L[ℝ] Eu n →L[ℝ] ℝ) x (g.1 x)) :=
      g.1.contMDiff.of_le (by simp)
    exact (hφ.smul_section hg).continuous

/-- The trace of `φ • g` on any plane `P` for `g ∈ Met n M` is `(finrank ℝ P.dir) * φ P.pt`. -/
theorem smulContinuousTensor_trace {g : SymTensor n M} (hg : g ∈ Met n M) (φ : C(M, ℝ))
    (P : Plane n M) :
    (smulContinuousTensor φ g).trace g P = (Module.finrank ℝ P.dir : ℝ) * φ P.pt := by
  unfold ContinuousTensor.trace smulContinuousTensor
  set G := gram g P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)
  have hunit : IsUnit G.det := isUnit_planeGram_det hg P
  have hM : (Matrix.of fun i j => (φ P.pt • g.1 P.pt)
      (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)
      (Module.finBasis ℝ P.dir j : TangentSpace (𝓡 n) P.pt)) = φ P.pt • G := by
    ext i j; rfl
  rw [hM, Matrix.mul_smul, Matrix.nonsing_inv_mul G hunit, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **Theorem 1.1 (second sentence):** averaged equidistribution for continuous symmetric `2`-tensors
on `m`-varifolds (`1 ≤ m`) implies weak convergence of normalized average weights to
`\vol_g / \vol_g(M)`. -/
theorem isWeightEquidistributed_of_averaged (h2 : 2 ≤ n) (h1 : 1 ≤ m) {g : SymTensor n M}
    (hg : g ∈ Met n M) {V : ℕ → Measure (Plane n M)} (hVm : ∀ i, IsMVarifold m (V i))
    (havg : IsAveragedEquidistributed m g V) :
    IsWeightEquidistributed g V := by
  intro φ
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast h1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk := (havg (smulContinuousTensor φ g)).div_const (m : ℝ)
  have htop_dim : ∀ x : M, Module.finrank ℝ (⊤ : Submodule ℝ (TangentSpace (𝓡 n) x)) = n := by
    intro x
    rw [finrank_top]
    exact finrank_euclideanSpace_fin
  have hlim_eq : ((m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
      ∫ x, (smulContinuousTensor φ g).trace g ⟨x, ⊤⟩ ∂(areaMeasure g M id))) / (m : ℝ) =
      (1 / totalVolume g) * ∫ x, φ x ∂(areaMeasure g M id) := by
    have hint_eq : ∫ x, (smulContinuousTensor φ g).trace g ⟨x, ⊤⟩ ∂(areaMeasure g M id) =
        (n : ℝ) * ∫ x, φ x ∂(areaMeasure g M id) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [smulContinuousTensor_trace hg φ ⟨x, ⊤⟩, htop_dim x]
    rw [hint_eq]
    field_simp [hm_pos.ne', hn_pos.ne']
  rw [hlim_eq] at hk
  refine hk.congr fun q => ?_
  have hterm : ∀ i, ∫ P, (smulContinuousTensor φ g).trace g P ∂(V i) =
      (m : ℝ) * ∫ x, φ x ∂(varifoldWeight (V i)) := by
    intro i
    have hae : ∀ᵐ P ∂(V i), (smulContinuousTensor φ g).trace g P = (m : ℝ) * φ P.pt := by
      have h0 : ∀ᵐ P ∂(V i), Module.finrank ℝ P.dir = m := by
        rw [ae_iff]; exact (hVm i).2
      filter_upwards [h0] with P hP
      rw [smulContinuousTensor_trace hg φ P, hP]
    rw [integral_congr_ae hae, integral_const_mul]
    congr 1
    rw [varifoldWeight, integral_map continuous_planePt.aemeasurable
      φ.continuous.aestronglyMeasurable]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hm_pos.ne']

/-- **Corollary 1.3 (Density):** if a sequence of finite varifolds `(V_i)` is weight
equidistributed for `g ∈ Met n M`, then `⋃ i, varifoldSupport (V i)` is dense in `M`. -/
theorem dense_supports_of_weightEquidistributed {g : SymTensor n M} (hg : g ∈ Met n M)
    {V : ℕ → Measure (Plane n M)} (hVfin : ∀ i, (V i) univ ≠ ⊤)
    (hwt : IsWeightEquidistributed g V) :
    Dense (⋃ i : ℕ, varifoldSupport (V i)) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x₀, hx₀⟩
  -- Build a continuous Urysohn function `φ : C(M, ℝ)` with `0 ≤ φ ≤ 1`, `φ x₀ = 1`, `φ = 0` on `Uᶜ`.
  obtain ⟨φ, hφ_zero, hφ_one, hφ_range⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl isClosed_singleton
      (Set.disjoint_singleton_right.2 (not_not.2 hx₀))
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x => (hφ_range x).1
  have hφ_x0 : φ x₀ = 1 := hφ_one rfl
  -- Show `∫ x, φ x ∂(areaMeasure g M id) > 0` using `areaMeasure_pos_of_isOpen`.
  let W : Set M := {x : M | (1 / 2 : ℝ) < φ x}
  have hW_open : IsOpen W := isOpen_lt continuous_const φ.continuous
  have hW_ne : W.Nonempty := ⟨x₀, by change (1 / 2 : ℝ) < φ x₀; linarith⟩
  have hW_pos : 0 < areaMeasure g M id W :=
    pos_iff_ne_zero.2 (areaMeasure_pos_of_isOpen hg hW_open hW_ne)
  have : IsFiniteMeasure (areaMeasure g M id) :=
    ⟨(areaMeasure_univ_ne_top g M contMDiff_id).lt_top⟩
  have hφ_int_M : Integrable φ (areaMeasure g M id) :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_pos : 0 < ∫ x, φ x ∂(areaMeasure g M id) := by
    have hW_real_pos : 0 < (areaMeasure g M id).real W :=
      ENNReal.toReal_pos hW_pos.ne' (measure_ne_top _ W)
    have hle : (1 / 2 : ℝ) * (areaMeasure g M id).real W ≤ ∫ x, φ x ∂(areaMeasure g M id) := by
      calc (1 / 2 : ℝ) * (areaMeasure g M id).real W
          = ∫ _x in W, (1 / 2 : ℝ) ∂(areaMeasure g M id) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in W, φ x ∂(areaMeasure g M id) :=
            setIntegral_mono_on (integrable_const _).integrableOn hφ_int_M.integrableOn
              hW_open.measurableSet fun x hx => le_of_lt hx
        _ ≤ ∫ x, φ x ∂(areaMeasure g M id) :=
            setIntegral_le_integral hφ_int_M (Eventually.of_forall hφ_nonneg)
    linarith
  have hlim_pos : 0 < (1 / totalVolume g) * ∫ x, φ x ∂(areaMeasure g M id) :=
    mul_pos (one_div_pos.2 (totalVolume_pos hg)) hint_pos
  have hev := (hwt φ).eventually (Ioi_mem_nhds hlim_pos)
  rw [eventually_atTop] at hev
  obtain ⟨q, hq⟩ := hev
  have hq_pos : 0 < (∑ i ∈ Finset.range q, ∫ x, φ x ∂(varifoldWeight (V i))) /
      (∑ i ∈ Finset.range q, (V i).real univ) := hq q le_rfl
  have hdenom_nonneg : 0 ≤ ∑ i ∈ Finset.range q, (V i).real univ :=
    Finset.sum_nonneg fun i _ => measureReal_nonneg
  have hnum_pos : 0 < ∑ i ∈ Finset.range q, ∫ x, φ x ∂(varifoldWeight (V i)) := by
    by_contra hle
    push Not at hle
    have hdiv_le : (∑ i ∈ Finset.range q, ∫ x, φ x ∂(varifoldWeight (V i))) /
        (∑ i ∈ Finset.range q, (V i).real univ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hle hdenom_nonneg
    linarith
  obtain ⟨i, -, hi_pos⟩ : ∃ i ∈ Finset.range q, 0 < ∫ x, φ x ∂(varifoldWeight (V i)) := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ i ∈ Finset.range q, ∫ x, φ x ∂(varifoldWeight (V i)) ≤ 0 :=
      Finset.sum_nonpos hall
    linarith
  -- From `∫ φ d\|V_i\| > 0` and `φ = 0` on `Uᶜ`, extract a compact subset `K ⊆ U` with `\|V_i\|(K) > 0`,
  -- hence `(varifoldSupport (V i) ∩ U).Nonempty` by compactness!
  have hwt_fin : IsFiniteMeasure (varifoldWeight (V i)) := by
    refine ⟨?_⟩
    rw [varifoldWeight, Measure.map_apply continuous_planePt.measurable MeasurableSet.univ,
      preimage_univ]
    exact (hVfin i).lt_top
  have hK_exists : ∃ k : ℕ, 0 < varifoldWeight (V i) {x : M | 1 / ((k : ℝ) + 1) ≤ φ x} := by
    by_contra hall
    push Not at hall
    have hnull_k : ∀ k : ℕ, varifoldWeight (V i) {x : M | 1 / ((k : ℝ) + 1) ≤ φ x} = 0 :=
      fun k => le_antisymm (hall k) bot_le
    have hpos_set : {x : M | 0 < φ x} = ⋃ k : ℕ, {x : M | 1 / ((k : ℝ) + 1) ≤ φ x} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx
        exact ⟨k, hk.le⟩
      · rintro ⟨k, hk⟩
        exact lt_of_lt_of_le (by positivity) hk
    have hpos_null : varifoldWeight (V i) {x : M | 0 < φ x} = 0 := by
      rw [hpos_set]; exact measure_iUnion_null hnull_k
    have hae0 : ∀ᵐ x ∂(varifoldWeight (V i)), φ x = 0 := by
      have h1 : ∀ᵐ x ∂(varifoldWeight (V i)), ¬ 0 < φ x := by
        rw [ae_iff]; simpa using hpos_null
      filter_upwards [h1] with x hx
      exact le_antisymm (not_lt.1 hx) (hφ_nonneg x)
    have h0 : ∫ x, φ x ∂(varifoldWeight (V i)) = 0 := integral_eq_zero_of_ae hae0
    linarith
  obtain ⟨k, hk_pos⟩ := hK_exists
  let K : Set M := {x : M | 1 / ((k : ℝ) + 1) ≤ φ x}
  have hK_compact : IsCompact K := (isClosed_le continuous_const φ.continuous).isCompact
  have hK_sub : K ⊆ U := by
    intro x hx
    by_contra hxU
    have h0 : φ x = 0 := hφ_zero hxU
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 0 := h0 ▸ hx
    have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  -- If `K ∩ varifoldSupport (V i) = ∅`, cover `K` by finitely many open sets of weight `0`.
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hmiss : ∀ x ∈ K, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ varifoldWeight (V i) O = 0 := by
    intro x hxK
    have hxU : x ∈ U := hK_sub hxK
    have hx_not_spt : x ∉ varifoldSupport (V i) := by
      intro hxs
      have hmem : x ∈ U ∩ ⋃ j : ℕ, varifoldSupport (V j) := ⟨hxU, mem_iUnion.2 ⟨i, hxs⟩⟩
      rw [hemp] at hmem
      exact hmem
    simp only [varifoldSupport, mem_ofPred_eq, not_forall, not_lt] at hx_not_spt
    obtain ⟨O, hO_open, hxO, hO_le⟩ := hx_not_spt
    exact ⟨O, hO_open, hxO, le_antisymm hO_le bot_le⟩
  choose O hO_open hxO hO_zero using hmiss
  obtain ⟨t, ht_K, ht_sub⟩ := hK_compact.elim_nhds_subcover
    (fun x : M => if hx : x ∈ K then O x hx else univ)
    (fun x hx => by simp only [hx, ↓reduceDIte]; exact (hO_open x hx).mem_nhds (hxO x hx))
  have hK_zero : varifoldWeight (V i) K = 0 := by
    refine le_antisymm ?_ bot_le
    calc varifoldWeight (V i) K
        ≤ varifoldWeight (V i) (⋃ x ∈ t, if hx : x ∈ K then O x hx else univ) :=
          measure_mono ht_sub
      _ ≤ ∑ x ∈ t, varifoldWeight (V i) (if hx : x ∈ K then O x hx else univ) :=
          measure_biUnion_finset_le t _
      _ = 0 := Finset.sum_eq_zero fun x hx => by
          have hxK : x ∈ K := ht_K x hx
          simp only [hxK, ↓reduceDIte]
          exact hO_zero x hxK
  exact hk_pos.ne' hK_zero

end MinimalEquidistribution
