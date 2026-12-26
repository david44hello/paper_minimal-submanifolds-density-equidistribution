/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.Section5Borel
public import MinimalEquidistribution.Proofs.CubeMazur
public import DistinctAreas.Main.Families

/-!
# Section 5 (Part 2): Shy Complements, Theorem 1.1, Corollary 1.3, and Theorem 1.5

Combining `CubeMazur` (`cubeMeasure_eq_zero_of_slices`, `ae_mazur_grad_on_box`), `Section3`
(`lemma_3_1`, `caratheodory_eu`), and `Section5Borel` (`isBorel_equidistGoodSet`,
`equidist_of_mem_goodSet`, `isWeightEquidistributed_of_averaged`,
`dense_supports_of_weightEquidistributed`), we prove:
* **`ae_good_on_box_general`:** unified Mazur + Rademacher + `Lemma 3.1` core on a compact box
  `B = ∏ [a_k, b_k] ⊆ (Fin R → ℝ)` for any smooth uniformly comparable `R`-parameter metric family.
* **`theorem_1_1_shy` & `theorem_1_1`:** `Met n M \ equidistGoodSet m lam κ` is shy (`IsShy`), and
  every `g ∈ equidistGoodSet m lam κ` carries `p_i → ∞` and `V_i ∈ \mathcal S_{p_i}^m(g)` satisfying
  averaged equidistribution `(1)` and weak weight equidistribution.
* **Density in `theorem_1_1`:** for almost every metric (every `g ∈ equidistGoodSet m lam κ`), the union of
  supports of `V ∈ \mathcal{IV}_m(g)` (in fact of the equidistributed `V_i ∈ \mathcal S_{p_i}^m(g)`)
  is dense in `M`.
* **`theorem_1_5`:** for any fixed metric `g₀ ∈ Met n M`, the set of conformal
  factors `u ∈ SmoothFun n M` for which `g = e^{2u} g₀` has no sequences `p_i → ∞` and
  `V_i ∈ \mathcal S_{p_i}^m(g)` with weak weight equidistribution (and density) is contained in a
  shy Borel set.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal NNReal
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Countable cover of any open subset of `Cube = ℕ → unitInterval` by rational boxes -/

/-- A rational closed box in `Cube` determined by `M₀ : ℕ` and rational endpoints `a, b : Fin M₀ → ℚ`. -/
def rationalCubeBox (M₀ : ℕ) (a b : Fin M₀ → ℚ) : Set Cube :=
  {w : Cube | ∀ k : Fin M₀, (w k.1 : ℝ) ∈ Icc ((a k : ℝ)) ((b k : ℝ))}

/-- Every open subset `Ω ⊆ Cube` is covered by the countable family of rational closed boxes
`rationalCubeBox M₀ a b ⊆ Ω` with `0 ≤ a k < b k ≤ 1`. -/
theorem exists_rational_box_mem {Ω : Set Cube} (hΩ : IsOpen Ω) {w : Cube} (hw : w ∈ Ω) :
    ∃ (M₀ : ℕ) (a b : Fin M₀ → ℚ),
      (∀ k, (0 : ℚ) ≤ a k ∧ a k < b k ∧ b k ≤ 1) ∧
      w ∈ rationalCubeBox M₀ a b ∧ rationalCubeBox M₀ a b ⊆ Ω := by
  rw [isOpen_pi_iff] at hΩ
  obtain ⟨I, U, hU_open, hsub⟩ := hΩ w hw
  let M₀ : ℕ := I.sup id + 1
  have hI_lt : ∀ k ∈ I, k < M₀ := fun k hk =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  -- For each `k : Fin M₀`, find rational `a k < b k` in `[0, 1]` containing `w k` inside `U k` (if `k ∈ I`).
  have hex_k : ∀ k : Fin M₀, ∃ (ak bk : ℚ), (0 : ℚ) ≤ ak ∧ ak < bk ∧ bk ≤ 1 ∧
      (w k.1 : ℝ) ∈ Icc (ak : ℝ) (bk : ℝ) ∧
      (k.1 ∈ I → ∀ u : unitInterval, (u : ℝ) ∈ Icc (ak : ℝ) (bk : ℝ) → u ∈ U k.1) := by
    intro k
    by_cases hkI : k.1 ∈ I
    · have hUk : IsOpen (U k.1) := (hU_open k.1 hkI).1
      have hwk : w k.1 ∈ U k.1 := (hU_open k.1 hkI).2
      rw [Metric.isOpen_iff] at hUk
      obtain ⟨r, hr, hball⟩ := hUk (w k.1) hwk
      -- Pick rationals `ak ≤ w k < bk` or `ak < w k ≤ bk` within `r / 2` of `w k` in `[0, 1]`.
      have h0le : (0 : ℝ) ≤ (w k.1 : ℝ) := (w k.1).2.1
      have hle1 : (w k.1 : ℝ) ≤ 1 := (w k.1).2.2
      by_cases hw0 : (w k.1 : ℝ) = 0
      · obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (lt_min (by linarith : (0 : ℝ) < r / 2) zero_lt_one)
        refine ⟨0, q, le_rfl, by exact_mod_cast hq0, by exact_mod_cast (hq1.le.trans (min_le_right _ _)),
          ⟨by rw [hw0]; norm_num, by rw [hw0]; exact hq0.le⟩, fun _ u hu => hball ?_⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hw0, sub_zero, abs_of_nonneg u.2.1]
        have : (u : ℝ) ≤ q := hu.2
        linarith [min_le_left (r / 2) (1 : ℝ)]
      · by_cases hw1 : (w k.1 : ℝ) = 1
        · obtain ⟨p, hp0, hp1⟩ := exists_rat_btwn
            (max_lt (by linarith : 1 - r / 2 < (1 : ℝ)) zero_lt_one)
          refine ⟨p, 1, by exact_mod_cast (le_max_right (1 - r / 2) 0 |>.trans hp0.le),
            by exact_mod_cast hp1, le_rfl,
            ⟨by rw [hw1]; exact hp1.le, by rw [hw1]; norm_num⟩, fun _ u hu => hball ?_⟩
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hw1, abs_of_nonpos (by linarith [u.2.2])]
          have : (p : ℝ) ≤ (u : ℝ) := hu.1
          linarith [le_max_left (1 - r / 2) (0 : ℝ)]
        · have hw_pos : 0 < (w k.1 : ℝ) := lt_of_le_of_ne h0le (Ne.symm hw0)
          have hw_lt1 : (w k.1 : ℝ) < 1 := lt_of_le_of_ne hle1 hw1
          obtain ⟨p, hp0, hp1⟩ := exists_rat_btwn
            (max_lt (by linarith : (w k.1 : ℝ) - r / 2 < (w k.1 : ℝ)) hw_pos)
          obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn
            (lt_min (by linarith : (w k.1 : ℝ) < (w k.1 : ℝ) + r / 2) hw_lt1)
          refine ⟨p, q,
            by exact_mod_cast ((le_max_right _ (0 : ℝ)).trans hp0.le),
            by exact_mod_cast (hp1.trans hq0),
            by exact_mod_cast (hq1.le.trans (min_le_right _ 1)),
            ⟨hp1.le, hq0.le⟩, fun _ u hu => hball ?_⟩
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
          have h1 : (w k.1 : ℝ) - r / 2 < p := lt_of_le_of_lt (le_max_left _ _) hp0
          have h2 : (q : ℝ) < (w k.1 : ℝ) + r / 2 := lt_of_lt_of_le hq1 (min_le_left _ _)
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · exact ⟨0, 1, le_rfl, zero_lt_one, le_rfl,
        ⟨by norm_num; exact (w k.1).2.1, by norm_num; exact (w k.1).2.2⟩, fun h => absurd h hkI⟩
  choose a b ha0 hab hb1 hwab hsubU using hex_k
  refine ⟨M₀, a, b, fun k => ⟨ha0 k, hab k, hb1 k⟩, hwab, fun w' hw' => hsub fun k hk => ?_⟩
  exact hsubU ⟨k, hI_lt k hk⟩ hk (w' k) (hw' ⟨k, hI_lt k hk⟩)

/-! ### Mazur, Rademacher and Lemma 3.1 on a box `B ⊆ Fin R → ℝ` -/

set_option maxHeartbeats 600000 in
/-- **Unified Mazur + Rademacher + `Lemma 3.1` theorem on a compact box `B = ∏ [a_k, b_k]`:**
Let `G : (Fin R → ℝ) → SymTensor n M` be a continuous `R`-parameter family of metrics on `B`
that is uniformly comparable (`(G y) ≤ (1 + C_comp * dist x y)² (G x)` on `B`), with smooth
directional derivatives along lines inside `U = ∏ (a_k, b_k)` given by `∑ i, (v i * c i) • dir i x`
(`c i ≠ 0`). Then for `volume`-almost every `x ∈ B`, for every `j : ℕ` and `ε > 0`, there is a
finite convex combination of normalized width realizers `V_a ∈ \mathcal S_{p_a}^m(G x)` (`p_a ≥ j`)
such that `|∑ a, θ a * traceDiscrepancy m (G x) (dir i x) (normalizeVarifold (V a))| < ε` for all
`i : Fin R`. -/
theorem ae_good_on_box_general (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1) (hM : ConnectedSpace M)
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} (hgen : IsWidthGenerator n m M lam)
    (hC : Lemma_2_1_C_Stmt (m := m) M) (hEnv : Theorem_1_6_Stmt M lam)
    (hW : WeylLawGeneral n m M lam)
    {R : ℕ} {a b : Fin R → ℝ} (hab : ∀ k, a k < b k)
    (G : (Fin R → ℝ) → SymTensor n M) (_hG_cont : Continuous G)
    (hG_met : ∀ x ∈ Set.pi univ (fun k => Icc (a k) (b k)), G x ∈ Met n M)
    (C_comp : ℝ) (hC_nn : 0 ≤ C_comp)
    (hG_comp : ∀ x ∈ Set.pi univ (fun k => Icc (a k) (b k)),
      ∀ y ∈ Set.pi univ (fun k => Icc (a k) (b k)),
      ∀ (z : M) (v : TangentSpace (𝓡 n) z),
        (G y).1 z v v ≤ (1 + C_comp * dist x y) ^ 2 * (G x).1 z v v)
    (c : Fin R → ℝ) (hc_ne : ∀ i, c i ≠ 0)
    (dir : Fin R → (Fin R → ℝ) → SymTensor n M)
    (hdir_path : ∀ x ∈ Set.pi univ (fun k => Ioo (a k) (b k)), ∀ v : Eu R,
      ∃ (γ' : ℝ → SymTensor n M) (I : Set ℝ),
        IsOpen I ∧ (0 : ℝ) ∈ I ∧ (∀ t ∈ I, G (fun i => x i + t * v i) ∈ Met n M) ∧
        HasPathDeriv (fun t => G (fun i => x i + t * v i)) γ' ∧
        γ' 0 = ∑ i : Fin R, v i • (c i • dir i x)) :
    ∀ᵐ x ∂(volume.restrict (Set.pi univ fun k => Icc (a k) (b k))),
      ∃ hx : G x ∈ Met n M, ∀ (j : ℕ) (ε : ℝ), 0 < ε →
        ∃ (L : ℕ) (p : Fin L → ℕ) (V : Fin L → Measure (Plane n M)) (θ : Fin L → ℝ),
          1 ≤ L ∧
          (∀ l, j ≤ p l ∧ 1 ≤ p l ∧ V l ∈ widthRealizerSet m lam (p l) (G x) hx) ∧
          (∀ l, 0 ≤ θ l) ∧ (∑ l, θ l = 1) ∧
          ∀ i : Fin R,
            |∑ l, θ l * traceDiscrepancy m (G x) (dir i x) (normalizeVarifold (V l))| < ε := by
  classical
  let B : Set (Fin R → ℝ) := Set.pi univ fun k => Icc (a k) (b k)
  let U : Set (Fin R → ℝ) := Set.pi univ fun k => Ioo (a k) (b k)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hU_open : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hU_sub_B : U ⊆ B := fun x hx k _ => Ioo_subset_Icc_self (hx k (mem_univ k))
  let x₀ : Fin R → ℝ := a
  have hx₀B : x₀ ∈ B := fun k _ => ⟨le_rfl, (hab k).le⟩
  obtain ⟨cW, hcW, hWeyl⟩ := hW h2 h1 hmn hM hgen
  -- Retraction `projB : (Fin R → ℝ) → (Fin R → ℝ)` clamping each coordinate into `[a k, b k]`,
  -- so `h p` and `f` are continuous on ALL of `Fin R → ℝ` while agreeing with the widths on `B`!
  let projB : (Fin R → ℝ) → (Fin R → ℝ) := fun x k => max (a k) (min (b k) (x k))
  have hprojB_cont : Continuous projB :=
    continuous_pi fun k => continuous_const.max (continuous_const.min (continuous_apply k))
  have hprojB_mem : ∀ x, projB x ∈ B := fun x k _ =>
    ⟨le_max_left _ _, max_le (hab k).le (min_le_left _ _)⟩
  have hprojB_eq : ∀ x ∈ B, projB x = x := fun x hx => funext fun k => by
    simp [projB, min_eq_right (hx k (mem_univ k)).2, max_eq_right (hx k (mem_univ k)).1]
  -- Define rescaled widths `h p` (shifted to `p + 1 ≥ 1`) and Weyl limit `f` globally via `projB`.
  let r : ℕ → ℝ := fun p => ((p + 1 : ℕ) : ℝ) ^ (-(((n - m : ℕ) : ℝ) / (n : ℝ)))
  have hr_pos : ∀ p, 0 < r p := fun p => Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨h_sub, hh_sub⟩ : ∃ h_sub : ℕ → {u : Fin R → ℝ // u ∈ B} → ℝ,
      ∀ p u, h_sub p u = (mWidth m lam (G u.1) (hG_met u.1 u.2) (p + 1)).toReal * r p :=
    ⟨fun p u => (mWidth m lam (G u.1) (hG_met u.1 u.2) (p + 1)).toReal * r p, fun _ _ => rfl⟩
  let h : ℕ → (Fin R → ℝ) → ℝ := fun p x => h_sub p ⟨projB x, hprojB_mem x⟩
  have hh_val : ∀ p (x : Fin R → ℝ) (hx : x ∈ B),
      h p x = (mWidth m lam (G x) (hG_met x hx) (p + 1)).toReal * r p := fun p x hx => by
    have hEq : (⟨projB x, hprojB_mem x⟩ : {u : Fin R → ℝ // u ∈ B}) = ⟨x, hx⟩ :=
      Subtype.ext (hprojB_eq x hx)
    change h_sub p ⟨projB x, hprojB_mem x⟩ = _
    rw [hEq, hh_sub]
  have hh_nn : ∀ p x, 0 ≤ h p x := fun p x => by
    change 0 ≤ h_sub p ⟨projB x, hprojB_mem x⟩
    rw [hh_sub]
    exact mul_nonneg ENNReal.toReal_nonneg (hr_pos p).le
  let f : (Fin R → ℝ) → ℝ := fun x =>
    cW * totalVolume (G (projB x)) ^ ((m : ℝ) / (n : ℝ))
  -- Pointwise convergence `h p x → f x` on `B`.
  have hlim : ∀ x ∈ B, Tendsto (fun p => h p x) atTop (𝓝 (f x)) := by
    intro x hx
    have h1 := (hWeyl (G (projB x)) (hG_met _ (hprojB_mem x))).comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun p => (hh_sub p ⟨projB x, hprojB_mem x⟩).symm
  -- Uniform boundedness of `h p` on `B` from `x₀ ∈ B` + diameter `D` of `B`.
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ D := by
    obtain ⟨D, hD⟩ := hB_compact.isBounded.subset_closedBall x₀
    refine ⟨max (2 * D) 0, le_max_right _ _, fun x hx y hy => ?_⟩
    have h1 : dist x x₀ ≤ D := Metric.mem_closedBall.1 (hD hx)
    have h2 : dist y x₀ ≤ D := Metric.mem_closedBall.1 (hD hy)
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
      _ ≤ 2 * D := by linarith
      _ ≤ max (2 * D) 0 := le_max_left _ _
  obtain ⟨M₀, hM₀⟩ := (hlim x₀ hx₀B).bddAbove_range
  have hM₀_le : ∀ p, h p x₀ ≤ M₀ := fun p => hM₀ ⟨p, rfl⟩
  have hM₀_nn : 0 ≤ M₀ := (hh_nn 0 x₀).trans (hM₀_le 0)
  have hwidth_comp : ∀ (x y : Fin R → ℝ) (hx : x ∈ B) (hy : y ∈ B) (p : ℕ),
      h p y ≤ (1 + C_comp * dist x y) ^ m * h p x := by
    intro x y hx hy p
    have hc1 : 0 < 1 + C_comp * dist x y := by positivity
    have h1 := mWidth_le_mul (lam := lam) (hG_met x hx) (hG_met y hy)
      hc1 (hG_comp x hx y hy) hc1 (by rw [dist_comm]; exact hG_comp y hy x hx) (p + 1)
    have hfinx : mWidth m lam (G x) (hG_met x hx) (p + 1) ≠ ⊤ :=
      (hgen.2 (G x) (hG_met x hx)).2 (p + 1) (by omega)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinx) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    rw [hh_val p x hx, hh_val p y hy]
    calc (mWidth m lam (G y) (hG_met y hy) (p + 1)).toReal * r p
        ≤ ((1 + C_comp * dist x y) ^ m * (mWidth m lam (G x) (hG_met x hx) (p + 1)).toReal) * r p :=
          mul_le_mul_of_nonneg_right h2 (hr_pos p).le
      _ = (1 + C_comp * dist x y) ^ m * ((mWidth m lam (G x) (hG_met x hx) (p + 1)).toReal * r p) := by ring
  let M_bd : ℝ := (1 + C_comp * D) ^ m * M₀
  have hM_nn : 0 ≤ M_bd := by positivity
  have hh_bd : ∀ p, ∀ x ∈ B, |h p x| ≤ M_bd := by
    intro p x hx
    rw [abs_of_nonneg (hh_nn p x)]
    calc h p x ≤ (1 + C_comp * dist x₀ x) ^ m * h p x₀ := hwidth_comp x₀ x hx₀B hx p
      _ ≤ (1 + C_comp * D) ^ m * M₀ := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ m) (hM₀_le p) (hh_nn p x₀) (by positivity)
          linarith [mul_le_mul_of_nonneg_left (hD x₀ hx₀B x hx) hC_nn]
  -- Uniform Lipschitzness of `h p` (and `f`) on `B`!
  -- Using `(1 + t)^m - 1 ≤ m * (1 + C_comp * D)^{m - 1} * t` for `0 ≤ t ≤ C_comp * D`.
  let L_real : ℝ := (m : ℝ) * (1 + C_comp * D) ^ m * C_comp * M_bd
  have hL_nn : 0 ≤ L_real := by positivity
  let L_nn : ℝ≥0 := ⟨L_real, hL_nn⟩
  have hpow_diff : ∀ t : ℝ, 0 ≤ t → t ≤ C_comp * D →
      (1 + t) ^ m - 1 ≤ (m : ℝ) * (1 + C_comp * D) ^ m * t := by
    intro t ht0 htD
    -- By induction on `m` (using `(1+t)^{k+1} - 1 = (1+t)^k * t + ((1+t)^k - 1)`):
    have haux : ∀ k : ℕ, (1 + t) ^ k - 1 ≤ (k : ℝ) * (1 + C_comp * D) ^ k * t := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : (1 + t) ^ k ≤ (1 + C_comp * D) ^ k :=
          pow_le_pow_left₀ (by linarith) (by linarith) k
        have h2 : (1 + C_comp * D) ^ k ≤ (1 + C_comp * D) ^ (k + 1) := by
          rw [pow_succ]
          exact le_mul_of_one_le_right (by positivity) (by linarith [mul_nonneg hC_nn hD0])
        have h3 : (1 + t) ^ (k + 1) - 1 = (1 + t) ^ k * t + ((1 + t) ^ k - 1) := by
          rw [pow_succ]; ring
        rw [h3, Nat.cast_succ]
        have h4 : (1 + t) ^ k * t ≤ (1 + C_comp * D) ^ (k + 1) * t :=
          mul_le_mul_of_nonneg_right (h1.trans h2) ht0
        have h5 : (k : ℝ) * (1 + C_comp * D) ^ k * t ≤ (k : ℝ) * (1 + C_comp * D) ^ (k + 1) * t := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)) ht0
        linarith
    exact haux m
  have hh_lip : ∀ p, LipschitzOnWith L_nn (h p) B := by
    intro p
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq]
    have hup : ∀ u ∈ B, ∀ v ∈ B, h p v - h p u ≤ L_real * dist u v := by
      intro u hu v hv
      have h1 := hwidth_comp u v hu hv p
      have h2 := hpow_diff (C_comp * dist u v) (mul_nonneg hC_nn dist_nonneg)
        (mul_le_mul_of_nonneg_left (hD u hu v hv) hC_nn)
      have hnn_u : 0 ≤ h p u := hh_nn p u
      have hbd_u : h p u ≤ M_bd := (le_abs_self _).trans (hh_bd p u hu)
      calc h p v - h p u
          ≤ ((1 + C_comp * dist u v) ^ m - 1) * h p u := by linarith
        _ ≤ ((m : ℝ) * (1 + C_comp * D) ^ m * (C_comp * dist u v)) * M_bd :=
            mul_le_mul h2 hbd_u hnn_u (by positivity)
        _ = L_real * dist u v := by simp only [L_real]; ring
    have h1 : h p y - h p x ≤ (L_nn : ℝ) * dist x y := hup x hx y hy
    have h2 : h p x - h p y ≤ (L_nn : ℝ) * dist x y := by
      rw [dist_comm]; exact hup y hy x hx
    exact abs_le.2 ⟨by linarith [h1], h2⟩
  have hf_lip : LipschitzOnWith L_nn f B := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hlim_d : Tendsto (fun p => dist (h p x) (h p y)) atTop (𝓝 (dist (f x) (f y))) :=
      (hlim x hx).dist (hlim y hy)
    exact le_of_tendsto hlim_d (Eventually.of_forall fun p => (hh_lip p).dist_le_mul x hx y hy)
  -- Continuity of `h p` and `f` on ALL of `Fin R → ℝ` (via `projB`!).
  have hh_cont : ∀ p, Continuous (h p) := fun p => by
    have hEq : h p = h p ∘ projB := by
      funext x
      have hpx : projB (projB x) = projB x := hprojB_eq (projB x) (hprojB_mem x)
      exact congrArg (h_sub p) (Subtype.ext hpx.symm)
    rw [hEq]
    exact (hh_lip p).continuousOn.comp_continuous hprojB_cont hprojB_mem
  have hf_cont : Continuous f := by
    have hEq : f = f ∘ projB := by
      funext x
      dsimp only [Function.comp_apply, f]
      rw [hprojB_eq (projB x) (hprojB_mem x)]
    rw [hEq]
    exact hf_lip.continuousOn.comp_continuous hprojB_cont hprojB_mem
  -- Apply `ae_mazur_grad_on_box` for EVERY `j_0 : ℕ` simultaneously!
  have hmazur_all : ∀ j₀ : ℕ, ∃ (N : ℕ → ℕ) (p_idx : ∀ k, Fin (N k) → ℕ) (θ : ∀ k, Fin (N k) → ℝ),
      (∀ k, 1 ≤ N k) ∧ (∀ k l, j₀ ≤ p_idx k l) ∧
      (∀ k l, 0 ≤ θ k l) ∧ (∀ k, ∑ l : Fin (N k), θ k l = 1) ∧
      ∀ᵐ x ∂(volume.restrict B),
        (∀ k : Fin R, x k ∈ Ioo (a k) (b k)) ∧
        DifferentiableAt ℝ f x ∧ (∀ p, DifferentiableAt ℝ (h p) x) ∧
        ∀ i : Fin R,
          Tendsto (fun k => ∑ l : Fin (N k), θ k l * fderiv ℝ (h (p_idx k l)) x (Pi.single i 1))
            atTop (𝓝 (fderiv ℝ f x (Pi.single i 1))) :=
    fun j₀ => ae_mazur_grad_on_box hab hh_cont hf_cont hh_lip hf_lip hh_bd hlim j₀
  choose N p_idx θ hN1 hp_ge hθ0 hθ1 hae_j using hmazur_all
  have hae_all : ∀ᵐ x ∂(volume.restrict B),
      (∀ k : Fin R, x k ∈ Ioo (a k) (b k)) ∧
      DifferentiableAt ℝ f x ∧ (∀ p, DifferentiableAt ℝ (h p) x) ∧
      ∀ (j₀ : ℕ) (i : Fin R),
        Tendsto (fun k => ∑ l : Fin (N j₀ k), θ j₀ k l * fderiv ℝ (h (p_idx j₀ k l)) x (Pi.single i 1))
          atTop (𝓝 (fderiv ℝ f x (Pi.single i 1))) := by
    have h1 := ae_all_iff.2 hae_j
    filter_upwards [h1] with x hx
    exact ⟨(hx 0).1, (hx 0).2.1, (hx 0).2.2.1, fun j₀ i => (hx j₀).2.2.2 i⟩
  filter_upwards [hae_all] with x ⟨hxU, hdf, hdh, hconv⟩
  have hxB : x ∈ B := hU_sub_B (fun k _ => hxU k)
  have hGx : G x ∈ Met n M := hG_met x hxB
  refine ⟨hGx, fun j ε hε => ?_⟩
  -- Step A: Compute `fderiv ℝ f x (Pi.single i 1)` using `hasDerivAt_totalVolume`.
  have hf_x_pos : 0 < f x := by
    simp only [f, hprojB_eq x hxB]
    exact mul_pos hcW (Real.rpow_pos_of_pos (totalVolume_pos hGx) _)
  have hf_partial : ∀ i : Fin R,
      fderiv ℝ f x (Pi.single i 1) =
        f x * ((m : ℝ) / (n : ℝ)) * (1 / totalVolume (G x)) * (c i / 2) *
          ∫ z, planeTrace (G x) (dir i x) ⟨z, ⊤⟩ ∂(areaMeasure (G x) M id) := by
    intro i
    obtain ⟨γ', I, hI_open, h0I, hI_met, hγ', hγ'0⟩ :=
      hdir_path x (fun k _ => hxU k) (EuclideanSpace.single i (1 : ℝ))
    have hline_eq : ∀ t : ℝ, (fun k : Fin R => x k + t * (EuclideanSpace.single i (1 : ℝ)) k) =
        x + t • Pi.single i (1 : ℝ) := by
      intro t; funext k
      have hs : (EuclideanSpace.single i (1 : ℝ)) k = (Pi.single i (1 : ℝ) : Fin R → ℝ) k := by
        simp [EuclideanSpace.single, Pi.single_apply]
      rw [hs]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hγ'_eq : γ' 0 = c i • dir i x := by
      rw [hγ'0]
      rw [Finset.sum_eq_single i]
      · have hs : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp [EuclideanSpace.single]
        rw [hs, one_smul]
      · intro k _ hki
        have hs : (EuclideanSpace.single i (1 : ℝ)) k = 0 := by
          simp [EuclideanSpace.single, hki]
        rw [hs, zero_smul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hvol_d : HasDerivAt (fun t : ℝ => cW * totalVolume (G (x + t • Pi.single i (1 : ℝ))) ^ ((m : ℝ) / (n : ℝ)))
        (cW * ((m : ℝ) / (n : ℝ)) * totalVolume (G x) ^ (((m : ℝ) / (n : ℝ)) - 1) *
          ((∫ z, planeTrace (G x) (c i • dir i x) ⟨z, ⊤⟩ ∂(areaMeasure (G x) M id)) / 2)) 0 := by
      have h0_eq : G (fun k => x k + (0 : ℝ) * (EuclideanSpace.single i (1 : ℝ)) k) = G x := by
        congr 1; funext k; simp
      have hdv := hasDerivAt_totalVolume hγ' (by rw [h0_eq]; exact hGx)
      rw [h0_eq, hγ'_eq] at hdv
      have hdv' : HasDerivAt (fun t : ℝ => totalVolume (G (x + t • Pi.single i (1 : ℝ))))
          ((∫ z, planeTrace (G x) (c i • dir i x) ⟨z, ⊤⟩ ∂(areaMeasure (G x) M id)) / 2) 0 :=
        hdv.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp only; rw [hline_eq t])
      have h0_eq' : totalVolume (G (x + (0 : ℝ) • Pi.single i (1 : ℝ))) = totalVolume (G x) := by
        simp
      have hrp := (hdv'.rpow_const (p := (m : ℝ) / (n : ℝ))
        (Or.inl (by rw [h0_eq']; exact (totalVolume_pos hGx).ne'))).const_mul cW
      rw [h0_eq'] at hrp
      refine hrp.congr_deriv ?_
      ring
    -- On a neighbourhood of `0`, `x + t • Pi.single i 1 ∈ B`, so `f (x + t • Pi.single i 1)` agrees!
    have hev_f : (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ))) =ᶠ[𝓝 0]
        fun t : ℝ => cW * totalVolume (G (x + t • Pi.single i (1 : ℝ))) ^ ((m : ℝ) / (n : ℝ)) := by
      have hcont_line : Continuous (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • Pi.single i (1 : ℝ) ∈ U :=
        hcont_line.continuousAt.eventually (by simpa using hU_open.mem_nhds (fun k _ => hxU k))
      filter_upwards [hnhds] with t ht
      simp only [f, hprojB_eq _ (hU_sub_B ht)]
    have hfd_line : HasDerivAt (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ)))
        (fderiv ℝ f x (Pi.single i 1)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
      have hdf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
        simpa using hdf.hasFDerivAt
      exact hdf0.comp_hasDerivAt 0 h1
    have heq_d := (hfd_line.congr_of_eventuallyEq hev_f.symm).unique hvol_d
    rw [heq_d]
    have htr_smul : ∫ z, planeTrace (G x) (c i • dir i x) ⟨z, ⊤⟩ ∂(areaMeasure (G x) M id) =
        c i * ∫ z, planeTrace (G x) (dir i x) ⟨z, ⊤⟩ ∂(areaMeasure (G x) M id) := by
      simp_rw [planeTrace_smul, integral_const_mul]
    rw [htr_smul]
    have hvpos : 0 < totalVolume (G x) := totalVolume_pos hGx
    have hrpow_sub : totalVolume (G x) ^ (((m : ℝ) / (n : ℝ)) - 1) =
        totalVolume (G x) ^ ((m : ℝ) / (n : ℝ)) / totalVolume (G x) := by
      rw [Real.rpow_sub hvpos, Real.rpow_one]
    rw [hrpow_sub]
    simp only [f, hprojB_eq x hxB]
    ring
  -- Step B: For each `p : ℕ`, apply `lemma_3_1` + `caratheodory_eu` to get an `(R + 1)`-term
  -- convex combination of width realizers `V_p b ∈ S_{p+1}^m(G x)` matching `∇ h_p(x)`.
  have hreal_p : ∀ p : ℕ, ∃ (w_p : Fin (R + 1) → ℝ) (V_p : Fin (R + 1) → Measure (Plane n M)),
      (∀ b, 0 ≤ w_p b) ∧ (∑ b, w_p b = 1) ∧
      (∀ b, V_p b ∈ widthRealizerSet m lam (p + 1) (G x) hGx) ∧
      ∀ i : Fin R,
        fderiv ℝ (h p) x (Pi.single i 1) =
          h p x * (c i / 2) *
            ∑ b : Fin (R + 1), w_p b *
              ∫ P, planeTrace (G x) (dir i x) P ∂(normalizeVarifold (V_p b)) := by
    intro p
    let g_eu : Eu R → SymTensor n M := fun y => G y.ofLp
    let s₀ : Eu R := WithLp.toLp 2 x
    let grad_ω : Eu R := WithLp.toLp 2 fun i : Fin R => (r p)⁻¹ * fderiv ℝ (h p) x (Pi.single i 1)
    have h0_eu : g_eu s₀ ∈ Met n M := hGx
    have hmem_hull := lemma_3_1 h2 h1 hmn hM hgen hC hEnv (p := p + 1) (by omega)
      g_eu s₀ h0_eu (fun i => c i • dir i x) grad_ω (fun v => by
        obtain ⟨γ', I, hI_open, h0I, hI_met, hγ', hγ'0⟩ := hdir_path x (fun k _ => hxU k) v
        have hline_g : (fun t => g_eu (s₀ + t • v)) = fun t => G (fun i => x i + t * v i) := by
          funext t; congr 1
        refine ⟨γ', I, hI_open, h0I, fun t ht => by rw [congrFun hline_g t]; exact hI_met t ht,
          by rw [hline_g]; exact hγ', hγ'0, ?_⟩
        -- Show `t ↦ w_{p+1}(g_eu (s₀ + t • v))` has derivative `∑ i, v i * grad_ω i` at `0`!
        have hcont_line : Continuous (fun t : ℝ => x + t • v.ofLp) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v.ofLp ∈ U :=
          hcont_line.continuousAt.eventually (by simpa using hU_open.mem_nhds (fun k _ => hxU k))
        have hev_w : (fun t : ℝ => (r p)⁻¹ * h p (x + t • v.ofLp)) =ᶠ[𝓝 0]
            (fun t : ℝ => if h' : g_eu (s₀ + t • v) ∈ Met n M then
              (mWidth m lam (g_eu (s₀ + t • v)) h' (p + 1)).toReal else 0) := by
          filter_upwards [hnhds] with t ht
          have hmemB : x + t • v.ofLp ∈ B := hU_sub_B ht
          have hmt : g_eu (s₀ + t • v) ∈ Met n M := hG_met _ hmemB
          rw [dite_eq_left hmt, hh_val p _ hmemB]
          change (r p)⁻¹ * ((mWidth m lam (G (x + t • v.ofLp)) hmt (p + 1)).toReal * r p) =
            (mWidth m lam (G (x + t • v.ofLp)) hmt (p + 1)).toReal
          rw [mul_comm _ (r p), ← mul_assoc, inv_mul_cancel₀ (hr_pos p).ne', one_mul]
        have hd_line : HasDerivAt (fun t : ℝ => x + t • v.ofLp) v.ofLp 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.ofLp).const_add x
        have hdh0 : HasFDerivAt (h p) (fderiv ℝ (h p) x) (x + (0 : ℝ) • v.ofLp) := by
          simpa using (hdh p).hasFDerivAt
        have hd_comp : HasDerivAt (fun t : ℝ => h p (x + t • v.ofLp)) (fderiv ℝ (h p) x v.ofLp) 0 := by
          simpa [Function.comp_def] using hdh0.comp_hasDerivAt 0 hd_line
        have hd_h : HasDerivAt (fun t : ℝ => (r p)⁻¹ * h p (x + t • v.ofLp))
            ((r p)⁻¹ * fderiv ℝ (h p) x v.ofLp) 0 :=
          hd_comp.const_mul (r p)⁻¹
        have hv_sum : v.ofLp = ∑ i : Fin R, v i • Pi.single i (1 : ℝ) := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        have hd_eq : (r p)⁻¹ * fderiv ℝ (h p) x v.ofLp = ∑ i : Fin R, v i * grad_ω i := by
          conv_lhs => rw [hv_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_eq_mul]
          simp only [grad_ω]
          ring
        rw [hd_eq] at hd_h
        exact hd_h.congr_of_eventuallyEq hev_w.symm)
    -- Nonemptiness of the compact image `Kset` follows from `grad_ω ∈ convexHull ℝ Kset`.
    let Kset : Set (Eu R) := {y : Eu R | ∃ V ∈ widthRealizerSet m lam (p + 1) (G x) hGx,
      ∀ i : Fin R, y i = massDerivative (G x) (c i • dir i x) V}
    have hKne : Kset.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      change grad_ω ∈ convexHull ℝ Kset at hmem_hull
      rw [hemp, convexHull_empty] at hmem_hull
      exact hmem_hull
    obtain ⟨w_p, y_p, hw0, hw1, hyK, hsum⟩ := caratheodory_eu hKne hmem_hull
    choose V_p hVp hyVp using hyK
    refine ⟨w_p, V_p, hw0, hw1, hVp, fun i => ?_⟩
    have hcoord := congrArg (fun z : Eu R => z i) hsum
    have hLHS : (∑ b : Fin (R + 1), w_p b • y_p b) i =
        ∑ b : Fin (R + 1), w_p b * massDerivative (G x) (c i • dir i x) (V_p b) := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun b _ => by rw [hyVp b i]
    have hRHS : grad_ω i = (r p)⁻¹ * fderiv ℝ (h p) x (Pi.single i 1) := rfl
    rw [hLHS, hRHS] at hcoord
    have hVp_pos : ∀ b, 0 < (V_p b) univ := fun b => by
      rw [(hVp b).2]; exact lt_of_lt_of_le (hgen.2 (G x) hGx).1 (mWidth_one_le (G x) hGx (by omega))
    have hVp_fin : ∀ b, (V_p b) univ ≠ ⊤ := fun b => by
      rw [(hVp b).2]; exact (hgen.2 (G x) hGx).2 (p + 1) (by omega)
    have hmd_eq : ∀ b, massDerivative (G x) (c i • dir i x) (V_p b) =
        (mWidth m lam (G x) hGx (p + 1)).toReal * (c i / 2) *
          ∫ P, planeTrace (G x) (dir i x) P ∂(normalizeVarifold (V_p b)) := by
      intro b
      rw [integral_normalizeVarifold (hVp_pos b) (hVp_fin b)]
      have hreal_V : (V_p b).real univ = (mWidth m lam (G x) hGx (p + 1)).toReal := by
        rw [measureReal_def, (hVp b).2]
      have hpos_w : 0 < (mWidth m lam (G x) hGx (p + 1)).toReal :=
        ENNReal.toReal_pos (lt_of_lt_of_le (hgen.2 (G x) hGx).1 (mWidth_one_le (G x) hGx (by omega))).ne'
          ((hgen.2 (G x) hGx).2 (p + 1) (by omega))
      rw [hreal_V, massDerivative]
      simp_rw [planeTrace_smul, mul_div_assoc, integral_const_mul]
      rw [integral_div]
      field_simp [hpos_w.ne']
    have hmul_r : fderiv ℝ (h p) x (Pi.single i 1) = r p * ((r p)⁻¹ * fderiv ℝ (h p) x (Pi.single i 1)) :=
      (mul_inv_cancel_left₀ (hr_pos p).ne' _).symm
    rw [hmul_r, ← hcoord]
    simp_rw [hmd_eq]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hh_eq : h p x = (mWidth m lam (G x) hGx (p + 1)).toReal * r p := hh_val p x hxB
    rw [hh_eq]; ring
  choose w_p V_p hw_p0 hw_p1 hV_p hderiv_p using hreal_p
  -- Step C: Uniform trace bound `C_tr` over `i : Fin R` at `G x`, then choose `j₁ ≥ j` and `k`!
  have htr_bd : ∃ C_tr : ℝ, 0 ≤ C_tr ∧ ∀ (i : Fin R) (P : Plane n M), |planeTrace (G x) (dir i x) P| ≤ C_tr := by
    have hex_i : ∀ i : Fin R, ∃ C : ℝ, ∀ P : Plane n M, |planeTrace (G x) (dir i x) P| ≤ C :=
      fun i => Density.exists_abs_planeTrace_le hGx (dir i x)
    choose Ci hCi using hex_i
    refine ⟨∑ i : Fin R, max (Ci i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _, fun i P => ?_⟩
    exact (hCi i P).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun k _ => le_max_right (Ci k) 0) (Finset.mem_univ i)))
  obtain ⟨C_tr, hCtr_nn, hCtr⟩ := htr_bd
  -- Choose `j₁ ≥ j` such that for all `p ≥ j₁`, `|h p x - f x| < (ε / 4) * f x / (C_tr + 1)`.
  have hlim_x : Tendsto (fun p => h p x) atTop (𝓝 (f x)) := hlim x hxB
  obtain ⟨J₀, hJ₀⟩ := (Metric.tendsto_atTop.1 hlim_x)
    ((ε / 4) * f x / (C_tr + 1)) (by positivity)
  let j₁ : ℕ := max j J₀
  -- Choose `k : ℕ` so large that for EVERY `i : Fin R`,
  -- `|∑ l, θ j₁ k l * fderiv ℝ (h (p_idx j₁ k l)) x (Pi.single i 1) - fderiv ℝ f x (Pi.single i 1)|
  --   < (ε / 4) * f x * (|c i| / 2)`.
  have hex_k : ∃ k : ℕ, ∀ i : Fin R,
      |∑ l : Fin (N j₁ k), θ j₁ k l * fderiv ℝ (h (p_idx j₁ k l)) x (Pi.single i 1) -
        fderiv ℝ f x (Pi.single i 1)| < (ε / 4) * f x * (|c i| / 2) := by
    have hev_i : ∀ i : Fin R, ∀ᶠ k in atTop,
        |∑ l : Fin (N j₁ k), θ j₁ k l * fderiv ℝ (h (p_idx j₁ k l)) x (Pi.single i 1) -
          fderiv ℝ f x (Pi.single i 1)| < (ε / 4) * f x * (|c i| / 2) := fun i => by
      have hcpos : 0 < (ε / 4) * f x * (|c i| / 2) :=
        mul_pos (mul_pos (by linarith) hf_x_pos) (half_pos (abs_pos.2 (hc_ne i)))
      obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 (hconv j₁ i) _ hcpos
      exact Filter.eventually_atTop.2 ⟨K₀, fun k hk => by simpa [Real.dist_eq] using hK₀ k hk⟩
    have hall := (Filter.eventually_all.2 hev_i).exists
    exact hall
  obtain ⟨k, hk⟩ := hex_k
  -- Flatten `(l : Fin (N j₁ k), b : Fin (R + 1))` via `finProdFinEquiv : Fin (N j₁ k) × Fin (R + 1) ≃ Fin (N j₁ k * (R + 1))`.
  let e_flat := (finProdFinEquiv (m := N j₁ k) (n := R + 1)).symm
  let L : ℕ := N j₁ k * (R + 1)
  have hL1 : 1 ≤ L := Nat.mul_pos (hN1 j₁ k) (Nat.succ_pos R)
  let p_out : Fin L → ℕ := fun idx => p_idx j₁ k (e_flat idx).1 + 1
  let V_out : Fin L → Measure (Plane n M) := fun idx => V_p (p_idx j₁ k (e_flat idx).1) (e_flat idx).2
  let θ_out : Fin L → ℝ := fun idx => θ j₁ k (e_flat idx).1 * w_p (p_idx j₁ k (e_flat idx).1) (e_flat idx).2
  refine ⟨L, p_out, V_out, θ_out, hL1, fun idx => ?_, fun idx => ?_, ?_, fun i => ?_⟩
  · have hge := hp_ge j₁ k (e_flat idx).1
    have hj_le : j ≤ j₁ := le_max_left j J₀
    dsimp only [p_out]
    exact ⟨by omega, by omega, hV_p _ _⟩
  · exact mul_nonneg (hθ0 j₁ k _) (hw_p0 _ _)
  · have hsum_prod : ∑ idx : Fin L, θ_out idx =
        ∑ q : Fin (N j₁ k) × Fin (R + 1), θ j₁ k q.1 * w_p (p_idx j₁ k q.1) q.2 :=
      Fintype.sum_equiv e_flat _ _ (fun _ => rfl)
    rw [hsum_prod, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hw_p1, mul_one, hθ1]
  · -- Estimate `|∑ idx, θ_out idx * traceDiscrepancy m (G x) (dir i x) (normalizeVarifold (V_out idx))| < ε`!
    have hsum_flat : ∑ idx : Fin L, θ_out idx *
          traceDiscrepancy m (G x) (dir i x) (normalizeVarifold (V_out idx)) =
        ∑ l : Fin (N j₁ k), θ j₁ k l *
          ∑ b : Fin (R + 1), w_p (p_idx j₁ k l) b *
            traceDiscrepancy m (G x) (dir i x) (normalizeVarifold (V_p (p_idx j₁ k l) b)) := by
      have h1 : ∑ idx : Fin L, θ_out idx *
            traceDiscrepancy m (G x) (dir i x) (normalizeVarifold (V_out idx)) =
          ∑ q : Fin (N j₁ k) × Fin (R + 1),
            (θ j₁ k q.1 * w_p (p_idx j₁ k q.1) q.2) *
              traceDiscrepancy m (G x) (dir i x) (normalizeVarifold (V_p (p_idx j₁ k q.1) q.2)) :=
        Fintype.sum_equiv e_flat _ _ (fun _ => rfl)
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsum_flat]
    -- Let `T l := ∑ b, w_p (p_idx j₁ k l) b * ∫ P, planeTrace (G x) (dir i x) P ∂(normalizeVarifold (V_p ... b))`.
    let mean_i : ℝ := (m : ℝ) / (n : ℝ) * ((1 / totalVolume (G x)) *
      ∫ z, planeTrace (G x) (dir i x) ⟨z, ⊤⟩ ∂(areaMeasure (G x) M id))
    let T_avg : Fin (N j₁ k) → ℝ := fun l =>
      ∑ b : Fin (R + 1), w_p (p_idx j₁ k l) b *
        ∫ P, planeTrace (G x) (dir i x) P ∂(normalizeVarifold (V_p (p_idx j₁ k l) b))
    have hT_bd : ∀ l, |T_avg l| ≤ C_tr := fun l => by
      calc |T_avg l|
          ≤ ∑ b : Fin (R + 1), |w_p (p_idx j₁ k l) b *
              ∫ P, planeTrace (G x) (dir i x) P ∂(normalizeVarifold (V_p (p_idx j₁ k l) b))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b : Fin (R + 1), w_p (p_idx j₁ k l) b * C_tr := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul, abs_of_nonneg (hw_p0 _ b)]
            refine mul_le_mul_of_nonneg_left ?_ (hw_p0 _ b)
            have hVp_pos : 0 < (V_p (p_idx j₁ k l) b) univ := by
              rw [(hV_p _ b).2]
              exact lt_of_lt_of_le (hgen.2 (G x) hGx).1 (mWidth_one_le (G x) hGx (by omega))
            have hVp_fin : (V_p (p_idx j₁ k l) b) univ ≠ ⊤ := by
              rw [(hV_p _ b).2]; exact (hgen.2 (G x) hGx).2 _ (by omega)
            rw [integral_normalizeVarifold hVp_pos hVp_fin]
            have hreal_pos : 0 < (V_p (p_idx j₁ k l) b).real univ := by
              rw [measureReal_def]; exact ENNReal.toReal_pos hVp_pos.ne' hVp_fin
            rw [abs_div, abs_of_pos hreal_pos, div_le_iff₀ hreal_pos]
            have : IsFiniteMeasure (V_p (p_idx j₁ k l) b) := ⟨hVp_fin.lt_top⟩
            calc |∫ P, planeTrace (G x) (dir i x) P ∂(V_p (p_idx j₁ k l) b)|
                ≤ ∫ P, |planeTrace (G x) (dir i x) P| ∂(V_p (p_idx j₁ k l) b) :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _P, C_tr ∂(V_p (p_idx j₁ k l) b) :=
                  integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                    (integrable_const _) (Eventually.of_forall fun P => hCtr i P)
              _ = C_tr * (V_p (p_idx j₁ k l) b).real univ := by rw [integral_const, smul_eq_mul, mul_comm]
        _ = C_tr := by rw [← Finset.sum_mul, hw_p1, one_mul]
    -- Rewrite the target sum as `(∑ l, θ j₁ k l * T_avg l) - mean_i`.
    have htarget_eq : (∑ l : Fin (N j₁ k), θ j₁ k l *
          ∑ b : Fin (R + 1), w_p (p_idx j₁ k l) b *
            traceDiscrepancy m (G x) (dir i x) (normalizeVarifold (V_p (p_idx j₁ k l) b))) =
        (∑ l : Fin (N j₁ k), θ j₁ k l * T_avg l) - mean_i := by
      have hinner : ∀ l, ∑ b : Fin (R + 1), w_p (p_idx j₁ k l) b *
            traceDiscrepancy m (G x) (dir i x) (normalizeVarifold (V_p (p_idx j₁ k l) b)) =
          T_avg l - mean_i := fun l => by
        simp only [traceDiscrepancy, T_avg, mean_i, mul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hw_p1, one_mul]
      simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hθ1, one_mul]
    rw [htarget_eq]
    -- Compare `f x * (c i / 2) * ((∑ l, θ l * T_avg l) - mean_i)` against `∑ l, θ l * ∂_i h_{p_l} - ∂_i f`!
    have hfac_pos : 0 < f x * (|c i| / 2) := mul_pos hf_x_pos (half_pos (abs_pos.2 (hc_ne i)))
    suffices hmul : f x * (|c i| / 2) * |(∑ l : Fin (N j₁ k), θ j₁ k l * T_avg l) - mean_i| <
        f x * (|c i| / 2) * ε by
      exact lt_of_mul_lt_mul_left hmul hfac_pos.le
    have hident : f x * (c i / 2) * ((∑ l : Fin (N j₁ k), θ j₁ k l * T_avg l) - mean_i) =
        ((∑ l : Fin (N j₁ k), θ j₁ k l * fderiv ℝ (h (p_idx j₁ k l)) x (Pi.single i 1)) -
          fderiv ℝ f x (Pi.single i 1)) +
        ∑ l : Fin (N j₁ k), θ j₁ k l * ((f x - h (p_idx j₁ k l) x) * (c i / 2) * T_avg l) := by
      have h1 : f x * (c i / 2) * mean_i = fderiv ℝ f x (Pi.single i 1) := by
        rw [hf_partial i]; simp only [mean_i]; ring
      have h2 : ∀ l, fderiv ℝ (h (p_idx j₁ k l)) x (Pi.single i 1) =
          h (p_idx j₁ k l) x * (c i / 2) * T_avg l := fun l => hderiv_p (p_idx j₁ k l) i
      simp_rw [h2]
      rw [← h1, mul_sub, Finset.mul_sum, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => by ring
    have habs_lhs : f x * (|c i| / 2) * |(∑ l : Fin (N j₁ k), θ j₁ k l * T_avg l) - mean_i| =
        |f x * (c i / 2) * ((∑ l : Fin (N j₁ k), θ j₁ k l * T_avg l) - mean_i)| := by
      rw [abs_mul, abs_mul, abs_of_pos hf_x_pos, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [habs_lhs, hident]
    have hterm1 : |((∑ l : Fin (N j₁ k), θ j₁ k l * fderiv ℝ (h (p_idx j₁ k l)) x (Pi.single i 1)) -
          fderiv ℝ f x (Pi.single i 1))| < (ε / 4) * f x * (|c i| / 2) := hk i
    have hterm2 : |∑ l : Fin (N j₁ k), θ j₁ k l * ((f x - h (p_idx j₁ k l) x) * (c i / 2) * T_avg l)| ≤
        (ε / 4) * f x * (|c i| / 2) := by
      calc |∑ l : Fin (N j₁ k), θ j₁ k l * ((f x - h (p_idx j₁ k l) x) * (c i / 2) * T_avg l)|
          ≤ ∑ l : Fin (N j₁ k), |θ j₁ k l * ((f x - h (p_idx j₁ k l) x) * (c i / 2) * T_avg l)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : Fin (N j₁ k), θ j₁ k l * ((ε / 4) * f x * (|c i| / 2)) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul, abs_of_nonneg (hθ0 j₁ k l), abs_mul, abs_mul, abs_div,
              abs_of_pos (two_pos : (0 : ℝ) < 2)]
            refine mul_le_mul_of_nonneg_left ?_ (hθ0 j₁ k l)
            have hpl_ge : J₀ ≤ p_idx j₁ k l := le_trans (le_max_right j J₀) (hp_ge j₁ k l)
            have hdiff_h : |f x - h (p_idx j₁ k l) x| < (ε / 4) * f x / (C_tr + 1) := by
              have h1 := hJ₀ (p_idx j₁ k l) hpl_ge
              rwa [Real.dist_eq, abs_sub_comm] at h1
            have h1 : |f x - h (p_idx j₁ k l) x| * (|c i| / 2) * |T_avg l| ≤
                ((ε / 4) * f x / (C_tr + 1)) * (|c i| / 2) * C_tr := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hdiff_h.le (by positivity))
                (hT_bd l) (abs_nonneg _) (by positivity)
            have h2 : ((ε / 4) * f x / (C_tr + 1)) * (|c i| / 2) * C_tr ≤
                (ε / 4) * f x * (|c i| / 2) := by
              have hcfrac : C_tr / (C_tr + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
              calc ((ε / 4) * f x / (C_tr + 1)) * (|c i| / 2) * C_tr
                  = (C_tr / (C_tr + 1)) * ((ε / 4) * f x * (|c i| / 2)) := by ring
                _ ≤ 1 * ((ε / 4) * f x * (|c i| / 2)) :=
                    mul_le_mul_of_nonneg_right hcfrac (by positivity)
                _ = (ε / 4) * f x * (|c i| / 2) := one_mul _
            exact h1.trans h2
        _ = (ε / 4) * f x * (|c i| / 2) := by rw [← Finset.sum_mul, hθ1, one_mul]
    have htri := abs_add_le
      ((∑ l : Fin (N j₁ k), θ j₁ k l * fderiv ℝ (h (p_idx j₁ k l)) x (Pi.single i 1)) -
        fderiv ℝ f x (Pi.single i 1))
      (∑ l : Fin (N j₁ k), θ j₁ k l * ((f x - h (p_idx j₁ k l) x) * (c i / 2) * T_avg l))
    have hquarter : (ε / 4) * f x * (|c i| / 2) + (ε / 4) * f x * (|c i| / 2) =
        f x * (|c i| / 2) * (ε / 2) := by ring
    have hhalf_lt : f x * (|c i| / 2) * (ε / 2) < f x * (|c i| / 2) * ε :=
      mul_lt_mul_of_pos_left (by linarith) hfac_pos
    linarith

/-! ### Uniform metric comparability on compact boxes for affine and conformal families -/

/-- On a compact box `B ⊆ (Fin R → ℝ)` mapped into `Met n M` by an affine family
`G x = g₀ + ∑ i, (c i * x i) • κ i`, there is a uniform comparability constant `C_comp ≥ 0`
such that `(G y).1 z v v ≤ (1 + C_comp * dist x y)² * (G x).1 z v v` for all `x, y ∈ B`. -/
theorem exists_uniform_comp_affine {R : ℕ} {a b : Fin R → ℝ}
    (g₀ : SymTensor n M) (c : Fin R → ℝ) (κ : Fin R → SymTensor n M)
    (hmet : ∀ x ∈ Set.pi univ (fun k => Icc (a k) (b k)),
      g₀ + ∑ i : Fin R, (c i * x i) • κ i ∈ Met n M) :
    ∃ C_comp : ℝ, 0 ≤ C_comp ∧
      ∀ x ∈ Set.pi univ (fun k => Icc (a k) (b k)),
      ∀ y ∈ Set.pi univ (fun k => Icc (a k) (b k)),
      ∀ (z : M) (v : TangentSpace (𝓡 n) z),
        (g₀ + ∑ i : Fin R, (c i * y i) • κ i).1 z v v ≤
          (1 + C_comp * dist x y) ^ 2 * (g₀ + ∑ i : Fin R, (c i * x i) • κ i).1 z v v := by
  classical
  let B : Set (Fin R → ℝ) := Set.pi univ fun k => Icc (a k) (b k)
  let G : (Fin R → ℝ) → SymTensor n M := fun x => g₀ + ∑ i : Fin R, (c i * x i) • κ i
  have hG_cont : Continuous G :=
    continuous_const.add (continuous_finsetSum _ fun i _ =>
      (continuous_const.mul (continuous_apply i)).smul continuous_const)
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  -- For each `x ∈ B`, find an open nhd `W x` and constant `C x ≥ 0` where
  -- `|(κ i).1 z v v| ≤ C x * (G x').1 z v v` for all `x' ∈ W x` and all `i : Fin R`.
  have hloc : ∀ x ∈ B, ∃ (W : Set (Fin R → ℝ)) (Cx : ℝ), IsOpen W ∧ x ∈ W ∧ 0 ≤ Cx ∧
      ∀ x' ∈ W, ∀ (i : Fin R) (z : M) (v : TangentSpace (𝓡 n) z),
        |(κ i).1 z v v| ≤ Cx * (G x').1 z v v := by
    intro x hx
    have hGx : G x ∈ Met n M := hmet x hx
    -- For each `i : Fin R`, apply `exists_comparison_path` to `t ↦ G x + t • κ i`.
    have hbd_i : ∀ i : Fin R, ∃ Ki : ℝ, 0 ≤ Ki ∧ ∀ (z : M) (v : TangentSpace (𝓡 n) z),
        |(κ i).1 z v v| ≤ Ki * (G x).1 z v v := by
      intro i
      obtain ⟨ε, hε, L, hL, _, hcomp⟩ :=
        exists_comparison_path (hasPathDeriv_line (G x) (κ i)) (t₀ := 0)
          (by rw [zero_smul, add_zero]; exact hGx)
      let t := ε / 2
      have ht_pos : 0 < t := half_pos hε
      have ht_lt : |t - 0| < ε := by
        rw [sub_zero, abs_of_pos ht_pos]; change ε / 2 < ε; linarith
      have hnt_lt : |-t - 0| < ε := by
        rw [sub_zero, abs_neg, abs_of_pos ht_pos]; change ε / 2 < ε; linarith
      have h0_lt : |(0 : ℝ) - 0| < ε := by rw [sub_self, abs_zero]; exact hε
      have h1Lt : 1 ≤ 1 + L * t := by nlinarith [hL, ht_pos]
      refine ⟨((1 + L * t) ^ 2 - 1) / t, div_nonneg (by nlinarith) ht_pos.le, fun z v => ?_⟩
      have hpos_v : 0 ≤ (G x).1 z v v := Continuity.nonneg_of_mem hGx z v
      have h1 := hcomp 0 t h0_lt ht_lt z v
      have h2 := hcomp 0 (-t) h0_lt hnt_lt z v
      rw [zero_smul, add_zero, sub_zero, abs_of_pos ht_pos] at h1
      rw [zero_smul, add_zero, sub_zero, abs_neg, abs_of_pos ht_pos] at h2
      have h1' : (G x).1 z v v + t * (κ i).1 z v v ≤ (1 + L * t) ^ 2 * (G x).1 z v v := h1
      have h2' : (G x).1 z v v + (-t) * (κ i).1 z v v ≤ (1 + L * t) ^ 2 * (G x).1 z v v := h2
      rw [abs_le]
      constructor
      · rw [div_mul_eq_mul_div, ← neg_div, div_le_iff₀ ht_pos]
        linarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ ht_pos]
        linarith
    choose Ki hKi0 hKi using hbd_i
    let K : ℝ := ∑ i : Fin R, Ki i
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => hKi0 i
    -- Use `Continuity.eventually_comparable` around `G x` with `c = 2`.
    have hnhds : {x' : Fin R → ℝ | ∀ (z : M) (v : TangentSpace (𝓡 n) z),
        (G x').1 z v v ≤ 2 ^ 2 * (G x).1 z v v ∧ (G x).1 z v v ≤ 2 ^ 2 * (G x').1 z v v} ∈ 𝓝 x :=
      hG_cont.continuousAt (Continuity.eventually_comparable hGx (by norm_num : (1 : ℝ) < 2))
    rw [mem_nhds_iff] at hnhds
    obtain ⟨W, hW_sub, hW_open, hxW⟩ := hnhds
    refine ⟨W, 4 * K, hW_open, hxW, by positivity, fun x' hx' i z v => ?_⟩
    have hcomp_x' := (hW_sub hx' z v).2
    have hKi_le : Ki i ≤ K := Finset.single_le_sum (fun j _ => hKi0 j) (Finset.mem_univ i)
    calc |(κ i).1 z v v|
        ≤ Ki i * (G x).1 z v v := hKi i z v
      _ ≤ K * (G x).1 z v v := mul_le_mul_of_nonneg_right hKi_le (Continuity.nonneg_of_mem hGx z v)
      _ ≤ K * (2 ^ 2 * (G x').1 z v v) := mul_le_mul_of_nonneg_left hcomp_x' hK0
      _ = 4 * K * (G x').1 z v v := by ring
  choose W Cx hW_open hxW hCx0 hCx using hloc
  obtain ⟨t, htB, ht_sub⟩ := hB_compact.elim_nhds_subcover
    (fun x => if hx : x ∈ B then W x hx else univ)
    (fun x hx => by simp only [hx, ↓reduceDIte]; exact (hW_open x hx).mem_nhds (hxW x hx))
  let C_tot : ℝ := ∑ x ∈ t, if hx : x ∈ B then Cx x hx else 0
  have hC_tot0 : 0 ≤ C_tot := Finset.sum_nonneg fun x _ => by
    split_ifs with hx; exact hCx0 x hx; exact le_rfl
  let C_comp : ℝ := (∑ i : Fin R, |c i|) * C_tot
  refine ⟨C_comp, by positivity, fun x hx y hy z v => ?_⟩
  -- Pick `x₀ ∈ t` with `x ∈ W x₀`.
  have hx_cov := ht_sub hx
  simp only [mem_iUnion, exists_prop] at hx_cov
  obtain ⟨x₀, hx₀t, hxW₀⟩ := hx_cov
  have hx₀B : x₀ ∈ B := htB x₀ hx₀t
  simp only [hx₀B, ↓reduceDIte] at hxW₀
  have hCx₀_le : Cx x₀ hx₀B ≤ C_tot := by
    have h1 := Finset.single_le_sum (f := fun u => if hu : u ∈ B then Cx u hu else 0)
      (fun u _ => by split_ifs with hu; exact hCx0 u hu; exact le_rfl) hx₀t
    simpa [hx₀B] using h1
  have hGx_nn : 0 ≤ (G x).1 z v v := Continuity.nonneg_of_mem (hmet x hx) z v
  have hdiff_eq : (G y).1 z v v - (G x).1 z v v =
      ∑ i : Fin R, c i * (y i - x i) * (κ i).1 z v v := by
    have heval : ∀ w : Fin R → ℝ, (G w).1 z v v = g₀.1 z v v + ∑ i : Fin R, (c i * w i) * (κ i).1 z v v := fun w => by
      change g₀.1 z v v + (∑ i : Fin R, (c i * w i) • κ i).1 z v v = _
      congr 1
      induction (Finset.univ : Finset (Fin R)) using Finset.induction_on with
      | empty => rfl
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        change ((c j * w j) • κ j).1 z v v + (∑ i ∈ s, (c i * w i) • κ i).1 z v v = _
        rw [ih]; rfl
    rw [heval y, heval x, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hdiff_le : (G y).1 z v v - (G x).1 z v v ≤ C_comp * dist x y * (G x).1 z v v := by
    rw [hdiff_eq]
    calc ∑ i : Fin R, c i * (y i - x i) * (κ i).1 z v v
        ≤ ∑ i : Fin R, |c i * (y i - x i) * (κ i).1 z v v| :=
          Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ ∑ i : Fin R, |c i| * dist x y * (C_tot * (G x).1 z v v) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul]
          have hdi : |y i - x i| ≤ dist x y := by
            rw [abs_sub_comm]; exact (Real.dist_eq _ _).symm ▸ dist_le_pi_dist x y i
          have hki : |(κ i).1 z v v| ≤ C_tot * (G x).1 z v v :=
            (hCx x₀ hx₀B x hxW₀ i z v).trans (mul_le_mul_of_nonneg_right hCx₀_le hGx_nn)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hdi (abs_nonneg _)) hki
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) dist_nonneg)
      _ = C_comp * dist x y * (G x).1 z v v := by
          simp only [C_comp]; rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
  have hsq_ge : 1 + C_comp * dist x y ≤ (1 + C_comp * dist x y) ^ 2 := by
    have hnn : 0 ≤ C_comp * dist x y := mul_nonneg (by positivity) dist_nonneg
    nlinarith
  calc (G y).1 z v v ≤ (1 + C_comp * dist x y) * (G x).1 z v v := by linarith
    _ ≤ (1 + C_comp * dist x y) ^ 2 * (G x).1 z v v := mul_le_mul_of_nonneg_right hsq_ge hGx_nn

/-! ### Finite coordinate update on `HasRandomSeries` -/

/-- Updating the first `R` coordinates of `w : Cube` in a `HasRandomSeries` shifts `T` by a finite
linear combination of the first `R` directions. -/
theorem hasRandomSeries_splitCube {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {d : ℕ → E} {c : ℕ → ℝ} {T : Cube → E}
    (hupd : ∀ j w (s : unitInterval), T (Function.update w j s) =
      T (Function.update w j 0) + (c j * (s : ℝ)) • d j)
    (R : ℕ) (x : Fin R → unitInterval) (y : Cube) :
    T ((splitCube R).symm (x, y)) =
      T ((splitCube R).symm (fun _ => 0, y)) + ∑ i : Fin R, (c i.1 * (x i : ℝ)) • d i.1 := by
  -- Prove by induction on `k ≤ R`: changing the first `k` coordinates of `(fun _ => 0, y)` to `x`.
  suffices h : ∀ (k : ℕ) (hk : k ≤ R),
      T ((splitCube R).symm (fun i : Fin R => if i.1 < k then x i else 0, y)) =
        T ((splitCube R).symm (fun _ => 0, y)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin R => i.1 < k), (c i.1 * (x i : ℝ)) • d i.1 by
    have hR := h R le_rfl
    have h1 : (fun i : Fin R => if i.1 < R then x i else 0) = x :=
      funext fun i => ite_eq_left i.2
    have h2 : Finset.univ.filter (fun i : Fin R => i.1 < R) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => i.2
    rwa [h1, h2] at hR
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ R := Nat.le_of_succ_le hk
    let i₀ : Fin R := ⟨k, hk⟩
    let w_prev : Cube := (splitCube R).symm (fun i : Fin R => if i.1 < k then x i else 0, y)
    have hnext : (splitCube R).symm (fun i : Fin R => if i.1 < k + 1 then x i else 0, y) =
        Function.update w_prev k (x i₀) := by
      funext m
      by_cases hmk : m = k
      · subst hmk
        rw [Function.update_self]
        have hlt : m < R := hk
        change (if h : m < R then (if m < m + 1 then x ⟨m, h⟩ else 0) else y (m - R)) = x i₀
        simp only [hlt, ↓reduceDIte, Nat.lt_succ_self, ↓reduceIte, i₀]
      · rw [Function.update_of_ne hmk]
        change (if h : m < R then (if m < k + 1 then x ⟨m, h⟩ else 0) else y (m - R)) =
          (if h : m < R then (if m < k then x ⟨m, h⟩ else 0) else y (m - R))
        by_cases hlt : m < R
        · simp only [hlt, ↓reduceDIte]
          by_cases h1 : m < k
          · have h2 : m < k + 1 := by omega
            simp only [h1, h2, ↓reduceIte]
          · have h2 : ¬ m < k + 1 := by omega
            simp only [h1, h2, ↓reduceIte]
        · simp only [hlt, ↓reduceDIte]
    have hzero : Function.update w_prev k 0 = w_prev := by
      funext m
      by_cases hmk : m = k
      · subst hmk
        rw [Function.update_self]
        have hlt : m < R := hk
        change (0 : unitInterval) = if h : m < R then (if m < m then x ⟨m, h⟩ else 0) else y (m - R)
        simp only [hlt, ↓reduceDIte, lt_irrefl, ↓reduceIte]
      · rw [Function.update_of_ne hmk]
    rw [hnext, hupd k w_prev (x i₀), hzero, ih hk', add_assoc]
    congr 1
    have hfilt : Finset.univ.filter (fun i : Fin R => i.1 < k + 1) =
        insert i₀ (Finset.univ.filter fun i : Fin R => i.1 < k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i₀]
      omega
    have hnot_mem : i₀ ∉ Finset.univ.filter (fun i : Fin R => i.1 < k) := by simp [i₀]
    rw [hfilt, Finset.sum_insert hnot_mem, add_comm]

/-! ### Theorem 1.1 (Shy complement + Averaged & Weight Equidistribution) and Corollary 1.3 -/

/-- **Theorem 1.1 (Shy complement):** for any dense sequence `κ : ℕ → SymTensor n M`,
the complement `Met n M \ equidistGoodSet m lam κ` is a shy Borel set (`IsShy`). -/
theorem theorem_1_1_shy (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1) (hM : ConnectedSpace M)
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} (hgen : IsWidthGenerator n m M lam)
    (hC : Lemma_2_1_C_Stmt (m := m) M) (hEnv : Theorem_1_6_Stmt M lam)
    (hW : WeylLawGeneral n m M lam)
    (κ : ℕ → SymTensor n M) :
    IsShy (Met n M \ equidistGoodSet m lam κ) := by
  let : MeasurableSpace (SymTensor n M) := borel (SymTensor n M)
  have : BorelSpace (SymTensor n M) := ⟨rfl⟩
  have hgood_borel : MeasurableSet[borel (SymTensor n M)] (equidistGoodSet m lam κ) :=
    isBorel_equidistGoodSet h2 h1 hmn hM hgen hC κ
  have hS_borel : MeasurableSet[borel (SymTensor n M)] (Met n M \ equidistGoodSet m lam κ) :=
    isOpen_Met.measurableSet.diff hgood_borel
  obtain ⟨c, T, hT_cont, hc_ne, hT_upd⟩ := hasRandomSeries_symTensor κ
  have hT_comp : IsCompact (closure (range T)) := by
    have : RegularSpace (SymTensor n M) := isTopologicalAddGroup_symTensor.regularSpace
    exact (isCompact_range hT_cont).closure
  refine ⟨hS_borel, cubeMeasure.map T, ?_, ⟨closure (range T), hT_comp, ?_⟩, fun g₀ => ?_⟩
  · rw [Measure.map_apply hT_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]
  · rw [Measure.map_apply hT_cont.measurable isClosed_closure.measurableSet.compl]
    have hemp : T ⁻¹' (closure (range T))ᶜ = ∅ := by
      ext w; exact ⟨fun h => h (subset_closure (mem_range_self w)), False.elim⟩
    rw [hemp, measure_empty]
  · -- Show `cubeMeasure {w | T w + g₀ ∈ Met n M \ equidistGoodSet m lam κ} = 0`.
    have hshift_meas : MeasurableSet[borel (SymTensor n M)]
        {x : SymTensor n M | x + g₀ ∈ Met n M \ equidistGoodSet m lam κ} :=
      (continuous_id.add continuous_const).measurable hS_borel
    rw [Measure.map_apply hT_cont.measurable hshift_meas]
    -- Cover the open set `Ω = {w : Cube | T w + g₀ ∈ Met n M}` by countably many rational boxes!
    let Ω : Set Cube := {w : Cube | T w + g₀ ∈ Met n M}
    have hΩ_open : IsOpen Ω := isOpen_Met.preimage (hT_cont.add continuous_const)
    let BadCube : Set Cube := T ⁻¹' {x | x + g₀ ∈ Met n M \ equidistGoodSet m lam κ}
    have hBad_sub_Ω : BadCube ⊆ Ω := fun w hw => hw.1
    -- Index all valid rational boxes `(M₀, a, b)` with `rationalCubeBox M₀ a b ⊆ Ω` (a countable type!).
    let BoxIdx := Σ (M₀ : ℕ), {p : (Fin M₀ → ℚ) × (Fin M₀ → ℚ) //
      (∀ k, (0 : ℚ) ≤ p.1 k ∧ p.1 k < p.2 k ∧ p.2 k ≤ 1) ∧ rationalCubeBox M₀ p.1 p.2 ⊆ Ω}
    have : Countable BoxIdx := inferInstance
    have hcover : BadCube ⊆ ⋃ b : BoxIdx, BadCube ∩ rationalCubeBox b.1 b.2.1.1 b.2.1.2 := by
      intro w hw
      obtain ⟨M₀, a, b, hab, hwB, hBΩ⟩ := exists_rational_box_mem hΩ_open (hBad_sub_Ω hw)
      exact mem_iUnion.2 ⟨⟨M₀, ⟨(a, b), hab, hBΩ⟩⟩, hw, hwB⟩
    refine measure_mono_null hcover (measure_iUnion_null fun ⟨M₀, ⟨⟨a_q, b_q⟩, hab_q, hBΩ⟩⟩ => ?_)
    let B_cube : Set Cube := rationalCubeBox M₀ a_q b_q
    -- Express `BadCube ∩ B_cube` as a countable union over `(j, R, K)` of
    -- `S_{j, R, K} = {w ∈ B_cube | ∀ l, T w + g₀ ∉ approxGood m lam κ j l R K}`!
    have hBad_box_sub : BadCube ∩ B_cube ⊆
        ⋃ (j : ℕ) (R : ℕ) (K : ℕ),
          (B_cube ∩ {w : Cube | ∀ l : ℕ, T w + g₀ ∉ approxGood m lam κ j l R K}) := by
      intro w ⟨⟨hw_met, hw_not⟩, hwB⟩
      -- If `w` failed to lie in ANY `(j, R, K)` bad set, then `T w + g₀ ∈ equidistGoodSet`!
      by_contra hnone
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, not_exists, not_and, not_forall,
        not_not] at hnone
      apply hw_not
      refine ⟨hw_met, fun j η hη => ?_⟩
      obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hη)
      obtain ⟨l, _, p, V, θ, hpV, hθ0, hθ1, hbd⟩ := hnone j R K hwB
      have hV0 : ∀ a, 0 < (V a) univ := fun a => by
        rw [(hpV a).2.2.2.2]
        exact lt_of_lt_of_le (hgen.2 _ hw_met).1 (mWidth_one_le _ hw_met (hpV a).2.1)
      have hVfin : ∀ a, (V a) univ ≠ ⊤ := fun a => by
        rw [(hpV a).2.2.2.2]; exact (hgen.2 _ hw_met).2 (p a) (hpV a).2.1
      refine ⟨R + 1, p, V, θ, Nat.succ_pos R,
        fun a => ⟨(hpV a).1, (hpV a).2.1, (hpV a).2.2.2⟩, hθ0, hθ1, ?_⟩
      have hdisc_le := discrepancy_le_of_bound (m := m) (κ := κ) (g := T w + g₀)
        (μ := ∑ a, ENNReal.ofReal (θ a) • normalizeVarifold (V a)) (R := R)
        (ε := 1 / ((K : ℝ) + 1)) (by positivity) fun i => by
          rw [traceDiscrepancy_convex_sum hw_met (κ i) V θ hV0 hVfin hθ0 hθ1]
          exact hbd i
      linarith
    refine measure_mono_null hBad_box_sub (measure_iUnion_null fun j =>
      measure_iUnion_null fun R => measure_iUnion_null fun K => ?_)
    -- Pad dimension to `N := max M₀ R` so `B_cube` only constrains coordinates `< N` AND `R ≤ N`!
    let N : ℕ := max M₀ R
    let S_jRK : Set Cube := B_cube ∩ {w : Cube | ∀ l : ℕ, T w + g₀ ∉ approxGood m lam κ j l R K}
    have hS_meas : MeasurableSet S_jRK := by
      have hB_meas : MeasurableSet B_cube := by
        have hEq : B_cube = ⋂ k : Fin M₀, {w : Cube | (w k.1 : ℝ) ∈ Icc (a_q k : ℝ) (b_q k : ℝ)} := by
          ext w; simp [B_cube, rationalCubeBox]
        rw [hEq]
        exact MeasurableSet.iInter fun k =>
          measurableSet_Icc.preimage (continuous_subtype_val.comp (continuous_apply k.1)).measurable
      have hA_meas : MeasurableSet {w : Cube | ∀ l : ℕ, T w + g₀ ∉ approxGood m lam κ j l R K} := by
        have hEq : {w : Cube | ∀ l : ℕ, T w + g₀ ∉ approxGood m lam κ j l R K} =
            ⋂ l : ℕ, (fun w => T w + g₀) ⁻¹' (approxGood m lam κ j l R K)ᶜ := by
          ext w; simp
        rw [hEq]
        refine MeasurableSet.iInter fun l => ?_
        obtain ⟨C, hC_cl, hEqC⟩ := approxGood_relClosed h2 h1 hmn hM hgen hC κ j l R K
        have hAg_meas : MeasurableSet[borel (SymTensor n M)] (approxGood m lam κ j l R K) := by
          rw [hEqC]; exact hC_cl.measurableSet.inter isOpen_Met.measurableSet
        exact (hT_cont.add continuous_const).measurable hAg_meas.compl
      exact hB_meas.inter hA_meas
    -- Apply `cubeMeasure_eq_zero_of_slices` at dimension `N = max M₀ R`!
    refine cubeMeasure_eq_zero_of_slices (R := N) hS_meas fun y => ?_
    let aN : Fin N → ℝ := fun k => if hk : k.1 < M₀ then (a_q ⟨k.1, hk⟩ : ℝ) else 0
    let bN : Fin N → ℝ := fun k => if hk : k.1 < M₀ then (b_q ⟨k.1, hk⟩ : ℝ) else 1
    have haNbN : ∀ k : Fin N, aN k < bN k := fun k => by
      dsimp only [aN, bN]; split_ifs with hk
      · exact_mod_cast (hab_q ⟨k.1, hk⟩).2.1
      · norm_num
    have haN0 : ∀ k : Fin N, 0 ≤ aN k := fun k => by
      dsimp only [aN]; split_ifs with hk
      · exact_mod_cast (hab_q ⟨k.1, hk⟩).1
      · exact le_rfl
    have hbN1 : ∀ k : Fin N, bN k ≤ 1 := fun k => by
      dsimp only [bN]; split_ifs with hk
      · exact_mod_cast (hab_q ⟨k.1, hk⟩).2.2
      · exact le_rfl
    let B_N : Set (Fin N → ℝ) := Set.pi univ fun k => Icc (aN k) (bN k)
    let g_base : SymTensor n M := T ((splitCube N).symm (fun _ => 0, y)) + g₀
    let G : (Fin N → ℝ) → SymTensor n M := fun x => g_base + ∑ i : Fin N, (c i.1 * x i) • κ i.1
    have hG_eq : ∀ x ∈ B_N, T ((splitCube N).symm (fun i => clampUnit (x i), y)) + g₀ = G x := by
      intro x hx
      rw [hasRandomSeries_splitCube hT_upd N (fun i => clampUnit (x i)) y]
      have hclamp : ∀ i : Fin N, (clampUnit (x i) : ℝ) = x i := fun i =>
        clampUnit_coe_of_mem ((haN0 i).trans (hx i (mem_univ i)).1)
          ((hx i (mem_univ i)).2.trans (hbN1 i))
      simp only [G, g_base, hclamp]
      abel
    have hG_met : ∀ x ∈ B_N, G x ∈ Met n M := fun x hx => by
      rw [← hG_eq x hx]
      refine hBΩ fun k => ?_
      have hkN : k.1 < N := lt_of_lt_of_le k.2 (le_max_left M₀ R)
      have hx_k := hx ⟨k.1, hkN⟩ (mem_univ _)
      dsimp only at hx_k
      have ha_eq : aN ⟨k.1, hkN⟩ = (a_q k : ℝ) := dite_eq_left k.2
      have hb_eq : bN ⟨k.1, hkN⟩ = (b_q k : ℝ) := dite_eq_left k.2
      rw [ha_eq, hb_eq] at hx_k
      have hval : (((splitCube N).symm (fun i => clampUnit (x i), y)) k.1 : ℝ) = x ⟨k.1, hkN⟩ := by
        have hsc : (splitCube N).symm (fun i => clampUnit (x i), y) k.1 = clampUnit (x ⟨k.1, hkN⟩) := by
          change (if h : k.1 < N then clampUnit (x ⟨k.1, h⟩) else y (k.1 - N)) = _
          simp only [hkN, ↓reduceDIte]
        rw [hsc]
        exact clampUnit_coe_of_mem ((haN0 ⟨k.1, hkN⟩).trans (hx ⟨k.1, hkN⟩ (mem_univ _)).1)
          ((hx ⟨k.1, hkN⟩ (mem_univ _)).2.trans (hbN1 ⟨k.1, hkN⟩))
      rw [hval]
      exact hx_k
    have hG_cont : Continuous G :=
      continuous_const.add (continuous_finsetSum _ fun i _ =>
        (continuous_const.mul (continuous_apply i)).smul continuous_const)
    obtain ⟨C_comp, hC_nn, hG_comp⟩ := exists_uniform_comp_affine g_base (fun i : Fin N => c i.1)
      (fun i : Fin N => κ i.1) hG_met
    have hdir_path : ∀ x ∈ Set.pi univ (fun k => Ioo (aN k) (bN k)), ∀ v : Eu N,
        ∃ (γ' : ℝ → SymTensor n M) (I : Set ℝ),
          IsOpen I ∧ (0 : ℝ) ∈ I ∧ (∀ t ∈ I, G (fun i => x i + t * v i) ∈ Met n M) ∧
          HasPathDeriv (fun t => G (fun i => x i + t * v i)) γ' ∧
          γ' 0 = ∑ i : Fin N, v i • (c i.1 • κ i.1) := by
      intro x hxU v
      let dir_v : SymTensor n M := ∑ i : Fin N, v i • (c i.1 • κ i.1)
      have hline : (fun t : ℝ => G (fun i => x i + t * v i)) = fun t => G x + t • dir_v := by
        funext t
        change g_base + ∑ i : Fin N, (c i.1 * (x i + t * v i)) • κ i.1 =
          (g_base + ∑ i : Fin N, (c i.1 * x i) • κ i.1) + t • ∑ i : Fin N, v i • (c i.1 • κ i.1)
        rw [add_assoc g_base, Finset.smul_sum, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_add, add_smul, smul_smul, smul_smul]
        congr 2; ring
      have hcont_line : Continuous (fun t : ℝ => G x + t • dir_v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hGx : G x ∈ Met n M := hG_met x fun k _ => Ioo_subset_Icc_self (hxU k (mem_univ k))
      let I : Set ℝ := (fun t : ℝ => G x + t • dir_v) ⁻¹' Met n M
      refine ⟨fun _ => dir_v, I, isOpen_Met.preimage hcont_line, by simpa [I] using hGx,
        fun t ht => by rw [congrFun hline t]; exact ht, ?_, rfl⟩
      rw [hline]; exact hasPathDeriv_line (G x) dir_v
    have hae := ae_good_on_box_general h2 h1 hmn hM hgen hC hEnv hW haNbN G hG_cont hG_met
      C_comp hC_nn hG_comp (fun i : Fin N => c i.1) (fun i => hc_ne i.1)
      (fun i _ => κ i.1) hdir_path
    -- Every `x` in the slice lies in `B_N` and fails the `ae_good_on_box_general` conclusion!
    have hslice_sub : {x : Fin N → ℝ | (∀ i : Fin N, x i ∈ Icc (0 : ℝ) 1) ∧
        (splitCube N).symm (fun i => clampUnit (x i), y) ∈ S_jRK} ⊆
        {x : Fin N → ℝ | x ∈ B_N ∧ ¬ (∃ hx : G x ∈ Met n M, ∀ (j' : ℕ) (ε : ℝ), 0 < ε →
          ∃ (L : ℕ) (p : Fin L → ℕ) (V : Fin L → Measure (Plane n M)) (θ : Fin L → ℝ),
            1 ≤ L ∧ (∀ l, j' ≤ p l ∧ 1 ≤ p l ∧ V l ∈ widthRealizerSet m lam (p l) (G x) hx) ∧
            (∀ l, 0 ≤ θ l) ∧ (∑ l, θ l = 1) ∧
            ∀ i : Fin N, |∑ l, θ l * traceDiscrepancy m (G x) (κ i.1) (normalizeVarifold (V l))| < ε)} := by
      intro x ⟨hx01, hxB_cube, hx_not⟩
      have hxBN : x ∈ B_N := by
        intro k _
        dsimp only [aN, bN]
        split_ifs with hk
        · have h1 := hxB_cube ⟨k.1, hk⟩
          have hval : (((splitCube N).symm (fun i => clampUnit (x i), y)) k.1 : ℝ) = x k := by
            have hsc : (splitCube N).symm (fun i => clampUnit (x i), y) k.1 = clampUnit (x k) := by
              change (if h : k.1 < N then clampUnit (x ⟨k.1, h⟩) else y (k.1 - N)) = _
              simp only [k.2, ↓reduceDIte]
            rw [hsc]
            exact clampUnit_coe_of_mem (hx01 k).1 (hx01 k).2
          rwa [hval] at h1
        · exact hx01 k
      refine ⟨hxBN, fun ⟨hx_met, hgood⟩ => ?_⟩
      obtain ⟨L, p, V, θ, hL1, hpV, hθ0, hθ1, hbd⟩ := hgood j (1 / ((K : ℝ) + 1)) (by positivity)
      -- Apply Carathéodory in `Eu R` to compress `(L, p, V, θ)` into `approxGood m lam κ j l R K`!
      let l : ℕ := max j (Finset.univ.sup p)
      let Kset : Set (Eu R) := {z : Eu R | ∃ p₀ : ℕ, j ≤ p₀ ∧ 1 ≤ p₀ ∧ p₀ ≤ l ∧
        ∃ W ∈ widthRealizerSet m lam p₀ (G x) hx_met,
          ∀ i : Fin R, z i = traceDiscrepancy m (G x) (κ i.1) (normalizeVarifold W)}
      let yOf : Fin L → Eu R := fun a =>
        WithLp.toLp 2 fun i : Fin R => traceDiscrepancy m (G x) (κ i.1) (normalizeVarifold (V a))
      have hyOf_mem : ∀ a, yOf a ∈ Kset := fun a =>
        ⟨p a, (hpV a).1, (hpV a).2.1, le_trans (Finset.le_sup (Finset.mem_univ a)) (le_max_right _ _),
          V a, (hpV a).2.2, fun _ => rfl⟩
      have hKne : Kset.Nonempty := ⟨yOf ⟨0, by omega⟩, hyOf_mem ⟨0, by omega⟩⟩
      let xpt : Eu R := ∑ a : Fin L, θ a • yOf a
      have hxpt_conv : xpt ∈ convexHull ℝ Kset :=
        (convex_convexHull ℝ Kset).sum_mem (fun a _ => hθ0 a) hθ1 fun a _ =>
          subset_convexHull ℝ Kset (hyOf_mem a)
      obtain ⟨w', y', hw'0, hw'1, hy'K, hsum'⟩ := caratheodory_eu hKne hxpt_conv
      choose p' hp'j hp'1 hp'l W' hW' hyW' using hy'K
      apply hx_not l
      rw [hG_eq x hxBN]
      refine ⟨hx_met, p', W', w', fun a => ⟨hp'j a, hp'1 a, hp'l a, hW' a⟩, hw'0, hw'1, fun i => ?_⟩
      have hcoord : ∑ a : Fin (R + 1), w' a * traceDiscrepancy m (G x) (κ i.1) (normalizeVarifold (W' a)) =
          ∑ a : Fin L, θ a * traceDiscrepancy m (G x) (κ i.1) (normalizeVarifold (V a)) := by
        have hxi := congrArg (fun z : Eu R => z i) hsum'
        have hL_eval : (∑ a : Fin (R + 1), w' a • y' a) i =
            ∑ a : Fin (R + 1), w' a * traceDiscrepancy m (G x) (κ i.1) (normalizeVarifold (W' a)) := by
          simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun a _ => by rw [← hyW' a i]
        have hR_eval : xpt i = ∑ a : Fin L, θ a * traceDiscrepancy m (G x) (κ i.1) (normalizeVarifold (V a)) := by
          simp [xpt, yOf]
        rw [← hL_eval, hxi, hR_eval]
      rw [hcoord]
      exact (hbd ⟨i.1, lt_of_lt_of_le i.2 (le_max_right M₀ R)⟩).le
    rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Icc), ae_iff] at hae
    refine measure_mono_null hslice_sub ?_
    refine measure_mono_null (fun x hx => ?_) hae
    simp only [mem_ofPred_eq, not_imp]
    exact ⟨hx.1, hx.2⟩

/-- Every integral `m`-varifold is a finite `m`-varifold (`IsMVarifold m V`). -/
theorem isMVarifold_of_isIntegralVarifold {g : SymTensor n M} {V : Measure (Plane n M)}
    (hV : IsIntegralVarifold m g V) : IsMVarifold m V := by
  rcases hV with ⟨hfin, F, K, hpiece, hsum⟩
  refine ⟨hfin, ?_⟩
  -- Show `S := {P : Plane n M | Module.finrank ℝ P.dir ≠ m}` is open (hence Borel measurable),
  -- because `P ↦ LinearMap.trace ℝ _ (A.e.image P).starProjection = (finrank ℝ P.dir : ℝ)` is continuous!
  let A := canonicalAmbient M
  have htrace_eq : ∀ P : Plane n M,
      LinearMap.trace ℝ (Eu A.N) (A.e.image P).starProjection.toLinearMap =
        (Module.finrank ℝ P.dir : ℝ) := by
    intro P
    have hfin_map : Module.finrank ℝ (A.e.image P) = Module.finrank ℝ P.dir := by
      have hinj : Function.Injective ((mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt).toLinearMap.domRestrict P.dir) :=
        fun x y h => Subtype.ext (A.e.2.2.2 P.pt h)
      have h1 := LinearMap.finrank_range_of_inj hinj
      have hrange : LinearMap.range ((mfderiv (𝓡 n) (𝓡 A.N) A.e.1 P.pt).toLinearMap.domRestrict P.dir) =
          A.e.image P := by
        ext v
        simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
          EuclideanEmbedding.image, Subtype.exists]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
      rwa [hrange] at h1
    rw [← hfin_map]
    let W := A.e.image P
    let bW := stdOrthonormalBasis ℝ W
    let bO := stdOrthonormalBasis ℝ Wᗮ
    have hsplit : W.starProjection.toLinearMap.trace ℝ (Eu A.N) =
        (Module.finrank ℝ W : ℝ) := by
      let e : (W × Wᗮ) ≃ₗ[ℝ] Eu A.N := W.prodEquivOfIsCompl Wᗮ W.isCompl_orthogonal
      let b : Module.Basis (Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ Wᗮ)) ℝ (Eu A.N) :=
        (bW.toBasis.prod bO.toBasis).map e
      rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fintype.sum_sum_type]
      have h1 : ∀ i : Fin (Module.finrank ℝ W),
          (LinearMap.toMatrix b b W.starProjection.toLinearMap) (Sum.inl i) (Sum.inl i) = 1 := by
        intro i
        have hbi : b (Sum.inl i) = (bW i : Eu A.N) := by
          simp only [b, e, Module.Basis.map_apply, Module.Basis.prod_apply,
            OrthonormalBasis.coe_toBasis]
          change (W.subtype.coprod Wᗮ.subtype) (bW i, 0) = ↑(bW i)
          simp
        have hproj : W.starProjection (b (Sum.inl i)) = b (Sum.inl i) := by
          rw [hbi]; exact Submodule.starProjection_eq_self_iff.2 (bW i).2
        rw [LinearMap.toMatrix_apply]
        change (b.repr (W.starProjection (b (Sum.inl i)))) (Sum.inl i) = 1
        rw [hproj, b.repr_self, Finsupp.single_eq_same]
      have h2 : ∀ j : Fin (Module.finrank ℝ Wᗮ),
          (LinearMap.toMatrix b b W.starProjection.toLinearMap) (Sum.inr j) (Sum.inr j) = 0 := by
        intro j
        have hbj : b (Sum.inr j) = (bO j : Eu A.N) := by
          simp only [b, e, Module.Basis.map_apply, Module.Basis.prod_apply,
            OrthonormalBasis.coe_toBasis]
          change (W.subtype.coprod Wᗮ.subtype) (0, bO j) = ↑(bO j)
          simp
        have hproj : W.starProjection (b (Sum.inr j)) = 0 := by
          rw [hbj]; exact (Submodule.starProjection_apply_eq_zero_iff W).2 (bO j).2
        rw [LinearMap.toMatrix_apply]
        change (b.repr (W.starProjection (b (Sum.inr j)))) (Sum.inr j) = 0
        rw [hproj, map_zero, Finsupp.zero_apply]
      simp [h1, h2]
    exact hsplit
  have hS_meas : MeasurableSet {P : Plane n M | Module.finrank ℝ P.dir ≠ m} := by
    have hcont : Continuous fun P : Plane n M =>
        LinearMap.trace ℝ (Eu A.N) (A.e.image P).starProjection.toLinearMap := by
      have htr : Continuous (fun T : Eu A.N →L[ℝ] Eu A.N => LinearMap.trace ℝ (Eu A.N) T.toLinearMap) :=
        LinearMap.continuous_of_finiteDimensional
          ((LinearMap.trace ℝ (Eu A.N)).comp (ContinuousLinearMap.coeLM ℝ))
      exact htr.comp (continuous_snd.comp (continuous_planeEmbed A))
    have hEq : {P : Plane n M | Module.finrank ℝ P.dir ≠ m} =
        (fun P : Plane n M => LinearMap.trace ℝ (Eu A.N) (A.e.image P).starProjection.toLinearMap) ⁻¹'
          {(m : ℝ)}ᶜ := by
      ext P; simp [htrace_eq P, Nat.cast_inj]
    rw [hEq]
    exact (isOpen_compl_singleton.preimage hcont).measurableSet
  rw [hsum, Measure.sum_apply _ hS_meas]
  refine ENNReal.tsum_eq_zero.2 fun j => ?_
  rcases hpiece j with ⟨hK_comp, hInj, O, hO, hKO, hC1, hdF⟩
  have hpiece_c1 : IsC1Piece m M (F j) (K j) :=
    ⟨hK_comp.measurableSet, (hK_comp.image_of_continuousOn (hC1.continuousOn.mono hKO)).measurableSet,
      hInj, O, hO, by rwa [hK_comp.isClosed.closure_eq], by rwa [hK_comp.isClosed.closure_eq], hC1,
      by rwa [hK_comp.isClosed.closure_eq]⟩
  change (Measure.map (tangentPlaneMap (F j))
      ((volume.restrict (K j)).withDensity fun y => ENNReal.ofReal (areaDensity g (F j) y)))
      {P : Plane n M | Module.finrank ℝ P.dir ≠ m} = 0
  rw [Measure.map_apply_of_aemeasurable (hpiece_c1.aemeasurable_tangentPlaneMap g) hS_meas]
  have hsub : tangentPlaneMap (F j) ⁻¹' {P : Plane n M | Module.finrank ℝ P.dir ≠ m} ⊆ (K j)ᶜ := by
    intro y hy hyK
    apply hy
    change Module.finrank ℝ (mfderiv (𝓡 m) (𝓡 n) (F j) y).range = m
    have h1 : Module.finrank ℝ (mfderiv (𝓡 m) (𝓡 n) (F j) y).toLinearMap.range =
        Module.finrank ℝ (Eu m) := LinearMap.finrank_range_of_inj (hdF y hyK)
    rwa [finrank_euclideanSpace_fin] at h1
  refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
  exact (withDensity_absolutelyContinuous (volume.restrict (K j)) _
    (by rw [Measure.restrict_apply hK_comp.measurableSet.compl, compl_inter_self, measure_empty])).le

/-- **Theorem 1.1 (`main`) & Corollary 1.3 (`dense`):**
For a closed connected smooth `n`-manifold `M` (`n ≥ 2`), `1 ≤ m ≤ n - 1`, and width generator `lam`:
there is a Borel subset `\mathcal G ⊆ Met(M)` whose complement `Met(M) \ \mathcal G` is shy,
such that every `g ∈ \mathcal G` has integers `p_i → ∞` and varifolds
`V_i ∈ \mathcal S_{p_i}^m(g) ⊆ \mathcal{IV}_m(g)` realizing `\omega_{p_i}^m(g)` that are averaged
equidistributed `(1)`, weight equidistributed, and whose supports are dense in `M`. -/
theorem theorem_1_1 (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1) (hM : ConnectedSpace M)
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} (hgen : IsWidthGenerator n m M lam)
    (hC : Lemma_2_1_C_Stmt (m := m) M) (hEnv : Theorem_1_6_Stmt M lam)
    (hW : WeylLawGeneral n m M lam) :
    ∃ G : Set (SymTensor n M), G ⊆ Met n M ∧ IsShy (Met n M \ G) ∧
      ∀ (g : SymTensor n M) (hg : g ∈ Met n M), g ∈ G →
        ∃ (p : ℕ → ℕ) (V : ℕ → Measure (Plane n M)),
          (∀ i, 1 ≤ p i ∧ V i ∈ widthRealizerSet m lam (p i) g hg) ∧
          Tendsto p atTop atTop ∧
          IsAveragedEquidistributed m g V ∧
          IsWeightEquidistributed g V ∧
          Dense (⋃ i : ℕ, varifoldSupport (V i)) := by
  obtain ⟨κ, hκ⟩ := TopologicalSpace.exists_dense_seq (SymTensor n M)
  refine ⟨equidistGoodSet m lam κ, fun _ h => h.1,
    theorem_1_1_shy h2 h1 hmn hM hgen hC hEnv hW κ, fun g hg hgood => ?_⟩
  obtain ⟨p, V, hpV, hp_inf, havg⟩ := equidist_of_mem_goodSet h2 h1 hmn hgen hκ hgood
  have hVm : ∀ i, IsMVarifold m (V i) := fun i =>
    isMVarifold_of_isIntegralVarifold (admissibleVarifolds_subset_IV (hpV i).2.1).2.1
  have hwt : IsWeightEquidistributed g V := isWeightEquidistributed_of_averaged h2 h1 hg hVm havg
  have hdense : Dense (⋃ i : ℕ, varifoldSupport (V i)) :=
    dense_supports_of_weightEquidistributed hg (fun i => (hVm i).1) hwt
  exact ⟨p, V, hpV, hp_inf, havg, hwt, hdense⟩

/-! ### Theorem 1.5: Conformal-class Equidistribution and Density -/

/-- Weight-discrepancy `\tau^{\mathrm{wt}}(g, \varphi, \mu) = \int \varphi\, d\|\mu\| -
\vol_g(M)^{-1} \int \varphi\, d\vol_g` for a smooth function `\varphi` on `M`. -/
noncomputable def weightDiscrepancy (g : SymTensor n M) (φ : SmoothFun n M)
    (μ : Measure (Plane n M)) : ℝ :=
  (∫ x, φ x ∂(varifoldWeight μ)) -
    (1 / totalVolume g) * ∫ x, φ x ∂(areaMeasure g M id)

/-- Link between `traceDiscrepancy` on `mulTensor ((2 : ℝ) • φ) g` and `weightDiscrepancy`:
for any finite nonzero `m`-varifold `V`, `traceDiscrepancy m g (mulTensor (2 • φ) g) (V / \|V\|) =
2 * m * weightDiscrepancy g φ (V / \|V\|)`. -/
theorem traceDiscrepancy_mulTensor_eq (h2 : 2 ≤ n) {g : SymTensor n M} (hg : g ∈ Met n M)
    (φ : SmoothFun n M) {V : Measure (Plane n M)} (hVm : IsMVarifold m V)
    (_hV0 : 0 < V univ) (_hVfin : V univ ≠ ⊤) :
    traceDiscrepancy m g (mulTensor ((2 : ℝ) • φ) g) (normalizeVarifold V) =
      2 * (m : ℝ) * weightDiscrepancy g φ (normalizeVarifold V) := by
  have htr_P : ∀ P : Plane n M,
      planeTrace g (mulTensor ((2 : ℝ) • φ) g) P = 2 * (Module.finrank ℝ P.dir : ℝ) * φ P.pt := by
    intro P
    let hcont : C(M, ℝ) := ⟨fun x => 2 * φ x, continuous_const.mul φ.contMDiff.continuous⟩
    have h1 := smulContinuousTensor_trace hg hcont P
    have hEq : planeTrace g (mulTensor ((2 : ℝ) • φ) g) P = (smulContinuousTensor hcont g).trace g P := by
      unfold planeTrace ContinuousTensor.trace smulContinuousTensor
      congr 2
    rw [hEq, h1]; dsimp only [hcont, ContinuousMap.coe_mk]; ring
  have htop_dim : ∀ x : M, Module.finrank ℝ (⊤ : Submodule ℝ (TangentSpace (𝓡 n) x)) = n := fun x => by
    rw [finrank_top]; exact finrank_euclideanSpace_fin
  have hae_V : ∀ᵐ P ∂(normalizeVarifold V),
      planeTrace g (mulTensor ((2 : ℝ) • φ) g) P = 2 * (m : ℝ) * φ P.pt := by
    have h0 : ∀ᵐ P ∂V, Module.finrank ℝ P.dir = m := by rw [ae_iff]; exact hVm.2
    have h0' : ∀ᵐ P ∂(normalizeVarifold V), Module.finrank ℝ P.dir = m := by
      unfold normalizeVarifold; rw [ae_iff, Measure.smul_apply, smul_eq_mul, hVm.2, mul_zero]
    filter_upwards [h0'] with P hP
    rw [htr_P P, hP]
  have hint_V : ∫ P, planeTrace g (mulTensor ((2 : ℝ) • φ) g) P ∂(normalizeVarifold V) =
      2 * (m : ℝ) * ∫ x, φ x ∂(varifoldWeight (normalizeVarifold V)) := by
    rw [integral_congr_ae hae_V, integral_const_mul]
    congr 1
    rw [varifoldWeight, integral_map continuous_planePt.aemeasurable
      φ.contMDiff.continuous.aestronglyMeasurable]
  have hint_M : ∫ x, planeTrace g (mulTensor ((2 : ℝ) • φ) g) ⟨x, ⊤⟩ ∂(areaMeasure g M id) =
      2 * (n : ℝ) * ∫ x, φ x ∂(areaMeasure g M id) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [htr_P ⟨x, ⊤⟩, htop_dim x]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold traceDiscrepancy weightDiscrepancy
  rw [hint_V, hint_M]
  field_simp [hn_ne]

/-- **Stone–Weierstrass density** of a `C^∞`-dense sequence `φ : ℕ → SmoothFun n M` inside `C(M, ℝ)`
for the uniform norm. -/
theorem exists_dense_smoothFun_near {φ : ℕ → SmoothFun n M} (hφ : DenseRange φ)
    (ψ : C(M, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ i : ℕ, ∀ x : M, |ψ x - φ i x| ≤ ε := by
  -- Smooth functions form a subalgebra of `C(M, ℝ)` separating points (via `canonicalAmbient M`).
  let A_sub : Subalgebra ℝ C(M, ℝ) :=
    { carrier := {f : C(M, ℝ) | ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f}
      mul_mem' := fun hf hg => hf.mul hg
      add_mem' := fun hf hg => hf.add hg
      algebraMap_mem' := fun c => contMDiff_const }
  have hsep : A_sub.SeparatesPoints := by
    intro x y hxy
    let Amb := canonicalAmbient M
    have hne : Amb.e.1 x ≠ Amb.e.1 y := fun h => hxy (Amb.e.2.2.1 h)
    obtain ⟨j, hj⟩ : ∃ j : Fin Amb.N, Amb.e.1 x j ≠ Amb.e.1 y j := by
      by_contra hall; push Not at hall; exact hne (by ext j; exact hall j)
    let fj : C(M, ℝ) := ⟨fun z => Amb.e.1 z j, (EuclideanSpace.proj j).continuous.comp Amb.e.2.1.continuous⟩
    have hfj_sm : fj ∈ A_sub := by
      have hproj : ContMDiff (𝓡 Amb.N) 𝓘(ℝ) ∞ (fun v : Eu Amb.N => v j) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j : Eu Amb.N →L[ℝ] ℝ).contDiff).contMDiff
      exact hproj.comp Amb.e.2.1
    exact ⟨fj, ⟨fj, hfj_sm, rfl⟩, hj⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A_sub hsep
  have hψ_cl : ψ ∈ A_sub.topologicalClosure := htop ▸ Algebra.mem_top
  obtain ⟨u_cont, hu_sm, hu_dist⟩ := Metric.mem_closure_iff.1 hψ_cl (ε / 2) (half_pos hε)
  let u : SmoothFun n M := ⟨u_cont, hu_sm⟩
  -- Since `SmoothFun n M` topology is finer than `C^0` (each chart evaluation is continuous, and `M` is compact),
  -- the open neighbourhood `{v : SmoothFun n M | ∀ x, |v x - u x| < ε / 2}` meets `range φ`!
  have hopen_C0 : IsOpen {v : SmoothFun n M | ∀ x : M, |v x - u x| < ε / 2} := by
    -- By `isRep_smoothFun.tendsto_nhds_iff`, `v ↦ (fun x => v x)` is continuous into `C(M, ℝ)`!
    have hcont_eval : Continuous (fun v : SmoothFun n M => (⟨v, v.contMDiff.continuous⟩ : C(M, ℝ))) := by
      have : FirstCountableTopology (SmoothFun n M) :=
        @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ secondCountable_smoothFun
      rw [continuous_iff_continuousAt]
      intro v₀
      rw [Metric.continuousAt_iff']
      intro δ hδ
      -- Cover compact `M` by finitely many compact chart neighbourhoods `K_p ⊆ (chartAt (Eu n) p).source`.
      have hchart_nhds : ∀ p : M, ∃ K : Set (Eu n), IsCompact K ∧ K ⊆ (chartAt (Eu n) p).target ∧
          (chartAt (Eu n) p) p ∈ interior K := fun p => by
        obtain ⟨K, hK_comp, hK_int, hK_sub⟩ :=
          exists_compact_subset (chartAt (Eu n) p).open_target ((chartAt (Eu n) p).map_source (mem_chart_source _ p))
        exact ⟨K, hK_comp, hK_sub, hK_int⟩
      choose K hKc hKsub hKint using hchart_nhds
      let W : M → Set M := fun p => (chartAt (Eu n) p).source ∩ (chartAt (Eu n) p) ⁻¹' interior (K p)
      have hW_open : ∀ p, IsOpen (W p) := fun p =>
        (chartAt (Eu n) p).continuousOn.isOpen_inter_preimage (chartAt (Eu n) p).open_source isOpen_interior
      have hpW : ∀ p, p ∈ W p := fun p => ⟨mem_chart_source _ p, hKint p⟩
      obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover W hW_open fun p _ =>
        mem_iUnion.2 ⟨p, hpW p⟩
      have hnhds_p : ∀ p ∈ t, {v : SmoothFun n M | ∀ y ∈ K p, ‖iteratedFDeriv ℝ 0 (funRep (v - v₀) p) y‖ < δ / 2} ∈ 𝓝 v₀ :=
        fun p _ => (isRep_smoothFun.tendsto_nhds_iff (t := inferInstance) rfl).1 tendsto_id p 0 (K p)
          (hKsub p) (hKc p) (δ / 2) (half_pos hδ)
      have hnhds_all : (⋂ p ∈ t, {v : SmoothFun n M | ∀ y ∈ K p, ‖iteratedFDeriv ℝ 0 (funRep (v - v₀) p) y‖ < δ / 2}) ∈ 𝓝 v₀ :=
        (Filter.biInter_finset_mem t).2 hnhds_p
      filter_upwards [hnhds_all] with v hv
      rw [ContinuousMap.dist_lt_iff hδ]
      intro x
      have hx_cov := ht_cov (mem_univ x)
      simp only [mem_iUnion, exists_prop] at hx_cov
      obtain ⟨p, hpt, hxp_src, hxp_int⟩ := hx_cov
      have hbd := (mem_iInter₂.1 hv p hpt) ((chartAt (Eu n) p) x) (interior_subset hxp_int)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hbd
      have heval : funRep (v - v₀) p ((chartAt (Eu n) p) x) = v x - v₀ x := by
        simp [funRep, (chartAt (Eu n) p).left_inv hxp_src]
      rw [heval] at hbd
      rw [Real.dist_eq, ContinuousMap.coe_mk, ContinuousMap.coe_mk]
      linarith
    have hball : {v : SmoothFun n M | ∀ x : M, |v x - u x| < ε / 2} =
        (fun v : SmoothFun n M => (⟨v, v.contMDiff.continuous⟩ : C(M, ℝ))) ⁻¹'
          Metric.ball (⟨u, u.contMDiff.continuous⟩ : C(M, ℝ)) (ε / 2) := by
      ext v
      simp only [mem_ofPred_eq, mem_preimage, Metric.mem_ball, ContinuousMap.dist_lt_iff (half_pos hε),
        Real.dist_eq, ContinuousMap.coe_mk]
    rw [hball]
    exact Metric.isOpen_ball.preimage hcont_eval
  obtain ⟨_, hi, ⟨i, rfl⟩⟩ := mem_closure_iff_nhds.1 (hφ u) _ (hopen_C0.mem_nhds
    (fun x => by simp [half_pos hε]))
  refine ⟨i, fun x => ?_⟩
  have h1 : |ψ x - u x| < ε / 2 := by
    have hdist_x := (ContinuousMap.dist_lt_iff (half_pos hε)).1 hu_dist x
    rwa [Real.dist_eq] at hdist_x
  have h2 : |φ i x - u x| < ε / 2 := hi x
  rw [abs_sub_comm] at h2
  linarith [abs_sub_le (ψ x) (u x) (φ i x)]

set_option maxHeartbeats 600000 in
/-- **Theorem 1.5 (`conf`):**
For any fixed Riemannian metric `g₀ ∈ Met n M`, there is a Borel set `U_good ⊆ SmoothFun n M`
whose complement is shy (`IsShy U_goodᶜ`), such that for every `u ∈ U_good`, the conformal metric
`g = conformal u g₀ = e^{2u} g₀` admits integers `p_i → ∞` and varifolds
`V_i ∈ \mathcal S_{p_i}^m(g) ⊆ \mathcal{IV}_m(g)` realizing `\omega_{p_i}^m(g)` with weak weight
equidistribution (`IsWeightEquidistributed g V`) and dense union of supports. -/
theorem theorem_1_5 (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1) (hM : ConnectedSpace M)
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} (hgen : IsWidthGenerator n m M lam)
    (hC : Lemma_2_1_C_Stmt (m := m) M) (hEnv : Theorem_1_6_Stmt M lam)
    (hW : WeylLawGeneral n m M lam)
    (g₀ : SymTensor n M) (hg₀ : g₀ ∈ Met n M) :
    ∃ U_good : Set (SmoothFun n M), IsShy U_goodᶜ ∧
      ∀ u ∈ U_good,
        ∃ (p : ℕ → ℕ) (V : ℕ → Measure (Plane n M)),
          (∀ i, 1 ≤ p i ∧ V i ∈ widthRealizerSet m lam (p i) (conformal u g₀) (conformal_mem_Met u hg₀)) ∧
          Tendsto p atTop atTop ∧
          IsWeightEquidistributed (conformal u g₀) V ∧
          Dense (⋃ i : ℕ, varifoldSupport (V i)) := by
  -- Choose a dense sequence `φ : ℕ → SmoothFun n M`.
  obtain ⟨φ, hφ⟩ := TopologicalSpace.exists_dense_seq (SmoothFun n M)
  let : MeasurableSpace (SmoothFun n M) := borel (SmoothFun n M)
  have : BorelSpace (SmoothFun n M) := ⟨rfl⟩
  -- Define `approxConf j l R K` directly via `traceDiscrepancy` on `mulTensor (2 • φ i) (conformal u g₀)`.
  let approxConf : ℕ → ℕ → ℕ → ℕ → Set (SmoothFun n M) := fun j l R K =>
    {u | ∃ (p : Fin (R + 1) → ℕ) (V : Fin (R + 1) → Measure (Plane n M)) (θ : Fin (R + 1) → ℝ),
      (∀ a, j ≤ p a ∧ 1 ≤ p a ∧ p a ≤ l ∧
        V a ∈ widthRealizerSet m lam (p a) (conformal u g₀) (conformal_mem_Met u hg₀)) ∧
      (∀ a, 0 ≤ θ a) ∧ (∑ a, θ a = 1) ∧
      ∀ i : Fin R, |∑ a, θ a * traceDiscrepancy m (conformal u g₀)
        (mulTensor ((2 : ℝ) • φ i) (conformal u g₀)) (normalizeVarifold (V a))| ≤ 1 / ((K : ℝ) + 1)}
  let U_good : Set (SmoothFun n M) := ⋂ j : ℕ, ⋂ R : ℕ, ⋂ K : ℕ, ⋃ l : ℕ, approxConf j l R K
  -- Step 1: Each `approxConf j l R K` is closed in `SmoothFun n M` (by `Lemma 2.1 (C)` + `continuous_conformal` + `continuous_mulTensor`).
  have happrox_closed : ∀ j l R K, IsClosed (approxConf j l R K) := by
    intro j l R K
    have : FirstCountableTopology (SmoothFun n M) :=
      @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ secondCountable_smoothFun
    rw [← isSeqClosed_iff_isClosed]
    intro s u hs_mem hs_lim
    choose p_seq V_seq θ_seq hp_seq hθ0_seq hθ1_seq hbd_seq using hs_mem
    let pFin : ℕ → (Fin (R + 1) → Fin (l + 1)) := fun ν a =>
      ⟨p_seq ν a, Nat.lt_succ_of_le (hp_seq ν a).2.2.1⟩
    obtain ⟨p₀_fin, hinf⟩ := Finite.exists_infinite_fiber pFin
    have hfreq : ∃ᶠ ν in atTop, pFin ν = p₀_fin := by
      rw [Filter.frequently_atTop]
      intro N₀
      have hnot : ¬ (pFin ⁻¹' {p₀_fin} ⊆ Set.Iio N₀) := fun hsub =>
        hinf.not_finite ((Set.finite_Iio N₀).subset hsub)
      rw [Set.not_subset] at hnot
      obtain ⟨ν, hν_mem, hν_ge⟩ := hnot
      exact ⟨ν, not_lt.1 hν_ge, hν_mem⟩
    obtain ⟨φ₀, hφ₀, hφ₀_eq⟩ := extraction_of_frequently_atTop hfreq
    let p : Fin (R + 1) → ℕ := fun a => (p₀_fin a).1
    have hp_eq : ∀ ν a, p_seq (φ₀ ν) a = p a := fun ν a => congrArg Fin.val (congrFun (hφ₀_eq ν) a)
    have hp_bounds : ∀ a, j ≤ p a ∧ 1 ≤ p a ∧ p a ≤ l := fun a => by
      have h1 := hp_seq (φ₀ 0) a; rw [hp_eq 0 a] at h1; exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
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
    let ψ := φ₀ ∘ φ₁
    have hψ : StrictMono ψ := hφ₀.comp hφ₁
    have hg_ψ : Tendsto (fun ν => conformal (s (ψ ν)) g₀) atTop (𝓝 (conformal u g₀)) :=
      ((continuous_conformal g₀).tendsto u).comp (hs_lim.comp hψ.tendsto_atTop)
    have hV_ψ : ∀ ν a, V_seq (ψ ν) a ∈ widthRealizerSet m lam (p a)
        (conformal (s (ψ ν)) g₀) (conformal_mem_Met _ hg₀) := fun ν a => by
      have h1 := (hp_seq (ψ ν) a).2.2.2
      dsimp only [ψ, Function.comp_apply] at h1 ⊢
      rwa [hp_eq (φ₁ ν) a] at h1
    obtain ⟨φ₂, W, hφ₂, hW⟩ := exists_subseq_widthRealizers h2 h1 hmn hM hgen hC
      (fun ν => conformal_mem_Met (s (ψ ν)) hg₀) (conformal_mem_Met u hg₀) hg_ψ
      p (fun a => (hp_bounds a).2.1) (fun ν => V_seq (ψ ν)) hV_ψ
    refine ⟨p, W, θ, fun a => ⟨(hp_bounds a).1, (hp_bounds a).2.1, (hp_bounds a).2.2, (hW a).1⟩,
      hθ_mem.1, hθ_mem.2, fun i => ?_⟩
    let ρ := ψ ∘ φ₂
    have hρ : StrictMono ρ := hψ.comp hφ₂
    have hg_ρ : Tendsto (fun ν => conformal (s (ρ ν)) g₀) atTop (𝓝 (conformal u g₀)) :=
      ((continuous_conformal g₀).tendsto u).comp (hs_lim.comp hρ.tendsto_atTop)
    have hk_ρ : Tendsto (fun ν => mulTensor ((2 : ℝ) • φ i) (conformal (s (ρ ν)) g₀)) atTop
        (𝓝 (mulTensor ((2 : ℝ) • φ i) (conformal u g₀))) :=
      ((continuous_mulTensor ((2 : ℝ) • φ i)).tendsto _).comp hg_ρ
    have hvol_tr := tendsto_integral_trace (fun ν => conformal_mem_Met (s (ρ ν)) hg₀)
      (conformal_mem_Met u hg₀) hg_ρ hk_ρ
    have hlim_sum : Tendsto (fun ν => ∑ a : Fin (R + 1),
        θ_seq (ρ ν) a * traceDiscrepancy m (conformal (s (ρ ν)) g₀)
          (mulTensor ((2 : ℝ) • φ i) (conformal (s (ρ ν)) g₀))
          (normalizeVarifold (V_seq (ρ ν) a))) atTop
        (𝓝 (∑ a : Fin (R + 1), θ a * traceDiscrepancy m (conformal u g₀)
          (mulTensor ((2 : ℝ) • φ i) (conformal u g₀)) (normalizeVarifold (W a)))) := by
      refine tendsto_finsetSum _ fun a _ => ?_
      have hθ_a : Tendsto (fun ν => θ_seq (ρ ν) a) atTop (𝓝 (θ a)) :=
        ((continuous_apply a).tendsto θ).comp (hθ_lim.comp hφ₂.tendsto_atTop)
      have hW_pos : 0 < (W a) univ := by
        rw [(hW a).1.2]
        exact lt_of_lt_of_le (hgen.2 _ _).1 (mWidth_one_le _ _ (hp_bounds a).2.1)
      have hW_fin : (W a) univ ≠ ⊤ := by
        rw [(hW a).1.2]; exact (hgen.2 _ _).2 (p a) (hp_bounds a).2.1
      have hV_pos : ∀ ν, 0 < (V_seq (ρ ν) a) univ := fun ν => by
        dsimp only [ρ, Function.comp_apply]; rw [(hV_ψ (φ₂ ν) a).2]
        exact lt_of_lt_of_le (hgen.2 _ _).1 (mWidth_one_le _ _ (hp_bounds a).2.1)
      have hV_fin : ∀ ν, (V_seq (ρ ν) a) univ ≠ ⊤ := fun ν => by
        dsimp only [ρ, Function.comp_apply]; rw [(hV_ψ (φ₂ ν) a).2]
        exact (hgen.2 _ _).2 (p a) (hp_bounds a).2.1
      have hmass_deriv : Tendsto (fun ν => massDerivative (conformal (s (ρ ν)) g₀)
          (mulTensor ((2 : ℝ) • φ i) (conformal (s (ρ ν)) g₀)) (V_seq (ρ ν) a)) atTop
          (𝓝 (massDerivative (conformal u g₀) (mulTensor ((2 : ℝ) • φ i) (conformal u g₀)) (W a))) :=
        (hW a).2.tendsto_massDerivative hV_fin hW_fin
          (fun ν => conformal_mem_Met (s (ρ ν)) hg₀) (conformal_mem_Met u hg₀) hg_ρ hk_ρ
      have hint_trace : Tendsto (fun ν => ∫ P, planeTrace (conformal (s (ρ ν)) g₀)
          (mulTensor ((2 : ℝ) • φ i) (conformal (s (ρ ν)) g₀)) P ∂(V_seq (ρ ν) a)) atTop
          (𝓝 (∫ P, planeTrace (conformal u g₀)
            (mulTensor ((2 : ℝ) • φ i) (conformal u g₀)) P ∂(W a))) := by
        have h1 := hmass_deriv.const_mul 2
        refine h1.congr' (Eventually.of_forall fun ν => ?_) |>.trans ?_
        · rw [massDerivative, integral_div]; ring
        · rw [massDerivative, integral_div, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
      have hmw_fin : mWidth m lam (conformal u g₀) (conformal_mem_Met u hg₀) (p a) ≠ ⊤ :=
        (hgen.2 _ _).2 (p a) (hp_bounds a).2.1
      have hmass_lim : Tendsto (fun ν => (V_seq (ρ ν) a).real univ) atTop (𝓝 ((W a).real univ)) := by
        have h1 := (ENNReal.continuousAt_toReal hmw_fin).tendsto.comp
          (tendsto_mWidth (lam := lam) (fun ν => conformal_mem_Met (s (ρ ν)) hg₀)
            (conformal_mem_Met u hg₀) hg_ρ hmw_fin)
        refine h1.congr' (Eventually.of_forall fun ν => ?_) |>.trans ?_
        · dsimp only [ρ, Function.comp_apply]; rw [measureReal_def, (hV_ψ (φ₂ ν) a).2]
        · rw [measureReal_def, (hW a).1.2]
      have hW_real_pos : 0 < (W a).real univ := by
        rw [measureReal_def]; exact ENNReal.toReal_pos hW_pos.ne' hW_fin
      have hmean_lim : Tendsto (fun ν => (m : ℝ) / (n : ℝ) *
          ((1 / totalVolume (conformal (s (ρ ν)) g₀)) *
            ∫ x, planeTrace (conformal (s (ρ ν)) g₀)
              (mulTensor ((2 : ℝ) • φ i) (conformal (s (ρ ν)) g₀)) ⟨x, ⊤⟩
              ∂(areaMeasure (conformal (s (ρ ν)) g₀) M id))) atTop
          (𝓝 ((m : ℝ) / (n : ℝ) * ((1 / totalVolume (conformal u g₀)) *
            ∫ x, planeTrace (conformal u g₀)
              (mulTensor ((2 : ℝ) • φ i) (conformal u g₀)) ⟨x, ⊤⟩
              ∂(areaMeasure (conformal u g₀) M id)))) :=
        ((tendsto_const_nhds.div hvol_tr.1 (totalVolume_pos (conformal_mem_Met u hg₀)).ne').mul
          hvol_tr.2).const_mul _
      have htd : Tendsto (fun ν => traceDiscrepancy m (conformal (s (ρ ν)) g₀)
          (mulTensor ((2 : ℝ) • φ i) (conformal (s (ρ ν)) g₀))
          (normalizeVarifold (V_seq (ρ ν) a))) atTop
          (𝓝 (traceDiscrepancy m (conformal u g₀)
            (mulTensor ((2 : ℝ) • φ i) (conformal u g₀)) (normalizeVarifold (W a)))) := by
        have hsub := (hint_trace.div hmass_lim hW_real_pos.ne').sub hmean_lim
        refine hsub.congr' (Eventually.of_forall fun ν => ?_) |>.trans ?_
        · exact (traceDiscrepancy_normalize_eq (hV_pos ν) (hV_fin ν)).symm
        · rw [traceDiscrepancy_normalize_eq hW_pos hW_fin]
      exact hθ_a.mul htd
    exact le_of_tendsto hlim_sum.abs (Eventually.of_forall fun ν => hbd_seq (ρ ν) i)
  have hU_borel : MeasurableSet[borel (SmoothFun n M)] U_good :=
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun R =>
      MeasurableSet.iInter fun K => MeasurableSet.iUnion fun l => (happrox_closed j l R K).measurableSet
  -- Step 2: `U_goodᶜ` is shy using `hasRandomSeries_smoothFun φ` and `ae_good_on_box_general`!
  obtain ⟨c, T, hT_cont, hc_ne, hT_upd⟩ := hasRandomSeries_smoothFun φ
  have hT_comp : IsCompact (closure (range T)) := by
    have : RegularSpace (SmoothFun n M) := isTopologicalAddGroup_smoothFun.regularSpace
    exact (isCompact_range hT_cont).closure
  refine ⟨U_good, ⟨hU_borel.compl, cubeMeasure.map T, ?_, ⟨closure (range T), hT_comp, ?_⟩,
    fun u₀ => ?_⟩, fun u hu => ?_⟩
  · rw [Measure.map_apply hT_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]
  · rw [Measure.map_apply hT_cont.measurable isClosed_closure.measurableSet.compl]
    have hemp : T ⁻¹' (closure (range T))ᶜ = ∅ := by
      ext w; exact ⟨fun h => h (subset_closure (mem_range_self w)), False.elim⟩
    rw [hemp, measure_empty]
  · -- Show `cubeMeasure {w | T w + u₀ ∉ U_good} = 0` via `cubeMeasure_eq_zero_of_slices` directly on `[0, 1]^R`!
    have hshift_meas : MeasurableSet[borel (SmoothFun n M)] {v | v + u₀ ∈ U_goodᶜ} :=
      (continuous_id.add continuous_const).measurable hU_borel.compl
    rw [Measure.map_apply hT_cont.measurable hshift_meas]
    have hEq_bad : T ⁻¹' {v | v + u₀ ∈ U_goodᶜ} =
        ⋃ (j : ℕ) (R : ℕ) (K : ℕ), {w : Cube | ∀ l : ℕ, T w + u₀ ∉ approxConf j l R K} := by
      ext w; simp [U_good]
    rw [hEq_bad]
    refine measure_iUnion_null fun j => measure_iUnion_null fun R => measure_iUnion_null fun K => ?_
    have hS_meas : MeasurableSet {w : Cube | ∀ l : ℕ, T w + u₀ ∉ approxConf j l R K} := by
      have hEq : {w : Cube | ∀ l : ℕ, T w + u₀ ∉ approxConf j l R K} =
          ⋂ l : ℕ, (fun w => T w + u₀) ⁻¹' (approxConf j l R K)ᶜ := by ext w; simp
      rw [hEq]
      exact MeasurableSet.iInter fun l => (hT_cont.add continuous_const).measurable
        (happrox_closed j l R K).measurableSet.compl
    refine cubeMeasure_eq_zero_of_slices (R := R) hS_meas fun y => ?_
    let u_base : SmoothFun n M := T ((splitCube R).symm (fun _ => 0, y)) + u₀
    let U_fn : (Fin R → ℝ) → SmoothFun n M := fun x => u_base + ∑ i : Fin R, (c i.1 * x i) • φ i.1
    let G : (Fin R → ℝ) → SymTensor n M := fun x => conformal (U_fn x) g₀
    have hG_eq : ∀ x ∈ Set.pi univ (fun _ : Fin R => Icc (0 : ℝ) 1),
        conformal (T ((splitCube R).symm (fun i => clampUnit (x i), y)) + u₀) g₀ = G x := by
      intro x hx
      congr 1
      rw [hasRandomSeries_splitCube hT_upd R (fun i => clampUnit (x i)) y]
      have hclamp : ∀ i : Fin R, (clampUnit (x i) : ℝ) = x i := fun i =>
        clampUnit_coe_of_mem (hx i (mem_univ i)).1 (hx i (mem_univ i)).2
      simp only [U_fn, u_base, hclamp]; abel
    have hG_cont : Continuous G := (continuous_conformal g₀).comp
      (continuous_const.add (continuous_finsetSum _ fun i _ =>
        (continuous_const.mul (continuous_apply i)).smul continuous_const))
    have hG_met : ∀ x ∈ Set.pi univ (fun _ : Fin R => Icc (0 : ℝ) 1), G x ∈ Met n M :=
      fun x _ => conformal_mem_Met (U_fn x) hg₀
    -- Uniform conformal comparability constant `C_comp` on `[0, 1]^R`!
    have hphi_bd : ∀ i : Fin R, ∃ M_i : ℝ, 0 ≤ M_i ∧ ∀ z : M, |φ i.1 z| ≤ M_i := fun i => by
      obtain ⟨M_i, hMi⟩ := isCompact_univ.exists_bound_of_continuousOn (φ i.1).contMDiff.continuous.continuousOn
      refine ⟨max M_i 0, le_max_right _ _, fun z => ?_⟩
      have h1 : |φ i.1 z| ≤ M_i := by simpa [Real.norm_eq_abs] using hMi z (mem_univ z)
      exact h1.trans (le_max_left M_i 0)
    choose M_i hMi0 hMi using hphi_bd
    let A_lip : ℝ := ∑ i : Fin R, |c i.1| * M_i i
    have hA_nn : 0 ≤ A_lip := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hMi0 i)
    -- `e^{2 A_lip * d} ≤ (1 + (e^{A_lip} * A_lip) * d)^2` for `0 ≤ d ≤ 1` (since `e^t - 1 ≤ e^A * t` for `0 ≤ t ≤ A`!).
    let C_comp : ℝ := Real.exp A_lip * A_lip
    have hG_comp : ∀ x ∈ Set.pi univ (fun _ : Fin R => Icc (0 : ℝ) 1),
        ∀ y' ∈ Set.pi univ (fun _ : Fin R => Icc (0 : ℝ) 1),
        ∀ (z : M) (v : TangentSpace (𝓡 n) z),
          (G y').1 z v v ≤ (1 + C_comp * dist x y') ^ 2 * (G x).1 z v v := by
      intro x hx y' hy' z v
      have hd1 : dist x y' ≤ 1 := by
        rw [dist_pi_le_iff zero_le_one]
        intro i
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [(hx i (mem_univ i)).1, (hy' i (mem_univ i)).2],
          by linarith [(hx i (mem_univ i)).2, (hy' i (mem_univ i)).1]⟩
      have hdiff_u : (U_fn y') z - (U_fn x) z ≤ A_lip * dist x y' := by
        have h1 : (U_fn y') z - (U_fn x) z = ∑ i : Fin R, c i.1 * (y' i - x i) * φ i.1 z := by
          have heval : ∀ w : Fin R → ℝ, (U_fn w) z = u_base z + ∑ i : Fin R, (c i.1 * w i) * φ i.1 z := fun w => by
            change u_base z + (∑ i : Fin R, (c i.1 * w i) • φ i.1) z = _
            congr 1
            induction (Finset.univ : Finset (Fin R)) using Finset.induction_on with
            | empty => rfl
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              change ((c a.1 * w a) • φ a.1) z + (∑ i ∈ s, (c i.1 * w i) • φ i.1) z = _
              rw [ih]; rfl
          rw [heval y', heval x, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1]
        calc ∑ i : Fin R, c i.1 * (y' i - x i) * φ i.1 z
            ≤ ∑ i : Fin R, |c i.1 * (y' i - x i) * φ i.1 z| := Finset.sum_le_sum fun _ _ => le_abs_self _
          _ ≤ ∑ i : Fin R, (|c i.1| * M_i i) * dist x y' := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_mul]
              have hdi : |y' i - x i| ≤ dist x y' := by
                rw [abs_sub_comm]; exact (Real.dist_eq _ _).symm ▸ dist_le_pi_dist x y' i
              calc |c i.1| * |y' i - x i| * |φ i.1 z|
                  ≤ |c i.1| * dist x y' * M_i i :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hdi (abs_nonneg _)) (hMi i z)
                      (abs_nonneg _) (mul_nonneg (abs_nonneg _) dist_nonneg)
                _ = |c i.1| * M_i i * dist x y' := by ring
          _ = A_lip * dist x y' := (Finset.sum_mul _ _ _).symm
      have hexp_le : Real.exp (A_lip * dist x y') ≤ 1 + C_comp * dist x y' := by
        have ht0 : 0 ≤ A_lip * dist x y' := mul_nonneg hA_nn dist_nonneg
        have htA : A_lip * dist x y' ≤ A_lip := mul_le_of_le_one_right hA_nn hd1
        have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 (A_lip * dist x y'))
          (Real.continuous_exp.continuousOn)
          (fun t _ => Real.differentiableAt_exp.differentiableWithinAt)
          (C := Real.exp A_lip)
          (fun t ht => by
            rw [Real.deriv_exp]
            exact Real.exp_le_exp.2 ((interior_subset ht).2.trans htA))
          0 ⟨le_rfl, ht0⟩ (A_lip * dist x y') ⟨ht0, le_rfl⟩ ht0
        simp only [Real.exp_zero, sub_zero] at hmvt
        simp only [C_comp]; linarith
      change Real.exp (2 * (U_fn y') z) * g₀.1 z v v ≤
        (1 + C_comp * dist x y') ^ 2 * (Real.exp (2 * (U_fn x) z) * g₀.1 z v v)
      have hpos_g : 0 ≤ g₀.1 z v v := Continuity.nonneg_of_mem hg₀ z v
      have h2exp : Real.exp (2 * (U_fn y') z) =
          Real.exp (A_lip * dist x y') ^ 2 * Real.exp (2 * (U_fn x) z) *
            Real.exp (2 * ((U_fn y') z - (U_fn x) z - A_lip * dist x y')) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hle1 : Real.exp (2 * ((U_fn y') z - (U_fn x) z - A_lip * dist x y')) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith)
      have hsq : Real.exp (A_lip * dist x y') ^ 2 ≤ (1 + C_comp * dist x y') ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2
      have hstep : Real.exp (2 * (U_fn y') z) ≤
          (1 + C_comp * dist x y') ^ 2 * Real.exp (2 * (U_fn x) z) := by
        rw [h2exp]
        calc Real.exp (A_lip * dist x y') ^ 2 * Real.exp (2 * (U_fn x) z) *
              Real.exp (2 * ((U_fn y') z - (U_fn x) z - A_lip * dist x y'))
            ≤ Real.exp (A_lip * dist x y') ^ 2 * Real.exp (2 * (U_fn x) z) * 1 :=
              mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = Real.exp (A_lip * dist x y') ^ 2 * Real.exp (2 * (U_fn x) z) := mul_one _
          _ ≤ (1 + C_comp * dist x y') ^ 2 * Real.exp (2 * (U_fn x) z) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      calc Real.exp (2 * (U_fn y') z) * g₀.1 z v v
          ≤ ((1 + C_comp * dist x y') ^ 2 * Real.exp (2 * (U_fn x) z)) * g₀.1 z v v :=
            mul_le_mul_of_nonneg_right hstep hpos_g
        _ = (1 + C_comp * dist x y') ^ 2 * (Real.exp (2 * (U_fn x) z) * g₀.1 z v v) := by ring
    have hdir_path : ∀ x ∈ Set.pi univ (fun _ : Fin R => Ioo (0 : ℝ) 1), ∀ v : Eu R,
        ∃ (γ' : ℝ → SymTensor n M) (I : Set ℝ),
          IsOpen I ∧ (0 : ℝ) ∈ I ∧ (∀ t ∈ I, G (fun i => x i + t * v i) ∈ Met n M) ∧
          HasPathDeriv (fun t => G (fun i => x i + t * v i)) γ' ∧
          γ' 0 = ∑ i : Fin R, v i • (c i.1 • mulTensor ((2 : ℝ) • φ i.1) (G x)) := by
      intro x _ v
      let φ_v : SmoothFun n M := ∑ i : Fin R, (v i * c i.1) • φ i.1
      have hline : (fun t : ℝ => G (fun i => x i + t * v i)) =
          fun t => conformal (U_fn x + t • φ_v) g₀ := by
        funext t
        refine congrArg (fun u => conformal u g₀) ?_
        apply DFunLike.ext; intro z
        have heval_sum : ∀ (a : Fin R → ℝ), (∑ i : Fin R, a i • φ i.1) z = ∑ i : Fin R, a i * φ i.1 z := fun a => by
          induction (Finset.univ : Finset (Fin R)) using Finset.induction_on with
          | empty => rfl
          | @insert j s hj ih =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj]
            change (a j • φ j.1) z + (∑ i ∈ s, a i • φ i.1) z = _
            rw [ih]; rfl
        change u_base z + (∑ i : Fin R, (c i.1 * (x i + t * v i)) • φ i.1) z =
          (u_base z + (∑ i : Fin R, (c i.1 * x i) • φ i.1) z) + t * (∑ i : Fin R, (v i * c i.1) • φ i.1) z
        rw [heval_sum, heval_sum, heval_sum, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      refine ⟨fun t => mulTensor ((2 : ℝ) • φ_v) (conformal (U_fn x + t • φ_v) g₀),
        univ, isOpen_univ, mem_univ 0, fun t _ => by rw [congrFun hline t]; exact conformal_mem_Met _ hg₀, ?_, ?_⟩
      · rw [hline]; exact hasPathDeriv_conformal (U_fn x) φ_v g₀
      · simp only [zero_smul, add_zero]
        apply Subtype.ext; apply DFunLike.ext; intro z; apply ContinuousLinearMap.ext; intro w₁
        apply ContinuousLinearMap.ext; intro w₂
        have hφv_eval : φ_v z = ∑ i : Fin R, (v i * c i.1) * φ i.1 z := by
          dsimp only [φ_v]
          induction (Finset.univ : Finset (Fin R)) using Finset.induction_on with
          | empty => rfl
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change ((v a * c a.1) • φ a.1) z + (∑ i ∈ s, (v i * c i.1) • φ i.1) z = _
            rw [ih]; rfl
        have hsum_eval : (∑ i : Fin R, v i • (c i.1 • mulTensor ((2 : ℝ) • φ i.1) (G x))).1 z w₁ w₂ =
            ∑ i : Fin R, v i * (c i.1 * ((2 * φ i.1 z) * (G x).1 z w₁ w₂)) := by
          induction (Finset.univ : Finset (Fin R)) using Finset.induction_on with
          | empty => rfl
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change (v a • (c a.1 • mulTensor ((2 : ℝ) • φ a.1) (G x))).1 z w₁ w₂ +
              (∑ i ∈ s, v i • (c i.1 • mulTensor ((2 : ℝ) • φ i.1) (G x))).1 z w₁ w₂ = _
            rw [ih]; rfl
        change (2 * φ_v z) * (G x).1 z w₁ w₂ = _
        rw [hφv_eval, hsum_eval, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
    have hae := ae_good_on_box_general h2 h1 hmn hM hgen hC hEnv hW (fun _ : Fin R => zero_lt_one)
      G hG_cont hG_met C_comp (by positivity) hG_comp (fun i : Fin R => c i.1) (fun i => hc_ne i.1)
      (fun i x => mulTensor ((2 : ℝ) • φ i.1) (G x)) hdir_path
    have hslice_sub : {x : Fin R → ℝ | (∀ i : Fin R, x i ∈ Icc (0 : ℝ) 1) ∧
        (splitCube R).symm (fun i => clampUnit (x i), y) ∈
          {w : Cube | ∀ l : ℕ, T w + u₀ ∉ approxConf j l R K}} ⊆
        {x : Fin R → ℝ | x ∈ Set.pi univ (fun _ : Fin R => Icc (0 : ℝ) 1) ∧
          ¬ (∃ hx : G x ∈ Met n M, ∀ (j' : ℕ) (ε : ℝ), 0 < ε →
            ∃ (L : ℕ) (p : Fin L → ℕ) (V : Fin L → Measure (Plane n M)) (θ : Fin L → ℝ),
              1 ≤ L ∧ (∀ l, j' ≤ p l ∧ 1 ≤ p l ∧ V l ∈ widthRealizerSet m lam (p l) (G x) hx) ∧
              (∀ l, 0 ≤ θ l) ∧ (∑ l, θ l = 1) ∧
              ∀ i : Fin R, |∑ l, θ l * traceDiscrepancy m (G x)
                (mulTensor ((2 : ℝ) • φ i.1) (G x)) (normalizeVarifold (V l))| < ε)} := by
      intro x ⟨hx01, hx_not⟩
      have hxB : x ∈ Set.pi univ (fun _ : Fin R => Icc (0 : ℝ) 1) := fun i _ => hx01 i
      refine ⟨hxB, fun ⟨hx_met, hgood⟩ => ?_⟩
      obtain ⟨L, p, V, θ, hL1, hpV, hθ0, hθ1, hbd⟩ := hgood j (1 / ((K : ℝ) + 1)) (by positivity)
      let l : ℕ := max j (Finset.univ.sup p)
      let Kset : Set (Eu R) := {z : Eu R | ∃ p₀ : ℕ, j ≤ p₀ ∧ 1 ≤ p₀ ∧ p₀ ≤ l ∧
        ∃ W ∈ widthRealizerSet m lam p₀ (G x) hx_met,
          ∀ i : Fin R, z i = traceDiscrepancy m (G x) (mulTensor ((2 : ℝ) • φ i.1) (G x)) (normalizeVarifold W)}
      let yOf : Fin L → Eu R := fun a =>
        WithLp.toLp 2 fun i : Fin R => traceDiscrepancy m (G x)
          (mulTensor ((2 : ℝ) • φ i.1) (G x)) (normalizeVarifold (V a))
      have hyOf_mem : ∀ a, yOf a ∈ Kset := fun a =>
        ⟨p a, (hpV a).1, (hpV a).2.1, le_trans (Finset.le_sup (Finset.mem_univ a)) (le_max_right _ _),
          V a, (hpV a).2.2, fun _ => rfl⟩
      have hKne : Kset.Nonempty := ⟨yOf ⟨0, by omega⟩, hyOf_mem ⟨0, by omega⟩⟩
      let xpt : Eu R := ∑ a : Fin L, θ a • yOf a
      have hxpt_conv : xpt ∈ convexHull ℝ Kset :=
        (convex_convexHull ℝ Kset).sum_mem (fun a _ => hθ0 a) hθ1 fun a _ =>
          subset_convexHull ℝ Kset (hyOf_mem a)
      obtain ⟨w', y', hw'0, hw'1, hy'K, hsum'⟩ := caratheodory_eu hKne hxpt_conv
      choose p' hp'j hp'1 hp'l W' hW' hyW' using hy'K
      apply hx_not l
      have hEq_g := hG_eq x hxB
      -- Transfer from `G x` to `conformal (T ... + u₀) g₀`:
      refine ⟨p', W', w', fun a => ⟨hp'j a, hp'1 a, hp'l a, ?_⟩, hw'0, hw'1, fun i => ?_⟩
      · have hWa := hW' a
        refine ⟨?_, ?_⟩
        · rw [hEq_g]; exact hWa.1
        · have h2 := hWa.2
          rw [h2]
          congr 1; exact hEq_g.symm
      · have hcoord : ∑ a : Fin (R + 1), w' a * traceDiscrepancy m (G x)
              (mulTensor ((2 : ℝ) • φ i.1) (G x)) (normalizeVarifold (W' a)) =
            ∑ a : Fin L, θ a * traceDiscrepancy m (G x)
              (mulTensor ((2 : ℝ) • φ i.1) (G x)) (normalizeVarifold (V a)) := by
          have hxi := congrArg (fun z : Eu R => z i) hsum'
          have hL_eval : (∑ a : Fin (R + 1), w' a • y' a) i =
              ∑ a : Fin (R + 1), w' a * traceDiscrepancy m (G x)
                (mulTensor ((2 : ℝ) • φ i.1) (G x)) (normalizeVarifold (W' a)) := by
            simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact Finset.sum_congr rfl fun a _ => by rw [← hyW' a i]
          have hR_eval : xpt i = ∑ a : Fin L, θ a * traceDiscrepancy m (G x)
              (mulTensor ((2 : ℝ) • φ i.1) (G x)) (normalizeVarifold (V a)) := by
            simp [xpt, yOf]
          rw [← hL_eval, hxi, hR_eval]
        rw [hEq_g, hcoord]
        exact (hbd i).le
    rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Icc), ae_iff] at hae
    refine measure_mono_null hslice_sub ?_
    refine measure_mono_null (fun x hx => ?_) hae
    simp only [mem_ofPred_eq, not_imp]
    exact ⟨hx.1, hx.2⟩
  · -- Step 3: For every `u ∈ U_good`, build `p_i → ∞` and `V_i ∈ S_{p_i}^m(conformal u g₀)` with
    -- `IsWeightEquidistributed (conformal u g₀) V` via `exists_averaging_sequence` + `exists_dense_smoothFun_near`!
    set g := conformal u g₀
    have hg : g ∈ Met n M := conformal_mem_Met u hg₀
    simp only [U_good, mem_iInter, mem_iUnion] at hu
    have hex_blk : ∀ s : ℕ, ∃ (p : Fin (s + 1) → ℕ) (V : Fin (s + 1) → Measure (Plane n M))
        (θ : Fin (s + 1) → ℝ),
        (∀ a, s + 1 ≤ p a ∧ 1 ≤ p a ∧ V a ∈ widthRealizerSet m lam (p a) g hg) ∧
        (∀ a, 0 ≤ θ a) ∧ (∑ a, θ a = 1) ∧
        ∀ i : Fin s, |∑ a, θ a * weightDiscrepancy g (φ i) (normalizeVarifold (V a))| ≤
          1 / ((s : ℝ) + 1) := by
      intro s
      obtain ⟨l, p, V, θ, hpV, hθ0, hθ1, hbd⟩ := hu (s + 1) s s
      refine ⟨p, V, θ, fun a => ⟨(hpV a).1, (hpV a).2.1, (hpV a).2.2.2⟩, hθ0, hθ1, fun i => ?_⟩
      have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
      have hbi := hbd i
      have hEq : ∑ a : Fin (s + 1), θ a * traceDiscrepancy m g (mulTensor ((2 : ℝ) • φ i) g)
            (normalizeVarifold (V a)) =
          (2 * (m : ℝ)) * ∑ a : Fin (s + 1), θ a * weightDiscrepancy g (φ i) (normalizeVarifold (V a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hVm : IsMVarifold m (V a) :=
          isMVarifold_of_isIntegralVarifold (admissibleVarifolds_subset_IV (hpV a).2.2.2.1).2.1
        have hV0 : 0 < (V a) univ := by
          rw [(hpV a).2.2.2.2]; exact lt_of_lt_of_le (hgen.2 g hg).1 (mWidth_one_le g hg (hpV a).2.1)
        have hVfin : (V a) univ ≠ ⊤ := by
          rw [(hpV a).2.2.2.2]; exact (hgen.2 g hg).2 (p a) (hpV a).2.1
        rw [traceDiscrepancy_mulTensor_eq h2 hg (φ i) hVm hV0 hVfin]; ring
      rw [hEq, abs_mul, abs_of_pos hm_pos] at hbi
      have h2m_ge1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
        linarith
      nlinarith [abs_nonneg (∑ a : Fin (s + 1), θ a * weightDiscrepancy g (φ i) (normalizeVarifold (V a)))]
    choose p_blk V_blk θ_blk hpV_blk hθ0_blk hθ1_blk hbd_blk using hex_blk
    -- Flatten blocks `(s, a)` (`a : Fin (s + 1)`) using `offset s = ∑ t < s, (t + 1)`!
    let offset : ℕ → ℕ := fun s => ∑ t ∈ Finset.range s, (t + 1)
    have hoffset_strict : StrictMono offset := strictMono_nat_of_lt_succ fun s => by
      simp only [offset, Finset.sum_range_succ]; omega
    have hoffset_loc : ∀ q : ℕ, ∃ s : ℕ, offset s ≤ q ∧ q < offset (s + 1) := by
      intro q
      have hex_gt : ∃ s, q < offset s := ⟨q + 1, lt_of_lt_of_le (Nat.lt_succ_self q)
        (hoffset_strict.id_le (q + 1))⟩
      let s₀ := Nat.find hex_gt
      have hs₀_lt : q < offset s₀ := Nat.find_spec hex_gt
      have hs₀_pos : 0 < s₀ := by
        by_contra h0; have hs0 : s₀ = 0 := by omega
        rw [hs0] at hs₀_lt; simp [offset] at hs₀_lt
      refine ⟨s₀ - 1, ?_, by rwa [Nat.sub_add_cancel hs₀_pos]⟩
      by_contra hlt
      exact Nat.find_min hex_gt (Nat.sub_lt hs₀_pos Nat.one_pos) (not_le.1 hlt)
    choose blk_of hblk_le hblk_lt using hoffset_loc
    have hblk_idx : ∀ q : ℕ, q - offset (blk_of q) < blk_of q + 1 := fun q => by
      have h1 := hblk_lt q; have h2 := hblk_le q
      dsimp only [offset] at h1 h2 ⊢; rw [Finset.sum_range_succ] at h1; omega
    have hblk_at : ∀ (s : ℕ) (a : Fin (s + 1)),
        blk_of (offset s + a.1) = s ∧ (offset s + a.1) - offset s = a.1 := by
      intro s a
      have hlo : offset s ≤ offset s + a.1 := Nat.le_add_right _ _
      have hhi : offset s + a.1 < offset (s + 1) := by simp only [offset, Finset.sum_range_succ]; omega
      have hs_eq : blk_of (offset s + a.1) = s := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hoffset_strict.monotone hlt, hblk_lt (offset s + a.1)]
        · linarith [hoffset_strict.monotone hgt, hblk_le (offset s + a.1)]
      exact ⟨hs_eq, Nat.add_sub_cancel_left _ _⟩
    let p_pool : ℕ → ℕ := fun q => p_blk (blk_of q) ⟨q - offset (blk_of q), hblk_idx q⟩
    let V_pool : ℕ → Measure (Plane n M) := fun q => V_blk (blk_of q) ⟨q - offset (blk_of q), hblk_idx q⟩
    have hpV_pool : ∀ q, blk_of q + 1 ≤ p_pool q ∧ 1 ≤ p_pool q ∧
        V_pool q ∈ widthRealizerSet m lam (p_pool q) g hg :=
      fun q => hpV_blk (blk_of q) ⟨q - offset (blk_of q), hblk_idx q⟩
    have hpool_at : ∀ (s : ℕ) (a : Fin (s + 1)),
        p_pool (offset s + a.1) = p_blk s a ∧ V_pool (offset s + a.1) = V_blk s a := by
      intro s a; obtain ⟨h1, h2⟩ := hblk_at s a
      refine ⟨?_, ?_⟩
      · dsimp only [p_pool]; generalize_proofs pf; revert pf; rw [h1, h2]; intro pf; rfl
      · dsimp only [V_pool]; generalize_proofs pf; revert pf; rw [h1, h2]; intro pf; rfl
    have hV_pool_pos : ∀ q, 0 < (V_pool q) univ := fun q => by
      rw [(hpV_pool q).2.2.2]
      exact lt_of_lt_of_le (hgen.2 g hg).1 (mWidth_one_le g hg (hpV_pool q).2.1)
    have hV_pool_fin : ∀ q, (V_pool q) univ ≠ ⊤ := fun q => by
      rw [(hpV_pool q).2.2.2]; exact (hgen.2 g hg).2 (p_pool q) (hpV_pool q).2.1
    let w : ℕ → ℝ := fun q => (V_pool q).real univ
    let x : ℕ → ℕ → ℝ := fun r q => weightDiscrepancy g (φ r) (normalizeVarifold (V_pool q))
    have hw_pos : ∀ q, 1 ≤ q → 0 < w q := fun q _ => by
      dsimp only [w]; rw [measureReal_def]; exact ENNReal.toReal_pos (hV_pool_pos q).ne' (hV_pool_fin q)
    have hx_bdd : ∀ r : ℕ, ∃ C : ℝ, ∀ q : ℕ, |x r q| ≤ C := by
      intro r
      obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn (φ r).contMDiff.continuous.continuousOn
      have hC₀_abs : ∀ z : M, |φ r z| ≤ max C₀ 0 := fun z => by
        have h1 : |φ r z| ≤ C₀ := by simpa [Real.norm_eq_abs] using hC₀ z (mem_univ z)
        exact h1.trans (le_max_left C₀ 0)
      refine ⟨max C₀ 0 + |(1 / totalVolume g) * ∫ z, φ r z ∂(areaMeasure g M id)|, fun q => ?_⟩
      simp only [x, weightDiscrepancy]
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      have hVq_pos : 0 < (V_pool q).real univ := by
        rw [measureReal_def]; exact ENNReal.toReal_pos (hV_pool_pos q).ne' (hV_pool_fin q)
      have hint_eq : ∫ z, φ r z ∂(varifoldWeight (normalizeVarifold (V_pool q))) =
          (∫ P, φ r P.pt ∂(V_pool q)) / (V_pool q).real univ := by
        rw [varifoldWeight, integral_map continuous_planePt.aemeasurable
          (φ r).contMDiff.continuous.aestronglyMeasurable,
          integral_normalizeVarifold (hV_pool_pos q) (hV_pool_fin q)]
      rw [hint_eq, abs_div, abs_of_pos hVq_pos, div_le_iff₀ hVq_pos]
      have : IsFiniteMeasure (V_pool q) := ⟨(hV_pool_fin q).lt_top⟩
      calc |∫ P, φ r P.pt ∂(V_pool q)|
          ≤ ∫ P, |φ r P.pt| ∂(V_pool q) := abs_integral_le_integral_abs
        _ ≤ ∫ _P, max C₀ 0 ∂(V_pool q) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun P => hC₀_abs P.pt)
        _ = max C₀ 0 * (V_pool q).real univ := by rw [integral_const, smul_eq_mul, mul_comm]
    choose C hC_bd using hx_bdd
    have hlin : ∀ (R : ℕ) (a : Fin R → ℝ), ∀ ε > 0, ∀ j : ℕ, ∃ q, j ≤ q ∧ ∑ r, a r * x r q < ε := by
      intro R a ε hε j
      let A : ℝ := ∑ r : Fin R, |a r|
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
      have havg_lt : ∑ b : Fin (s + 1), θ_blk s b *
          (∑ r : Fin R, a r * weightDiscrepancy g (φ r) (normalizeVarifold (V_blk s b))) < ε := by
        have hswap : ∑ b : Fin (s + 1), θ_blk s b *
            (∑ r : Fin R, a r * weightDiscrepancy g (φ r) (normalizeVarifold (V_blk s b))) =
            ∑ r : Fin R, a r *
              (∑ b : Fin (s + 1), θ_blk s b * weightDiscrepancy g (φ r) (normalizeVarifold (V_blk s b))) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hswap]
        calc ∑ r : Fin R, a r *
                (∑ b : Fin (s + 1), θ_blk s b * weightDiscrepancy g (φ r) (normalizeVarifold (V_blk s b)))
            ≤ ∑ r : Fin R, |a r *
                (∑ b : Fin (s + 1), θ_blk s b * weightDiscrepancy g (φ r) (normalizeVarifold (V_blk s b)))| :=
              Finset.sum_le_sum fun _ _ => le_abs_self _
          _ ≤ ∑ r : Fin R, |a r| * (1 / ((s : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hbd_blk s ⟨r.1, lt_of_lt_of_le r.2 hs_R⟩) (abs_nonneg _)
          _ = A / ((s : ℝ) + 1) := by rw [← Finset.sum_mul]; ring
          _ < ε := hS_lt
      have hex_b : ∃ b : Fin (s + 1),
          ∑ r : Fin R, a r * weightDiscrepancy g (φ r) (normalizeVarifold (V_blk s b)) < ε := by
        by_contra hall; push Not at hall
        have hge : ε ≤ ∑ b : Fin (s + 1), θ_blk s b *
            (∑ r : Fin R, a r * weightDiscrepancy g (φ r) (normalizeVarifold (V_blk s b))) := by
          calc ε = (∑ b : Fin (s + 1), θ_blk s b) * ε := by rw [hθ1_blk s, one_mul]
            _ = ∑ b : Fin (s + 1), θ_blk s b * ε := Finset.sum_mul _ _ _
            _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hall b) (hθ0_blk s b)
        linarith
      obtain ⟨b, hb⟩ := hex_b
      refine ⟨offset s + b.1, hs_j.trans (Nat.le_add_right _ _), ?_⟩
      simpa [x, (hpool_at s b).2] using hb
    obtain ⟨P, hP1, hP_inf, hP_avg⟩ := exists_averaging_sequence hw_pos hC_bd hlin
    have hp_inf : Tendsto (fun i => p_pool (P i)) atTop atTop := by
      have hblk_inf : Tendsto blk_of atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        refine ⟨offset B, fun q hq => ?_⟩
        by_contra hlt
        linarith [hoffset_strict.monotone (not_le.1 hlt), hblk_lt q]
      exact tendsto_atTop_mono (fun i => (Nat.le_succ _).trans (hpV_pool (P i)).1) (hblk_inf.comp hP_inf)
    have hwt : IsWeightEquidistributed g (fun i => V_pool (P i)) := by
      intro ψ
      have havg_φ : ∀ r : ℕ, Tendsto (fun q : ℕ =>
          (∑ i ∈ Finset.range q, ∫ z, φ r z ∂(varifoldWeight (V_pool (P i)))) /
            (∑ i ∈ Finset.range q, (V_pool (P i)).real univ)) atTop
          (𝓝 ((1 / totalVolume g) * ∫ z, φ r z ∂(areaMeasure g M id))) := by
        intro r
        set cM : ℝ := (1 / totalVolume g) * ∫ z, φ r z ∂(areaMeasure g M id)
        have h1 := (hP_avg r).add_const cM
        rw [zero_add] at h1
        refine h1.congr' (eventually_atTop.2 ⟨1, fun q hq => ?_⟩)
        have hTpos : 0 < ∑ i ∈ Finset.range q, w (P i) :=
          Finset.sum_pos (fun i _ => hw_pos (P i) (hP1 i)) (Finset.nonempty_range_iff.2 (by omega))
        have hnum : ∑ i ∈ Finset.range q, w (P i) * x r (P i) =
            (∑ i ∈ Finset.range q, ∫ z, φ r z ∂(varifoldWeight (V_pool (P i)))) -
              (∑ i ∈ Finset.range q, w (P i)) * cM := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [x, w, weightDiscrepancy, mul_sub]
          congr 1
          have hint_eq : ∫ z, φ r z ∂(varifoldWeight (normalizeVarifold (V_pool (P i)))) =
              (∫ z, φ r z ∂(varifoldWeight (V_pool (P i)))) / (V_pool (P i)).real univ := by
            rw [varifoldWeight, varifoldWeight,
              integral_map continuous_planePt.aemeasurable (φ r).contMDiff.continuous.aestronglyMeasurable,
              integral_map continuous_planePt.aemeasurable (φ r).contMDiff.continuous.aestronglyMeasurable,
              integral_normalizeVarifold (hV_pool_pos (P i)) (hV_pool_fin (P i))]
          rw [hint_eq, mul_div_cancel₀ _ (hw_pos (P i) (hP1 i)).ne']
        rw [hnum, sub_div, mul_div_cancel_left₀ _ hTpos.ne', sub_add_cancel]
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨r, hr⟩ := exists_dense_smoothFun_near hφ ψ (by positivity : (0 : ℝ) < ε / 3)
      obtain ⟨Q, hQ⟩ := (Metric.tendsto_atTop.1 (havg_φ r)) (ε / 3) (by positivity)
      refine ⟨max Q 1, fun q hq => ?_⟩
      have hq1 : 1 ≤ q := le_trans (le_max_right Q 1) hq
      have hqQ : Q ≤ q := le_trans (le_max_left Q 1) hq
      have hTpos : 0 < ∑ i ∈ Finset.range q, (V_pool (P i)).real univ :=
        Finset.sum_pos (fun i _ => hw_pos (P i) (hP1 i)) (Finset.nonempty_range_iff.2 (by omega))
      have hdiff_V : |(∑ i ∈ Finset.range q, ∫ z, ψ z ∂(varifoldWeight (V_pool (P i)))) /
            (∑ i ∈ Finset.range q, (V_pool (P i)).real univ) -
          (∑ i ∈ Finset.range q, ∫ z, φ r z ∂(varifoldWeight (V_pool (P i)))) /
            (∑ i ∈ Finset.range q, (V_pool (P i)).real univ)| ≤ ε / 3 := by
        rw [← sub_div, abs_div, abs_of_pos hTpos, div_le_iff₀ hTpos, ← Finset.sum_sub_distrib]
        calc |∑ i ∈ Finset.range q, ((∫ z, ψ z ∂(varifoldWeight (V_pool (P i)))) -
                (∫ z, φ r z ∂(varifoldWeight (V_pool (P i)))))|
            ≤ ∑ i ∈ Finset.range q, |(∫ z, ψ z ∂(varifoldWeight (V_pool (P i)))) -
                (∫ z, φ r z ∂(varifoldWeight (V_pool (P i))))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range q, (ε / 3) * (V_pool (P i)).real univ := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hwt_fin : IsFiniteMeasure (varifoldWeight (V_pool (P i))) := by
                refine ⟨?_⟩
                rw [varifoldWeight, Measure.map_apply continuous_planePt.measurable MeasurableSet.univ,
                  preimage_univ]
                exact (hV_pool_fin (P i)).lt_top
              have hwt_real : (varifoldWeight (V_pool (P i))).real univ = (V_pool (P i)).real univ := by
                rw [measureReal_def, measureReal_def, varifoldWeight,
                  Measure.map_apply continuous_planePt.measurable MeasurableSet.univ, preimage_univ]
              have hψ_int : Integrable ψ (varifoldWeight (V_pool (P i))) :=
                ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
              have hφ_int : Integrable (φ r) (varifoldWeight (V_pool (P i))) :=
                (φ r).contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
              rw [← integral_sub hψ_int hφ_int]
              calc |∫ z, (ψ z - φ r z) ∂(varifoldWeight (V_pool (P i)))|
                  ≤ ∫ z, |ψ z - φ r z| ∂(varifoldWeight (V_pool (P i))) := abs_integral_le_integral_abs
                _ ≤ ∫ _z, (ε / 3) ∂(varifoldWeight (V_pool (P i))) :=
                    integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                      (integrable_const _) (Eventually.of_forall hr)
                _ = (ε / 3) * (V_pool (P i)).real univ := by
                    rw [integral_const, smul_eq_mul, hwt_real, mul_comm]
          _ = (ε / 3) * ∑ i ∈ Finset.range q, (V_pool (P i)).real univ := (Finset.mul_sum _ _ _).symm
      have hdiff_M : |(1 / totalVolume g) * ∫ z, ψ z ∂(areaMeasure g M id) -
          (1 / totalVolume g) * ∫ z, φ r z ∂(areaMeasure g M id)| ≤ ε / 3 := by
        have : IsFiniteMeasure (areaMeasure g M id) :=
          ⟨(areaMeasure_univ_ne_top g M contMDiff_id).lt_top⟩
        have hvol_pos : 0 < totalVolume g := totalVolume_pos hg
        have hψ_int : Integrable ψ (areaMeasure g M id) :=
          ψ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hφ_int : Integrable (φ r) (areaMeasure g M id) :=
          (φ r).contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [← mul_sub, ← integral_sub hψ_int hφ_int, abs_mul, abs_of_pos (one_div_pos.2 hvol_pos)]
        have h1 : |∫ z, (ψ z - φ r z) ∂(areaMeasure g M id)| ≤ (ε / 3) * totalVolume g := by
          calc |∫ z, (ψ z - φ r z) ∂(areaMeasure g M id)|
              ≤ ∫ z, |ψ z - φ r z| ∂(areaMeasure g M id) := abs_integral_le_integral_abs
            _ ≤ ∫ _z, (ε / 3) ∂(areaMeasure g M id) :=
                integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                  (integrable_const _) (Eventually.of_forall hr)
            _ = (ε / 3) * totalVolume g := by rw [integral_const, smul_eq_mul, totalVolume, mul_comm]
        calc (1 / totalVolume g) * |∫ z, (ψ z - φ r z) ∂(areaMeasure g M id)|
            ≤ (1 / totalVolume g) * ((ε / 3) * totalVolume g) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ε / 3 := by field_simp
      have hmid := hQ q hqQ
      rw [Real.dist_eq] at hmid ⊢
      have htri1 := abs_sub_le
        ((∑ i ∈ Finset.range q, ∫ z, ψ z ∂(varifoldWeight (V_pool (P i)))) /
          (∑ i ∈ Finset.range q, (V_pool (P i)).real univ))
        ((∑ i ∈ Finset.range q, ∫ z, φ r z ∂(varifoldWeight (V_pool (P i)))) /
          (∑ i ∈ Finset.range q, (V_pool (P i)).real univ))
        ((1 / totalVolume g) * ∫ z, ψ z ∂(areaMeasure g M id))
      have htri2 := abs_sub_le
        ((∑ i ∈ Finset.range q, ∫ z, φ r z ∂(varifoldWeight (V_pool (P i)))) /
          (∑ i ∈ Finset.range q, (V_pool (P i)).real univ))
        ((1 / totalVolume g) * ∫ z, φ r z ∂(areaMeasure g M id))
        ((1 / totalVolume g) * ∫ z, ψ z ∂(areaMeasure g M id))
      rw [abs_sub_comm ((1 / totalVolume g) * ∫ z, φ r z ∂(areaMeasure g M id))] at htri2
      linarith
    exact ⟨fun i => p_pool (P i), fun i => V_pool (P i),
      fun i => ⟨(hpV_pool (P i)).2.1, (hpV_pool (P i)).2.2⟩, hp_inf, hwt,
      dense_supports_of_weightEquidistributed hg (fun i => hV_pool_fin (P i)) hwt⟩

end MinimalEquidistribution

