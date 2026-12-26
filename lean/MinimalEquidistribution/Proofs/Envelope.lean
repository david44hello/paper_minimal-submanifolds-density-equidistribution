/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.LocalizedDeformation
public import MinimalEquidistribution.Proofs.HomotopyInvariance
public import MinimalEquidistribution.Proofs.FirstVariation
public import MinimalEquidistribution.Proofs.Widths
public import MinimalEquidistribution.Paper.Thm16Lock
public import DistinctAreas.Width.Limits

/-!
# Section 4.1–4.2: Continuous Interpolation `(T1)` and the Envelope Theorem (Theorem 1.6)

We prove:
* `mod2Cycle_isMVarifold`: the varifold `|T|_g` of every mod-2 integral `m`-cycle is a finite
  `m`-varifold (`IsMVarifold m (T.varifold g hg)`).
* `Mod2Cycle.flatDist_symm`, `Mod2Cycle.flatDist_triangle`: symmetry and triangle inequality for
  the flat distance `\mathcal F_g`.
* **`continuous_interpolation_T1`:** Section 4.1 derivation of continuous pointwise
  interpolation `(T1)` from `DiscreteInterpolation`, `AlmgrenExtension`, `FlatHomotopyThreshold`,
  and `PittsVarifoldConvergence`.
* **`theorem_1_6 : Theorem_1_6_Stmt M lam`** (Theorem 1.6 — Envelope Theorem).
* **`theorem_1_6_constPath : Theorem_1_6_ConstPath_Stmt M lam`** (constant paths,
  `\mathcal S_p^m(g) ≠ ∅`).
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Part 1: `mod2Cycle_isMVarifold` and flat-distance metric properties -/

/-- Every mod-2 integral `m`-cycle defines a finite `m`-varifold. -/
theorem mod2Cycle_isMVarifold (g : SymTensor n M) (hg : g ∈ Met n M) (T : Mod2Cycle m M) :
    IsMVarifold m (T.varifold g hg) := by
  refine ⟨T.1.varifold_univ_ne_top g hg, ?_⟩
  have hS_meas : MeasurableSet {P : Plane n M | Module.finrank ℝ P.dir ≠ m} := by
    have hEq : {P : Plane n M | Module.finrank ℝ P.dir ≠ m} =
        (fun P : Plane n M => (Module.finrank ℝ P.dir : ℝ)) ⁻¹' {(m : ℝ)}ᶜ := by
      ext P; simp
    rw [hEq]
    exact (isClosed_singleton.isOpen_compl.preimage continuous_plane_finrank).measurableSet
  rcases T with ⟨S, _⟩
  induction S using Quotient.ind with
  | _ R =>
    change (R.varifold g) {P : Plane n M | Module.finrank ℝ P.dir ≠ m} = 0
    rw [RectRep.varifold, Measure.sum_apply _ hS_meas]
    refine ENNReal.tsum_eq_zero.2 fun j => ?_
    have hp := R.piece j
    change (Measure.map (tangentPlaneMap (R.F j))
      ((volume.restrict (R.K j)).withDensity fun y => ENNReal.ofReal (areaDensity g (R.F j) y)))
      {P : Plane n M | Module.finrank ℝ P.dir ≠ m} = 0
    rw [Measure.map_apply_of_aemeasurable (hp.aemeasurable_tangentPlaneMap g) hS_meas]
    refine withDensity_absolutelyContinuous _ _ ?_
    refine measure_mono_null (t := (R.K j)ᶜ) (fun y hy => ?_) ?_
    · intro hyK
      rcases hp with ⟨_, _, _, _, _, _, _, _, hdF⟩
      have hinj := hdF y (subset_closure hyK)
      have h1 : Module.finrank ℝ (mfderiv (𝓡 m) (𝓡 n) (R.F j) y).range = Module.finrank ℝ (Eu m) :=
        LinearMap.finrank_range_of_inj hinj
      rw [finrank_euclideanSpace_fin] at h1
      exact hy h1
    · rw [Measure.restrict_apply hp.1.compl]; simp

/-- Symmetry of `Mod2Cycle.flatDist` (immediate from `S - T = T - S` in mod-2 chains). -/
theorem Mod2Cycle.flatDist_symm (g : SymTensor n M) (hg : g ∈ Met n M) (S T : Mod2Cycle m M) :
    Mod2Cycle.flatDist g hg S T = Mod2Cycle.flatDist g hg T S := by
  unfold Mod2Cycle.flatDist
  have hEq : S.1 - T.1 = T.1 - S.1 := RectChain.add_comm S.1 T.1
  rw [hEq]

/-- Triangle inequality for `Mod2Cycle.flatDist`. -/
theorem Mod2Cycle.flatDist_triangle (g : SymTensor n M) (hg : g ∈ Met n M)
    (R S T : Mod2Cycle m M) :
    Mod2Cycle.flatDist g hg R T ≤ Mod2Cycle.flatDist g hg R S + Mod2Cycle.flatDist g hg S T := by
  unfold Mod2Cycle.flatDist
  -- `iInf` over `(A₁, B₁)` + `iInf` over `(A₂, B₂)` bounds `iInf` over `(A₁ + A₂, B₁ + B₂)`!
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set dRS : ℝ≥0∞ := ⨅ A, ⨅ B, ⨅ (_ : IsMod2Boundary B ((R.1 - S.1) + A)), A.mass g hg + B.mass g hg
  set dST : ℝ≥0∞ := ⨅ A, ⨅ B, ⨅ (_ : IsMod2Boundary B ((S.1 - T.1) + A)), A.mass g hg + B.mass g hg
  by_cases hRS : dRS = ⊤
  · rw [hRS, top_add, top_add]; exact le_top
  by_cases hST : dST = ⊤
  · rw [hST, add_top, top_add]; exact le_top
  have hε2 : (0 : ℝ≥0∞) < ε / 2 :=
    ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨A₁, h1⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right hRS hε2.ne')
  obtain ⟨B₁, h1⟩ := iInf_lt_iff.1 h1
  obtain ⟨hB₁, h1⟩ := iInf_lt_iff.1 h1
  obtain ⟨A₂, h2⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right hST hε2.ne')
  obtain ⟨B₂, h2⟩ := iInf_lt_iff.1 h2
  obtain ⟨hB₂, h2⟩ := iInf_lt_iff.1 h2
  have hB12 : IsMod2Boundary (B₁ + B₂) ((R.1 - T.1) + (A₁ + A₂)) := by
    have hsum : ((R.1 - S.1) + A₁) + ((S.1 - T.1) + A₂) = (R.1 - T.1) + (A₁ + A₂) := by
      change ((R.1 + S.1) + A₁) + ((S.1 + T.1) + A₂) = (R.1 + T.1) + (A₁ + A₂)
      have hSS : S.1 + S.1 = 0 := RectChain.add_self S.1
      calc ((R.1 + S.1) + A₁) + ((S.1 + T.1) + A₂)
          = ((R.1 + T.1) + (S.1 + S.1)) + (A₁ + A₂) := by abel
        _ = (R.1 + T.1) + (A₁ + A₂) := by rw [hSS, RectChain.add_zero]
    rw [← hsum]
    exact hB₁.add hB₂
  refine le_trans (iInf_le _ (A₁ + A₂)) <| le_trans (iInf_le _ (B₁ + B₂)) <|
    le_trans (iInf_le _ hB12) ?_
  calc (A₁ + A₂).mass g hg + (B₁ + B₂).mass g hg
      ≤ (A₁.mass g hg + A₂.mass g hg) + (B₁.mass g hg + B₂.mass g hg) :=
        add_le_add (RectChain.mass_add_le g hg A₁ A₂) (RectChain.mass_add_le g hg B₁ B₂)
    _ = (A₁.mass g hg + B₁.mass g hg) + (A₂.mass g hg + B₂.mass g hg) := by ac_rfl
    _ ≤ (dRS + ε / 2) + (dST + ε / 2) := add_le_add h1.le h2.le
    _ = dRS + dST + (ε / 2 + ε / 2) := by ac_rfl
    _ = dRS + dST + ε := by rw [ENNReal.add_halves]

/-- `Mod2Cycle.flatDist g hg S T ≠ ⊤` for all `S, T : Mod2Cycle m M`. -/
theorem Mod2Cycle.flatDist_ne_top (g : SymTensor n M) (hg : g ∈ Met n M) (S T : Mod2Cycle m M) :
    Mod2Cycle.flatDist g hg S T ≠ ⊤ :=
  ne_top_of_le_ne_top ((S.1 - T.1).mass_ne_top g hg) (Mod2Cycle.flatDist_le_mass_sub g hg S T)

/-- Open flat balls in `Mod2Cycle m M` are open in the flat topology. -/
theorem isOpen_flatBall (g : SymTensor n M) (hg : g ∈ Met n M) (S₀ : Mod2Cycle m M) (r : ℝ≥0∞) :
    IsOpen {T : Mod2Cycle m M | Mod2Cycle.flatDist g hg S₀ T < r} := by
  intro S hS g' hg'
  -- Metric comparison `g ≤ c² g'` gives `flatDist g ≤ c^{m+1} flatDist g'`:
  obtain ⟨c, hc, hcomp⟩ := Continuity.exists_abs_le hg' g
  have hc1 : 1 ≤ max c 1 := le_max_right _ _
  have hc0 : 0 < max c 1 := lt_of_lt_of_le zero_lt_one hc1
  have hcomp' : ∀ (x : M) (v : TangentSpace (𝓡 n) x), g.1 x v v ≤ (max c 1) ^ 2 * g'.1 x v v := by
    intro x v
    have h1 := (abs_le.1 (hcomp x v)).2
    have hnn : 0 ≤ g'.1 x v v := Continuity.nonneg_of_mem hg' x v
    have hle : c ≤ (max c 1) ^ 2 := by
      calc c ≤ max c 1 := le_max_left _ _
        _ ≤ max c 1 * max c 1 := le_mul_of_one_le_right hc0.le hc1
        _ = (max c 1) ^ 2 := (sq _).symm
    exact h1.trans (mul_le_mul_of_nonneg_right hle hnn)
  have hflat_le : ∀ T : Mod2Cycle m M,
      Mod2Cycle.flatDist g hg S T ≤
        ENNReal.ofReal ((max c 1) ^ (m + 1)) * Mod2Cycle.flatDist g' hg' S T := by
    intro T
    unfold Mod2Cycle.flatDist
    have hne0 : ENNReal.ofReal ((max c 1) ^ (m + 1)) ≠ 0 := by simp
    rw [ENNReal.mul_iInf_of_ne hne0 ENNReal.ofReal_ne_top]
    refine iInf_mono fun A => ?_
    rw [ENNReal.mul_iInf_of_ne hne0 ENNReal.ofReal_ne_top]
    refine iInf_mono fun B => ?_
    rw [ENNReal.mul_iInf_of_ne hne0 ENNReal.ofReal_ne_top]
    refine iInf_mono fun _ => ?_
    rw [mul_add]
    have hcm : (max c 1) ^ m ≤ (max c 1) ^ (m + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hc0.le m) hc1
    refine add_le_add ?_ (rectChain_mass_le_mul hg' hg hc0.le hcomp' B)
    exact (rectChain_mass_le_mul hg' hg hc0.le hcomp' A).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hcm) le_rfl)
  -- Choose radius `r' > 0` with `ENNReal.ofReal ((max c 1)^(m+1)) * r' < r - flatDist g hg S₀ S`.
  have hrem_pos : 0 < r - Mod2Cycle.flatDist g hg S₀ S := tsub_pos_of_lt hS
  obtain ⟨ε, hε0, hε_lt⟩ := exists_between hrem_pos
  let C : ℝ≥0∞ := ENNReal.ofReal ((max c 1) ^ (m + 1))
  have hC0 : C ≠ 0 := by simp [C]
  have hCtop : C ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨ε / C, ENNReal.div_pos hε0.ne' hCtop, fun T hT => ?_⟩
  have hST : Mod2Cycle.flatDist g hg S T < ε := by
    calc Mod2Cycle.flatDist g hg S T
        ≤ C * Mod2Cycle.flatDist g' hg' S T := hflat_le T
      _ < C * (ε / C) := ENNReal.mul_lt_mul_right hC0 hCtop hT
      _ = ε := ENNReal.mul_div_cancel hC0 hCtop
  calc Mod2Cycle.flatDist g hg S₀ T
      ≤ Mod2Cycle.flatDist g hg S₀ S + Mod2Cycle.flatDist g hg S T :=
        Mod2Cycle.flatDist_triangle g hg S₀ S T
    _ ≤ Mod2Cycle.flatDist g hg S₀ S + ε := add_le_add_right hST.le _
    _ < Mod2Cycle.flatDist g hg S₀ S + (r - Mod2Cycle.flatDist g hg S₀ S) :=
        ENNReal.add_lt_add_left (Mod2Cycle.flatDist_ne_top g hg S₀ S) hε_lt
    _ = r := add_tsub_cancel_of_le hS.le

/-- If `T_j → T₀` in the flat topology, then `(Mod2Cycle.flatDist g hg (T j) T₀).toReal → 0`. -/
theorem tendsto_flatDist_of_tendsto_flat (g : SymTensor n M) (hg : g ∈ Met n M)
    {T : ℕ → Mod2Cycle m M} {T₀ : Mod2Cycle m M} (hlim : Tendsto T atTop (𝓝 T₀)) :
    Tendsto (fun j => (Mod2Cycle.flatDist g hg (T j) T₀).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hopen : IsOpen {S : Mod2Cycle m M | Mod2Cycle.flatDist g hg T₀ S < ENNReal.ofReal ε} :=
    isOpen_flatBall g hg T₀ (ENNReal.ofReal ε)
  have hmem0 : T₀ ∈ {S : Mod2Cycle m M | Mod2Cycle.flatDist g hg T₀ S < ENNReal.ofReal ε} := by
    have h0 : Mod2Cycle.flatDist g hg T₀ T₀ = 0 := by
      refine le_antisymm ((Mod2Cycle.flatDist_le_mass_sub g hg T₀ T₀).trans ?_) bot_le
      rw [RectChain.sub_eq_add, RectChain.add_self, RectChain.mass_zero]
    simpa [h0] using ENNReal.ofReal_pos.2 hε
  filter_upwards [hlim.eventually (hopen.mem_nhds hmem0)] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg, Mod2Cycle.flatDist_symm]
  exact (ENNReal.toReal_lt_of_lt_ofReal hj)

/-! ### Part 2: Continuous Pointwise Interpolation `(T1)` -/

/-- **Section 4.1 — Continuous pointwise interpolation `(T1)`:**
Proved from `DiscreteInterpolation`, `AlmgrenExtension`, `FlatHomotopyThreshold`, and
`PittsVarifoldConvergence`. -/
theorem continuous_interpolation_T1 (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1)
    (hM : ConnectedSpace M)
    (hDisc : DiscreteInterpolation n m M) (hAlm : AlmgrenExtension n m M)
    (hHom : FlatHomotopyThreshold n m M) (hPitts : PittsVarifoldConvergence n m M)
    {g : SymTensor n M} (hg : g ∈ Met n M) {N L : ℕ} (X : CubicalComplex N L)
    (Φ : X.carrier → Mod2Cycle m M) (hΦ : IsFContinuous g hg Φ)
    {η : ℝ} (hη : 0 < η) :
    ∃ Ψ : X.carrier → Mod2Cycle m M,
      IsMassContinuous g hg Ψ ∧
      IsFlatHomotopic Φ Ψ ∧
      (∀ x : X.carrier, ((Ψ x).mass g hg).toReal ≤ ((Φ x).mass g hg).toReal + η) ∧
      (∀ x : X.carrier, pittsDist ((Ψ x).varifold g hg) ((Φ x).varifold g hg) ≤ η) := by
  obtain ⟨C₀, ν₀, hC₀, hν₀, hExt⟩ := hAlm h2 h1 hmn hM g hg N
  obtain ⟨η₀, hη₀, hThr⟩ := hHom h2 h1 hmn hM g hg N
  -- Step 1: Uniform Pitts continuity on compact `X.carrier` via `PittsVarifoldConvergence`.
  have hUnif : ∀ ε > 0, ∃ δ₁ > 0, ∀ (x : X.carrier) (T : Mod2Cycle m M),
      (Mod2Cycle.flatDist g hg T (Φ x)).toReal ≤ δ₁ →
      (T.mass g hg).toReal ≤ ((Φ x).mass g hg).toReal + δ₁ →
      pittsDist (T.varifold g hg) ((Φ x).varifold g hg) ≤ ε := by
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hseq : ∀ j : ℕ, ∃ (x : X.carrier) (T : Mod2Cycle m M),
        (Mod2Cycle.flatDist g hg T (Φ x)).toReal ≤ 1 / ((j : ℝ) + 1) ∧
        (T.mass g hg).toReal ≤ ((Φ x).mass g hg).toReal + 1 / ((j : ℝ) + 1) ∧
        ε < pittsDist (T.varifold g hg) ((Φ x).varifold g hg) := fun j =>
      hnot (1 / ((j : ℝ) + 1)) (by positivity)
    choose x T hflat hmass hbad using hseq
    have : CompactSpace X.carrier := isCompact_iff_compactSpace.1 X.isCompact_carrier
    obtain ⟨x₀, _, φ, hφ, hx_lim⟩ := isCompact_univ.isSeqCompact (fun j => mem_univ (x j))
    have hΦ_flat : Tendsto (fun j => (Mod2Cycle.flatDist g hg (Φ (x (φ j))) (Φ x₀)).toReal) atTop (𝓝 0) :=
      tendsto_flatDist_of_tendsto_flat g hg ((hΦ.1.tendsto x₀).comp hx_lim)
    have hΦ_pitts : Tendsto (fun j => pittsDist ((Φ (x (φ j))).varifold g hg) ((Φ x₀).varifold g hg)) atTop (𝓝 0) :=
      (hΦ.2 x₀).comp hx_lim
    have h1_lim : Tendsto (fun j : ℕ => (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hT_flat : Tendsto (fun j => (Mod2Cycle.flatDist g hg (T (φ j)) (Φ x₀)).toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun j => ?_) (by simpa using h1_lim.add hΦ_flat)
      have htri := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨Mod2Cycle.flatDist_ne_top g hg _ _, Mod2Cycle.flatDist_ne_top g hg _ _⟩)
        (Mod2Cycle.flatDist_triangle g hg (T (φ j)) (Φ (x (φ j))) (Φ x₀))
      rw [ENNReal.toReal_add (Mod2Cycle.flatDist_ne_top g hg _ _) (Mod2Cycle.flatDist_ne_top g hg _ _)] at htri
      have hflat' : (Mod2Cycle.flatDist g hg (T (φ j)) (Φ (x (φ j)))).toReal ≤ ((φ j : ℝ) + 1)⁻¹ := by
        simpa [one_div] using hflat (φ j)
      exact htri.trans (add_le_add hflat' le_rfl)
    have hT_mass : ∀ ε' > 0, ∀ᶠ j in atTop,
        ((T (φ j)).mass g hg).toReal ≤ ((Φ x₀).mass g hg).toReal + ε' := by
      intro ε' hε'
      have h1 : ∀ᶠ j in atTop, 1 / ((φ j : ℝ) + 1) < ε' / 2 :=
        h1_lim.eventually (Iio_mem_nhds (half_pos hε'))
      have h2 : ∀ᶠ j in atTop, pittsDist ((Φ (x (φ j))).varifold g hg) ((Φ x₀).varifold g hg) < ε' / 2 :=
        hΦ_pitts.eventually (Iio_mem_nhds (half_pos hε'))
      filter_upwards [h1, h2] with j hj1 hj2
      have hmdiff := abs_mass_sub_le_pittsDist
        ((Φ (x (φ j))).1.varifold_univ_ne_top g hg) ((Φ x₀).1.varifold_univ_ne_top g hg)
      have hle_m : ((Φ (x (φ j))).mass g hg).toReal ≤ ((Φ x₀).mass g hg).toReal + ε' / 2 := by
        have h3 := (abs_le.1 hmdiff).2
        simp only [measureReal_def] at h3
        change ((Φ (x (φ j))).varifold g hg univ).toReal - ((Φ x₀).varifold g hg univ).toReal ≤
          pittsDist ((Φ (x (φ j))).varifold g hg) ((Φ x₀).varifold g hg) at h3
        change ((Φ (x (φ j))).varifold g hg univ).toReal ≤ ((Φ x₀).varifold g hg univ).toReal + ε' / 2
        linarith
      linarith [hmass (φ j)]
    have hT_pitts := hPitts h2 h1 hmn hM g hg (fun j => T (φ j)) (Φ x₀) hT_flat hT_mass
    have hboth : ∀ᶠ j in atTop,
        pittsDist ((T (φ j)).varifold g hg) ((Φ x₀).varifold g hg) < ε / 2 ∧
        pittsDist ((Φ (x (φ j))).varifold g hg) ((Φ x₀).varifold g hg) < ε / 2 :=
      (hT_pitts.eventually (Iio_mem_nhds (half_pos hε))).and
        (hΦ_pitts.eventually (Iio_mem_nhds (half_pos hε)))
    obtain ⟨j, hj1, hj2⟩ := hboth.exists
    have htri : pittsDist ((T (φ j)).varifold g hg) ((Φ (x (φ j))).varifold g hg) ≤
        pittsDist ((T (φ j)).varifold g hg) ((Φ x₀).varifold g hg) +
        pittsDist ((Φ x₀).varifold g hg) ((Φ (x (φ j))).varifold g hg) :=
      pittsDist_triangle
        ((T (φ j)).1.varifold_univ_ne_top g hg) ((Φ x₀).1.varifold_univ_ne_top g hg)
        ((Φ (x (φ j))).1.varifold_univ_ne_top g hg)
    rw [pittsDist_symm ((Φ x₀).varifold g hg)] at htri
    linarith [hbad (φ j)]
  obtain ⟨δ₁, hδ₁, hU⟩ := hUnif (η / 2) (half_pos hη)
  let δ := min (min ν₀ δ₁) (min (η / (2 * (C₀ + 2))) (η₀ / (2 * (C₀ + 2))))
  have hδ : 0 < δ := lt_min (lt_min hν₀ hδ₁) (lt_min (by positivity) (by positivity))
  have hδ_ν₀ : δ ≤ ν₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_η : (C₀ + 2) * δ ≤ η / 2 := by
    have h1 : δ ≤ η / (2 * (C₀ + 2)) := (min_le_right _ _).trans (min_le_left _ _)
    have hpos : 0 < C₀ + 2 := by positivity
    calc (C₀ + 2) * δ ≤ (C₀ + 2) * (η / (2 * (C₀ + 2))) := mul_le_mul_of_nonneg_left h1 hpos.le
      _ = η / 2 := by field_simp
  have hδ_η₀ : (C₀ + 2) * δ < η₀ := by
    have h1 : δ ≤ η₀ / (2 * (C₀ + 2)) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < C₀ + 2 := by positivity
    calc (C₀ + 2) * δ ≤ (C₀ + 2) * (η₀ / (2 * (C₀ + 2))) := mul_le_mul_of_nonneg_left h1 hpos.le
      _ = η₀ / 2 := by field_simp
      _ < η₀ := half_lt_self hη₀
  -- Step 2: Apply `DiscreteInterpolation` and `AlmgrenExtension`.
  obtain ⟨L', Y, φ, hY_car, hφ_adj, hφ_vert, hΦ_cell⟩ := hDisc h2 h1 hmn hM g hg N L X Φ hΦ δ hδ
  obtain ⟨Φ_hat, hΦ_hat_mc, hΦ_hat_v, hΦ_hat_cell⟩ := hExt L' Y φ δ hδ.le hδ_ν₀ hφ_adj
  -- Transport `Φ_hat` across `Y.carrier = X.carrier` via `Homeomorph.setCongr hY_car`.
  let eYX : X.carrier ≃ₜ Y.carrier := Homeomorph.setCongr hY_car.symm
  let Ψ : X.carrier → Mod2Cycle m M := fun x => Φ_hat (eYX x)
  have hΨ_mc : IsMassContinuous g hg Ψ := fun x₀ =>
    (hΦ_hat_mc (eYX x₀)).comp (eYX.continuous.tendsto x₀)
  -- Pointwise bounds on every `x : X.carrier` via a cell `α ∈ Y.cells` and a vertex `v` of `α`:
  have hpointwise : ∀ x : X.carrier,
      ((Ψ x).mass g hg).toReal ≤ ((Φ x).mass g hg).toReal + η ∧
      pittsDist ((Ψ x).varifold g hg) ((Φ x).varifold g hg) ≤ η ∧
      (Mod2Cycle.flatDist g hg (Φ x) (Ψ x)).toReal < η₀ := by
    intro x
    have hxY : x.1 ∈ Y.carrier := hY_car.symm ▸ x.2
    obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.1 hxY
    obtain ⟨v, hv_vert, hv_face, _⟩ := Y.exists_vertex_near hα hxα
    have hv_cell : CubicalComplex.vertexPoint L' v ∈ cubeCell α :=
      CubicalComplex.cubeCell_subset_of_isCubeFace Y.pos hv_face
        (CubicalComplex.vertexPoint_mem_cubeCell (Finset.mem_filter.1 hv_vert).2)
    have hv_Y : CubicalComplex.vertexPoint L' v ∈ Y.carrier := mem_iUnion₂.2 ⟨α, hα, hv_cell⟩
    have hv_X : CubicalComplex.vertexPoint L' v ∈ X.carrier := hY_car ▸ hv_Y
    let xv : X.carrier := ⟨CubicalComplex.vertexPoint L' v, hv_X⟩
    let yv : Y.carrier := ⟨CubicalComplex.vertexPoint L' v, hv_Y⟩
    have hΨ_v : Φ_hat yv = φ ⟨v, hv_vert⟩ := hΦ_hat_v ⟨v, hv_vert⟩ hv_Y
    have hosc := hΦ_hat_cell α hα (eYX x) yv hxα hv_cell
    have hv_bd := hφ_vert ⟨v, hv_vert⟩ hv_X
    have hcell_bd := hΦ_cell α hα x xv hxα hv_cell
    have hΨ_m : ((Ψ x).mass g hg).toReal ≤ ((φ ⟨v, hv_vert⟩).mass g hg).toReal + C₀ * δ := by
      have h1 := mod2Cycle_mass_le_add_diff (g := g) (hg := hg) (Ψ x) (Φ_hat yv)
      have hosc' : ((Ψ x - Φ_hat yv).mass g hg).toReal ≤ C₀ * δ := hosc
      rw [hΨ_v] at h1 hosc'
      linarith
    have hΦ_m : ((Φ xv).mass g hg).toReal ≤ ((Φ x).mass g hg).toReal + δ := by
      have h1 := abs_mass_sub_le_pittsDist
        ((Φ xv).1.varifold_univ_ne_top g hg) ((Φ x).1.varifold_univ_ne_top g hg)
      have h2 := (abs_le.1 h1).2
      rw [pittsDist_symm] at h2
      simp only [measureReal_def] at h2
      change ((Φ xv).varifold g hg univ).toReal - ((Φ x).varifold g hg univ).toReal ≤
        pittsDist ((Φ x).varifold g hg) ((Φ xv).varifold g hg) at h2
      change ((Φ xv).varifold g hg univ).toReal ≤ ((Φ x).varifold g hg univ).toReal + δ
      linarith [hcell_bd.2]
    have hmass_tot : ((Ψ x).mass g hg).toReal ≤ ((Φ x).mass g hg).toReal + η := by
      linarith [hv_bd.2, hδ_η]
    have hpitts_v : pittsDist ((φ ⟨v, hv_vert⟩).varifold g hg) ((Φ xv).varifold g hg) ≤ η / 2 :=
      hU xv (φ ⟨v, hv_vert⟩) (hv_bd.1.trans hδ_δ₁) (hv_bd.2.trans (by linarith))
    have hpitts_tot : pittsDist ((Ψ x).varifold g hg) ((Φ x).varifold g hg) ≤ η := by
      have h1 : pittsDist ((Ψ x).varifold g hg) ((Φ x).varifold g hg) ≤
          pittsDist ((Ψ x).varifold g hg) ((φ ⟨v, hv_vert⟩).varifold g hg) +
          pittsDist ((φ ⟨v, hv_vert⟩).varifold g hg) ((Φ x).varifold g hg) :=
        pittsDist_triangle
          ((Ψ x).1.varifold_univ_ne_top g hg) ((φ ⟨v, hv_vert⟩).1.varifold_univ_ne_top g hg)
          ((Φ x).1.varifold_univ_ne_top g hg)
      have h2 : pittsDist ((φ ⟨v, hv_vert⟩).varifold g hg) ((Φ x).varifold g hg) ≤
          pittsDist ((φ ⟨v, hv_vert⟩).varifold g hg) ((Φ xv).varifold g hg) +
          pittsDist ((Φ xv).varifold g hg) ((Φ x).varifold g hg) :=
        pittsDist_triangle
          ((φ ⟨v, hv_vert⟩).1.varifold_univ_ne_top g hg) ((Φ xv).1.varifold_univ_ne_top g hg)
          ((Φ x).1.varifold_univ_ne_top g hg)
      have h3 : pittsDist ((Ψ x).varifold g hg) ((φ ⟨v, hv_vert⟩).varifold g hg) ≤ C₀ * δ := by
        rw [← hΨ_v]
        exact (Mod2Cycle.pittsDist_varifold_le_mass_sub g hg (Ψ x) (Φ_hat yv)).trans hosc
      rw [pittsDist_symm ((Φ xv).varifold g hg)] at h2
      linarith [hcell_bd.2, hδ_η]
    have hflat_tot : (Mod2Cycle.flatDist g hg (Φ x) (Ψ x)).toReal < η₀ := by
      have htri1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨Mod2Cycle.flatDist_ne_top g hg _ _, Mod2Cycle.flatDist_ne_top g hg _ _⟩)
        (Mod2Cycle.flatDist_triangle g hg (Φ x) (Φ xv) (Ψ x))
      rw [ENNReal.toReal_add (Mod2Cycle.flatDist_ne_top g hg _ _) (Mod2Cycle.flatDist_ne_top g hg _ _)] at htri1
      have htri2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨Mod2Cycle.flatDist_ne_top g hg _ _, Mod2Cycle.flatDist_ne_top g hg _ _⟩)
        (Mod2Cycle.flatDist_triangle g hg (Φ xv) (φ ⟨v, hv_vert⟩) (Ψ x))
      rw [ENNReal.toReal_add (Mod2Cycle.flatDist_ne_top g hg _ _) (Mod2Cycle.flatDist_ne_top g hg _ _)] at htri2
      have hflat_osc : (Mod2Cycle.flatDist g hg (φ ⟨v, hv_vert⟩) (Ψ x)).toReal ≤ C₀ * δ := by
        rw [Mod2Cycle.flatDist_symm, ← hΨ_v]
        exact (ENNReal.toReal_mono ((Ψ x).1 - (Φ_hat yv).1 |>.mass_ne_top g hg)
          (Mod2Cycle.flatDist_le_mass_sub g hg (Ψ x) (Φ_hat yv))).trans hosc
      rw [Mod2Cycle.flatDist_symm g hg (Φ xv) (φ ⟨v, hv_vert⟩)] at htri2
      linarith [hcell_bd.1, hv_bd.1, hδ_η₀]
    exact ⟨hmass_tot, hpitts_tot, hflat_tot⟩
  have hhom : IsFlatHomotopic Φ Ψ :=
    hThr L X ⟨Φ, hΦ.1⟩ ⟨Ψ, hΨ_mc.continuous⟩ fun x => (hpointwise x).2.2
  exact ⟨Ψ, hΨ_mc, hhom, fun x => (hpointwise x).1, fun x => (hpointwise x).2.1⟩

/-! ### Part 3: Proof of Theorem 1.6 (Envelope Theorem) and Constant-Path Corollary -/

open scoped Classical in
set_option maxHeartbeats 600000 in
/-- Helper: `V^-` half of **Theorem 1.6 (Envelope Theorem)**. -/
private theorem exists_widthRealizer_le_deriv
    (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1) (hM : ConnectedSpace M)
    {lam : Cocycle (ZeroCycleComp m M) (n - m)} (hgen : IsWidthGenerator n m M lam)
    (hDom : SweepoutDomainRestriction n m M lam)
    (hDisc : DiscreteInterpolation n m M) (hAlm : AlmgrenExtension n m M)
    (hHom : FlatHomotopyThreshold n m M) (hPitts : PittsVarifoldConvergence n m M)
    (hTight : PittsTightening n m M)
    (hC : Lemma_2_1_C_Stmt (m := m) M) (hE : Lemma_2_1_E_Stmt (m := m) M)
    {p : ℕ} (hp : 1 ≤ p)
    {γ γ' : ℝ → SymTensor n M} {t₀ : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (ht₀I : t₀ ∈ I) (hI_met : ∀ t ∈ I, γ t ∈ Met n M)
    (hγ : HasPathDeriv γ γ') (h0 : γ t₀ ∈ Met n M) {b : ℝ}
    (hderiv : HasDerivAt (fun t => if h : γ t ∈ Met n M then (mWidth m lam (γ t) h p).toReal else 0) b t₀) :
    ∃ Vminus : Measure (Plane n M),
      Vminus ∈ widthRealizerSet m lam p (γ t₀) h0 ∧
      massDerivative (γ t₀) (γ' t₀) Vminus ≤ b := by
  let g := γ t₀
  let k := γ' t₀
  let ω₀_enn := mWidth m lam g h0 p
  have hω₀_pos_enn : 0 < ω₀_enn :=
    lt_of_lt_of_le (hgen.2 g h0).1 (mWidth_one_le g h0 hp)
  have hω₀_ne_top : ω₀_enn ≠ ⊤ := (hgen.2 g h0).2 p hp
  let ω₀ : ℝ := ω₀_enn.toReal
  have hω₀_pos : 0 < ω₀ := ENNReal.toReal_pos hω₀_pos_enn.ne' hω₀_ne_top
  -- Suppose for contradiction that every `V ∈ widthRealizerSet m lam p g h0` has `massDerivative g k V > b`.
  by_contra hnone
  push Not at hnone
  -- Step 1: Compactness (`Lemma 2.1 (C)`) gives `ε > 0` and `δ ∈ (0, ω₀)` such that every
  -- `V ∈ admissibleVarifolds m p g` with `|V.real univ - ω₀| ≤ δ` has `massDerivative g k V ≥ b + 4 ε`.
  have hgap : ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ δ < ω₀ ∧
      ∀ V ∈ admissibleVarifolds m p g, V univ ≠ ⊤ → |V.real univ - ω₀| ≤ δ →
        b + 4 * ε ≤ massDerivative g k V := by
    by_contra hno
    push Not at hno
    have hseq : ∀ j : ℕ, ∃ V ∈ admissibleVarifolds m p g, V univ ≠ ⊤ ∧
        |V.real univ - ω₀| ≤ ω₀ / (2 * ((j : ℝ) + 1)) ∧
        massDerivative g k V < b + 4 * (1 / ((j : ℝ) + 1)) := fun j => by
      have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      have hδ : (0 : ℝ) < ω₀ / (2 * ((j : ℝ) + 1)) := by positivity
      have hδ_lt : ω₀ / (2 * ((j : ℝ) + 1)) < ω₀ := by
        have h2 : (1 : ℝ) < 2 * ((j : ℝ) + 1) := by linarith
        exact div_lt_self hω₀_pos h2
      exact hno (1 / ((j : ℝ) + 1)) (ω₀ / (2 * ((j : ℝ) + 1))) hε hδ hδ_lt
    choose V hV_adm hV_fin hV_mass hV_D using hseq
    obtain ⟨φ, W, hφ, hW_adm, hW_lim, hW_mass⟩ := hC h2 h1 hmn hM p hp
      (fun _ => g) g (fun _ => h0) h0 tendsto_const_nhds
      V (ω₀ / 2) (3 * ω₀ / 2) (half_pos hω₀_pos) (by linarith) fun j => by
        have h1 := abs_le.1 (hV_mass j)
        have h2 : ω₀ / (2 * ((j : ℝ) + 1)) ≤ ω₀ / 2 :=
          div_le_div_of_nonneg_left hω₀_pos.le (by norm_num) (by linarith)
        exact ⟨hV_adm j, hV_fin j, by linarith, by linarith⟩
    have hV_mass_lim : Tendsto (fun j => (V (φ j)).real univ) atTop (𝓝 ω₀) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      have hlim0 : Tendsto (fun j : ℕ => ω₀ / (2 * ((φ j : ℝ) + 1))) atTop (𝓝 0) := by
        have h1 : (fun j : ℕ => ω₀ / (2 * ((φ j : ℝ) + 1))) =
            fun j => (ω₀ / 2) * (1 / ((φ j : ℝ) + 1)) := funext fun j => by field_simp
        rw [h1, ← mul_zero (ω₀ / 2)]
        exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul (ω₀ / 2)
      filter_upwards [hlim0.eventually (Iio_mem_nhds hη)] with j hj
      rw [Real.dist_eq]
      exact (hV_mass (φ j)).trans_lt hj
    have hW_real : W.real univ = ω₀ := tendsto_nhds_unique hW_mass hV_mass_lim
    have hW_fin : W univ ≠ ⊤ := (admissibleVarifolds_subset_IV hW_adm).2.1.1
    have hW_univ : W univ = ω₀_enn := by
      rwa [measureReal_def, ENNReal.toReal_eq_toReal_iff' hW_fin hω₀_ne_top] at hW_real
    have hD_lim : Tendsto (fun j => massDerivative g k (V (φ j))) atTop (𝓝 (massDerivative g k W)) :=
      hW_lim.tendsto_massDerivative (fun j => hV_fin (φ j)) hW_fin
        (fun _ => h0) h0 tendsto_const_nhds tendsto_const_nhds
    have hD_le : massDerivative g k W ≤ b := by
      have h1 : Tendsto (fun j : ℕ => b + 4 * (1 / ((φ j : ℝ) + 1))) atTop (𝓝 b) := by
        have h0' : Tendsto (fun j : ℕ => (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
        simpa using tendsto_const_nhds.add (h0'.const_mul 4)
      exact le_of_tendsto_of_tendsto' hD_lim h1 fun j => (hV_D (φ j)).le
    linarith [hnone W ⟨hW_adm, hW_univ⟩]
  obtain ⟨ε, δ, hε, hδ, hδω, hgap⟩ := hgap
  -- Step 2: Compact set `K` of stationary `m`-varifolds with `|‖V‖ - ω₀| ≤ δ` and `D_k(V) ≤ b + 3ε`.
  let K : Set (Measure (Plane n M)) :=
    {V | IsMVarifold m V ∧ IsStationary g V ∧ |V.real univ - ω₀| ≤ δ ∧
      massDerivative g k V ≤ b + 3 * ε}
  have hK_m : ∀ V ∈ K, IsMVarifold m V := fun _ h => h.1
  have hK_compact : ∀ V : ℕ → Measure (Plane n M), (∀ j, V j ∈ K) →
      ∃ (φ : ℕ → ℕ) (W : Measure (Plane n M)), StrictMono φ ∧ W ∈ K ∧
        Tendsto (fun j => pittsDist (V (φ j)) W) atTop (𝓝 0) := by
    intro V hV
    have hV_fin : ∀ j, (V j) univ ≠ ⊤ := fun j => (hV j).1.1
    have hV_bd : ∀ j, (V j).real univ ≤ ω₀ + δ := fun j => by linarith [(abs_le.1 (hV j).2.2.1).2]
    obtain ⟨φ, W, hφ, hW_fin, _, hW_lim⟩ := varifold_seqCompact_of_mass_le hV_fin hV_bd
    have hW_m : IsMVarifold m W := isMVarifold_of_varifoldTendsto hW_lim hW_fin fun j => (hV (φ j)).1
    have hW_stat : IsStationary g W :=
      isStationary_of_varifoldTendsto h0 hW_lim hW_fin fun j => (hV (φ j)).2.1
    have hW_mass_lim : Tendsto (fun j => (V (φ j)).real univ) atTop (𝓝 (W.real univ)) := by
      have h1 := hW_lim (BoundedContinuousFunction.const (Plane n M) (1 : ℝ))
      simpa [measureReal_def] using h1
    have hW_abs : |W.real univ - ω₀| ≤ δ := by
      have h1 : Tendsto (fun j => |(V (φ j)).real univ - ω₀|) atTop (𝓝 |W.real univ - ω₀|) :=
        (hW_mass_lim.sub tendsto_const_nhds).abs
      exact le_of_tendsto h1 (Eventually.of_forall fun j => (hV (φ j)).2.2.1)
    have hW_D : massDerivative g k W ≤ b + 3 * ε := by
      have h1 := hW_lim.tendsto_massDerivative (k := fun _ => k) (k₀ := k) (fun j => hV_fin (φ j)) hW_fin
        (fun _ => h0) h0 tendsto_const_nhds tendsto_const_nhds
      exact le_of_tendsto h1 (Eventually.of_forall fun j => (hV (φ j)).2.2.2)
    have hW_pitts := tendsto_pittsDist_of_varifoldTendsto (fun j => hV_fin (φ j)) hW_fin hW_lim
    exact ⟨φ, W, hφ, ⟨hW_m, hW_stat, hW_abs, hW_D⟩, hW_pitts⟩
  have hK_not_am : ∀ V ∈ K, ∃ A : Fin (admissibleCount n m p) → Set M,
      IsAdmissibleFamily g m p A ∧ ∀ i, ¬ IsAlmostMinimizingIn m g h0 (A i) V := by
    intro V hV
    by_contra hall
    push Not at hall
    have hV_ne0 : V ≠ 0 := by
      intro h0V
      have hreal : V.real univ = 0 := by simp [h0V]
      have h1 := (abs_le.1 hV.2.2.1).1
      linarith
    have hV_adm : V ∈ admissibleVarifolds m p g :=
      hE h2 h1 hmn hM p hp g h0 V hV_ne0 hV.1 hV.2.1 hall
    have hge := hgap V hV_adm hV.1.1 hV.2.2.1
    linarith [hV.2.2.2]
  -- Apply `Proposition 4.2` to `K`!
  obtain ⟨r, κ, hr, hκ, hDef⟩ :=
    proposition_4_2 hAlm hHom h2 h1 hmn hM p hp g h0 K hK_m hK_compact hK_not_am
  -- Step 3: Uniform Eq. (3) and `C_D` bound on `|planeTrace g k P / 2|`.
  obtain ⟨δ_fv, hδ_fv, C_fv, hC_fv, hmet_fv, hEq3⟩ := first_variation_eq_3 (m := m) hγ h0
  have htr_cont : Continuous (fun P : Plane n M => planeTrace g k P / 2) :=
    (continuous_planeTrace h0 (fun P => isUnit_iff_ne_zero.2
      (det_gram_pos h0 P.pt ((Module.finBasis ℝ P.dir).linearIndependent.map'
        P.dir.subtype P.dir.ker_subtype)).ne') k).div_const 2
  obtain ⟨C_D, hC_D⟩ := isCompact_univ.exists_bound_of_continuousOn htr_cont.continuousOn
  have hD_le : ∀ V : Measure (Plane n M), V univ ≠ ⊤ →
      |massDerivative g k V| ≤ max C_D 0 * V.real univ := fun V hV_fin => by
    have : IsFiniteMeasure V := ⟨hV_fin.lt_top⟩
    rw [massDerivative, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun P =>
      (hC_D P (mem_univ P)).trans (le_max_left _ _))
  -- Step 4: Sweepout factory for small `t > 0`, and Tightening `(T4)` for `A = ω₀ + 1`.
  obtain ⟨h, hhat, hh_m, hh_stat, hh_cont, hh_var, hh_hom⟩ :=
    hTight h2 h1 hmn hM g h0 (ω₀ + 1) (by linarith)
  -- Local `t`-bounds from `hI_open`, `hderiv`, and `hEq3`:
  obtain ⟨t_I, ht_I, hball_I⟩ := Metric.isOpen_iff.1 hI_open t₀ ht₀I
  have hω_err : ∀ η > 0, ∃ t_e > 0, ∀ t : ℝ, 0 < t → t < t_e →
      ∃ hmt : γ (t₀ + t) ∈ Met n M,
        |(mWidth m lam (γ (t₀ + t)) hmt p).toReal - ω₀ - b * t| ≤ η * t := by
    intro η hη
    have h1 := (hasDerivAt_iff_isLittleO.1 hderiv).bound (c := η) hη
    rw [Metric.eventually_nhds_iff] at h1
    obtain ⟨t_e, ht_e, hte⟩ := h1
    refine ⟨min t_e t_I, lt_min ht_e ht_I, fun t ht0 ht1 => ?_⟩
    have hmemI : t₀ + t ∈ I := hball_I (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]
      exact ht1.trans_le (min_le_right _ _))
    have hmt : γ (t₀ + t) ∈ Met n M := hI_met (t₀ + t) hmemI
    refine ⟨hmt, ?_⟩
    have h2 := hte (y := t₀ + t) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]
      exact ht1.trans_le (min_le_left _ _))
    simp only [dite_eq_left hmt, dite_eq_left h0, add_sub_cancel_left, smul_eq_mul,
      Real.norm_eq_abs, abs_of_pos ht0] at h2
    simpa [ω₀, ω₀_enn, mul_comm] using h2
  -- Key uniform margin estimate `(margin)` for any cycle `T` with `M_{γ(t₀+t)}(T) ≤ ω(t₀+t) + t²`:
  let C₁ : ℝ := |b| + 2 + max C_D 0 * (ω₀ + 1) + C_fv * (ω₀ + 1)
  have hC₁_pos : 0 < C₁ := by positivity
  have hmargin : ∃ t_m > 0, ∀ (t : ℝ), 0 < t → t < t_m →
      ∃ hmt : γ (t₀ + t) ∈ Met n M,
        ∀ T : Mod2Cycle m M,
          (T.mass (γ (t₀ + t)) hmt).toReal ≤ (mWidth m lam (γ (t₀ + t)) hmt p).toReal + t ^ 2 →
          (T.mass g h0).toReal ≤ ω₀ + 1 ∧
          (T.mass g h0).toReal ≤ ω₀ + C₁ * t ∧
          (T.mass g h0).toReal ≤ ω₀ + t * (b - massDerivative g k (T.varifold g h0)) + (ε / 2) * t := by
    obtain ⟨t_e, ht_e, hωe⟩ := hω_err (min (ε / 4) (1 / 4)) (lt_min (by positivity) (by norm_num))
    let A_lin : ℝ := max C_D 0 + C_fv + 1
    have hAlin : 0 < A_lin := by positivity
    let B_lin : ℝ := |b| + 2
    have hBlin : 0 < B_lin := by positivity
    let t_m := min (min (min t_e δ_fv) 1)
      (min (min (1 / (4 * A_lin * (ω₀ + 1))) (1 / (4 * B_lin)))
        (min (ε / (4 * (C_fv * (ω₀ + 1) + 1))) (1 / (2 * C₁))))
    have ht_m : 0 < t_m :=
      lt_min (lt_min (lt_min ht_e hδ_fv) one_pos)
        (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
    refine ⟨t_m, ht_m, fun t ht0 ht1 => ?_⟩
    have ht_te : t < t_e := lt_of_lt_of_le ht1 (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have ht_fv : |t₀ + t - t₀| ≤ δ_fv := by
      rw [add_sub_cancel_left, abs_of_pos ht0]
      exact ht1.le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have ht_le1 : t ≤ 1 := ht1.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have ht_A : t * A_lin * (ω₀ + 1) ≤ 1 / 4 := by
      have h1 : t ≤ 1 / (4 * A_lin * (ω₀ + 1)) :=
        ht1.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
      have hpos : 0 < A_lin * (ω₀ + 1) := by positivity
      calc t * A_lin * (ω₀ + 1) = t * (A_lin * (ω₀ + 1)) := by ring
        _ ≤ (1 / (4 * A_lin * (ω₀ + 1))) * (A_lin * (ω₀ + 1)) := mul_le_mul_of_nonneg_right h1 hpos.le
        _ = 1 / 4 := by field_simp
    have ht_A1 : t * (max C_D 0 + C_fv) ≤ 1 / 4 := by
      have h1 : 1 ≤ ω₀ + 1 := by linarith
      have h2 : max C_D 0 + C_fv ≤ A_lin * (ω₀ + 1) := by
        calc max C_D 0 + C_fv ≤ A_lin := by simp [A_lin]
          _ = A_lin * 1 := (mul_one _).symm
          _ ≤ A_lin * (ω₀ + 1) := mul_le_mul_of_nonneg_left h1 hAlin.le
      calc t * (max C_D 0 + C_fv) ≤ t * (A_lin * (ω₀ + 1)) := mul_le_mul_of_nonneg_left h2 ht0.le
        _ = t * A_lin * (ω₀ + 1) := by ring
        _ ≤ 1 / 4 := ht_A
    have ht_B : B_lin * t ≤ 1 / 4 := by
      have h1 : t ≤ 1 / (4 * B_lin) :=
        ht1.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
      calc B_lin * t ≤ B_lin * (1 / (4 * B_lin)) := mul_le_mul_of_nonneg_left h1 hBlin.le
        _ = 1 / 4 := by field_simp
    have ht_eps : (C_fv * (ω₀ + 1) + 1) * t ≤ ε / 4 := by
      have h1 : t ≤ ε / (4 * (C_fv * (ω₀ + 1) + 1)) :=
        ht1.le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
      have hpos : 0 < C_fv * (ω₀ + 1) + 1 := by positivity
      calc (C_fv * (ω₀ + 1) + 1) * t ≤ (C_fv * (ω₀ + 1) + 1) * (ε / (4 * (C_fv * (ω₀ + 1) + 1))) :=
            mul_le_mul_of_nonneg_left h1 hpos.le
        _ = ε / 4 := by field_simp
    obtain ⟨hmt, hω_bd⟩ := hωe t ht0 ht_te
    refine ⟨hmt, fun T hT => ?_⟩
    have hfv := hEq3 (t₀ + t) ht_fv T
    rw [add_sub_cancel_left] at hfv
    have hfv_lo := (abs_le.1 hfv).1
    have hω_hi := (abs_le.1 hω_bd).2
    have hM0_nn : 0 ≤ (T.mass g h0).toReal := ENNReal.toReal_nonneg
    have hD_bd := hD_le (T.varifold g h0) (T.1.varifold_univ_ne_top g h0)
    have hVreal_eq : (T.varifold g h0).real univ = (T.mass g h0).toReal := rfl
    rw [hVreal_eq] at hD_bd
    have hD_lo : -(max C_D 0 * (T.mass g h0).toReal) ≤ massDerivative g k (T.varifold g h0) :=
      (abs_le.1 hD_bd).1
    have hsq_le : t ^ 2 ≤ t := by nlinarith
    have hbt : b * t ≤ |b| * t := mul_le_mul_of_nonneg_right (le_abs_self b) ht0.le
    have hω_upper : (mWidth m lam (γ (t₀ + t)) hmt p).toReal + t ^ 2 ≤ ω₀ + B_lin * t := by
      have h1 : min (ε / 4) (1 / 4) * t ≤ (1 / 4) * t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht0.le
      simp only [B_lin]
      nlinarith
    -- From `hfv_lo`, `(1 - t * (max C_D 0 + C_fv)) * M_g(T) ≤ M_{γ(t₀+t)}(T) ≤ ω₀ + 1/4`:
    have hM0_le : (T.mass g h0).toReal ≤ ω₀ + 1 := by
      have h1 : (T.mass g h0).toReal * (1 - t * (max C_D 0 + C_fv)) ≤
          (T.mass (γ (t₀ + t)) hmt).toReal := by
        have htD : -(t * max C_D 0 * (T.mass g h0).toReal) ≤ t * massDerivative g k (T.varifold g h0) := by
          have := mul_le_mul_of_nonneg_left hD_lo ht0.le; linarith only [this]
        have htsq : C_fv * t ^ 2 * (T.mass g h0).toReal ≤ t * C_fv * (T.mass g h0).toReal := by
          have h2 : C_fv * t ^ 2 ≤ t * C_fv := by nlinarith only [hC_fv, hsq_le]
          exact mul_le_mul_of_nonneg_right h2 hM0_nn
        linarith only [hfv_lo, htD, htsq]
      have h2 : (T.mass g h0).toReal * (1 - t * (max C_D 0 + C_fv)) ≤ ω₀ + 1 / 4 := by
        linarith only [h1, hT, hω_upper, ht_B]
      have hcoeff_pos : 0 < 1 - t * (max C_D 0 + C_fv) := by linarith only [ht_A1]
      have h4 : (ω₀ + 1) * (1 - t * (max C_D 0 + C_fv)) ≥ ω₀ + 3 / 4 := by
        have h5 : t * (max C_D 0 + C_fv) * (ω₀ + 1) ≤ 1 / 4 := by
          have h6 : max C_D 0 + C_fv ≤ A_lin := by simp [A_lin]
          have h7 : t * (max C_D 0 + C_fv) * (ω₀ + 1) ≤ t * A_lin * (ω₀ + 1) := by
            have := mul_le_mul_of_nonneg_left h6 ht0.le
            exact mul_le_mul_of_nonneg_right this (by linarith only [hω₀_pos])
          exact h7.trans ht_A
        linarith only [h5]
      nlinarith only [h2, h4, hcoeff_pos]
    have hM0_C1 : (T.mass g h0).toReal ≤ ω₀ + C₁ * t := by
      have h1 : t * (-massDerivative g k (T.varifold g h0)) ≤ t * (max C_D 0 * (ω₀ + 1)) := by
        have h2 : -massDerivative g k (T.varifold g h0) ≤ max C_D 0 * (ω₀ + 1) := by
          have h3 : max C_D 0 * (T.mass g h0).toReal ≤ max C_D 0 * (ω₀ + 1) :=
            mul_le_mul_of_nonneg_left hM0_le (le_max_right _ _)
          linarith only [hD_lo, h3]
        exact mul_le_mul_of_nonneg_left h2 ht0.le
      have h2 : C_fv * t ^ 2 * (T.mass g h0).toReal ≤ C_fv * (ω₀ + 1) * t := by
        have h3 : t ^ 2 * (T.mass g h0).toReal ≤ t * (ω₀ + 1) := by nlinarith only [hsq_le, hM0_le, hM0_nn, ht0]
        have := mul_le_mul_of_nonneg_left h3 hC_fv; linarith only [this]
      simp only [C₁, B_lin] at hω_upper ⊢
      linarith only [hT, hω_upper, hfv_lo, h1, h2]
    have hM0_margin : (T.mass g h0).toReal ≤
        ω₀ + t * (b - massDerivative g k (T.varifold g h0)) + (ε / 2) * t := by
      have h1 : min (ε / 4) (1 / 4) * t ≤ (ε / 4) * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht0.le
      have h2 : C_fv * t ^ 2 * (T.mass g h0).toReal + t ^ 2 ≤ (C_fv * (ω₀ + 1) + 1) * t ^ 2 := by
        have h3 : C_fv * t ^ 2 * (T.mass g h0).toReal ≤ C_fv * t ^ 2 * (ω₀ + 1) :=
          mul_le_mul_of_nonneg_left hM0_le (by positivity)
        linarith only [h3]
      have h3 : (C_fv * (ω₀ + 1) + 1) * t ^ 2 ≤ (ε / 4) * t := by
        have := mul_le_mul_of_nonneg_right ht_eps ht0.le; linarith only [this]
      linarith only [hT, hω_hi, hfv_lo, h1, h2, h3]
    exact ⟨hM0_le, hM0_C1, hM0_margin⟩
  obtain ⟨t_m, ht_m, hmarg⟩ := hmargin
  -- Step 5: **The Claim:** there exist `δ' > 0` and `t₁ ∈ (0, t_m)` such that for every `0 < t < t₁`
  -- and any cycle `T` with `M_g(T) ≤ ω₀ + C₁ t`, `M_g(T) ≤ ω₀ + 1`, `M_g(hhat T) ≥ ω₀ - δ'`,
  -- and `D_k(T) ≤ b + 2 ε`, we have `∃ W ∈ K, pittsDist |hhat T|_g W ≤ r / 2`!
  have hClaim : ∃ δ' > 0, ∃ t₁ > 0, t₁ ≤ t_m ∧
      ∀ (t : ℝ), 0 < t → t < t₁ →
      ∀ T : Mod2Cycle m M,
        (T.mass g h0).toReal ≤ ω₀ + 1 →
        (T.mass g h0).toReal ≤ ω₀ + C₁ * t →
        ω₀ - δ' ≤ ((hhat T).mass g h0).toReal →
        massDerivative g k (T.varifold g h0) ≤ b + 2 * ε →
        ∃ W ∈ K, pittsDist ((hhat T).varifold g h0) W ≤ r / 2 := by
    by_contra hno
    push Not at hno
    have hseq : ∀ j : ℕ, ∃ (t : ℝ) (T : Mod2Cycle m M),
        0 < t ∧ t < min t_m (1 / ((j : ℝ) + 1)) ∧
        (T.mass g h0).toReal ≤ ω₀ + 1 ∧
        (T.mass g h0).toReal ≤ ω₀ + C₁ * t ∧
        ω₀ - 1 / ((j : ℝ) + 1) ≤ ((hhat T).mass g h0).toReal ∧
        massDerivative g k (T.varifold g h0) ≤ b + 2 * ε ∧
        ∀ W ∈ K, r / 2 < pittsDist ((hhat T).varifold g h0) W := fun j => by
      obtain ⟨t, ht0, ht1, T, h1, h2, h3, h4, h5⟩ := hno (1 / ((j : ℝ) + 1)) (by positivity)
        (min t_m (1 / ((j : ℝ) + 1))) (lt_min ht_m (by positivity)) (min_le_left _ _)
      exact ⟨t, T, ht0, ht1, h1, h2, h3, h4, h5⟩
    choose t_j T_j ht_pos ht_lt hTm1 hTmC hT'm hTD hTfar using hseq
    have hV_fin : ∀ j, (T_j j).varifold g h0 univ ≠ ⊤ := fun j => (T_j j).1.varifold_univ_ne_top g h0
    have hV_bd : ∀ j, ((T_j j).varifold g h0).real univ ≤ ω₀ + 1 := fun j => hTm1 j
    obtain ⟨φ, V, hφ, hV_univ_fin, _, hV_lim⟩ := varifold_seqCompact_of_mass_le hV_fin hV_bd
    have hV_m : IsMVarifold m V :=
      isMVarifold_of_varifoldTendsto hV_lim hV_univ_fin fun j => mod2Cycle_isMVarifold g h0 (T_j (φ j))
    have ht_lim : Tendsto (fun j => t_j (φ j)) atTop (𝓝 0) :=
      squeeze_zero (fun j => (ht_pos (φ j)).le)
        (fun j => (ht_lt (φ j)).le.trans (min_le_right _ _))
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    have hV_mass_lim : Tendsto (fun j => ((T_j (φ j)).varifold g h0).real univ) atTop (𝓝 (V.real univ)) := by
      have h1 := hV_lim (BoundedContinuousFunction.const (Plane n M) (1 : ℝ))
      simpa [measureReal_def] using h1
    have hV_le : V.real univ ≤ ω₀ := by
      have h1 : Tendsto (fun j => ω₀ + C₁ * t_j (φ j)) atTop (𝓝 ω₀) := by
        simpa using tendsto_const_nhds.add (ht_lim.const_mul C₁)
      exact le_of_tendsto_of_tendsto' hV_mass_lim h1 fun j => hTmC (φ j)
    have hV_leA : V.real univ ≤ ω₀ + 1 := by linarith
    have hV_pitts : Tendsto (fun j => pittsDist ((T_j (φ j)).varifold g h0) V) atTop (𝓝 0) :=
      tendsto_pittsDist_of_varifoldTendsto (fun j => hV_fin (φ j)) hV_univ_fin hV_lim
    -- By continuity of `h` at `V`, `pittsDist |hhat (T_j (φ j))| (h V) → 0`!
    have hh_lim : Tendsto (fun j => pittsDist ((hhat (T_j (φ j))).varifold g h0) (h V)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δh, hδh, hcont⟩ := hh_cont V hV_m hV_leA η hη
      filter_upwards [hV_pitts.eventually (Iio_mem_nhds hδh)] with j hj
      have hnn : 0 ≤ pittsDist ((hhat (T_j (φ j))).varifold g h0) (h V) :=
        pittsDist_nonneg ((hhat (T_j (φ j))).1.varifold_univ_ne_top g h0) (hh_m V hV_m hV_leA).1.1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      rw [hh_var (T_j (φ j)) (hTm1 (φ j))]
      exact hcont ((T_j (φ j)).varifold g h0) (mod2Cycle_isMVarifold g h0 (T_j (φ j))) (hTm1 (φ j)) hj
    have hhV_ge : ω₀ ≤ (h V).real univ := by
      have h1 : Tendsto (fun j => ((hhat (T_j (φ j))).mass g h0).toReal) atTop (𝓝 ((h V).real univ)) := by
        rw [Metric.tendsto_nhds]
        intro η hη
        filter_upwards [hh_lim.eventually (Iio_mem_nhds hη)] with j hj
        rw [Real.dist_eq]
        have hmd := abs_mass_sub_le_pittsDist
          ((hhat (T_j (φ j))).1.varifold_univ_ne_top g h0) (hh_m V hV_m hV_leA).1.1
        exact hmd.trans_lt hj
      have h2 : Tendsto (fun j : ℕ => ω₀ - 1 / ((φ j : ℝ) + 1)) atTop (𝓝 ω₀) := by
        have h0' : Tendsto (fun j : ℕ => (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
        simpa using tendsto_const_nhds.sub h0'
      exact le_of_tendsto_of_tendsto' h2 h1 fun j => hT'm (φ j)
    have hhV_le : (h V).real univ ≤ V.real univ := (hh_m V hV_m hV_leA).2
    have hV_stat : IsStationary g V := by
      by_contra hns
      have hlt := (hh_stat V hV_m hV_leA).2 hns
      linarith
    have hhV_eq : h V = V := (hh_stat V hV_m hV_leA).1 hV_stat
    have hV_mass_eq : V.real univ = ω₀ := by linarith
    have hV_D : massDerivative g k V ≤ b + 2 * ε := by
      have h1 := hV_lim.tendsto_massDerivative (k := fun _ => k) (k₀ := k) (fun j => hV_fin (φ j)) hV_univ_fin
        (fun _ => h0) h0 tendsto_const_nhds tendsto_const_nhds
      exact le_of_tendsto h1 (Eventually.of_forall fun j => hTD (φ j))
    have hV_mem_K : V ∈ K := ⟨hV_m, hV_stat, by simp [hV_mass_eq, hδ.le], by linarith⟩
    rw [hhV_eq] at hh_lim
    obtain ⟨j, hj⟩ := (hh_lim.eventually (Iio_mem_nhds (half_pos hr))).exists
    linarith [hTfar (φ j) V hV_mem_K]
  obtain ⟨δ', hδ', t₁, ht₁, ht₁_le, hCl⟩ := hClaim
  -- Step 6: Fix `t > 0` small enough, apply `(D)`, `(T4)`, `(T1)`, and `Proposition 4.2` to get a
  -- mass-continuous `p`-sweepout `Ψ` with `sup_X M_g(Ψ) < ω₀`, contradicting `mWidth`!
  let t := min (min (t₁ / 2) (δ' / (2 * ε))) (κ / (8 * C₁))
  have ht0 : 0 < t := lt_min (lt_min (half_pos ht₁) (by positivity)) (by positivity)
  have ht_lt_t₁ : t < t₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self ht₁)
  have ht_lt_tm : t < t_m := ht_lt_t₁.trans_le ht₁_le
  have hεt_lt : ε * t < δ' := by
    have h1 : t ≤ δ' / (2 * ε) := (min_le_left _ _).trans (min_le_right _ _)
    calc ε * t ≤ ε * (δ' / (2 * ε)) := mul_le_mul_of_nonneg_left h1 hε.le
      _ = δ' / 2 := by field_simp
      _ < δ' := half_lt_self hδ'
  have hC1t_lt : C₁ * t < κ / 4 := by
    have h1 : t ≤ κ / (8 * C₁) := min_le_right _ _
    calc C₁ * t ≤ C₁ * (κ / (8 * C₁)) := mul_le_mul_of_nonneg_left h1 hC₁_pos.le
      _ = κ / 8 := by field_simp
      _ < κ / 4 := by linarith
  obtain ⟨hmt, hT_marg⟩ := hmarg t ht0 ht_lt_tm
  -- Apply `SweepoutDomainRestriction` `(D)` at metric `γ (t₀ + t)` with tolerance `t ^ 2`:
  obtain ⟨L, X, Φ, _, hsw_t, hΦ_mc_t, hΦ_bd_t⟩ :=
    hDom h2 h1 hmn hM hgen (γ (t₀ + t)) hmt p hp (t ^ 2) (sq_pos_of_pos ht0)
  have hωt_fin : mWidth m lam (γ (t₀ + t)) hmt p ≠ ⊤ := (hgen.2 (γ (t₀ + t)) hmt).2 p hp
  have hΦ_marg : ∀ x : X.carrier,
      ((Φ x).1.mass g h0).toReal ≤ ω₀ + 1 ∧
      ((Φ x).1.mass g h0).toReal ≤ ω₀ + C₁ * t ∧
      ((Φ x).1.mass g h0).toReal ≤ ω₀ + t * (b - massDerivative g k ((Φ x).1.varifold g h0)) + (ε / 2) * t := by
    intro x
    refine hT_marg (Φ x).1 ?_
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hωt_fin, ENNReal.ofReal_ne_top⟩) (hΦ_bd_t x)
    rwa [ENNReal.toReal_add hωt_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (sq_nonneg t)] at h1
  -- Mass-continuity of `Φ` in `g` (from mass-continuity in `γ(t₀+t)` via metric comparability):
  have hΦ_mc_g : IsMassContinuous g h0 (fun x : X.carrier => (Φ x).1) := by
    obtain ⟨c, hc, hcomp⟩ := Continuity.exists_abs_le hmt g
    have hc1 : 1 ≤ max c 1 := le_max_right _ _
    have hc0 : 0 < max c 1 := lt_of_lt_of_le zero_lt_one hc1
    have hcomp' : ∀ (y : M) (v : TangentSpace (𝓡 n) y), g.1 y v v ≤ (max c 1) ^ 2 * (γ (t₀ + t)).1 y v v := by
      intro y v
      have h1 := (abs_le.1 (hcomp y v)).2
      have hle : c ≤ (max c 1) ^ 2 := by
        calc c ≤ max c 1 := le_max_left _ _
          _ ≤ max c 1 * max c 1 := le_mul_of_one_le_right hc0.le hc1
          _ = (max c 1) ^ 2 := (sq _).symm
      exact h1.trans (mul_le_mul_of_nonneg_right hle (Continuity.nonneg_of_mem hmt y v))
    intro x₀
    have hmul : Tendsto (fun x : X.carrier => ENNReal.ofReal ((max c 1) ^ m) *
        ((Φ x).1.1 - (Φ x₀).1.1).mass (γ (t₀ + t)) hmt) (𝓝 x₀) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hΦ_mc_t x₀) (a := ENNReal.ofReal ((max c 1) ^ m))
        (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ => bot_le)
      fun x => rectChain_mass_le_mul hmt h0 hc0.le hcomp' _
  -- Apply `PittsTightening` `(T4)`: `Φ' = hhat ∘ Φ`.
  obtain ⟨hΦ'_F, hΦ'_hom⟩ := hh_hom (admissibleDim n m p) L X (fun x => (Φ x).1)
    hΦ_mc_g.isFContinuous (fun x => (hΦ_marg x).1)
  let Φ' : X.carrier → Mod2Cycle m M := fun x => hhat (Φ x).1
  have hΦ'_mass_le : ∀ x : X.carrier, ((Φ' x).mass g h0).toReal ≤ ((Φ x).1.mass g h0).toReal := fun x => by
    have h1 := hh_var (Φ x).1 (hΦ_marg x).1
    have h2 := (hh_m ((Φ x).1.varifold g h0) (mod2Cycle_isMVarifold g h0 (Φ x).1) (hΦ_marg x).1).2
    change ((Φ' x).varifold g h0).real univ ≤ ((Φ x).1.varifold g h0).real univ
    rwa [h1]
  -- Choose `ϱ > 0` small enough and apply `(T1)` (`continuous_interpolation_T1`) then `Proposition 4.2`:
  let ϱ := min (min (ε * t / 4) (κ / 4)) (r / 2)
  have hϱ : 0 < ϱ := lt_min (lt_min (by positivity) (by positivity)) (half_pos hr)
  obtain ⟨Φ'', hΦ''_mc, hΦ''_hom, hΦ''_m, hΦ''_pitts⟩ :=
    continuous_interpolation_T1 h2 h1 hmn hM hDisc hAlm hHom hPitts h0 X Φ' hΦ'_F hϱ
  obtain ⟨Ψ, hΨ_mc, hΨ_hom, hΨ_all, hΨ_K⟩ := hDef ϱ hϱ L X Φ'' hΦ''_mc
  -- Every `x : X.carrier` satisfies `M_g(Ψ x) ≤ ω₀ - min (ε * t / 2) (κ / 2)`!
  let margin := min (ε * t / 2) (κ / 2)
  have hmargin_pos : 0 < margin := lt_min (by positivity) (half_pos hκ)
  have hΨ_strict : ∀ x : X.carrier, ((Ψ x).mass g h0).toReal ≤ ω₀ - margin := by
    intro x
    have hϱ_εt : ϱ ≤ ε * t / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hϱ_κ : ϱ ≤ κ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hϱ_r : ϱ ≤ r / 2 := min_le_right _ _
    by_cases hcase1 : ((Φ' x).mass g h0).toReal < ω₀ - δ'
    · -- Case (i): `M_g(Φ' x) < ω₀ - δ'`
      have h1 : ((Ψ x).mass g h0).toReal ≤ ((Φ' x).mass g h0).toReal + 2 * ϱ := by
        linarith [hΨ_all x, hΦ''_m x]
      have h2 : margin ≤ ε * t / 2 := min_le_left _ _
      linarith
    · push Not at hcase1
      by_cases hcase2 : b + 2 * ε < massDerivative g k ((Φ x).1.varifold g h0)
      · -- Case (ii): `D_k(Φ x) > b + 2ε`
        have h1 : ((Φ x).1.mass g h0).toReal ≤ ω₀ - (3 / 2) * ε * t := by
          have h2 := (hΦ_marg x).2.2
          have h3 : t * (b - massDerivative g k ((Φ x).1.varifold g h0)) ≤ t * (-2 * ε) :=
            mul_le_mul_of_nonneg_left (by linarith) ht0.le
          linarith
        have h4 : ((Ψ x).mass g h0).toReal ≤ ((Φ' x).mass g h0).toReal + 2 * ϱ := by
          linarith [hΨ_all x, hΦ''_m x]
        have h5 : margin ≤ ε * t / 2 := min_le_left _ _
        linarith [hΦ'_mass_le x]
      · -- Case (iii): `M_g(Φ' x) ≥ ω₀ - δ'` and `D_k(Φ x) ≤ b + 2ε` -> close to `K`!
        push Not at hcase2
        obtain ⟨W, hWK, hWp⟩ := hCl t ht0 ht_lt_t₁ (Φ x).1 (hΦ_marg x).1 (hΦ_marg x).2.1 hcase1 hcase2
        have hnear : ∃ W' ∈ K, pittsDist ((Φ'' x).varifold g h0) W' ≤ r := by
          refine ⟨W, hWK, ?_⟩
          have htri : pittsDist ((Φ'' x).varifold g h0) W ≤
              pittsDist ((Φ'' x).varifold g h0) ((Φ' x).varifold g h0) +
              pittsDist ((Φ' x).varifold g h0) W :=
            pittsDist_triangle
              ((Φ'' x).1.varifold_univ_ne_top g h0) ((Φ' x).1.varifold_univ_ne_top g h0) hWK.1.1
          linarith [hΦ''_pitts x]
        have h1 := hΨ_K x hnear
        have h2 : ((Φ'' x).mass g h0).toReal ≤ ω₀ + C₁ * t + ϱ := by
          linarith [hΦ''_m x, hΦ'_mass_le x, (hΦ_marg x).2.1]
        have h3 : margin ≤ κ / 2 := min_le_right _ _
        linarith
  -- Transfer `IsMSweepout` from `Φ` (at `γ(t₀+t)`) to `Φ` (at `g`) and then to `Ψ` via `HomotopyInvariance`!
  have hhom_tot : IsFlatHomotopic (fun x : X.carrier => (Φ x).1) Ψ :=
    hΦ'_hom.trans (hΦ''_hom.trans hΨ_hom)
  have hsw_g : IsMSweepout m p lam g h0 X Φ := by
    obtain ⟨hbd, hnmc⟩ := hΦ_mc_g.bounded_and_noMassConcentration h1
    exact ⟨hsw_t.1, hbd, hnmc⟩
  obtain ⟨Ψ', hΨ'_eq, hΨ'_sw⟩ :=
    isMSweepout_of_flatHomotopic_massContinuous h1 hmn hsw_g hΨ_mc hhom_tot
  -- Compute `ω₀_enn ≤ ⨆ x, (Ψ' x).1.mass g h0 ≤ ENNReal.ofReal (ω₀ - margin) < ω₀_enn` — contradiction!
  have hle_sup : ω₀_enn ≤ ⨆ x : X.carrier, (Ψ' x).1.mass g h0 :=
    iInf_le_of_le (admissibleDim n m p) <| iInf_le_of_le L <| iInf_le_of_le X <|
      iInf_le_of_le Ψ' <| iInf_le _ hΨ'_sw
  have hsup_le : (⨆ x : X.carrier, (Ψ' x).1.mass g h0) ≤ ENNReal.ofReal (max (ω₀ - margin) 0) := by
    refine iSup_le fun x => ?_
    rw [hΨ'_eq x]
    change (Ψ x).1.mass g h0 ≤ ENNReal.ofReal (max (ω₀ - margin) 0)
    rw [← ENNReal.ofReal_toReal ((Ψ x).1.mass_ne_top g h0)]
    exact ENNReal.ofReal_le_ofReal ((hΨ_strict x).trans (le_max_left _ _))
  have hlt_ω₀ : ENNReal.ofReal (max (ω₀ - margin) 0) < ω₀_enn := by
    rw [← ENNReal.ofReal_toReal hω₀_ne_top]
    exact ENNReal.ofReal_lt_ofReal_iff hω₀_pos |>.2 (max_lt (by linarith) hω₀_pos)
  exact not_lt_of_ge (hle_sup.trans hsup_le) hlt_ω₀

open scoped Classical in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Theorem 1.6 (Envelope Theorem):**
Proved from `SweepoutDomainRestriction`, `DiscreteInterpolation`, `AlmgrenExtension`,
`FlatHomotopyThreshold`, `PittsVarifoldConvergence`, `PittsTightening`, `Lemma 2.1 (C)`, and
`Lemma 2.1 (E)`. -/
theorem theorem_1_6 (lam : Cocycle (ZeroCycleComp m M) (n - m))
    (hDom : SweepoutDomainRestriction n m M lam)
    (hDisc : DiscreteInterpolation n m M) (hAlm : AlmgrenExtension n m M)
    (hHom : FlatHomotopyThreshold n m M) (hPitts : PittsVarifoldConvergence n m M)
    (hTight : PittsTightening n m M)
    (hC : Lemma_2_1_C_Stmt (m := m) M) (hE : Lemma_2_1_E_Stmt (m := m) M) :
    Theorem_1_6_Stmt M lam := by
  intro h2 h1 hmn hM hgen p hp γ γ' t₀ I hI_open ht₀I hI_met hγ h0 b hderiv
  -- `Vminus` directly from `exists_widthRealizer_le_deriv`:
  obtain ⟨Vminus, hVm_mem, hVm_le⟩ :=
    exists_widthRealizer_le_deriv h2 h1 hmn hM hgen hDom hDisc hAlm hHom hPitts hTight hC hE hp
      hI_open ht₀I hI_met hγ h0 hderiv
  -- `Vplus` by applying `exists_widthRealizer_le_deriv` to the reversed path `s ↦ γ (2 t₀ - s)`!
  let γ_rev : ℝ → SymTensor n M := fun s => γ (2 * t₀ - s)
  let γ'_rev : ℝ → SymTensor n M := fun s => -(γ' (2 * t₀ - s))
  let I_rev : Set ℝ := (fun s => 2 * t₀ - s) ⁻¹' I
  have hI_rev_open : IsOpen I_rev := hI_open.preimage (continuous_const.sub continuous_id)
  have ht₀_rev : t₀ ∈ I_rev := by change 2 * t₀ - t₀ ∈ I; simpa [two_mul] using ht₀I
  have hI_rev_met : ∀ s ∈ I_rev, γ_rev s ∈ Met n M := fun s hs => hI_met (2 * t₀ - s) hs
  have hrev_md : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × M => (2 * t₀ - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hγ_rev : HasPathDeriv γ_rev γ'_rev := by
    refine ⟨?_, ?_, fun t x v w => ?_⟩
    · exact hγ.smooth.comp hrev_md
    · -- Negating a smooth path of symmetric 2-tensors preserves `IsSmoothPath`:
      have hcomp : IsSmoothPath (fun s => γ' (2 * t₀ - s)) := hγ.smooth_deriv.comp hrev_md
      rw [isSmoothPath_iff] at hcomp ⊢
      intro p
      refine (contDiffOn_const (c := (-1 : ℝ)).smul (hcomp p)).congr fun z _ => ?_
      change SymTensor.coord (-(γ' (2 * t₀ - z.1))) p z.2 =
        (-1 : ℝ) • SymTensor.coord (γ' (2 * t₀ - z.1)) p z.2
      rw [show -(γ' (2 * t₀ - z.1)) = (-1 : ℝ) • γ' (2 * t₀ - z.1) from by rw [neg_one_smul],
        isRep_symTensor.smul]
    · have h1 := (hγ.hasDerivAt (2 * t₀ - t) x v w).comp t ((hasDerivAt_const t (2 * t₀)).sub (hasDerivAt_id t))
      have hfun : (fun s => (γ_rev s).1 x v w) = (fun s => (γ s).1 x v w) ∘ fun s => 2 * t₀ - s := rfl
      have hval : (γ'_rev t).1 x v w = (γ' (2 * t₀ - t)).1 x v w * (0 - 1) := by
        change -(γ' (2 * t₀ - t)).1 x v w = (γ' (2 * t₀ - t)).1 x v w * (0 - 1); ring
      rw [hfun, hval]; exact h1
  have h0_rev : γ_rev t₀ ∈ Met n M := by
    have hEq : γ_rev t₀ = γ t₀ := by simp [γ_rev, two_mul]
    rwa [hEq]
  have hderiv_rev : HasDerivAt
      (fun s => if h : γ_rev s ∈ Met n M then (mWidth m lam (γ_rev s) h p).toReal else 0) (-b) t₀ := by
    have hval : 2 * t₀ - t₀ = t₀ := by ring
    have hderiv' : HasDerivAt
        (fun t => if h : γ t ∈ Met n M then (mWidth m lam (γ t) h p).toReal else 0) b (2 * t₀ - t₀) := by
      rwa [hval]
    have h1 := hderiv'.comp t₀ ((hasDerivAt_const t₀ (2 * t₀)).sub (hasDerivAt_id t₀))
    have hfun : (fun s => if h : γ_rev s ∈ Met n M then (mWidth m lam (γ_rev s) h p).toReal else 0) =
        (fun t => if h : γ t ∈ Met n M then (mWidth m lam (γ t) h p).toReal else 0) ∘ fun s => 2 * t₀ - s := rfl
    have hb : -b = b * (0 - 1) := by ring
    rw [hfun, hb]; exact h1
  obtain ⟨Vplus, hVp_mem, hVp_le⟩ :=
    exists_widthRealizer_le_deriv h2 h1 hmn hM hgen hDom hDisc hAlm hHom hPitts hTight hC hE hp
      hI_rev_open ht₀_rev hI_rev_met hγ_rev h0_rev hderiv_rev
  have hγ_t₀ : γ_rev t₀ = γ t₀ := by simp [γ_rev, two_mul]
  have hγ'_t₀ : γ'_rev t₀ = -(γ' t₀) := by simp [γ'_rev, two_mul]
  have hVp_mem' : Vplus ∈ widthRealizerSet m lam p (γ t₀) h0 := by
    rcases hVp_mem with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rwa [hγ_t₀] at h1
    · simpa [hγ_t₀] using h2
  have hD_neg : massDerivative (γ t₀) (-(γ' t₀)) Vplus = -massDerivative (γ t₀) (γ' t₀) Vplus := by
    unfold massDerivative
    have hpt : ∀ P : Plane n M, planeTrace (γ t₀) (-(γ' t₀)) P / 2 =
        -(planeTrace (γ t₀) (γ' t₀) P / 2) := fun P => by
      unfold planeTrace
      have hgram_neg : (gram (-(γ' t₀)) P.pt fun i =>
          (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)) =
          -(gram (γ' t₀) P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)) := by
        ext i j; rfl
      rw [hgram_neg, Matrix.mul_neg, Matrix.trace_neg, neg_div]
    simp_rw [hpt, integral_neg]
  rw [hγ_t₀, hγ'_t₀, hD_neg] at hVp_le
  exact ⟨Vminus, Vplus, hVm_mem, hVp_mem', hVm_le, by linarith⟩

open scoped Classical in
set_option synthInstance.maxHeartbeats 200000 in
/-- **Theorem 1.6 Constant-Path Corollary:**
For every closed connected smooth `n`-manifold `M` (`n ≥ 2`), `1 ≤ m ≤ n - 1`, width generator
`lam`, `p ≥ 1`, and `g ∈ Met(M)`, the width-realizer set `\mathcal S_p^m(g)` is nonempty. -/
theorem theorem_1_6_constPath (lam : Cocycle (ZeroCycleComp m M) (n - m))
    (hEnv : Theorem_1_6_Stmt M lam) :
    Theorem_1_6_ConstPath_Stmt M lam := by
  intro h2 h1 hmn hM hgen p hp g hg
  have hγ : HasPathDeriv (fun _ : ℝ => g) (fun _ : ℝ => 0) :=
    ⟨by simpa using isSmoothPath_line g 0, by simpa using isSmoothPath_line (0 : SymTensor n M) 0,
      fun t x v w => by simpa using hasDerivAt_const t (g.1 x v w)⟩
  have hderiv : HasDerivAt (fun _ : ℝ => if h : g ∈ Met n M then
      (mWidth m lam g h p).toReal else 0) 0 (0 : ℝ) := hasDerivAt_const 0 _
  obtain ⟨Vminus, _, hVm, _, _, _⟩ :=
    hEnv h2 h1 hmn hM hgen p hp (fun _ => g) (fun _ => 0) 0 univ isOpen_univ (mem_univ 0)
      (fun _ _ => hg) hγ hg 0 hderiv
  exact ⟨Vminus, hVm⟩

end MinimalEquidistribution
