/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Geometry.AreaVarifold
public import DistinctAreas.Geometry.PlaneIntegral

/-!
# The varifold of an immersed curve is integral

An immersed curve on the unit interval is injective on short intervals, so its varifold is a
countable sum of varifolds of embedded pieces. Finite sums of integral varifolds are integral.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- The varifold zero is integral. -/
theorem isIntegralVarifold_zero (m : ℕ) (g : SymTensor n M) :
    IsIntegralVarifold m g (0 : Measure (Plane n M)) := by
  refine ⟨by simp, fun _ _ => Classical.arbitrary M, fun _ => ∅, fun j => ⟨isCompact_empty,
    injOn_empty _, univ, isOpen_univ, empty_subset _, contMDiffOn_const, fun y hy => hy.elim⟩, ?_⟩
  simp [pieceVarifold]

/-- The sum of two integral varifolds is integral. -/
theorem IsIntegralVarifold.add {m : ℕ} {g : SymTensor n M} {V₁ V₂ : Measure (Plane n M)}
    (h₁ : IsIntegralVarifold m g V₁) (h₂ : IsIntegralVarifold m g V₂) :
    IsIntegralVarifold m g (V₁ + V₂) := by
  obtain ⟨hf₁, F₁, K₁, hK₁, hV₁⟩ := h₁
  obtain ⟨hf₂, F₂, K₂, hK₂, hV₂⟩ := h₂
  let φ : ℕ ≃ ℕ ⊕ ℕ := Equiv.natSumNatEquivNat.symm
  refine ⟨?_, fun j => Sum.elim F₁ F₂ (φ j), fun j => Sum.elim K₁ K₂ (φ j), fun j => ?_, ?_⟩
  · rw [Measure.add_apply]
    exact ENNReal.add_ne_top.2 ⟨hf₁, hf₂⟩
  · beta_reduce
    rcases φ j with i | i
    · exact hK₁ i
    · exact hK₂ i
  · ext s hs
    rw [Measure.sum_apply _ hs, Measure.add_apply]
    rw [φ.tsum_eq fun x : ℕ ⊕ ℕ => pieceVarifold g (Sum.elim F₁ F₂ x) (Sum.elim K₁ K₂ x) s,
      Summable.tsum_sum ENNReal.summable ENNReal.summable]
    conv_lhs => rw [hV₁, hV₂]
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    rfl

/-- A finite sum of integral varifolds is integral. -/
theorem isIntegralVarifold_sum {m r : ℕ} {g : SymTensor n M} {V : Fin r → Measure (Plane n M)}
    (h : ∀ e, IsIntegralVarifold m g (V e)) : IsIntegralVarifold m g (∑ e, V e) := by
  classical
  refine Finset.sum_induction V (IsIntegralVarifold m g) (fun _ _ => IsIntegralVarifold.add)
    (isIntegralVarifold_zero m g) fun e _ => h e

/-- The varifold of a map on a union of sets that are almost disjoint is the sum of the varifolds
of the map on these sets. -/
theorem pieceVarifold_iUnion (g : SymTensor n M) {m : ℕ} {F : Eu m → M} {K : ℕ → Set (Eu m)}
    (hF : ∀ y ∈ ⋃ j, K j, ContMDiffAt (𝓡 m) (𝓡 n) 1 F y)
    (hi : ∀ y ∈ ⋃ j, K j, Function.Injective (mfderiv (𝓡 m) (𝓡 n) F y))
    (hK : ∀ j, MeasurableSet (K j)) (hd : Pairwise (Function.onFun (AEDisjoint volume) K)) :
    pieceVarifold g F (⋃ j, K j) = Measure.sum fun j => pieceVarifold g F (K j) := by
  have h1 : AEMeasurable (fun y => (⟨F y, (mfderiv (𝓡 m) (𝓡 n) F y).range⟩ : Plane n M))
      ((volume.restrict (⋃ j, K j)).withDensity fun y => ENNReal.ofReal (areaDensity g F y)) :=
    ((continuousOn_tangentPlane hF hi).aemeasurable (MeasurableSet.iUnion hK)).mono_ac
      (withDensity_absolutelyContinuous _ _)
  unfold pieceVarifold
  rw [Measure.restrict_iUnion_ae hd fun j => (hK j).nullMeasurableSet, withDensity_sum] at h1 ⊢
  exact Measure.map_sum h1

section Curve

variable {γ : ℝ → M}

/-- The point of the Euclidean line with a given coordinate. -/
noncomputable def linePoint (t : ℝ) : Eu 1 := WithLp.toLp 2 fun _ => t

theorem continuous_linePoint : Continuous linePoint :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)

theorem linePoint_apply (t : ℝ) : linePoint t 0 = t := rfl

theorem linePoint_coord (y : Eu 1) : linePoint (y 0) = y := by
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  rfl

/-- A smooth curve as a smooth map of the Euclidean line. -/
theorem contMDiff_curve_line (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) :
    ContMDiff (𝓡 1) (𝓡 n) ∞ fun y : Eu 1 => γ (y 0) :=
  hγ.comp (contMDiff_iff_contDiff.2 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)

set_option backward.isDefEq.respectTransparency false in
/-- A curve with a velocity that is not zero is an immersion of the Euclidean line. -/
theorem injective_mfderiv_curve_line (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ) (y : Eu 1)
    (hi : mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0) (1 : ℝ) ≠ 0) :
    Function.Injective (mfderiv (𝓡 1) (𝓡 n) (fun y : Eu 1 => γ (y 0)) y) := by
  have h0 : HasMFDerivAt (𝓡 1) 𝓘(ℝ) (fun y : Eu 1 => y 0) y
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.hasMFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡 n) γ (y 0) (mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0)) :=
    ((hγ (y 0)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (h1.comp y h0).mfderiv
  have h3 : ∀ v : Eu 1, (mfderiv (𝓡 1) (𝓡 n) (fun y : Eu 1 => γ (y 0)) y v : Eu n) =
      mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0) (v 0) := fun v =>
    congrArg (fun A : Eu 1 →L[ℝ] Eu n => A v) h2
  refine (injective_iff_map_eq_zero _).2 fun (v : Eu 1) hv => ?_
  have h4 : mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0) (v 0) = 0 := (h3 v).symm.trans hv
  have h5 : (v 0) • mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0) (1 : ℝ) = 0 := by
    refine Eq.trans ?_ h4
    refine ((mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0)).map_smul (v 0) (1 : ℝ)).symm.trans ?_
    exact congrArg (mfderiv 𝓘(ℝ) (𝓡 n) γ (y 0)) (mul_one (M := ℝ) (v 0))
  have h6 : v 0 = 0 := (smul_eq_zero.1 h5).resolve_right hi
  refine PiLp.ext (x := v) (y := (0 : Eu 1)) fun i => ?_
  rw [Subsingleton.elim i 0]
  exact h6

/-- A monotone sequence in the unit interval from `0` to `1` divides the unit interval. -/
theorem exists_mem_Icc_of_monotone {t : ℕ → unitInterval} (h0 : t 0 = 0)
    (h1 : ∃ N, ∀ k ≥ N, t k = 1) (s : unitInterval) : ∃ k, s ∈ Icc (t k) (t (k + 1)) := by
  classical
  obtain ⟨N, hN⟩ := h1
  have h2 : ∃ k, s ≤ t k := ⟨N, by rw [hN N le_rfl]; exact unitInterval.le_one'⟩
  rcases hk : Nat.find h2 with _ | k
  · have h3 := Nat.find_spec h2
    rw [hk] at h3
    refine ⟨0, ?_, h3.trans ?_⟩
    · rw [h0]
      exact unitInterval.nonneg'
    · rw [h0]
      exact unitInterval.nonneg'
  · have h3 := Nat.find_spec h2
    rw [hk] at h3
    exact ⟨k, (not_le.1 (Nat.find_min h2 (by omega))).le, h3⟩

/-- **The varifold of an immersed curve is integral:** the curve is smooth and has a nonzero
velocity at all times in the unit interval. -/
theorem isIntegralVarifold_curveVarifold (g : SymTensor n M) (hγ : ContMDiff 𝓘(ℝ) (𝓡 n) ∞ γ)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ) ≠ 0) :
    IsIntegralVarifold 1 g (curveVarifold g γ) := by
  let F : Eu 1 → M := fun y => γ (y 0)
  have hF : ContMDiff (𝓡 1) (𝓡 n) ∞ F := contMDiff_curve_line hγ
  have hF1 : ContMDiff (𝓡 1) (𝓡 n) 1 F := hF.of_le (by simp)
  have hFi : ∀ y : Eu 1, y 0 ∈ Icc (0 : ℝ) 1 → Function.Injective (mfderiv (𝓡 1) (𝓡 n) F y) :=
    fun y hy => injective_mfderiv_curve_line hγ y (hi _ hy)
  have hloc : ∀ τ : unitInterval, ∃ O : Set (Eu 1), IsOpen O ∧ linePoint τ ∈ O ∧ InjOn F O := by
    intro τ
    obtain ⟨U, hU, hUi⟩ := exists_injOn_of_injective_mfderiv (hF (linePoint τ))
      (hFi (linePoint τ) τ.2)
    obtain ⟨O, hOU, hO, hτ⟩ := mem_nhds_iff.1 hU
    exact ⟨O, hO, hτ, hUi.mono hOU⟩
  choose O hO hτO hOi using hloc
  have hc : Continuous fun σ : unitInterval => linePoint σ :=
    continuous_linePoint.comp continuous_subtype_val
  obtain ⟨t, ht0, htm, htN, htc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun τ : unitInterval => (fun σ : unitInterval => linePoint σ) ⁻¹' O τ)
    (fun τ => (hO τ).preimage hc) fun σ _ => mem_iUnion.2 ⟨σ, hτO σ⟩
  let K : ℕ → Set (Eu 1) := fun k => {y | y 0 ∈ Icc (t k : ℝ) (t (k + 1))}
  have hKI : ∀ k, ∀ y ∈ K k, y 0 ∈ Icc (0 : ℝ) 1 := fun k y hy =>
    ⟨(t k).2.1.trans hy.1, hy.2.trans (t (k + 1)).2.2⟩
  have hKc : ∀ k, IsCompact (K k) := by
    intro k
    have h1 : K k = linePoint '' Icc (t k : ℝ) (t (k + 1)) := by
      ext y
      constructor
      · exact fun hy => ⟨y 0, hy, linePoint_coord y⟩
      · rintro ⟨s, hs, rfl⟩
        exact hs
    rw [h1]
    exact isCompact_Icc.image continuous_linePoint
  have hKu : ⋃ k, K k = {y : Eu 1 | y 0 ∈ Icc (0 : ℝ) 1} := by
    ext y
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact hKI k y hk
    · intro hy
      obtain ⟨k, hk⟩ := exists_mem_Icc_of_monotone ht0 htN ⟨y 0, hy⟩
      exact mem_iUnion.2 ⟨k, hk.1, hk.2⟩
  have hKi : ∀ k, InjOn F (K k) := by
    intro k
    obtain ⟨τ, hτ⟩ := htc k
    refine (hOi τ).mono fun y hy => ?_
    have h1 : linePoint (y 0) ∈ O τ :=
      hτ (show (⟨y 0, hKI k y hy⟩ : unitInterval) ∈ Icc (t k) (t (k + 1)) from ⟨hy.1, hy.2⟩)
    rwa [linePoint_coord] at h1
  have hsing : ∀ i j, i < j → volume (K i ∩ K j) = 0 := by
    intro i j hij
    refine measure_mono_null (t := {linePoint (t (i + 1))}) (fun y hy => ?_) (measure_singleton _)
    have h1 : (t (i + 1) : ℝ) ≤ t j := htm (Nat.succ_le_of_lt hij)
    have h2 : y 0 = t (i + 1) := le_antisymm hy.1.2 (h1.trans hy.2.1)
    rw [mem_singleton_iff, ← h2, linePoint_coord]
  have hd : Pairwise (Function.onFun (AEDisjoint volume) K) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hsing i j h
    · change volume (K i ∩ K j) = 0
      rw [inter_comm]
      exact hsing j i h
  refine ⟨(curveVarifold_univ hγ hi).1, fun _ => F, K, fun k => ⟨hKc k, hKi k, univ, isOpen_univ,
    subset_univ _, hF1.contMDiffOn, fun y hy => hFi y (hKI k y hy)⟩, ?_⟩
  rw [curveVarifold, ← hKu]
  refine pieceVarifold_iUnion g (fun y _ => hF1 y) (fun y hy => hFi y ?_)
    (fun k => (hKc k).measurableSet) hd
  rw [hKu] at hy
  exact hy

end Curve

end DistinctAreas
