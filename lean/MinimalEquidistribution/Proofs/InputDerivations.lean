/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
Version 1
-/
module

public import MinimalEquidistribution.Proofs.AlmostMinIntegrality

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Classical
open MeasureTheory Set Filter Bundle

namespace MinimalEquidistribution

open DistinctAreas

/-!
# Inputs used in the main statements

The vertex estimate is expressed through upper bounds on a cell. The no-atom
conclusion and the high-dimensional punctured-ball argument are derived below.
-/

/-- Discrete approximation using the local supremum estimate of Marques–Neves,
Theorem 13.1(i), and Zhang–Zhu, Appendix A. The cell controlling the mass may
be coarser than the subdivision supporting the discrete map. -/
def CellInterpolation (n m : ℕ) (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (N L : ℕ) (X : CubicalComplex N L)
    (Φ : X.carrier → Mod2Cycle m M),
    IsFContinuous g hg Φ → ∀ δ : ℝ, 0 < δ →
      ∃ (L' : ℕ) (Y : CubicalComplex N L') (φ : Y.vertices → Mod2Cycle m M),
        Y.carrier = X.carrier ∧
        (∀ v w : Y.vertices, Y.AreNeighbours v.1 w.1 →
          (((φ v).1 - (φ w).1).mass g hg).toReal ≤ δ) ∧
        (∀ (v : Y.vertices) (hv : CubicalComplex.vertexPoint L' v.1 ∈ X.carrier),
          (Mod2Cycle.flatDist g hg (φ v) (Φ ⟨CubicalComplex.vertexPoint L' v.1, hv⟩)).toReal ≤ δ ∧
          ∃ (L₀ : ℕ) (α : Fin N → Fin (2 * L₀ + 1)), 1 ≤ L₀ ∧
            CubicalComplex.vertexPoint L' v.1 ∈ cubeCell α ∧
            (∀ x y : X.carrier, x.1 ∈ cubeCell α → y.1 ∈ cubeCell α →
              pittsDist ((Φ x).varifold g hg) ((Φ y).varifold g hg) ≤ δ) ∧
            ∀ B : ℝ, (∀ x : X.carrier, x.1 ∈ cubeCell α → ((Φ x).mass g hg).toReal ≤ B) →
              ((φ v).mass g hg).toReal ≤ B + δ) ∧
        (∀ α ∈ Y.cells, ∀ (x y : X.carrier), x.1 ∈ cubeCell α → y.1 ∈ cubeCell α →
          (Mod2Cycle.flatDist g hg (Φ x) (Φ y)).toReal ≤ δ ∧
          pittsDist ((Φ x).varifold g hg) ((Φ y).varifold g hg) ≤ δ)

/-- Simon, Lectures on GMT §17. Monotonicity and the integral lower mass estimate. -/
def StationaryBallEstimates (n m : ℕ) (M : ClosedManifold n) : Prop :=
  2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M), g ∈ Met n M →
    ∃ Λ ρ₀ c : ℝ, 0 ≤ Λ ∧ 0 < ρ₀ ∧ 0 < c ∧
      ∀ (U : Set M), IsOpen U →
      ∀ (W : Measure (Plane n M)), IsMVarifold m W → IsStationaryIn g U W →
        (∀ x ∈ U, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → r₂ < ρ₀ → geodesicBall g x r₂ ⊆ U →
          Real.exp (Λ * r₁) * r₁⁻¹ ^ m * (varifoldWeight W).real (geodesicBall g x r₁) ≤
            Real.exp (Λ * r₂) * r₂⁻¹ ^ m * (varifoldWeight W).real (geodesicBall g x r₂)) ∧
        (IsIntegralVarifold m g (W.restrict (Plane.pt ⁻¹' U)) →
          ∀ x ∈ varifoldSupport W ∩ U, ∀ r : ℝ, 0 < r → r < ρ₀ → geodesicBall g x r ⊆ U →
            c * r ^ m ≤ (varifoldWeight W).real (geodesicBall g x r))

/-- Wickramasekera, §1, Theorem (b), (c), (e). Point removal is used only up to dimension seven. -/
def StableHypersurfaceRegularity (n : ℕ) (M : ClosedManifold n) : Prop :=
  3 ≤ n → ConnectedSpace M →
  ∀ (g : SymTensor n M), g ∈ Met n M →
    ∀ (U : Set M), IsOpen U →
    ∀ V : Measure (Plane n M),
      IsMVarifold (n - 1) V →
      IsIntegralVarifold (n - 1) g (V.restrict (Plane.pt ⁻¹' U)) →
      IsStationaryIn g U V →
      (n ≤ 7 → (∃ z ∈ U, IsStableIn g (U \ {z}) V ∧ HasOptimalRegularityIn g (U \ {z}) V) →
        HasOptimalRegularityIn g U V) ∧
      (IsStableIn g U V →
        (∀ x ∈ varifoldSupport V ∩ U,
          ∀ (C : Set (Eu (canonicalAmbient M).N)),
            IsTangentConeSupportAt (n - 1) g x V C →
            ∀ (T : Eu n →ₗ[ℝ] Eu (canonicalAmbient M).N), Function.Injective T →
              ¬ HasClassicalTripleJunction n (T ⁻¹' C)) →
        HasOptimalRegularityIn g U V)

variable {n m : ℕ} {M : ClosedManifold n}

/-- Section 4.1. The oscillation on the small cell and its vertex error
each consume half the requested tolerance. -/
theorem CellInterpolation.pointwise (h : CellInterpolation n m M) : DiscreteInterpolation n m M := by
  intro hn hm hmn hM g hg N L X Φ hΦ δ hδ
  obtain ⟨L', Y, φ, hY, hadj, hv, hosc⟩ :=
    h hn hm hmn hM g hg N L X Φ hΦ (δ / 2) (half_pos hδ)
  have hhalf := (half_lt_self hδ).le
  refine ⟨L', Y, φ, hY, fun v w hne => (hadj v w hne).trans hhalf, ?_, ?_⟩
  · intro v hmem
    let y : X.carrier := ⟨CubicalComplex.vertexPoint L' v.1, hmem⟩
    obtain ⟨hflat, L₀, α, _, hy, hcoarse, hbound⟩ := hv v hmem
    refine ⟨hflat.trans hhalf, ?_⟩
    have hcell : ∀ x : X.carrier, x.1 ∈ cubeCell α →
        ((Φ x).mass g hg).toReal ≤ ((Φ y).mass g hg).toReal + δ / 2 := by
      intro x hx
      have hmass := (abs_le.mp (abs_mass_sub_le_pittsDist
        ((Φ x).1.varifold_univ_ne_top g hg) ((Φ y).1.varifold_univ_ne_top g hg))).2
      exact sub_le_iff_le_add'.mp (hmass.trans (hcoarse x y hx hy))
    have hle := hbound _ hcell
    rwa [add_assoc, add_halves] at hle
  · intro α hα x y hx hy
    obtain ⟨hflat, hdist⟩ := hosc α hα x y hx hy
    exact ⟨hflat.trans hhalf, hdist.trans hhalf⟩

/-- In positive dimension the monotone mass ratio bounds the mass of a singleton
by a fixed multiple of a positive power of every sufficiently small radius. -/
theorem StationaryBallEstimates.withoutAtoms (h : StationaryBallEstimates n m M) :
    StationaryMonotonicity n m M := by
  intro hn hm hmn hM g hg
  have : ConnectedSpace M := hM
  obtain ⟨Λ, ρ, c, hΛ, hρ, hc, hmono⟩ := h hn hm hmn hM g hg
  refine ⟨Λ, ρ, c, hΛ, hρ, hc, fun U hU W hW hstat => ?_⟩
  obtain ⟨hup, hlow⟩ := hmono U hU W hW hstat
  refine ⟨hup, ?_, hlow⟩
  intro x hx
  have : IsFiniteMeasure W := ⟨hW.1.lt_top⟩
  have : IsFiniteMeasure (varifoldWeight W) := by unfold varifoldWeight; infer_instance
  obtain ⟨d, hd, hsub⟩ := exists_geodesicBall_subset_of_isOpen g hg hU hx
  let R := min d (ρ / 2)
  have hR : 0 < R := lt_min hd (half_pos hρ)
  let C := Real.exp (Λ * R) * R⁻¹ ^ m * (varifoldWeight W).real (geodesicBall g x R)
  have hlim : Tendsto (fun r : ℝ => r ^ m * C) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => r ^ m * C) (𝓝[>] 0) (𝓝 (0 ^ m * C)) :=
      (show Continuous (fun r : ℝ => r ^ m * C) by fun_prop).continuousWithinAt
    rwa [zero_pow (show m ≠ 0 by omega), zero_mul] at ht
  have hle : (varifoldWeight W).real {x} ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hin : geodesicBall g x R ⊆ U :=
      fun y hy => hsub (lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    have hbd := hup x hx r R hr.1 hr.2.le ((min_le_right _ _).trans_lt (half_lt_self hρ)) hin
    have he : 1 ≤ Real.exp (Λ * r) := Real.one_le_exp (mul_nonneg hΛ hr.1.le)
    have hpos := pow_pos hr.1 m
    have hball : {x} ⊆ geodesicBall g x r := singleton_subset_iff.mpr
      (by simp [geodesicBall, riemDist_self, ENNReal.ofReal_pos.mpr hr.1])
    refine (measureReal_mono hball).trans ?_
    calc
      _ ≤ Real.exp (Λ * r) * (varifoldWeight W).real (geodesicBall g x r) :=
        le_mul_of_one_le_left measureReal_nonneg he
      _ = r ^ m * (Real.exp (Λ * r) * r⁻¹ ^ m *
          (varifoldWeight W).real (geodesicBall g x r)) := by rw [inv_pow]; field_simp
      _ ≤ r ^ m * C := mul_le_mul_of_nonneg_left hbd hpos.le
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle ENNReal.toReal_nonneg) |>.resolve_right
    (measure_ne_top _ _)

/-- In dimension eight or more one extra singular point preserves the Hausdorff
dimension bound. The smooth charts away from it are unchanged. -/
theorem StableHypersurfaceRegularity.withPointRemoval (h : StableHypersurfaceRegularity n M) :
    WickramasekeraRegularity n M := by
  intro hn hM g hg U hU V hVm hInt hStat
  obtain ⟨hsmall, hj⟩ := h hn hM g hg U hU V hVm hInt hStat
  refine ⟨?_, hj⟩
  intro hp
  by_cases hs : n ≤ 7
  · exact hsmall hs hp
  obtain ⟨z, hz, _, S, hS, ⟨F, hF, heq⟩, _, hd, hreg⟩ := hp
  refine ⟨S ∪ {z}, union_subset (hS.trans Set.sdiff_subset) (singleton_subset_iff.mpr hz),
    ⟨F ∪ {z}, hF.union isClosed_singleton, ?_⟩, fun h7 => (hs h7).elim, ?_, ?_⟩
  · rw [heq]
    ext x
    by_cases hx : x = z
    · simp [hx, hz]
    · simp [hx]
  · intro h8
    rw [image_union, image_singleton, dimH_union, dimH_singleton]
    exact max_le (hd h8) bot_le
  · rintro x ⟨⟨hxV, hxU⟩, hx⟩
    obtain ⟨W, φ, hW, hsub, hrest⟩ :=
      hreg x ⟨⟨hxV, hxU, fun h => hx (Or.inr h)⟩, fun h => hx (Or.inl h)⟩
    exact ⟨W, φ, hW, hsub.trans Set.sdiff_subset, hrest⟩

end MinimalEquidistribution
