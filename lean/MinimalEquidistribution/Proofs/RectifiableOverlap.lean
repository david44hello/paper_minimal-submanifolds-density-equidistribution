/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Defs.Rectifiable
public import DistinctAreas.Geometry.AreaVarifold
public import DistinctAreas.Geometry.AmbientSmooth
public import DistinctAreas.Geometry.PlaneTrace

/-!
# Overlap invariance of rectifiable varifolds and eq. (5)

If two `C¹` embedded `m`-pieces `(F₁, K₁)` and `(F₂, K₂)` in a closed smooth manifold `M` have the
same image on measurable subsets `B₁ ⊆ K₁` and `B₂ ⊆ K₂`, then at `volume`-almost every point of
`B₁` the approximate tangent planes coincide and the change-of-variables Jacobian identity gives
`pieceVarifold g F₁ B₁ = pieceVarifold g F₂ B₂`.

As an immediate consequence, for any two disjoint `m`-rectifiable representations `R₁, R₂`, the
varifolds on their common carrier agree, yielding equation `(5)`:
`\mathbf F(|R₁|_g, |R₂|_g) ≤ \mathbf M_g(R₁ Δ R₂)`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-- Splitting a `tsum` over `ℕ` into even and odd indices. -/
theorem tsum_even_add_odd_ennreal (f : ℕ → ℝ≥0∞) :
    (∑' i : ℕ, f (2 * i)) + (∑' i : ℕ, f (2 * i + 1)) = ∑' k : ℕ, f k := by
  have h1 : ∀ k : ℕ, f k = (if k % 2 = 0 then f k else 0) + (if k % 2 = 0 then 0 else f k) := by
    intro k; split_ifs <;> simp
  conv_rhs => rw [tsum_congr h1, ENNReal.tsum_add]
  congr 1
  · symm
    refine (tsum_eq_tsum_of_ne_zero_bij (fun i : Function.support (fun i => f (2 * i)) => 2 * i.1)
      (fun a b h => Subtype.ext (by dsimp only at h; omega)) ?_ ?_)
    · intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      by_cases hmod : k % 2 = 0
      · refine ⟨⟨k / 2, ?_⟩, by dsimp only; omega⟩
        simp only [Function.mem_support, ne_eq]
        have hEq : 2 * (k / 2) = k := by omega
        rw [hEq]; simpa [hmod] using hk
      · simp [hmod] at hk
    · intro i
      have hmod : (2 * i.1) % 2 = 0 := by omega
      simp [hmod]
  · symm
    refine (tsum_eq_tsum_of_ne_zero_bij (fun i : Function.support (fun i => f (2 * i + 1)) => 2 * i.1 + 1)
      (fun a b h => Subtype.ext (by dsimp only at h; omega)) ?_ ?_)
    · intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      by_cases hmod : k % 2 = 0
      · simp [hmod] at hk
      · refine ⟨⟨k / 2, ?_⟩, by dsimp only; omega⟩
        simp only [Function.mem_support, ne_eq]
        have hEq : 2 * (k / 2) + 1 = k := by omega
        rw [hEq]; simpa [hmod] using hk
    · intro i
      simp

/-- For a `C¹` map `F : Eu m → M` on an open set `O`, `areaDensity g F` is continuous on `O`. -/
theorem continuousOn_areaDensity_of_C1 (g : SymTensor n M) {F : Eu m → M} {O : Set (Eu m)}
    (hO : IsOpen O) (hC1 : ContMDiffOn (𝓡 m) (𝓡 n) 1 F O) :
    ContinuousOn (areaDensity g F) O := by
  let A := canonicalAmbient M
  have heF : ContMDiffOn (𝓡 m) (𝓡 A.N) 1 (A.e.1 ∘ F) O :=
    (A.e.2.1.of_le (by simp)).comp_contMDiffOn hC1
  have heF_cd : ContDiffOn ℝ 1 (A.e.1 ∘ F) O :=
    (contMDiffOn_iff_contDiffOn (f := A.e.1 ∘ F)).1 heF
  have hderiv : ContinuousOn (fderiv ℝ (A.e.1 ∘ F)) O := by
    have h1 : ContinuousOn (fderivWithin ℝ (A.e.1 ∘ F) O) O :=
      heF_cd.continuousOn_fderivWithin hO.uniqueDiffOn (by decide)
    exact h1.congr fun y hy => (fderivWithin_of_isOpen hO hy).symm
  have hgram_eq : ∀ y ∈ O,
      gram g (F y) (fun i : Fin m => mfderiv (𝓡 m) (𝓡 n) F y (EuclideanSpace.single i (1 : ℝ))) =
      Matrix.of fun i j =>
        BForm.bil (A.tensor g (A.e.1 (F y)))
          (fderiv ℝ (A.e.1 ∘ F) y (EuclideanSpace.single i (1 : ℝ)))
          (fderiv ℝ (A.e.1 ∘ F) y (EuclideanSpace.single j (1 : ℝ))) := by
    intro y hy
    have hdy : MDifferentiableAt (𝓡 m) (𝓡 n) F y :=
      (hC1.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)
    have hde : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 (F y) := A.e.2.1.mdifferentiableAt (by simp)
    have hdiff : DifferentiableAt ℝ (A.e.1 ∘ F) y :=
      (heF_cd.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
    have hcomp : ∀ v : Eu m, fderiv ℝ (A.e.1 ∘ F) y v =
        A.de (F y) (mfderiv (𝓡 m) (𝓡 n) F y v) := fun v => by
      rw [← mfderiv_eu hdiff, mfderiv_comp y hde hdy]
      rfl
    ext i j
    simp only [gram, Matrix.of_apply, hcomp]
    exact (A.bil_tensor_de g (F y) _ _).symm
  have htensor_cont : Continuous (A.tensor g) := by
    have hpath : IsSmoothPath (fun _ : ℝ => g) := by
      have h1 := isSmoothPath_line g (0 : SymTensor n M)
      simpa using h1
    have hc := (A.contDiff_tensor hpath).continuous
    have hc2 : Continuous fun z : Eu A.N => A.tensor g z :=
      hc.comp ((continuous_const (y := (0 : ℝ))).prodMk (continuous_id : Continuous fun z : Eu A.N => z))
    exact hc2
  have hmat_cont : ContinuousOn (fun y => Matrix.of fun i j : Fin m =>
      BForm.bil (A.tensor g (A.e.1 (F y)))
        (fderiv ℝ (A.e.1 ∘ F) y (EuclideanSpace.single i (1 : ℝ)))
        (fderiv ℝ (A.e.1 ∘ F) y (EuclideanSpace.single j (1 : ℝ)))) O := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have hB : ContinuousOn (fun y => A.tensor g (A.e.1 (F y))) O :=
      htensor_cont.comp_continuousOn heF_cd.continuousOn
    have hv : ContinuousOn (fun y => fderiv ℝ (A.e.1 ∘ F) y (EuclideanSpace.single i (1 : ℝ))) O :=
      (ContinuousLinearMap.apply ℝ (Eu A.N) (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn hderiv
    have hw : ContinuousOn (fun y => fderiv ℝ (A.e.1 ∘ F) y (EuclideanSpace.single j (1 : ℝ))) O :=
      (ContinuousLinearMap.apply ℝ (Eu A.N) (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn hderiv
    exact ((hB.clm_apply hv).clm_apply hw)
  have hsqrt : ContinuousOn (fun y => √((Matrix.of fun i j : Fin m =>
      BForm.bil (A.tensor g (A.e.1 (F y)))
        (fderiv ℝ (A.e.1 ∘ F) y (EuclideanSpace.single i (1 : ℝ)))
        (fderiv ℝ (A.e.1 ∘ F) y (EuclideanSpace.single j (1 : ℝ)))).det)) O :=
    Real.continuous_sqrt.comp_continuousOn
      ((continuous_id : Continuous (id : Matrix (Fin m) (Fin m) ℝ → _)).matrix_det.comp_continuousOn hmat_cont)
  exact hsqrt.congr fun y hy => by unfold areaDensity; rw [hgram_eq y hy]

/-- At a Lebesgue density-1 point `y ∈ B` of a measurable set `B ⊆ ℝ^m`, two maps `f₁, f₂`
into `ℝ^N` differentiable at `y` that agree on `B` have the same Fréchet derivative at `y`. -/
theorem fderiv_eq_of_eqOn_density_one {N : ℕ} {f₁ f₂ : Eu m → Eu N} {B : Set (Eu m)}
    {y : Eu m} (hyB : y ∈ B) (hf₁ : DifferentiableAt ℝ f₁ y) (hf₂ : DifferentiableAt ℝ f₂ y)
    (heq : EqOn f₁ f₂ B)
    (hdens : Tendsto (fun r : ℝ => volume (B ∩ Metric.closedBall y r) /
      volume (Metric.closedBall y r)) (𝓝[>] 0) (𝓝 1)) :
    fderiv ℝ f₁ y = fderiv ℝ f₂ y := by
  let g : Eu m → Eu N := fun z => f₁ z - f₂ z
  have hg : DifferentiableAt ℝ g y := hf₁.sub hf₂
  have hgy : g y = 0 := sub_eq_zero.2 (heq hyB)
  have hgB : ∀ z ∈ B, g z = 0 := fun z hz => sub_eq_zero.2 (heq hz)
  suffices h0 : fderiv ℝ g y = 0 by
    have hsub : fderiv ℝ g y = fderiv ℝ f₁ y - fderiv ℝ f₂ y :=
      (hf₁.hasFDerivAt.sub hf₂.hasFDerivAt).fderiv
    rw [hsub, sub_eq_zero] at h0
    exact h0
  apply ContinuousLinearMap.ext
  intro v
  simp only [zero_apply]
  by_cases hv : v = 0
  · simp [hv]
  have : Nonempty (Fin m) := by
    by_contra hne
    apply hv
    ext i
    exact (hne ⟨i⟩).elim
  have hnorm_zero : ‖fderiv ℝ g y v‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    set δ : ℝ := min (1 / 2) (ε / (2 * (‖fderiv ℝ g y‖ + 1) * ‖v‖ + 1)) with hδ_def
    have hδpos : 0 < δ := by positivity
    have hratio_lt : (1 : ℝ≥0∞) - ENNReal.ofReal ((δ / (1 + δ)) ^ m) < 1 := by
      have hpos_r : (0 : ℝ) < (δ / (1 + δ)) ^ m := by positivity
      have hne0 : ENNReal.ofReal ((δ / (1 + δ)) ^ m) ≠ 0 := by
        simpa [ENNReal.ofReal_eq_zero] using hpos_r
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hne0
    have hdens_ev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        1 - ENNReal.ofReal ((δ / (1 + δ)) ^ m) <
          volume (B ∩ Metric.closedBall y r) / volume (Metric.closedBall y r) :=
      hdens.eventually (Ioi_mem_nhds hratio_lt)
    have hfd := hg.hasFDerivAt.isLittleO
    have hlittle := Asymptotics.isLittleO_iff.1 hfd hδpos
    obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hlittle
    obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hdens_ev)
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    set t : ℝ := min (ρ₁ / (2 * (1 + δ) * ‖v‖)) (ρ₂ / (2 * (1 + δ) * ‖v‖)) with ht_def
    have htpos : 0 < t := by positivity
    set R : ℝ := (1 + δ) * t * ‖v‖ with hR_def
    have hRpos : 0 < R := by positivity
    have hRlt2 : R < ρ₂ := by
      have h1 : t ≤ ρ₂ / (2 * (1 + δ) * ‖v‖) := min_le_right _ _
      calc R = t * ((1 + δ) * ‖v‖) := by ring
        _ ≤ (ρ₂ / (2 * (1 + δ) * ‖v‖)) * ((1 + δ) * ‖v‖) := by gcongr
        _ = ρ₂ / 2 := by field_simp
        _ < ρ₂ := by linarith
    have hRlt1 : R < ρ₁ := by
      have h1 : t ≤ ρ₁ / (2 * (1 + δ) * ‖v‖) := min_le_left _ _
      calc R = t * ((1 + δ) * ‖v‖) := by ring
        _ ≤ (ρ₁ / (2 * (1 + δ) * ‖v‖)) * ((1 + δ) * ‖v‖) := by gcongr
        _ = ρ₁ / 2 := by field_simp
        _ < ρ₁ := by linarith
    have hdens_R := hball₂ (show dist R 0 < ρ₂ by simpa [Real.dist_eq, abs_of_pos hRpos] using hRlt2)
      hRpos
    have hexists : (B ∩ Metric.closedBall (y + t • v) (δ * t * ‖v‖)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint (B ∩ Metric.closedBall y R)
          (Metric.closedBall (y + t • v) (δ * t * ‖v‖)) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        have : x ∈ B ∩ Metric.closedBall (y + t • v) (δ * t * ‖v‖) := ⟨hx1.1, hx2⟩
        rw [hempty] at this
        exact this
      have hsub : Metric.closedBall (y + t • v) (δ * t * ‖v‖) ⊆ Metric.closedBall y R := by
        intro x hx
        rw [Metric.mem_closedBall] at hx ⊢
        calc dist x y ≤ dist x (y + t • v) + dist (y + t • v) y := dist_triangle _ _ _
          _ ≤ δ * t * ‖v‖ + t * ‖v‖ := by
              gcongr
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
          _ = R := by ring
      have hunion_sub : (B ∩ Metric.closedBall y R) ∪
          Metric.closedBall (y + t • v) (δ * t * ‖v‖) ⊆ Metric.closedBall y R :=
        union_subset inter_subset_right hsub
      have hvol_le : volume (B ∩ Metric.closedBall y R) +
          volume (Metric.closedBall (y + t • v) (δ * t * ‖v‖)) ≤ volume (Metric.closedBall y R) := by
        rw [← measure_union hdisj Metric.isClosed_closedBall.measurableSet]
        exact measure_mono hunion_sub
      have hvol_R_pos : 0 < volume (Metric.closedBall y R) :=
        lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 hRpos))
          (measure_mono Metric.ball_subset_closedBall)
      have hvol_R_ne_top : volume (Metric.closedBall y R) ≠ ⊤ :=
        measure_closedBall_lt_top.ne
      have hvol_small : volume (Metric.closedBall (y + t • v) (δ * t * ‖v‖)) =
          ENNReal.ofReal ((δ / (1 + δ)) ^ m) * volume (Metric.closedBall y R) := by
        rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
        have hratio : δ * t * ‖v‖ = (δ / (1 + δ)) * R := by
          rw [hR_def]; field_simp
        rw [hratio, ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_pow (by positivity),
          mul_assoc]
        congr 2
        simp [Fintype.card_fin]
      rw [hvol_small] at hvol_le
      have hdiv_le : volume (B ∩ Metric.closedBall y R) / volume (Metric.closedBall y R) +
          ENNReal.ofReal ((δ / (1 + δ)) ^ m) ≤ 1 := by
        have h1 : (volume (B ∩ Metric.closedBall y R) / volume (Metric.closedBall y R) +
            ENNReal.ofReal ((δ / (1 + δ)) ^ m)) * volume (Metric.closedBall y R) ≤
            1 * volume (Metric.closedBall y R) := by
          rw [add_mul, ENNReal.div_mul_cancel hvol_R_pos.ne' hvol_R_ne_top, one_mul]
          exact hvol_le
        exact (ENNReal.mul_le_mul_iff_left hvol_R_pos.ne' hvol_R_ne_top).1 h1
      have hle_sub : volume (B ∩ Metric.closedBall y R) / volume (Metric.closedBall y R) ≤
          1 - ENNReal.ofReal ((δ / (1 + δ)) ^ m) :=
        ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hdiv_le
      exact not_lt_of_ge hle_sub hdens_R
    obtain ⟨z, hzB, hzball⟩ := hexists
    have hzR : dist z y ≤ R := by
      calc dist z y ≤ dist z (y + t • v) + dist (y + t • v) y := dist_triangle _ _ _
        _ ≤ δ * t * ‖v‖ + t * ‖v‖ := by
            gcongr
            · exact Metric.mem_closedBall.1 hzball
            · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
        _ = R := by ring
    have hfd_z := hball₁ (lt_of_le_of_lt hzR hRlt1)
    rw [hgB z hzB, hgy, sub_zero, zero_sub, norm_neg] at hfd_z
    have hz_diff : ‖(z - y) - t • v‖ ≤ δ * t * ‖v‖ := by
      have h1 : (z - y) - t • v = z - (y + t • v) := by abel
      rw [h1, ← dist_eq_norm]
      exact Metric.mem_closedBall.1 hzball
    have htri : ‖fderiv ℝ g y (t • v)‖ ≤
        ‖fderiv ℝ g y (z - y)‖ + ‖fderiv ℝ g y ((z - y) - t • v)‖ := by
      have h1 : fderiv ℝ g y (t • v) = fderiv ℝ g y (z - y) - fderiv ℝ g y ((z - y) - t • v) := by
        rw [← map_sub]; congr 1; abel
      rw [h1]
      exact norm_sub_le _ _
    have hlin_err : ‖fderiv ℝ g y ((z - y) - t • v)‖ ≤ ‖fderiv ℝ g y‖ * (δ * t * ‖v‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hz_diff (norm_nonneg _))
    have hstep : t * ‖fderiv ℝ g y v‖ ≤ δ * ((1 + δ) + ‖fderiv ℝ g y‖) * t * ‖v‖ := by
      have hsmul : ‖fderiv ℝ g y (t • v)‖ = t * ‖fderiv ℝ g y v‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      rw [← hsmul]
      calc ‖fderiv ℝ g y (t • v)‖
          ≤ δ * ‖z - y‖ + ‖fderiv ℝ g y‖ * (δ * t * ‖v‖) := htri.trans (add_le_add hfd_z hlin_err)
        _ ≤ δ * R + ‖fderiv ℝ g y‖ * (δ * t * ‖v‖) := by
            gcongr; rwa [← dist_eq_norm]
        _ = δ * ((1 + δ) + ‖fderiv ℝ g y‖) * t * ‖v‖ := by rw [hR_def]; ring
    have hcancel : ‖fderiv ℝ g y v‖ ≤ δ * ((1 + δ) + ‖fderiv ℝ g y‖) * ‖v‖ := by nlinarith
    have hbound : δ * ((1 + δ) + ‖fderiv ℝ g y‖) * ‖v‖ ≤ ε := by
      have hδ_le : δ ≤ ε / (2 * (‖fderiv ℝ g y‖ + 1) * ‖v‖ + 1) := min_le_right _ _
      have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
      have h1d : (1 + δ) + ‖fderiv ℝ g y‖ ≤ 2 * (‖fderiv ℝ g y‖ + 1) := by
        linarith [norm_nonneg (fderiv ℝ g y)]
      have h1 : δ * ((1 + δ) + ‖fderiv ℝ g y‖) * ‖v‖ ≤ δ * (2 * (‖fderiv ℝ g y‖ + 1) * ‖v‖ + 1) := by
        have hmul1 : δ * ((1 + δ) + ‖fderiv ℝ g y‖) * ‖v‖ ≤
            δ * (2 * (‖fderiv ℝ g y‖ + 1)) * ‖v‖ := by
          gcongr
        have hmul2 : δ * (2 * (‖fderiv ℝ g y‖ + 1)) * ‖v‖ ≤
            δ * (2 * (‖fderiv ℝ g y‖ + 1) * ‖v‖ + 1) := by
          linarith
        exact hmul1.trans hmul2
      calc δ * ((1 + δ) + ‖fderiv ℝ g y‖) * ‖v‖
          ≤ δ * (2 * (‖fderiv ℝ g y‖ + 1) * ‖v‖ + 1) := h1
        _ ≤ (ε / (2 * (‖fderiv ℝ g y‖ + 1) * ‖v‖ + 1)) * (2 * (‖fderiv ℝ g y‖ + 1) * ‖v‖ + 1) := by
            gcongr
        _ = ε := by
            have : (0 : ℝ) < 2 * (‖fderiv ℝ g y‖ + 1) * ‖v‖ + 1 := by positivity
            field_simp
    exact hcancel.trans hbound
  exact norm_eq_zero.1 hnorm_zero

/-- Local `C¹` left inverse for an immersion `F : Eu m → M` near a point `z` where `F` is `C¹`
and `mfderiv F z` is injective. -/
theorem exists_local_left_inv {F : Eu m → M} {O : Set (Eu m)} (hO : IsOpen O)
    (hC1 : ContMDiffOn (𝓡 m) (𝓡 n) 1 F O) {z : Eu m} (hz : z ∈ O)
    (hdF : Function.Injective (mfderiv (𝓡 m) (𝓡 n) F z)) :
    ∃ (W : Set (Eu m)) (U : Set M) (ψ : M → Eu m),
      IsOpen W ∧ z ∈ W ∧ W ⊆ O ∧ IsOpen U ∧ F z ∈ U ∧ F '' W ⊆ U ∧
      ContMDiffOn (𝓡 n) (𝓡 m) 1 ψ U ∧ ∀ w ∈ W, ψ (F w) = w := by
  let A := canonicalAmbient M
  let eF : Eu m → Eu A.N := A.e.1 ∘ F
  have heF_m : ContMDiffOn (𝓡 m) (𝓡 A.N) 1 eF O :=
    (A.e.2.1.of_le (by simp)).comp_contMDiffOn hC1
  have heF_cd : ContDiffOn ℝ 1 eF O := (contMDiffOn_iff_contDiffOn (f := eF)).1 heF_m
  have heF_at : ContDiffAt ℝ 1 eF z := heF_cd.contDiffAt (hO.mem_nhds hz)
  have hL_inj : Function.Injective (fderiv ℝ eF z) := by
    have hdz : MDifferentiableAt (𝓡 m) (𝓡 n) F z :=
      (hC1.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp)
    have hde : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 (F z) :=
      A.e.2.1.mdifferentiableAt (by simp)
    have hdiff : DifferentiableAt ℝ eF z := heF_at.differentiableAt (by simp)
    rw [← mfderiv_eu hdiff, mfderiv_comp z hde hdz]
    exact (A.e.2.2.2 (F z)).comp hdF
  let L : Eu m →L[ℝ] Eu A.N := fderiv ℝ eF z
  let H : Eu m → Eu m := fun w => L.adjoint (eF w)
  have hH_cd : ContDiffAt ℝ 1 H z := L.adjoint.contDiff.contDiffAt.comp z heF_at
  have hH_deriv : HasStrictFDerivAt H (L.adjoint.comp L) z :=
    L.adjoint.hasStrictFDerivAt.comp z (heF_at.hasStrictFDerivAt (by simp))
  have hG_unit : IsUnit (L.adjoint.comp L) := by
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot]
    change (L.adjoint.comp L).ker = ⊥
    rw [ContinuousLinearMap.ker_adjoint_comp_self]
    exact LinearMap.ker_eq_bot.mpr hL_inj
  let eG : Eu m ≃L[ℝ] Eu m :=
    ContinuousLinearEquiv.equivOfInverse (L.adjoint.comp L) (Ring.inverse (L.adjoint.comp L))
      (fun x => by
        obtain ⟨u, hu⟩ := hG_unit
        have h1 : Ring.inverse (L.adjoint.comp L) * (L.adjoint.comp L) = 1 := by
          rw [← hu, Ring.inverse_unit]
          exact congrArg (fun v : (Eu m →L[ℝ] Eu m)ˣ => (v : Eu m →L[ℝ] Eu m)) (inv_mul_cancel u)
        exact congrArg (fun T : Eu m →L[ℝ] Eu m => T x) h1)
      (fun x => by
        obtain ⟨u, hu⟩ := hG_unit
        have h1 : (L.adjoint.comp L) * Ring.inverse (L.adjoint.comp L) = 1 := by
          rw [← hu, Ring.inverse_unit]
          exact congrArg (fun v : (Eu m →L[ℝ] Eu m)ˣ => (v : Eu m →L[ℝ] Eu m)) (mul_inv_cancel u)
        exact congrArg (fun T : Eu m →L[ℝ] Eu m => T x) h1)
  have hH_strict : HasStrictFDerivAt H (eG : Eu m →L[ℝ] Eu m) z := hH_deriv
  let φ := hH_strict.toOpenPartialHomeomorph H
  have hinv_at : ContDiffAt ℝ 1 φ.symm (H z) :=
    hH_cd.to_localInverse hH_strict.hasFDerivAt (by simp)
  have hinv_ev : ∀ᶠ y in 𝓝 (H z), ContDiffAt ℝ 1 φ.symm y :=
    hinv_at.eventually (by decide)
  obtain ⟨V₀, hV₀V, hV₀_open, hHz_V₀⟩ := mem_nhds_iff.1 hinv_ev
  let V₁ : Set (Eu m) := V₀ ∩ φ.target
  have hV₁_open : IsOpen V₁ := hV₀_open.inter φ.open_target
  have hHz_V₁ : H z ∈ V₁ :=
    ⟨hHz_V₀, φ.map_source hH_strict.mem_toOpenPartialHomeomorph_source⟩
  let W : Set (Eu m) := φ.source ∩ O ∩ H ⁻¹' V₁
  let U : Set M := (fun x => L.adjoint (A.e.1 x)) ⁻¹' V₁
  let ψ : M → Eu m := fun x => φ.symm (L.adjoint (A.e.1 x))
  have hW_open : IsOpen W := by
    have hH_cont : ContinuousOn H O := L.adjoint.continuous.comp_continuousOn heF_cd.continuousOn
    have h1 : IsOpen (O ∩ H ⁻¹' V₁) := hH_cont.isOpen_inter_preimage hO hV₁_open
    have h2 : W = φ.source ∩ (O ∩ H ⁻¹' V₁) := by ext; simp [W, and_assoc]
    rw [h2]
    exact φ.open_source.inter h1
  have hU_open : IsOpen U :=
    hV₁_open.preimage (L.adjoint.continuous.comp A.e.2.1.continuous)
  have hFW_U : F '' W ⊆ U := by
    rintro _ ⟨w, ⟨⟨_, _⟩, hwV⟩, rfl⟩
    exact hwV
  have hψ_C1 : ContMDiffOn (𝓡 n) (𝓡 m) 1 ψ U := by
    have hproj_m : ContMDiff (𝓡 n) (𝓡 m) ∞ (fun x : M => L.adjoint (A.e.1 x)) :=
      L.adjoint.contDiff.contMDiff.comp A.e.2.1
    have hinv_m : ContMDiffOn (𝓡 m) (𝓡 m) 1 φ.symm V₁ := by
      rw [contMDiffOn_iff_contDiffOn]
      intro y hy
      exact (show ContDiffAt ℝ 1 φ.symm y from hV₀V hy.1).contDiffWithinAt
    exact hinv_m.comp (hproj_m.of_le (by simp)).contMDiffOn fun x hx => hx
  exact ⟨W, U, ψ, hW_open, ⟨⟨hH_strict.mem_toOpenPartialHomeomorph_source, hz⟩, hHz_V₁⟩,
    fun _ hw => hw.1.2, hU_open, hHz_V₁, hFW_U, hψ_C1, fun w hw => φ.left_inv hw.1.1⟩

/-- Overlap invariance on a single local left-inverse patch: if `F₁ '' B₁ = F₂ '' B₂` and
`ψ` is a `C¹` left inverse of `F₂` on a neighbourhood of `F₂ '' B₂`, then `pieceVarifold g F₁ B₁ =
pieceVarifold g F₂ B₂`. -/
theorem pieceVarifold_eq_of_local_left_inv (g : SymTensor n M)
    {F₁ F₂ : Eu m → M} {O₁ O₂ : Set (Eu m)} {B₁ B₂ : Set (Eu m)} {U : Set M} {ψ : M → Eu m}
    (hO₁ : IsOpen O₁) (hC₁ : ContMDiffOn (𝓡 m) (𝓡 n) 1 F₁ O₁) (hB₁m : MeasurableSet B₁)
    (hB₁O : B₁ ⊆ O₁) (hB₁inj : InjOn F₁ B₁)
    (hdF₁ : ∀ y ∈ B₁, Function.Injective (mfderiv (𝓡 m) (𝓡 n) F₁ y))
    (hO₂ : IsOpen O₂) (hC₂ : ContMDiffOn (𝓡 m) (𝓡 n) 1 F₂ O₂) (hB₂m : MeasurableSet B₂)
    (hB₂O : B₂ ⊆ O₂) (_hB₂inj : InjOn F₂ B₂)
    (_hdF₂ : ∀ w ∈ B₂, Function.Injective (mfderiv (𝓡 m) (𝓡 n) F₂ w))
    (hU : IsOpen U) (hF₂U : F₂ '' B₂ ⊆ U) (hψ : ContMDiffOn (𝓡 n) (𝓡 m) 1 ψ U)
    (hleft : ∀ w ∈ B₂, ψ (F₂ w) = w) (him : F₁ '' B₁ = F₂ '' B₂)
    (htp₁ : AEMeasurable (tangentPlaneMap F₁) (volume.restrict B₁))
    (htp₂ : AEMeasurable (tangentPlaneMap F₂) (volume.restrict B₂)) :
    pieceVarifold g F₁ B₁ = pieceVarifold g F₂ B₂ := by
  have hm₁ : AEMeasurable (tangentPlaneMap F₁)
      ((volume.restrict B₁).withDensity fun y => ENNReal.ofReal (areaDensity g F₁ y)) :=
    htp₁.mono_ac (withDensity_absolutelyContinuous _ _)
  have hm₂ : AEMeasurable (tangentPlaneMap F₂)
      ((volume.restrict B₂).withDensity fun w => ENNReal.ofReal (areaDensity g F₂ w)) :=
    htp₂.mono_ac (withDensity_absolutelyContinuous _ _)
  let A := canonicalAmbient M
  let σ : Eu m → Eu m := ψ ∘ F₁
  have hσ_maps : ∀ y ∈ B₁, σ y ∈ B₂ ∧ F₂ (σ y) = F₁ y := by
    intro y hy
    have hmem : F₁ y ∈ F₂ '' B₂ := him ▸ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hEq⟩ := hmem
    have hσy : σ y = w := by simp [σ, ← hEq, hleft w hw]
    exact ⟨hσy ▸ hw, by rw [hσy, hEq]⟩
  have hσ_im : σ '' B₁ = B₂ := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (hσ_maps y hy).1
    · intro hw
      have hmem : F₂ w ∈ F₁ '' B₁ := him.symm ▸ ⟨w, hw, rfl⟩
      obtain ⟨y, hy, hEq⟩ := hmem
      exact ⟨y, hy, by simp [σ, hEq, hleft w hw]⟩
  have hσ_inj : InjOn σ B₁ := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have h1 := (hσ_maps y₁ hy₁).2
    have h2 := (hσ_maps y₂ hy₂).2
    exact hB₁inj hy₁ hy₂ (by rw [← h1, ← h2, hEq])
  have hσ_diff : ∀ y ∈ B₁, DifferentiableAt ℝ σ y := by
    intro y hy
    have hF₁_at : ContMDiffAt (𝓡 m) (𝓡 n) 1 F₁ y := hC₁.contMDiffAt (hO₁.mem_nhds (hB₁O hy))
    have hFy_U : F₁ y ∈ U := hF₂U (him ▸ ⟨y, hy, rfl⟩)
    have hψ_at : ContMDiffAt (𝓡 n) (𝓡 m) 1 ψ (F₁ y) := hψ.contMDiffAt (hU.mem_nhds hFy_U)
    exact ((hψ_at.comp y hF₁_at).mdifferentiableAt (by simp)).differentiableAt
  have hae_dens : ∀ᵐ y ∂(volume.restrict B₁),
      Tendsto (fun r : ℝ => volume (B₁ ∩ Metric.closedBall y r) /
        volume (Metric.closedBall y r)) (𝓝[>] 0) (𝓝 1) :=
    Besicovitch.ae_tendsto_measure_inter_div (μ := (volume : Measure (Eu m))) B₁
  have hae_deriv : ∀ᵐ y ∂(volume.restrict B₁),
      tangentPlaneMap F₁ y = tangentPlaneMap F₂ (σ y) ∧
      areaDensity g F₁ y = |(fderiv ℝ σ y).det| * areaDensity g F₂ (σ y) := by
    filter_upwards [ae_restrict_mem hB₁m, hae_dens] with y hyB hdens
    have hσy : σ y ∈ B₂ := (hσ_maps y hyB).1
    have heqF : F₂ (σ y) = F₁ y := (hσ_maps y hyB).2
    have hF₁_at : MDifferentiableAt (𝓡 m) (𝓡 n) F₁ y :=
      (hC₁.contMDiffAt (hO₁.mem_nhds (hB₁O hyB))).mdifferentiableAt (by simp)
    have hF₂_at : MDifferentiableAt (𝓡 m) (𝓡 n) F₂ (σ y) :=
      (hC₂.contMDiffAt (hO₂.mem_nhds (hB₂O hσy))).mdifferentiableAt (by simp)
    have hde : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 (F₁ y) := A.e.2.1.mdifferentiableAt (by simp)
    have hde₂ : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 ((F₂ ∘ σ) y) :=
      A.e.2.1.mdifferentiableAt (by simp)
    have hf₁ : DifferentiableAt ℝ (A.e.1 ∘ F₁) y := (hde.comp y hF₁_at).differentiableAt
    have hf₂ : DifferentiableAt ℝ (A.e.1 ∘ F₂ ∘ σ) y := by
      have h1 : MDifferentiableAt (𝓡 m) (𝓡 A.N) (A.e.1 ∘ F₂) (σ y) :=
        (A.e.2.1.mdifferentiableAt (by simp)).comp (σ y) hF₂_at
      exact (h1.comp y (hσ_diff y hyB).mdifferentiableAt).differentiableAt
    have heqOn : EqOn (A.e.1 ∘ F₁) (A.e.1 ∘ F₂ ∘ σ) B₁ := fun z hz => by
      simp [Function.comp_apply, (hσ_maps z hz).2]
    have hfd := fderiv_eq_of_eqOn_density_one hyB hf₁ hf₂ heqOn hdens
    have hcomp_mf : mfderiv (𝓡 m) (𝓡 n) F₁ y =
        (mfderiv (𝓡 m) (𝓡 n) F₂ (σ y)).comp (fderiv ℝ σ y) := by
      have hLHS : mfderiv (𝓡 m) (𝓡 A.N) (A.e.1 ∘ F₁) y =
          (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (F₁ y)).comp (mfderiv (𝓡 m) (𝓡 n) F₁ y) :=
        mfderiv_comp y hde hF₁_at
      have h2 : MDifferentiableAt (𝓡 m) (𝓡 n) (F₂ ∘ σ) y :=
        hF₂_at.comp y (hσ_diff y hyB).mdifferentiableAt
      have hRHS : mfderiv (𝓡 m) (𝓡 A.N) (A.e.1 ∘ F₂ ∘ σ) y =
          (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (F₂ (σ y))).comp
            ((mfderiv (𝓡 m) (𝓡 n) F₂ (σ y)).comp (mfderiv (𝓡 m) (𝓡 m) σ y)) := by
        rw [mfderiv_comp y hde₂ h2, mfderiv_comp y hF₂_at (hσ_diff y hyB).mdifferentiableAt]
        rfl
      rw [mfderiv_eu hf₁] at hLHS
      rw [mfderiv_eu hf₂, mfderiv_eu (hσ_diff y hyB)] at hRHS
      apply ContinuousLinearMap.ext
      intro v
      have hv := congrArg (fun T : Eu m →L[ℝ] Eu A.N => T v) (hLHS.symm.trans (hfd.trans hRHS))
      change (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (F₁ y)) ((mfderiv (𝓡 m) (𝓡 n) F₁ y) v) =
        (mfderiv (𝓡 n) (𝓡 A.N) A.e.1 (F₂ (σ y)))
          ((mfderiv (𝓡 m) (𝓡 n) F₂ (σ y)) ((fderiv ℝ σ y) v)) at hv
      rw [heqF] at hv
      exact A.e.2.2.2 (F₁ y) hv
    have hσ_lin_inj : Function.Injective (fderiv ℝ σ y) := by
      intro u w huw
      apply hdF₁ y hyB
      rw [hcomp_mf]
      exact congrArg (mfderiv (𝓡 m) (𝓡 n) F₂ (σ y)) huw
    have hσ_lin_surj : Function.Surjective (fderiv ℝ σ y) :=
      LinearMap.injective_iff_surjective.1 hσ_lin_inj
    constructor
    · unfold tangentPlaneMap
      rw [← heqF]
      congr 1
      ext v
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, hcomp_mf]
      constructor
      · rintro ⟨u, rfl⟩; exact ⟨fderiv ℝ σ y u, rfl⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨u, rfl⟩ := hσ_lin_surj w
        exact ⟨u, rfl⟩
    · have hdens_comp := areaDensity_comp g hF₂_at (hσ_diff y hyB)
      have hEq_ad : areaDensity g F₁ y = areaDensity g (F₂ ∘ σ) y := by
        unfold areaDensity
        rw [← heqF, mfderiv_comp y hF₂_at (hσ_diff y hyB).mdifferentiableAt,
          mfderiv_eu (hσ_diff y hyB), hcomp_mf]
        rfl
      exact hEq_ad.trans hdens_comp
  have hρ₁ : AEMeasurable (fun y => ENNReal.ofReal (areaDensity g F₁ y)) (volume.restrict B₁) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_areaDensity_of_C1 g hO₁ hC₁).mono hB₁O)).aemeasurable hB₁m
  have hρ₂ : AEMeasurable (fun w => ENNReal.ofReal (areaDensity g F₂ w)) (volume.restrict B₂) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_areaDensity_of_C1 g hO₂ hC₂).mono hB₂O)).aemeasurable hB₂m
  ext S hS
  unfold pieceVarifold
  change ((volume.restrict B₁).withDensity _).map (tangentPlaneMap F₁) S =
    ((volume.restrict B₂).withDensity _).map (tangentPlaneMap F₂) S
  have h1S : ∀ μ : Measure (Plane n M), μ S = ∫⁻ P, S.indicator (fun _ => (1 : ℝ≥0∞)) P ∂μ :=
    fun μ => (lintegral_indicator_one hS).symm
  rw [h1S, h1S,
    lintegral_map' ((measurable_const.indicator hS).aemeasurable) hm₁,
    lintegral_map' ((measurable_const.indicator hS).aemeasurable) hm₂]
  have hL1 : ∫⁻ y, S.indicator (fun _ => (1 : ℝ≥0∞)) (tangentPlaneMap F₁ y)
      ∂((volume.restrict B₁).withDensity fun y => ENNReal.ofReal (areaDensity g F₁ y)) =
      ∫⁻ y in B₁, ENNReal.ofReal (areaDensity g F₁ y) *
        S.indicator (fun _ => (1 : ℝ≥0∞)) (tangentPlaneMap F₁ y) :=
    lintegral_withDensity_eq_lintegral_mul₀ hρ₁ ((measurable_const.indicator hS).comp_aemeasurable htp₁)
  have hL2 : ∫⁻ w, S.indicator (fun _ => (1 : ℝ≥0∞)) (tangentPlaneMap F₂ w)
      ∂((volume.restrict B₂).withDensity fun w => ENNReal.ofReal (areaDensity g F₂ w)) =
      ∫⁻ w in B₂, ENNReal.ofReal (areaDensity g F₂ w) *
        S.indicator (fun _ => (1 : ℝ≥0∞)) (tangentPlaneMap F₂ w) :=
    lintegral_withDensity_eq_lintegral_mul₀ hρ₂ ((measurable_const.indicator hS).comp_aemeasurable htp₂)
  rw [hL1, hL2, ← hσ_im, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB₁m
    (fun y hy => (hσ_diff y hy).hasFDerivAt.hasFDerivWithinAt) hσ_inj]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_deriv] with y ⟨hplane, hdens⟩
  rw [hplane, hdens, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

/-- **Overlap invariance for `C¹` embedded pieces:** if `(F₁, K₁)` and `(F₂, K₂)` are `C¹`
embedded `m`-pieces with the same image `F₁ '' K₁ = F₂ '' K₂`, then `pieceVarifold g F₁ K₁ =
pieceVarifold g F₂ K₂`. -/
theorem pieceVarifold_eq_of_image_eq (g : SymTensor n M)
    {F₁ F₂ : Eu m → M} {K₁ K₂ : Set (Eu m)}
    (h₁ : IsC1Piece m M F₁ K₁) (h₂ : IsC1Piece m M F₂ K₂)
    (him : F₁ '' K₁ = F₂ '' K₂) :
    pieceVarifold g F₁ K₁ = pieceVarifold g F₂ K₂ := by
  classical
  rcases h₁ with ⟨hK₁m, hK₁im, hK₁inj, O₁, hO₁, hcl₁, hcomp₁, hC₁, hdF₁⟩
  rcases h₂ with ⟨hK₂m, hK₂im, hK₂inj, O₂, hO₂, hcl₂, hcomp₂, hC₂, hdF₂⟩
  have h1piece : IsC1Piece m M F₁ K₁ := ⟨hK₁m, hK₁im, hK₁inj, O₁, hO₁, hcl₁, hcomp₁, hC₁, hdF₁⟩
  have h2piece : IsC1Piece m M F₂ K₂ := ⟨hK₂m, hK₂im, hK₂inj, O₂, hO₂, hcl₂, hcomp₂, hC₂, hdF₂⟩
  have hcover : ∀ z ∈ closure K₂, ∃ (W : Set (Eu m)) (U : Set M) (ψ : M → Eu m),
      IsOpen W ∧ z ∈ W ∧ W ⊆ O₂ ∧ IsOpen U ∧ F₂ '' W ⊆ U ∧
      ContMDiffOn (𝓡 n) (𝓡 m) 1 ψ U ∧ ∀ w ∈ W, ψ (F₂ w) = w := by
    intro z hz
    obtain ⟨W, U, ψ, hW, hzW, hWO, hU, _, hFWU, hψ, hleft⟩ :=
      exists_local_left_inv hO₂ hC₂ (hcl₂ hz) (hdF₂ z hz)
    exact ⟨W, U, ψ, hW, hzW, hWO, hU, hFWU, hψ, hleft⟩
  choose W U ψ hW hzW hWO hU hFWU hψ hleft using hcover
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hcomp₂.elim_finite_subcover_image
    (c := fun z : Eu m => if hz : z ∈ closure K₂ then W z hz else ∅)
    (fun z hz => by simp only [hz, ↓reduceDIte]; exact hW z hz)
    (fun z hz => mem_biUnion hz (by simp only [hz, ↓reduceDIte]; exact hzW z hz))
  let L : List (Eu m) := ht_fin.toFinset.toList
  let N : ℕ := L.length
  let zf : Fin N → Eu m := fun i => L[i]
  have hzf : ∀ i : Fin N, zf i ∈ closure K₂ := fun i =>
    ht_sub (ht_fin.mem_toFinset.1 (Finset.mem_toList.1 (List.getElem_mem _)))
  let Wi : Fin N → Set (Eu m) := fun i => W (zf i) (hzf i)
  have hWi_open : ∀ i, IsOpen (Wi i) := fun i => hW (zf i) (hzf i)
  have hcov_K₂ : K₂ ⊆ ⋃ i : Fin N, Wi i := by
    intro w hw
    have hmem := ht_cov (subset_closure hw)
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨z, hzt, hzw⟩ := hmem
    have hzcl : z ∈ closure K₂ := ht_sub hzt
    simp only [hzcl, ↓reduceDIte] at hzw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 (ht_fin.mem_toFinset.2 hzt))
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hzw⟩
  let Di : Fin N → Set (Eu m) := fun i => Wi i \ ⋃ (j : Fin N) (_ : j < i), Wi j
  have hDi_meas : ∀ i, MeasurableSet (Di i) := fun i =>
    (hWi_open i).measurableSet.diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      (hWi_open j).measurableSet)
  have hDi_disj : Pairwise fun i j => Disjoint (Di i) (Di j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro w hwi hwj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hwj.2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hlt, hwi.1⟩⟩)
    · exact hwi.2 (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hgt, hwj.1⟩⟩)
  have hDi_cov : K₂ ⊆ ⋃ i : Fin N, Di i := by
    intro w hw
    have hne : (Finset.univ.filter fun i : Fin N => w ∈ Wi i).Nonempty := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov_K₂ hw)
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ := (Finset.univ.filter fun i : Fin N => w ∈ Wi i).min' hne
    have hi₀_mem : w ∈ Wi i₀ := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    refine mem_iUnion.2 ⟨i₀, hi₀_mem, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro j hj hwj
    have hle : i₀ ≤ j := Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hwj⟩)
    exact not_lt_of_ge hle hj
  let B₂ : Fin N → Set (Eu m) := fun i => K₂ ∩ Di i
  have hB₂_meas : ∀ i, MeasurableSet (B₂ i) := fun i => hK₂m.inter (hDi_meas i)
  have hB₂_fin : ∀ i, volume (B₂ i) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top hcomp₂.measure_lt_top.ne
      (measure_mono (inter_subset_left.trans subset_closure))
  have hB₂_disj : Pairwise fun i j => Disjoint (B₂ i) (B₂ j) :=
    fun i j hij => (hDi_disj hij).mono inter_subset_right inter_subset_right
  have hB₂_union : ⋃ i, B₂ i = K₂ := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) fun w hw => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hDi_cov hw)
    exact mem_iUnion.2 ⟨i, hw, hi⟩
  choose C hC_spec hC_disj hC_null using fun i => exists_compact_pieces (hB₂_meas i) (hB₂_fin i)
  let N₂ : Set (Eu m) := K₂ \ ⋃ p : Fin N × ℕ, C p.1 p.2
  have hN₂_zero : volume N₂ = 0 := by
    have hsub : N₂ ⊆ ⋃ i : Fin N, (B₂ i \ ⋃ r : ℕ, C i r) := by
      intro w ⟨hwK, hwnot⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hB₂_union.symm ▸ hwK)
      refine mem_iUnion.2 ⟨i, hi, fun hmem => hwnot ?_⟩
      obtain ⟨r, hr⟩ := mem_iUnion.1 hmem
      exact mem_iUnion.2 ⟨(i, r), hr⟩
    exact measure_mono_null hsub (measure_iUnion_null fun i => hC_null i)
  have hF₂C_closed : ∀ p : Fin N × ℕ, IsClosed (F₂ '' C p.1 p.2) := fun p =>
    ((hC_spec p.1 p.2).1.image_of_continuousOn
      (hC₂.continuousOn.mono ((hC_spec p.1 p.2).2.trans
        (inter_subset_left.trans (subset_closure.trans hcl₂))))).isClosed
  let A₁ : Fin N × ℕ → Set (Eu m) := fun p => K₁ ∩ F₁ ⁻¹' (F₂ '' C p.1 p.2)
  have hA₁_piece : ∀ p, IsC1Piece m M F₁ (A₁ p) := fun p =>
    h1piece.inter_preimage (hF₂C_closed p).measurableSet
  have hC_disj_prod : Pairwise fun p q : Fin N × ℕ => Disjoint (C p.1 p.2) (C q.1 q.2) := by
    rintro ⟨i, r⟩ ⟨j, s⟩ hpq
    by_cases h1 : i = j
    · subst h1
      have hrs : r ≠ s := fun h => hpq (by rw [h])
      exact hC_disj i hrs
    · exact (hB₂_disj h1).mono (hC_spec i r).2 (hC_spec j s).2
  have hA₁_disj : Pairwise fun p q : Fin N × ℕ => Disjoint (A₁ p) (A₁ q) := by
    intro p q hpq
    rw [Set.disjoint_left]
    rintro y ⟨_, w₁, hw₁, hEq₁⟩ ⟨_, w₂, hw₂, hEq₂⟩
    have hw₁K : w₁ ∈ K₂ := ((hC_spec p.1 p.2).2 hw₁).1
    have hw₂K : w₂ ∈ K₂ := ((hC_spec q.1 q.2).2 hw₂).1
    have hw : w₁ = w₂ := hK₂inj hw₁K hw₂K (hEq₁.trans hEq₂.symm)
    exact (Set.disjoint_left.1 (hC_disj_prod hpq)) hw₁ (hw ▸ hw₂)
  have hpiece_eq : ∀ p : Fin N × ℕ, pieceVarifold g F₁ (A₁ p) = pieceVarifold g F₂ (C p.1 p.2) := by
    intro p
    have hCsubK₂ : C p.1 p.2 ⊆ K₂ := (hC_spec p.1 p.2).2.trans inter_subset_left
    have hCsubW : C p.1 p.2 ⊆ Wi p.1 := (hC_spec p.1 p.2).2.trans (inter_subset_right.trans sdiff_subset)
    have hCsubO₂ : C p.1 p.2 ⊆ O₂ := hCsubK₂.trans (subset_closure.trans hcl₂)
    have hAsubO₁ : A₁ p ⊆ O₁ := inter_subset_left.trans (subset_closure.trans hcl₁)
    have him_p : F₁ '' A₁ p = F₂ '' C p.1 p.2 := by
      rw [image_inter_preimage, him, inter_eq_right.2 (image_mono hCsubK₂)]
    have htp₁ : AEMeasurable (tangentPlaneMap F₁) (volume.restrict (A₁ p)) :=
      (hA₁_piece p).continuousOn_tangentPlaneMap.aemeasurable (hA₁_piece p).1
    have htp₂ : AEMeasurable (tangentPlaneMap F₂) (volume.restrict (C p.1 p.2)) :=
      (h2piece.continuousOn_tangentPlaneMap.mono hCsubK₂).aemeasurable (hC_spec p.1 p.2).1.measurableSet
    exact pieceVarifold_eq_of_local_left_inv g hO₁ hC₁ (hA₁_piece p).1 hAsubO₁
      (hK₁inj.mono inter_subset_left) (fun y hy => hdF₁ y (subset_closure hy.1))
      hO₂ hC₂ (hC_spec p.1 p.2).1.measurableSet hCsubO₂ (hK₂inj.mono hCsubK₂)
      (fun w hw => hdF₂ w (subset_closure (hCsubK₂ hw)))
      (hU (zf p.1) (hzf p.1)) ((image_mono hCsubW).trans (hFWU (zf p.1) (hzf p.1)))
      (hψ (zf p.1) (hzf p.1)) (fun w hw => hleft (zf p.1) (hzf p.1) w (hCsubW hw))
      him_p htp₁ htp₂
  let N₁ : Set (Eu m) := K₁ \ ⋃ p : Fin N × ℕ, A₁ p
  have hN₁_im : F₁ '' N₁ ⊆ F₂ '' N₂ := by
    rintro x ⟨y, ⟨hyK₁, hynot⟩, rfl⟩
    have hFy : F₁ y ∈ F₂ '' K₂ := him ▸ ⟨y, hyK₁, rfl⟩
    obtain ⟨w, hwK₂, hEq⟩ := hFy
    refine ⟨w, ⟨hwK₂, fun hwC => hynot ?_⟩, hEq⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 hwC
    exact mem_iUnion.2 ⟨p, hyK₁, w, hp, hEq⟩
  have hN₁_zero : volume N₁ = 0 := by
    have hcov1 : ∀ z ∈ closure K₁, ∃ (W₁ : Set (Eu m)) (U₁ : Set M) (ψ₁ : M → Eu m),
        IsOpen W₁ ∧ z ∈ W₁ ∧ W₁ ⊆ O₁ ∧ IsOpen U₁ ∧ F₁ '' W₁ ⊆ U₁ ∧
        ContMDiffOn (𝓡 n) (𝓡 m) 1 ψ₁ U₁ ∧ ∀ w ∈ W₁, ψ₁ (F₁ w) = w := by
      intro z hz
      obtain ⟨W₁, U₁, ψ₁, hW₁, hzW₁, hW₁O, hU₁, _, hFWU₁, hψ₁, hleft₁⟩ :=
        exists_local_left_inv hO₁ hC₁ (hcl₁ hz) (hdF₁ z hz)
      exact ⟨W₁, U₁, ψ₁, hW₁, hzW₁, hW₁O, hU₁, hFWU₁, hψ₁, hleft₁⟩
    choose W₁ U₁ ψ₁ hW₁ hzW₁ hW₁O hU₁ hFWU₁ hψ₁ hleft₁ using hcov1
    obtain ⟨t₁, ht₁_sub, ht₁_fin, ht₁_cov⟩ := hcomp₁.elim_finite_subcover_image
      (c := fun z : Eu m => if hz : z ∈ closure K₁ then W₁ z hz else ∅)
      (fun z hz => by simp only [hz, ↓reduceDIte]; exact hW₁ z hz)
      (fun z hz => mem_biUnion hz (by simp only [hz, ↓reduceDIte]; exact hzW₁ z hz))
    have hsub1 : N₁ ⊆ ⋃ z ∈ t₁, N₁ ∩ (if hz : z ∈ closure K₁ then W₁ z hz else ∅) := by
      intro y hy
      have hmem := ht₁_cov (subset_closure hy.1)
      simp only [mem_iUnion, exists_prop] at hmem ⊢
      obtain ⟨z, hzt, hyz⟩ := hmem
      exact ⟨z, hzt, hy, hyz⟩
    refine measure_mono_null hsub1 ((measure_biUnion_null_iff ht₁_fin.countable).2 fun z hzt => ?_)
    have hzcl : z ∈ closure K₁ := ht₁_sub hzt
    simp only [hzcl, ↓reduceDIte]
    let S₂ : Set (Eu m) := N₂ ∩ F₂ ⁻¹' U₁ z hzcl
    have hsub_im : N₁ ∩ W₁ z hzcl ⊆ (ψ₁ z hzcl ∘ F₂) '' S₂ := by
      intro y ⟨hyN₁, hyW₁⟩
      obtain ⟨w, hwN₂, hEq⟩ := hN₁_im ⟨y, hyN₁, rfl⟩
      have hwU₁ : F₂ w ∈ U₁ z hzcl := hEq ▸ hFWU₁ z hzcl ⟨y, hyW₁, rfl⟩
      exact ⟨w, ⟨hwN₂, hwU₁⟩, by simp [Function.comp_apply, hEq, hleft₁ z hzcl y hyW₁]⟩
    have hdiff : DifferentiableOn ℝ (ψ₁ z hzcl ∘ F₂) S₂ := by
      intro w hw
      have hwO₂ : w ∈ O₂ := hcl₂ (subset_closure hw.1.1)
      have hF₂_at : ContMDiffAt (𝓡 m) (𝓡 n) 1 F₂ w := hC₂.contMDiffAt (hO₂.mem_nhds hwO₂)
      have hψ₁_at : ContMDiffAt (𝓡 n) (𝓡 m) 1 (ψ₁ z hzcl) (F₂ w) :=
        (hψ₁ z hzcl).contMDiffAt ((hU₁ z hzcl).mem_nhds hw.2)
      exact (((hψ₁_at.comp w hF₂_at).mdifferentiableAt (by simp)).differentiableAt).differentiableWithinAt
    have hS₂_zero : volume S₂ = 0 := measure_mono_null inter_subset_left hN₂_zero
    exact measure_mono_null hsub_im
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff hS₂_zero)
  have hsum_pv : ∀ {F : Eu m → M} {K : Set (Eu m)} (hF : IsC1Piece m M F K)
      (P : Fin N × ℕ → Set (Eu m))
      (hPm : ∀ p, MeasurableSet (P p)) (hPsub : ∀ p, P p ⊆ K)
      (hPdisj : Pairwise fun p q => Disjoint (P p) (P q))
      (hPnull : volume (K \ ⋃ p, P p) = 0),
      pieceVarifold g F K = Measure.sum fun p => pieceVarifold g F (P p) := by
    intro F K hF P hPm hPsub hPdisj hPnull
    have hrest : volume.restrict K = Measure.sum fun p => volume.restrict (P p) := by
      ext s hs
      rw [Measure.restrict_apply hs, Measure.sum_apply _ hs]
      have hU_sub : ⋃ p, P p ⊆ K := iUnion_subset hPsub
      have hdiff_null : volume (s ∩ (K \ ⋃ p, P p)) = 0 :=
        measure_mono_null inter_subset_right hPnull
      have hEq : s ∩ K = (s ∩ ⋃ p, P p) ∪ (s ∩ (K \ ⋃ p, P p)) := by
        ext x; constructor
        · rintro ⟨hxs, hxK⟩
          by_cases hxU : x ∈ ⋃ p, P p
          · exact Or.inl ⟨hxs, hxU⟩
          · exact Or.inr ⟨hxs, hxK, hxU⟩
        · rintro (⟨hxs, hxU⟩ | ⟨hxs, hxK, _⟩)
          · exact ⟨hxs, hU_sub hxU⟩
          · exact ⟨hxs, hxK⟩
      have hle1 : volume (s ∩ K) ≤ volume (s ∩ ⋃ p, P p) := by
        calc volume (s ∩ K) ≤ volume (s ∩ ⋃ p, P p) + volume (s ∩ (K \ ⋃ p, P p)) := by
              rw [hEq]; exact measure_union_le _ _
          _ = volume (s ∩ ⋃ p, P p) := by rw [hdiff_null, add_zero]
      have hEq_vol : volume (s ∩ K) = volume (s ∩ ⋃ p, P p) :=
        le_antisymm hle1 (measure_mono (inter_subset_inter_right s hU_sub))
      rw [hEq_vol, inter_iUnion,
        measure_iUnion (fun p q hpq => (hPdisj hpq).mono inter_subset_right inter_subset_right)
          (fun p => hs.inter (hPm p))]
      exact tsum_congr fun p => (Measure.restrict_apply hs).symm
    ext S hS
    unfold pieceVarifold
    rw [Measure.sum_apply _ hS]
    change ((volume.restrict K).withDensity _).map (tangentPlaneMap F) S =
      ∑' p, ((volume.restrict (P p)).withDensity _).map (tangentPlaneMap F) S
    have htpK : AEMeasurable (tangentPlaneMap F) (volume.restrict K) :=
      hF.continuousOn_tangentPlaneMap.aemeasurable hF.1
    have htpP : ∀ p, AEMeasurable (tangentPlaneMap F) (volume.restrict (P p)) := fun p =>
      (hF.continuousOn_tangentPlaneMap.mono (hPsub p)).aemeasurable (hPm p)
    have hρK : AEMeasurable (fun y => ENNReal.ofReal (areaDensity g F y)) (volume.restrict K) := by
      rcases hF with ⟨hKm, _, _, O, hO, hclO, _, hC1, _⟩
      exact (ENNReal.continuous_ofReal.comp_continuousOn
        ((continuousOn_areaDensity_of_C1 g hO hC1).mono (subset_closure.trans hclO))).aemeasurable hKm
    have h1S : ∀ μ : Measure (Plane n M), μ S = ∫⁻ P, S.indicator (fun _ => (1 : ℝ≥0∞)) P ∂μ :=
      fun μ => (lintegral_indicator_one hS).symm
    rw [h1S,
      lintegral_map' ((measurable_const.indicator hS).aemeasurable)
        (htpK.mono_ac (withDensity_absolutelyContinuous _ _))]
    have hLK : ∫⁻ y, S.indicator (fun _ => (1 : ℝ≥0∞)) (tangentPlaneMap F y)
        ∂((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g F y)) =
        ∫⁻ y in K, ENNReal.ofReal (areaDensity g F y) *
          S.indicator (fun _ => (1 : ℝ≥0∞)) (tangentPlaneMap F y) :=
      lintegral_withDensity_eq_lintegral_mul₀ hρK
        ((measurable_const.indicator hS).comp_aemeasurable htpK)
    rw [hLK, hrest, lintegral_sum_measure]
    refine tsum_congr fun p => ?_
    have hρP : AEMeasurable (fun y => ENNReal.ofReal (areaDensity g F y)) (volume.restrict (P p)) :=
      hρK.mono_measure (Measure.restrict_mono (hPsub p) le_rfl)
    rw [h1S,
      lintegral_map' ((measurable_const.indicator hS).aemeasurable)
        ((htpP p).mono_ac (withDensity_absolutelyContinuous _ _))]
    exact (lintegral_withDensity_eq_lintegral_mul₀ hρP
      ((measurable_const.indicator hS).comp_aemeasurable (htpP p))).symm
  rw [hsum_pv h1piece A₁ (fun p => (hA₁_piece p).1) (fun _ => inter_subset_left) hA₁_disj hN₁_zero,
    hsum_pv h2piece (fun p => C p.1 p.2) (fun p => (hC_spec p.1 p.2).1.measurableSet)
      (fun p => (hC_spec p.1 p.2).2.trans inter_subset_left) hC_disj_prod hN₂_zero]
  congr 1
  funext p
  exact hpiece_eq p

/-- On the intersection of the carriers of two rectifiable representations, their varifolds agree. -/
theorem rectRep_varifold_restrict_inter (g : SymTensor n M) (R₁ R₂ : RectRep m M) :
    (R₁.restrict R₂.carrier R₂.measurableSet_carrier).varifold g =
      (R₂.restrict R₁.carrier R₁.measurableSet_carrier).varifold g := by
  have hsplit : ∀ (R A : RectRep m M),
      (R.restrict A.carrier A.measurableSet_carrier).varifold g =
        Measure.sum fun p : ℕ × ℕ =>
          pieceVarifold g (R.F p.1) (R.K p.1 ∩ R.F p.1 ⁻¹' (A.F p.2 '' A.K p.2)) := by
    intro R A
    ext S hS
    rw [RectRep.varifold, Measure.sum_apply _ hS, Measure.sum_apply _ hS, ENNReal.tsum_prod']
    refine tsum_congr fun i => ?_
    have hdisj : Pairwise fun j₁ j₂ : ℕ =>
        Disjoint (Plane.pt ⁻¹' (A.F j₁ '' A.K j₁) : Set (Plane n M))
          (Plane.pt ⁻¹' (A.F j₂ '' A.K j₂)) :=
      fun j₁ j₂ hne => (A.disjoint hne).preimage Plane.pt
    have hA_eq : A.carrier = ⋃ j, A.F j '' A.K j := rfl
    have h1 : (pieceVarifold g (R.F i) (R.K i ∩ R.F i ⁻¹' A.carrier)) S =
        ((pieceVarifold g (R.F i) (R.K i)).restrict (Plane.pt ⁻¹' A.carrier)) S := by
      rw [pieceVarifold_restrict_pt g (R.piece i) A.measurableSet_carrier]
    change (pieceVarifold g (R.F i) (R.K i ∩ R.F i ⁻¹' A.carrier)) S = _
    rw [h1, Measure.restrict_apply hS, hA_eq, preimage_iUnion, inter_iUnion,
      measure_iUnion (fun j₁ j₂ hne => (hdisj hne).mono inter_subset_right inter_subset_right)
        (fun j => hS.inter (by
          let Am := canonicalAmbient M
          have h1c : Continuous (fun P : Plane n M => Am.e.1 P.pt) :=
            continuous_fst.comp (continuous_planeEmbed Am)
          have h3c : Continuous (fun P : Plane n M => Am.ρ (Am.e.1 P.pt)) :=
            Am.smooth.continuousOn.comp_continuous h1c fun P => Am.subset_O (Am.range_subset ⟨P.pt, rfl⟩)
          have hpt : Continuous (Plane.pt : Plane n M → M) := by simpa [Am.retract] using h3c
          exact hpt.measurable (A.piece j).2.1))]
    refine tsum_congr fun j => ?_
    rw [← Measure.restrict_apply hS, pieceVarifold_restrict_pt g (R.piece i) (A.piece j).2.1]
  rw [hsplit R₁ R₂, hsplit R₂ R₁]
  ext S hS
  rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS, ENNReal.tsum_prod', ENNReal.tsum_prod',
    ENNReal.tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  dsimp only
  have him : R₁.F i '' (R₁.K i ∩ R₁.F i ⁻¹' (R₂.F j '' R₂.K j)) =
      R₂.F j '' (R₂.K j ∩ R₂.F j ⁻¹' (R₁.F i '' R₁.K i)) := by
    rw [image_inter_preimage, image_inter_preimage, inter_comm]
  rw [pieceVarifold_eq_of_image_eq g ((R₁.piece i).inter_preimage (R₂.piece j).2.1)
    ((R₂.piece j).inter_preimage (R₁.piece i).2.1) him]

namespace RectRep

/-- The interleaved pieces have disjoint images and finite total mass. -/
theorem symmDiff_properties (R₁ R₂ : RectRep m M) :
  let A := R₁.restrict R₂.carrierᶜ R₂.measurableSet_carrier.compl
  let B := R₂.restrict R₁.carrierᶜ R₁.measurableSet_carrier.compl
  let F := fun j : ℕ => if j % 2 = 0 then A.F (j / 2) else B.F (j / 2)
  let K := fun j : ℕ => if j % 2 = 0 then A.K (j / 2) else B.K (j / 2)
  (Pairwise fun i j => Disjoint (F i '' K i) (F j '' K j)) ∧
    ∀ g ∈ Met n M, (Measure.sum fun j => pieceVarifold g (F j) (K j)) univ ≠ ⊤ := by
  intro A B F K
  dsimp only [F, K]
  constructor
  · intro i j hij
    by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0 <;> simp only [hi, hj, ↓reduceIte]
    · exact A.disjoint (by omega)
    · rw [Set.disjoint_left]
      rintro x ⟨y, ⟨hyK, hyc⟩, rfl⟩ ⟨z, ⟨hzK, _⟩, hEq⟩
      dsimp only [A, B, RectRep.restrict] at hEq
      exact hyc (by rw [← hEq]; exact mem_iUnion.2 ⟨j / 2, z, hzK, rfl⟩)
    · rw [Set.disjoint_left]
      rintro x ⟨y, ⟨hyK, _⟩, rfl⟩ ⟨z, ⟨hzK, hzc⟩, hEq⟩
      dsimp only [A, B, RectRep.restrict] at hEq
      exact hzc (by rw [hEq]; exact mem_iUnion.2 ⟨i / 2, y, hyK, rfl⟩)
    · exact B.disjoint (by omega)
  · intro g hg
    have hsplit : (Measure.sum fun j =>
        pieceVarifold g (if j % 2 = 0 then A.F (j / 2) else B.F (j / 2))
          (if j % 2 = 0 then A.K (j / 2) else B.K (j / 2))) univ =
        A.varifold g univ + B.varifold g univ := by
      rw [Measure.sum_apply _ MeasurableSet.univ, ← tsum_even_add_odd_ennreal,
        varifold, varifold, Measure.sum_apply _ MeasurableSet.univ,
        Measure.sum_apply _ MeasurableSet.univ]
      congr 1
      · refine tsum_congr fun i => ?_
        have h1 : (2 * i) % 2 = 0 := by omega
        have h2 : (2 * i) / 2 = i := by omega
        simp [h1, h2]
      · refine tsum_congr fun i => ?_
        have h2 : (2 * i + 1) / 2 = i := by omega
        simp [h2]
    rw [hsplit]
    exact ENNReal.add_ne_top.2 ⟨A.finite g hg, B.finite g hg⟩

/-- Symmetric difference `R₁ Δ R₂` of two disjoint `m`-rectifiable representations, constructed
by interleaving `R₁ ⌞ R₂.carrierᶜ` and `R₂ ⌞ R₁.carrierᶜ`. -/
def symmDiff (R₁ R₂ : RectRep m M) : RectRep m M :=
  let A := R₁.restrict R₂.carrierᶜ R₂.measurableSet_carrier.compl
  let B := R₂.restrict R₁.carrierᶜ R₁.measurableSet_carrier.compl
  { F := fun j => if j % 2 = 0 then A.F (j / 2) else B.F (j / 2)
    K := fun j => if j % 2 = 0 then A.K (j / 2) else B.K (j / 2)
    piece := fun j => by
      split_ifs
      · exact A.piece (j / 2)
      · exact B.piece (j / 2)
    disjoint := (symmDiff_properties R₁ R₂).1
    finite := (symmDiff_properties R₁ R₂).2 }

theorem varifold_symmDiff (g : SymTensor n M) (R₁ R₂ : RectRep m M) :
    (R₁.symmDiff R₂).varifold g =
      (R₁.restrict R₂.carrierᶜ R₂.measurableSet_carrier.compl).varifold g +
      (R₂.restrict R₁.carrierᶜ R₁.measurableSet_carrier.compl).varifold g := by
  ext S hS
  rw [Measure.add_apply, varifold, Measure.sum_apply _ hS, ← tsum_even_add_odd_ennreal,
    varifold, varifold, Measure.sum_apply _ hS, Measure.sum_apply _ hS]
  congr 1
  · refine tsum_congr fun i => ?_
    have h1 : (2 * i) % 2 = 0 := by omega
    have h2 : (2 * i) / 2 = i := by omega
    simp [symmDiff, h1, h2]
  · refine tsum_congr fun i => ?_
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp [symmDiff, h2]

theorem symmDiff_equiv {R₁ R₁' R₂ R₂' : RectRep m M}
    (h₁ : R₁.Equiv R₁') (h₂ : R₂.Equiv R₂') :
    (R₁.symmDiff R₂).Equiv (R₁'.symmDiff R₂') := by
  intro g hg
  rw [varifold_symmDiff, varifold_symmDiff]
  have hcancel : ∀ (A B B' : RectRep m M), B.Equiv B' →
      (A.restrict B.carrierᶜ B.measurableSet_carrier.compl).varifold g =
      (A.restrict B'.carrierᶜ B'.measurableSet_carrier.compl).varifold g := by
    intro A B B' hBB'
    have hinter : (A.restrict B.carrier B.measurableSet_carrier).varifold g =
        (A.restrict B'.carrier B'.measurableSet_carrier).varifold g := by
      rw [rectRep_varifold_restrict_inter g A B, varifold_restrict, hBB' g hg,
        ← varifold_restrict (hB := A.measurableSet_carrier),
        ← rectRep_varifold_restrict_inter g A B']
    ext S hS
    have hsplitB := congrArg (fun μ : Measure (Plane n M) => μ S)
      (A.varifold_split g B.measurableSet_carrier)
    have hsplitB' := congrArg (fun μ : Measure (Plane n M) => μ S)
      (A.varifold_split g B'.measurableSet_carrier)
    simp only [Measure.add_apply] at hsplitB hsplitB'
    have hfin : (A.restrict B.carrier B.measurableSet_carrier).varifold g S ≠ ⊤ :=
      ne_top_of_le_ne_top ((A.restrict B.carrier B.measurableSet_carrier).finite g hg)
        (measure_mono (subset_univ S))
    have hEq : (A.restrict B.carrier B.measurableSet_carrier).varifold g S +
        (A.restrict B.carrierᶜ B.measurableSet_carrier.compl).varifold g S =
        (A.restrict B.carrier B.measurableSet_carrier).varifold g S +
        (A.restrict B'.carrierᶜ B'.measurableSet_carrier.compl).varifold g S := by
      rw [← hsplitB, hsplitB', hinter]
    exact (ENNReal.add_right_inj hfin).1 hEq
  have hleft : (R₁.restrict R₂.carrierᶜ R₂.measurableSet_carrier.compl).varifold g =
      (R₁'.restrict R₂'.carrierᶜ R₂'.measurableSet_carrier.compl).varifold g := by
    rw [hcancel R₁ R₂ R₂' h₂, varifold_restrict, h₁ g hg,
      ← varifold_restrict (hB := R₂'.measurableSet_carrier.compl)]
  have hright : (R₂.restrict R₁.carrierᶜ R₁.measurableSet_carrier.compl).varifold g =
      (R₂'.restrict R₁'.carrierᶜ R₁'.measurableSet_carrier.compl).varifold g := by
    rw [hcancel R₂ R₁ R₁' h₁, varifold_restrict, h₂ g hg,
      ← varifold_restrict (hB := R₁'.measurableSet_carrier.compl)]
  rw [hleft, hright]

/-- **Equation (5)** on rectifiable representations:
`\mathbf F(|R₁|_g, |R₂|_g) ≤ \mathbf M_g(R₁ Δ R₂)`. -/
theorem pittsDist_le_mass_symmDiff (g : SymTensor n M) (hg : g ∈ Met n M)
    (R₁ R₂ : RectRep m M) :
    pittsDist (R₁.varifold g) (R₂.varifold g) ≤ ((R₁.symmDiff R₂).mass g).toReal := by
  let U := (R₁.restrict R₂.carrier R₂.measurableSet_carrier).varifold g
  let V := (R₁.restrict R₂.carrierᶜ R₂.measurableSet_carrier.compl).varifold g
  let W := (R₂.restrict R₁.carrierᶜ R₁.measurableSet_carrier.compl).varifold g
  have hR₁ : R₁.varifold g = U + V := R₁.varifold_split g R₂.measurableSet_carrier
  have hR₂ : R₂.varifold g = U + W := by
    rw [R₂.varifold_split g R₁.measurableSet_carrier, ← rectRep_varifold_restrict_inter g R₁ R₂]
  have hU : U univ ≠ ⊤ := (R₁.restrict R₂.carrier R₂.measurableSet_carrier).finite g hg
  have hV : V univ ≠ ⊤ := (R₁.restrict R₂.carrierᶜ R₂.measurableSet_carrier.compl).finite g hg
  have hW : W univ ≠ ⊤ := (R₂.restrict R₁.carrierᶜ R₁.measurableSet_carrier.compl).finite g hg
  have hmass : ((R₁.symmDiff R₂).mass g).toReal = V.real univ + W.real univ := by
    rw [mass, varifold_symmDiff, Measure.add_apply, ENNReal.toReal_add hV hW]
    rfl
  rw [hR₁, hR₂, hmass]
  exact pittsDist_add_left_le hU hV hW

end RectRep

end MinimalEquidistribution
