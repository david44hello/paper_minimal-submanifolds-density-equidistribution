/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Paper.Thm16Lock
public import DistinctAreas.Equidistribution.Density

/-!
# Examples for the definitions

We construct a concrete, kernel-checked closed connected smooth `2`-manifold
(`S² = Metric.sphere (0 : Eu 3) 1`), a concrete smooth Riemannian metric `g₀ ∈ Met 2 S²`, a
smooth path `t ↦ g₀ + t • g₀` of metrics on `(-1/2, 1/2)` satisfying `HasPathDeriv`, a nonempty
`3`-dimensional cubical complex `X ⊆ [0, 1]^3`, and a verification of equation `(5)`
(`\mathbf F(|S|_g, |T|_g) ≤ \mathbf M_g(S - T)`) on `S²`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace MinimalEquidistribution.Witness

open DistinctAreas

variable {n : ℕ}

/-- The unit `2`-sphere `S² ⊂ ℝ³` as a closed smooth `2`-manifold. -/
noncomputable def sphere2 : ClosedManifold 2 where
  carrier := Metric.sphere (0 : Eu 3) 1
  top := inferInstance
  charts := inferInstance
  smooth := by
    have : IsManifold (𝓡 2) ω (Metric.sphere (0 : Eu 3) 1) := inferInstance
    exact IsManifold.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  compact := inferInstance
  hausdorff := inferInstance
  nonempty := ⟨⟨EuclideanSpace.single (0 : Fin 3) 1, by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]
    simp⟩⟩

/-- `S²` is connected. -/
theorem connectedSpace_sphere2 : ConnectedSpace sphere2 := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (Eu 3) := by
    have hfin : Module.finrank ℝ (Eu 3) = 3 := by simp
    have hr := Module.finrank_eq_rank ℝ (Eu 3)
    rw [hfin] at hr
    rw [← hr]
    norm_num
  have h1 : IsConnected (Metric.sphere (0 : Eu 3) 1) :=
    isConnected_sphere hrank (0 : Eu 3) zero_le_one
  exact isConnected_iff_connectedSpace.1 h1

set_option synthInstance.maxHeartbeats 400000 in
/-- Every closed smooth `n`-manifold admits a Riemannian metric `g ∈ Met n M`, constructed by
patching local Euclidean inner products with a smooth partition of unity. -/
theorem exists_mem_Met (M : ClosedManifold n) : ∃ g : SymTensor n M, g ∈ Met n M := by
  let BilF : M → Type := fun x => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ
  let t : ∀ x : M, Set (BilF x) := fun x =>
    {b | (∀ v w, b v w = b w v) ∧ ∀ v : TangentSpace (𝓡 n) x, v ≠ 0 → 0 < b v v}
  have ht : ∀ x, Convex ℝ (t x) := by
    rintro x b ⟨hb1, hb2⟩ c ⟨hc1, hc2⟩ α β hα hβ hαβ
    refine ⟨fun v w => ?_, fun v hv => ?_⟩
    · change α * b v w + β * c v w = α * b w v + β * c w v
      rw [hb1, hc1]
    · change 0 < α * b v v + β * c v v
      have hbv := hb2 v hv
      have hcv := hc2 v hv
      rcases hα.eq_or_lt with rfl | hαp
      · have hβ1 : β = 1 := by linarith
        rw [zero_mul, zero_add, hβ1, one_mul]
        exact hcv
      · exact add_pos_of_pos_of_nonneg (mul_pos hαp hbv) (mul_nonneg hβ hcv.le)
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 n) (n := (⊤ : ℕ∞))
    (F_fiber := Eu n →L[ℝ] Eu n →L[ℝ] ℝ) BilF t ht fun p => by
      refine ⟨(chartAt (Eu n) p).source,
        (chartAt (Eu n) p).open_source.mem_nhds (mem_chart_source _ p),
        Density.constSection p (innerSL ℝ (E := Eu n)), Density.contMDiffOn_constSection p _,
        fun x hx => ?_⟩
      refine ⟨fun v w => ?_, fun v hv => ?_⟩
      · obtain ⟨v, rfl⟩ := (chartD_bijective p x hx).2 v
        obtain ⟨w, rfl⟩ := (chartD_bijective p x hx).2 w
        rw [Density.constSection_apply hx, Density.constSection_apply hx]
        exact real_inner_comm (F := Eu n) _ _
      · obtain ⟨w, rfl⟩ := (chartD_bijective p x hx).2 v
        have hw : w ≠ 0 := fun h => hv (by rw [h]; exact map_zero _)
        rw [Density.constSection_apply hx]
        exact real_inner_self_pos.2 hw
  exact ⟨⟨s, fun x => (hs x).1⟩, fun x => (hs x).2⟩

/-- A concrete smooth Riemannian metric on any closed `n`-manifold. -/
noncomputable def defaultMetric (M : ClosedManifold n) : SymTensor n M :=
  (exists_mem_Met M).choose

theorem defaultMetric_mem_Met (M : ClosedManifold n) : defaultMetric M ∈ Met n M :=
  (exists_mem_Met M).choose_spec

/-- The concrete unit `3`-cube `[0, 1]^3` as a `CubicalComplex 3 1` (dimension `N = 2(2-1)·1 + 1 = 3`). -/
def unitCube3 : CubicalComplex 3 1 where
  pos := le_rfl
  cells := Finset.univ
  face_closed := fun _ _ => Finset.mem_univ _

theorem unitCube3_vertices_card : unitCube3.vertices.card = 8 := by
  decide

/-- The geometric realization of `unitCube3` is literally `[0, 1]^3`. -/
theorem unitCube3_carrier :
    unitCube3.carrier = {x : Fin 3 → ℝ | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
  ext x
  simp only [CubicalComplex.carrier, unitCube3, Finset.mem_univ, iUnion_true, mem_iUnion,
    cubeCell, mem_ofPred_eq]
  constructor
  · rintro ⟨α, hα⟩ i
    have hi := hα i
    have hlt : (α i).1 < 3 := (α i).2
    have hcases : (α i).1 = 0 ∨ (α i).1 = 1 ∨ (α i).1 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · simp only [coordCell, h0, Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.cast_zero,
        Nat.cast_one, div_one, mem_singleton_iff] at hi
      rw [hi]; exact ⟨le_rfl, zero_le_one⟩
    · simp only [coordCell, h1] at hi
      norm_num at hi
      exact hi
    · simp only [coordCell, h2] at hi
      norm_num at hi
      rw [hi]; exact ⟨zero_le_one, le_rfl⟩
  · intro hx
    refine ⟨fun _ => (1 : Fin 3), fun i => ?_⟩
    simp only [coordCell]
    norm_num
    exact hx i

/-- The scaling path `t ↦ (1 + t) • g₀` on `(-1/2, 1/2)` is a smooth path of metrics through `g₀`
with `HasPathDeriv`. -/
theorem scalingPath_witness (M : ClosedManifold n) :
    let g₀ := defaultMetric M
    let γ : ℝ → SymTensor n M := fun t => g₀ + t • g₀
    let γ' : ℝ → SymTensor n M := fun _ => g₀
    HasPathDeriv γ γ' ∧ (∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), γ t ∈ Met n M) := by
  intro g₀ γ γ'
  refine ⟨hasPathDeriv_line g₀ g₀, fun t ht x v hv => ?_⟩
  have hpos : 0 < g₀.1 x v v := defaultMetric_mem_Met M x v hv
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hval : (γ t).1 x v v = (1 + t) * g₀.1 x v v := by
    change g₀.1 x v v + t * g₀.1 x v v = (1 + t) * g₀.1 x v v
    ring
  rw [hval]
  exact mul_pos h1t hpos

/-- Non-vacuous check of equation `(5)` on `S²` for any two mod-2 integral `1`-cycles. -/
theorem eq_5_on_sphere2 (S T : Mod2Cycle 1 sphere2) :
    pittsDist (S.varifold (defaultMetric sphere2) (defaultMetric_mem_Met sphere2))
      (T.varifold (defaultMetric sphere2) (defaultMetric_mem_Met sphere2)) ≤
      ((S.1 - T.1).mass (defaultMetric sphere2) (defaultMetric_mem_Met sphere2)).toReal :=
  Mod2Cycle.pittsDist_varifold_le_mass_sub (defaultMetric sphere2)
    (defaultMetric_mem_Met sphere2) S T

end MinimalEquidistribution.Witness
