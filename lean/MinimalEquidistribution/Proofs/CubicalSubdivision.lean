/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.CycleAlgebra

/-!
# Cubical Subdivisions, Product with `[0, 1]`, and Flat Homotopy Algebra

We prove the cubical-complex geometry needed for Proposition 4.2 and Theorem 1.6:
* **`CubicalComplex.isCompact_carrier`:** `|X|` is compact in `Fin N → ℝ`.
* **`CubicalComplex.subdivide`:** uniform `k`-fold subdivision `X.subdivide k hk` of level `k * L`
  preserving `|X.subdivide k hk| = |X|`.
* **`CubicalComplex.prodInterval`:** product complex `Y × [0, 1]_L` in `[0, 1]^{N + 1}` with
  carrier `|Y| × [0, 1]`.
* **`CubicalComplex.isCubeFace_of_dist_lt`**, **`exists_vertex_near`**, **`card_vertices_of_cell_le`**:
  local vertex incidence and `2^N` vertex count per cell.
* **`IsMassContinuous.exists_subdivide_osc_le`:** uniform mass oscillation `≤ η` on a fine
  subdivision of `X`.
* **`IsFlatHomotopic.refl` / `symm` / `trans`:** equivalence relation on flat-continuous maps.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Compactness and cell diameter of cubical complexes -/

namespace CubicalComplex

variable {N L : ℕ}

theorem isCompact_coordCell (L : ℕ) (c : Fin (2 * L + 1)) : IsCompact (coordCell L c) := by
  unfold coordCell
  split_ifs
  · exact isCompact_singleton
  · exact isCompact_Icc

theorem isCompact_cubeCell (α : Fin N → Fin (2 * L + 1)) : IsCompact (cubeCell α) := by
  have hEq : cubeCell α = Set.pi univ (fun i => coordCell L (α i)) := by
    ext x; simp [cubeCell]
  rw [hEq]
  exact isCompact_univ_pi fun i => isCompact_coordCell L (α i)

theorem isCompact_carrier (X : CubicalComplex N L) : IsCompact X.carrier :=
  X.cells.isCompact_biUnion fun α _ => isCompact_cubeCell α

theorem coordCell_dist_le {L : ℕ} (hL : 1 ≤ L) (c : Fin (2 * L + 1))
    {a b : ℝ} (ha : a ∈ coordCell L c) (hb : b ∈ coordCell L c) :
    |a - b| ≤ 1 / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  unfold coordCell at ha hb
  split_ifs at ha hb
  · rw [mem_singleton_iff] at ha hb
    rw [ha, hb, sub_self, abs_zero]
    positivity
  · rw [mem_Icc] at ha hb
    have hdiff : ((c.1 / 2 + 1 : ℕ) : ℝ) / (L : ℝ) - ((c.1 / 2 : ℕ) : ℝ) / (L : ℝ) = 1 / (L : ℝ) := by
      push_cast; ring
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

theorem dist_le_inv_of_mem_cubeCell {L : ℕ} (hL : 1 ≤ L) {α : Fin N → Fin (2 * L + 1)}
    {x y : Fin N → ℝ} (hx : x ∈ cubeCell α) (hy : y ∈ cubeCell α) :
    dist x y ≤ 1 / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  exact coordCell_dist_le hL (α i) (hx i) (hy i)

/-! ### Uniform `k`-fold cubical subdivision -/

/-- The uniform `k`-fold subdivision of a cubical complex `X` of level `L` into a cubical complex
of level `k * L`, consisting of all level-`(k * L)` cells geometrically contained in some cell of `X`. -/
noncomputable def subdivide (X : CubicalComplex N L) (k : ℕ) (hk : 1 ≤ k) :
    CubicalComplex N (k * L) where
  pos := Nat.mul_pos hk X.pos
  cells := by
    classical
    exact Finset.univ.filter fun β => ∃ α ∈ X.cells, cubeCell β ⊆ cubeCell α
  face_closed := by
    classical
    intro β γ hβ hface
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    rcases hβ with ⟨α, hα, hsub⟩
    exact ⟨α, hα, (cubeCell_subset_of_isCubeFace (Nat.mul_pos hk X.pos) hface).trans hsub⟩

theorem subdivide_cell_subset {X : CubicalComplex N L} {k : ℕ} (hk : 1 ≤ k)
    {β : Fin N → Fin (2 * (k * L) + 1)} (hβ : β ∈ (X.subdivide k hk).cells) :
    ∃ α ∈ X.cells, cubeCell β ⊆ cubeCell α := by
  classical
  simpa [subdivide] using hβ

theorem carrier_subdivide (X : CubicalComplex N L) (k : ℕ) (hk : 1 ≤ k) :
    (X.subdivide k hk).carrier = X.carrier := by
  classical
  ext x
  simp only [carrier, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨β, hβ, hxβ⟩
    obtain ⟨α, hα, hsub⟩ := subdivide_cell_subset hk hβ
    exact ⟨α, hα, hsub hxβ⟩
  · rintro ⟨α, hα, hxα⟩
    have hL1 : 1 ≤ L := X.pos
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkLpos : (0 : ℝ) < ((k * L : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hk X.pos)
    -- Choose coordinate cell `β i` at level `k * L` containing `x i` inside `coordCell L (α i)`!
    have hcoord : ∀ i : Fin N, ∃ c : Fin (2 * (k * L) + 1),
        x i ∈ coordCell (k * L) c ∧ coordCell (k * L) c ⊆ coordCell L (α i) := by
      intro i
      have hxi := hxα i
      by_cases heven : (α i).1 % 2 = 0
      · let p : ℕ := (α i).1 / 2
        have hα_lt : (α i).1 < 2 * L + 1 := (α i).2
        have hp_le : p ≤ L := by omega
        have hlt : 2 * (k * p) < 2 * (k * L) + 1 := by
          have : k * p ≤ k * L := Nat.mul_le_mul_left k hp_le
          omega
        let c : Fin (2 * (k * L) + 1) := ⟨2 * (k * p), hlt⟩
        have hce : c.1 % 2 = 0 := by simp [c]
        have hcd : c.1 / 2 = k * p := by simp [c]
        have hval : ((k * p : ℕ) : ℝ) / ((k * L : ℕ) : ℝ) = (p : ℝ) / (L : ℝ) := by
          push_cast; field_simp [hkpos.ne', hLpos.ne']
        have hEq : coordCell (k * L) c = coordCell L (α i) := by
          simp only [coordCell, hce, heven, ↓reduceIte, hcd, p, hval]
        exact ⟨c, hEq.symm ▸ hxi, hEq.le⟩
      · have hodd : (α i).1 % 2 = 1 := by omega
        let p : ℕ := (α i).1 / 2
        have hα_lt : (α i).1 < 2 * L + 1 := (α i).2
        have hp_lt : p < L := by omega
        simp only [coordCell, heven, ↓reduceIte, mem_Icc] at hxi
        have hr_ex : ∃ r : ℕ, r < k ∧
            (((k * p + r : ℕ) : ℝ) / ((k * L : ℕ) : ℝ) ≤ x i ∧
             x i ≤ (((k * p + r + 1 : ℕ) : ℝ) / ((k * L : ℕ) : ℝ))) := by
          let t : ℝ := x i * ((k * L : ℕ) : ℝ) - ((k * p : ℕ) : ℝ)
          have ht0 : 0 ≤ t := by
            have h1 : (p : ℝ) / (L : ℝ) * ((k * L : ℕ) : ℝ) ≤ x i * ((k * L : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hxi.1 hkLpos.le
            have h2 : (p : ℝ) / (L : ℝ) * ((k * L : ℕ) : ℝ) = ((k * p : ℕ) : ℝ) := by
              push_cast; field_simp [hLpos.ne']
            linarith
          have htk : t ≤ (k : ℝ) := by
            have h1 : x i * ((k * L : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) / (L : ℝ) * ((k * L : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hxi.2 hkLpos.le
            have h2 : ((p + 1 : ℕ) : ℝ) / (L : ℝ) * ((k * L : ℕ) : ℝ) = ((k * p : ℕ) : ℝ) + (k : ℝ) := by
              push_cast; field_simp [hLpos.ne']
            linarith
          let r : ℕ := min (k - 1) ⌊t⌋₊
          have hr_lt : r < k := by omega
          refine ⟨r, hr_lt, ?_, ?_⟩
          · rw [div_le_iff₀ hkLpos]
            have hfl : (r : ℝ) ≤ t :=
              (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le ht0)
            have ht_def : t = x i * ((k * L : ℕ) : ℝ) - ((k * p : ℕ) : ℝ) := rfl
            push_cast at ht_def ⊢
            linarith
          · rw [le_div_iff₀ hkLpos]
            by_cases hfl_lt : ⌊t⌋₊ < k
            · have hr_eq : r = ⌊t⌋₊ := min_eq_right (by omega)
              have hlt' : t < ((⌊t⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one t
              have ht_def : t = x i * ((k * L : ℕ) : ℝ) - ((k * p : ℕ) : ℝ) := rfl
              rw [hr_eq]; push_cast at ht_def ⊢; linarith
            · have hr_eq : r = k - 1 := min_eq_left (by omega)
              have hr1 : (r : ℝ) + 1 = (k : ℝ) := by
                rw [hr_eq]; exact_mod_cast (by omega : k - 1 + 1 = k)
              have ht_def : t = x i * ((k * L : ℕ) : ℝ) - ((k * p : ℕ) : ℝ) := rfl
              push_cast at ht_def ⊢
              linarith
        obtain ⟨r, hr_lt, hrl, hru⟩ := hr_ex
        have hlt : 2 * (k * p + r) + 1 < 2 * (k * L) + 1 := by
          have : k * p + r < k * L := by nlinarith
          omega
        let c : Fin (2 * (k * L) + 1) := ⟨2 * (k * p + r) + 1, hlt⟩
        have hc_odd : c.1 % 2 ≠ 0 := by simp [c]
        have hc_div : c.1 / 2 = k * p + r := by simp [c]; omega
        refine ⟨c, ?_, ?_⟩
        · simp only [coordCell, hc_odd, ↓reduceIte, mem_Icc, hc_div]
          exact ⟨hrl, hru⟩
        · intro y hy
          simp only [coordCell, hc_odd, heven, ↓reduceIte, mem_Icc, hc_div] at hy ⊢
          have hlow : (p : ℝ) / (L : ℝ) ≤ ((k * p + r : ℕ) : ℝ) / ((k * L : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ hLpos hkLpos]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
          have hhigh : ((k * p + r + 1 : ℕ) : ℝ) / ((k * L : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) / (L : ℝ) := by
            rw [div_le_div_iff₀ hkLpos hLpos]; push_cast
            have hr1 : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hr_lt
            nlinarith
          exact ⟨hlow.trans hy.1, hy.2.trans hhigh⟩
    choose β hβ_mem hβ_sub using hcoord
    refine ⟨β, ?_, fun i => hβ_mem i⟩
    simp only [subdivide, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨α, hα, fun y hy i => hβ_sub i (hy i)⟩

/-! ### Product cubical complex `Y × [0, 1]_L` -/

/-- The product cubical complex `Y × [0, 1]_L` in `[0, 1]^{N + 1}` at subdivision level `L`. -/
def prodInterval (Y : CubicalComplex N L) : CubicalComplex (N + 1) L where
  pos := Y.pos
  cells := Finset.univ.filter fun γ => (fun i : Fin N => γ i.castSucc) ∈ Y.cells
  face_closed := by
    intro γ γ' hγ hface
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
    exact Y.face_closed hγ fun i => hface i.castSucc

theorem coordCell_subset_Icc {L : ℕ} (hL : 1 ≤ L) (c : Fin (2 * L + 1)) :
    coordCell L c ⊆ Icc (0 : ℝ) 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  intro y hy
  unfold coordCell at hy
  split_ifs at hy with heven
  · rw [mem_singleton_iff] at hy
    rw [hy]
    refine ⟨by positivity, (div_le_one hLpos).2 ?_⟩
    exact_mod_cast (by omega : c.1 / 2 ≤ L)
  · rw [mem_Icc] at hy
    refine ⟨le_trans (by positivity) hy.1, hy.2.trans ((div_le_one hLpos).2 ?_)⟩
    exact_mod_cast (by omega : c.1 / 2 + 1 ≤ L)

theorem exists_coordCell_mem_Icc {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ c : Fin (2 * L + 1), t ∈ coordCell L c := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  let r : ℕ := min (L - 1) ⌊t * (L : ℝ)⌋₊
  have hr_lt : r < L := by omega
  let c : Fin (2 * L + 1) := ⟨2 * r + 1, by omega⟩
  have hc_odd : c.1 % 2 ≠ 0 := by simp [c]
  have hc_div : c.1 / 2 = r := by simp [c]; omega
  refine ⟨c, ?_⟩
  simp only [coordCell, hc_odd, ↓reduceIte, mem_Icc, hc_div]
  constructor
  · rw [div_le_iff₀ hLpos]
    exact (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg ht.1 hLpos.le))
  · rw [le_div_iff₀ hLpos]
    by_cases hfl : ⌊t * (L : ℝ)⌋₊ < L
    · have hr_eq : r = ⌊t * (L : ℝ)⌋₊ := min_eq_right (by omega)
      rw [hr_eq]; push_cast; linarith [Nat.lt_floor_add_one (t * (L : ℝ))]
    · have hr_eq : r = L - 1 := min_eq_left (by omega)
      have hr1 : ((r + 1 : ℕ) : ℝ) = (L : ℝ) := by
        rw [hr_eq]; exact_mod_cast (by omega : L - 1 + 1 = L)
      rw [hr1]; nlinarith [ht.2]

theorem mem_carrier_prodInterval_iff (Y : CubicalComplex N L) (z : Fin (N + 1) → ℝ) :
    z ∈ Y.prodInterval.carrier ↔
      (fun i : Fin N => z i.castSucc) ∈ Y.carrier ∧ z (Fin.last N) ∈ Icc (0 : ℝ) 1 := by
  simp only [carrier, prodInterval, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    exists_prop]
  constructor
  · rintro ⟨γ, hγ, hzγ⟩
    exact ⟨⟨fun i => γ i.castSucc, hγ, fun i => hzγ i.castSucc⟩,
      coordCell_subset_Icc Y.pos (γ (Fin.last N)) (hzγ (Fin.last N))⟩
  · rintro ⟨⟨α, hα, hzα⟩, ht⟩
    obtain ⟨c, hc⟩ := exists_coordCell_mem_Icc Y.pos ht
    let γ : Fin (N + 1) → Fin (2 * L + 1) := Fin.snoc α c
    refine ⟨γ, ?_, fun j => ?_⟩
    · have hcast : (fun i : Fin N => γ i.castSucc) = α := funext fun i => by simp [γ]
      rwa [hcast]
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [γ] using hc
      · simpa [γ] using hzα i

/-- Continuous inclusion `unitInterval × |Y| → |Y × [0, 1]_L|` given by `(τ, x) ↦ Fin.snoc x τ`. -/
def prodIntervalFromProd (Y : CubicalComplex N L) :
    C(unitInterval × Y.carrier, Y.prodInterval.carrier) :=
  ⟨fun p => ⟨Fin.snoc p.2.1 (p.1 : ℝ), (mem_carrier_prodInterval_iff Y _).2
    ⟨by simp [p.2.2], by simp [p.1.2]⟩⟩,
    Continuous.subtype_mk (continuous_pi fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have hEq : (fun p : unitInterval × Y.carrier =>
            Fin.snoc (α := fun _ : Fin (N + 1) => ℝ) p.2.1 (p.1 : ℝ) (Fin.last N)) =
            fun p => (p.1 : ℝ) := funext fun p => by simp
        rw [hEq]
        exact continuous_subtype_val.comp continuous_fst
      · have hEq : (fun p : unitInterval × Y.carrier =>
            Fin.snoc (α := fun _ : Fin (N + 1) => ℝ) p.2.1 (p.1 : ℝ) i.castSucc) =
            fun p => p.2.1 i := funext fun p => by simp
        rw [hEq]
        exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)) _⟩

/-- Projection `|Y × [0, 1]_L| → |Y|` dropping the last coordinate. -/
def prodIntervalProj (Y : CubicalComplex N L) (z : Y.prodInterval.carrier) : Y.carrier :=
  ⟨fun i => z.1 i.castSucc, ((mem_carrier_prodInterval_iff Y z.1).1 z.2).1⟩

/-- Time coordinate `|Y × [0, 1]_L| → unitInterval`. -/
def prodIntervalTime (Y : CubicalComplex N L) (z : Y.prodInterval.carrier) : unitInterval :=
  ⟨z.1 (Fin.last N), ((mem_carrier_prodInterval_iff Y z.1).1 z.2).2⟩

/-! ### Local vertex incidence, nearest vertex, and `2^N` vertex count -/

/-- If `x ∈ cubeCell α` and `v` is a vertex with `dist x (vertexPoint L v) < 1 / L`, then
`IsCubeFace v α`. -/
theorem isCubeFace_of_dist_lt {L : ℕ} (hL : 1 ≤ L) {α v : Fin N → Fin (2 * L + 1)}
    {x : Fin N → ℝ} (hx : x ∈ cubeCell α) (hv : isVertex v)
    (hdist : dist x (vertexPoint L v) < 1 / (L : ℝ)) : IsCubeFace v α := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  intro i
  have hdi : |x i - (((v i).1 / 2 : ℕ) : ℝ) / (L : ℝ)| < 1 / (L : ℝ) := by
    have h1 := (dist_le_pi_dist x (vertexPoint L v) i).trans_lt hdist
    rwa [Real.dist_eq] at h1
  have hxi := hx i
  have hvi := hv i
  unfold coordCell at hxi
  by_cases heven : (α i).1 % 2 = 0
  · simp only [heven, ↓reduceIte, mem_singleton_iff] at hxi
    rw [hxi, ← sub_div, abs_div, abs_of_pos hLpos, div_lt_div_iff_of_pos_right hLpos] at hdi
    have heq_div : (α i).1 / 2 = (v i).1 / 2 := by
      rw [abs_lt] at hdi
      have h1 : ((α i).1 / 2 : ℤ) - ((v i).1 / 2 : ℤ) < 1 := by exact_mod_cast hdi.2
      have h2 : -1 < ((α i).1 / 2 : ℤ) - ((v i).1 / 2 : ℤ) := by exact_mod_cast hdi.1
      omega
    left; exact Fin.ext (by omega)
  · simp only [heven, ↓reduceIte, mem_Icc] at hxi
    have hodd : (α i).1 % 2 = 1 := by omega
    rw [abs_lt] at hdi
    have hmul1 : (((v i).1 / 2 : ℕ) : ℝ) - 1 < x i * (L : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hdi.1 hLpos
      have h2 : -(1 / (L : ℝ)) * (L : ℝ) = -1 := by field_simp [hLpos.ne']
      have h3 : (x i - (((v i).1 / 2 : ℕ) : ℝ) / (L : ℝ)) * (L : ℝ) =
          x i * (L : ℝ) - (((v i).1 / 2 : ℕ) : ℝ) := by field_simp [hLpos.ne']
      linarith
    have hmul2 : x i * (L : ℝ) < (((v i).1 / 2 : ℕ) : ℝ) + 1 := by
      have h1 := mul_lt_mul_of_pos_right hdi.2 hLpos
      have h2 : (1 / (L : ℝ)) * (L : ℝ) = 1 := by field_simp [hLpos.ne']
      have h3 : (x i - (((v i).1 / 2 : ℕ) : ℝ) / (L : ℝ)) * (L : ℝ) =
          x i * (L : ℝ) - (((v i).1 / 2 : ℕ) : ℝ) := by field_simp [hLpos.ne']
      linarith
    have hx_lo : (((α i).1 / 2 : ℕ) : ℝ) ≤ x i * (L : ℝ) := by
      have := mul_le_mul_of_nonneg_right hxi.1 hLpos.le
      rwa [div_mul_cancel₀ _ hLpos.ne'] at this
    have hx_hi : x i * (L : ℝ) ≤ (((α i).1 / 2 + 1 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right hxi.2 hLpos.le
      rwa [div_mul_cancel₀ _ hLpos.ne'] at this
    have hlow_nat : (α i).1 / 2 < (v i).1 / 2 + 1 := by
      have : (((α i).1 / 2 : ℕ) : ℝ) < (((v i).1 / 2 + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hhi_nat : (v i).1 / 2 < (α i).1 / 2 + 2 := by
      have : (((v i).1 / 2 : ℕ) : ℝ) < (((α i).1 / 2 + 2 : ℕ) : ℝ) := by
        push_cast at hx_hi ⊢; linarith
      exact_mod_cast this
    right; exact ⟨hodd, by omega⟩

/-- Every point `x ∈ cubeCell α` (`α ∈ Y.cells`) has a vertex `v` of `α` within distance `1 / (2 L)`. -/
theorem exists_vertex_near {Y : CubicalComplex N L} {α : Fin N → Fin (2 * L + 1)}
    (hα : α ∈ Y.cells) {x : Fin N → ℝ} (hx : x ∈ cubeCell α) :
    ∃ v ∈ Y.vertices, IsCubeFace v α ∧ dist x (vertexPoint L v) ≤ 1 / (2 * (L : ℝ)) := by
  have hL1 : 1 ≤ L := Y.pos
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hcoord : ∀ i : Fin N, ∃ c : Fin (2 * L + 1), c.1 % 2 = 0 ∧
      (c = α i ∨ ((α i).1 % 2 = 1 ∧ (c.1 = (α i).1 - 1 ∨ c.1 = (α i).1 + 1))) ∧
      |x i - ((c.1 / 2 : ℕ) : ℝ) / (L : ℝ)| ≤ 1 / (2 * (L : ℝ)) := by
    intro i
    have hxi := hx i
    unfold coordCell at hxi
    by_cases heven : (α i).1 % 2 = 0
    · simp only [heven, ↓reduceIte, mem_singleton_iff] at hxi
      refine ⟨α i, heven, Or.inl rfl, ?_⟩
      rw [hxi, sub_self, abs_zero]; positivity
    · have hodd : (α i).1 % 2 = 1 := by omega
      simp only [heven, ↓reduceIte, mem_Icc] at hxi
      let p : ℕ := (α i).1 / 2
      by_cases hmid : x i ≤ ((p : ℝ) + 1 / 2) / (L : ℝ)
      · let c : Fin (2 * L + 1) := ⟨(α i).1 - 1, by omega⟩
        have hce : c.1 % 2 = 0 := by simp [c]; omega
        have hcd : c.1 / 2 = p := by simp [c, p]; omega
        refine ⟨c, hce, Or.inr ⟨hodd, Or.inl rfl⟩, ?_⟩
        rw [hcd, abs_le]
        have h1 : ((p : ℝ) + 1 / 2) / (L : ℝ) - (p : ℝ) / (L : ℝ) = 1 / (2 * (L : ℝ)) := by
          field_simp [hLpos.ne']; ring
        exact ⟨by linarith [show (0 : ℝ) ≤ 1 / (2 * (L : ℝ)) by positivity], by linarith⟩
      · push Not at hmid
        let c : Fin (2 * L + 1) := ⟨(α i).1 + 1, by omega⟩
        have hce : c.1 % 2 = 0 := by simp [c]; omega
        have hcd : c.1 / 2 = p + 1 := by simp [c, p]; omega
        refine ⟨c, hce, Or.inr ⟨hodd, Or.inr rfl⟩, ?_⟩
        rw [hcd, abs_le]
        have h1 : (((p + 1 : ℕ) : ℝ) / (L : ℝ)) - ((p : ℝ) + 1 / 2) / (L : ℝ) = 1 / (2 * (L : ℝ)) := by
          push_cast; field_simp [hLpos.ne']; ring
        exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / (2 * (L : ℝ)) by positivity]⟩
  choose v hv_even hv_face hv_dist using hcoord
  have hv_mem : v ∈ Y.vertices := Finset.mem_filter.2 ⟨Y.face_closed hα hv_face, hv_even⟩
  refine ⟨v, hv_mem, hv_face, ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  exact hv_dist i

open scoped Classical in
/-- Every cell `α` in `[0, 1]^N` has at most `2^N` vertices (`IsCubeFace v α ∧ isVertex v`). -/
theorem card_vertices_of_cell_le (Y : CubicalComplex N L) (α : Fin N → Fin (2 * L + 1)) :
    (Y.vertices.filter fun v => IsCubeFace v α).card ≤ 2 ^ N := by
  classical
  let φ : (Fin N → Fin (2 * L + 1)) → (Fin N → Bool) :=
    fun v i => decide ((v i).1 = (α i).1 + 1)
  have hinj : Set.InjOn φ (Y.vertices.filter fun v => IsCubeFace v α) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hv₁ hv₂
    funext i
    have hb : decide ((v₁ i).1 = (α i).1 + 1) = decide ((v₂ i).1 = (α i).1 + 1) := congrFun hEq i
    have h1 := hv₁.2 i
    have h2 := hv₂.2 i
    rcases h1 with h1 | ⟨hodd, h1 | h1⟩ <;> rcases h2 with h2 | ⟨_, h2 | h2⟩
    · rw [h1, h2]
    · have hv1e := (Finset.mem_filter.1 hv₁.1).2 i; rw [h1] at hv1e; omega
    · have hv1e := (Finset.mem_filter.1 hv₁.1).2 i; rw [h1] at hv1e; omega
    · have hv2e := (Finset.mem_filter.1 hv₂.1).2 i; rw [h2] at hv2e; omega
    · exact Fin.ext (by omega)
    · simp only [h2, decide_true, decide_eq_true_eq] at hb; omega
    · have hv2e := (Finset.mem_filter.1 hv₂.1).2 i; rw [h2] at hv2e; omega
    · simp only [h1, decide_true] at hb
      have : (v₂ i).1 = (α i).1 + 1 := of_decide_eq_true hb.symm
      omega
    · exact Fin.ext (by omega)
  have hle : (Y.vertices.filter fun v => IsCubeFace v α).card ≤
      (Finset.univ : Finset (Fin N → Bool)).card :=
    Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_pi, Fintype.card_bool] using hle

end CubicalComplex

/-! ### Uniform mass oscillation on fine subdivisions -/

/-- Any mass-continuous map `Φ : |X| → Mod2Cycle m M` has mass oscillation `≤ η` on every cell of
a sufficiently fine uniform subdivision `X.subdivide k hk`. -/
theorem IsMassContinuous.exists_subdivide_osc_le {N L : ℕ} {X : CubicalComplex N L}
    {g : SymTensor n M} {hg : g ∈ Met n M} {Φ : X.carrier → Mod2Cycle m M}
    (hΦ : IsMassContinuous g hg Φ) {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ) (hk : 1 ≤ k),
      ∀ α ∈ (X.subdivide k hk).cells, ∀ (x y : X.carrier),
        x.1 ∈ cubeCell α → y.1 ∈ cubeCell α →
        (((Φ x).1 - (Φ y).1).mass g hg).toReal ≤ η := by
  -- First prove uniform continuity for the mass pseudometric on compact `X.carrier`:
  have hunif : ∃ δ > 0, ∀ (x y : X.carrier), dist x.1 y.1 < δ →
      (((Φ x).1 - (Φ y).1).mass g hg).toReal < η := by
    -- Cover compact `X.carrier` by open balls `B(x₀, ρ_{x₀})` where mass distance from `Φ x₀` is `< η / 2`.
    have hloc : ∀ x₀ : X.carrier, ∃ ρ > 0, ∀ y : X.carrier, dist y.1 x₀.1 < ρ →
        (((Φ y).1 - (Φ x₀).1).mass g hg).toReal < η / 2 := fun x₀ => by
      have ht := hΦ x₀
      have hev : ∀ᶠ y in 𝓝 x₀, (((Φ y).1 - (Φ x₀).1).mass g hg).toReal < η / 2 := by
        have hlt := ht (Iio_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hη)))
        filter_upwards [hlt] with y hy
        have hne : ((Φ y).1 - (Φ x₀).1).mass g hg ≠ ⊤ := RectChain.mass_ne_top g hg _
        exact ENNReal.toReal_lt_of_lt_ofReal hy
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨ρ, hρ, hB⟩ := hev
      exact ⟨ρ, hρ, fun y hy => hB hy⟩
    choose ρ hρ hB using hloc
    have hcomp : IsCompact (univ : Set X.carrier) := isCompact_iff_isCompact_univ.1 X.isCompact_carrier
    obtain ⟨t, _, ht_cov⟩ := hcomp.elim_nhds_subcover
      (fun x₀ : X.carrier => Metric.ball x₀ (ρ x₀ / 2))
      (fun x₀ _ => Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos (hρ x₀))))
    by_cases ht_ne : t.Nonempty
    · let δ : ℝ := t.inf' ht_ne fun x₀ => ρ x₀ / 2
      have hδ : 0 < δ := (Finset.lt_inf'_iff ht_ne).2 fun x₀ _ => half_pos (hρ x₀)
      refine ⟨δ, hδ, fun x y hxy => ?_⟩
      have hcov := ht_cov (mem_univ x)
      simp only [mem_iUnion, exists_prop] at hcov
      obtain ⟨x₀, hx₀t, hxx₀⟩ := hcov
      have hδ_le : δ ≤ ρ x₀ / 2 := Finset.inf'_le (fun u => ρ u / 2) hx₀t
      have hx_lt : dist x.1 x₀.1 < ρ x₀ := lt_trans (Metric.mem_ball.1 hxx₀) (half_lt_self (hρ x₀))
      have hy_lt : dist y.1 x₀.1 < ρ x₀ := by
        have h1 : dist y.1 x₀.1 ≤ dist x.1 y.1 + dist x.1 x₀.1 := by
          rw [dist_comm x.1 y.1]; exact dist_triangle y.1 x.1 x₀.1
        have h2 : dist x.1 x₀.1 < ρ x₀ / 2 := Metric.mem_ball.1 hxx₀
        linarith
      have htri : (((Φ x).1 - (Φ y).1).mass g hg).toReal ≤
          (((Φ x).1 - (Φ x₀).1).mass g hg).toReal + (((Φ y).1 - (Φ x₀).1).mass g hg).toReal := by
        have hsub : (Φ x).1 - (Φ y).1 = ((Φ x).1 - (Φ x₀).1) + ((Φ y).1 - (Φ x₀).1) := by
          change (Φ x).1 + (Φ y).1 = ((Φ x).1 + (Φ x₀).1) + ((Φ y).1 + (Φ x₀).1)
          rw [add_assoc, ← add_assoc (Φ x₀).1, add_comm (Φ x₀).1 (Φ y).1, add_assoc (Φ y).1,
            RectChain.add_self, add_zero]
        rw [hsub]
        have hle := RectChain.mass_add_le g hg ((Φ x).1 - (Φ x₀).1) ((Φ y).1 - (Φ x₀).1)
        have hto := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨RectChain.mass_ne_top g hg _, RectChain.mass_ne_top g hg _⟩) hle
        rwa [ENNReal.toReal_add (RectChain.mass_ne_top g hg _) (RectChain.mass_ne_top g hg _)] at hto
      linarith [hB x₀ x hx_lt, hB x₀ y hy_lt]
    · rw [Finset.not_nonempty_iff_eq_empty] at ht_ne
      refine ⟨1, one_pos, fun x _ _ => ?_⟩
      have hcov := ht_cov (mem_univ x)
      simp [ht_ne] at hcov
  obtain ⟨δ, hδ, hosc⟩ := hunif
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  refine ⟨max k 1, le_max_right _ _, fun α hα x y hx hy => ?_⟩
  have hdist : dist x.1 y.1 < δ := by
    have h1 := CubicalComplex.dist_le_inv_of_mem_cubeCell (Nat.mul_pos (le_max_right k 1) X.pos) hx hy
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast X.pos
    have hk_le : (k : ℝ) ≤ ((max k 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left k 1
    have hprod_pos : (0 : ℝ) < ((max k 1 * L : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (le_max_right k 1) X.pos
    have hprod : 1 / δ < ((max k 1 * L : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc 1 / δ < (k : ℝ) := hk
        _ ≤ ((max k 1 : ℕ) : ℝ) := hk_le
        _ ≤ ((max k 1 : ℕ) : ℝ) * (L : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg (max k 1)) hL1
    have hinv : 1 / ((max k 1 * L : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hprod_pos]
      have h2 := (div_lt_iff₀ hδ).1 hprod
      linarith
    exact h1.trans_lt hinv
  exact (hosc x y hdist).le

/-! ### Equivalence relation properties of `IsFlatHomotopic` -/

namespace IsFlatHomotopic

theorem refl {X : Type*} [TopologicalSpace X] {Φ : X → Mod2Cycle m M} (hΦ : Continuous Φ) :
    IsFlatHomotopic Φ Φ :=
  ⟨⟨fun p => Φ p.2, hΦ.comp continuous_snd⟩, fun _ => rfl, fun _ => rfl⟩

theorem symm {X : Type*} [TopologicalSpace X] {Φ₁ Φ₂ : X → Mod2Cycle m M}
    (h : IsFlatHomotopic Φ₁ Φ₂) : IsFlatHomotopic Φ₂ Φ₁ := by
  rcases h with ⟨H, h0, h1⟩
  let rev : unitInterval → unitInterval := fun t => ⟨1 - (t : ℝ), ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
  have hrev : Continuous rev :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  refine ⟨⟨fun p => H (rev p.1, p.2), H.continuous.comp (hrev.comp continuous_fst |>.prodMk continuous_snd)⟩,
    fun x => ?_, fun x => ?_⟩
  · have : rev 0 = 1 := Subtype.ext (by simp [rev])
    change H (rev 0, x) = Φ₂ x
    rw [this, h1]
  · have : rev 1 = 0 := Subtype.ext (by simp [rev])
    change H (rev 1, x) = Φ₁ x
    rw [this, h0]

theorem trans {X : Type*} [TopologicalSpace X] {Φ₁ Φ₂ Φ₃ : X → Mod2Cycle m M}
    (h₁₂ : IsFlatHomotopic Φ₁ Φ₂) (h₂₃ : IsFlatHomotopic Φ₂ Φ₃) :
    IsFlatHomotopic Φ₁ Φ₃ := by
  rcases h₁₂ with ⟨H₁, h₁0, h₁1⟩
  rcases h₂₃ with ⟨H₂, h₂0, h₂1⟩
  let fL : unitInterval → unitInterval := fun t =>
    ⟨min 1 (2 * (t : ℝ)), ⟨le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩⟩
  let fR : unitInterval → unitInterval := fun t =>
    ⟨max 0 (2 * (t : ℝ) - 1), ⟨le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩⟩
  have hfL : Continuous fL :=
    Continuous.subtype_mk (continuous_const.min (continuous_const.mul continuous_subtype_val)) _
  have hfR : Continuous fR :=
    Continuous.subtype_mk (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)) _
  let Hfun : unitInterval × X → Mod2Cycle m M := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then H₁ (fL p.1, p.2) else H₂ (fR p.1, p.2)
  have hH_cont : Continuous Hfun := by
    let s₁ : Set (unitInterval × X) := {p | (p.1 : ℝ) ≤ 1 / 2}
    let s₂ : Set (unitInterval × X) := {p | 1 / 2 ≤ (p.1 : ℝ)}
    have hs₁ : IsClosed s₁ := isClosed_Iic.preimage (continuous_subtype_val.comp continuous_fst)
    have hs₂ : IsClosed s₂ := isClosed_Ici.preimage (continuous_subtype_val.comp continuous_fst)
    have hcov : s₁ ∪ s₂ = univ := by ext p; simp [s₁, s₂, le_total]
    have hc₁ : ContinuousOn Hfun s₁ := by
      refine (H₁.continuous.comp (hfL.comp continuous_fst |>.prodMk continuous_snd)).continuousOn.congr ?_
      intro p hp
      have hle : (p.1 : ℝ) ≤ 1 / 2 := hp
      simp only [Hfun, hle, ↓reduceIte, Function.comp_apply]
    have hc₂ : ContinuousOn Hfun s₂ := by
      refine (H₂.continuous.comp (hfR.comp continuous_fst |>.prodMk continuous_snd)).continuousOn.congr ?_
      intro p hp
      dsimp only [Hfun, Function.comp_apply]
      split_ifs with hle
      · have heq : (p.1 : ℝ) = 1 / 2 := le_antisymm hle hp
        have hL1 : fL p.1 = 1 := Subtype.ext (by
          change min (1 : ℝ) (2 * (p.1 : ℝ)) = (1 : ℝ)
          rw [heq]; norm_num)
        have hR0 : fR p.1 = 0 := Subtype.ext (by
          change max (0 : ℝ) (2 * (p.1 : ℝ) - 1) = (0 : ℝ)
          rw [heq]; norm_num)
        rw [hL1, hR0, h₁1, h₂0]
      · rfl
    rw [← continuousOn_univ, ← hcov]
    exact hc₁.union_of_isClosed hc₂ hs₁ hs₂
  refine ⟨⟨Hfun, hH_cont⟩, fun x => ?_, fun x => ?_⟩
  · have h0 : fL 0 = 0 := Subtype.ext (by change min (1 : ℝ) (2 * (0 : ℝ)) = (0 : ℝ); norm_num)
    change Hfun (0, x) = Φ₁ x
    have hle0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by change (0 : ℝ) ≤ 1 / 2; norm_num
    simp only [Hfun, hle0, ↓reduceIte, h0, h₁0]
  · have h1 : fR 1 = 1 := Subtype.ext (by change max (0 : ℝ) (2 * (1 : ℝ) - 1) = (1 : ℝ); norm_num)
    change Hfun (1, x) = Φ₃ x
    have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by change ¬ ((1 : ℝ) ≤ 1 / 2); norm_num
    simp only [Hfun, hnot, ↓reduceIte, h1, h₂1]

end IsFlatHomotopic

end MinimalEquidistribution
