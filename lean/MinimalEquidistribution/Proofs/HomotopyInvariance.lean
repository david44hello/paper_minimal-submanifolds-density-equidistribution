/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Proofs.Cohomology
public import MinimalEquidistribution.Proofs.CubicalSubdivision
public import MinimalEquidistribution.Proofs.LocalizedDeformation

/-!
# Homotopy Invariance of Singular `ℤ/2`-Cohomology and Preservation of `p`-Sweepouts

We prove:
1. **`isCoboundary_sub_of_homotopic`:** via the standard prism operator on `Δ^k × [0, 1]` over
   `ZMod 2`, homotopic continuous maps `f₀, f₁ : C(X, Y)` induce cohomologous pullbacks on every
   cocycle `c : SingularCochain Y d`.
2. **`hasNonzeroCupPow_of_homotopic`:** `HasNonzeroCupPow (cochainPullback f₀ c) p` is invariant
   under homotopy of `f₀`.
3. **`IsMassContinuous.bounded_and_noMassConcentration`:** when `m ≥ 1`, every mass-continuous map
   `Ψ : |X| → Mod2Cycle m M` from a compact cubical complex has bounded mass and no concentration
   of mass.
4. **`isMSweepout_of_flatHomotopic_massContinuous`:** any mass-continuous map `Ψ` flat-homotopic to
   a `p`-sweepout `Φ` lands in `ZeroCycleComp m M` and is itself a `p`-sweepout.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter

namespace MinimalEquidistribution

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Part 1: Standard `ZMod 2` prism operator and homotopy invariance of cohomology -/

section PrismOperator

/-- The `i`-th prism simplex `Δ^{k+1} → [0, 1] × Δ^k` (`i : Fin (k + 1)`):
time coordinate `τ_i(t) = ∑_{j > i} t_j`, simplex coordinate merges `t_i + t_{i+1}` at slot `i`. -/
def prismMap {k : ℕ} (i : Fin (k + 1)) (t : StdSimplex (k + 1)) : unitInterval × StdSimplex k :=
  let τ : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.1 < j.1), t.1 j
  have hτ0 : 0 ≤ τ := Finset.sum_nonneg fun j _ => t.2.1 j
  have hτ1 : τ ≤ 1 := by
    calc τ ≤ ∑ j : Fin (k + 2), t.1 j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => t.2.1 j
      _ = 1 := t.2.2
  let s : Fin (k + 1) → ℝ := fun l =>
    if hlt : l.1 < i.1 then t.1 ⟨l.1, by omega⟩
    else if heq : l.1 = i.1 then t.1 ⟨i.1, by omega⟩ + t.1 ⟨i.1 + 1, by omega⟩
    else t.1 ⟨l.1 + 1, by omega⟩
  have hs0 : ∀ l : Fin (k + 1), 0 ≤ s l := fun l => by
    dsimp only [s]; split_ifs
    · exact t.2.1 _
    · exact add_nonneg (t.2.1 _) (t.2.1 _)
    · exact t.2.1 _
  have hs1 : ∑ l : Fin (k + 1), s l = 1 := by
    rw [← t.2.2]
    let i₀ : Fin (k + 2) := ⟨i.1, by omega⟩
    let i₁ : Fin (k + 2) := ⟨i.1 + 1, by omega⟩
    have hi_ne : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp only [i₀, i₁] at this; omega
    have hL : ∑ l : Fin (k + 1), s l =
        s i + ∑ l ∈ Finset.univ.erase i, s l := (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hsi : s i = t.1 i₀ + t.1 i₁ := by simp [s, i₀, i₁]
    have hR : ∑ j : Fin (k + 2), t.1 j =
        (t.1 i₀ + t.1 i₁) + ∑ j ∈ (Finset.univ.erase i₀).erase i₁, t.1 j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hi_ne.symm, Finset.mem_univ i₁⟩)]
      ring
    rw [hL, hsi, hR]
    congr 1
    refine Finset.sum_nbij'
      (fun l : Fin (k + 1) => if h : l.1 < i.1 then (⟨l.1, by omega⟩ : Fin (k + 2)) else ⟨l.1 + 1, by omega⟩)
      (fun j : Fin (k + 2) => if h : j.1 < i.1 then (⟨j.1, by omega⟩ : Fin (k + 1)) else ⟨j.1 - 1, by omega⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro l hl
      have hne : l ≠ i := Finset.ne_of_mem_erase hl
      have hval : l.1 ≠ i.1 := fun h => hne (Fin.ext h)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, i₀, i₁]
      split_ifs <;> dsimp only <;> omega
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, i₀, i₁] at hj ⊢
      split_ifs <;> dsimp only <;> omega
    · intro l hl
      have hne : l.1 ≠ i.1 := fun h => Finset.ne_of_mem_erase hl (Fin.ext h)
      ext
      by_cases hlt : l.1 < i.1
      · simp [hlt]
      · have hnot : ¬ l.1 + 1 < i.1 := by omega
        simp [hlt, hnot]
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, i₀, i₁] at hj
      ext; split_ifs <;> dsimp only at * <;> omega
    · intro l hl
      have hne : l.1 ≠ i.1 := fun h => Finset.ne_of_mem_erase hl (Fin.ext h)
      dsimp only [s]; split_ifs <;> first | rfl | omega
  (⟨τ, hτ0, hτ1⟩, ⟨s, hs0, hs1⟩)

theorem continuous_prismMap {k : ℕ} (i : Fin (k + 1)) : Continuous (prismMap i) := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk (continuous_pi fun l => ?_) _)
  · exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val
  · split_ifs
    · exact (continuous_apply _).comp continuous_subtype_val
    · exact ((continuous_apply _).comp continuous_subtype_val).add
        ((continuous_apply _).comp continuous_subtype_val)
    · exact (continuous_apply _).comp continuous_subtype_val

private theorem fin_succAbove_val {m : ℕ} (r : Fin (m + 1)) (j : Fin m) :
    (r.succAbove j).1 = if j.1 < r.1 then j.1 else j.1 + 1 := by
  by_cases h : j.castSucc < r
  · have hlt : j.1 < r.1 := h
    rw [Fin.succAbove_of_castSucc_lt r j h, ite_eq_left hlt]; rfl
  · have hle : r ≤ j.castSucc := not_lt.1 h
    have hnot : ¬ j.1 < r.1 := fun hlt => h hlt
    rw [Fin.succAbove_of_le_castSucc r j hle, ite_eq_right hnot]; rfl

/-- The prism cochain operator `P_H : C^{d+1}(Y; ℤ/2) → C^d(X; ℤ/2)` for a homotopy
`H : C(unitInterval × X, Y)`. -/
def prismOp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X, Y)) {d : ℕ} (c : SingularCochain Y (d + 1)) : SingularCochain X d :=
  fun σ => ∑ i : Fin (d + 1), c ⟨fun t => H ((prismMap i t).1, σ (prismMap i t).2),
    H.continuous.comp ((continuous_fst.comp (continuous_prismMap i)).prodMk
      (σ.continuous.comp (continuous_snd.comp (continuous_prismMap i))))⟩

/-- Key face identities of `prismMap i ∘ simplexFace r` (for `i : Fin (k + 1)` and `r : Fin (k + 2)`):
1. `r = i`: time is `∑_{j ≥ i} t_j`, simplex is `t`.
2. `r = i + 1`: time is `∑_{j > i} t_j`, simplex is `t`.
3. `r < i`: equals `(Prod.map id (simplexFace r)) (prismMap ⟨i-1, _⟩ t)`.
4. `r > i + 1`: equals `(Prod.map id (simplexFace ⟨r-1, _⟩)) (prismMap ⟨i, _⟩ t)`. -/
private theorem prismMap_comp_face_diag_left {k : ℕ} (i : Fin (k + 1)) (t : StdSimplex k) :
    prismMap i (simplexFace ⟨i.1, by omega⟩ t) =
      (⟨∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i.1 ≤ j.1), t.1 j,
        Finset.sum_nonneg fun j _ => t.2.1 j,
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => t.2.1 j).trans t.2.2.le⟩, t) := by
  ext
  · change ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.1 < j.1),
        (simplexFace ⟨i.1, by omega⟩ t).1 j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i.1 ≤ j.1), t.1 j
    refine Finset.sum_nbij' (fun j : Fin (k + 2) => ⟨j.1 - 1, by omega⟩)
      (fun j : Fin (k + 1) => ⟨j.1 + 1, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; ext; dsimp; omega
    · intro j _; ext; dsimp
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hsucc : (⟨i.1, by omega⟩ : Fin (k + 2)).succAbove ⟨j.1 - 1, by omega⟩ = j := by
        ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
      conv_lhs => rw [← hsucc]
      simp [simplexFace]
  · rename_i l
    change (if hlt : l.1 < i.1 then (simplexFace ⟨i.1, by omega⟩ t).1 ⟨l.1, by omega⟩
      else if heq : l.1 = i.1 then (simplexFace ⟨i.1, by omega⟩ t).1 ⟨i.1, by omega⟩ +
        (simplexFace ⟨i.1, by omega⟩ t).1 ⟨i.1 + 1, by omega⟩
      else (simplexFace ⟨i.1, by omega⟩ t).1 ⟨l.1 + 1, by omega⟩) = t.1 l
    split_ifs with hlt heq
    · have hsucc : (⟨i.1, by omega⟩ : Fin (k + 2)).succAbove l = ⟨l.1, by omega⟩ := by
        ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
      rw [← hsucc]; simp [simplexFace]
    · have h0 : (simplexFace ⟨i.1, by omega⟩ t).1 ⟨i.1, by omega⟩ = 0 := by simp [simplexFace]
      have hsucc : (⟨i.1, by omega⟩ : Fin (k + 2)).succAbove l = ⟨i.1 + 1, by omega⟩ := by
        ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
      rw [h0, zero_add, ← hsucc]; simp [simplexFace]
    · have hsucc : (⟨i.1, by omega⟩ : Fin (k + 2)).succAbove l = ⟨l.1 + 1, by omega⟩ := by
        ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
      rw [← hsucc]; simp [simplexFace]

private theorem prismMap_comp_face_diag_right {k : ℕ} (i : Fin (k + 1)) (t : StdSimplex k) :
    prismMap i (simplexFace ⟨i.1 + 1, by omega⟩ t) =
      (⟨∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i.1 < j.1), t.1 j,
        Finset.sum_nonneg fun j _ => t.2.1 j,
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => t.2.1 j).trans t.2.2.le⟩, t) := by
  ext
  · change ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.1 < j.1),
        (simplexFace ⟨i.1 + 1, by omega⟩ t).1 j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i.1 < j.1), t.1 j
    -- Drop the `j = i + 1` term (which is `0`)!
    let r : Fin (k + 2) := ⟨i.1 + 1, by omega⟩
    have hr_mem : r ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.1 < j.1) := by simp [r]
    rw [← Finset.add_sum_erase _ _ hr_mem]
    have h0 : (simplexFace r t).1 r = 0 := by simp [simplexFace]
    rw [h0, zero_add]
    refine Finset.sum_nbij' (fun j : Fin (k + 2) => ⟨j.1 - 1, by omega⟩)
      (fun j : Fin (k + 1) => ⟨j.1 + 1, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.ext_iff, r] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.ext_iff, r] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.ext_iff, r] at hj; ext; dsimp; omega
    · intro j _; ext; dsimp
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, r] at hj
      have hsucc : r.succAbove ⟨j.1 - 1, by omega⟩ = j := by
        ext; rw [fin_succAbove_val]; dsimp only [r]; split_ifs <;> omega
      conv_lhs => rw [← hsucc]
      simp [simplexFace, r]
  · rename_i l
    change (if hlt : l.1 < i.1 then (simplexFace ⟨i.1 + 1, by omega⟩ t).1 ⟨l.1, by omega⟩
      else if heq : l.1 = i.1 then (simplexFace ⟨i.1 + 1, by omega⟩ t).1 ⟨i.1, by omega⟩ +
        (simplexFace ⟨i.1 + 1, by omega⟩ t).1 ⟨i.1 + 1, by omega⟩
      else (simplexFace ⟨i.1 + 1, by omega⟩ t).1 ⟨l.1 + 1, by omega⟩) = t.1 l
    split_ifs with hlt heq
    · have hsucc : (⟨i.1 + 1, by omega⟩ : Fin (k + 2)).succAbove l = ⟨l.1, by omega⟩ := by
        ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
      rw [← hsucc]; simp [simplexFace]
    · have h0 : (simplexFace ⟨i.1 + 1, by omega⟩ t).1 ⟨i.1 + 1, by omega⟩ = 0 := by simp [simplexFace]
      have hsucc : (⟨i.1 + 1, by omega⟩ : Fin (k + 2)).succAbove l = ⟨i.1, by omega⟩ := by
        ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
      rw [h0, add_zero, ← hsucc]; simp [simplexFace]
    · have hsucc : (⟨i.1 + 1, by omega⟩ : Fin (k + 2)).succAbove l = ⟨l.1 + 1, by omega⟩ := by
        ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
      rw [← hsucc]; simp [simplexFace]

private theorem prismMap_comp_face_lt {k : ℕ} {i : Fin (k + 2)} {r : Fin (k + 3)}
    (hlt : r.1 < i.1) (t : StdSimplex (k + 1)) :
    prismMap i (simplexFace r t) =
      ((prismMap ⟨i.1 - 1, by omega⟩ t).1, simplexFace ⟨r.1, by omega⟩ (prismMap ⟨i.1 - 1, by omega⟩ t).2) := by
  ext
  · change ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 3) => i.1 < j.1), (simplexFace r t).1 j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.1 - 1 < j.1), t.1 j
    refine Finset.sum_nbij' (fun j : Fin (k + 3) => ⟨j.1 - 1, by omega⟩)
      (fun j : Fin (k + 2) => ⟨j.1 + 1, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; ext; dsimp; omega
    · intro j _; ext; dsimp
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hsucc : r.succAbove ⟨j.1 - 1, by omega⟩ = j := by
        ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
      conv_lhs => rw [← hsucc]
      simp [simplexFace]
  · rename_i l
    change (if h1 : l.1 < i.1 then (simplexFace r t).1 ⟨l.1, by omega⟩
      else if h2 : l.1 = i.1 then (simplexFace r t).1 ⟨i.1, by omega⟩ + (simplexFace r t).1 ⟨i.1 + 1, by omega⟩
      else (simplexFace r t).1 ⟨l.1 + 1, by omega⟩) =
      (simplexFace ⟨r.1, by omega⟩ (prismMap ⟨i.1 - 1, by omega⟩ t).2).1 l
    by_cases hlr : l.1 = r.1
    · have hlt_i : l.1 < i.1 := by omega
      simp only [hlt_i, ↓reduceDIte]
      have hEq_r : (⟨l.1, by omega⟩ : Fin (k + 3)) = r := Fin.ext hlr
      have hEq_l : l = ⟨r.1, by omega⟩ := Fin.ext hlr
      rw [hEq_r, hEq_l]; simp [simplexFace]
    · by_cases hlr' : l.1 < r.1
      · have hlt_i : l.1 < i.1 := by omega
        have hlt_im : l.1 < i.1 - 1 := by omega
        simp only [hlt_i, ↓reduceDIte]
        have hs1 : r.succAbove ⟨l.1, by omega⟩ = ⟨l.1, by omega⟩ := by
          ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
        have hs2 : (⟨r.1, by omega⟩ : Fin (k + 2)).succAbove ⟨l.1, by omega⟩ = l := by
          ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
        conv_lhs => rw [← hs1]
        conv_rhs => rw [← hs2]
        simp [simplexFace, prismMap, hlt_im]
      · have hgt_r : r.1 < l.1 := by omega
        have hs2 : (⟨r.1, by omega⟩ : Fin (k + 2)).succAbove ⟨l.1 - 1, by omega⟩ = l := by
          ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
        conv_rhs => rw [← hs2]
        simp only [simplexFace, Fin.insertNth_apply_succAbove]
        split_ifs with h1 h2
        · have hlt_im : l.1 - 1 < i.1 - 1 := by omega
          have hs1 : r.succAbove ⟨l.1 - 1, by omega⟩ = ⟨l.1, by omega⟩ := by
            ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
          rw [← hs1]; simp [prismMap, hlt_im]
        · have heq_im : l.1 - 1 = i.1 - 1 := by omega
          have hs1a : r.succAbove ⟨i.1 - 1, by omega⟩ = ⟨i.1, by omega⟩ := by
            ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
          have hs1b : r.succAbove ⟨i.1 - 1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := by
            ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
          rw [← hs1a, ← hs1b]; simp [prismMap, heq_im]
        · have hnot1 : ¬ (l.1 - 1 < i.1 - 1) := by omega
          have hnot2 : ¬ (l.1 - 1 = i.1 - 1) := by omega
          have hs1 : r.succAbove ⟨l.1 - 1 + 1, by omega⟩ = ⟨l.1 + 1, by omega⟩ := by
            ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
          rw [← hs1]; simp [prismMap, hnot1, hnot2]

private theorem prismMap_comp_face_gt {k : ℕ} {i : Fin (k + 2)} {r : Fin (k + 3)}
    (hgt : i.1 + 1 < r.1) (t : StdSimplex (k + 1)) :
    prismMap i (simplexFace r t) =
      ((prismMap ⟨i.1, by omega⟩ t).1, simplexFace ⟨r.1 - 1, by omega⟩ (prismMap ⟨i.1, by omega⟩ t).2) := by
  ext
  · change ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 3) => i.1 < j.1), (simplexFace r t).1 j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.1 < j.1), t.1 j
    have hr_mem : r ∈ Finset.univ.filter (fun j : Fin (k + 3) => i.1 < j.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← Finset.add_sum_erase _ _ hr_mem]
    have h0 : (simplexFace r t).1 r = 0 := by simp [simplexFace]
    rw [h0, zero_add]
    refine Finset.sum_nbij'
      (fun j : Fin (k + 3) => if h : j.1 < r.1 then (⟨j.1, by omega⟩ : Fin (k + 2)) else ⟨j.1 - 1, by omega⟩)
      (fun j : Fin (k + 2) => if h : j.1 < r.1 then (⟨j.1, by omega⟩ : Fin (k + 3)) else ⟨j.1 + 1, by omega⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.ext_iff] at hj ⊢; split_ifs <;> dsimp only <;> omega
    · intro j hj; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.ext_iff] at hj ⊢; split_ifs <;> dsimp only <;> omega
    · intro j hj; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.ext_iff] at hj; ext; split_ifs <;> dsimp only at * <;> omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      ext
      by_cases hlt : j.1 < r.1
      · simp [hlt]
      · have hnot : ¬ j.1 + 1 < r.1 := by omega
        simp [hlt, hnot]
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff] at hj
      have hsucc : r.succAbove (if h : j.1 < r.1 then (⟨j.1, by omega⟩ : Fin (k + 2)) else ⟨j.1 - 1, by omega⟩) = j := by
        ext; rw [fin_succAbove_val]; split_ifs <;> dsimp only at * <;> omega
      conv_lhs => rw [← hsucc]
      simp [simplexFace]
  · rename_i l
    change (if h1 : l.1 < i.1 then (simplexFace r t).1 ⟨l.1, by omega⟩
      else if h2 : l.1 = i.1 then (simplexFace r t).1 ⟨i.1, by omega⟩ + (simplexFace r t).1 ⟨i.1 + 1, by omega⟩
      else (simplexFace r t).1 ⟨l.1 + 1, by omega⟩) =
      (simplexFace ⟨r.1 - 1, by omega⟩ (prismMap ⟨i.1, by omega⟩ t).2).1 l
    by_cases hlr : l.1 = r.1 - 1
    · have hnot1 : ¬ l.1 < i.1 := by omega
      have hnot2 : ¬ l.1 = i.1 := by omega
      simp only [hnot1, hnot2, ↓reduceDIte]
      have hEq_r : (⟨l.1 + 1, by omega⟩ : Fin (k + 3)) = r := Fin.ext (by dsimp only; omega)
      have hEq_l : l = ⟨r.1 - 1, by omega⟩ := Fin.ext hlr
      rw [hEq_r, hEq_l]; simp [simplexFace]
    · by_cases hlr' : l.1 < r.1 - 1
      · have hs2 : (⟨r.1 - 1, by omega⟩ : Fin (k + 2)).succAbove ⟨l.1, by omega⟩ = l := by
          ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
        conv_rhs => rw [← hs2]
        simp only [simplexFace, Fin.insertNth_apply_succAbove]
        split_ifs with h1 h2
        · have hs1 : r.succAbove ⟨l.1, by omega⟩ = ⟨l.1, by omega⟩ := by
            ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
          rw [← hs1]; simp [prismMap, h1]
        · have hs1a : r.succAbove ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ := by
            ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
          have hs1b : r.succAbove ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := by
            ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
          rw [← hs1a, ← hs1b]; simp [prismMap, h2]
        · have hs1 : r.succAbove ⟨l.1 + 1, by omega⟩ = ⟨l.1 + 1, by omega⟩ := by
            ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
          rw [← hs1]; simp [prismMap, h1, h2]
      · have hnot1 : ¬ l.1 < i.1 := by omega
        have hnot2 : ¬ l.1 = i.1 := by omega
        have hnot1' : ¬ (l.1 - 1 < i.1) := by omega
        have hnot2' : ¬ (l.1 - 1 = i.1) := by omega
        simp only [hnot1, hnot2, ↓reduceDIte]
        have hs2 : (⟨r.1 - 1, by omega⟩ : Fin (k + 2)).succAbove ⟨l.1 - 1, by omega⟩ = l := by
          ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
        have hs1 : r.succAbove ⟨l.1 - 1 + 1, by omega⟩ = ⟨l.1 + 1, by omega⟩ := by
          ext; rw [fin_succAbove_val]; dsimp only; split_ifs <;> omega
        conv_lhs => rw [← hs1]
        conv_rhs => rw [← hs2]
        simp [simplexFace, prismMap, hnot1', hnot2']

set_option maxHeartbeats 600000 in
/-- **Homotopy invariance of singular `ℤ/2`-cohomology (degree `k + 1`):** if
`H : C(unitInterval × X, Y)` is a homotopy between `f₀ = H(0, ·)` and `f₁ = H(1, ·)`, then for
every cocycle `c` of degree `k + 1`, `cochainPullback f₁ c - cochainPullback f₀ c` is a coboundary! -/
theorem isCoboundary_sub_of_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X, Y)) {k : ℕ} {c : SingularCochain Y (k + 1)} (hc : IsCocycle c) :
    let f₀ : C(X, Y) := ⟨fun x => H (0, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let f₁ : C(X, Y) := ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    IsCoboundary (cochainPullback f₁ c - cochainPullback f₀ c) := by
  intro f₀ f₁
  refine ⟨prismOp H c, ?_⟩
  funext σ
  have hprism_id : coboundary (prismOp H c) σ +
      ∑ i : Fin (k + 2), coboundary c ⟨fun t => H ((prismMap i t).1, σ (prismMap i t).2),
        H.continuous.comp ((continuous_fst.comp (continuous_prismMap i)).prodMk
          (σ.continuous.comp (continuous_snd.comp (continuous_prismMap i))))⟩ =
      cochainPullback f₁ c σ + cochainPullback f₀ c σ := by
    let T : Fin (k + 2) → Fin (k + 3) → ZMod 2 := fun i r =>
      c ⟨fun t => H ((prismMap i (simplexFace r t)).1, σ (prismMap i (simplexFace r t)).2),
        H.continuous.comp ((continuous_fst.comp ((continuous_prismMap i).comp (continuous_simplexFace r))).prodMk
          (σ.continuous.comp (continuous_snd.comp ((continuous_prismMap i).comp (continuous_simplexFace r)))))⟩
    have hsec : ∑ i : Fin (k + 2), coboundary c ⟨fun t => H ((prismMap i t).1, σ (prismMap i t).2),
        H.continuous.comp ((continuous_fst.comp (continuous_prismMap i)).prodMk
          (σ.continuous.comp (continuous_snd.comp (continuous_prismMap i))))⟩ =
        ∑ i : Fin (k + 2), ∑ r : Fin (k + 3), T i r :=
      Finset.sum_congr rfl fun i _ => rfl
    rw [hsec]
    have hsplit_i : ∀ i : Fin (k + 2), ∑ r : Fin (k + 3), T i r =
        T i ⟨i.1, by omega⟩ + T i ⟨i.1 + 1, by omega⟩ +
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 3) => r.1 < i.1), T i r) +
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 3) => i.1 + 1 < r.1), T i r) := fun i => by
      let r₀ : Fin (k + 3) := ⟨i.1, by omega⟩
      let r₁ : Fin (k + 3) := ⟨i.1 + 1, by omega⟩
      have hr_ne : r₀ ≠ r₁ := by intro h; have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hr_ne.symm, Finset.mem_univ r₁⟩)]
      have hpart : (Finset.univ.erase r₀).erase r₁ =
          Finset.univ.filter (fun r : Fin (k + 3) => r.1 < i.1) ∪
          Finset.univ.filter (fun r : Fin (k + 3) => i.1 + 1 < r.1) := by
        ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, ne_eq, Fin.ext_iff, true_and]
        change (¬ r.1 = i.1 + 1 ∧ ¬ r.1 = i.1) ↔ (r.1 < i.1 ∨ i.1 + 1 < r.1); omega
      have hdisj : Disjoint (Finset.univ.filter (fun r : Fin (k + 3) => r.1 < i.1))
          (Finset.univ.filter (fun r : Fin (k + 3) => i.1 + 1 < r.1)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]; ring
    simp_rw [hsplit_i, Finset.sum_add_distrib]
    have hdiag : (∑ i : Fin (k + 2), T i ⟨i.1, by omega⟩) + (∑ i : Fin (k + 2), T i ⟨i.1 + 1, by omega⟩) =
        cochainPullback f₁ c σ + cochainPullback f₀ c σ := by
      have hstep_cancel : ∀ i : Fin (k + 1),
          T ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = T ⟨i.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ := fun i => by
        dsimp only [T]
        congr 1; ext t
        change H ((prismMap ⟨i.1, by omega⟩ (simplexFace ⟨i.1 + 1, by omega⟩ t)).1,
            σ (prismMap ⟨i.1, by omega⟩ (simplexFace ⟨i.1 + 1, by omega⟩ t)).2) =
          H ((prismMap ⟨i.1 + 1, by omega⟩ (simplexFace ⟨i.1 + 1, by omega⟩ t)).1,
            σ (prismMap ⟨i.1 + 1, by omega⟩ (simplexFace ⟨i.1 + 1, by omega⟩ t)).2)
        have h1 := prismMap_comp_face_diag_right ⟨i.1, by omega⟩ t
        have h2 := prismMap_comp_face_diag_left ⟨i.1 + 1, by omega⟩ t
        have hτ : (prismMap ⟨i.1, by omega⟩ (simplexFace ⟨i.1 + 1, by omega⟩ t)).1 =
            (prismMap ⟨i.1 + 1, by omega⟩ (simplexFace ⟨i.1 + 1, by omega⟩ t)).1 := by
          rw [h1, h2]
          apply Subtype.ext
          change ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.1 < j.1), t.1 j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => i.1 + 1 ≤ j.1), t.1 j
          rfl
        have hs : (prismMap ⟨i.1, by omega⟩ (simplexFace ⟨i.1 + 1, by omega⟩ t)).2 =
            (prismMap ⟨i.1 + 1, by omega⟩ (simplexFace ⟨i.1 + 1, by omega⟩ t)).2 := by
          rw [h1, h2]
        rw [hτ, hs]
      have h0_eq : T 0 0 = cochainPullback f₁ c σ := by
        dsimp only [T, cochainPullback, f₁]
        congr 1; ext t
        change H ((prismMap (0 : Fin (k + 2)) (simplexFace 0 t)).1,
            σ (prismMap (0 : Fin (k + 2)) (simplexFace 0 t)).2) = H (1, σ t)
        have h1 := prismMap_comp_face_diag_left (0 : Fin (k + 2)) t
        have h0fin : (⟨(0 : Fin (k + 2)).1, by omega⟩ : Fin (k + 3)) = 0 := rfl
        rw [h0fin] at h1
        have hτ : (prismMap (0 : Fin (k + 2)) (simplexFace 0 t)).1 = 1 := by
          rw [h1]; apply Subtype.ext
          change ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => 0 ≤ j.1), t.1 j = 1
          rw [Finset.filter_true_of_mem (fun j _ => Nat.zero_le _), t.2.2]
        have hs : (prismMap (0 : Fin (k + 2)) (simplexFace 0 t)).2 = t := by rw [h1]
        rw [hτ, hs]
      have hlast_eq : T ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ = cochainPullback f₀ c σ := by
        dsimp only [T, cochainPullback, f₀]
        congr 1; ext t
        change H ((prismMap ⟨k + 1, by omega⟩ (simplexFace ⟨k + 2, by omega⟩ t)).1,
            σ (prismMap ⟨k + 1, by omega⟩ (simplexFace ⟨k + 2, by omega⟩ t)).2) = H (0, σ t)
        have h1 := prismMap_comp_face_diag_right ⟨k + 1, by omega⟩ t
        have hτ : (prismMap ⟨k + 1, by omega⟩ (simplexFace ⟨k + 2, by omega⟩ t)).1 = 0 := by
          rw [h1]; apply Subtype.ext
          change ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 2) => k + 1 < j.1), t.1 j = 0
          rw [Finset.filter_false_of_mem (fun j _ => by omega), Finset.sum_empty]
        have hs : (prismMap ⟨k + 1, by omega⟩ (simplexFace ⟨k + 2, by omega⟩ t)).2 = t := by rw [h1]
        rw [hτ, hs]
      rw [Fin.sum_univ_succ (f := fun i : Fin (k + 2) => T i ⟨i.1, by omega⟩),
        Fin.sum_univ_castSucc (f := fun i : Fin (k + 2) => T i ⟨i.1 + 1, by omega⟩)]
      have hmatch : (∑ i : Fin (k + 1), T i.succ ⟨i.succ.1, by omega⟩) =
          ∑ i : Fin (k + 1), T i.castSucc ⟨i.castSucc.1 + 1, by omega⟩ :=
        Finset.sum_congr rfl fun i _ => (hstep_cancel i).symm
      rw [hmatch]
      have hz2 : ∀ a : ZMod 2, a + a = 0 := fun a => by fin_cases a <;> rfl
      have h0' : T (0 : Fin (k + 2)) ⟨(0 : Fin (k + 2)).1, by omega⟩ = cochainPullback f₁ c σ := h0_eq
      have hl' : T (Fin.last (k + 1)) ⟨(Fin.last (k + 1)).1 + 1, by omega⟩ = cochainPullback f₀ c σ := hlast_eq
      rw [h0', hl']
      set S_mid := ∑ i : Fin (k + 1), T i.castSucc ⟨i.castSucc.1 + 1, by omega⟩
      calc cochainPullback f₁ c σ + S_mid + (S_mid + cochainPullback f₀ c σ)
          = cochainPullback f₁ c σ + (S_mid + S_mid) + cochainPullback f₀ c σ := by ring
        _ = cochainPullback f₁ c σ + cochainPullback f₀ c σ := by rw [hz2, add_zero]
    have hoff : (∑ i : Fin (k + 2), ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 3) => r.1 < i.1), T i r) +
        (∑ i : Fin (k + 2), ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 3) => i.1 + 1 < r.1), T i r) =
        coboundary (prismOp H c) σ := by
      let U : Fin (k + 2) → Fin (k + 1) → ZMod 2 := fun r i =>
        c ⟨fun t => H ((prismMap i t).1, σ (simplexFace r (prismMap i t).2)),
          H.continuous.comp ((continuous_fst.comp (continuous_prismMap i)).prodMk
            ((σ.continuous.comp (continuous_simplexFace r)).comp (continuous_snd.comp (continuous_prismMap i))))⟩
      have hcob_eq : coboundary (prismOp H c) σ = ∑ r : Fin (k + 2), ∑ i : Fin (k + 1), U r i :=
        Finset.sum_congr rfl fun r _ => rfl
      rw [hcob_eq, Finset.sum_comm]
      have hsplit_U : ∀ i : Fin (k + 1), ∑ r : Fin (k + 2), U r i =
          (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) => r.1 ≤ i.1), U r i) +
          (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) => i.1 < r.1), U r i) := fun i => by
        rw [← Finset.sum_union]
        · congr 1; ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
        · rw [Finset.disjoint_left]; intro r h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      simp_rw [hsplit_U, Finset.sum_add_distrib]
      congr 1
      · rw [Fin.sum_univ_succ]
        have h0_empty : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 3) => r.1 < (0 : Fin (k + 2)).1), T 0 r = 0 := by
          rw [Finset.filter_false_of_mem (fun r _ => by simp), Finset.sum_empty]
        rw [h0_empty, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_nbij'
          (fun r : Fin (k + 3) => if h : r.1 < k + 2 then (⟨r.1, h⟩ : Fin (k + 2)) else 0)
          (fun r : Fin (k + 2) => (⟨r.1, by omega⟩ : Fin (k + 3))) ?_ ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          have hlt : r.1 < k + 2 := by simp at hr; omega
          simp only [hlt, ↓reduceDIte, Fin.val_mk]; simp at hr; omega
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; simp; omega
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hlt : r.1 < k + 2 := by simp at hr; omega
          ext; simp [hlt]
        · intro r _; ext; simp [r.isLt]
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hlt : r.1 < k + 2 := by simp at hr; omega
          simp only [hlt, ↓reduceDIte]
          dsimp only [T, U]; congr 1; ext t
          change H ((prismMap i.succ (simplexFace r t)).1, σ (prismMap i.succ (simplexFace r t)).2) =
            H ((prismMap i t).1, σ (simplexFace ⟨r.1, hlt⟩ (prismMap i t).2))
          have h1 := prismMap_comp_face_lt (i := i.succ) (r := r) hr t
          have hidx : (⟨i.succ.1 - 1, by omega⟩ : Fin (k + 1)) = i := Fin.ext (by simp)
          rw [h1, hidx]
      · rw [Fin.sum_univ_castSucc]
        have hlast_empty : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 3) => (Fin.last (k + 1)).1 + 1 < r.1),
            T (Fin.last (k + 1)) r = 0 := by
          rw [Finset.filter_false_of_mem (fun r _ => by simp; omega), Finset.sum_empty]
        rw [hlast_empty, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_nbij'
          (fun r : Fin (k + 3) => (⟨r.1 - 1, by omega⟩ : Fin (k + 2)))
          (fun r : Fin (k + 2) => (⟨r.1 + 1, by omega⟩ : Fin (k + 3))) ?_ ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; simp at hr; omega
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; simp; omega
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; ext; dsimp; simp at hr; omega
        · intro r _; ext; dsimp
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          dsimp only [T, U]; congr 1; ext t
          change H ((prismMap i.castSucc (simplexFace r t)).1, σ (prismMap i.castSucc (simplexFace r t)).2) =
            H ((prismMap i t).1, σ (simplexFace ⟨r.1 - 1, by omega⟩ (prismMap i t).2))
          have h1 := prismMap_comp_face_gt (i := i.castSucc) (r := r) hr t
          have hidx : (⟨i.castSucc.1, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
          rw [h1, hidx]
    have hz2 : ∀ a : ZMod 2, a + a = 0 := fun a => by fin_cases a <;> rfl
    rw [add_assoc ((∑ x : Fin (k + 2), T x ⟨x.1, by omega⟩) + ∑ x : Fin (k + 2), T x ⟨x.1 + 1, by omega⟩), hdiag, hoff]
    calc coboundary (prismOp H c) σ + (cochainPullback f₁ c σ + cochainPullback f₀ c σ + coboundary (prismOp H c) σ)
        = (coboundary (prismOp H c) σ + coboundary (prismOp H c) σ) +
            (cochainPullback f₁ c σ + cochainPullback f₀ c σ) := by ring
      _ = cochainPullback f₁ c σ + cochainPullback f₀ c σ := by rw [hz2, zero_add]
  have hzero_coc : ∑ i : Fin (k + 2), coboundary c ⟨fun t => H ((prismMap i t).1, σ (prismMap i t).2),
      H.continuous.comp ((continuous_fst.comp (continuous_prismMap i)).prodMk
        (σ.continuous.comp (continuous_snd.comp (continuous_prismMap i))))⟩ = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hc]; rfl
  rw [hzero_coc, add_zero] at hprism_id
  have hsub_eq : ∀ a b : ZMod 2, a - b = a + b := fun a b => by fin_cases a <;> fin_cases b <;> rfl
  change coboundary (prismOp H c) σ = cochainPullback f₁ c σ - cochainPullback f₀ c σ
  rw [hsub_eq, hprism_id]

private theorem isCoboundary_zero {X : Type*} [TopologicalSpace X] (n : ℕ) :
    IsCoboundary (0 : SingularCochain X n) := by
  cases n with
  | zero => rfl
  | succ k => exact ⟨0, by funext σ; change ∑ _i : Fin (k + 2), (0 : ZMod 2) = 0; simp⟩

private theorem isCoboundary_add {X : Type*} [TopologicalSpace X] {n : ℕ}
    {c₁ c₂ : SingularCochain X n} (h₁ : IsCoboundary c₁) (h₂ : IsCoboundary c₂) :
    IsCoboundary (c₁ + c₂) := by
  cases n with
  | zero => change c₁ + c₂ = 0; rw [h₁, h₂, add_zero]
  | succ k =>
    rcases h₁ with ⟨b₁, hb₁⟩
    rcases h₂ with ⟨b₂, hb₂⟩
    refine ⟨b₁ + b₂, ?_⟩
    funext σ
    change coboundary (b₁ + b₂) σ = c₁ σ + c₂ σ
    rw [← hb₁, ← hb₂]
    simp only [coboundary]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => rfl

/-- Cup-power nonvanishing is invariant under homotopy of continuous maps (for `d ≥ 1`). -/
theorem hasNonzeroCupPow_of_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X, Y)) {d : ℕ} (hd : 1 ≤ d) {c : SingularCochain Y d} (hc : IsCocycle c)
    (p : ℕ) :
    let f₀ : C(X, Y) := ⟨fun x => H (0, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let f₁ : C(X, Y) := ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    HasNonzeroCupPow (cochainPullback f₀ c) p → HasNonzeroCupPow (cochainPullback f₁ c) p := by
  intro f₀ f₁ h0
  have hcob_diff : IsCoboundary (cochainPullback f₁ c - cochainPullback f₀ c) := by
    cases d with
    | zero => omega
    | succ k => exact isCoboundary_sub_of_homotopic H hc
  have hc₀ : IsCocycle (cochainPullback f₀ c) := by
    change coboundary (cochainPullback f₀ c) = 0
    rw [← cochainPullback_coboundary, hc]; rfl
  have hc₁ : IsCocycle (cochainPullback f₁ c) := by
    change coboundary (cochainPullback f₁ c) = 0
    rw [← cochainPullback_coboundary, hc]; rfl
  -- By induction on `p`, `cochainCupPow (f₁^* c) p - cochainCupPow (f₀^* c) p` is a coboundary!
  have hpow_diff : ∀ q : ℕ, IsCoboundary (cochainCupPow (cochainPullback f₁ c) q -
      cochainCupPow (cochainPullback f₀ c) q) := by
    intro q
    induction q with
    | zero =>
      have hzero : cochainCupPow (cochainPullback f₁ c) 0 - cochainCupPow (cochainPullback f₀ c) 0 = 0 := by
        funext σ
        change (1 : ZMod 2) - 1 = 0
        rfl
      rw [hzero]
      exact isCoboundary_zero _
    | succ q ih =>
      have h1 : IsCoboundary (cochainCup (cochainCupPow (cochainPullback f₁ c) q)
          (cochainPullback f₁ c - cochainPullback f₀ c)) :=
        isCoboundary_cup_right (isCocycle_cupPow hc₁ q) hcob_diff
      have h2 : IsCoboundary (cochainCup
          (cochainCupPow (cochainPullback f₁ c) q - cochainCupPow (cochainPullback f₀ c) q)
          (cochainPullback f₀ c)) :=
        isCoboundary_cup_left ih hc₀
      have hsum := isCoboundary_add h1 h2
      have hEq : cochainCup (cochainCupPow (cochainPullback f₁ c) q)
            (cochainPullback f₁ c - cochainPullback f₀ c) +
          cochainCup (cochainCupPow (cochainPullback f₁ c) q - cochainCupPow (cochainPullback f₀ c) q)
            (cochainPullback f₀ c) =
          cochainCup (cochainCupPow (cochainPullback f₁ c) q) (cochainPullback f₁ c) -
            cochainCup (cochainCupPow (cochainPullback f₀ c) q) (cochainPullback f₀ c) := by
        funext σ
        change cochainCupPow (cochainPullback f₁ c) q _ * (cochainPullback f₁ c _ - cochainPullback f₀ c _) +
          (cochainCupPow (cochainPullback f₁ c) q _ - cochainCupPow (cochainPullback f₀ c) q _) * cochainPullback f₀ c _ =
          cochainCupPow (cochainPullback f₁ c) q _ * cochainPullback f₁ c _ -
          cochainCupPow (cochainPullback f₀ c) q _ * cochainPullback f₀ c _
        ring
      rw [hEq] at hsum
      have hdeg : q * d + d = (q + 1) * d := by ring
      have hcast := isCoboundary_cast hdeg hsum
      have hsub_cast : ∀ {a b : ℕ} (h : a = b) (u v : SingularCochain X a),
          h ▸ (u - v) = (h ▸ u) - (h ▸ v) := by
        intro a b h u v; subst h; rfl
      rw [hsub_cast] at hcast
      exact hcast
  intro h1
  apply h0
  have hsum := isCoboundary_add h1 (hpow_diff p)
  have hEq : cochainCupPow (cochainPullback f₁ c) p +
      (cochainCupPow (cochainPullback f₁ c) p - cochainCupPow (cochainPullback f₀ c) p) =
      cochainCupPow (cochainPullback f₀ c) p := by
    funext σ
    change cochainCupPow (cochainPullback f₁ c) p σ +
      (cochainCupPow (cochainPullback f₁ c) p σ - cochainCupPow (cochainPullback f₀ c) p σ) =
      cochainCupPow (cochainPullback f₀ c) p σ
    have hz2 : ∀ x y : ZMod 2, x + (x - y) = y := fun x y => by fin_cases x <;> fin_cases y <;> rfl
    exact hz2 _ _
  rwa [hEq] at hsum

end PrismOperator

/-! ### Part 2: `NoMassConcentration` for mass-continuous maps and sweepout preservation -/

private theorem continuous_planePt_hi : Continuous (Plane.pt : Plane n M → M) := by
  let A := canonicalAmbient M
  have h1 : Continuous (fun P : Plane n M => A.e.1 P.pt) :=
    continuous_fst.comp (continuous_planeEmbed A)
  have h3 : Continuous (fun P : Plane n M => A.ρ (A.e.1 P.pt)) :=
    A.smooth.continuousOn.comp_continuous h1 fun P => A.subset_O (A.range_subset ⟨P.pt, rfl⟩)
  simpa [A.retract] using h3

/-- When `m ≥ 1`, every mod-2 integral `m`-cycle has no point atoms: `cycleWeight g hg T {z} = 0`. -/
theorem cycleWeight_singleton_eq_zero (h1 : 1 ≤ m) (g : SymTensor n M) (hg : g ∈ Met n M)
    (T : Mod2Cycle m M) (z : M) :
    cycleWeight g hg T {z} = 0 := by
  rcases T with ⟨T_chain, hT_cyc⟩
  induction T_chain using Quotient.ind with
  | _ R =>
    change (R.varifold g) (Plane.pt ⁻¹' {z}) = 0
    unfold RectRep.varifold
    have hzm : MeasurableSet (Plane.pt (n := n) (M := M) ⁻¹' {z}) :=
      (continuous_planePt_hi (M := M)).measurable (isClosed_singleton.measurableSet)
    rw [Measure.sum_apply _ hzm, ENNReal.tsum_eq_zero]
    intro j
    unfold pieceVarifold
    change (Measure.map (tangentPlaneMap (R.F j))
      ((volume.restrict (R.K j)).withDensity fun y => ENNReal.ofReal (areaDensity g (R.F j) y)))
      (Plane.pt ⁻¹' {z}) = 0
    rw [Measure.map_apply_of_aemeasurable ((R.piece j).aemeasurable_tangentPlaneMap g) hzm]
    have hsub : tangentPlaneMap (R.F j) ⁻¹' (Plane.pt ⁻¹' {z}) ∩ R.K j ⊆
        {y : Eu m | y ∈ R.K j ∧ R.F j y = z} := fun y hy => ⟨hy.2, hy.1⟩
    have hsubsingleton : ({y : Eu m | y ∈ R.K j ∧ R.F j y = z}).Subsingleton := fun y₁ hy₁ y₂ hy₂ =>
      (R.piece j).2.2.1 hy₁.1 hy₂.1 (hy₁.2.trans hy₂.2.symm)
    have hvol0 : volume {y : Eu m | y ∈ R.K j ∧ R.F j y = z} = 0 := by
      rcases hsubsingleton.eq_empty_or_singleton with hemp | ⟨y₀, hy₀⟩
      · rw [hemp, measure_empty]
      · rw [hy₀]
        haveI : Nontrivial (Eu m) := ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h => by
          have := congrArg (fun v : Eu m => v ⟨0, by omega⟩) h
          simp [EuclideanSpace.single] at this⟩⟩
        exact measure_singleton y₀
    have hres0 : (volume.restrict (R.K j)) (tangentPlaneMap (R.F j) ⁻¹' (Plane.pt ⁻¹' {z})) = 0 := by
      rw [Measure.restrict_apply' (R.piece j).1]
      exact measure_mono_null hsub hvol0
    exact withDensity_absolutelyContinuous (volume.restrict (R.K j)) _ hres0

/-- On a closed manifold `M` with Riemannian metric `g ∈ Met n M`, distinct points have strictly
positive Riemannian distance `0 < riemDist g z y`. -/
theorem riemDist_pos_of_ne {g : SymTensor n M} (hg : g ∈ Met n M) {z y : M} (hne : z ≠ y) :
    0 < riemDist g z y := by
  let A := canonicalAmbient M
  obtain ⟨C, hC0, hC⟩ := Continuity.exists_abs_le hg (ambientMetric A)
  let K : ℝ := max C 1
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdist_pos : 0 < ‖A.e.1 y - A.e.1 z‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hne (A.e.2.2.1 h).symm)
  have hlow : ENNReal.ofReal (‖A.e.1 y - A.e.1 z‖ / √K) ≤ riemDist g z y := by
    refine le_iInf fun γ => le_iInf fun ⟨hγ, hγ0, hγ1⟩ => ?_
    have heγ : ContDiff ℝ 1 (A.e.1 ∘ γ) :=
      (contMDiff_iff_contDiff (f := A.e.1 ∘ γ)).1 ((A.e.2.1.of_le (by simp)).comp hγ)
    have hderiv_cont : Continuous (deriv (A.e.1 ∘ γ)) := heγ.continuous_deriv (by decide)
    have hftc : A.e.1 y - A.e.1 z = ∫ t in (0 : ℝ)..1, deriv (A.e.1 ∘ γ) t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (heγ.differentiable (by decide) t).hasDerivAt) (hderiv_cont.intervalIntegrable 0 1)]
      simp [hγ0, hγ1]
    have hnorm_le : ‖A.e.1 y - A.e.1 z‖ ≤ ∫ t in (0 : ℝ)..1, ‖deriv (A.e.1 ∘ γ) t‖ := by
      rw [hftc]
      exact intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)
    have hpt_le : ∀ t : ℝ, ‖deriv (A.e.1 ∘ γ) t‖ ≤
        √K * √(g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)) := fun t => by
      have hd_eq : deriv (A.e.1 ∘ γ) t = A.de (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) := by
        have hmd1 : MDifferentiableAt (𝓡 n) (𝓡 A.N) A.e.1 (γ t) := A.e.2.1.mdifferentiableAt (by simp)
        have hmd2 : MDifferentiableAt 𝓘(ℝ) (𝓡 n) γ t := (hγ t).mdifferentiableAt (by simp)
        have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓡 n) (I'' := 𝓡 A.N) t hmd1 hmd2
        have hdiff : DifferentiableAt ℝ (A.e.1 ∘ γ) t := heγ.differentiable (by decide) t
        have hmfe : (mfderiv 𝓘(ℝ) (𝓡 A.N) (A.e.1 ∘ γ) t : ℝ →L[ℝ] Eu A.N) = fderiv ℝ (A.e.1 ∘ γ) t :=
          mfderiv_eq_fderiv
        have h1 : (fderiv ℝ (A.e.1 ∘ γ) t) (1 : ℝ) = deriv (A.e.1 ∘ γ) t := by
          rw [hdiff.hasDerivAt.hasFDerivAt.fderiv]; simp
        have h2 : (mfderiv 𝓘(ℝ) (𝓡 A.N) (A.e.1 ∘ γ) t) (1 : ℝ) = (fderiv ℝ (A.e.1 ∘ γ) t) (1 : ℝ) :=
          congrArg (fun L : ℝ →L[ℝ] Eu A.N => L (1 : ℝ)) hmfe
        rw [h1] at h2
        rw [← h2, hcomp]; rfl
      rw [hd_eq]
      have hsq : ‖A.de (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)‖ ^ 2 ≤
          K * g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) := by
        have h1 := hC (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)
        rw [ambientMetric_apply, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Continuity.nonneg_of_mem hg _ _))
      calc ‖A.de (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)‖
          = √(‖A.de (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(K * g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)) := Real.sqrt_le_sqrt hsq
        _ = √K * √(g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)) := Real.sqrt_mul hK_pos.le _
    have hdiv_le : ‖A.e.1 y - A.e.1 z‖ / √K ≤
        ∫ t in (0 : ℝ)..1, ‖deriv (A.e.1 ∘ γ) t‖ / √K := by
      rw [intervalIntegral.integral_div]
      exact div_le_div_of_nonneg_right hnorm_le (Real.sqrt_nonneg K)
    calc ENNReal.ofReal (‖A.e.1 y - A.e.1 z‖ / √K)
        ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv (A.e.1 ∘ γ) t‖ / √K) :=
          ENNReal.ofReal_le_ofReal hdiv_le
      _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖deriv (A.e.1 ∘ γ) t‖ / √K) := by
          rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
            ofReal_integral_eq_lintegral_ofReal
              ((hderiv_cont.norm.div_const √K).integrableOn_Ioc)
              (Eventually.of_forall fun _ => by positivity),
            setLIntegral_congr Ioc_ae_eq_Icc]
      _ ≤ pathLength g γ := by
          unfold pathLength
          refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun t _ => ?_)
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_iff₀ (Real.sqrt_pos.2 hK_pos), mul_comm]
          exact hpt_le t
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 (div_pos hdist_pos (Real.sqrt_pos.2 hK_pos))) hlow

/-- When `m ≥ 1`, every single cycle `T : Mod2Cycle m M` has uniform no-concentration of mass over `M`:
`⨆ z : M, cycleWeight g hg T {y | riemDist g z y < r} → 0` as `r → 0⁺`. -/
theorem tendsto_sup_cycleWeight_ball (h1 : 1 ≤ m) (g : SymTensor n M) (hg : g ∈ Met n M)
    (T : Mod2Cycle m M) :
    Tendsto (fun r : ℝ≥0∞ => ⨆ z : M, cycleWeight g hg T {y : M | riemDist g z y < r})
      (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- For each `z : M`, `cycleWeight T (B_g(z, 2 * ρ_z)) < ε` for some `ρ_z > 0` by continuity from above!
  have hloc : ∀ z : M, ∃ ρ : ℝ≥0∞, 0 < ρ ∧ cycleWeight g hg T {y : M | riemDist g z y < 2 * ρ} ≤ ε := by
    intro z
    let μ : Measure M := (T.varifold g hg).map Plane.pt
    have hμ_fin : μ univ ≠ ⊤ := by
      rw [Measure.map_apply (continuous_planePt_hi (M := M)).measurable MeasurableSet.univ, preimage_univ]
      exact T.1.varifold_univ_ne_top g hg
    have : IsFiniteMeasure μ := ⟨hμ_fin.lt_top⟩
    let Bseq : ℕ → Set M := fun k => {y : M | riemDist g z y < ENNReal.ofReal (1 / ((k : ℝ) + 1))}
    have hB_meas : ∀ k, MeasurableSet (Bseq k) := fun k =>
      (isOpen_Iio.preimage (continuous_riemDist_left g z)).measurableSet
    have hB_anti : Antitone Bseq := fun a b hab y hy =>
      lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hab 1)))
    have hB_inter : ⋂ k : ℕ, Bseq k = {z} := by
      ext y
      simp only [mem_iInter, mem_singleton_iff, Bseq, mem_ofPred_eq]
      constructor
      · intro hall
        have h0 : riemDist g z y = 0 := by
          refine le_antisymm ?_ bot_le
          have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
            have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            have h0' : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
            rw [← h0']; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
          exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k => (hall k).le
        by_contra hne
        exact (riemDist_pos_of_ne hg (Ne.symm hne)).ne' h0
      · rintro rfl k; rw [riemDist_self]; exact ENNReal.ofReal_pos.2 (by positivity)
    have hlim_μ : Tendsto (fun k => μ (Bseq k)) atTop (𝓝 (μ {z})) := by
      rw [← hB_inter]
      exact tendsto_measure_iInter_atTop (fun k => (hB_meas k).nullMeasurableSet) hB_anti
        ⟨0, measure_ne_top μ _⟩
    have hμz : μ {z} = 0 := by
      rw [Measure.map_apply (continuous_planePt_hi (M := M)).measurable isClosed_singleton.measurableSet]
      exact cycleWeight_singleton_eq_zero h1 g hg T z
    rw [hμz] at hlim_μ
    obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 hlim_μ ε hε).exists
    let ρ : ℝ≥0∞ := ENNReal.ofReal (1 / ((k : ℝ) + 1)) / 2
    have hρ_pos : 0 < ρ := ENNReal.div_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (by norm_num)
    have h2ρ : 2 * ρ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.mul_div_cancel (by norm_num) (by norm_num)
    refine ⟨ρ, hρ_pos, ?_⟩
    rw [h2ρ]
    have hEq_cw : cycleWeight g hg T (Bseq k) = μ (Bseq k) :=
      (Measure.map_apply (continuous_planePt_hi (M := M)).measurable (hB_meas k)).symm
    rw [hEq_cw]; exact hk
  choose ρ hρ_pos hρ_le using hloc
  obtain ⟨t, _, ht_cov⟩ := isCompact_univ.elim_nhds_subcover
    (fun z : M => {y : M | riemDist g z y < ρ z})
    (fun z _ => (isOpen_Iio.preimage (continuous_riemDist_left g z)).mem_nhds
      (by simp [riemDist_self, hρ_pos z]))
  by_cases ht_ne : t.Nonempty
  · let r₀ : ℝ≥0∞ := t.inf' ht_ne ρ
    have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff ht_ne).2 fun z _ => hρ_pos z
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r hr
    refine iSup_le fun z => ?_
    have hcov := ht_cov (mem_univ z)
    simp only [mem_iUnion, exists_prop] at hcov
    obtain ⟨z₀, hz₀t, hzz₀⟩ := hcov
    have hr_le : r ≤ ρ z₀ := hr.2.le.trans (Finset.inf'_le ρ hz₀t)
    have hsub : {y : M | riemDist g z y < r} ⊆ {y : M | riemDist g z₀ y < 2 * ρ z₀} := by
      intro y hy
      calc riemDist g z₀ y ≤ riemDist g z₀ z + riemDist g z y := riemDist_triangle g z₀ z y
        _ < ρ z₀ + r := ENNReal.add_lt_add hzz₀ hy
        _ ≤ ρ z₀ + ρ z₀ := add_le_add le_rfl hr_le
        _ = 2 * ρ z₀ := (two_mul _).symm
    exact (measure_mono (preimage_mono hsub)).trans (hρ_le z₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at ht_ne
    obtain ⟨z₀⟩ := M.nonempty
    have hcov := ht_cov (mem_univ z₀)
    simp [ht_ne] at hcov

/-- Every mass-continuous map from a compact cubical complex has bounded mass and no concentration
of mass (when `m ≥ 1`). -/
theorem IsMassContinuous.bounded_and_noMassConcentration (h1 : 1 ≤ m)
    {N L : ℕ} {X : CubicalComplex N L} {g : SymTensor n M} {hg : g ∈ Met n M}
    {Ψ : X.carrier → Mod2Cycle m M} (hΨ : IsMassContinuous g hg Ψ) :
    (⨆ x : X.carrier, (Ψ x).mass g hg) ≠ ⊤ ∧ NoMassConcentration g hg Ψ := by
  have hcomp : IsCompact (univ : Set X.carrier) := isCompact_iff_isCompact_univ.1 X.isCompact_carrier
  constructor
  · -- Bounded mass: `x ↦ (Ψ x).mass g hg` is continuous on compact `X.carrier`!
    have hcont_m : Continuous fun x : X.carrier => ((Ψ x).mass g hg).toReal := by
      rw [continuous_iff_continuousAt]
      intro x₀
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hev : ∀ᶠ x in 𝓝 x₀, ((Ψ x).1 - (Ψ x₀).1).mass g hg < ENNReal.ofReal ε :=
        (hΨ x₀).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hB⟩ := hev
      refine ⟨δ, hδ, fun x hx => ?_⟩
      have hdiff_lt : (((Ψ x).1 - (Ψ x₀).1).mass g hg).toReal < ε :=
        ENNReal.toReal_lt_of_lt_ofReal (hB hx)
      have h1 := mod2Cycle_mass_le_add_diff (g := g) (hg := hg) (Ψ x) (Ψ x₀)
      have h2 := mod2Cycle_mass_le_add_diff (g := g) (hg := hg) (Ψ x₀) (Ψ x)
      have hsymm : (Ψ x₀).1 - (Ψ x).1 = (Ψ x).1 - (Ψ x₀).1 := add_comm _ _
      rw [Real.dist_eq, abs_lt]
      refine ⟨?_, ?_⟩
      · change -ε < ((Ψ x).mass g hg).toReal - ((Ψ x₀).mass g hg).toReal
        have h2' : ((Ψ x₀).mass g hg).toReal ≤ ((Ψ x).mass g hg).toReal + (((Ψ x).1 - (Ψ x₀).1).mass g hg).toReal := by
          have hm : (Ψ x₀ - Ψ x).mass g hg = ((Ψ x).1 - (Ψ x₀).1).mass g hg :=
            congrArg (RectChain.mass g hg) hsymm
          rwa [hm] at h2
        linarith
      · have h1' : ((Ψ x).mass g hg).toReal ≤ ((Ψ x₀).mass g hg).toReal + (((Ψ x).1 - (Ψ x₀).1).mass g hg).toReal := h1
        linarith
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont_m.continuousOn
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max B 0)) (iSup_le fun x => ?_)
    have hx_le : ((Ψ x).mass g hg).toReal ≤ max B 0 := by
      have h1 := hB x (mem_univ x)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at h1
      exact h1.trans (le_max_left _ _)
    change (Ψ x).1.mass g hg ≤ ENNReal.ofReal (max B 0)
    rw [← ENNReal.ofReal_toReal (RectChain.mass_ne_top g hg (Ψ x).1)]
    exact ENNReal.ofReal_le_ofReal hx_le
  · -- No concentration of mass: cover compact `X.carrier` by finitely many `ε/2`-mass balls!
    rw [NoMassConcentration, ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε2_pos : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    have hopen : ∀ x₀ : X.carrier, ∃ U : Set X.carrier, IsOpen U ∧ x₀ ∈ U ∧
        ∀ x ∈ U, ((Ψ x).1 - (Ψ x₀).1).mass g hg ≤ ε / 2 := fun x₀ => by
      have hev : ∀ᶠ x in 𝓝 x₀, ((Ψ x).1 - (Ψ x₀).1).mass g hg < ε / 2 :=
        (hΨ x₀).eventually (Iio_mem_nhds hε2_pos)
      rw [eventually_nhds_iff] at hev
      obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := hev
      exact ⟨U, hU_open, hx₀U, fun x hx => (hU_sub x hx).le⟩
    choose U hU_open hx₀U hU_mass using hopen
    obtain ⟨t, _, ht_cov⟩ := hcomp.elim_nhds_subcover U (fun x₀ _ => (hU_open x₀).mem_nhds (hx₀U x₀))
    have hfin_ev : ∀ x₀ ∈ t, ∀ᶠ r in 𝓝[>] (0 : ℝ≥0∞),
        (⨆ z : M, cycleWeight g hg (Ψ x₀) {y : M | riemDist g z y < r}) ≤ ε / 2 := fun x₀ _ =>
      ENNReal.tendsto_nhds_zero.1 (tendsto_sup_cycleWeight_ball h1 g hg (Ψ x₀)) (ε / 2) hε2_pos
    filter_upwards [(Filter.eventually_all_finset t).2 hfin_ev] with r hr
    refine iSup_le fun x => iSup_le fun z => ?_
    have hcov := ht_cov (mem_univ x)
    simp only [mem_iUnion, exists_prop] at hcov
    obtain ⟨x₀, hx₀t, hxU⟩ := hcov
    have hBm : MeasurableSet[borel M] {y : M | riemDist g z y < r} :=
      (isOpen_Iio.preimage (continuous_riemDist_left g z)).measurableSet
    have hcw_le : cycleWeight g hg (Ψ x) {y : M | riemDist g z y < r} ≤
        cycleWeight g hg (Ψ x₀) {y : M | riemDist g z y < r} + ((Ψ x).1 - (Ψ x₀).1).mass g hg := by
      have hEq : (Ψ x).1 = (Ψ x₀).1 + ((Ψ x).1 - (Ψ x₀).1) := by
        change (Ψ x).1 = (Ψ x₀).1 + ((Ψ x).1 + (Ψ x₀).1)
        rw [add_comm (Ψ x).1, ← add_assoc, RectChain.add_self, zero_add]
      have h1 : cycleWeight g hg (Ψ x) {y : M | riemDist g z y < r} =
          ((Ψ x).1.restrict {y : M | riemDist g z y < r} hBm).mass g hg :=
        (RectChain.mass_restrict_eq_varifold g hg (Ψ x).1 hBm).symm
      have h2 : cycleWeight g hg (Ψ x₀) {y : M | riemDist g z y < r} =
          ((Ψ x₀).1.restrict {y : M | riemDist g z y < r} hBm).mass g hg :=
        (RectChain.mass_restrict_eq_varifold g hg (Ψ x₀).1 hBm).symm
      rw [h1, h2, hEq, RectChain.restrict_add]
      refine (RectChain.mass_add_le g hg _ _).trans (add_le_add le_rfl ?_)
      rw [RectChain.mass_restrict_eq_varifold]
      have hsub_eq : (Ψ x₀).1 + ((Ψ x).1 - (Ψ x₀).1) - (Ψ x₀).1 = (Ψ x).1 - (Ψ x₀).1 := by
        change (Ψ x₀).1 + ((Ψ x).1 + (Ψ x₀).1) + (Ψ x₀).1 = (Ψ x).1 + (Ψ x₀).1
        rw [add_comm (Ψ x).1, ← add_assoc, RectChain.add_self, zero_add, add_comm]
      rw [hsub_eq]
      exact measure_mono (subset_univ _)
    have hε_add : ε / 2 + ε / 2 = ε := ENNReal.add_halves ε
    calc cycleWeight g hg (Ψ x) {y : M | riemDist g z y < r}
        ≤ cycleWeight g hg (Ψ x₀) {y : M | riemDist g z y < r} + ((Ψ x).1 - (Ψ x₀).1).mass g hg := hcw_le
      _ ≤ ε / 2 + ε / 2 := add_le_add ((le_iSup _ z).trans (hr x₀ hx₀t)) (hU_mass x₀ x hxU)
      _ = ε := hε_add

/-- **Preservation of `p`-sweepouts under flat homotopy to a mass-continuous map:**
If `Φ : C(|X|, ZeroCycleComp m M)` is a `p`-sweepout (`1 ≤ m ≤ n - 1`) and `Ψ : |X| → Mod2Cycle m M`
is mass-continuous and flat-homotopic to `Φ`, then `Ψ` lands in `ZeroCycleComp m M` and defines a
`p`-sweepout `Ψ' : C(|X|, ZeroCycleComp m M)` with `(Ψ' x).1 = Ψ x`. -/
theorem isMSweepout_of_flatHomotopic_massContinuous (h1 : 1 ≤ m) (hmn : m ≤ n - 1)
    {p : ℕ} {lam : Cocycle (ZeroCycleComp m M) (n - m)}
    {g : SymTensor n M} {hg : g ∈ Met n M} {N L : ℕ} {X : CubicalComplex N L}
    {Φ : C(X.carrier, ZeroCycleComp m M)} (hsw : IsMSweepout m p lam g hg X Φ)
    {Ψ : X.carrier → Mod2Cycle m M} (hΨ_mc : IsMassContinuous g hg Ψ)
    (hhom : IsFlatHomotopic (fun x => (Φ x).1) Ψ) :
    ∃ Ψ' : C(X.carrier, ZeroCycleComp m M),
      (∀ x, (Ψ' x).1 = Ψ x) ∧ IsMSweepout m p lam g hg X Ψ' := by
  rcases hhom with ⟨H, hH0, hH1⟩
  -- Every `H(τ, x)` lies in `ZeroCycleComp m M` because `H(0, x) = (Φ x).1 ∈ ZeroCycleComp m M`!
  have hH_mem : ∀ (p₀ : unitInterval × X.carrier), H p₀ ∈ ZeroCycleComp m M := by
    intro ⟨τ, x⟩
    rcases (Φ x).2 with ⟨γ₁, hγ₁0, hγ₁1⟩
    have hγ₁0' : γ₁ 0 = 0 := hγ₁0
    have hγ₁1' : γ₁ 1 = (Φ x).1 := hγ₁1
    let γ₂ : C(unitInterval, Mod2Cycle m M) :=
      ⟨fun s => H (⟨(s : ℝ) * (τ : ℝ), mul_nonneg s.2.1 τ.2.1,
        (mul_le_mul s.2.2 τ.2.2 τ.2.1 zero_le_one).trans (by norm_num)⟩, x),
        H.continuous.comp ((Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _).prodMk
          continuous_const)⟩
    have hγ₂0 : γ₂ 0 = (Φ x).1 := by
      have h0 : (⟨((0 : unitInterval) : ℝ) * (τ : ℝ), mul_nonneg (0 : unitInterval).2.1 τ.2.1,
          (mul_le_mul (0 : unitInterval).2.2 τ.2.2 τ.2.1 zero_le_one).trans (by norm_num)⟩ : unitInterval) = 0 :=
        Subtype.ext (by simp)
      change H (⟨((0 : unitInterval) : ℝ) * (τ : ℝ), mul_nonneg (0 : unitInterval).2.1 τ.2.1,
          (mul_le_mul (0 : unitInterval).2.2 τ.2.2 τ.2.1 zero_le_one).trans (by norm_num)⟩, x) = (Φ x).1
      rw [h0, hH0]
    have hγ₂1 : γ₂ 1 = H (τ, x) := by
      have h1' : (⟨((1 : unitInterval) : ℝ) * (τ : ℝ), mul_nonneg (1 : unitInterval).2.1 τ.2.1,
          (mul_le_mul (1 : unitInterval).2.2 τ.2.2 τ.2.1 zero_le_one).trans (by norm_num)⟩ : unitInterval) = τ :=
        Subtype.ext (by simp)
      change H (⟨((1 : unitInterval) : ℝ) * (τ : ℝ), mul_nonneg (1 : unitInterval).2.1 τ.2.1,
          (mul_le_mul (1 : unitInterval).2.2 τ.2.2 τ.2.1 zero_le_one).trans (by norm_num)⟩, x) = H (τ, x)
      rw [h1']
    -- Concatenate `γ₁` (from `0` to `(Φ x).1`) and `γ₂` (from `(Φ x).1` to `H (τ, x)`):
    let fL : unitInterval → unitInterval := fun t =>
      ⟨min 1 (2 * (t : ℝ)), ⟨le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩⟩
    let fR : unitInterval → unitInterval := fun t =>
      ⟨max 0 (2 * (t : ℝ) - 1), ⟨le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩⟩
    have hfL : Continuous fL :=
      Continuous.subtype_mk (continuous_const.min (continuous_const.mul continuous_subtype_val)) _
    have hfR : Continuous fR :=
      Continuous.subtype_mk (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)) _
    let γ : unitInterval → Mod2Cycle m M := fun t =>
      if (t : ℝ) ≤ 1 / 2 then γ₁ (fL t) else γ₂ (fR t)
    have hγ_cont : Continuous γ := by
      let s₁ : Set unitInterval := {t | (t : ℝ) ≤ 1 / 2}
      let s₂ : Set unitInterval := {t | 1 / 2 ≤ (t : ℝ)}
      have hs₁ : IsClosed s₁ := isClosed_Iic.preimage continuous_subtype_val
      have hs₂ : IsClosed s₂ := isClosed_Ici.preimage continuous_subtype_val
      have hcov : s₁ ∪ s₂ = univ := by ext t; simp [s₁, s₂, le_total]
      have hc₁ : ContinuousOn γ s₁ := (γ₁.continuous.comp hfL).continuousOn.congr fun t ht => by
        have hle : (t : ℝ) ≤ 1 / 2 := ht
        simp only [γ, hle, ↓reduceIte, Function.comp_apply]
      have hc₂ : ContinuousOn γ s₂ := (γ₂.continuous.comp hfR).continuousOn.congr fun t ht => by
        dsimp only [γ, Function.comp_apply]
        split_ifs with hle
        · have heq : (t : ℝ) = 1 / 2 := le_antisymm hle ht
          have hL1 : fL t = 1 := Subtype.ext (by change min (1 : ℝ) (2 * (t : ℝ)) = 1; rw [heq]; norm_num)
          have hR0 : fR t = 0 := Subtype.ext (by change max (0 : ℝ) (2 * (t : ℝ) - 1) = 0; rw [heq]; norm_num)
          rw [hL1, hR0, hγ₁1', hγ₂0]
        · rfl
      rw [← continuousOn_univ, ← hcov]
      exact hc₁.union_of_isClosed hc₂ hs₁ hs₂
    refine ⟨⟨γ, hγ_cont⟩, ?_, ?_⟩
    · have h0 : fL 0 = 0 := Subtype.ext (by change min (1 : ℝ) (2 * (0 : ℝ)) = 0; norm_num)
      have hle0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by change (0 : ℝ) ≤ 1 / 2; norm_num
      change γ 0 = 0
      simp only [γ, hle0, ↓reduceIte, h0, hγ₁0']
    · have h1' : fR 1 = 1 := Subtype.ext (by change max (0 : ℝ) (2 * (1 : ℝ) - 1) = 1; norm_num)
      have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by change ¬ ((1 : ℝ) ≤ 1 / 2); norm_num
      change γ 1 = H (τ, x)
      simp only [γ, hnot, ↓reduceIte, h1', hγ₂1]
  let H' : C(unitInterval × X.carrier, ZeroCycleComp m M) :=
    ⟨fun p₀ => ⟨H p₀, hH_mem p₀⟩, Continuous.subtype_mk H.continuous _⟩
  let Ψ' : C(X.carrier, ZeroCycleComp m M) :=
    ⟨fun x => H' (1, x), H'.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hΨ'_val : ∀ x, (Ψ' x).1 = Ψ x := fun x => hH1 x
  have hH'0 : (⟨fun x => H' (0, x), H'.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
      C(X.carrier, ZeroCycleComp m M)) = Φ := by
    ext x; exact hH0 x
  have hcup : HasNonzeroCupPow (cochainPullback Ψ' lam.1) p := by
    have hd : 1 ≤ n - m := by omega
    have hinv := hasNonzeroCupPow_of_homotopic H' hd lam.2 p
    rw [hH'0] at hinv
    exact hinv hsw.1
  have hbd_nc := hΨ_mc.bounded_and_noMassConcentration h1
  refine ⟨Ψ', hΨ'_val, hcup, ?_, ?_⟩
  · simpa [hΨ'_val] using hbd_nc.1
  · simpa [NoMassConcentration, hΨ'_val] using hbd_nc.2

end MinimalEquidistribution
