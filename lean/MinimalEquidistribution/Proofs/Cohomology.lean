/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import MinimalEquidistribution.Defs.CubicalCohomology

/-!
# Singular `ℤ/2`-cohomology: `δ² = 0`, Leibniz rule, cup-power monotonicity, and pullback

Over `ℤ/2` all signs vanish (`-x = x`, `x + x = 0`), making the coboundary identity `δ ∘ δ = 0`,
the Alexander--Whitney Leibniz rule `δ(c ⌣ d) = (δ c) ⌣ d + c ⌣ (δ d)`, and functoriality of
pullbacks completely elementary. In particular, any `p`-sweepout (`p ≥ 1`) is a `1`-sweepout,
which gives `\omega_1^m(g) ≤ \omega_p^m(g)` (the paper property `(P)`).
-/

@[expose] public section

open scoped Topology
open Set

namespace MinimalEquidistribution

section BasicCohomology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Helper: `(i.succAbove j).succAbove (j.predAbove i) = i`. -/
private theorem fin_succAbove_predAbove {k : ℕ} (i : Fin (k + 3)) (j : Fin (k + 2)) :
    (i.succAbove j).succAbove (j.predAbove i) = i := by
  ext
  by_cases h : j.castSucc < i
  · have hi0 : i ≠ 0 := by intro h0; rw [h0] at h; exact absurd h (Fin.not_lt_zero _)
    have h1 : i.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt i j h
    have h2 : j.predAbove i = i.pred hi0 := by
      simp [Fin.predAbove, h]
    rw [h1, h2]
    have hlt : j.val < i.val := h
    have hle : j.castSucc ≤ (i.pred hi0).castSucc := by
      rw [Fin.le_def]; simp; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    simp
  · have hle : i ≤ j.castSucc := not_lt.1 h
    have h1 : i.succAbove j = j.succ := Fin.succAbove_of_le_castSucc i j hle
    have hne : i ≠ Fin.last (k + 2) := by
      intro hlast; rw [hlast] at hle
      exact absurd hle (not_le_of_gt (Fin.castSucc_lt_last j))
    have h2 : j.predAbove i = i.castPred hne := by
      simp [Fin.predAbove, h]
    rw [h1, h2]
    have hlt2 : (i.castPred hne).castSucc < j.succ := by
      rw [Fin.lt_def]; simp; have : i.val ≤ j.val := hle; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt2]
    simp

/-- Helper: `(j.predAbove i).predAbove (i.succAbove j) = j`. -/
private theorem fin_predAbove_succAbove {k : ℕ} (i : Fin (k + 3)) (j : Fin (k + 2)) :
    (j.predAbove i).predAbove (i.succAbove j) = j := by
  ext
  by_cases h : j.castSucc < i
  · have hi0 : i ≠ 0 := by intro h0; rw [h0] at h; exact absurd h (Fin.not_lt_zero _)
    have h1 : i.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt i j h
    have h2 : j.predAbove i = i.pred hi0 := by
      simp [Fin.predAbove, h]
    rw [h1, h2]
    have hlt : j.val < i.val := h
    have hnot : ¬ (i.pred hi0).castSucc < j.castSucc := by
      rw [Fin.lt_def]; simp; omega
    simp [Fin.predAbove, hnot]
  · have hle : i ≤ j.castSucc := not_lt.1 h
    have h1 : i.succAbove j = j.succ := Fin.succAbove_of_le_castSucc i j hle
    have hne : i ≠ Fin.last (k + 2) := by
      intro hlast; rw [hlast] at hle
      exact absurd hle (not_le_of_gt (Fin.castSucc_lt_last j))
    have h2 : j.predAbove i = i.castPred hne := by
      simp [Fin.predAbove, h]
    rw [h1, h2]
    have hi_lt : i < j.succ := by
      rw [Fin.lt_def]; simp; have : i.val ≤ j.val := hle; omega
    simp [Fin.predAbove, hi_lt]

/-- Simplicial identity for face maps `δ_j ∘ δ_i = δ_i ∘ δ_{j - 1}` when `i < j`, expressed via
`Fin.succAbove`: `simplexFace i ∘ simplexFace j = simplexFace (i.succAbove j) ∘ ...`. -/
theorem simplexFace_comp_succAbove {k : ℕ} (i : Fin (k + 3)) (j : Fin (k + 2)) :
    simplexFace i ∘ simplexFace j =
      simplexFace (i.succAbove j) ∘ simplexFace (j.predAbove i) := by
  ext t r
  simp only [Function.comp_apply, simplexFace]
  by_cases hr : r = i
  · rw [hr, Fin.insertNth_apply_same]
    have hrhs : (i.succAbove j).insertNth (α := fun _ => ℝ) 0
        ((j.predAbove i).insertNth (α := fun _ => ℝ) 0 t.1)
        ((i.succAbove j).succAbove (j.predAbove i)) = 0 := by
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    rw [fin_succAbove_predAbove] at hrhs
    exact hrhs.symm
  · obtain ⟨r₁, rfl⟩ := Fin.exists_succAbove_eq hr
    rw [Fin.insertNth_apply_succAbove]
    by_cases hr₁ : r₁ = j
    · rw [hr₁, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · obtain ⟨r₂, rfl⟩ := Fin.exists_succAbove_eq hr₁
      rw [Fin.insertNth_apply_succAbove]
      have hord : (i.succAbove j).succAbove ((j.predAbove i).succAbove r₂) =
          i.succAbove (j.succAbove r₂) := by
        ext
        by_cases hij : j.castSucc < i
        · have hi0 : i ≠ 0 := by intro h0; rw [h0] at hij; exact absurd hij (Fin.not_lt_zero _)
          have h1 : i.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt i j hij
          have h2 : j.predAbove i = i.pred hi0 := by
            simp [Fin.predAbove, hij]
          rw [h1, h2]
          by_cases hA : r₂.castSucc < j
          · rw [Fin.succAbove_of_castSucc_lt j r₂ hA]
            have hB : r₂.castSucc.castSucc < i := lt_trans (by exact hA) hij
            rw [Fin.succAbove_of_castSucc_lt i _ hB]
            have hC : r₂.castSucc < i.pred hi0 := by rw [Fin.lt_def]; simp; have : r₂.val < j.val := hA; have : j.val < i.val := hij; omega
            rw [Fin.succAbove_of_castSucc_lt _ r₂ hC]
            rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; exact hA)]
          · have hAle : j ≤ r₂.castSucc := not_lt.1 hA
            rw [Fin.succAbove_of_le_castSucc j r₂ hAle]
            by_cases hB : r₂.succ.castSucc < i
            · rw [Fin.succAbove_of_castSucc_lt i _ hB]
              have hC : r₂.castSucc < i.pred hi0 := by rw [Fin.lt_def]; simp; have : r₂.val + 1 < i.val := hB; omega
              rw [Fin.succAbove_of_castSucc_lt _ r₂ hC]
              rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; exact hAle)]
              simp
            · have hBle : i ≤ r₂.succ.castSucc := not_lt.1 hB
              rw [Fin.succAbove_of_le_castSucc i _ hBle]
              have hC : i.pred hi0 ≤ r₂.castSucc := by rw [Fin.le_def]; simp; have : i.val ≤ r₂.val + 1 := hBle; omega
              rw [Fin.succAbove_of_le_castSucc _ r₂ hC]
              rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; have : j.val ≤ r₂.val := hAle; omega)]
        · have hijle : i ≤ j.castSucc := not_lt.1 hij
          have h1 : i.succAbove j = j.succ := Fin.succAbove_of_le_castSucc i j hijle
          have hne : i ≠ Fin.last (k + 2) := by
            intro hlast; rw [hlast] at hijle
            exact absurd hijle (not_le_of_gt (Fin.castSucc_lt_last j))
          have h2 : j.predAbove i = i.castPred hne := by simp [Fin.predAbove, hij]
          rw [h1, h2]
          by_cases hA : r₂.castSucc < j
          · rw [Fin.succAbove_of_castSucc_lt j r₂ hA]
            by_cases hB : r₂.castSucc.castSucc < i
            · rw [Fin.succAbove_of_castSucc_lt i _ hB]
              have hC : r₂.castSucc < i.castPred hne := by rw [Fin.lt_def]; simp; exact hB
              rw [Fin.succAbove_of_castSucc_lt _ r₂ hC]
              rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; have : r₂.val < j.val := hA; omega)]
            · have hBle : i ≤ r₂.castSucc.castSucc := not_lt.1 hB
              rw [Fin.succAbove_of_le_castSucc i _ hBle]
              have hC : i.castPred hne ≤ r₂.castSucc := by rw [Fin.le_def]; simp; exact hBle
              rw [Fin.succAbove_of_le_castSucc _ r₂ hC]
              rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; have : r₂.val < j.val := hA; omega)]
              simp
          · have hAle : j ≤ r₂.castSucc := not_lt.1 hA
            rw [Fin.succAbove_of_le_castSucc j r₂ hAle]
            have hBle : i ≤ r₂.succ.castSucc := by rw [Fin.le_def]; simp; have : i.val ≤ j.val := hijle; have : j.val ≤ r₂.val := hAle; omega
            rw [Fin.succAbove_of_le_castSucc i _ hBle]
            have hC : i.castPred hne ≤ r₂.castSucc := by rw [Fin.le_def]; simp; have : i.val ≤ j.val := hijle; have : j.val ≤ r₂.val := hAle; omega
            rw [Fin.succAbove_of_le_castSucc _ r₂ hC]
            rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; have : j.val ≤ r₂.val := hAle; omega)]
      have hrhs : (i.succAbove j).insertNth (α := fun _ => ℝ) 0
          ((j.predAbove i).insertNth (α := fun _ => ℝ) 0 t.1)
          ((i.succAbove j).succAbove ((j.predAbove i).succAbove r₂)) = t.1 r₂ := by
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      rw [hord] at hrhs
      exact hrhs.symm

/-- `δ (δ c) = 0` for every singular `ℤ/2`-cochain `c`. -/
theorem coboundary_coboundary {k : ℕ} (c : SingularCochain Y k) :
    coboundary (coboundary c) = 0 := by
  funext σ
  change ∑ i : Fin (k + 3), ∑ j : Fin (k + 2),
      c ((σ.comp ⟨simplexFace i, continuous_simplexFace i⟩).comp
        ⟨simplexFace j, continuous_simplexFace j⟩) = 0
  let τ : Fin (k + 3) × Fin (k + 2) → Fin (k + 3) × Fin (k + 2) :=
    fun p => (p.1.succAbove p.2, p.2.predAbove p.1)
  have hτ_ne : ∀ p, τ p ≠ p := by
    rintro ⟨i, j⟩ h
    have h1 : i.succAbove j = i := congrArg Prod.fst h
    exact Fin.succAbove_ne i j h1
  have hτ_inv : ∀ p, τ (τ p) = p := by
    rintro ⟨i, j⟩
    exact Prod.ext (fin_succAbove_predAbove i j) (fin_predAbove_succAbove i j)
  have hτ_val : ∀ p : Fin (k + 3) × Fin (k + 2),
      c ((σ.comp ⟨simplexFace (τ p).1, continuous_simplexFace (τ p).1⟩).comp
        ⟨simplexFace (τ p).2, continuous_simplexFace (τ p).2⟩) =
      c ((σ.comp ⟨simplexFace p.1, continuous_simplexFace p.1⟩).comp
        ⟨simplexFace p.2, continuous_simplexFace p.2⟩) := by
    rintro ⟨i, j⟩
    congr 1
    ext t
    exact congrArg σ (congrFun (simplexFace_comp_succAbove i j).symm t)
  rw [← Fintype.sum_prod_type']
  -- In `ZMod 2`, any sum over a finite type with a fixed-point-free value-preserving involution is `0`.
  let f : Fin (k + 3) × Fin (k + 2) → ZMod 2 := fun p =>
    c ((σ.comp ⟨simplexFace p.1, continuous_simplexFace p.1⟩).comp
      ⟨simplexFace p.2, continuous_simplexFace p.2⟩)
  change ∑ p, f p = 0
  have hsplit : ∑ p : Fin (k + 3) × Fin (k + 2), f p =
      (∑ p ∈ Finset.univ.filter fun p => p.1 < (τ p).1, f p) +
      (∑ p ∈ Finset.univ.filter fun p => ¬ p.1 < (τ p).1, f p) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hbij : (∑ p ∈ Finset.univ.filter fun p => ¬ p.1 < (τ p).1, f p) =
      ∑ p ∈ Finset.univ.filter fun p => p.1 < (τ p).1, f p := by
    refine Finset.sum_nbij' τ τ ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
      rw [hτ_inv p]
      exact lt_of_le_of_ne hp (fun h => hτ_ne p (by
        have h1 : (τ p).1 = p.1 := h
        exact absurd h1 (Fin.succAbove_ne p.1 p.2)))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
      rw [hτ_inv p]
      exact hp.le
    · intro p _; exact hτ_inv p
    · intro p _; exact hτ_inv p
    · intro p _; exact (hτ_val p).symm
  rw [hbij, ← two_mul]
  exact mul_eq_zero_of_left (by decide : (2 : ZMod 2) = 0) _

/-- Pullback commutes with coboundary. -/
theorem cochainPullback_coboundary {k : ℕ} (f : C(X, Y)) (c : SingularCochain Y k) :
    cochainPullback f (coboundary c) = coboundary (cochainPullback f c) := by
  funext σ
  simp only [cochainPullback, coboundary, ContinuousMap.comp_assoc]

/-- Pullback commutes with cup product. -/
theorem cochainPullback_cup {p q : ℕ} (f : C(X, Y))
    (c : SingularCochain Y p) (d : SingularCochain Y q) :
    cochainPullback f (cochainCup c d) =
      cochainCup (cochainPullback f c) (cochainPullback f d) := by
  funext σ
  simp only [cochainPullback, cochainCup, ContinuousMap.comp_assoc]

private theorem cochainPullback_cast {a b : ℕ} (h : a = b) (f : C(X, Y))
    (c : SingularCochain Y a) :
    cochainPullback f (h ▸ c) = h ▸ cochainPullback f c := by
  subst h; rfl

/-- Pullback commutes with iterated cup powers. -/
theorem cochainPullback_cupPow {d : ℕ} (f : C(X, Y)) (c : SingularCochain Y d) (p : ℕ) :
    cochainPullback f (cochainCupPow c p) = cochainCupPow (cochainPullback f c) p := by
  induction p with
  | zero =>
    funext σ; rfl
  | succ p ih =>
    simp only [cochainCupPow]
    rw [cochainPullback_cast, cochainPullback_cup, ih]

/-- Helper: for `i ≤ p`, composing `δ_i` with `front_{p,q}` factors through `front_{p+1,q} ∘ δ_i`. -/
private theorem simplexFace_comp_front_le {p q : ℕ} (i : Fin (p + q + 2)) (hi : i.1 ≤ p) :
    simplexFace i ∘ simplexFront p q =
      (fun t => ⟨fun j => (simplexFront (p + 1) q (simplexFace ⟨i.1, by omega⟩ t)).1
        ⟨j.1, by omega⟩, by
        refine ⟨fun j => (simplexFront (p + 1) q (simplexFace ⟨i.1, by omega⟩ t)).2.1 _, ?_⟩
        have hEq := (simplexFront (p + 1) q (simplexFace ⟨i.1, by omega⟩ t)).2.2
        rw [← hEq]
        refine Finset.sum_nbij' (fun j : Fin (p + q + 2) => ⟨j.1, by omega⟩)
          (fun j : Fin (p + 1 + q + 1) => ⟨j.1, by omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
          (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) (fun _ _ => rfl)⟩) := by
  ext t j
  simp only [Function.comp_apply, simplexFace, simplexFront]
  by_cases hj : j = i
  · rw [hj, Fin.insertNth_apply_same]
    have hle : i.1 ≤ p + 1 := by omega
    simp only [hle, ↓reduceIte]
    have hmin : (⟨min i.1 (p + 1), by omega⟩ : Fin (p + 2)) = ⟨i.1, by omega⟩ :=
      Fin.ext (by simp [Nat.min_eq_left hle])
    rw [hmin, Fin.insertNth_apply_same]
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    rw [Fin.insertNth_apply_succAbove]
    by_cases hlt : j'.1 < i.1
    · have h1 : (i.succAbove j').1 = j'.1 := by
        rw [Fin.succAbove_of_castSucc_lt i j' (Fin.lt_def.2 hlt)]; rfl
      have hle1 : j'.1 ≤ p := by omega
      have hle2 : (i.succAbove j').1 ≤ p + 1 := by omega
      simp only [hle1, hle2, ↓reduceIte]
      have hsub : (⟨min (i.succAbove j').1 (p + 1), by omega⟩ : Fin (p + 2)) =
          (⟨i.1, by omega⟩ : Fin (p + 2)).succAbove ⟨j'.1, by omega⟩ := by
        apply Fin.ext
        have hR : ((⟨i.1, by omega⟩ : Fin (p + 2)).succAbove ⟨j'.1, by omega⟩).1 = j'.1 := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by dsimp only [Fin.val_castSucc]; exact hlt))]; rfl
        change min (i.succAbove j').1 (p + 1) = _
        rw [hR, Nat.min_eq_left hle2, h1]
      rw [hsub, Fin.insertNth_apply_succAbove]
      exact congrArg t.1 (Fin.ext (by simp [Nat.min_eq_left hle1]))
    · have h1 : (i.succAbove j').1 = j'.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc i j' (Fin.le_def.2 (by dsimp only [Fin.val_castSucc]; omega))]; rfl
      by_cases hj'p : j'.1 ≤ p
      · have hle2 : (i.succAbove j').1 ≤ p + 1 := by omega
        simp only [hj'p, hle2, ↓reduceIte]
        have hsub : (⟨min (i.succAbove j').1 (p + 1), by omega⟩ : Fin (p + 2)) =
            (⟨i.1, by omega⟩ : Fin (p + 2)).succAbove ⟨j'.1, by omega⟩ := by
          apply Fin.ext
          have hR : ((⟨i.1, by omega⟩ : Fin (p + 2)).succAbove ⟨j'.1, by omega⟩).1 = j'.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by dsimp only [Fin.val_castSucc]; omega))]; rfl
          change min (i.succAbove j').1 (p + 1) = _
          rw [hR, Nat.min_eq_left hle2, h1]
        rw [hsub, Fin.insertNth_apply_succAbove]
        exact congrArg t.1 (Fin.ext (by simp [Nat.min_eq_left hj'p]))
      · have hgt2 : ¬ (i.succAbove j').1 ≤ p + 1 := by omega
        simp [hj'p, hgt2]

/-- Canonical continuous homeomorphism `StdSimplex a → StdSimplex b` for `a = b`. -/
def simplexCast {a b : ℕ} (h : a = b) : C(StdSimplex a, StdSimplex b) :=
  ⟨fun t => ⟨fun j => t.1 ⟨j.1, by omega⟩, by
    refine ⟨fun j => t.2.1 _, ?_⟩
    rw [← t.2.2]
    refine Finset.sum_nbij' (fun j => ⟨j.1, by omega⟩) (fun j => ⟨j.1, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) (fun _ _ => rfl)⟩, by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    exact (continuous_apply (⟨j.1, by omega⟩ : Fin (a + 1))).comp
      (continuous_subtype_val : Continuous fun t : StdSimplex a => t.1)⟩

/-- Cast a singular cochain across a definitional degree equality `h : a = b`. -/
def cochainCast {a b : ℕ} (h : a = b) (c : SingularCochain Y a) : SingularCochain Y b :=
  h ▸ c

theorem cochainCast_apply {a b : ℕ} (h : a = b) (c : SingularCochain Y a)
    (σ : C(StdSimplex b, Y)) :
    cochainCast h c σ = c (σ.comp (simplexCast h)) := by
  subst h
  rfl

/-- **Alexander--Whitney Leibniz rule over `ℤ/2`:**
`δ(c ⌣ d) = (δ c) ⌣ d + c ⌣ (δ d)`. -/
theorem coboundary_cup {p q : ℕ} (c : SingularCochain Y p) (d : SingularCochain Y q) :
    coboundary (cochainCup c d) =
      cochainCast (by ring : p + 1 + q = p + q + 1) (cochainCup (coboundary c) d) +
      cochainCup c (coboundary d) := by
  funext σ
  change ∑ i : Fin (p + q + 2),
      c ((σ.comp ⟨simplexFace i, continuous_simplexFace i⟩).comp
        ⟨simplexFront p q, continuous_simplexFront p q⟩) *
      d ((σ.comp ⟨simplexFace i, continuous_simplexFace i⟩).comp
        ⟨simplexBack p q, continuous_simplexBack p q⟩) =
    cochainCast (by ring : p + 1 + q = p + q + 1) (cochainCup (coboundary c) d) σ +
      cochainCup c (coboundary d) σ
  rw [cochainCast_apply]
  -- Expand `(δ c) ⌣ d` and `c ⌣ (δ d)` as sums over `Fin (p + 2)` and `Fin (q + 2)`.
  simp only [cochainCup, coboundary, Finset.sum_mul, Finset.mul_sum]
  -- Split `Fin (p + q + 2)` at `i.1 ≤ p` vs `p < i.1`.
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin (p + q + 2) => i.1 ≤ p)]
  -- Split `Fin (p + 2)` at `a.castSucc` vs `last (p + 1)`, and `Fin (q + 2)` at `0` vs `b.succ`.
  let sc : C(StdSimplex (p + 1 + q), StdSimplex (p + q + 1)) :=
    simplexCast (by ring : p + 1 + q = p + q + 1)
  change _ = (∑ i : Fin (p + 2),
        c (((σ.comp sc).comp ⟨simplexFront (p + 1) q, continuous_simplexFront (p + 1) q⟩).comp
            ⟨simplexFace i, continuous_simplexFace i⟩) *
          d ((σ.comp sc).comp ⟨simplexBack (p + 1) q, continuous_simplexBack (p + 1) q⟩)) +
      (∑ i : Fin (q + 2),
        c (σ.comp ⟨simplexFront p (q + 1), continuous_simplexFront p (q + 1)⟩) *
          d ((σ.comp ⟨simplexBack p (q + 1), continuous_simplexBack p (q + 1)⟩).comp
            ⟨simplexFace i, continuous_simplexFace i⟩))
  rw [Fin.sum_univ_castSucc (n := p + 1), Fin.sum_univ_succ (n := q + 1)]
  -- The two middle terms (`a = last (p + 1)` and `b = 0`) are equal, so their sum in `ZMod 2` is `0`!
  have hmid :
      c (((σ.comp sc).comp ⟨simplexFront (p + 1) q, continuous_simplexFront (p + 1) q⟩).comp
          ⟨simplexFace (Fin.last (p + 1)), continuous_simplexFace (Fin.last (p + 1))⟩) *
        d ((σ.comp sc).comp ⟨simplexBack (p + 1) q, continuous_simplexBack (p + 1) q⟩) =
      c (σ.comp ⟨simplexFront p (q + 1), continuous_simplexFront p (q + 1)⟩) *
        d ((σ.comp ⟨simplexBack p (q + 1), continuous_simplexBack p (q + 1)⟩).comp
          ⟨simplexFace 0, continuous_simplexFace 0⟩) := by
    congr 1
    · congr 1; ext t
      refine congrArg σ (Subtype.ext (funext fun j => ?_))
      simp only [ContinuousMap.coe_mk, sc, simplexCast, simplexFace, simplexFront]
      by_cases hj : j.1 ≤ p
      · have h1 : j.1 ≤ p + 1 := by omega
        have hlt : (⟨min j.1 (p + 1), by omega⟩ : Fin (p + 2)) ≠ Fin.last (p + 1) := by
          simp [Fin.ext_iff]; omega
        obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hlt
        simp only [hj, h1, ↓reduceIte]
        rw [← hj', Fin.insertNth_apply_succAbove]
        have hj'val : j'.1 = j.1 := by
          have := congrArg Fin.val hj'
          simp [Fin.succAbove_last] at this
          omega
        exact congrArg t.1 (Fin.ext (by simp [hj'val, Nat.min_eq_left hj]))
      · by_cases hjp : j.1 = p + 1
        · have h1 : j.1 ≤ p + 1 := by omega
          simp only [hj, h1, ↓reduceIte]
          have hlast : (⟨min j.1 (p + 1), by omega⟩ : Fin (p + 2)) = Fin.last (p + 1) := by
            ext; simp [hjp]
          rw [hlast, Fin.insertNth_apply_same]
        · have h1 : ¬ j.1 ≤ p + 1 := by omega
          simp [hj, h1]
    · congr 1; ext t
      refine congrArg σ (Subtype.ext (funext fun j => ?_))
      simp only [ContinuousMap.coe_mk, sc, simplexCast, simplexFace, simplexBack]
      by_cases hj : p + 1 ≤ j.1
      · have h1 : p ≤ j.1 := by omega
        have hne : (⟨j.1 - p, by omega⟩ : Fin (q + 2)) ≠ 0 := by simp [Fin.ext_iff]; omega
        obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne
        simp only [hj, h1, ↓reduceIte]
        rw [← hj', Fin.insertNth_apply_succAbove]
        have hj'val : j'.1 = j.1 - (p + 1) := by
          have := congrArg Fin.val hj'
          simp at this
          omega
        exact congrArg t.1 (Fin.ext hj'val.symm)
      · by_cases hjp : j.1 = p
        · have h1 : p ≤ j.1 := by omega
          simp only [hj, h1, ↓reduceIte]
          have hzero : (⟨j.1 - p, by omega⟩ : Fin (q + 2)) = 0 := by ext; simp [hjp]
          rw [hzero, Fin.insertNth_apply_same]
        · have h1 : ¬ p ≤ j.1 := by omega
          simp [hj, h1]
  have hcancel : ∀ x y z w : ZMod 2, y = z → (x + y) + (z + w) = x + w := by
    intro x y z w hyz
    subst hyz
    have h2y : y + y = 0 := by
      rw [← two_mul]; exact mul_eq_zero_of_left (by decide : (2 : ZMod 2) = 0) y
    calc (x + y) + (y + w) = x + (y + y) + w := by abel
      _ = x + w := by rw [h2y, add_zero]
  rw [hcancel _ _ _ _ hmid]
  congr 1
  · -- Match `i.1 ≤ p` with `a : Fin (p + 1)` (`a.castSucc`).
    refine Finset.sum_nbij' (fun i => ⟨min i.1 p, by omega⟩) (fun a => ⟨a.1, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun a _ => by simp [Finset.mem_filter, Nat.le_of_lt_succ a.2])
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Fin.ext (by simp [Nat.min_eq_left hi]))
      (fun a _ => Fin.ext (by simp [Nat.min_eq_left (Nat.le_of_lt_succ a.2)]))
      (fun i hi => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    congr 1
    · congr 1; ext t
      have hf := congrFun (simplexFace_comp_front_le i hi) t
      refine congrArg σ (Subtype.ext (funext fun j => ?_))
      have hfj := congrArg (fun x : StdSimplex (p + q + 1) => x.1 j) hf
      simpa [ContinuousMap.comp_apply, ContinuousMap.coe_mk, sc, simplexCast, Nat.min_eq_left hi] using hfj
    · congr 1; ext t
      refine congrArg σ (Subtype.ext (funext fun j => ?_))
      simp only [ContinuousMap.coe_mk, sc, simplexCast, simplexFace, simplexBack]
      by_cases hj : j = i
      · rw [hj, Fin.insertNth_apply_same]
        have hlt : ¬ p + 1 ≤ i.1 := by omega
        simp [hlt]
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        rw [Fin.insertNth_apply_succAbove]
        by_cases hlt : j'.1 < i.1
        · have h1 : (i.succAbove j').1 = j'.1 := by
            rw [Fin.succAbove_of_castSucc_lt i j' (Fin.lt_def.2 hlt)]; rfl
          have h2 : ¬ p ≤ j'.1 := by omega
          have h3 : ¬ p + 1 ≤ (i.succAbove j').1 := by omega
          simp [h2, h3]
        · have h1 : (i.succAbove j').1 = j'.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc i j' (Fin.le_def.2 (by dsimp only [Fin.val_castSucc]; omega))]; rfl
          by_cases h2 : p ≤ j'.1
          · have h3 : p + 1 ≤ (i.succAbove j').1 := by omega
            simp only [h2, h3, ↓reduceIte]
            exact congrArg t.1 (Fin.ext (by dsimp only; omega))
          · have h3 : ¬ p + 1 ≤ (i.succAbove j').1 := by omega
            simp [h2, h3]
  · -- Match `p < i.1` with `b : Fin (q + 1)` (`b.succ`).
    refine Finset.sum_nbij' (fun i => ⟨i.1 - (p + 1), by omega⟩) (fun b => ⟨p + 1 + b.1, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun b _ => by simp [Finset.mem_filter]; omega)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        exact Fin.ext (by dsimp only; omega))
      (fun b _ => Fin.ext (by dsimp only; omega))
      (fun i hi => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    congr 1
    · congr 1; ext t
      refine congrArg σ (Subtype.ext (funext fun j => ?_))
      simp only [ContinuousMap.coe_mk, simplexFace, simplexFront]
      by_cases hj : j = i
      · rw [hj, Fin.insertNth_apply_same]
        have hgt : ¬ i.1 ≤ p := by omega
        simp [hgt]
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        rw [Fin.insertNth_apply_succAbove]
        by_cases hlt : j'.1 < i.1
        · have h1 : (i.succAbove j').1 = j'.1 := by
            rw [Fin.succAbove_of_castSucc_lt i j' (Fin.lt_def.2 hlt)]; rfl
          by_cases h2 : j'.1 ≤ p
          · have h3 : (i.succAbove j').1 ≤ p := by omega
            simp only [h2, h3, ↓reduceIte]
            exact congrArg t.1 (Fin.ext (by simp [Nat.min_eq_left h2, h1]))
          · have h3 : ¬ (i.succAbove j').1 ≤ p := by omega
            simp [h2, h3]
        · have h1 : (i.succAbove j').1 = j'.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc i j' (Fin.le_def.2 (by dsimp only [Fin.val_castSucc]; omega))]; rfl
          have h2 : ¬ j'.1 ≤ p := by omega
          have h3 : ¬ (i.succAbove j').1 ≤ p := by omega
          simp [h2, h3]
    · congr 1; ext t
      refine congrArg σ (Subtype.ext (funext fun j => ?_))
      simp only [ContinuousMap.coe_mk, simplexFace, simplexBack]
      by_cases hj : j = i
      · rw [hj, Fin.insertNth_apply_same]
        have hge : p ≤ i.1 := by omega
        simp only [hge, ↓reduceIte]
        have hEq : (⟨i.1 - p, by omega⟩ : Fin (q + 2)) = (⟨i.1 - (p + 1), by omega⟩ : Fin (q + 1)).succ := by
          ext; dsimp only [Fin.val_succ]; omega
        rw [hEq, Fin.insertNth_apply_same]
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        rw [Fin.insertNth_apply_succAbove]
        by_cases hlt : j'.1 < i.1
        · have h1 : (i.succAbove j').1 = j'.1 := by
            rw [Fin.succAbove_of_castSucc_lt i j' (Fin.lt_def.2 hlt)]; rfl
          by_cases h2 : p ≤ j'.1
          · have h3 : p ≤ (i.succAbove j').1 := by omega
            simp only [h2, h3, ↓reduceIte]
            have hsub : (⟨(i.succAbove j').1 - p, by omega⟩ : Fin (q + 2)) =
                (⟨i.1 - (p + 1), by omega⟩ : Fin (q + 1)).succ.succAbove ⟨j'.1 - p, by omega⟩ := by
              apply Fin.ext
              have hR : ((⟨i.1 - (p + 1), by omega⟩ : Fin (q + 1)).succ.succAbove ⟨j'.1 - p, by omega⟩).1 =
                  j'.1 - p := by
                rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by dsimp only [Fin.val_castSucc, Fin.val_succ]; omega))]; rfl
              change (i.succAbove j').1 - p = _
              rw [hR, h1]
            rw [hsub, Fin.insertNth_apply_succAbove]
          · have h3 : ¬ p ≤ (i.succAbove j').1 := by omega
            simp [h2, h3]
        · have h1 : (i.succAbove j').1 = j'.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc i j' (Fin.le_def.2 (by dsimp only [Fin.val_castSucc]; omega))]; rfl
          have h2 : p ≤ j'.1 := by omega
          have h3 : p ≤ (i.succAbove j').1 := by omega
          simp only [h2, h3, ↓reduceIte]
          have hsub : (⟨(i.succAbove j').1 - p, by omega⟩ : Fin (q + 2)) =
              (⟨i.1 - (p + 1), by omega⟩ : Fin (q + 1)).succ.succAbove ⟨j'.1 - p, by omega⟩ := by
            apply Fin.ext
            have hR : ((⟨i.1 - (p + 1), by omega⟩ : Fin (q + 1)).succ.succAbove ⟨j'.1 - p, by omega⟩).1 =
                j'.1 - p + 1 := by
              rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by dsimp only [Fin.val_castSucc, Fin.val_succ]; omega))]; rfl
            change (i.succAbove j').1 - p = _
            rw [hR, h1]; omega
          rw [hsub, Fin.insertNth_apply_succAbove]

/-- A coboundary cupped on the left with a cocycle is a coboundary. -/
theorem isCoboundary_cup_left {p q : ℕ} {c : SingularCochain Y p} {d : SingularCochain Y q}
    (hc : IsCoboundary c) (hd : IsCocycle d) :
    IsCoboundary (cochainCup c d) := by
  cases p with
  | zero =>
    have hc0 : c = 0 := hc
    subst hc0
    have hzero : cochainCup (0 : SingularCochain Y 0) d = 0 := by
      funext σ; change (0 : ZMod 2) * _ = 0; simp
    rw [hzero]
    cases q with
    | zero => rfl
    | succ q =>
      refine ⟨0, ?_⟩
      funext σ; change ∑ _i, (0 : ZMod 2) = 0; simp
  | succ p =>
    obtain ⟨b, rfl⟩ := hc
    have hEq : p + 1 + q = p + q + 1 := by ring
    have hcup := coboundary_cup b d
    rw [hd] at hcup
    have hzero_r : cochainCup b (0 : SingularCochain Y (q + 1)) = 0 := by
      funext σ; change _ * (0 : ZMod 2) = 0; simp
    rw [hzero_r, add_zero] at hcup
    have hstep : ∃ u : SingularCochain Y (p + q), coboundary u = cochainCast hEq (cochainCup (coboundary b) d) :=
      ⟨cochainCup b d, hcup⟩
    have hrew : ∀ (k₁ k₂ : ℕ) (h : k₁ = k₂) (x : SingularCochain Y k₁),
        IsCoboundary (cochainCast h x) → IsCoboundary x := by
      intro k₁ k₂ h x hx
      subst h
      exact hx
    exact hrew (p + 1 + q) (p + q + 1) hEq (cochainCup (coboundary b) d) hstep

/-- A coboundary cupped on the right with a cocycle is a coboundary. -/
theorem isCoboundary_cup_right {p q : ℕ} {c : SingularCochain Y p} {d : SingularCochain Y q}
    (hc : IsCocycle c) (hd : IsCoboundary d) :
    IsCoboundary (cochainCup c d) := by
  cases q with
  | zero =>
    have hd0 : d = 0 := hd
    subst hd0
    have hzero : cochainCup c (0 : SingularCochain Y 0) = 0 := by
      funext σ; change _ * (0 : ZMod 2) = 0; simp
    rw [hzero]
    cases p with
    | zero => rfl
    | succ p =>
      refine ⟨0, ?_⟩
      funext σ; change ∑ _i, (0 : ZMod 2) = 0; simp
  | succ q =>
    obtain ⟨b, rfl⟩ := hd
    have hcup := coboundary_cup c b
    rw [hc] at hcup
    have hzero_l : cochainCup (0 : SingularCochain Y (p + 1)) b = 0 := by
      funext σ; change (0 : ZMod 2) * _ = 0; simp
    have hzero_c : cochainCast (by ring : p + 1 + q = p + q + 1)
        (cochainCup (0 : SingularCochain Y (p + 1)) b) = 0 := by
      rw [hzero_l]; funext σ; rw [cochainCast_apply]; rfl
    rw [hzero_c, zero_add] at hcup
    exact ⟨cochainCup c b, hcup⟩

/-- Cup product of two cocycles is a cocycle. -/
theorem isCocycle_cup {p q : ℕ} {c : SingularCochain Y p} {d : SingularCochain Y q}
    (hc : IsCocycle c) (hd : IsCocycle d) : IsCocycle (cochainCup c d) := by
  unfold IsCocycle
  rw [coboundary_cup, hc, hd]
  funext σ
  have h1 : cochainCast (by ring : p + 1 + q = p + q + 1)
      (cochainCup (0 : SingularCochain Y (p + 1)) d) σ = 0 := by
    rw [cochainCast_apply]; change (0 : ZMod 2) * _ = 0; simp
  have h2 : cochainCup c (0 : SingularCochain Y (q + 1)) σ = 0 := by
    change _ * (0 : ZMod 2) = 0; simp
  change cochainCast (by ring : p + 1 + q = p + q + 1)
      (cochainCup (0 : SingularCochain Y (p + 1)) d) σ +
      cochainCup c (0 : SingularCochain Y (q + 1)) σ = 0
  rw [h1, h2, add_zero]

theorem isCocycle_cast {a b : ℕ} (h : a = b) {c : SingularCochain Y a}
    (hc : IsCocycle c) : IsCocycle (h ▸ c) := by
  subst h; exact hc

theorem isCoboundary_cast {a b : ℕ} (h : a = b) {c : SingularCochain Y a}
    (hc : IsCoboundary c) : IsCoboundary (h ▸ c) := by
  subst h; exact hc

/-- Any iterated cup power of a cocycle is a cocycle. -/
theorem isCocycle_cupPow {d : ℕ} {c : SingularCochain Y d} (hc : IsCocycle c) (p : ℕ) :
    IsCocycle (cochainCupPow c p) := by
  induction p with
  | zero =>
    funext σ
    change ∑ _i : Fin (0 * d + 2), (1 : ZMod 2) = 0
    simp only [Nat.zero_mul, Nat.zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    decide
  | succ p ih =>
    simp only [cochainCupPow]
    exact isCocycle_cast (by ring : p * d + d = (p + 1) * d) (isCocycle_cup ih hc)

/-- Monotonicity of nonzero cup powers: for a cocycle `c`, `c^p ≠ 0` (`p ≥ 1`) implies `c^1 ≠ 0`
(and more generally `c^q ≠ 0` for all `1 ≤ q ≤ p`). This implies `\omega_1^m(g) ≤ \omega_p^m(g)`
in the paper `(P)`. -/
theorem hasNonzeroCupPow_of_le {d : ℕ} {c : SingularCochain Y d} (hc : IsCocycle c)
    {q p : ℕ} (hqp : q ≤ p) (hp : HasNonzeroCupPow c p) : HasNonzeroCupPow c q := by
  induction p with
  | zero =>
    have hq0 : q = 0 := Nat.le_zero.1 hqp
    subst hq0; exact hp
  | succ p ih =>
    rcases Nat.eq_or_lt_of_le hqp with rfl | hlt
    · exact hp
    · apply ih (Nat.lt_succ_iff.1 hlt)
      intro hcob
      apply hp
      simp only [cochainCupPow]
      exact isCoboundary_cast (by ring : p * d + d = (p + 1) * d) (isCoboundary_cup_left hcob hc)

end BasicCohomology

end MinimalEquidistribution
