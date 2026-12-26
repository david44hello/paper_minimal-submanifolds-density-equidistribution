/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# Cubical complexes and singular `ℤ/2`-cohomology with cup product

We define finite cubical subcomplexes of uniform subdivisions of `[0, 1]^N`, their realizations,
vertices, neighbour relations (each vertex has at most `3^N - 1` neighbours), subdivisions, and
products with `[0, 1]`. We also construct singular `ℤ/2`-cohomology `H^k(Y; ℤ/2)` for any
topological space `Y`, together with the Alexander--Whitney cup product and pullbacks.
-/

@[expose] public section

open scoped Topology
open Set

namespace MinimalEquidistribution

/-! ### Finite cubical subcomplexes of `[0, 1]^N` -/

section Cubical

/-- The coordinate interval in `[0, 1]` corresponding to an index `c : Fin (2 * L + 1)` at
subdivision level `L ≥ 1`: even index `2k` is the singleton `{k / L}`, odd index `2k + 1` is the
closed interval `[k / L, (k + 1) / L]`. -/
def coordCell (L : ℕ) (c : Fin (2 * L + 1)) : Set ℝ :=
  let k : ℕ := c.1 / 2
  if c.1 % 2 = 0 then {(k : ℝ) / (L : ℝ)}
  else Icc ((k : ℝ) / (L : ℝ)) (((k + 1 : ℕ) : ℝ) / (L : ℝ))

/-- The closed cubical cell in `[0, 1]^N` indexed by `α : Fin N → Fin (2 * L + 1)`. -/
def cubeCell {N L : ℕ} (α : Fin N → Fin (2 * L + 1)) : Set (Fin N → ℝ) :=
  {x | ∀ i, x i ∈ coordCell L (α i)}

/-- `β` is a face of `α` if in each coordinate either `β i = α i`, or `α i = 2k + 1` is an
interval and `β i ∈ {2k, 2k + 2}` is one of its endpoints. -/
def IsCubeFace {N L : ℕ} (β α : Fin N → Fin (2 * L + 1)) : Prop :=
  ∀ i, β i = α i ∨ ((α i).1 % 2 = 1 ∧ ((β i).1 = (α i).1 - 1 ∨ (β i).1 = (α i).1 + 1))

/-- A finite cubical subcomplex of the level-`L` subdivision of `[0, 1]^N` (`L ≥ 1`): a finite set
of cells closed under taking faces. -/
structure CubicalComplex (N L : ℕ) where
  /-- The subdivision level is positive. -/
  pos : 1 ≤ L
  /-- The cells of the complex. -/
  cells : Finset (Fin N → Fin (2 * L + 1))
  /-- Closure under faces. -/
  face_closed : ∀ {α β}, α ∈ cells → IsCubeFace β α → β ∈ cells

namespace CubicalComplex

variable {N L : ℕ}

/-- The topological realization `|X| ⊆ [0, 1]^N` of a cubical complex `X`. -/
def carrier (X : CubicalComplex N L) : Set (Fin N → ℝ) :=
  ⋃ α ∈ X.cells, cubeCell α

/-- The side length `1 / L` of the level-`L` grid. -/
noncomputable def sideLength (_X : CubicalComplex N L) : ℝ :=
  1 / (L : ℝ)

/-- A cell is a `0`-cell (vertex) if every coordinate index is even. -/
def isVertex (α : Fin N → Fin (2 * L + 1)) : Prop :=
  ∀ i, (α i).1 % 2 = 0

instance decidableIsVertex (α : Fin N → Fin (2 * L + 1)) : Decidable (isVertex α) :=
  Fintype.decidableForallFintype

/-- The point in `[0, 1]^N` of a vertex cell `α`. -/
noncomputable def vertexPoint (L : ℕ) (α : Fin N → Fin (2 * L + 1)) : Fin N → ℝ :=
  fun i => (((α i).1 / 2 : ℕ) : ℝ) / (L : ℝ)

/-- Every face of a cell is geometrically contained in the cell (`IsCubeFace β α → cubeCell β ⊆ cubeCell α`). -/
theorem cubeCell_subset_of_isCubeFace {α β : Fin N → Fin (2 * L + 1)} (hL : 1 ≤ L)
    (hface : IsCubeFace β α) : cubeCell β ⊆ cubeCell α := by
  intro x hx i
  have hxi := hx i
  rcases hface i with hEq | ⟨hodd, hleft | hright⟩
  · rwa [hEq] at hxi
  · have hbeven : (β i).1 % 2 = 0 := by omega
    have hbdiv : (β i).1 / 2 = (α i).1 / 2 := by omega
    have haodd : (α i).1 % 2 ≠ 0 := by omega
    simp only [coordCell, hbeven, ↓reduceIte, mem_singleton_iff] at hxi
    simp only [coordCell, haodd, ↓reduceIte, mem_Icc]
    rw [hxi, hbdiv]
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    refine ⟨le_rfl, div_le_div_of_nonneg_right ?_ hLpos.le⟩
    exact_mod_cast Nat.le_succ _
  · have hbeven : (β i).1 % 2 = 0 := by omega
    have hbdiv : (β i).1 / 2 = (α i).1 / 2 + 1 := by omega
    have haodd : (α i).1 % 2 ≠ 0 := by omega
    simp only [coordCell, hbeven, ↓reduceIte, mem_singleton_iff] at hxi
    simp only [coordCell, haodd, ↓reduceIte, mem_Icc]
    rw [hxi, hbdiv]
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    refine ⟨div_le_div_of_nonneg_right ?_ hLpos.le, le_rfl⟩
    exact_mod_cast Nat.le_succ _

/-- A vertex point belongs to its own cell. -/
theorem vertexPoint_mem_cubeCell {v : Fin N → Fin (2 * L + 1)} (hv : isVertex v) :
    vertexPoint L v ∈ cubeCell v := by
  intro i
  simp [coordCell, vertexPoint, hv i]

/-- The finite set of vertices of `X`. -/
def vertices (X : CubicalComplex N L) : Finset (Fin N → Fin (2 * L + 1)) :=
  X.cells.filter isVertex

/-- Two vertices `v, w` of `X` are neighbours if they are distinct and lie in a common cell of `X`.
-/
def AreNeighbours (X : CubicalComplex N L) (v w : Fin N → Fin (2 * L + 1)) : Prop :=
  v ≠ w ∧ ∃ α ∈ X.cells, IsCubeFace v α ∧ IsCubeFace w α

/-- Dimension of a cell: the number of odd (interval) coordinates. -/
def cellDim (α : Fin N → Fin (2 * L + 1)) : ℕ :=
  (Finset.univ.filter fun i : Fin N => (α i).1 % 2 = 1).card

/-- A cubical complex has dimension at most `d` if every cell has dimension at most `d`. -/
def DimLe (X : CubicalComplex N L) (d : ℕ) : Prop :=
  ∀ α ∈ X.cells, cellDim α ≤ d

/-- If `v` and `w` are vertices sharing a cell `α`, then `|(v i).1 / 2 - (w i).1 / 2| ≤ 1` in each
coordinate `i`. Hence each vertex has at most `3^N - 1` neighbours. -/
theorem coord_diff_le_one_of_neighbours {X : CubicalComplex N L} {v w : Fin N → Fin (2 * L + 1)}
    (hv : isVertex v) (hw : isVertex w) (h : X.AreNeighbours v w) (i : Fin N) :
    ((v i).1 / 2 : ℤ) - ((w i).1 / 2 : ℤ) ∈ Finset.Icc (-1 : ℤ) 1 := by
  rcases h with ⟨_, α, _, hvα, hwα⟩
  have hvi := hv i
  have hwi := hw i
  rcases hvα i with h1 | ⟨hodd, h1 | h1⟩ <;> rcases hwα i with h2 | ⟨hodd', h2 | h2⟩
  · rw [h1, h2]; simp
  · rw [h1] at hvi; omega
  · rw [h1] at hvi; omega
  · rw [h2] at hwi; omega
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc]; omega
  · rw [h2] at hwi; omega
  · simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc]; omega

/-- Each vertex `v` of a cubical complex `X ⊆ [0, 1]^N` has strictly fewer than `3^N` neighbours. -/
theorem card_neighbours_lt {X : CubicalComplex N L} {v : Fin N → Fin (2 * L + 1)}
    (hv : isVertex v) (S : Finset (Fin N → Fin (2 * L + 1)))
    (hS : ∀ w ∈ S, isVertex w ∧ X.AreNeighbours v w) :
    S.card < 3 ^ N := by
  classical
  let T : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N => Finset.Icc (-1 : ℤ) 1
  have hTcard : T.card = 3 ^ N := by
    rw [Fintype.card_piFinset]
    have h3 : (Finset.Icc (-1 : ℤ) 1).card = 3 := by decide
    simp [h3]
  let φ : (Fin N → Fin (2 * L + 1)) → (Fin N → ℤ) :=
    fun w i => ((v i).1 / 2 : ℤ) - ((w i).1 / 2 : ℤ)
  have h0 : (0 : Fin N → ℤ) ∈ T := by
    rw [Fintype.mem_piFinset]
    intro i; simp
  have hmaps : ∀ w ∈ S, φ w ∈ T.erase 0 := by
    intro w hw
    rw [Finset.mem_erase, Fintype.mem_piFinset]
    refine ⟨?_, fun i => coord_diff_le_one_of_neighbours hv (hS w hw).1 (hS w hw).2 i⟩
    intro h0eq
    apply (hS w hw).2.1
    funext i
    have hi : ((v i).1 / 2 : ℤ) - ((w i).1 / 2 : ℤ) = 0 := congrFun h0eq i
    have hvi := hv i
    have hwi := (hS w hw).1 i
    exact Fin.ext (by omega)
  have hinj : Set.InjOn φ S := by
    intro w₁ hw₁ w₂ hw₂ hEq
    funext i
    have hi : ((v i).1 / 2 : ℤ) - ((w₁ i).1 / 2 : ℤ) =
        ((v i).1 / 2 : ℤ) - ((w₂ i).1 / 2 : ℤ) := congrFun hEq i
    have h1 := (hS w₁ hw₁).1 i
    have h2 := (hS w₂ hw₂).1 i
    exact Fin.ext (by omega)
  have hle : S.card ≤ (T.erase 0).card := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_erase_of_mem h0, hTcard] at hle
  have hpos : 0 < 3 ^ N := pow_pos (by norm_num) N
  omega

end CubicalComplex

end Cubical

/-! ### Singular `ℤ/2`-cohomology and Alexander--Whitney cup product -/

section SingularCohomology

/-- The standard topological `k`-simplex `Δ^k ⊆ ℝ^{k+1}`. -/
def StdSimplex (k : ℕ) : Set (Fin (k + 1) → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}

/-- The `i`-th face inclusion `δ_i : Δ^k → Δ^{k+1}` inserting `0` at index `i`. -/
def simplexFace {k : ℕ} (i : Fin (k + 2)) : StdSimplex k → StdSimplex (k + 1) :=
  fun t => ⟨i.insertNth (α := fun _ => ℝ) 0 t.1, by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        simp [t.2.1 j']
    · rw [Fin.sum_univ_succAbove _ i]
      simp [t.2.2]⟩

theorem continuous_simplexFace {k : ℕ} (i : Fin (k + 2)) : Continuous (simplexFace i) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  by_cases hj : j = i
  · subst hj
    simpa [simplexFace] using (continuous_const : Continuous fun _ : StdSimplex k => (0 : ℝ))
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    have hc : Continuous fun t : StdSimplex k => t.1 j' :=
      (continuous_apply j').comp (continuous_subtype_val : Continuous fun t : StdSimplex k => t.1)
    simpa [simplexFace] using hc

/-- The front `p`-face inclusion `Δ^p → Δ^{p+q}` padding with `0`s on the right. -/
def simplexFront (p q : ℕ) : StdSimplex p → StdSimplex (p + q) :=
  fun t => ⟨fun j => if j.1 ≤ p then t.1 ⟨min j.1 p, Nat.lt_succ_of_le (min_le_right _ _)⟩ else 0, by
    refine ⟨fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact t.2.1 _
      · exact le_rfl
    · dsimp only
      have hsum : (∑ j : Fin (p + q + 1), if j.1 ≤ p then t.1 ⟨min j.1 p, Nat.lt_succ_of_le (min_le_right _ _)⟩ else 0) =
          ∑ i : Fin (p + 1), t.1 i := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij' (fun j => ⟨min j.1 p, Nat.lt_succ_of_le (min_le_right _ _)⟩) (fun i => ⟨i.1, Nat.lt_succ_of_le ((Nat.le_of_lt_succ i.2).trans (Nat.le_add_right _ _))⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ i.2⟩
        · intro j hj
          have hle := (Finset.mem_filter.mp hj).2
          exact Fin.ext (Nat.min_eq_left hle)
        · intro i _; exact Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ i.2))
        · intro j _; rfl
      rw [hsum, t.2.2]⟩

theorem continuous_simplexFront (p q : ℕ) : Continuous (simplexFront p q) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  by_cases h : j.1 ≤ p
  · have hc : Continuous fun t : StdSimplex p => t.1 ⟨min j.1 p, Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
      (continuous_apply (⟨min j.1 p, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (p + 1))).comp
        (continuous_subtype_val : Continuous fun t : StdSimplex p => t.1)
    simpa [simplexFront, h] using hc
  · simpa [simplexFront, h] using (continuous_const : Continuous fun _ : StdSimplex p => (0 : ℝ))

/-- The back `q`-face inclusion `Δ^q → Δ^{p+q}` padding with `0`s on the left. -/
def simplexBack (p q : ℕ) : StdSimplex q → StdSimplex (p + q) :=
  fun t => ⟨fun j => if p ≤ j.1 then t.1 ⟨j.1 - p, Nat.lt_succ_of_le (Nat.sub_le_iff_le_add'.mpr (Nat.le_of_lt_succ j.2))⟩ else 0, by
    refine ⟨fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact t.2.1 _
      · exact le_rfl
    · dsimp only
      have hsum : (∑ j : Fin (p + q + 1), if p ≤ j.1 then t.1 ⟨j.1 - p, Nat.lt_succ_of_le (Nat.sub_le_iff_le_add'.mpr (Nat.le_of_lt_succ j.2))⟩ else 0) =
          ∑ i : Fin (q + 1), t.1 i := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij' (fun j => ⟨j.1 - p, Nat.lt_succ_of_le (Nat.sub_le_iff_le_add'.mpr (Nat.le_of_lt_succ j.2))⟩) (fun i => ⟨p + i.1, Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.le_of_lt_succ i.2) p)⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right p i.val⟩
        · intro j hj
          have hle := (Finset.mem_filter.mp hj).2
          exact Fin.ext (Nat.add_sub_of_le hle)
        · intro i _; exact Fin.ext (Nat.add_sub_cancel_left p i.1)
        · intro j _; rfl
      rw [hsum, t.2.2]⟩

theorem continuous_simplexBack (p q : ℕ) : Continuous (simplexBack p q) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  by_cases h : p ≤ j.1
  · have hc : Continuous fun t : StdSimplex q => t.1 ⟨j.1 - p, Nat.lt_succ_of_le (Nat.sub_le_iff_le_add'.mpr (Nat.le_of_lt_succ j.2))⟩ :=
      (continuous_apply (⟨j.1 - p, Nat.lt_succ_of_le (Nat.sub_le_iff_le_add'.mpr (Nat.le_of_lt_succ j.2))⟩ : Fin (q + 1))).comp
        (continuous_subtype_val : Continuous fun t : StdSimplex q => t.1)
    simpa [simplexBack, h] using hc
  · simpa [simplexBack, h] using (continuous_const : Continuous fun _ : StdSimplex q => (0 : ℝ))

/-- A singular `k`-cochain on a topological space `Y` with coefficients in `ℤ/2`. -/
def SingularCochain (Y : Type*) [TopologicalSpace Y] (k : ℕ) : Type _ :=
  C(StdSimplex k, Y) → ZMod 2

instance {Y : Type*} [TopologicalSpace Y] {k : ℕ} : AddCommGroup (SingularCochain Y k) :=
  Pi.addCommGroup

/-- The coboundary operator `δ : C^k(Y; ℤ/2) → C^{k+1}(Y; ℤ/2)`. -/
def coboundary {Y : Type*} [TopologicalSpace Y] {k : ℕ}
    (c : SingularCochain Y k) : SingularCochain Y (k + 1) :=
  fun σ => ∑ i : Fin (k + 2), c (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩)

/-- A singular `k`-cocycle is a cochain with `δ c = 0`. -/
def IsCocycle {Y : Type*} [TopologicalSpace Y] {k : ℕ} (c : SingularCochain Y k) : Prop :=
  coboundary c = 0

/-- A singular `k`-coboundary (`k = 0` has only `0`; `k + 1` is `δ b`). -/
def IsCoboundary {Y : Type*} [TopologicalSpace Y] : ∀ {k : ℕ}, SingularCochain Y k → Prop
  | 0, c => c = 0
  | _ + 1, c => ∃ b, coboundary b = c

/-- The subgroup of singular `k`-cocycles. -/
def Cocycle (Y : Type*) [TopologicalSpace Y] (k : ℕ) : Type _ :=
  {c : SingularCochain Y k // IsCocycle c}

/-- Cohomologous cocycles differ by a coboundary. -/
def Cohomologous {Y : Type*} [TopologicalSpace Y] {k : ℕ} (c₁ c₂ : Cocycle Y k) : Prop :=
  IsCoboundary (c₁.1 - c₂.1)

/-- Pullback of singular `k`-cochains along a continuous map `f : C(X, Y)`. -/
def cochainPullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
    (f : C(X, Y)) (c : SingularCochain Y k) : SingularCochain X k :=
  fun σ => c (f.comp σ)

/-- The Alexander--Whitney cup product of singular `ℤ/2`-cochains. -/
def cochainCup {Y : Type*} [TopologicalSpace Y] {p q : ℕ}
    (c : SingularCochain Y p) (d : SingularCochain Y q) : SingularCochain Y (p + q) :=
  fun σ =>
    c (σ.comp ⟨simplexFront p q, continuous_simplexFront p q⟩) *
    d (σ.comp ⟨simplexBack p q, continuous_simplexBack p q⟩)

/-- The `p`-th iterated cup power of a `d`-cochain `c` (in degree `p * d`). -/
def cochainCupPow {Y : Type*} [TopologicalSpace Y] {d : ℕ}
    (c : SingularCochain Y d) : (p : ℕ) → SingularCochain Y (p * d)
  | 0 => fun _ => 1
  | p + 1 =>
    have hEq : p * d + d = (p + 1) * d := by ring
    hEq ▸ cochainCup (cochainCupPow c p) c

/-- A cocycle `c` has nonzero `p`-th cup power in `H^{p d}(Y; ℤ/2)` if `c^p` is not a coboundary. -/
def HasNonzeroCupPow {Y : Type*} [TopologicalSpace Y] {d : ℕ}
    (c : SingularCochain Y d) (p : ℕ) : Prop :=
  ¬ IsCoboundary (cochainCupPow c p)

end SingularCohomology

end MinimalEquidistribution
