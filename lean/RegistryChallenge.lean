-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-- Author: Dave Goel
module
public import Mathlib
@[expose] public section
-- Six main results on density, equidistribution and the envelope of widths.
-- Theorem 1.2 is included in the existence conclusions. Additional goals justify definitions.
-- The six results concern closed connected smooth manifolds with n ≥ 2, 1 ≤ m ≤ n − 1.
-- All six take a chosen width generator and the geometric inputs listed in their signatures,
-- including local stable compactness for varying metrics. Theorems 1.1, 1.4 and 1.5 and
-- Corollary 1.3 also take the Weyl law for the very same choice in each dimension.
-- Identification with the degree-one collapse class is external.
-- A width generator is a cocycle that is not a coboundary. At every metric its first
-- width is positive and its positive-index widths are finite.
-- A piece has Borel domain and image, compact domain closure and an injective parametrization
-- on the domain. On an open neighborhood of the closure the map is C¹, with injective
-- differential on the closure. A representative is a sequence of such pieces with disjoint
-- images and finite summed mass at every metric. Equivalence means equality of the measures
-- on the plane bundle for every metric. For the two Borel restriction identities any smooth
-- symmetric tensor is allowed, with density zero at a negative Gram determinant.
open scoped Manifold ContDiff Topology UniformConvergence
open MeasureTheory Set
namespace DistinctAreas
abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin m)
section Tensors
variable (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]
abbrev BilinearSection := Cₛ^∞⟮𝓡 n; Eu n →L[ℝ] Eu n →L[ℝ] ℝ,
    fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ⟯
set_option synthInstance.maxHeartbeats 200000 in
noncomputable instance : AddCommGroup (BilinearSection n M) := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
noncomputable instance : Module ℝ (BilinearSection n M) := inferInstance
def SymTensor : Submodule ℝ (BilinearSection n M) where
  carrier := {k | ∀ (x : M) (v w : TangentSpace (𝓡 n) x), k x v w = k x w v}
  add_mem' := fun {a b} ha hb x v w => by
    have h1 := ha x v w
    have h2 := hb x v w
    simp [h1, h2]
  zero_mem' := fun x v w => by simp
  smul_mem' := fun c a ha x v w => by
    have h1 := ha x v w
    simp [h1]
noncomputable instance : AddCommGroup (SymTensor n M) := Submodule.addCommGroup _
noncomputable instance : Module ℝ (SymTensor n M) := Submodule.module _
set_option synthInstance.maxHeartbeats 200000 in
noncomputable instance : SMul ℝ (SymTensor n M) := Submodule.smul _
abbrev SmoothFun := C^∞⟮𝓡 n, M; 𝓘(ℝ), ℝ⟯
variable {n M}
noncomputable def SymTensor.coord (k : SymTensor n M) (p : M) (y : Eu n) :
    Eu n →L[ℝ] Eu n →L[ℝ] ℝ :=
  let D : Eu n →L[ℝ] Eu n := mfderiv (𝓡 n) (𝓡 n) (chartAt (Eu n) p).symm y
  let b : Eu n →L[ℝ] Eu n →L[ℝ] ℝ := k.1 ((chartAt (Eu n) p).symm y)
  b.bilinearComp D D
@[instance_reducible]
noncomputable def smoothTopology {S F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (rep : S → M → Eu n → F) : TopologicalSpace S := ⨅ (p : M) (j : ℕ), TopologicalSpace.induced
    (fun s => UniformOnFun.ofFun {K : Set (chartAt (Eu n) p).target | IsCompact K}
      fun y => iteratedFDeriv ℝ j (rep s p) y) inferInstance
noncomputable instance : TopologicalSpace (SymTensor n M) := smoothTopology SymTensor.coord
noncomputable instance : TopologicalSpace (SmoothFun n M) := smoothTopology fun u p y => u ((chartAt (Eu n) p).symm y)
variable (n M) in
def Met : Set (SymTensor n M) := {g | ∀ (x : M) (v : TangentSpace (𝓡 n) x), v ≠ 0 → 0 < g.1 x v v}
end Tensors
section Conformal
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]
noncomputable def conformal (u : SmoothFun n M) (g : SymTensor n M) : SymTensor n M :=
  ⟨⟨fun x => Real.exp (2 * u x) • g.1 x, by
      have h1 : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun x => Real.exp (2 * u x) :=
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp u.contMDiff
      exact h1.smul_section g.1.contMDiff⟩, fun x v w => by
    have h := g.2 x v w
    change Real.exp (2 * u x) • (g.1 x v w) = Real.exp (2 * u x) • (g.1 x w v)
    rw [h]⟩
end Conformal
def IsShy {E : Type} [AddCommGroup E] [TopologicalSpace E] (S : Set E) : Prop := MeasurableSet[borel E] S ∧
    ∃ μ : @Measure E (borel E), μ univ = 1 ∧ (∃ K, IsCompact K ∧ μ Kᶜ = 0) ∧
      ∀ g : E, μ {x | x + g ∈ S} = 0
section Varifolds
variable (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M]
structure Plane where
  pt : M
  dir : Submodule ℝ (TangentSpace (𝓡 n) pt)
def EuclideanEmbedding (N : ℕ) := {e : M → Eu N // ContMDiff (𝓡 n) (𝓡 N) ∞ e ∧ Function.Injective e ∧
    ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 N) e x)}
variable {n M} in
noncomputable def EuclideanEmbedding.image {N : ℕ} (e : EuclideanEmbedding n M N)
    (P : Plane n M) : Submodule ℝ (Eu N) := P.dir.map (mfderiv (𝓡 n) (𝓡 N) e.1 P.pt).toLinearMap
noncomputable instance : TopologicalSpace (Plane n M) := ⨅ (N : ℕ) (e : EuclideanEmbedding n M N), TopologicalSpace.induced
    (fun P : Plane n M => (e.1 P.pt, (e.image P).starProjection)) inferInstance
noncomputable instance : MeasurableSpace (Plane n M) := borel _
instance : BorelSpace (Plane n M) := ⟨rfl⟩
variable {n M} [IsManifold (𝓡 n) ∞ M] {m : ℕ}
def gram (g : SymTensor n M) (x : M) {ι : Type} (v : ι → TangentSpace (𝓡 n) x) : Matrix ι ι ℝ := Matrix.of fun i j => g.1 x (v i) (v j)
noncomputable def areaDensity (g : SymTensor n M) (F : Eu m → M) (y : Eu m) : ℝ := √(gram g (F y) fun i : Fin m =>
    mfderiv (𝓡 m) (𝓡 n) F y (EuclideanSpace.single i (1 : ℝ))).det
noncomputable def pieceVarifold (g : SymTensor n M) (F : Eu m → M) (K : Set (Eu m)) :
    Measure (Plane n M) := ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g F y)).map
    fun y => ⟨F y, (mfderiv (𝓡 m) (𝓡 n) F y).range⟩
def IsIntegralVarifold (m : ℕ) (g : SymTensor n M) (V : Measure (Plane n M)) : Prop := V univ ≠ ⊤ ∧ ∃ (F : ℕ → Eu m → M) (K : ℕ → Set (Eu m)),
    (∀ j, IsCompact (K j) ∧ InjOn (F j) (K j) ∧ ∃ O, IsOpen O ∧ K j ⊆ O ∧
      ContMDiffOn (𝓡 m) (𝓡 n) 1 (F j) O ∧
      ∀ y ∈ K j, Function.Injective (mfderiv (𝓡 m) (𝓡 n) (F j) y)) ∧
    V = Measure.sum fun j => pieceVarifold g (F j) (K j)
noncomputable def planeJacobian (g : SymTensor n M) (φ : M → M) (P : Plane n M) : ℝ :=
  √((gram g (φ P.pt) fun i => mfderiv (𝓡 n) (𝓡 n) φ P.pt (Module.finBasis ℝ P.dir i)).det /
    (gram g P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)).det)
def IsStationary (g : SymTensor n M) (V : Measure (Plane n M)) : Prop :=
  V univ ≠ ⊤ ∧ ∀ Φ : ℝ × M → M, ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ → (∀ x, Φ (0, x) = x) →
    HasDerivAt (fun s => ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) 0 0
end Varifolds
section Immersions
structure ClosedManifold (m : ℕ) where
  carrier : Type
  [top : TopologicalSpace carrier]
  [charts : ChartedSpace (Eu m) carrier]
  [smooth : IsManifold (𝓡 m) ∞ carrier]
  [compact : CompactSpace carrier]
  [hausdorff : T2Space carrier]
  [nonempty : Nonempty carrier]
attribute [instance] ClosedManifold.top ClosedManifold.charts ClosedManifold.smooth
  ClosedManifold.compact ClosedManifold.hausdorff ClosedManifold.nonempty
instance {m : ℕ} : CoeSort (ClosedManifold m) Type := ⟨ClosedManifold.carrier⟩
instance {m : ℕ} (S : ClosedManifold m) : MeasurableSpace S := borel _
instance {m : ℕ} (S : ClosedManifold m) : BorelSpace S := ⟨rfl⟩
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]
  {m : ℕ}
def IsAreaMeasure (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) (μ : Measure S) : Prop :=
  ∀ (p : S) (A : Set S), MeasurableSet A → A ⊆ (chartAt (Eu m) p).source →
    μ A = ∫⁻ y in chartAt (Eu m) p '' A,
      ENNReal.ofReal (areaDensity g (f ∘ (chartAt (Eu m) p).symm) y)
open scoped Classical in
noncomputable def areaMeasure (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) : Measure S :=
  if h : ∃ μ, IsAreaMeasure g S f μ then h.choose else 0
end Immersions
section Paths
open Bundle
variable {n : ℕ} {M : ClosedManifold n}
def IsSmoothPath (γ : ℝ → SymTensor n M) : Prop := ContMDiff (𝓘(ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, Eu n →L[ℝ] Eu n →L[ℝ] ℝ)) ∞
    fun p : ℝ × M => TotalSpace.mk' (Eu n →L[ℝ] Eu n →L[ℝ] ℝ)
      (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)
      p.2 ((γ p.1).1 p.2)
structure HasPathDeriv (γ γ' : ℝ → SymTensor n M) : Prop where
  smooth : IsSmoothPath γ
  smooth_deriv : IsSmoothPath γ'
  hasDerivAt : ∀ (t : ℝ) (p : M) (v w : TangentSpace (𝓡 n) p),
    HasDerivAt (fun s => (γ s).1 p v w) ((γ' t).1 p v w) t
noncomputable def planeTrace (g k : SymTensor n M) (P : Plane n M) : ℝ :=
  ((gram g P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt))⁻¹ *
    gram k P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)).trace
noncomputable def massDerivative (g k : SymTensor n M) (V : Measure (Plane n M)) : ℝ := ∫ P, planeTrace g k P / 2 ∂V
variable (M) in
structure ContinuousTensor where
  form : ∀ x : M, TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ
  symm : ∀ (x : M) (v w : TangentSpace (𝓡 n) x), form x v w = form x w v
  continuous : Continuous fun x : M => TotalSpace.mk' (Eu n →L[ℝ] Eu n →L[ℝ] ℝ)
    (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) x (form x)
noncomputable def ContinuousTensor.trace (k : ContinuousTensor M) (g : SymTensor n M)
    (P : Plane n M) : ℝ := ((gram g P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt))⁻¹ *
    Matrix.of fun i j => k.form P.pt (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)
      (Module.finBasis ℝ P.dir j : TangentSpace (𝓡 n) P.pt)).trace
end Paths
open scoped ENNReal symmDiff
section Hausdorff
variable {X : Type}
noncomputable def setDiam (d : X → X → ℝ≥0∞) (A : Set X) : ℝ≥0∞ := ⨆ (x ∈ A) (y ∈ A), d x y
noncomputable def hausdorffArea (d : X → X → ℝ≥0∞) (m : ℕ) (A : Set X) : ℝ≥0∞ :=
  Measure.addHaarScalarFactor (volume : Measure (Eu m)) (Measure.hausdorffMeasure m) *
    ⨆ (r : ℝ≥0∞) (_ : 0 < r), ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ i, t i) (_ : ∀ i, setDiam d (t i) ≤ r),
      ∑' i, ⨆ _ : (t i).Nonempty, setDiam d (t i) ^ m
end Hausdorff
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
noncomputable def pathLength [IsManifold (𝓡 n) ∞ M] (g : SymTensor n M) (γ : ℝ → M) : ℝ≥0∞ := ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal
    √(g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)))
noncomputable def riemDist [IsManifold (𝓡 n) ∞ M] (g : SymTensor n M) (x y : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (_ : ContMDiff 𝓘(ℝ) (𝓡 n) 1 γ ∧ γ 0 = x ∧ γ 1 = y), pathLength g γ
end DistinctAreas
namespace MinimalEquidistribution
open DistinctAreas
abbrev TestForm (N k : ℕ) := {η : Eu N → Eu N [⋀^Fin k]→L[ℝ] ℝ // ContDiff ℝ ∞ η ∧ HasCompactSupport η}
noncomputable def testDifferential {N k : ℕ} (η : TestForm N k) :
    Eu N → Eu N [⋀^Fin (k + 1)]→L[ℝ] ℝ := extDeriv η.1
variable {n : ℕ} {M : ClosedManifold n}
noncomputable def embeddedPlaneDist {N : ℕ} (e : EuclideanEmbedding n M N) (P Q : Plane n M) : ℝ :=
  dist (e.1 P.pt) (e.1 Q.pt) + dist (e.image P).starProjection (e.image Q).starProjection
def isOrthonormalChartAtZero (g : SymTensor n M) (ψ : Eu n → M) : Prop := ∀ u v : Eu n, g.1 (ψ 0) (mfderiv (𝓡 n) (𝓡 n) ψ 0 u)
    (mfderiv (𝓡 n) (𝓡 n) ψ 0 v) = inner ℝ u v
end MinimalEquidistribution
open scoped ENNReal BoundedContinuousFunction
open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter
namespace DistinctAreas
variable {n : ℕ} {M : ClosedManifold n}
structure Ambient (M : ClosedManifold n) where
  N : ℕ
  e : EuclideanEmbedding n M N
  O : Set (Eu N)
  ρ : Eu N → M
  χ : Eu N → ℝ
  O₁ : Set (Eu N)
  isOpen : IsOpen O
  smooth : ContMDiffOn (𝓡 N) (𝓡 n) ∞ ρ O
  retract : ∀ p, ρ (e.1 p) = p
  cutoff_smooth : ContDiff ℝ ∞ χ
  cutoff_compact : HasCompactSupport χ
  cutoff_support : tsupport χ ⊆ O
  cutoff_range : ∀ z, χ z ∈ Icc (0 : ℝ) 1
  isOpen_one : IsOpen O₁
  range_subset : range e.1 ⊆ O₁
  cutoff_one : ∀ z ∈ O₁, χ z = 1
variable (M) in
-- Euclidean embedding data exist for a closed manifold.
theorem nonempty_ambient : Nonempty (Ambient M) := by sorry
variable {m : ℕ}
def VarifoldTendsto (V : ℕ → Measure (Plane n M)) (W : Measure (Plane n M)) : Prop :=
  ∀ φ : Plane n M →ᵇ ℝ, Tendsto (fun j => ∫ P, φ P ∂V j) atTop (𝓝 (∫ P, φ P ∂W))
noncomputable def totalVolume (g : SymTensor n M) : ℝ := (areaMeasure g M id).real univ
theorem conformal_mem_Met (u : SmoothFun n M) {g₀ : SymTensor n M} (h₀ : g₀ ∈ Met n M) :
    conformal u g₀ ∈ Met n M := by
  intro x v hv
  change 0 < Real.exp (2 * u x) * g₀.1 x v v
  exact mul_pos (Real.exp_pos _) (h₀ x v hv)
end DistinctAreas
open scoped Topology
open Set
namespace MinimalEquidistribution
def coordCell (L : ℕ) (c : Fin (2 * L + 1)) : Set ℝ :=
  let k : ℕ := c.1 / 2
  if c.1 % 2 = 0 then {(k : ℝ) / (L : ℝ)}
  else Icc ((k : ℝ) / (L : ℝ)) (((k + 1 : ℕ) : ℝ) / (L : ℝ))
def cubeCell {N L : ℕ} (α : Fin N → Fin (2 * L + 1)) : Set (Fin N → ℝ) := {x | ∀ i, x i ∈ coordCell L (α i)}
def IsCubeFace {N L : ℕ} (β α : Fin N → Fin (2 * L + 1)) : Prop :=
  ∀ i, β i = α i ∨ ((α i).1 % 2 = 1 ∧ ((β i).1 = (α i).1 - 1 ∨ (β i).1 = (α i).1 + 1))
structure CubicalComplex (N L : ℕ) where
  pos : 1 ≤ L
  cells : Finset (Fin N → Fin (2 * L + 1))
  face_closed : ∀ {α β}, α ∈ cells → IsCubeFace β α → β ∈ cells
namespace CubicalComplex
variable {N L : ℕ}
def carrier (X : CubicalComplex N L) : Set (Fin N → ℝ) := ⋃ α ∈ X.cells, cubeCell α
def isVertex (α : Fin N → Fin (2 * L + 1)) : Prop := ∀ i, (α i).1 % 2 = 0
instance decidableIsVertex (α : Fin N → Fin (2 * L + 1)) : Decidable (isVertex α) := Fintype.decidableForallFintype
noncomputable def vertexPoint (L : ℕ) (α : Fin N → Fin (2 * L + 1)) : Fin N → ℝ := fun i => (((α i).1 / 2 : ℕ) : ℝ) / (L : ℝ)
def vertices (X : CubicalComplex N L) : Finset (Fin N → Fin (2 * L + 1)) := X.cells.filter isVertex
def AreNeighbours (X : CubicalComplex N L) (v w : Fin N → Fin (2 * L + 1)) : Prop := v ≠ w ∧ ∃ α ∈ X.cells, IsCubeFace v α ∧ IsCubeFace w α
def cellDim (α : Fin N → Fin (2 * L + 1)) : ℕ := (Finset.univ.filter fun i : Fin N => (α i).1 % 2 = 1).card
def DimLe (X : CubicalComplex N L) (d : ℕ) : Prop := ∀ α ∈ X.cells, cellDim α ≤ d
end CubicalComplex
def StdSimplex (k : ℕ) : Set (Fin (k + 1) → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}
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
-- The front face inclusion is continuous.
theorem continuous_simplexFront (p q : ℕ) : Continuous (simplexFront p q) := by sorry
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
-- The back face inclusion is continuous.
theorem continuous_simplexBack (p q : ℕ) : Continuous (simplexBack p q) := by sorry
def SingularCochain (Y : Type*) [TopologicalSpace Y] (k : ℕ) : Type _ := C(StdSimplex k, Y) → ZMod 2
instance {Y : Type*} [TopologicalSpace Y] {k : ℕ} : AddCommGroup (SingularCochain Y k) := Pi.addCommGroup
def coboundary {Y : Type*} [TopologicalSpace Y] {k : ℕ}
    (c : SingularCochain Y k) : SingularCochain Y (k + 1) := fun σ => ∑ i : Fin (k + 2), c (σ.comp ⟨simplexFace i, continuous_simplexFace i⟩)
def IsCocycle {Y : Type*} [TopologicalSpace Y] {k : ℕ} (c : SingularCochain Y k) : Prop := coboundary c = 0
def IsCoboundary {Y : Type*} [TopologicalSpace Y] : ∀ {k : ℕ}, SingularCochain Y k → Prop
  | 0, c => c = 0
  | _ + 1, c => ∃ b, coboundary b = c
def Cocycle (Y : Type*) [TopologicalSpace Y] (k : ℕ) : Type _ := {c : SingularCochain Y k // IsCocycle c}
def cochainPullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
    (f : C(X, Y)) (c : SingularCochain Y k) : SingularCochain X k := fun σ => c (f.comp σ)
def cochainCup {Y : Type*} [TopologicalSpace Y] {p q : ℕ}
    (c : SingularCochain Y p) (d : SingularCochain Y q) : SingularCochain Y (p + q) := fun σ =>
    c (σ.comp ⟨simplexFront p q, continuous_simplexFront p q⟩) *
    d (σ.comp ⟨simplexBack p q, continuous_simplexBack p q⟩)
def cochainCupPow {Y : Type*} [TopologicalSpace Y] {d : ℕ}
    (c : SingularCochain Y d) : (p : ℕ) → SingularCochain Y (p * d)
  | 0 => fun _ => 1
  | p + 1 =>
    have hEq : p * d + d = (p + 1) * d := by ring
    hEq ▸ cochainCup (cochainCupPow c p) c
def HasNonzeroCupPow {Y : Type*} [TopologicalSpace Y] {d : ℕ}
    (c : SingularCochain Y d) (p : ℕ) : Prop := ¬ IsCoboundary (cochainCupPow c p)
end MinimalEquidistribution
open scoped Topology
open MeasureTheory Set
namespace MinimalEquidistribution
open DistinctAreas
variable {n : ℕ} {M : ClosedManifold n}
noncomputable def planeEmbed (A : Ambient M) (P : Plane n M) :
    Eu A.N × (Eu A.N →L[ℝ] Eu A.N) := (A.e.1 P.pt, (A.e.image P).starProjection)
noncomputable def planeDist (A : Ambient M) (P Q : Plane n M) : ℝ := embeddedPlaneDist A.e P Q
noncomputable def canonicalAmbient (M : ClosedManifold n) : Ambient M := (nonempty_ambient M).some
noncomputable abbrev planeDist0 (M : ClosedManifold n) (P Q : Plane n M) : ℝ := planeDist (canonicalAmbient M) P Q
def IsPittsTest (M : ClosedManifold n) (f : Plane n M → ℝ) : Prop := (∀ P, |f P| ≤ 1) ∧ ∀ P Q, |f P - f Q| ≤ planeDist0 M P Q
noncomputable def pittsDist (V W : Measure (Plane n M)) : ℝ :=
  sSup {r : ℝ | ∃ f : Plane n M → ℝ, IsPittsTest M f ∧ r = |∫ P, f P ∂V - ∫ P, f P ∂W|}
end MinimalEquidistribution
open scoped Manifold ContDiff Topology ENNReal symmDiff
open MeasureTheory Set
namespace MinimalEquidistribution
open DistinctAreas
variable {n m : ℕ} {M : ClosedManifold n}
def IsC1Piece (m : ℕ) (M : ClosedManifold n) (F : Eu m → M) (K : Set (Eu m)) : Prop :=
  MeasurableSet K ∧ MeasurableSet[borel M] (F '' K) ∧ InjOn F K ∧
    ∃ O : Set (Eu m), IsOpen O ∧ closure K ⊆ O ∧ IsCompact (closure K) ∧
      ContMDiffOn (𝓡 m) (𝓡 n) 1 F O ∧
      ∀ y ∈ closure K, Function.Injective (mfderiv (𝓡 m) (𝓡 n) F y)
theorem IsC1Piece.empty (F : Eu m → M) : IsC1Piece m M F ∅ := by
  refine ⟨MeasurableSet.empty, by simp, Set.injOn_empty F, ∅, isOpen_empty, by simp,
    by simp, contMDiffOn_empty, fun y hy => by simp at hy⟩
-- A Borel restriction retains each rectifiable piece.
theorem IsC1Piece.inter_preimage {F : Eu m → M} {K : Set (Eu m)} (h : IsC1Piece m M F K)
    {B : Set M} (hB : MeasurableSet[borel M] B) :
    IsC1Piece m M F (K ∩ F ⁻¹' B) := by sorry
-- Borel restriction of a C¹ piece commutes with forming its varifold.
theorem pieceVarifold_restrict_pt (g : SymTensor n M) {F : Eu m → M} {K : Set (Eu m)}
    (h : IsC1Piece m M F K) {B : Set M} (hB : MeasurableSet[borel M] B) :
    (pieceVarifold g F K).restrict (Plane.pt ⁻¹' B) = pieceVarifold g F (K ∩ F ⁻¹' B) := by sorry
structure RectRep (m : ℕ) (M : ClosedManifold n) where
  F : ℕ → Eu m → M
  K : ℕ → Set (Eu m)
  piece : ∀ j, IsC1Piece m M (F j) (K j)
  disjoint : Pairwise fun i j => Disjoint (F i '' K i) (F j '' K j)
  finite : ∀ g ∈ Met n M, (Measure.sum fun j => pieceVarifold g (F j) (K j)) univ ≠ ⊤
namespace RectRep
def carrier (R : RectRep m M) : Set M := ⋃ j, R.F j '' R.K j
theorem measurableSet_carrier (R : RectRep m M) : MeasurableSet[borel M] R.carrier := MeasurableSet.iUnion fun j => (R.piece j).2.1
noncomputable def varifold (g : SymTensor n M) (R : RectRep m M) : Measure (Plane n M) := Measure.sum fun j => pieceVarifold g (R.F j) (R.K j)
noncomputable def zero (m : ℕ) (M : ClosedManifold n) : RectRep m M where
  F := fun _ _ => Classical.arbitrary M
  K := fun _ => ∅
  piece := fun _ => IsC1Piece.empty _
  disjoint := fun _ _ _ => by simp
  finite := fun g _ => by simp [pieceVarifold]
def restrict (R : RectRep m M) (B : Set M) (hB : MeasurableSet[borel M] B) : RectRep m M where
  F := R.F
  K := fun j => R.K j ∩ R.F j ⁻¹' B
  piece := fun j => (R.piece j).inter_preimage hB
  disjoint := fun i j hij =>
    (R.disjoint hij).mono (image_mono inter_subset_left) (image_mono inter_subset_left)
  finite := fun g hg => by
    refine ne_top_of_le_ne_top (R.finite g hg) ?_
    rw [Measure.sum_apply _ MeasurableSet.univ, Measure.sum_apply _ MeasurableSet.univ]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [← pieceVarifold_restrict_pt g (R.piece j) hB]
    exact Measure.restrict_le_self univ
-- Borel restriction commutes with summing the varifolds of the pieces.
theorem varifold_restrict (g : SymTensor n M) (R : RectRep m M)
    {B : Set M} (hB : MeasurableSet[borel M] B) :
    (R.restrict B hB).varifold g = (R.varifold g).restrict (Plane.pt ⁻¹' B) := by sorry
def Equiv (R₁ R₂ : RectRep m M) : Prop := ∀ g ∈ Met n M, R₁.varifold g = R₂.varifold g
instance setoid (m : ℕ) (M : ClosedManifold n) : Setoid (RectRep m M) where
  r := Equiv
  iseqv := ⟨fun _ _ _ => rfl, fun h g hg => (h g hg).symm, fun h₁ h₂ g hg => (h₁ g hg).trans (h₂ g hg)⟩
end RectRep
def RectChain (m : ℕ) (M : ClosedManifold n) : Type := Quotient (RectRep.setoid m M)
namespace RectChain
noncomputable def varifold (g : SymTensor n M) (hg : g ∈ Met n M) (S : RectChain m M) :
    Measure (Plane n M) := Quotient.lift (fun R => R.varifold g) (fun _ _ (h : RectRep.Equiv _ _) => h g hg) S
noncomputable def mass (g : SymTensor n M) (hg : g ∈ Met n M) (S : RectChain m M) : ℝ≥0∞ := (S.varifold g hg) univ
def restrict (S : RectChain m M) (B : Set M) (hB : MeasurableSet[borel M] B) : RectChain m M :=
  Quotient.lift (fun R => Quotient.mk _ (R.restrict B hB))
    (fun R₁ R₂ (h : RectRep.Equiv R₁ R₂) => Quotient.sound fun g hg => by
      rw [RectRep.varifold_restrict, RectRep.varifold_restrict, h g hg]) S
end RectChain
end MinimalEquidistribution
open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter
namespace MinimalEquidistribution
open DistinctAreas
variable {n m : ℕ} {M : ClosedManifold n}
namespace RectRep
-- Interleaving the complementary restrictions preserves disjointness and finite mass at each metric.
theorem symmDiff_properties (R₁ R₂ : RectRep m M) :
  let A := R₁.restrict R₂.carrierᶜ R₂.measurableSet_carrier.compl
  let B := R₂.restrict R₁.carrierᶜ R₁.measurableSet_carrier.compl
  let F := fun j : ℕ => if j % 2 = 0 then A.F (j / 2) else B.F (j / 2)
  let K := fun j : ℕ => if j % 2 = 0 then A.K (j / 2) else B.K (j / 2)
  (Pairwise fun i j => Disjoint (F i '' K i) (F j '' K j)) ∧
    ∀ g ∈ Met n M, (Measure.sum fun j => pieceVarifold g (F j) (K j)) univ ≠ ⊤ := by sorry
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
-- For equivalent pairs of representatives, the symmetric differences are equivalent.
theorem symmDiff_equiv {R₁ R₁' R₂ R₂' : RectRep m M}
    (h₁ : R₁.Equiv R₁') (h₂ : R₂.Equiv R₂') :
    (R₁.symmDiff R₂).Equiv (R₁'.symmDiff R₂') := by sorry
end RectRep
end MinimalEquidistribution
@[expose] public section
open scoped Manifold ContDiff
open DistinctAreas
namespace MinimalEquidistribution.RegistryInstances
scoped instance (priority := 2000) realComm : SMulCommClass ℝ ℝ ℝ := inferInstance
scoped instance (priority := 2000) realContinuous : ContinuousSMul ℝ ℝ := inferInstance
scoped instance (priority := 2000) euFinite (n : ℕ) : Module.Finite ℝ (Eu n) := inferInstance
scoped instance (priority := 2000) euBorel (n : ℕ) : BorelSpace (Eu n) := inferInstance
scoped instance (priority := 2000) two : (1 + 1 : ℕ).AtLeastTwo := inferInstance
variable {n : ℕ} (M : ClosedManifold n)
scoped instance (priority := 2000) cOne : IsManifold (𝓡 n) 1 M := inferInstance
scoped instance (priority := 2000) tan : VectorBundle ℝ (Eu n) (TangentSpace (𝓡 n) : M → Type) := inferInstance
scoped instance (priority := 2000) triv : VectorBundle ℝ ℝ (Bundle.Trivial M ℝ) := inferInstance
scoped instance (priority := 2000) cotan :
    VectorBundle ℝ (Eu n →L[ℝ] ℝ) (fun x : M => TangentSpace (𝓡 n) x →L[ℝ] ℝ) := inferInstance
scoped instance (priority := 2000) cotanAdd (x : M) : IsTopologicalAddGroup (TangentSpace (𝓡 n) x →L[ℝ] ℝ) := inferInstance
scoped instance (priority := 2000) cotanSmul (x : M) : ContinuousSMul ℝ (TangentSpace (𝓡 n) x →L[ℝ] ℝ) := inferInstance
end MinimalEquidistribution.RegistryInstances
open scoped Manifold ContDiff Topology ENNReal symmDiff
open MeasureTheory Set Filter
namespace MinimalEquidistribution
open scoped RegistryInstances
open DistinctAreas
variable {n m : ℕ} {M : ClosedManifold n}
namespace RectChain
noncomputable def zero (m : ℕ) (M : ClosedManifold n) : RectChain m M := Quotient.mk _ (RectRep.zero m M)
noncomputable def add (S T : RectChain m M) : RectChain m M := Quotient.lift₂ (fun R₁ R₂ => Quotient.mk (RectRep.setoid m M) (R₁.symmDiff R₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (RectRep.symmDiff_equiv h₁ h₂)) S T
noncomputable instance : Zero (RectChain m M) := ⟨RectChain.zero m M⟩
noncomputable instance : Add (RectChain m M) := ⟨RectChain.add⟩
noncomputable instance : Neg (RectChain m M) := ⟨id⟩
noncomputable instance : Sub (RectChain m M) := ⟨RectChain.add⟩
def support (S : RectChain m M) : Set M := {x : M | ∀ (U : Set M) (hU : IsOpen U), x ∈ U →
    ∀ (g : SymTensor n M) (hg : g ∈ Met n M), 0 < (S.restrict U hU.measurableSet).mass g hg}
end RectChain
section Currents
structure IntRectCurrent (A : Ambient M) (k : ℕ) where
  F : ℕ → Eu k → M
  K : ℕ → Set (Eu k)
  θ : ℕ → ℤ
  piece : ∀ j, IsC1Piece k M (F j) (K j)
  finite : ∀ g ∈ Met n M,
    (∑' j, (Int.natAbs (θ j) : ℝ≥0∞) * (pieceVarifold g (F j) (K j)) univ) ≠ ⊤
namespace IntRectCurrent
variable {A : Ambient M} {k : ℕ}
noncomputable def eval (I : IntRectCurrent A k)
    (η : Eu A.N → Eu A.N [⋀^Fin k]→L[ℝ] ℝ) : ℝ := ∑' j, (I.θ j : ℝ) * ∫ y in I.K j,
    η (A.e.1 (I.F j y)) (fun i =>
      mfderiv (𝓡 k) (𝓡 A.N) (A.e.1 ∘ I.F j) y (EuclideanSpace.single i (1 : ℝ)))
open scoped Classical in
def oddCarrier (I : IntRectCurrent A k) : Set M := {x : M | ({j : ℕ | I.θ j ≠ 0 ∧ x ∈ I.F j '' I.K j}).Finite ∧
    Odd (∑' j : ℕ, if x ∈ I.F j '' I.K j then I.θ j else 0)}
theorem oddCarrier_eq_empty_of_theta_zero (I : IntRectCurrent A k) (h0 : ∀ j, I.θ j = 0) :
    I.oddCarrier = ∅ := by
  ext x
  simp [oddCarrier, h0]
end IntRectCurrent
def RepresentsMod2 {A : Ambient M} {k : ℕ} (I : IntRectCurrent A k) (T : RectChain k M) : Prop := ∃ R : RectRep k M, Quotient.mk _ R = T ∧
    ∀ g ∈ Met n M, hausdorffArea (riemDist g) k (R.carrier ∆ I.oddCarrier) = 0
def IsMod2Boundary (Q : RectChain (m + 1) M) (T : RectChain m M) : Prop :=
  let A := canonicalAmbient M
  ∃ (IQ : IntRectCurrent A (m + 1)) (IT : IntRectCurrent A m) (IR : IntRectCurrent A m),
    RepresentsMod2 IQ Q ∧ RepresentsMod2 IT T ∧
    (∀ η : TestForm A.N m, IQ.eval (testDifferential η) = IT.eval η.1 + 2 * IR.eval η.1) ∧
    (∀ hm : 1 ≤ m, ∃ IRb : IntRectCurrent A (m - 1),
      ∀ α : TestForm A.N (m - 1),
        IR.eval (fun x => (Nat.sub_add_cancel hm : m - 1 + 1 = m) ▸ testDifferential α x) = IRb.eval α.1)
def IsMod2Cycle (T : RectChain m M) : Prop :=
  let A := canonicalAmbient M
  ∀ hm : 1 ≤ m,
    ∃ (IT : IntRectCurrent A m) (IR : IntRectCurrent A (m - 1)),
      RepresentsMod2 IT T ∧
      ∀ α : TestForm A.N (m - 1),
        IT.eval (fun x => (Nat.sub_add_cancel hm : m - 1 + 1 = m) ▸ testDifferential α x) = 2 * IR.eval α.1
def Mod2Cycle (m : ℕ) (M : ClosedManifold n) : Type := {T : RectChain m M // IsMod2Cycle T}
namespace Mod2Cycle
noncomputable def varifold (g : SymTensor n M) (hg : g ∈ Met n M) (T : Mod2Cycle m M) :
    Measure (Plane n M) := T.1.varifold g hg
noncomputable def mass (g : SymTensor n M) (hg : g ∈ Met n M) (T : Mod2Cycle m M) : ℝ≥0∞ := T.1.mass g hg
noncomputable def flatDist (g : SymTensor n M) (hg : g ∈ Met n M) (S T : Mod2Cycle m M) : ℝ≥0∞ :=
  ⨅ (A : RectChain m M) (B : RectChain (m + 1) M) (_ : IsMod2Boundary B ((S.1 - T.1) + A)),
    A.mass g hg + B.mass g hg
noncomputable instance flatTopology : TopologicalSpace (Mod2Cycle m M) where
  IsOpen U := ∀ S ∈ U, ∀ (g : SymTensor n M) (hg : g ∈ Met n M),
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ T, flatDist g hg S T < r → T ∈ U
  isOpen_univ := fun _ _ _ _ => ⟨1, one_pos, fun _ _ => trivial⟩
  isOpen_inter U V hU hV S hS g hg := by
    obtain ⟨r₁, hr₁, h1⟩ := hU S hS.1 g hg
    obtain ⟨r₂, hr₂, h2⟩ := hV S hS.2 g hg
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun T hT =>
      ⟨h1 T (lt_of_lt_of_le hT (min_le_left _ _)),
        h2 T (lt_of_lt_of_le hT (min_le_right _ _))⟩⟩
  isOpen_sUnion 𝒮 h𝒮 S hS g hg := by
    obtain ⟨U, hU𝒮, hSU⟩ := hS
    obtain ⟨r, hr, hU⟩ := h𝒮 U hU𝒮 S hSU g hg
    exact ⟨r, hr, fun T hT => ⟨U, hU𝒮, hU T hT⟩⟩
end Mod2Cycle
end Currents
end MinimalEquidistribution
open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter
namespace MinimalEquidistribution
open scoped RegistryInstances
open DistinctAreas
variable {n m : ℕ} {M : ClosedManifold n}
-- The zero chain is a cycle in every dimension.
theorem isMod2Cycle_zero (m : ℕ) (M : ClosedManifold n) : IsMod2Cycle (0 : RectChain m M) := by sorry
noncomputable def zeroCycle (m : ℕ) (M : ClosedManifold n) : Mod2Cycle m M := ⟨0, isMod2Cycle_zero m M⟩
def ZeroCycleComp (m : ℕ) (M : ClosedManifold n) : Set (Mod2Cycle m M) := pathComponent (zeroCycle m M)
def IsMassContinuous {X : Type*} [TopologicalSpace X] (g : SymTensor n M) (hg : g ∈ Met n M)
    (Φ : X → Mod2Cycle m M) : Prop := ∀ x₀ : X, Tendsto (fun x => ((Φ x).1 - (Φ x₀).1).mass g hg) (𝓝 x₀) (𝓝 0)
def IsFContinuous {X : Type*} [TopologicalSpace X] (g : SymTensor n M) (hg : g ∈ Met n M)
    (Φ : X → Mod2Cycle m M) : Prop := Continuous Φ ∧ ∀ x₀ : X, Tendsto (fun x => pittsDist ((Φ x).varifold g hg)
    ((Φ x₀).varifold g hg)) (𝓝 x₀) (𝓝 0)
def IsFlatHomotopic {X : Type*} [TopologicalSpace X] (Φ₁ Φ₂ : X → Mod2Cycle m M) : Prop := ∃ H : C(unitInterval × X, Mod2Cycle m M),
    (∀ x, H (0, x) = Φ₁ x) ∧ (∀ x, H (1, x) = Φ₂ x)
noncomputable def cycleWeight (g : SymTensor n M) (hg : g ∈ Met n M) (T : Mod2Cycle m M)
    (B : Set M) : ℝ≥0∞ := (T.varifold g hg) (Plane.pt ⁻¹' B)
def NoMassConcentration {X : Type*} (g : SymTensor n M) (hg : g ∈ Met n M)
    (Φ : X → Mod2Cycle m M) : Prop := Tendsto (fun r : ℝ≥0∞ => ⨆ (x : X) (z : M), cycleWeight g hg (Φ x) {y : M | riemDist g z y < r})
    (𝓝[>] 0) (𝓝 0)
def IsMSweepout (m p : ℕ) (lam : Cocycle (ZeroCycleComp m M) (n - m))
    (g : SymTensor n M) (hg : g ∈ Met n M) {N L : ℕ} (X : CubicalComplex N L) (Φ : C(X.carrier, ZeroCycleComp m M)) : Prop :=
  HasNonzeroCupPow (cochainPullback Φ lam.1) p ∧
  (⨆ x : X.carrier, (Φ x).1.mass g hg) ≠ ⊤ ∧
  NoMassConcentration g hg (fun x : X.carrier => (Φ x).1)
noncomputable def mWidth (m : ℕ) (lam : Cocycle (ZeroCycleComp m M) (n - m))
    (g : SymTensor n M) (hg : g ∈ Met n M) (p : ℕ) : ℝ≥0∞ := ⨅ (N : ℕ) (L : ℕ) (X : CubicalComplex N L) (Φ : C(X.carrier, ZeroCycleComp m M))
    (_ : IsMSweepout m p lam g hg X Φ), ⨆ x : X.carrier, (Φ x).1.mass g hg
def geodesicBall (g : SymTensor n M) (z : M) (r : ℝ) : Set M := {x : M | riemDist g z x < ENNReal.ofReal r}
def geodesicAnnulus (g : SymTensor n M) (z : M) (s r : ℝ) : Set M :=
  {x : M | ENNReal.ofReal s < riemDist g z x ∧ riemDist g z x < ENNReal.ofReal r}
def admissibleDim (n m b : ℕ) : ℕ := 2 * (n - m) * b + 1
def admissibleCount (n m b : ℕ) : ℕ := 3 ^ (admissibleDim n m b)
def IsAdmissibleFamily (g : SymTensor n M) (m b : ℕ)
    (A : Fin (admissibleCount n m b) → Set M) : Prop := ∃ (z : M) (s r : Fin (admissibleCount n m b) → ℝ),
    (∀ i, 0 < s i ∧ s i < r i ∧ A i = geodesicAnnulus g z (s i) (r i)) ∧
    ∀ (i : Fin (admissibleCount n m b)) (hi : i.1 + 1 < admissibleCount n m b),
      r ⟨i.1 + 1, hi⟩ ≤ s i / 5
def IsMVarifold (m : ℕ) (V : Measure (Plane n M)) : Prop := V univ ≠ ⊤ ∧ V {P : Plane n M | Module.finrank ℝ P.dir ≠ m} = 0
noncomputable def varifoldWeight (V : Measure (Plane n M)) : Measure M := V.map Plane.pt
def varifoldSupport (V : Measure (Plane n M)) : Set M := {x : M | ∀ U : Set M, IsOpen U → x ∈ U → 0 < varifoldWeight V U}
def IsStationaryIn (g : SymTensor n M) (U : Set M) (V : Measure (Plane n M)) : Prop := ∀ (Φ : ℝ × M → M) (K : Set M),
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ →
    (∀ x, Φ (0, x) = x) →
    IsCompact K → K ⊆ U → (∀ s x, x ∉ K → Φ (s, x) = x) →
    HasDerivAt (fun s => ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) 0 0
def IsStableIn (g : SymTensor n M) (U : Set M) (V : Measure (Plane n M)) : Prop := IsStationaryIn g U V ∧
  ∀ (Φ : ℝ × M → M) (K : Set M),
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ →
    (∀ x, Φ (0, x) = x) →
    IsCompact K → K ⊆ U → (∀ s x, x ∉ K → Φ (s, x) = x) →
    ∃ d₂ : ℝ, 0 ≤ d₂ ∧
      HasDerivAt (deriv fun s => ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) d₂ 0
def HasOptimalRegularityIn (g : SymTensor n M) (U : Set M) (V : Measure (Plane n M)) : Prop :=
  ∃ Sing : Set M, Sing ⊆ U ∧ (∃ Sclosed : Set M, IsClosed Sclosed ∧ Sing = Sclosed ∩ U) ∧
    (n ≤ 7 → Sing = ∅) ∧
    (8 ≤ n → dimH ((canonicalAmbient M).e.1 '' Sing) ≤ ((n - 8 : ℕ) : ℝ≥0∞)) ∧
    ∀ x ∈ (varifoldSupport V ∩ U) \ Sing,
      ∃ (W : Set M) (φ : Eu (n - 1) → M),
        IsOpen W ∧ W ⊆ U ∧ x ∈ W ∧
        ContMDiff (𝓡 (n - 1)) (𝓡 n) ∞ φ ∧
        Topology.IsEmbedding φ ∧
        (∀ y, Function.Injective (mfderiv (𝓡 (n - 1)) (𝓡 n) φ y)) ∧
        varifoldSupport V ∩ W = range φ ∧
        ∀ (F : ℝ × Eu (n - 1) → M) (K : Set (Eu (n - 1))),
          ContMDiff (𝓘(ℝ).prod (𝓡 (n - 1))) (𝓡 n) ∞ F →
          (∀ y, F (0, y) = φ y) →
          IsCompact K → (∀ s y, y ∉ K → F (s, y) = φ y) →
          HasDerivAt (fun s => ∫ y in K, areaDensity g (fun z => F (s, z)) y) 0 0
def HasOptimalRegularity (g : SymTensor n M) (V : Measure (Plane n M)) : Prop := HasOptimalRegularityIn g univ V
def HasClassicalTripleJunction (n : ℕ) (S : Set (Eu n)) : Prop := ∃ (L : Submodule ℝ (Eu n)) (k : ℕ) (v : Fin k → Eu n),
    Module.finrank ℝ L = n - 2 ∧ 3 ≤ k ∧
    (∀ i, v i ∉ L) ∧
    (∀ i j, i ≠ j → ∀ t : ℝ, 0 < t → v i - t • v j ∉ L) ∧
    S = ⋃ i : Fin k, {z : Eu n | ∃ (w : Eu n) (t : ℝ), w ∈ L ∧ 0 ≤ t ∧ z = w + t • v i}
def IsTangentConeSupportAt (m : ℕ) (_g : SymTensor n M) (x : M)
    (V : Measure (Plane n M)) (C : Set (Eu (canonicalAmbient M).N)) : Prop := ∃ (ρ : ℕ → ℝ) (μ : Measure (Eu (canonicalAmbient M).N)),
    (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧ μ ≠ 0 ∧ (∀ R : ℝ, 0 < R → μ (Metric.closedBall 0 R) < ⊤) ∧
    (∀ (φ : C(Eu (canonicalAmbient M).N, ℝ)), HasCompactSupport φ →
      Tendsto (fun j => (ρ j)⁻¹ ^ m *
        ∫ y, φ (((ρ j)⁻¹ : ℝ) • ((canonicalAmbient M).e.1 y - (canonicalAmbient M).e.1 x))
          ∂(varifoldWeight V)) atTop (𝓝 (∫ z, φ z ∂μ))) ∧
    C = {z | ∀ U : Set (Eu (canonicalAmbient M).N), IsOpen U → z ∈ U → 0 < μ U}
def IV (m : ℕ) (g : SymTensor n M) : Set (Measure (Plane n M)) := {V | V ≠ 0 ∧ IsIntegralVarifold m g V ∧ IsStationary g V}
def admissibleVarifolds (m b : ℕ) (g : SymTensor n M) : Set (Measure (Plane n M)) := if m = n - 1 ∧ 3 ≤ n then
    {V ∈ IV m g | HasOptimalRegularity g V ∧
      ∀ A : Fin (admissibleCount n m b) → Set M,
        IsAdmissibleFamily g m b A → ∃ i, IsStableIn g (A i) V}
  else
    IV m g
def widthRealizerSet (m : ℕ) (lam : Cocycle (ZeroCycleComp m M) (n - m)) (p : ℕ)
    (g : SymTensor n M) (hg : g ∈ Met n M) : Set (Measure (Plane n M)) := {V ∈ admissibleVarifolds m p g | V univ = mWidth m lam g hg p}
def IsWidthGenerator (n m : ℕ) (M : ClosedManifold n)
    (lam : Cocycle (ZeroCycleComp m M) (n - m)) : Prop := ¬ IsCoboundary lam.1 ∧
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M),
    0 < mWidth m lam g hg 1 ∧ ∀ p : ℕ, 1 ≤ p → mWidth m lam g hg p ≠ ⊤
def IsAveragedEquidistributed (m : ℕ) (g : SymTensor n M)
    (V : ℕ → Measure (Plane n M)) : Prop := ∀ k : ContinuousTensor M,
    Tendsto (fun q : ℕ =>
      (∑ i ∈ Finset.range q, ∫ P, k.trace g P ∂(V i)) /
        (∑ i ∈ Finset.range q, (V i).real univ)) atTop
      (𝓝 ((m : ℝ) / (n : ℝ) * ((1 / totalVolume g) *
        ∫ x, k.trace g ⟨x, ⊤⟩ ∂(areaMeasure g M id))))
def IsWeightEquidistributed (g : SymTensor n M) (V : ℕ → Measure (Plane n M)) : Prop := ∀ φ : C(M, ℝ),
    Tendsto (fun q : ℕ =>
      (∑ i ∈ Finset.range q, ∫ x, φ x ∂(varifoldWeight (V i))) /
        (∑ i ∈ Finset.range q, (V i).real univ)) atTop
      (𝓝 ((1 / totalVolume g) * ∫ x, φ x ∂(areaMeasure g M id)))
end MinimalEquidistribution
namespace MinimalEquidistribution
open scoped Manifold ContDiff Topology ENNReal Classical
open MeasureTheory Set Filter
open DistinctAreas
section
open scoped RegistryInstances
def WeylLawGeneral (n m : ℕ) (M : ClosedManifold n)
    (lam : Cocycle (ZeroCycleComp m M) (n - m)) : Prop := 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M → IsWidthGenerator n m M lam →
  ∃ a : ℝ, 0 < a ∧ ∀ (g : SymTensor n M) (hg : g ∈ Met n M),
    Tendsto (fun p : ℕ => (mWidth m lam g hg p).toReal * (p : ℝ) ^ (-(((n - m : ℕ) : ℝ) / (n : ℝ))))
      atTop (𝓝 (a * totalVolume g ^ ((m : ℝ) / (n : ℝ))))
def SweepoutDomainRestriction (n m : ℕ) (M : ClosedManifold n)
    (lam : Cocycle (ZeroCycleComp m M) (n - m)) : Prop := 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M → IsWidthGenerator n m M lam →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (p : ℕ), 1 ≤ p → ∀ ε : ℝ, 0 < ε →
    ∃ (L : ℕ) (X : CubicalComplex (admissibleDim n m p) L)
      (Φ : C(X.carrier, ZeroCycleComp m M)),
      X.DimLe ((n - m) * p) ∧
      IsMSweepout m p lam g hg X Φ ∧
      IsMassContinuous g hg (fun x : X.carrier => (Φ x).1) ∧
      ∀ x : X.carrier, (Φ x).1.mass g hg ≤ mWidth m lam g hg p + ENNReal.ofReal ε
def PittsVarifoldConvergence (n m : ℕ) (M : ClosedManifold n) : Prop := 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (T : ℕ → Mod2Cycle m M) (T₀ : Mod2Cycle m M),
    Tendsto (fun j => (Mod2Cycle.flatDist g hg (T j) T₀).toReal) atTop (𝓝 0) →
    (∀ ε > 0, ∀ᶠ (j : ℕ) in atTop, ((T j).mass g hg).toReal ≤ (T₀.mass g hg).toReal + ε) →
    Tendsto (fun j => pittsDist ((T j).varifold g hg) (T₀.varifold g hg)) atTop (𝓝 0)
def AlmgrenExtension (n m : ℕ) (M : ClosedManifold n) : Prop := 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (N' : ℕ),
    ∃ C₀ ν₀ : ℝ, 0 < C₀ ∧ 0 < ν₀ ∧
      ∀ (L : ℕ) (Y : CubicalComplex N' L) (φ : Y.vertices → Mod2Cycle m M) (ν : ℝ),
        0 ≤ ν → ν ≤ ν₀ →
        (∀ (v w : Y.vertices), Y.AreNeighbours v.1 w.1 →
          (((φ v).1 - (φ w).1).mass g hg).toReal ≤ ν) →
        ∃ Φ : Y.carrier → Mod2Cycle m M,
          IsMassContinuous g hg Φ ∧
          (∀ (v : Y.vertices) (hv : CubicalComplex.vertexPoint L v.1 ∈ Y.carrier),
            Φ ⟨CubicalComplex.vertexPoint L v.1, hv⟩ = φ v) ∧
          (∀ α ∈ Y.cells, ∀ (x y : Y.carrier), x.1 ∈ cubeCell α → y.1 ∈ cubeCell α →
            (((Φ x).1 - (Φ y).1).mass g hg).toReal ≤ C₀ * ν)
def FlatHomotopyThreshold (n m : ℕ) (M : ClosedManifold n) : Prop := 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (N' : ℕ),
    ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ (L : ℕ) (Y : CubicalComplex N' L) (Φ₁ Φ₂ : C(Y.carrier, Mod2Cycle m M)),
        (∀ x : Y.carrier, (Mod2Cycle.flatDist g hg (Φ₁ x) (Φ₂ x)).toReal < η₀) →
        IsFlatHomotopic Φ₁ Φ₂
def PittsTightening (n m : ℕ) (M : ClosedManifold n) : Prop := 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (A : ℝ), 0 < A →
    ∃ (h : Measure (Plane n M) → Measure (Plane n M)) (hhat : Mod2Cycle m M → Mod2Cycle m M),
      (∀ V, IsMVarifold m V → V.real univ ≤ A → IsMVarifold m (h V) ∧ (h V).real univ ≤ V.real univ) ∧
      (∀ V, IsMVarifold m V → V.real univ ≤ A →
        (IsStationary g V → h V = V) ∧ (¬ IsStationary g V → (h V).real univ < V.real univ)) ∧
      (∀ V, IsMVarifold m V → V.real univ ≤ A → ∀ ε > 0, ∃ δ > 0, ∀ W,
        IsMVarifold m W → W.real univ ≤ A → pittsDist W V < δ → pittsDist (h W) (h V) < ε) ∧
      (∀ T : Mod2Cycle m M, (T.mass g hg).toReal ≤ A →
        (hhat T).varifold g hg = h (T.varifold g hg)) ∧
      (∀ (N L : ℕ) (X : CubicalComplex N L) (Φ : X.carrier → Mod2Cycle m M),
        IsFContinuous g hg Φ → (∀ x, ((Φ x).mass g hg).toReal ≤ A) →
        IsFContinuous g hg (fun x => hhat (Φ x)) ∧ IsFlatHomotopic Φ (fun x => hhat (Φ x)))
def AllardCompactnessFixed (m : ℕ) : Prop := ∀ (k : ℕ) (M' : ClosedManifold k), 2 ≤ k → 1 ≤ m → m ≤ k - 1 → ConnectedSpace M' →
  ∀ (g : SymTensor k M'), g ∈ Met k M' →
    ∀ (U : Set M'), IsOpen U →
    ∀ (V : ℕ → Measure (Plane k M')) (Λ : ℝ),
      (∀ j, IsMVarifold m (V j) ∧ (V j).real univ ≤ Λ ∧
        IsIntegralVarifold m g ((V j).restrict (Plane.pt ⁻¹' U)) ∧
        IsStationaryIn g U (V j)) →
      ∃ (φ : ℕ → ℕ) (W : Measure (Plane k M')), StrictMono φ ∧ IsMVarifold m W ∧
        VarifoldTendsto (fun j => V (φ j)) W ∧
        IsIntegralVarifold m g (W.restrict (Plane.pt ⁻¹' U)) ∧
        IsStationaryIn g U W
def AllardRectifiability (n m : ℕ) (M : ClosedManifold n) : Prop := 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (_hg : g ∈ Met n M) (U : Set M), IsOpen U →
  ∀ (V : Measure (Plane n M)), IsMVarifold m V → IsStationaryIn g U V →
    (∀ᵐ x ∂((varifoldWeight V).restrict U),
      ∃ c > 0, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ →
        c * r ^ m ≤ (varifoldWeight V).real (geodesicBall g x r)) →
    (∃ θ : M → ℝ,
      ∀ᵐ x ∂((varifoldWeight V).restrict U),
        0 < θ x ∧
        Tendsto (fun r : ℝ => (varifoldWeight V).real (geodesicBall g x r) /
          (ENNReal.toReal (volume (Metric.ball (0 : Eu m) 1)) * r ^ m)) (𝓝[>] 0) (𝓝 (θ x)) ∧
        ∀ (ψ : Eu n → M), ContMDiff (𝓡 n) (𝓡 n) ∞ ψ → Topology.IsOpenEmbedding ψ →
          ψ 0 = x →
          isOrthonormalChartAtZero g ψ →
          ∃ e_P : Eu m →ₗᵢ[ℝ] Eu n,
            ∀ φ : C(Eu n, ℝ), HasCompactSupport φ →
              Tendsto (fun ρ : ℝ => ρ⁻¹ ^ m *
                ∫ y, (range ψ).indicator (fun y => φ (ρ⁻¹ • Function.invFun ψ y)) y
                  ∂(varifoldWeight V))
                (𝓝[>] 0)
                (𝓝 (θ x * ∫ u : Eu m, φ (e_P u) ∂(volume : Measure (Eu m))))) ∧
    ((∀ᵐ x ∂((varifoldWeight V).restrict U), ∃ k : ℕ, 1 ≤ k ∧
        Tendsto (fun r : ℝ => (varifoldWeight V).real (geodesicBall g x r) /
          (ENNReal.toReal (volume (Metric.ball (0 : Eu m) 1)) * r ^ m)) (𝓝[>] 0) (𝓝 (k : ℝ))) →
      IsIntegralVarifold m g (V.restrict (Plane.pt ⁻¹' U)))
def FedererCycleCompactness (n m : ℕ) (M : ClosedManifold n) : Prop := 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (S : ℕ → Mod2Cycle m M) (Λ : ℝ),
    (∀ l, ((S l).mass g hg).toReal ≤ Λ) →
    ∃ (φ : ℕ → ℕ) (S₀ : Mod2Cycle m M) (Q : ℕ → RectChain (m + 1) M),
      StrictMono φ ∧
      (∀ l, IsMod2Boundary (Q l) (S₀.1 - (S (φ l)).1)) ∧
      Tendsto (fun l => ((Q l).mass g hg).toReal) atTop (𝓝 0) ∧
      (∀ U : Set M, IsOpen U →
        (cycleWeight g hg S₀ U).toReal ≤ liminf (fun l => (cycleWeight g hg (S (φ l)) U).toReal) atTop)
def FedererHomotopyFormula (n m : ℕ) (M : ClosedManifold n) : Prop := 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (Φ : ℝ × M → M) (K : Set M),
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ →
    (∀ x, Φ (0, x) = x) → IsCompact K → (∀ t x, x ∉ K → Φ (t, x) = x) →
    (∀ t, Function.Bijective (fun x => Φ (t, x))) →
    (∀ t x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun y => Φ (t, y)) x)) →
    ∀ R : Mod2Cycle m M,
      ∃ (push : ℝ → Mod2Cycle m M) (Q : ℝ → ℝ → RectChain (m + 1) M) (C : ℝ),
        0 ≤ C ∧ push 0 = R ∧
        (∀ t, ((push t).1 - R.1).support ⊆ K) ∧
        (∀ s t, IsMod2Boundary (Q s t) ((push t).1 - (push s).1)) ∧
        (∀ s t, (Q s t).support ⊆ K) ∧
        (∀ s t, |s| ≤ 1 → |t| ≤ 1 → ((Q s t).mass g hg).toReal ≤ C * |t - s|) ∧
        (∀ t, ((push t).mass g hg).toReal =
          ∫ P, planeJacobian g (fun x => Φ (t, x)) P ∂(R.varifold g hg))
def FedererCoareaSlicing (n m : ℕ) (M : ClosedManifold n) : Prop := 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (Q : RectChain (m + 1) M) (T : RectChain m M),
    IsMod2Boundary Q T →
    ∀ (x : M) (a b : ℝ), 0 < a → a < b →
      ∃ L : ℝ → RectChain m M,
        (∀ᵐ s ∂(volume.restrict (Ioo a b)),
          (∀ hBs : MeasurableSet[borel M] (geodesicBall g x s),
            IsMod2Boundary (Q.restrict (geodesicBall g x s) hBs)
              (T.restrict (geodesicBall g x s) hBs + L s)) ∧
          (L s).support ⊆ {y : M | riemDist g x y = ENNReal.ofReal s}) ∧
        (∫⁻ s in Ioo a b, (L s).mass g hg) ≤ Q.mass g hg
def SimonPerimeterRegularity (n : ℕ) (M : ClosedManifold n) : Prop := 3 ≤ n → ConnectedSpace M →
  ∀ (g : SymTensor n M) (hg : g ∈ Met n M) (U : Set M), IsOpen U →
    ∀ S : Mod2Cycle (n - 1) M,
      (∀ x ∈ U, ∃ r > 0, geodesicBall g x r ⊆ U ∧
        ∀ S' : Mod2Cycle (n - 1) M, (S'.1 - S.1).support ⊆ geodesicBall g x r →
          cycleWeight g hg S (geodesicBall g x r) ≤ cycleWeight g hg S' (geodesicBall g x r)) →
      HasOptimalRegularityIn g U (S.varifold g hg)
def SchoenSimonCompactness : Prop := ∀ (k : ℕ) (M' : ClosedManifold k), 3 ≤ k → ConnectedSpace M' →
  ∀ (s : ℕ → SymTensor k M') (g : SymTensor k M'),
    (∀ j, s j ∈ Met k M') → g ∈ Met k M' → Tendsto s atTop (𝓝 g) →
    ∀ (U : Set M'), IsOpen U →
    ∀ (V : ℕ → Measure (Plane k M')) (W : Measure (Plane k M')) (Λ : ℝ),
      (∀ j, IsMVarifold (k - 1) (V j) ∧ (V j).real univ ≤ Λ ∧
        IsIntegralVarifold (k - 1) (s j) ((V j).restrict (Plane.pt ⁻¹' U)) ∧
        IsStableIn (s j) U (V j) ∧ HasOptimalRegularityIn (s j) U (V j)) →
      IsMVarifold (k - 1) W → VarifoldTendsto V W →
      IsStableIn g U W ∧ HasOptimalRegularityIn g U W
end
def CellInterpolation (n m : ℕ) (M : ClosedManifold n) : Prop := 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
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
def StationaryBallEstimates (n m : ℕ) (M : ClosedManifold n) : Prop := 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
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
def StableHypersurfaceRegularity (n : ℕ) (M : ClosedManifold n) : Prop := 3 ≤ n → ConnectedSpace M →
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
def Theorem_1_6_ConstPath_Stmt {n m : ℕ} (M : ClosedManifold n)
    (lam : Cocycle (ZeroCycleComp m M) (n - m)) : Prop := 2 ≤ n → 1 ≤ m → m ≤ n - 1 → ConnectedSpace M →
  IsWidthGenerator n m M lam →
  ∀ (p : ℕ), 1 ≤ p → ∀ (g : SymTensor n M) (hg : g ∈ Met n M),
    (widthRealizerSet m lam p g hg).Nonempty
variable {n m : ℕ} {M : ClosedManifold n}
-- Theorem 1.6 on constant paths. Given the generator and geometric inputs, every metric has a realizer for each p ≥ 1.
theorem theorem_1_6_realization (lam : Cocycle (ZeroCycleComp m M) (n - m))
    (hDom : SweepoutDomainRestriction n m M lam) (hDisc : CellInterpolation n m M) (hAlm : AlmgrenExtension n m M)
    (hHom : FlatHomotopyThreshold n m M) (hPitts : PittsVarifoldConvergence n m M) (hTight : PittsTightening n m M)
    (hAllard : AllardCompactnessFixed m) (hRect : AllardRectifiability n m M) (hMono : StationaryBallEstimates n m M)
    (hFedC : FedererCycleCompactness n m M) (hFedH : FedererHomotopyFormula n m M) (hFedS : FedererCoareaSlicing n m M)
    (hSimonP : SimonPerimeterRegularity n M) (hSS : SchoenSimonCompactness) (hWick : StableHypersurfaceRegularity n M) :
    Theorem_1_6_ConstPath_Stmt M lam := by sorry
-- Theorem 1.6. For p ≥ 1 on a locally smooth path of metrics at a differentiability point of the width, two realizers bound its derivative.
theorem theorem_1_6_local (lam : Cocycle (ZeroCycleComp m M) (n - m))
    (hDom : SweepoutDomainRestriction n m M lam) (hDisc : CellInterpolation n m M) (hAlm : AlmgrenExtension n m M)
    (hHom : FlatHomotopyThreshold n m M) (hPitts : PittsVarifoldConvergence n m M) (hTight : PittsTightening n m M)
    (hAllard : AllardCompactnessFixed m) (hRect : AllardRectifiability n m M) (hMono : StationaryBallEstimates n m M)
    (hFedC : FedererCycleCompactness n m M) (hFedH : FedererHomotopyFormula n m M) (hFedS : FedererCoareaSlicing n m M)
    (hSimonP : SimonPerimeterRegularity n M) (hSS : SchoenSimonCompactness) (hWick : StableHypersurfaceRegularity n M)
    (h2 : 2 ≤ n) (h1 : 1 ≤ m) (hmn : m ≤ n - 1) (hM : ConnectedSpace M) (hgen : IsWidthGenerator n m M lam) (p : ℕ) (hp : 1 ≤ p)
    (γ : ℝ → SymTensor n M) (t₀ : ℝ) (k : SymTensor n M)
    (hγ : ∃ η η' : ℝ → SymTensor n M, HasPathDeriv η η' ∧ γ =ᶠ[𝓝 t₀] η ∧ η' t₀ = k) (hmet : ∀ᶠ t in 𝓝 t₀, γ t ∈ Met n M)
    (h0 : γ t₀ ∈ Met n M) (b : ℝ)
    (hb : HasDerivAt (fun t => if h : γ t ∈ Met n M then (mWidth m lam (γ t) h p).toReal else 0) b t₀) :
    ∃ Vminus Vplus : Measure (Plane n M),
      Vminus ∈ widthRealizerSet m lam p (γ t₀) h0 ∧
      Vplus ∈ widthRealizerSet m lam p (γ t₀) h0 ∧
      massDerivative (γ t₀) k Vminus ≤ b ∧ b ≤ massDerivative (γ t₀) k Vplus ∧
      (m = n - 1 → 3 ≤ n →
        HasOptimalRegularity (γ t₀) Vminus ∧ HasOptimalRegularity (γ t₀) Vplus) := by sorry
-- Theorem 1.4. A smooth metric path on an interval fixed outside an open set has arbitrarily high indices charging the set at almost every parameter with nonzero volume derivative.
theorem theorem_1_4_local {n : ℕ} {M : ClosedManifold n}
    (h2 : 2 ≤ n) (hM : ConnectedSpace M) (lam : ∀ m, 1 ≤ m → m ≤ n - 1 → Cocycle (ZeroCycleComp m M) (n - m))
    (hGen : ∀ m h1 hmn, IsWidthGenerator n m M (lam m h1 hmn)) (hW : ∀ m h1 hmn, WeylLawGeneral n m M (lam m h1 hmn))
    (hDom : ∀ m h1 hmn, SweepoutDomainRestriction n m M (lam m h1 hmn)) (hDisc : ∀ m, CellInterpolation n m M)
    (hAlm : ∀ m, AlmgrenExtension n m M) (hHom : ∀ m, FlatHomotopyThreshold n m M) (hPitts : ∀ m, PittsVarifoldConvergence n m M)
    (hTight : ∀ m, PittsTightening n m M) (hAllard : ∀ m, AllardCompactnessFixed m) (hRect : ∀ m, AllardRectifiability n m M)
    (hMono : ∀ m, StationaryBallEstimates n m M) (hFedC : ∀ m, FedererCycleCompactness n m M)
    (hFedH : ∀ m, FedererHomotopyFormula n m M) (hFedS : ∀ m, FedererCoareaSlicing n m M) (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness) (hWick : StableHypersurfaceRegularity n M)
    {γ : ℝ → SymTensor n M} {I : Set ℝ} (hInterval : Convex ℝ I)
    (hγ : ∀ t ∈ interior I, ∃ η η' : ℝ → SymTensor n M,
      HasPathDeriv η η' ∧ γ =ᶠ[𝓝 t] η)
    (hI_met : ∀ t ∈ I, γ t ∈ Met n M)
    {U : Set M} (hU : IsOpen U)
    (hconst : ∀ s ∈ I, ∀ t ∈ I, ∀ x, x ∉ U → ∀ v w,
      (γ s).1 x v w = (γ t).1 x v w) :
    ∀ᵐ t : ℝ, t ∈ I →
      deriv (fun s => totalVolume (γ s)) t ≠ 0 →
      ∀ m (h1 : 1 ≤ m) (hmn : m ≤ n - 1), ∀ j : ℕ, ∃ p ≥ j, ∃ hmt : γ t ∈ Met n M,
        ∃ V ∈ widthRealizerSet m (lam m h1 hmn) p (γ t) hmt,
          0 < varifoldWeight V U ∧ (m = n - 1 → 3 ≤ n → HasOptimalRegularity (γ t) V) := by sorry
-- Theorem 1.1. Given the common inputs and Weyl law, averaged equidistribution in all dimensions for almost every metric.
theorem theorem_1_1_equidistribution {n : ℕ} {M : ClosedManifold n}
    (h2 : 2 ≤ n) (hM : ConnectedSpace M) (lam : ∀ m, 1 ≤ m → m ≤ n - 1 → Cocycle (ZeroCycleComp m M) (n - m))
    (hGen : ∀ m h1 hmn, IsWidthGenerator n m M (lam m h1 hmn)) (hW : ∀ m h1 hmn, WeylLawGeneral n m M (lam m h1 hmn))
    (hDom : ∀ m h1 hmn, SweepoutDomainRestriction n m M (lam m h1 hmn)) (hDisc : ∀ m, CellInterpolation n m M)
    (hAlm : ∀ m, AlmgrenExtension n m M) (hHom : ∀ m, FlatHomotopyThreshold n m M) (hPitts : ∀ m, PittsVarifoldConvergence n m M)
    (hTight : ∀ m, PittsTightening n m M) (hAllard : ∀ m, AllardCompactnessFixed m) (hRect : ∀ m, AllardRectifiability n m M)
    (hMono : ∀ m, StationaryBallEstimates n m M) (hFedC : ∀ m, FedererCycleCompactness n m M)
    (hFedH : ∀ m, FedererHomotopyFormula n m M) (hFedS : ∀ m, FedererCoareaSlicing n m M) (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness) (hWick : StableHypersurfaceRegularity n M) :
    ∃ G : Set (SymTensor n M),
      G ⊆ Met n M ∧ IsShy (Met n M \ G) ∧
      ∀ (g : SymTensor n M) (hg : g ∈ Met n M), g ∈ G →
        ∀ m (h1 : 1 ≤ m) (hmn : m ≤ n - 1),
          ∃ (p : ℕ → ℕ) (V : ℕ → Measure (Plane n M)),
            (∀ i, 1 ≤ p i ∧ V i ∈ widthRealizerSet m (lam m h1 hmn) (p i) g hg) ∧
            Tendsto p atTop atTop ∧
            IsAveragedEquidistributed m g V ∧
            IsWeightEquidistributed g V ∧
            Dense (⋃ i : ℕ, varifoldSupport (V i)) ∧
            (m = n - 1 → 3 ≤ n → ∀ i, HasOptimalRegularity g (V i)) := by sorry
-- Corollary 1.3. Given the inputs of Theorem 1.1, infinitely many distinct supports with dense union for almost every metric.
theorem corollary_1_3_density {n : ℕ} {M : ClosedManifold n}
    (h2 : 2 ≤ n) (hM : ConnectedSpace M) (lam : ∀ m, 1 ≤ m → m ≤ n - 1 → Cocycle (ZeroCycleComp m M) (n - m))
    (hGen : ∀ m h1 hmn, IsWidthGenerator n m M (lam m h1 hmn)) (hW : ∀ m h1 hmn, WeylLawGeneral n m M (lam m h1 hmn))
    (hDom : ∀ m h1 hmn, SweepoutDomainRestriction n m M (lam m h1 hmn)) (hDisc : ∀ m, CellInterpolation n m M)
    (hAlm : ∀ m, AlmgrenExtension n m M) (hHom : ∀ m, FlatHomotopyThreshold n m M) (hPitts : ∀ m, PittsVarifoldConvergence n m M)
    (hTight : ∀ m, PittsTightening n m M) (hAllard : ∀ m, AllardCompactnessFixed m) (hRect : ∀ m, AllardRectifiability n m M)
    (hMono : ∀ m, StationaryBallEstimates n m M) (hFedC : ∀ m, FedererCycleCompactness n m M)
    (hFedH : ∀ m, FedererHomotopyFormula n m M) (hFedS : ∀ m, FedererCoareaSlicing n m M) (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness) (hWick : StableHypersurfaceRegularity n M) :
    ∃ G : Set (SymTensor n M), G ⊆ Met n M ∧ IsShy (Met n M \ G) ∧
      ∀ (g : SymTensor n M), g ∈ G →
        ∀ m, 1 ≤ m → m ≤ n - 1 →
          ∃ V : ℕ → Measure (Plane n M),
            (∀ i, V i ∈ IV m g ∧ (m = n - 1 → 3 ≤ n → HasOptimalRegularity g (V i))) ∧
            Dense (⋃ i : ℕ, varifoldSupport (V i)) ∧
            (Set.range fun i => varifoldSupport (V i)).Infinite := by sorry
-- Theorem 1.5. Given the common inputs, Weyl law and a fixed smooth metric, weight equidistribution for almost every smooth conformal factor.
theorem theorem_1_5_conformal {n : ℕ} {M : ClosedManifold n}
    (h2 : 2 ≤ n) (hM : ConnectedSpace M) (lam : ∀ m, 1 ≤ m → m ≤ n - 1 → Cocycle (ZeroCycleComp m M) (n - m))
    (hGen : ∀ m h1 hmn, IsWidthGenerator n m M (lam m h1 hmn)) (hW : ∀ m h1 hmn, WeylLawGeneral n m M (lam m h1 hmn))
    (hDom : ∀ m h1 hmn, SweepoutDomainRestriction n m M (lam m h1 hmn)) (hDisc : ∀ m, CellInterpolation n m M)
    (hAlm : ∀ m, AlmgrenExtension n m M) (hHom : ∀ m, FlatHomotopyThreshold n m M) (hPitts : ∀ m, PittsVarifoldConvergence n m M)
    (hTight : ∀ m, PittsTightening n m M) (hAllard : ∀ m, AllardCompactnessFixed m) (hRect : ∀ m, AllardRectifiability n m M)
    (hMono : ∀ m, StationaryBallEstimates n m M) (hFedC : ∀ m, FedererCycleCompactness n m M)
    (hFedH : ∀ m, FedererHomotopyFormula n m M) (hFedS : ∀ m, FedererCoareaSlicing n m M) (hSimonP : SimonPerimeterRegularity n M)
    (hSS : SchoenSimonCompactness) (hWick : StableHypersurfaceRegularity n M) (g₀ : SymTensor n M) (hg₀ : g₀ ∈ Met n M) :
    ∃ U_good : Set (SmoothFun n M),
      IsShy U_goodᶜ ∧
      ∀ u ∈ U_good, ∀ m (h1 : 1 ≤ m) (hmn : m ≤ n - 1),
        ∃ (p : ℕ → ℕ) (V : ℕ → Measure (Plane n M)),
          (∀ i, 1 ≤ p i ∧ V i ∈ widthRealizerSet m (lam m h1 hmn) (p i) (conformal u g₀) (conformal_mem_Met u hg₀)) ∧
          Tendsto p atTop atTop ∧
          IsWeightEquidistributed (conformal u g₀) V ∧
          Dense (⋃ i : ℕ, varifoldSupport (V i)) ∧
          (Set.range fun i => varifoldSupport (V i)).Infinite ∧
          (m = n - 1 → 3 ≤ n → ∀ i, HasOptimalRegularity (conformal u g₀) (V i)) := by sorry
end MinimalEquidistribution
