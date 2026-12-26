/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# The objects of the paper

Smooth symmetric 2-tensors and Riemannian metrics on a manifold with the `C^∞` topology, conformal
metrics, shy sets, the bundle of tangent planes, varifolds, stationary integral 1-varifolds, closed
minimal immersions, the property (1) of a metric, smooth paths of tensors, the derivative of the
mass, and the min-max widths in codimension one.
-/

@[expose] public section

open scoped Manifold ContDiff Topology UniformConvergence
open MeasureTheory Set

namespace DistinctAreas

/-- The Euclidean space of dimension `m`. -/
abbrev Eu (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-! ### Smooth tensors, metrics and functions with the `C^∞` topology -/

section Tensors

variable (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]

/-- Smooth sections of the bundle of bilinear forms on the tangent spaces. -/
abbrev BilinearSection :=
  Cₛ^∞⟮𝓡 n; Eu n →L[ℝ] Eu n →L[ℝ] ℝ,
    fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ⟯

set_option synthInstance.maxHeartbeats 200000 in
noncomputable instance : AddCommGroup (BilinearSection n M) := inferInstance

set_option synthInstance.maxHeartbeats 200000 in
noncomputable instance : Module ℝ (BilinearSection n M) := inferInstance

/-- The space `E` of smooth symmetric 2-tensors on `M`. -/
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

/-- The smooth real functions on `M`. -/
abbrev SmoothFun := C^∞⟮𝓡 n, M; 𝓘(ℝ), ℝ⟯

variable {n M}

/-- A tensor in the coordinates of the chart `φ` at `p`: the bilinear form
`(v, w) ↦ k (dφ⁻¹ v, dφ⁻¹ w)` at the point `φ⁻¹ y`, for `y` in the target of the chart. -/
noncomputable def SymTensor.coord (k : SymTensor n M) (p : M) (y : Eu n) :
    Eu n →L[ℝ] Eu n →L[ℝ] ℝ :=
  let D : Eu n →L[ℝ] Eu n := mfderiv (𝓡 n) (𝓡 n) (chartAt (Eu n) p).symm y
  let b : Eu n →L[ℝ] Eu n →L[ℝ] ℝ := k.1 ((chartAt (Eu n) p).symm y)
  b.bilinearComp D D

/-- The `C^∞` topology of a space `S` of objects on `M` with coordinate expressions `rep s p` in the
chart at `p`: uniform convergence of all derivatives of the coordinate expressions on all compact
subsets of all charts. -/
@[instance_reducible]
noncomputable def smoothTopology {S F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (rep : S → M → Eu n → F) : TopologicalSpace S :=
  ⨅ (p : M) (j : ℕ), TopologicalSpace.induced
    (fun s => UniformOnFun.ofFun {K : Set (chartAt (Eu n) p).target | IsCompact K}
      fun y => iteratedFDeriv ℝ j (rep s p) y) inferInstance

/-- The `C^∞` topology on the smooth symmetric 2-tensors. -/
noncomputable instance : TopologicalSpace (SymTensor n M) := smoothTopology SymTensor.coord

/-- The `C^∞` topology on the smooth functions. -/
noncomputable instance : TopologicalSpace (SmoothFun n M) :=
  smoothTopology fun u p y => u ((chartAt (Eu n) p).symm y)

variable (n M) in
/-- The set `Met(M)` of all Riemannian metrics: the positive definite tensors. -/
def Met : Set (SymTensor n M) :=
  {g | ∀ (x : M) (v : TangentSpace (𝓡 n) x), v ≠ 0 → 0 < g.1 x v v}

end Tensors

/-! ### Conformal metrics -/

section Conformal

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold (𝓡 n) ∞ M]

/-- The conformal metric `e^{2u} g`. -/
noncomputable def conformal (u : SmoothFun n M) (g : SymTensor n M) : SymTensor n M :=
  ⟨⟨fun x => Real.exp (2 * u x) • g.1 x, by
      have h1 : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ fun x => Real.exp (2 * u x) :=
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp u.contMDiff
      exact h1.smul_section g.1.contMDiff⟩, fun x v w => by
    have h := g.2 x v w
    change Real.exp (2 * u x) • (g.1 x v w) = Real.exp (2 * u x) • (g.1 x w v)
    rw [h]⟩

end Conformal

/-! ### Shy sets -/

/-- A set `S` in a topological vector space is **shy**: it is a Borel set, and there is a compactly
supported Borel probability measure `μ` with `μ (S - g) = 0` for every `g`. -/
def IsShy {E : Type} [AddCommGroup E] [TopologicalSpace E] (S : Set E) : Prop :=
  MeasurableSet[borel E] S ∧
    ∃ μ : @Measure E (borel E), μ univ = 1 ∧ (∃ K, IsCompact K ∧ μ Kᶜ = 0) ∧
      ∀ g : E, μ {x | x + g ∈ S} = 0

/-- A set is **contained in a shy Borel set**. A property holds for almost every point if the points
where it fails form such a set. -/
def InShyBorel {E : Type} [AddCommGroup E] [TopologicalSpace E] (S : Set E) : Prop :=
  ∃ B : Set E, S ⊆ B ∧ IsShy B

/-! ### Tangent planes and varifolds -/

section Varifolds

variable (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M]

/-- A plane tangent to `M`: a point and a linear subspace of the tangent space, of any dimension.
The planes of dimension `m` form the bundle `G_m`. -/
structure Plane where
  /-- The base point. -/
  pt : M
  /-- The subspace of the tangent space. -/
  dir : Submodule ℝ (TangentSpace (𝓡 n) pt)

/-- The smooth injective immersions of `M` into `ℝ^N`. -/
def EuclideanEmbedding (N : ℕ) :=
  {e : M → Eu N // ContMDiff (𝓡 n) (𝓡 N) ∞ e ∧ Function.Injective e ∧
    ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 N) e x)}

variable {n M} in
/-- The image `de (S)` of a tangent plane `(x, S)` in `ℝ^N`. -/
noncomputable def EuclideanEmbedding.image {N : ℕ} (e : EuclideanEmbedding n M N)
    (P : Plane n M) : Submodule ℝ (Eu N) :=
  P.dir.map (mfderiv (𝓡 n) (𝓡 N) e.1 P.pt).toLinearMap

/-- The topology of the bundle of tangent planes. For an embedding `e` of `M` in `ℝ^N` a plane
`(x, S)` corresponds to the point `e x` and the orthogonal projection onto `de (S)`. We take the
coarsest topology for which all these maps are continuous. If `M` is a closed manifold, such
embeddings exist, and this is the usual topology. -/
noncomputable instance : TopologicalSpace (Plane n M) :=
  ⨅ (N : ℕ) (e : EuclideanEmbedding n M N), TopologicalSpace.induced
    (fun P : Plane n M => (e.1 P.pt, (e.image P).starProjection)) inferInstance

noncomputable instance : MeasurableSpace (Plane n M) := borel _

instance : BorelSpace (Plane n M) := ⟨rfl⟩

variable {n M} [IsManifold (𝓡 n) ∞ M] {m : ℕ}

/-- The Gram matrix of vectors in a tangent space for a tensor `g`. -/
def gram (g : SymTensor n M) (x : M) {ι : Type} (v : ι → TangentSpace (𝓡 n) x) : Matrix ι ι ℝ :=
  Matrix.of fun i j => g.1 x (v i) (v j)

/-- The area density of a map `F : ℝ^m → M` for the metric `g`, at a point where `F` is
differentiable: the square root of the determinant of the Gram matrix of the partial derivatives. -/
noncomputable def areaDensity (g : SymTensor n M) (F : Eu m → M) (y : Eu m) : ℝ :=
  √(gram g (F y) fun i : Fin m =>
    mfderiv (𝓡 m) (𝓡 n) F y (EuclideanSpace.single i (1 : ℝ))).det

/-- The varifold of the restriction of a map `F : ℝ^m → M` to a set `K`, for a map that is `C¹` near
`K`: the image of the area measure under `y ↦ dF (ℝ^m)`. -/
noncomputable def pieceVarifold (g : SymTensor n M) (F : Eu m → M) (K : Set (Eu m)) :
    Measure (Plane n M) :=
  ((volume.restrict K).withDensity fun y => ENNReal.ofReal (areaDensity g F y)).map
    fun y => ⟨F y, (mfderiv (𝓡 m) (𝓡 n) F y).range⟩

/-- `V` is an **integral `m`-varifold** of finite mass: a countable sum of varifolds of compact
pieces of embedded `C¹` submanifolds of dimension `m`. A piece that occurs `q` times
contributes `q` to the multiplicity. -/
def IsIntegralVarifold (m : ℕ) (g : SymTensor n M) (V : Measure (Plane n M)) : Prop :=
  V univ ≠ ⊤ ∧ ∃ (F : ℕ → Eu m → M) (K : ℕ → Set (Eu m)),
    (∀ j, IsCompact (K j) ∧ InjOn (F j) (K j) ∧ ∃ O, IsOpen O ∧ K j ⊆ O ∧
      ContMDiffOn (𝓡 m) (𝓡 n) 1 (F j) O ∧
      ∀ y ∈ K j, Function.Injective (mfderiv (𝓡 m) (𝓡 n) (F j) y)) ∧
    V = Measure.sum fun j => pieceVarifold g (F j) (K j)

/-- The factor by which the map `φ : M → M` changes the area of the plane `P` for a metric `g`, if
`φ` is differentiable at the base point of `P`. -/
noncomputable def planeJacobian (g : SymTensor n M) (φ : M → M) (P : Plane n M) : ℝ :=
  √((gram g (φ P.pt) fun i => mfderiv (𝓡 n) (𝓡 n) φ P.pt (Module.finBasis ℝ P.dir i)).det /
    (gram g P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)).det)

/-- `V` is **stationary**: it has finite mass, and for every smooth family `Φ s` of maps of `M` with
`Φ 0 = id` the derivative of the mass of the image of `V` under `Φ s` vanishes at `s = 0`. -/
def IsStationary (g : SymTensor n M) (V : Measure (Plane n M)) : Prop :=
  V univ ≠ ⊤ ∧ ∀ Φ : ℝ × M → M, ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ → (∀ x, Φ (0, x) = x) →
    HasDerivAt (fun s => ∫ P, planeJacobian g (fun x => Φ (s, x)) P ∂V) 0 0

end Varifolds

/-! ### Closed immersed submanifolds -/

section Immersions

/-- A nonempty closed smooth manifold of dimension `m`, not necessarily connected or orientable. -/
structure ClosedManifold (m : ℕ) where
  /-- The underlying set. -/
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

/-- `μ` is the area measure of the `C¹` map `f : S → M` for the metric `g`: in every chart of `S` it
has the area density of `f` in this chart. -/
def IsAreaMeasure (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) (μ : Measure S) : Prop :=
  ∀ (p : S) (A : Set S), MeasurableSet A → A ⊆ (chartAt (Eu m) p).source →
    μ A = ∫⁻ y in chartAt (Eu m) p '' A,
      ENNReal.ofReal (areaDensity g (f ∘ (chartAt (Eu m) p).symm) y)

open scoped Classical in
/-- The **area measure** of a `C¹` map `f : S → M` for the metric `g`. The value is `0` for a map
that has no area measure. Every smooth map has one. -/
noncomputable def areaMeasure (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) : Measure S :=
  if h : ∃ μ, IsAreaMeasure g S f μ then h.choose else 0

/-- The **varifold `V_f`** of an immersion `f : S → M`: the image of the area measure under
`x ↦ df (T_x S)`. -/
noncomputable def immersedVarifold (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) :
    Measure (Plane n M) :=
  (areaMeasure g S f).map fun x => ⟨f x, (mfderiv (𝓡 m) (𝓡 n) f x).range⟩

/-- `f : S → M` is a **closed minimal immersion**: a smooth immersion whose area is critical under
all smooth variations. -/
structure IsMinimalImmersion (g : SymTensor n M) (S : ClosedManifold m) (f : S → M) : Prop where
  smooth : ContMDiff (𝓡 m) (𝓡 n) ∞ f
  immersion : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)
  critical : ∀ F : ℝ × S → M, ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 n) ∞ F → (∀ x, F (0, x) = f x) →
    HasDerivAt (fun s => (areaMeasure g S fun x => F (s, x)).real univ) 0 0

/-- The set `S_m(g)`: for `m = 1` all nonzero stationary integral 1-varifolds, for `m ≥ 2` the
varifolds of closed minimal immersions of dimension `m`. -/
def stationaryClass (g : SymTensor n M) (m : ℕ) : Set (Measure (Plane n M)) :=
  if m = 1 then {V | V ≠ 0 ∧ IsIntegralVarifold 1 g V ∧ IsStationary g V}
  else {V | ∃ (S : ClosedManifold m) (f : S → M), IsMinimalImmersion g S f ∧
    V = immersedVarifold g S f}

/-- **Property (1)** of a metric `g`: every rational linear relation between the masses of
elements of `S_1(g) ∪ ... ∪ S_{n-1}(g)` is a relation between the varifolds. The conclusion says
that the signed measure `∑ c_a V_a` vanishes on every Borel set. -/
def HasIndependentMasses (g : SymTensor n M) : Prop :=
  ∀ (N : ℕ) (V : Fin N → Measure (Plane n M)) (c : Fin N → ℚ),
    (∀ a, ∃ m, 1 ≤ m ∧ m ≤ n - 1 ∧ V a ∈ stationaryClass g m) →
    ∑ a, (c a : ℝ) * (V a).real univ = 0 →
    ∀ A : Set (Plane n M), MeasurableSet A → ∑ a, (c a : ℝ) * (V a).real A = 0

end Immersions

/-!
## Smooth paths of tensors and the derivative of the mass

Paths of smooth symmetric 2-tensors that are smooth in the time and the point together, the trace of
a tensor on a tangent plane, and the derivative `D_k(V)` of the mass of a varifold.
-/

section Paths

open Bundle

variable {n : ℕ} {M : ClosedManifold n}

/-- A path of tensors that is smooth in the time and in the point of `M` together. -/
def IsSmoothPath (γ : ℝ → SymTensor n M) : Prop :=
  ContMDiff (𝓘(ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, Eu n →L[ℝ] Eu n →L[ℝ] ℝ)) ∞
    fun p : ℝ × M => TotalSpace.mk' (Eu n →L[ℝ] Eu n →L[ℝ] ℝ)
      (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)
      p.2 ((γ p.1).1 p.2)

/-- A smooth path of tensors `γ` with the time derivative `γ'`. -/
structure HasPathDeriv (γ γ' : ℝ → SymTensor n M) : Prop where
  smooth : IsSmoothPath γ
  smooth_deriv : IsSmoothPath γ'
  hasDerivAt : ∀ (t : ℝ) (p : M) (v w : TangentSpace (𝓡 n) p),
    HasDerivAt (fun s => (γ s).1 p v w) ((γ' t).1 p v w) t

/-- The trace of the tensor `k` on the plane `P` with respect to the metric `g`. -/
noncomputable def planeTrace (g k : SymTensor n M) (P : Plane n M) : ℝ :=
  ((gram g P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt))⁻¹ *
    gram k P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)).trace

/-- The derivative `D_k(V)` of the mass of a varifold `V` of finite mass if the metric `g` moves in
the direction `k`. -/
noncomputable def massDerivative (g k : SymTensor n M) (V : Measure (Plane n M)) : ℝ :=
  ∫ P, planeTrace g k P / 2 ∂V

variable (M) in
/-- A continuous symmetric 2-tensor on `M`. -/
structure ContinuousTensor where
  /-- The bilinear forms on the tangent spaces. -/
  form : ∀ x : M, TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ
  symm : ∀ (x : M) (v w : TangentSpace (𝓡 n) x), form x v w = form x w v
  continuous : Continuous fun x : M => TotalSpace.mk' (Eu n →L[ℝ] Eu n →L[ℝ] ℝ)
    (E := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) x (form x)

/-- The trace of a continuous tensor `k` on the plane `P` with respect to the metric `g`. -/
noncomputable def ContinuousTensor.trace (k : ContinuousTensor M) (g : SymTensor n M)
    (P : Plane n M) : ℝ :=
  ((gram g P.pt fun i => (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt))⁻¹ *
    Matrix.of fun i j => k.form P.pt (Module.finBasis ℝ P.dir i : TangentSpace (𝓡 n) P.pt)
      (Module.finBasis ℝ P.dir j : TangentSpace (𝓡 n) P.pt)).trace

end Paths

/-!
## The widths of a closed Riemannian manifold in codimension one

The `p`-width `ω_p(g)`, `p ≥ 1`, of modulo 2 cycles of dimension `n - 1` in a closed connected
manifold `M` of dimension `n`, as in K. Irie, F. C. Marques, A. Neves, *Density of minimal
hypersurfaces for generic metrics*, Ann. of Math. 187 (2018), Section 2. Only boundaries are used,
that is, the path component of zero in the space of cycles.

* A cycle is the boundary `T = ∂U` of a Borel set `U ⊆ M`. The sets `U` and `Uᶜ` have the same
  boundary, and there is no other set with this boundary, up to null sets.
* The mass of `∂U` is the area of the essential boundary of `U`: the points where `U` has neither
  density `0` nor density `1` (theorems of De Giorgi and Federer). The area is the Hausdorff measure
  of dimension `n - 1` for the distance of `g`.
* A family of cycles `∂U_x` over a finite simplicial complex is continuous in the flat topology if
  over every simplex one can choose between `U_x` and its complement such that the chosen sets
  depend continuously on `x` in `L¹`.
* Let `λ` be the generator of the first cohomology of the space of these cycles, with coefficients
  modulo 2. The pullback of `λ` by the family is the obstruction to such a choice over the whole
  complex. On an edge it is `0` if the chosen sets at the two end points are both the given sets
  `U_x` or both their complements, and `1` otherwise.
* The family is a `p`-sweepout if the `p`-th cup power of this class is not zero.
* `ω_p(g)` is the infimum, over all `p`-sweepouts without concentration of mass, of the supremum of
  the masses.
-/

section CodimensionOne

open scoped ENNReal symmDiff

/-! ### Hausdorff measure for a given distance function -/

section Hausdorff

variable {X : Type}

/-- The diameter of a set for the distance function `d`. -/
noncomputable def setDiam (d : X → X → ℝ≥0∞) (A : Set X) : ℝ≥0∞ :=
  ⨆ (x ∈ A) (y ∈ A), d x y

/-- The **Hausdorff measure** of dimension `m` for the distance function `d`, with the factor for
which it is the Lebesgue measure on `ℝ^m`. The formula is the one of `μH[m]` in Mathlib. -/
noncomputable def hausdorffArea (d : X → X → ℝ≥0∞) (m : ℕ) (A : Set X) : ℝ≥0∞ :=
  Measure.addHaarScalarFactor (volume : Measure (Eu m)) (Measure.hausdorffMeasure m) *
    ⨆ (r : ℝ≥0∞) (_ : 0 < r), ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ i, t i) (_ : ∀ i, setDiam d (t i) ≤ r),
      ∑' i, ⨆ _ : (t i).Nonempty, setDiam d (t i) ^ m

end Hausdorff

section Cycles

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]

/-! ### The distance of a metric -/

/-- The length of a `C¹` curve on the unit interval for the metric `g`. -/
noncomputable def pathLength [IsManifold (𝓡 n) ∞ M] (g : SymTensor n M) (γ : ℝ → M) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal
    √(g.1 (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)))

/-- The **distance** of two points for the metric `g`: the infimum of the lengths of the `C¹` curves
from one to the other. -/
noncomputable def riemDist [IsManifold (𝓡 n) ∞ M] (g : SymTensor n M) (x y : M) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → M) (_ : ContMDiff 𝓘(ℝ) (𝓡 n) 1 γ ∧ γ 0 = x ∧ γ 1 = y), pathLength g γ

/-! ### Sets and their boundaries -/

/-- The set `A` has **density zero** at `x`: the part of `A` in a small ball around `x`, in the
chart at `x`, has a volume that is small compared with the volume of the ball. -/
def HasDensityZero (A : Set M) (x : M) : Prop :=
  Filter.Tendsto (fun r : ℝ =>
    volume ((chartAt (Eu n) x).symm ⁻¹' A ∩ Metric.ball (chartAt (Eu n) x x) r) /
      volume (Metric.ball (chartAt (Eu n) x x) r)) (𝓝[>] 0) (𝓝 0)

variable (n) in
/-- The **essential boundary** of `U`: the points where neither `U` nor its complement has density
zero. -/
def essBoundary (U : Set M) : Set M :=
  {x | ¬ HasDensityZero (n := n) U x ∧ ¬ HasDensityZero (n := n) Uᶜ x}

/-- The mass of the cycle `∂U` in the set `B`, for the metric `g`: the area of the part of the
essential boundary of `U` that lies in `B`. -/
noncomputable def boundaryMass [IsManifold (𝓡 n) ∞ M] (g : SymTensor n M) (U B : Set M) : ℝ≥0∞ :=
  hausdorffArea (riemDist g) (n - 1) (essBoundary n U ∩ B)

variable (n) in
/-- The sets `V x` depend **continuously on `x ∈ s` in `L¹`**: the volume of the symmetric
difference of `V y` and `V x` tends to zero as `y → x` in `s`. Here `M` is compact. This does not
depend on a metric, and it is expressed on the compact subsets of the charts. -/
def IsL1Continuous {X : Type} [TopologicalSpace X] (V : X → Set M) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ (q : M) (C : Set (Eu n)), IsCompact C → C ⊆ (chartAt (Eu n) q).target →
    Filter.Tendsto (fun y => volume (C ∩ (chartAt (Eu n) q).symm ⁻¹' (V y ∆ V x))) (𝓝[s] x) (𝓝 0)

end Cycles

/-! ### Finite simplicial complexes -/

section Complexes

variable {N : ℕ}

/-- The closed simplex with the vertices `s` in `ℝ^N`: the points with barycentric coordinates
`x_i ≥ 0`, `∑ x_i = 1`, and `x_i = 0` for all `i` outside `s`. -/
def cell (s : Finset (Fin N)) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i ∉ s, x i = 0}

/-- The space `|K|` of a finite simplicial complex `K` whose vertices are among `1, ..., N`. -/
def realization (K : PreAbstractSimplicialComplex (Fin N)) : Set (Fin N → ℝ) :=
  ⋃ s ∈ K, cell s

/-- The vertex `i` as a point of `ℝ^N`. -/
def vertex (i : Fin N) : Fin N → ℝ := Pi.single i 1

/-- The `p`-th **cup power** of a 1-cochain `w` modulo 2 on a simplex with the vertices
`i_0 < ... < i_p`: the product `w (i_0, i_1) w (i_1, i_2) ⋯ w (i_{p-1}, i_p)`. -/
def cupPower (w : Fin N → Fin N → ZMod 2) (p : ℕ) (s : Finset (Fin N)) (hs : s.card = p + 1) :
    ZMod 2 :=
  ∏ a : Fin p, w (s.orderEmbOfFin hs a.castSucc) (s.orderEmbOfFin hs a.succ)

/-- The `p`-th cup power of the 1-cochain `w` is **not a coboundary** on `K`. If `w` is a cocycle,
this says that the class of the power in `H^p(K; ℤ/2)` is not zero. Here `p ≥ 1`. -/
def HasNonzeroPower (K : PreAbstractSimplicialComplex (Fin N)) (w : Fin N → Fin N → ZMod 2)
    (p : ℕ) : Prop :=
  ¬ ∃ c : Finset (Fin N) → ZMod 2, ∀ s ∈ K, ∀ hs : s.card = p + 1,
    cupPower w p s hs = ∑ i ∈ s, c (s.erase i)

end Complexes

/-! ### Families of cycles, sweepouts and widths -/

section Widths

/-- A **family of cycles** `∂U_x`, `x ∈ |K|`, that is continuous in the flat topology. Over each
simplex `s` of `K` there are sets `V_{s,x}` that depend continuously on `x` in `L¹`, and each of
them is `U_x` or its complement. -/
structure CycleFamily (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Eu n) M] {N : ℕ}
    (K : PreAbstractSimplicialComplex (Fin N)) where
  /-- The sets `U_x`. -/
  region : (Fin N → ℝ) → Set M
  /-- The sets `V_{s,x}`. -/
  lift : Finset (Fin N) → (Fin N → ℝ) → Set M
  measurable : ∀ x ∈ realization K, MeasurableSet[borel M] (region x)
  lift_eq : ∀ s ∈ K, ∀ x ∈ cell s, lift s x = region x ∨ lift s x = (region x)ᶜ
  continuous : ∀ s ∈ K, IsL1Continuous n (lift s) (cell s)

namespace CycleFamily

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M] {N : ℕ}
  {K : PreAbstractSimplicialComplex (Fin N)}

open scoped Classical in
/-- The pullback of the class `λ`, as a cochain on the edges: it is `0` on the edge from `i` to `j`
if the sets `V_{s,x}` for `s = {i, j}` agree with `U_x` at both end points or at none of them. It is
a cocycle and does not depend on the choice of the sets `V_{s,x}`. -/
noncomputable def edgeClass (Φ : CycleFamily n M K) (i j : Fin N) : ZMod 2 :=
  if (Φ.lift {i, j} (vertex i) = Φ.region (vertex i) ↔
    Φ.lift {i, j} (vertex j) = Φ.region (vertex j)) then 0 else 1

/-- The family is a **`p`-sweepout**: the pullback of `λ^p` is not zero in `H^p(K; ℤ/2)`.
Here `p ≥ 1`. -/
def IsSweepout (Φ : CycleFamily n M K) (p : ℕ) : Prop :=
  HasNonzeroPower K Φ.edgeClass p

variable [IsManifold (𝓡 n) ∞ M]

/-- The family has **no concentration of mass**: the supremum of the masses of the cycles of the
family in balls of radius `r` tends to zero as `r → 0`. -/
def NoConcentration (Φ : CycleFamily n M K) (g : SymTensor n M) : Prop :=
  Filter.Tendsto (fun r : ℝ≥0∞ => ⨆ (x ∈ realization K) (q : M),
    boundaryMass g (Φ.region x) {y | riemDist g q y < r}) (𝓝[>] 0) (𝓝 0)

/-- The supremum of the masses of the cycles of the family. -/
noncomputable def maxMass (Φ : CycleFamily n M K) (g : SymTensor n M) : ℝ≥0∞ :=
  ⨆ x ∈ realization K, boundaryMass g (Φ.region x) univ

end CycleFamily

/-- The **`p`-width** `ω_p(g)` of `(M, g)` for modulo 2 cycles of dimension `n - 1`, where `p ≥ 1`.
For `p = 0` the value is `⊤`, since there is no sweepout. -/
noncomputable def width {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Eu n) M]
    [IsManifold (𝓡 n) ∞ M] (g : SymTensor n M) (p : ℕ) : ℝ≥0∞ :=
  ⨅ (N : ℕ) (K : PreAbstractSimplicialComplex (Fin N)) (Φ : CycleFamily n M K)
    (_ : Φ.IsSweepout p ∧ Φ.NoConcentration g), Φ.maxMass g

end Widths

end CodimensionOne

end DistinctAreas

namespace MinimalEquidistribution
open DistinctAreas
/-- Smooth compactly supported test forms for currents. -/
abbrev TestForm (N k : ℕ) :=
  {η : Eu N → Eu N [⋀^Fin k]→L[ℝ] ℝ // ContDiff ℝ ∞ η ∧ HasCompactSupport η}
noncomputable def testDifferential {N k : ℕ} (η : TestForm N k) :
    Eu N → Eu N [⋀^Fin (k + 1)]→L[ℝ] ℝ := extDeriv η.1
variable {n : ℕ} {M : ClosedManifold n}
/-- Distance of the points plus distance of the two projections. -/
noncomputable def embeddedPlaneDist {N : ℕ} (e : EuclideanEmbedding n M N) (P Q : Plane n M) : ℝ :=
  dist (e.1 P.pt) (e.1 Q.pt) + dist (e.image P).starProjection (e.image Q).starProjection
/-- Orthonormality of a parametrization at the origin. -/
def isOrthonormalChartAtZero (g : SymTensor n M) (ψ : Eu n → M) : Prop :=
  ∀ u v : Eu n, g.1 (ψ 0) (mfderiv (𝓡 n) (𝓡 n) ψ 0 u)
    (mfderiv (𝓡 n) (𝓡 n) ψ 0 v) = inner ℝ u v
end MinimalEquidistribution
