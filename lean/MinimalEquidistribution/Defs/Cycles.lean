/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module
public import MinimalEquidistribution.Defs.RegistryInstances

public import MinimalEquidistribution.Proofs.RectifiableOverlap

/-!
# Mod-2 integral `m`-cycles, flat norm, and equation (5)

We equip `RectChain m M` with its mod-2 abelian group structure (`S + T = S Δ T`, `S + S = 0`),
define integer rectifiable currents in the ambient Euclidean embedding `canonicalAmbient M`,
mod-2 boundaries, mod-2 integral `m`-cycles `\mathcal Z_m(M; \mathbb Z_2)`, the flat norm
`\mathcal F_g`, the zero path component `\mathcal Z_m(M; \mathbb Z_2)_0`, and prove the paper
equation `(5)`: `\mathbf F(|S|_g, |T|_g) ≤ \mathbf M_g(S - T)`.
-/

@[expose] public section

open scoped Manifold ContDiff Topology ENNReal symmDiff
open MeasureTheory Set Filter

namespace MinimalEquidistribution
open scoped RegistryInstances

open DistinctAreas

variable {n m : ℕ} {M : ClosedManifold n}

/-! ### Abelian group structure on mod-2 rectifiable `m`-chains -/

namespace RectChain

/-- The zero mod-2 rectifiable `m`-chain. -/
noncomputable def zero (m : ℕ) (M : ClosedManifold n) : RectChain m M :=
  Quotient.mk _ (RectRep.zero m M)

/-- Mod-2 addition of rectifiable `m`-chains (symmetric difference of carriers). -/
noncomputable def add (S T : RectChain m M) : RectChain m M :=
  Quotient.lift₂ (fun R₁ R₂ => Quotient.mk (RectRep.setoid m M) (R₁.symmDiff R₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (RectRep.symmDiff_equiv h₁ h₂)) S T

noncomputable instance : Zero (RectChain m M) := ⟨RectChain.zero m M⟩
noncomputable instance : Add (RectChain m M) := ⟨RectChain.add⟩
noncomputable instance : Neg (RectChain m M) := ⟨id⟩
noncomputable instance : Sub (RectChain m M) := ⟨RectChain.add⟩

theorem mass_ne_top (g : SymTensor n M) (hg : g ∈ Met n M) (S : RectChain m M) :
    S.mass g hg ≠ ⊤ := by
  induction S using Quotient.ind with
  | _ R => exact R.finite g hg

theorem varifold_univ_ne_top (g : SymTensor n M) (hg : g ∈ Met n M) (S : RectChain m M) :
    (S.varifold g hg) univ ≠ ⊤ :=
  S.mass_ne_top g hg

theorem varifold_zero (g : SymTensor n M) (hg : g ∈ Met n M) :
    (0 : RectChain m M).varifold g hg = 0 := by
  change (RectRep.zero m M).varifold g = 0
  simp [RectRep.varifold, RectRep.zero, pieceVarifold]

theorem mass_zero (g : SymTensor n M) (hg : g ∈ Met n M) :
    (0 : RectChain m M).mass g hg = 0 := by
  simp [RectChain.mass, varifold_zero]

/-- **Equation (5)** on rectifiable `m`-chains:
`\mathbf F(|S|_g, |T|_g) ≤ \mathbf M_g(S - T)`. -/
theorem pittsDist_varifold_le_mass_sub (g : SymTensor n M) (hg : g ∈ Met n M)
    (S T : RectChain m M) :
    pittsDist (S.varifold g hg) (T.varifold g hg) ≤ ((S - T).mass g hg).toReal := by
  induction S using Quotient.ind with
  | _ R₁ =>
    induction T using Quotient.ind with
    | _ R₂ =>
      exact RectRep.pittsDist_le_mass_symmDiff g hg R₁ R₂

/-- The support of a rectifiable `m`-chain: the topological support of its weight measure
`B ↦ \mathbf M_g(S ⌞ B)` (independent of the metric `g`). -/
def support (S : RectChain m M) : Set M :=
  {x : M | ∀ (U : Set M) (hU : IsOpen U), x ∈ U →
    ∀ (g : SymTensor n M) (hg : g ∈ Met n M), 0 < (S.restrict U hU.measurableSet).mass g hg}

end RectChain

/-! ### Integer rectifiable currents and mod-2 integral `m`-cycles -/

section Currents

-- Test forms and their differential are defined alongside smooth tensors.



/-- An integer rectifiable `k`-current supported in `M` (via an ambient embedding `A`): a countable
family of injectively parametrized `C¹` pieces of dimension `k` `(F j, K j)` with integer multiplicities `θ j : ℤ` and finite
weighted mass. -/
structure IntRectCurrent (A : Ambient M) (k : ℕ) where
  /-- The `C¹` piece maps. -/
  F : ℕ → Eu k → M
  /-- The measurable domains of the pieces. -/
  K : ℕ → Set (Eu k)
  /-- Integer multiplicities. -/
  θ : ℕ → ℤ
  /-- Each `(F j, K j)` is an injectively parametrized `C¹` piece of dimension `k`. -/
  piece : ∀ j, IsC1Piece k M (F j) (K j)
  /-- Finite weighted mass for every Riemannian metric. -/
  finite : ∀ g ∈ Met n M,
    (∑' j, (Int.natAbs (θ j) : ℝ≥0∞) * (pieceVarifold g (F j) (K j)) univ) ≠ ⊤

namespace IntRectCurrent

variable {A : Ambient M} {k : ℕ}

/-- Evaluation of an integer rectifiable `k`-current on a differential `k`-form on `ℝ^N`. -/
noncomputable def eval (I : IntRectCurrent A k)
    (η : Eu A.N → Eu A.N [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  ∑' j, (I.θ j : ℝ) * ∫ y in I.K j,
    η (A.e.1 (I.F j y)) (fun i =>
      mfderiv (𝓡 k) (𝓡 A.N) (A.e.1 ∘ I.F j) y (EuclideanSpace.single i (1 : ℝ)))

/-- The zero integer rectifiable `k`-current. -/
noncomputable def zero (A : Ambient M) (k : ℕ) : IntRectCurrent A k where
  F := fun _ _ => Classical.arbitrary M
  K := fun _ => ∅
  θ := fun _ => 0
  piece := fun _ => IsC1Piece.empty _
  finite := fun _ _ => by simp [pieceVarifold]

/-- Sum of two integer rectifiable `k`-currents (interleaving pieces). -/
def add (I₁ I₂ : IntRectCurrent A k) : IntRectCurrent A k where
  F := fun j => if j % 2 = 0 then I₁.F (j / 2) else I₂.F (j / 2)
  K := fun j => if j % 2 = 0 then I₁.K (j / 2) else I₂.K (j / 2)
  θ := fun j => if j % 2 = 0 then I₁.θ (j / 2) else I₂.θ (j / 2)
  piece := fun j => by
    split_ifs
    · exact I₁.piece (j / 2)
    · exact I₂.piece (j / 2)
  finite := fun g hg => by
    have hsplit : (∑' j : ℕ, (Int.natAbs (if j % 2 = 0 then I₁.θ (j / 2) else I₂.θ (j / 2)) : ℝ≥0∞) *
        (pieceVarifold g (if j % 2 = 0 then I₁.F (j / 2) else I₂.F (j / 2))
          (if j % 2 = 0 then I₁.K (j / 2) else I₂.K (j / 2))) univ) =
        (∑' i : ℕ, (Int.natAbs (I₁.θ i) : ℝ≥0∞) * (pieceVarifold g (I₁.F i) (I₁.K i)) univ) +
        (∑' i : ℕ, (Int.natAbs (I₂.θ i) : ℝ≥0∞) * (pieceVarifold g (I₂.F i) (I₂.K i)) univ) := by
      rw [← tsum_even_add_odd_ennreal]
      congr 1
      · refine tsum_congr fun i => ?_
        have hmod : (2 * i) % 2 = 0 := by omega
        have hdiv : (2 * i) / 2 = i := by omega
        simp [hmod, hdiv]
      · refine tsum_congr fun i => ?_
        have hdiv : (2 * i + 1) / 2 = i := by omega
        simp [hdiv]
    rw [hsplit]
    exact ENNReal.add_ne_top.2 ⟨I₁.finite g hg, I₂.finite g hg⟩

open scoped Classical in
/-- The odd-multiplicity set of an integer rectifiable `k`-current: points covered by an odd total
integer multiplicity across pieces of **nonzero** multiplicity (so padding with zero-multiplicity
pieces cannot alter `oddCarrier`). -/
def oddCarrier (I : IntRectCurrent A k) : Set M :=
  {x : M | ({j : ℕ | I.θ j ≠ 0 ∧ x ∈ I.F j '' I.K j}).Finite ∧
    Odd (∑' j : ℕ, if x ∈ I.F j '' I.K j then I.θ j else 0)}

/-- If every piece of an integer rectifiable current has multiplicity zero,
the set of points of odd multiplicity is empty. -/
theorem oddCarrier_eq_empty_of_theta_zero (I : IntRectCurrent A k) (h0 : ∀ j, I.θ j = 0) :
    I.oddCarrier = ∅ := by
  ext x
  simp [oddCarrier, h0]

end IntRectCurrent

/-- An integer rectifiable `k`-current `I` represents the mod-2 rectifiable `k`-chain `T` if its
odd-multiplicity set agrees with a representative of `T` outside an `\mathcal H^k`-null set. -/
def RepresentsMod2 {A : Ambient M} {k : ℕ} (I : IntRectCurrent A k) (T : RectChain k M) : Prop :=
  ∃ R : RectRep k M, Quotient.mk _ R = T ∧
    ∀ g ∈ Met n M, hausdorffArea (riemDist g) k (R.carrier ∆ I.oddCarrier) = 0

/-- `T : RectChain m M` is a mod-2 boundary of `Q : RectChain (m + 1) M` (Federer 4.2.26): there
exist integer rectifiable currents `IQ` (representing `Q`), `IT` (representing `T`), `IR`, and
`IRb` (representing `∂ IR` when `m ≥ 1`) with `∂ IQ = IT + 2 IR` on smooth compactly supported
`m`-forms. -/
def IsMod2Boundary (Q : RectChain (m + 1) M) (T : RectChain m M) : Prop :=
  let A := canonicalAmbient M
  ∃ (IQ : IntRectCurrent A (m + 1)) (IT : IntRectCurrent A m) (IR : IntRectCurrent A m),
    RepresentsMod2 IQ Q ∧ RepresentsMod2 IT T ∧
    (∀ η : TestForm A.N m, IQ.eval (testDifferential η) = IT.eval η.1 + 2 * IR.eval η.1) ∧
    (∀ hm : 1 ≤ m, ∃ IRb : IntRectCurrent A (m - 1),
      ∀ α : TestForm A.N (m - 1),
        IR.eval (fun x => (Nat.sub_add_cancel hm : m - 1 + 1 = m) ▸ testDifferential α x) = IRb.eval α.1)

/-- `T : RectChain m M` is a mod-2 integral `m`-cycle (`\partial T = 0 \pmod 2`). For `m ≥ 1`
there exist integer rectifiable currents `IT` representing `T` and `IR` of dimension `m - 1` such
that `IT (d α) = 2 IR (α)` for all smooth compactly supported `(m - 1)`-forms `α`. -/
def IsMod2Cycle (T : RectChain m M) : Prop :=
  let A := canonicalAmbient M
  ∀ hm : 1 ≤ m,
    ∃ (IT : IntRectCurrent A m) (IR : IntRectCurrent A (m - 1)),
      RepresentsMod2 IT T ∧
      ∀ α : TestForm A.N (m - 1),
        IT.eval (fun x => (Nat.sub_add_cancel hm : m - 1 + 1 = m) ▸ testDifferential α x) = 2 * IR.eval α.1

/-- The space `\mathcal Z_m(M; \mathbb Z_2)` of mod-2 integral `m`-cycles on `M`. -/
def Mod2Cycle (m : ℕ) (M : ClosedManifold n) : Type :=
  {T : RectChain m M // IsMod2Cycle T}

namespace Mod2Cycle

/-- The associated integral `m`-varifold `|T|_g` of a mod-2 integral `m`-cycle. -/
noncomputable def varifold (g : SymTensor n M) (hg : g ∈ Met n M) (T : Mod2Cycle m M) :
    Measure (Plane n M) :=
  T.1.varifold g hg

/-- The mass `\mathbf M_g(T)` of a mod-2 integral `m`-cycle. -/
noncomputable def mass (g : SymTensor n M) (hg : g ∈ Met n M) (T : Mod2Cycle m M) : ℝ≥0∞ :=
  T.1.mass g hg

/-- The flat norm `\mathcal F_g(T)` of a mod-2 integral `m`-cycle:
`\inf \{ \mathbf M_g(A) + \mathbf M_g(B) : T + A = \partial B \pmod 2 \}`. -/
noncomputable def flatNorm (g : SymTensor n M) (hg : g ∈ Met n M) (T : Mod2Cycle m M) : ℝ≥0∞ :=
  ⨅ (A : RectChain m M) (B : RectChain (m + 1) M) (_ : IsMod2Boundary B (T.1 + A)),
    A.mass g hg + B.mass g hg

/-- The flat distance `\mathcal F_g(S - T)` between two mod-2 integral `m`-cycles. -/
noncomputable def flatDist (g : SymTensor n M) (hg : g ∈ Met n M) (S T : Mod2Cycle m M) : ℝ≥0∞ :=
  ⨅ (A : RectChain m M) (B : RectChain (m + 1) M) (_ : IsMod2Boundary B ((S.1 - T.1) + A)),
    A.mass g hg + B.mass g hg

/-- **Equation (5)** on mod-2 integral `m`-cycles:
`\mathbf F(|S|_g, |T|_g) ≤ \mathbf M_g(S - T)`. -/
theorem pittsDist_varifold_le_mass_sub (g : SymTensor n M) (hg : g ∈ Met n M)
    (S T : Mod2Cycle m M) :
    pittsDist (S.varifold g hg) (T.varifold g hg) ≤ ((S.1 - T.1).mass g hg).toReal :=
  RectChain.pittsDist_varifold_le_mass_sub g hg S.1 T.1

/-- The flat topology on `\mathcal Z_m(M; \mathbb Z_2)`: sets `U` containing a flat-norm ball
around each of their points (metric-independent since `M` is compact). -/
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
