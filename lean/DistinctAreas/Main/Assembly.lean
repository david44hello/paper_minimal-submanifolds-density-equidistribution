/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.Model

/-!
# From local models to residual and shy sets

If the elements of `S_m(g)`, `1 ≤ m ≤ n - 1`, are realized by countably many local models, then the
property (1) holds for a residual set of parameters of a family of metrics, and it fails only in
a shy Borel set. This is the proof of Theorem 1.1 in Section 3 of the paper.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- The model has a zero for the metric `g` with the mass `v` and the derivative `d`. -/
def Model.Realizes (A : Model M) (g : SymTensor n M) (v : ℝ) (d : SymTensor n M → ℝ) : Prop :=
  g ∈ A.domain ∧ ∃ u ∈ A.zeros g, A.value g u = v ∧ ∀ k, A.deriv g k u = d k

/-- There are countably many models with the following property. For every metric `g` the mass of an
element of `S_m(g)` and the derivative of the mass are finite sums of values and derivatives that
these models have at zeros for `g`. -/
def HasModels (M : ClosedManifold n) (m : ℕ) : Prop :=
  ∃ A : ℕ → Model M, ∀ g ∈ Met n M, ∀ V ∈ stationaryClass g m,
    ∃ (r : ℕ) (j : Fin r → ℕ) (v : Fin r → ℝ) (d : Fin r → SymTensor n M → ℝ),
      (∀ i, (A (j i)).Realizes g (v i) (d i)) ∧ V.real univ = ∑ i, v i ∧
      ∀ k, massDerivative g k V = ∑ i, d i k

variable {Par : Type} [AddCommGroup Par] [Module ℝ Par] [TopologicalSpace Par]

/-- The directions of a family of metrics **separate** varifolds: a relation between the derivatives
of the masses in all these directions is a relation between the varifolds (Lemma 2.1). -/
def MetricFamily.Separates (Fam : MetricFamily M Par) : Prop :=
  ∀ p ∈ Fam.dom, ∀ (N : ℕ) (V : Fin N → Measure (Plane n M)) (c : Fin N → ℚ),
    (∀ a, ∃ m, 1 ≤ m ∧ m ≤ n - 1 ∧ V a ∈ stationaryClass (Fam.met p) m) →
    (∀ i, ∑ a, (c a : ℝ) * massDerivative (Fam.met p) (Fam.field i p) (V a) = 0) →
    ∀ A : Set (Plane n M), MeasurableSet A → ∑ a, (c a : ℝ) * (V a).real A = 0

/-- One sequence of models for all dimensions `1 ≤ m ≤ n - 1`. -/
theorem exists_models_all (hn : 2 ≤ n) (hmod : ∀ m, 1 ≤ m → m ≤ n - 1 → HasModels M m) :
    ∃ A : ℕ → Model M, ∀ g ∈ Met n M, ∀ m, 1 ≤ m → m ≤ n - 1 → ∀ V ∈ stationaryClass g m,
      ∃ (r : ℕ) (j : Fin r → ℕ) (v : Fin r → ℝ) (d : Fin r → SymTensor n M → ℝ),
        (∀ i, (A (j i)).Realizes g (v i) (d i)) ∧ V.real univ = ∑ i, v i ∧
        ∀ k, massDerivative g k V = ∑ i, d i k := by
  classical
  choose A hA using hmod
  refine ⟨fun l => if h : 1 ≤ l.unpair.1 ∧ l.unpair.1 ≤ n - 1 then A _ h.1 h.2 l.unpair.2
    else A 1 le_rfl (by omega) 0, fun g hg m h1 h2 V hV => ?_⟩
  obtain ⟨r, j, v, d, hr, hv, hd⟩ := hA m h1 h2 g hg V hV
  refine ⟨r, fun i => Nat.pair m (j i), v, d, fun i => ?_, hv, hd⟩
  have h3 : 1 ≤ (Nat.pair m (j i)).unpair.1 ∧ (Nat.pair m (j i)).unpair.1 ≤ n - 1 := by
    simp [h1, h2]
  beta_reduce
  rw [dite_eq_left h3]
  convert hr i using 2 <;> simp

/-- A parameter for which the property (1) fails lies in an exceptional set. -/
theorem exists_mem_exceptionalSet (Fam : MetricFamily M Par) (hsep : Fam.Separates)
    {A : ℕ → Model M} (hA : ∀ g ∈ Met n M, ∀ m, 1 ≤ m → m ≤ n - 1 → ∀ V ∈ stationaryClass g m,
      ∃ (r : ℕ) (j : Fin r → ℕ) (v : Fin r → ℝ) (d : Fin r → SymTensor n M → ℝ),
        (∀ i, (A (j i)).Realizes g (v i) (d i)) ∧ V.real univ = ∑ i, v i ∧
        ∀ k, massDerivative g k V = ∑ i, d i k)
    {p : Par} (hp : p ∈ Fam.dom) (hbad : ¬ HasIndependentMasses (Fam.met p)) :
    ∃ (N : ℕ) (j : Fin N → ℕ) (c : Fin N → ℚ) (i I : ℕ), p ∈ exceptionalSet Fam A j c i I := by
  unfold HasIndependentMasses at hbad
  push Not at hbad
  obtain ⟨N, V, c, hV, hsum, B, hB, hne⟩ := hbad
  obtain ⟨i, hi⟩ : ∃ i, ∑ a, (c a : ℝ) * massDerivative (Fam.met p) (Fam.field i p) (V a) ≠ 0 := by
    by_contra! hcon
    exact hne (hsep p hp N V c hV hcon B hB)
  choose m hm1 hm2 hVm using hV
  choose r j v d hr hv hd using fun a => hA (Fam.met p) (Fam.met_mem p hp) (m a) (hm1 a) (hm2 a)
    (V a) (hVm a)
  let e : (Σ a : Fin N, Fin (r a)) ≃ Fin (∑ a, r a) := finSigmaFinEquiv
  have hflat : ∀ w : ∀ a, Fin (r a) → ℝ, ∑ x : Fin (∑ a, r a),
      (c (e.symm x).1 : ℝ) * w (e.symm x).1 (e.symm x).2 = ∑ a, (c a : ℝ) * ∑ l, w a l := by
    intro w
    rw [e.symm.sum_comp (fun y : Σ a : Fin N, Fin (r a) => (c y.1 : ℝ) * w y.1 y.2),
      Fintype.sum_sigma]
    simp_rw [Finset.mul_sum]
  choose hdom u hu hval hder using hr
  obtain ⟨I, hI⟩ := exists_nat_one_div_lt (abs_pos.2 hi)
  refine ⟨∑ a, r a, fun x => j (e.symm x).1 (e.symm x).2, fun x => c (e.symm x).1, i, I, hp,
    fun x => hdom _ _, fun x => u _ _, fun x => hu _ _, ?_, ?_⟩
  · simp_rw [hval]
    rw [hflat fun a l => v a l]
    simp_rw [← hv]
    exact hsum
  · simp_rw [hder]
    rw [hflat fun a l => d a l (Fam.field i p)]
    simp_rw [← hd]
    exact hI.le

/-- **Section 3 for a family of metrics.** Let `n ≥ 2`. Assume that the directions of the family
separate varifolds and have a random series, and that for `1 ≤ m ≤ n - 1` the elements of `S_m(g)`
are realized by countably many local models. Then the property (1) holds for a residual set of
parameters, and the parameters without it are contained in a shy Borel set. -/
theorem residual_and_shy_of_models [IsTopologicalAddGroup Par] [ContinuousSMul ℝ Par]
    [FirstCountableTopology Par] (hn : 2 ≤ n) (Fam : MetricFamily M Par) (hsep : Fam.Separates)
    (hdir : HasRandomSeries Fam.dir) (hmod : ∀ m, 1 ≤ m → m ≤ n - 1 → HasModels M m) :
    {p : Fam.dom | HasIndependentMasses (Fam.met p)} ∈ residual Fam.dom ∧
      InShyBorel {p | p ∈ Fam.dom ∧ ¬ HasIndependentMasses (Fam.met p)} := by
  obtain ⟨A, hA⟩ := exists_models_all hn hmod
  let ι := Σ N : ℕ, (Fin N → ℕ) × (Fin N → ℚ) × ℕ × ℕ
  exact residual_and_shy (Good := {p | HasIndependentMasses (Fam.met p)}) (ι := ι) Fam.dom_open
    (fun x => exceptionalSet Fam A x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) Fam.dir (fun x => x.2.2.2.1)
    hdir
    (fun p hp hbad => by
      obtain ⟨N, j, c, i, I, h⟩ := exists_mem_exceptionalSet Fam hsep hA hp hbad
      exact ⟨⟨N, j, c, i, I⟩, h⟩)
    (fun x => exceptionalSet_closed Fam A _ _ _ _)
    (fun x p => exceptionalSet_null Fam A _ _ _ _ p)

end DistinctAreas
