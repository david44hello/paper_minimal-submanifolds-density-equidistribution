/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import DistinctAreas.Main.Families

/-!
# The complement of `U` is a Borel set

A local model is **sound** if each of its zeros is a minimal object. If the minimal objects have
countably many sound local models, the metrics without the property (1) are exactly the union of
the exceptional sets. So they form a countable union of closed subsets of `Met(M)`, a Borel set.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace DistinctAreas

variable {n : ℕ} {M : ClosedManifold n}

/-- Every zero of the model comes from a varifold in `S_m(g)`, or from the varifold `0`, with the
same mass and the same derivatives. -/
def Model.IsSound (A : Model M) (m : ℕ) : Prop :=
  ∀ g ∈ Met n M, g ∈ A.domain → ∀ u ∈ A.zeros g, ∃ V : Measure (Plane n M),
    (V = 0 ∨ V ∈ stationaryClass g m) ∧ V.real univ = A.value g u ∧
    ∀ k, massDerivative g k V = A.deriv g k u

/-- The elements of `S_m(g)`, for all metrics `g`, are finite sums of objects that are realized by
countably many sound models. -/
def HasSoundModels (M : ClosedManifold n) (m : ℕ) : Prop :=
  ∃ A : ℕ → Model M, (∀ j, (A j).IsSound m) ∧ ∀ g ∈ Met n M, ∀ V ∈ stationaryClass g m,
    ∃ (r : ℕ) (j : Fin r → ℕ) (v : Fin r → ℝ) (d : Fin r → SymTensor n M → ℝ),
      (∀ i, (A (j i)).Realizes g (v i) (d i)) ∧ V.real univ = ∑ i, v i ∧
      ∀ k, massDerivative g k V = ∑ i, d i k

/-- Sound local models are local models. -/
theorem HasSoundModels.hasModels {m : ℕ} (h : HasSoundModels M m) : HasModels M m :=
  let ⟨A, _, hA⟩ := h
  ⟨A, hA⟩

/-- One sequence of sound models for all dimensions `1 ≤ m ≤ n - 1`. -/
theorem exists_sound_models_all (hn : 2 ≤ n) (hmod : ∀ m, 1 ≤ m → m ≤ n - 1 → HasSoundModels M m) :
    ∃ A : ℕ → Model M, (∀ l, ∃ m, 1 ≤ m ∧ m ≤ n - 1 ∧ (A l).IsSound m) ∧
      ∀ g ∈ Met n M, ∀ m, 1 ≤ m → m ≤ n - 1 → ∀ V ∈ stationaryClass g m,
      ∃ (r : ℕ) (j : Fin r → ℕ) (v : Fin r → ℝ) (d : Fin r → SymTensor n M → ℝ),
        (∀ i, (A (j i)).Realizes g (v i) (d i)) ∧ V.real univ = ∑ i, v i ∧
        ∀ k, massDerivative g k V = ∑ i, d i k := by
  classical
  choose A hAs hA using hmod
  refine ⟨fun l => if h : 1 ≤ l.unpair.1 ∧ l.unpair.1 ≤ n - 1 then A _ h.1 h.2 l.unpair.2
    else A 1 le_rfl (by omega) 0, fun l => ?_, fun g hg m h1 h2 V hV => ?_⟩
  · by_cases h : 1 ≤ l.unpair.1 ∧ l.unpair.1 ≤ n - 1
    · refine ⟨l.unpair.1, h.1, h.2, ?_⟩
      beta_reduce
      rw [dite_eq_left h]
      exact hAs _ h.1 h.2 _
    · refine ⟨1, le_rfl, by omega, ?_⟩
      beta_reduce
      rw [dite_eq_right h]
      exact hAs _ _ _ _
  · obtain ⟨r, j, v, d, hr, hv, hd⟩ := hA m h1 h2 g hg V hV
    refine ⟨r, fun i => Nat.pair m (j i), v, d, fun i => ?_, hv, hd⟩
    have h3 : 1 ≤ (Nat.pair m (j i)).unpair.1 ∧ (Nat.pair m (j i)).unpair.1 ≤ n - 1 := by
      simp [h1, h2]
    beta_reduce
    rw [dite_eq_left h3]
    convert hr i using 2 <;> simp

/-- A linear relation between finitely many finite measures is a relation between the integrals. -/
theorem sum_mul_integral_eq_zero {X : Type*} [MeasurableSpace X] {N : ℕ} (V : Fin N → Measure X)
    [∀ a, IsFiniteMeasure (V a)] (c : Fin N → ℝ)
    (h : ∀ A : Set X, MeasurableSet A → ∑ a, c a * (V a).real A = 0) {F : X → ℝ}
    (hF : ∀ a, Integrable F (V a)) : ∑ a, c a * ∫ x, F x ∂(V a) = 0 := by
  let μ : Measure X := ∑ a, ENNReal.ofReal (c a) • V a
  let ν : Measure X := ∑ a, ENNReal.ofReal (-c a) • V a
  have hreal : ∀ (b : Fin N → ℝ) (A : Set X), (∑ a, ENNReal.ofReal (b a) • V a).real A =
      ∑ a, (ENNReal.ofReal (b a)).toReal * (V a).real A := by
    intro b A
    rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum fun a _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, measureReal_def]
  have hsub : ∀ a, (ENNReal.ofReal (c a)).toReal - (ENNReal.ofReal (-c a)).toReal = c a := by
    intro a
    rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
    rcases le_total 0 (c a) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h0, max_eq_left (by linarith)]
      ring
  have hfin : ∀ b : Fin N → ℝ, IsFiniteMeasure (∑ a, ENNReal.ofReal (b a) • V a) := by
    intro b
    refine ⟨?_⟩
    rw [Measure.finsetSum_apply]
    refine ENNReal.sum_lt_top.2 fun a _ => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hμf : IsFiniteMeasure μ := hfin c
  have hνf : IsFiniteMeasure ν := hfin fun a => -c a
  have hμν : μ = ν := by
    ext A hA
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ A) (measure_ne_top ν A)).1 ?_
    change μ.real A = ν.real A
    rw [← sub_eq_zero]
    change (∑ a, ENNReal.ofReal (c a) • V a).real A - (∑ a, ENNReal.ofReal (-c a) • V a).real A = 0
    rw [hreal c, hreal fun a => -c a, ← Finset.sum_sub_distrib, ← h A hA]
    exact Finset.sum_congr rfl fun a _ => by rw [← sub_mul, hsub]
  have hint : ∀ b : Fin N → ℝ, ∫ x, F x ∂(∑ a, ENNReal.ofReal (b a) • V a) =
      ∑ a, (ENNReal.ofReal (b a)).toReal * ∫ x, F x ∂(V a) := by
    intro b
    rw [integral_finsetSum_measure fun a _ => (hF a).smul_measure ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun a _ => by rw [integral_smul_measure, smul_eq_mul]
  have h1 : ∫ x, F x ∂μ = ∫ x, F x ∂ν := by rw [hμν]
  change ∫ x, F x ∂(∑ a, ENNReal.ofReal (c a) • V a) =
    ∫ x, F x ∂(∑ a, ENNReal.ofReal (-c a) • V a) at h1
  rw [hint c, hint fun a => -c a, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun a _ => by rw [← sub_mul, hsub]

/-- For a metric with the property (1), relations between the masses are relations between the
derivatives, also if some of the varifolds are `0`. -/
theorem HasIndependentMasses.sum_massDerivative {g : SymTensor n M} (hg : g ∈ Met n M)
    (h : HasIndependentMasses g) {N : ℕ} (V : Fin N → Measure (Plane n M)) (c : Fin N → ℚ)
    (hV : ∀ a, V a = 0 ∨ ∃ m, 1 ≤ m ∧ m ≤ n - 1 ∧ V a ∈ stationaryClass g m)
    (hsum : ∑ a, (c a : ℝ) * (V a).real univ = 0) (k : SymTensor n M) :
    ∑ a, (c a : ℝ) * massDerivative g k (V a) = 0 := by
  classical
  have hfin : ∀ a, IsFiniteMeasure (V a) := by
    intro a
    rcases hV a with h0 | ⟨m, -, -, hm⟩
    · rw [h0]
      infer_instance
    · exact ⟨lt_top_iff_ne_top.2 (isIntegralVarifold_of_mem hm).1⟩
  -- the varifolds that are not zero
  let I := {a : Fin N // V a ≠ 0}
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hred : ∀ f : Measure (Plane n M) → ℝ, f 0 = 0 →
      ∑ a, (c a : ℝ) * f (V a) = ∑ x, (c (e.symm x).1 : ℝ) * f (V (e.symm x).1) := by
    intro f hf
    have h2 : ∑ a ∈ Finset.univ.filter (fun a => V a ≠ 0), (c a : ℝ) * f (V a) =
        ∑ y : I, (c y.1 : ℝ) * f (V y.1) := Finset.sum_subtype _ (by simp) _
    have h3 : ∑ a ∈ Finset.univ.filter (fun a => V a ≠ 0), (c a : ℝ) * f (V a) =
        ∑ a, (c a : ℝ) * f (V a) := Finset.sum_filter_of_ne fun a _ hne h0 =>
      hne (by rw [h0, hf, mul_zero])
    rw [← h3, h2, e.symm.sum_comp fun y : I => (c y.1 : ℝ) * f (V y.1)]
  have h1 := h _ (fun x => V (e.symm x).1) (fun x => c (e.symm x).1)
    (fun x => (hV (e.symm x).1).resolve_left (e.symm x).2)
    (by rw [← hred (fun W => W.real univ) (by simp)]; exact hsum)
  have h2 := sum_mul_integral_eq_zero (fun x => V (e.symm x).1) (fun x => (c (e.symm x).1 : ℝ)) h1
    fun x => (integrable_planeTrace hg (isUnit_planeGram_det hg) k (V (e.symm x).1)).div_const 2
  rw [hred (fun W => massDerivative g k W) (by simp [massDerivative])]
  exact h2

/-- **The metrics without the property (1) form a Borel set,** if `n ≥ 2` and if for
`1 ≤ m ≤ n - 1` the elements of `S_m(g)` are realized by countably many sound local models. -/
theorem measurableSet_not_hasIndependentMasses (hn : 2 ≤ n)
    (hmod : ∀ m, 1 ≤ m → m ≤ n - 1 → HasSoundModels M m) :
    MeasurableSet[borel (SymTensor n M)] {g | g ∈ Met n M ∧ ¬ HasIndependentMasses g} := by
  obtain ⟨A, hAs, hA⟩ := exists_sound_models_all hn hmod
  obtain ⟨κ, hκ⟩ := TopologicalSpace.exists_dense_seq (SymTensor n M)
  have h5 : FirstCountableTopology (SymTensor n M) :=
    @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _
      secondCountable_symTensor
  have h1 : {g | g ∈ Met n M ∧ ¬ HasIndependentMasses g} =
      ⋃ x : Σ N : ℕ, (Fin N → ℕ) × (Fin N → ℚ) × ℕ × ℕ,
        exceptionalSet (allMetrics κ) A x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    ext g
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hg, hbad⟩
      obtain ⟨N, j, c, i, I, h⟩ := exists_mem_exceptionalSet (allMetrics κ)
        (separates_allMetrics hκ) hA (p := g) hg hbad
      exact ⟨⟨N, j, c, i, I⟩, h⟩
    · rintro ⟨⟨N, j, c, i, I⟩, hg, hdom, u, hu, hsum, hne⟩
      have hg' : g ∈ Met n M := hg
      refine ⟨hg', fun hgood => ?_⟩
      choose m hm1 hm2 hs using fun a => hAs (j a)
      choose V hV hval hder using fun a => hs a g hg' (hdom a) (u a) (hu a)
      have h2 := hgood.sum_massDerivative hg' V c
        (fun a => (hV a).imp id fun h => ⟨m a, hm1 a, hm2 a, h⟩)
        (by simp only [hval]; exact hsum) (κ i)
      simp only [hder] at h2
      have h3 : (0 : ℝ) < 1 / ((I : ℝ) + 1) := by positivity
      have h4 : |∑ a, (c a : ℝ) * (A (j a)).deriv g (κ i) (u a)| = 0 := by rw [h2, abs_zero]
      exact absurd hne (not_le.2 (lt_of_eq_of_lt h4 h3))
  rw [h1]
  let : MeasurableSpace (SymTensor n M) := borel _
  have : BorelSpace (SymTensor n M) := ⟨rfl⟩
  refine MeasurableSet.iUnion fun x => ?_
  obtain ⟨C, hC, hCe⟩ := exceptionalSet_closed (allMetrics κ) A x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  rw [hCe]
  exact hC.measurableSet.inter isOpen_Met.measurableSet

end DistinctAreas
