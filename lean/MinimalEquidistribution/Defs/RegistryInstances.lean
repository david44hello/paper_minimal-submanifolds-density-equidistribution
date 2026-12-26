/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module
public import DistinctAreas.Defs.All
@[expose] public section
open scoped Manifold ContDiff
open DistinctAreas
namespace MinimalEquidistribution.RegistryInstances
/- Named versions of standard instances keep the types used by forms, densities
and smooth variations identical when the statements are read in a single file. -/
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
