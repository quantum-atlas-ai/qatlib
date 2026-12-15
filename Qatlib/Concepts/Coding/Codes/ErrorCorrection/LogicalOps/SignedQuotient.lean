/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Coding.Codes.ErrorCorrection.LogicalOps.QuotientWeight
public import Qatlib.Concepts.Coding.Codes.ErrorCorrection.ErrorClasses.Stabilizer
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Logical classes for general stabilizer generators

The binary symplectic syndrome is linear in the error label. Pairwise symplectic
orthogonality puts the generator span inside its kernel. The kernel modulo that
span has the public stabilizer distance. Signs and consistency of the joint
eigenspace belong to the signed codespace model, outside this binary construction.
-/

namespace Qatlib.Concepts.ErrorCorrection.LogicalOps

open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.ErrorCorrection.ErrorClasses
open Qatlib.Concepts.PauliClifford.ExactRank (booleanDot)
open Qatlib.Concepts.PauliClifford.PauliAlgebra

variable {n k : ℕ}

/-- The linear syndrome map measuring the pairing with each generator's binary label. -/
def generatorSyndromeLinear (gs : Fin k → PauliElem n) :
    PauliLabel (Fin n) →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun := genSyn gs
  map_add' x y := by
    funext i
    simp only [genSyn, symplecticForm, Prod.fst_add, Prod.snd_add, booleanDot,
      Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    have binary : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases binary a with rfl | rfl
    · funext i
      simp [genSyn, symplecticForm, booleanDot]
    · simp

/-- The labels orthogonal to all generators in the binary symplectic form. -/
def generatorKernel (gs : Fin k → PauliElem n) : Submodule (ZMod 2) (PauliLabel (Fin n)) :=
  LinearMap.ker (generatorSyndromeLinear gs)

/-- Kernel membership is equivalent to the vanishing of the public generator syndrome. -/
theorem mem_generator_kernel (gs : Fin k → PauliElem n) (x : PauliLabel (Fin n)) :
    x ∈ generatorKernel gs ↔ genSyn gs x = 0 :=
  Iff.rfl

/-- For pairwise symplectically orthogonal generators, the entire generator span has zero
syndrome. -/
theorem symp_span_le_generator_kernel (gs : Fin k → PauliElem n)
    (h : ∀ i, genSyn gs (symplecticX (gs i).word, symplecticZ (gs i).word) = 0) :
    sympSpan gs ≤ generatorKernel gs := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact (mem_generator_kernel gs _).mpr (h i)

/-- The logical Pauli space of a pairwise orthogonal family of stabilizer generators. -/
abbrev GeneratorLogicalSpace (gs : Fin k → PauliElem n) :=
  LogicalSpace (generatorKernel gs) (sympSpan gs)

/-- The minimum weight of a nonzero logical class recovers the public symplectic distance. -/
theorem logical_distance_eq_stab_dist (gs : Fin k → PauliElem n) :
    logicalDistance (generatorKernel gs) (sympSpan gs) = stabDist gs := by
  rw [logical_distance_eq_sInf]
  rfl

end Qatlib.Concepts.ErrorCorrection.LogicalOps
