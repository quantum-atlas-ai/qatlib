/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.HspRecovery.CosetProjector.FourierSampling
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Fourier sampling for a reflection of a square

The two-dimensional action of the symmetry group of the square gives a rank-one
average over a reflection subgroup. Changing the representation basis splits a
previously concentrated strong outcome.
-/

open Matrix DihedralGroup
open scoped BigOperators Matrix
open Qatlib.Concepts.HspRecovery.CosetProjector

namespace QatlibTests.CosetProjectorSampling

private def rotation (i : ZMod 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 0; 0, 1], !![0, -1; 1, 0], !![-1, 0; 0, -1], !![0, 1; -1, 0]]
    (show Fin 4 from i)

private def reflection : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

private def squareAction : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℤ
  | .r i => rotation i
  | .sr i => reflection * rotation i

private def squareIntegralRep : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := squareAction
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

private noncomputable def complexMatrix : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℂ :=
  (Int.castRingHom ℂ).mapMatrix

/-- Extension of scalars embeds each integer entry into the complex numbers. -/
@[simp] private theorem complexMatrix_apply (A : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2) :
    complexMatrix A i j = (A i j : ℂ) := rfl

private noncomputable def squareRep : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℂ :=
  complexMatrix.toMonoidHom.comp squareIntegralRep

/-- Every matrix in the integral model of the square action is orthogonal. -/
private theorem squareAction_orthogonal :
    ∀ g : DihedralGroup 4, (squareAction g)ᵀ * squareAction g = 1 := by decide +kernel

/-- Every matrix of the square action is unitary. -/
private theorem squareRep_unitary (g : DihedralGroup 4) :
    squareRep g ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change star (complexMatrix (squareAction g)) * complexMatrix (squareAction g) = 1
  have hstar : star (complexMatrix (squareAction g)) = complexMatrix ((squareAction g)ᵀ) := by
    ext i j
    simp
  rw [hstar, ← map_mul, squareAction_orthogonal, map_one]

private def reflectionSubgroup : Subgroup (DihedralGroup 4) where
  carrier := {g | g = .r 0 ∨ g = .sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> decide
  inv_mem' := by
    rintro _ (rfl | rfl) <;> decide

private def reflectionEquiv : reflectionSubgroup ≃ Bool where
  toFun g := match g.val with
    | .r _ => false
    | .sr _ => true
  invFun b := if b then ⟨.sr 0, Or.inr rfl⟩ else ⟨.r 0, Or.inl rfl⟩
  left_inv := by
    rintro ⟨g, rfl | rfl⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

private instance : Fintype reflectionSubgroup := Fintype.ofEquiv Bool reflectionEquiv.symm

/-- The reflection subgroup has two elements. -/
private theorem card_reflectionSubgroup : Fintype.card reflectionSubgroup = 2 :=
  (Fintype.card_congr reflectionEquiv).trans Fintype.card_bool

/-- The average retains the horizontal coordinate and removes the vertical coordinate. -/
private theorem square_average :
    subgroupAverage squareRep reflectionSubgroup = !![1, 0; 0, 0] := by
  rw [subgroupAverage, card_reflectionSubgroup, ← reflectionEquiv.symm.sum_comp, Fintype.sum_bool]
  have href : squareRep ((reflectionEquiv.symm true : reflectionSubgroup) : DihedralGroup 4) =
      complexMatrix reflection := by
    change complexMatrix (reflection * rotation 0) = complexMatrix reflection
    rw [show rotation 0 = 1 from squareIntegralRep.map_one, mul_one]
  have hid : squareRep ((reflectionEquiv.symm false : reflectionSubgroup) : DihedralGroup 4) =
      1 := squareRep.map_one
  rw [href, hid]
  ext i j
  fin_cases i <;> fin_cases j <;>
  norm_num [reflection, Matrix.one_apply, Matrix.smul_apply]

/-- The test subgroup is proper and the chosen nonidentity representative lies outside it. -/
example : (DihedralGroup.r 1 : DihedralGroup 4) ∉ reflectionSubgroup := by
  change ¬ ((DihedralGroup.r 1 : DihedralGroup 4) = .r 0 ∨
    (DihedralGroup.r 1 : DihedralGroup 4) = .sr 0)
  decide

/-- A nonidentity left translate still gives a state of squared Euclidean norm one. -/
example : ∑ g : DihedralGroup 4, ‖leftCosetState reflectionSubgroup (.r 1) g‖ ^ 2 = 1 :=
  leftCosetState_normalized _ _

open scoped Matrix.Norms.L2Operator in
/-- The nonzero reflection projector has Euclidean operator norm one. -/
example : ‖subgroupAverage squareRep reflectionSubgroup‖ = 1 := by
  rw [norm_subgroupAverage _ squareRep_unitary, ite_eq_right]
  rw [square_average]
  intro h
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  simp at h00

/-- The weak mass of this block is one half, even for a representative outside the subgroup. -/
example : weakWeight (matrixFourierBlock squareRep (leftCosetState reflectionSubgroup (.r 1))) =
    1 / 2 := by
  rw [weakWeight_leftCosetState _ squareRep_unitary, card_reflectionSubgroup,
    DihedralGroup.card, Fintype.card_fin]
  have hrank : (subgroupAverage squareRep reflectionSubgroup).rank = 1 := by
    have h := congrArg Complex.re (trace_subgroupAverage squareRep reflectionSubgroup)
    rw [Complex.natCast_re, square_average] at h
    have hre : (1 : ℝ) = ((subgroupAverage squareRep reflectionSubgroup).rank : ℝ) := by
      rw [square_average]
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h
    exact_mod_cast hre.symm
  rw [hrank]
  norm_num

private noncomputable def tilted : Matrix (Fin 2) (Fin 2) ℂ :=
  !![3 / 5, 4 / 5; -(4 / 5), 3 / 5]

/-- The rational change of representation basis is unitary. -/
private theorem tilted_unitary : tilted ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h3 : (starRingEnd ℂ) 3 = 3 := star_ofNat 3
  have h4 : (starRingEnd ℂ) 4 = 4 := star_ofNat 4
  have h5 : (starRingEnd ℂ) 5 = 5 := star_ofNat 5
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [tilted, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply, h3, h4, h5]

/-- Changing the representation basis leaves the weak mass fixed and gives a positive
strong mass to a formerly zero off-diagonal entry. -/
example :
    let A := matrixFourierBlock squareRep (leftCosetState reflectionSubgroup 1)
    weakWeight (tiltedᴴ * A * tilted) = weakWeight A ∧
      strongWeight (tiltedᴴ * A * tilted) 0 1 = 72 / 625 ∧ strongWeight A 0 1 = 0 := by
  dsimp only
  refine ⟨weakWeight_unitary_coordinates _ _ _ tilted_unitary tilted_unitary, ?_, ?_⟩
  · rw [strongWeight_leftCosetState_coordinates, map_one, square_average,
      card_reflectionSubgroup, DihedralGroup.card, Fintype.card_fin]
    norm_num [tilted, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, star_div₀, star_ofNat,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.div_re, Complex.div_im]
  · rw [matrixFourierBlock_leftCosetState, map_one, one_mul, square_average]
    simp [strongWeight, Matrix.smul_apply]

end QatlibTests.CosetProjectorSampling
