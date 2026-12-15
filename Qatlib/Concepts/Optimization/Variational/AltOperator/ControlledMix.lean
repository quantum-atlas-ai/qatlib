/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.BranchUnitary.Defs

/-!
# Predicate-controlled feasible mixers

A Boolean predicate on a control register selects the target generator or zero.
Its exponential applies the active rotation or the identity on each control slice.
A target constraint can depend on the control value, provided the active generator
has no transitions across that constraint. This gives the finite matrix semantics of
[HadfieldEtAl2019], §4.2, Eqs. (19)–(20). The involutive flag describes the
basis permutation used to compute and uncompute the predicate in Eq. (22).
Gate synthesis and connectivity within the feasible sector require separate arguments.
[Fixed preprint](https://arxiv.org/abs/1709.03489v2).
-/

@[expose] public section

namespace Qatlib.Concepts.AltOperator

open Matrix
open scoped Matrix.Norms.Operator

variable {C I : Type*}

/-- Reversible evaluation of a predicate into a Boolean flag. -/
def toggleFlag (p : C → Bool) (z : C × Bool) : C × Bool :=
  (z.1, z.2 ^^ p z.1)

/-- Applying the same flag evaluation again restores either initial flag value. -/
theorem toggle_flag_involutive (p : C → Bool) : Function.Involutive (toggleFlag p) := by
  rintro ⟨c, b⟩
  cases b <;> cases hp : p c <;> simp [toggleFlag, hp]

/-- The predicate-controlled generator in target-by-control coordinates. -/
noncomputable def predicateGenerator [DecidableEq C] (p : C → Bool) (G : Matrix I I ℂ) :
    Matrix (I × C) (I × C) ℂ :=
  Matrix.blockDiagonal (fun c => if p c then G else 0)

/-- The corresponding matrix exponential applies the active rotation on true control slices
and the identity on false ones. -/
theorem exp_predicate_generator [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    (p : C → Bool) (G : Matrix I I ℂ) :
    NormedSpace.exp (predicateGenerator p G) =
      Matrix.blockDiagonal (fun c => if p c then NormedSpace.exp G else 1) := by
  let M : C → Matrix I I ℂ := fun c => if p c then G else 0
  unfold predicateGenerator
  refine (Matrix.exp_blockDiagonal M).trans ?_
  congr 1
  funext c
  refine (Pi.coe_exp M c).trans ?_
  cases hp : p c
  · simp [M, hp]
  · simp [M, hp]
    rfl

/-- The predicate-controlled rotation is unitary when the active generator is
skew-Hermitian, as for the generator `-i β H` of a Hermitian mixer. -/
theorem exp_predicate_generator_unitary [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    (p : C → Bool) (G : Matrix I I ℂ) (hG : Gᴴ = -G) :
    NormedSpace.exp (predicateGenerator p G) ∈ Matrix.unitaryGroup (I × C) ℂ := by
  have hu : NormedSpace.exp G ∈ Matrix.unitaryGroup I ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (NormedSpace.exp G)ᴴ * NormedSpace.exp G = 1
    rw [← Matrix.exp_conjTranspose, hG,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl G).neg_left]
    simp
  rw [exp_predicate_generator]
  apply Qatlib.Foundations.MatrixGeometry.BranchUnitary.controlled_unitary
  intro c
  cases p c <;> simp [hu]

/-- Both off-sector blocks stay zero under exponentiation when they vanish in the generator. -/
private theorem exp_entry_zero_of_sector_ne [Fintype I] [DecidableEq I]
    (f : I → Bool) (G : Matrix I I ℂ)
    (hG : ∀ i j, f i ≠ f j → G i j = 0) (i j : I) (hij : f i ≠ f j) :
    NormedSpace.exp G i j = 0 := by
  let label : I → ℤ := fun v => if f v then 1 else 0
  have hne : label i ≠ label j := by
    cases hi : f i <;> cases hj : f j <;> simp [label, hi, hj] at hij ⊢
  have hplus : G.BlockTriangular label := by
    intro i j hj
    apply hG
    intro he
    simp [label, he] at hj
  have hminus : G.BlockTriangular (fun i => -label i) := by
    intro i j hj
    apply hG
    intro he
    simp [label, he] at hj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hminus.exp (neg_lt_neg hlt)
  · exact hplus.exp hgt

/-- When the active generator respects the target constraint in every active slice, the
predicate-controlled rotation has zero transition entries across the slice constraint. -/
theorem predicate_rotation_preserves_feasible
    [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    (p : C → Bool) (feasible : C → I → Bool) (G : Matrix I I ℂ)
    (hG : ∀ c, p c = true → ∀ i j, feasible c i ≠ feasible c j → G i j = 0)
    (c : C) (i j : I) (hne : feasible c i ≠ feasible c j) :
    NormedSpace.exp (predicateGenerator p G) (i, c) (j, c) = 0 := by
  rw [exp_predicate_generator, Matrix.blockDiagonal_apply_eq]
  cases hp : p c
  · have hij : i ≠ j := fun he => hne (congrArg (feasible c) he)
    simp [hij]
  · simpa [hp] using exp_entry_zero_of_sector_ne (feasible c) G (hG c hp) i j hne

end Qatlib.Concepts.AltOperator
