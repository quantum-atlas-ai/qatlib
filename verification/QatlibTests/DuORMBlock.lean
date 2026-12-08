module

public import Qatlib.Papers.DuNonlinORM26.MainResults.BlockBorn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A physical one-qubit instance of the signed ORM estimator -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.DuORMBlock

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.DuNonlinORM26.MainResults
open Matrix
open scoped BigOperators Matrix ComplexOrder

/-- The two one-dimensional eigenspaces contain masses three quarters and one quarter. -/
noncomputable def mixture : BlockOp 1 1 :=
  fromBlocks (fun _ _ => 3/4) 0 0 (fun _ _ => 1/4)

/-- The input is a physical density operator in the ordinary indexed register. -/
theorem mixture_density : IsDensityOperator (register mixture) := by
  have h : register mixture = Matrix.diagonal (fun i : Fin 2 => if i=0 then (3/4 : ℂ) else 1/4) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff]
  · change (∑ i : Fin 2, if i=0 then (3/4 : ℂ) else 1/4) = 1
    rw [Fin.sum_univ_two]
    norm_num

/-- The two eigenblock positive diagonal entries in the physical basis are the Born probabilities. -/
theorem mixture_physical_prob (s : Unit) :
    let U : Unit → Operator 1 := fun _ => 1
    let hU : ∀ t, U t ∈ Matrix.unitaryGroup (Fin 1) ℂ := fun _ => one_mem _
    let P := blockBornLaw U U hU hU mixture mixture_density
    (P s).prob (finSumFinEquiv (Sum.inl 0)) = 3/4 ∧
    (P s).prob (finSumFinEquiv (Sum.inr 0)) = 1/4 := by
  dsimp only
  rw [block_born_positive, block_born_negative, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  change ((3/4 : ℂ)).re = 3/4 ∧ ((1/4 : ℂ)).re = 1/4
  norm_num [Complex.div_re, Complex.div_im]

/-- At dimension one, each rotated design block is the identity without affecting the score.
With two fresh physical shots, the unconditional signed statistic is `(3/4)²−(1/4)²=1/2`. -/
theorem mixture_measured_value (μ : FinDist Unit) :
    let U : Unit → Operator 1 := fun _ => 1
    let hU : ∀ t, U t ∈ Matrix.unitaryGroup (Fin 1) ℂ := fun _ => one_mem _
    let P := blockBornLaw U U hU hU mixture mixture_density
    (sharedSettingPair μ P P).expect
      (fun z => blockScore (finSumFinEquiv.symm z.2.1) (finSumFinEquiv.symm z.2.2)) = 1/2 := by
  dsimp only
  rw [block_pair_expect]
  have h : collisionAt mixture.toBlocks₁₁ (1 : Operator 1) -
      collisionAt mixture.toBlocks₂₂ (1 : Operator 1) = (1/2 : ℝ) := by
    simp only [collisionAt, blockMass, Fin.sum_univ_one, Matrix.one_mul,
      Matrix.conjTranspose_one, ite_true, Nat.cast_one, mul_one]
    change ((3/4 : ℂ)).re * ((3/4 : ℂ)).re - ((1/4 : ℂ)).re * ((1/4 : ℂ)).re = 1/2
    norm_num [Complex.div_re, Complex.div_im]
  change μ.expect (fun _ => collisionAt mixture.toBlocks₁₁ (1 : Operator 1) -
    collisionAt mixture.toBlocks₂₂ (1 : Operator 1)) = _
  rw [h]
  simp only [FinDist.expect, ← Finset.sum_mul, μ.sum_one, one_mul]

end QatlibTests.DuORMBlock
