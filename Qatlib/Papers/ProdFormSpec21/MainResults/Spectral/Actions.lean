/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SupportVector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Operator actions and source rank-one matrices
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped InnerProductSpace
variable {u v w z : EuclideanSpace ℂ ι} {a b c : ℂ}
variable {e f : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {i j : ι} {J K : Finset ι}


/-- Operator on the actual Euclidean state space, with the
same order of multiplication and induced norm as the matrix. -/
abbrev act := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)

/-- The matrix and Hilbert-space operator norms agree. -/
theorem act_norm (A : Matrix ι ι ℂ) : ‖act A‖ = ‖A‖ := (cstar_norm_def _).symm

/-- Evaluation on function-valued states agrees with the
gate action of the library. -/
theorem act_gate (A : Matrix ι ι ℂ) (v : QState ι) :
    act A (toEuclidean_fromVec v) = toEuclidean_fromVec (ApplyGate A v) :=
  toEuclideanCLM_applyGate _ _

/-- Products act with the rightmost operator first. -/
theorem act_mul (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A*B) v = act A (act B v) := by rw [map_mul];rfl

/-- A matrix difference acts by the difference of the
operators on every vector. -/
theorem act_sub (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A-B) v = act A v - act B v := by rw [map_sub];rfl

/-- Identity evolution fixes all states. -/
theorem act_one (v : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) v = v := by rw [map_one];rfl

/-- The operator norm dominates the norm on each vector. -/
theorem act_le (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖act A v‖ ≤ ‖A‖*‖v‖ := by rw [← act_norm]; exact (act A).le_opNorm _

/-- Every measured action of an actual unitary preserves norm. -/
theorem act_unitary (hu : U ∈ unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖act U v‖ = ‖v‖ := norm_toEuclideanCLM_of_mem_unitaryGroup hu _

/-- A source rank-one matrix acts by its Hilbert-space overlap. -/
theorem act_rank (v w : EuclideanSpace ℂ ι) :
    act (rankOne v.ofLp) w = ⟪v,w⟫_ℂ • v := by
  apply WithLp.ofLp_injective 2
  change vecMulVec v.ofLp (star v.ofLp) *ᵥ w.ofLp = ⟪v,w⟫_ℂ • v.ofLp
  rw [vecMulVec_mulVec,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm w.ofLp]
  funext i
  exact mul_comm (v.ofLp i) (star v.ofLp ⬝ᵥ w.ofLp)

omit [Fintype ι] [DecidableEq ι] in
/-- Rank-one matrices on arbitrary vectors are Hermitian. -/
theorem rank_hermitian (v : EuclideanSpace ℂ ι) : (rankOne v.ofLp).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [rankOne,mul_comm]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
