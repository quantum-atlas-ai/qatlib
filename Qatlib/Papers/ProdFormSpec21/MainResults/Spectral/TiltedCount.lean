/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.TiltedRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The same small-gap obstruction in sample and gate units
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- The physical circuit for the tilted family after removing
the final zero-duration pulse. -/
def tiltedProgram (x t : ℝ) (M : ℕ) := activeProgram pauliZ (tiltedSpin x) t M

/-- Unitarity, exact active pulse count and output on every input
for the same matrices used in the error formula. -/
theorem tilted_program (x t : ℝ) (hm : 0 < M) :
    IsUnitaryCircuit (tiltedProgram x t M) ∧
    GateCount (tiltedProgram x t M) = 2*M-1 ∧ QueryCount (tiltedProgram x t M) = 0 ∧
    ∀ ψ, Run 1 (tiltedProgram x t M) ψ =
      ApplyGate (splitSweep pauliZ (tiltedSpin x) t M) ψ :=
  active_program (show pauliZ.IsHermitian from pauliZ_conjTranspose) (tilted_hermitian x) t hm

/-- On every tail one common grid size disproves an inverse-square
upper bound in either sampling or active-gate units. -/
theorem tilted_exceeds_square (hx : 0 < x) (hx' : x ≤ 1)
    (ht : 0 < t) (h' : t ≤ x/256) (i : Fin 2)
    (C : ℝ) (hc : 0 ≤ C) (L : ℕ) :
    ∃ M ≥ L, 2 ≤ M ∧ M ≤ GateCount (tiltedProgram x t M) ∧
      C/(M:ℝ)^2 < tiltedError x t M i ∧
      C/(GateCount (tiltedProgram x t M):ℝ)^2 < tiltedError x t M i := by
  obtain ⟨k,hk⟩ := exists_nat_gt (16*C/(x*t^2))
  let M := k+L+2
  have hm : 2 ≤ M := by unfold M;omega
  have hM : 0 < (M:ℝ) := by positivity
  have hmk : (k:ℝ) ≤ M := by exact_mod_cast (show k ≤ M by unfold M;omega)
  have hn := (tilted_program x t (by omega : 0 < M)).2.1
  have hmc : M ≤ GateCount (tiltedProgram x t M) := by omega
  have hh : C/(M:ℝ)^2 < tiltedError x t M i := by
    refine lt_of_lt_of_le ?_ (tilted_rate hx hx' ht h' hm i).1
    have hq := (div_lt_iff₀ (by positivity : 0 < x*t^2)).mp (hk.trans_le hmk)
    field_simp
    linarith only [hq]
  exact ⟨M,by unfold M;omega,hm,hmc,hh,lt_of_le_of_lt (div_le_div_of_nonneg_left hc
    (by positivity) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmc) 2)) hh⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
