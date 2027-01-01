/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.KickInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# One-bit and two-bit operations for preparing the six clock levels

The reference is [Grover2005], [arXiv:quant-ph/0503205v1](https://arxiv.org/abs/quant-ph/0503205v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QuantumSearch05.MainResults.Recovery

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open scoped Kronecker
namespace Bits

/-- A tensor product of two unitary gates on independent wires. -/
theorem parallel {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {U : Matrix A A ℂ} {V : Matrix B B ℂ}
    (hu : U ∈ unitaryGroup A ℂ) (hv : V ∈ unitaryGroup B ℂ) :
    U ⊗ₖ V ∈ unitaryGroup (A × B) ℂ := by
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose,conjTranspose_kronecker,← mul_kronecker_mul,
    show Uᴴ*U=1 from hu.1,show Vᴴ*V=1 from hv.1,one_kronecker_one]

/-- Real two-level splitter with prescribed first column. -/
def splitter (a b : ℝ) : Matrix Bool Bool ℂ :=
  .of fun x y => if x=y then (if x then -(a:ℂ) else a) else b

/-- Orthogonality and normalization of the splitter. -/
theorem splitter_unitary {a b : ℝ} (h : a^2+b^2 = 1) :
    splitter a b ∈ unitaryGroup Bool ℂ := by
  have he : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast h
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose]
  ext x y : 1
  cases x <;> cases y <;>
    simp [Matrix.mul_apply,splitter] <;>
      first | ring1 | linear_combination he

/-- High bit gets probabilities two thirds and one third. -/
def high : Matrix Bool Bool ℂ :=
  splitter (Real.sqrt 2/Real.sqrt 3) (1/Real.sqrt 3)

/-- The balanced splitter on the two lower bits. -/
def flat : Matrix Bool Bool ℂ := splitter (1/Real.sqrt 2) (1/Real.sqrt 2)

/-- The biased splitter is a one-qubit unitary. -/
theorem high_unitary : high ∈ unitaryGroup Bool ℂ := by
  apply splitter_unitary
  rw [div_pow,div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  norm_num

/-- The balanced splitter is a one-qubit unitary. -/
theorem flat_unitary : flat ∈ unitaryGroup Bool ℂ := by
  apply splitter_unitary
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

/-- Apply the balanced splitter on the middle bit exactly when the high bit is zero. -/
def middle : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  .of fun x y => if x.1=y.1 then
    (if x.1 then (1 : Matrix Bool Bool ℂ) else flat) x.2 y.2 else 0

/-- The conditional splitter acts on both control branches. -/
theorem middle_unitary : middle ∈ unitaryGroup (Bool × Bool) ℂ := by
  have hf : flatᴴ*flat = 1 := flat_unitary.1
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose]
  ext ⟨a,b⟩ ⟨c,d⟩ : 1
  have he := congrArg (fun M : Matrix Bool Bool ℂ => M b d) hf
  simp only [Matrix.mul_apply,conjTranspose_apply] at he
  cases a <;> cases c <;>
    simp [Matrix.mul_apply,conjTranspose_apply,middle,Fintype.sum_prod_type,Matrix.one_apply]
  · simpa [Matrix.one_apply] using he
  · cases b <;> cases d <;> simp

end Bits

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
