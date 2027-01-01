/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Encoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A factored preparation on three binary wires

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

/-- High and middle wires are prepared with one splitter and one zero-controlled splitter. -/
def upper : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  middle * (high ⊗ₖ (1 : Matrix Bool Bool ℂ))

/-- The joint action on the two higher bits is unitary. -/
theorem upper_unitary : upper ∈ unitaryGroup (Bool × Bool) ℂ :=
  Submonoid.mul_mem _ middle_unitary (parallel high_unitary (Submonoid.one_mem _))

/-- Exact first column of the two-wire preparation before applying the low-bit gate. -/
theorem upper_zero (x y : Bool) :
    upper (x,y) (false,false) =
      (if x then (1 : Matrix Bool Bool ℂ) else flat) y false * high x false := by
  rw [upper,Matrix.mul_apply,Fintype.sum_prod_type]
  simp [middle,Matrix.one_apply,ite_mul,kroneckerMap_apply,mul_ite]

/-- One phase gate, with phase exponent equal to the bit's place value. -/
def digit (k : ℕ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun b => if b then (star piThird)^k else 1)

/-- Each place-value phase has modulus one on both computational basis states. -/
theorem digit_unitary (k : ℕ) : digit k ∈ unitaryGroup Bool ℂ := by
  have hp : ‖piThird‖=1 := by
    have h : ‖piThird‖^2=1 := LCUFixedPoint.omega_norm_sq
    nlinarith [norm_nonneg piThird]
  apply diagonal_mem_unitaryGroup
  intro b
  cases b <;> simp [norm_pow,hp]

/-- Six local gates in total. The final three phase gates give the
negative binary phase gradient in descending order. -/
def preparation : Matrix Triple Triple ℂ :=
  ((digit 4 ⊗ₖ digit 2) ⊗ₖ digit 1) * (upper ⊗ₖ flat)

/-- All six gates compose to a unitary, including on the two unused basis inputs. -/
theorem preparation_unitary : preparation ∈ unitaryGroup Triple ℂ :=
  Submonoid.mul_mem _
    (parallel (parallel (digit_unitary 4) (digit_unitary 2)) (digit_unitary 1))
    (parallel upper_unitary flat_unitary)

/-- Place-value phase on a three-bit label. -/
def gradient (p : Triple) :=
  ((if p.1.1 then (star piThird)^4 else 1)*(if p.1.2 then (star piThird)^2 else 1))*
    (if p.2 then star piThird else 1)

/-- The last gates multiply by the correct diagonal phase on every label. -/
theorem phases :
    ((digit 4 ⊗ₖ digit 2) ⊗ₖ digit 1) = Matrix.diagonal gradient := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩ : 1
  simp only [kroneckerMap_apply,digit,Matrix.diagonal_apply,gradient,pow_one,
    Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Column formula after all three phase gates. -/
theorem prepare_column (a b c : Bool) :
    preparation ((a,b),c) Bits.empty =
      gradient ((a,b),c)*(((if a then (1 : Matrix Bool Bool ℂ) else flat) b false*
        high a false)*flat c false) := by
  rw [preparation,phases,diagonal_mul,kroneckerMap_apply]
  unfold Bits.empty
  rw [upper_zero]

end Bits

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
