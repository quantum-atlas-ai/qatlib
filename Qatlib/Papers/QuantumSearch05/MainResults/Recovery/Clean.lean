/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Prepare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Binary state preparation and exact ancilla cleanup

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

/-- All eight entries of the preparation column, with zero leakage into labels 6 and 7. -/
theorem prepare_padded : preparation *ᵥ Ket Bits.empty = padded := by
  have h₂ : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have h₃ : (Real.sqrt 3:ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
  have he : Real.sqrt 6 = Real.sqrt 2*Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  funext ⟨⟨a,b⟩,c⟩
  change ApplyGate preparation (Ket Bits.empty) ((a,b),c) = _
  rw [applyGate_eq_mulVec_ket,prepare_column]
  cases a <;> cases b <;> cases c <;>
    norm_num [gradient,padded,decode,high,flat,splitter,Matrix.one_apply,clock,he] <;>
      field_simp

/-- A single inverse preparation returns the padded ancilla to all zeros. -/
theorem unprepare : preparationᴴ *ᵥ padded = Ket Bits.empty := by
  have h : preparationᴴ*preparation = 1 := preparation_unitary.1
  rw [← prepare_padded,Matrix.mulVec_mulVec,h,one_mulVec]

variable {I : Type}

/-- The data register and a blank binary ancilla. -/
def blank (v : QState I) : QState (I × Triple) :=
  fun p => v p.1*Ket Bits.empty p.2

/-- The encoded data and clock product. -/
def active (v : QState I) : QState (I × Triple) := fun p => v p.1*padded p.2

/-- A tensor factor acting only on the last three bits. -/
def onBits [DecidableEq I] (V : Matrix Triple Triple ℂ) :
    Matrix (I × Triple) (I × Triple) ℂ := (1 : Matrix I I ℂ) ⊗ₖ V

/-- Apply a three-bit gate to the clock factor of a product input. -/
theorem bits_action [Fintype I] [DecidableEq I] (V : Matrix Triple Triple ℂ)
    (v : QState I) (w : QState Triple) (i : I) (j : Triple) :
    (onBits V *ᵥ (fun p => v p.1*w p.2)) (i,j) = v i*(V *ᵥ w) j := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [onBits,mulVec,dotProduct,kroneckerMap_apply,Matrix.one_apply,ite_mul,one_mul,
    zero_mul,mul_sum,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  exact sum_congr rfl fun _ _ => by ring

/-- A data-independent unitary prepares the physical clock. -/
theorem load [Fintype I] [DecidableEq I] (v : QState I) :
    onBits preparation *ᵥ blank v = active v := by
  funext ⟨i,j⟩
  unfold blank active
  rw [bits_action,prepare_padded]

/-- Disentangling the same clock needs no measurement of either register. -/
theorem clear [Fintype I] [DecidableEq I] (v : QState I) :
    onBits preparationᴴ *ᵥ active v = blank v := by
  funext ⟨i,j⟩
  unfold blank active
  rw [bits_action,unprepare]

end Bits

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
