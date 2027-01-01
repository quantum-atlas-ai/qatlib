/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Channel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The three traversals and two conditional phases of Figure 4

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
namespace Parity
variable {n : ℕ}

/-- The input phase addresses precisely the all-zero packet. -/
def source (n : ℕ) := sourcePhaseShift (Projector ({start n} : Finset (Packet n)))

/-- The output register phases just the even-syndrome sector. -/
def receiver (n : ℕ) := sourcePhaseShift (Projector (clean n))

/-- The sender addresses only the initialized packet. -/
theorem source_test (v : QState (Packet n)) (p : Packet n) :
    (source n *ᵥ v) p = if p=start n then piThird*v p else v p := by
  simp only [source,phase_on,Finset.mem_singleton]

/-- The receiver phase is enabled exactly when the decoded check bit is zero. -/
theorem receiver_test (v : QState (Packet n)) (p : Packet n) :
    (receiver n *ᵥ v) p = if p.2=false then piThird*v p else v p := by
  simp [receiver,phase_on,clean]

private theorem start_projector (n : ℕ) :
    Projector ({start n} : Finset (Packet n)) = outerProduct (Ket (start n)) := by
  ext i j : 1
  simp only [Projector,diagonal_apply,Finset.mem_singleton,outerProduct_apply,Ket]
  split_ifs <;> simp_all

/-- From right to left, transmit, test parity, reverse the identical
hardware, phase the initialization and transmit once more. -/
def protocol (m : Reg n) (C : Matrix (Packet n) (Packet n) ℂ) :=
  forward m C * source n * backward m C * receiver n * forward m C

/-- The matrix of the concrete sequence is the fixed-point step. -/
theorem protocol_eq (m : Reg n) (C : Matrix (Packet n) (Packet n) ℂ) :
    protocol m C = fixedPointStep (forward m C) (Projector (clean n)) (start n) := by
  rw [protocol,source,receiver,backward_eq,start_projector,fixedPointStep_eq]

/-- Unitarity on the same packet, with no extra input register. -/
theorem protocol_unitary (m : Reg n) {C : Matrix (Packet n) (Packet n) ℂ}
    (hc : C ∈ unitaryGroup (Packet n) ℂ) :
    protocol m C ∈ unitaryGroup (Packet n) ℂ := by
  rw [protocol_eq]
  exact iterate_unitary _ _ (start n) (forward_unitary m hc)
    (projector_isOrthogonalProjector (clean n)) 1

/-- Channel matrices occupy only the data-oracle slots. The other operations
are fixed blocks, including the lists of writes and parity checks. -/
def blocks (m : Reg n) : List (PreparedStep (Packet n)) :=
  let g := (checks n).prod
  let w := (writes m).prod
  [.gate g,.dataForward,.gate g,.gate w,.gate (source n),.gate wᴴ,.gate gᴴ,
    .dataBackward,.gate gᴴ,.gate (receiver n),.gate g,.dataForward,.gate g,.gate w]

/-- Execution of the ordered word includes exactly two forward uses
and one adjoint use of the same channel. -/
theorem blocks_execute (m : Reg n) (C : Matrix (Packet n) (Packet n) ℂ) :
    evaluatePrepared C 1 (blocks m) = protocol m C := by
  simp only [blocks,evaluatePrepared,preparedInstruction,mul_one,protocol,forward,
    backward,Matrix.mul_assoc]

/-- Three channel traversals and eleven fixed blocks in the physical sequence. -/
theorem blocks_counts (m : Reg n) :
    preparedDataQueries (blocks m) = 3 ∧ preparedInputQueries (blocks m) = 0 ∧
      preparedFixedGates (blocks m) = 11 := by
  exact ⟨rfl,rfl,rfl⟩

/-- The forward and backward traversals each use two parity lists and
one modulation list. Identity slots are included in this budget. -/
theorem fixed_slots (m : Reg n) :
    3*(2*(checks n).length+(writes m).length)+2 = 9*n+2 := by
  rw [(lengths m).1,(lengths m).2]
  omega

end Parity

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
