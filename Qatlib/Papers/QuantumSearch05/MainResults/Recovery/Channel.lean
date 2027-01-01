/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Networks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Forward, adjoint and output tests for the single-check-wire example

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

/-- Full forward path of Figure 4 from the input to the decoded register. -/
def forward (m : Reg n) (C : Matrix (Packet n) (Packet n) ℂ) :=
  (checks n).prod * C * (checks n).prod * (writes m).prod

/-- The reverse traversal uses the actual channel adjoint. -/
def backward (m : Reg n) (C : Matrix (Packet n) (Packet n) ℂ) :=
  (writes m).prodᴴ * (checks n).prodᴴ * Cᴴ * (checks n).prodᴴ

/-- The reverse sequence is exactly the adjoint of the first traversal. -/
theorem backward_eq (m : Reg n) (C : Matrix (Packet n) (Packet n) ℂ) :
    backward m C = (forward m C)ᴴ := by
  simp only [forward,backward,conjTranspose_mul,Matrix.mul_assoc]

/-- The two generators and the modulator compose with any reversible channel. -/
theorem forward_unitary (m : Reg n) {C : Matrix (Packet n) (Packet n) ℂ}
    (hc : C ∈ unitaryGroup (Packet n) ℂ) :
    forward m C ∈ unitaryGroup (Packet n) ℂ := by
  rw [forward,checks_matrix,writes_matrix]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ (wire_unitary _) hc) (wire_unitary _))
    (wire_unitary _)

/-- The unmeasured receiver state depends only on the encoded column of C. -/
theorem channel_column (m : Reg n) (C : Matrix (Packet n) (Packet n) ℂ) :
    forward m C *ᵥ Ket (start n) = wire (generator n) *ᵥ (C *ᵥ Ket (code m)) := by
  rw [forward,checks_matrix,writes_matrix,← Matrix.mulVec_mulVec,wire_ket,
    ← Matrix.mulVec_mulVec,wire_ket,input,Matrix.mulVec_mulVec]

/-- The output phase is conditioned on an even syndrome, including the check wire. -/
def clean (n : ℕ) : Finset (Packet n) := univ.filter fun p => p.2=false

/-- The output register records a data error regardless of the syndrome wire. -/
def wrong (m : Reg n) : Finset (Packet n) := univ.filter fun p => p.1 ≠ m

/-- The physical check distinguishes the transmitted codeword from a single
flipped data bit or a flip of the ancillary bit. -/
theorem detect (m : Reg n) :
    generator n (code m) ∈ clean n ∧
    generator n (m,!(parity m)) ∉ clean n ∧
    ∀ i : Fin n, generator n (flip m i,parity m) ∉ clean n := by
  constructor
  · simp [clean,decode]
  constructor
  · simp [clean,generator]
  intro i
  simp [clean,generator,parity_flip]

/-- Only one check bit is present in the channel Hilbert space. -/
theorem packet_size (n : ℕ) : Fintype.card (Packet n) = 2^(n+1) := by
  rw [Fintype.card_prod,card_reg,Fintype.card_bool,pow_succ]

end Parity

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
