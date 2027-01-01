/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QuantumSearch05.MainResults.Recovery.Root
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlled addition and phase kickback in Figure 2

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
variable {I : Type} [DecidableEq I]

/-- Addition modulo six on a marked input, with its actual inverse permutation. -/
def increment (S : Finset I) : Equiv.Perm (I × Fin 6) where
  toFun p := (p.1, if p.1 ∈ S then p.2+1 else p.2)
  invFun p := (p.1, if p.1 ∈ S then p.2-1 else p.2)
  left_inv := by
    rintro ⟨x,b⟩
    by_cases h : x ∈ S <;> simp [h]
  right_inv := by
    rintro ⟨x,b⟩
    by_cases h : x ∈ S <;> simp [h]

/-- A data state tensored with the reusable negative Fourier mode. -/
def loaded (v : QState I) : QState (I × Fin 6) := fun p => v p.1*clock p.2

/-- The addition oracle of Figure 2. -/
def sixOracle (S : Finset I) := wire (increment S)

/-- The oracle is unitary even for a non-Fourier ancilla. -/
theorem six_unitary [Fintype I] (S : Finset I) :
    sixOracle S ∈ Matrix.unitaryGroup (I × Fin 6) ℂ := wire_unitary _

/-- The response label is advanced exactly for marked data. -/
theorem six_basis [Fintype I] (S : Finset I) (x : I) (b : Fin 6) :
    sixOracle S *ᵥ Ket (x,b) = Ket (x,if x ∈ S then b+1 else b) :=
  wire_ket (increment S) _

/-- A single addition has precisely the marked-state phase action,
with all six amplitudes factorizing back to the original ancilla. -/
theorem kick [Fintype I] (S : Finset I) (v : QState I) :
    sixOracle S *ᵥ loaded v = loaded (sourcePhaseShift (Projector S) *ᵥ v) := by
  funext ⟨x,b⟩
  rw [sixOracle,wire_apply]
  change v x*clock (if x ∈ S then b-1 else b) =
    (sourcePhaseShift (Projector S) *ᵥ v) x*clock b
  rw [phase_on]
  by_cases h : x ∈ S
  · rw [ite_eq_left h,ite_eq_left h,clock_back]
    ring
  rw [ite_eq_right h,ite_eq_right h]

omit [DecidableEq I] in
/-- Total probability at each data index is unchanged by adjoining the clock. -/
theorem loaded_mass (v : QState I) (x : I) :
    ∑ b, BornProb (loaded v) (x,b) = BornProb v x := by
  simp only [BornProb,loaded,norm_mul,mul_pow,← mul_sum,clock_unit,mul_one]

end Qatlib.Papers.QuantumSearch05.MainResults.Recovery
