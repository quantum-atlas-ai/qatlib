/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.AngleError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reversible implementation of a signed diagonal cost phase

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

/-- Computational input required from the angle evaluation algorithm.
Only the *classical* answers and the size of a NAND circuit are constrained. -/
def Names (p : Network n m b) (f : Reg n → ℝ) (t : ℝ) :=
  ∀ x, Accurate (p.bits x) (angle t (f x))

/-- In particular the direct binary rounding convention gives such a name. -/
theorem names_of_quantize (p : Network n m b) (f : Reg n → ℝ) (t : ℝ)
    (h : ∀ x, p.bits x = quantize b (angle t (f x))) : Names p f t := by
  intro x
  rw [h]
  exact rounded _ _

/-- Actual action on the data when using the finite gate alphabet. -/
def block (p : Network n m b) (z : Fin b → ℤ) :=
  diagonal (fun x => output z (p.bits x))

/-- The induced data block is unitary, without rounding assumptions. -/
theorem block_unitary (p : Network n m b) (z : Fin b → ℤ) :
    block p z ∈ unitaryGroup (Reg n) ℂ :=
  diagonal_mem_unitaryGroup _ fun _ => turn_norm _

/-- Every output column is restored, giving an equality of the full
rectangular maps on the clean subspace. -/
theorem block_clean (p : Network n m b) (z : Fin b → ℤ) :
    Clean (gadget p z) (block p z) := by
  unfold Clean
  ext v x
  have he := congrFun (restored p z x) v
  rw [Pi.smul_apply,smul_eq_mul,mul_comm] at he
  rw [block,Matrix.mul_diagonal]
  exact he

/-- The implemented block is close in the induced operator norm to the exact
phase for a real diagonal cost, without minimizing over a global phase. -/
theorem block_error {f : Reg n → ℝ} {p : Network n m b} {z : Fin b → ℤ}
    (hb : 0 < b) (hz : Table z) (h : Names p f t) :
    ‖block p z - HamiltonianEvolution (costHamiltonian f) t‖ ≤ 4*Real.pi/(2:ℝ)^b := by
  rw [block,costHamiltonian_evolution,diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro x
  have he := phase_error hb hz (h x)
  rw [ideal_phase] at he
  exact he

/-- One circuit handles all input basis vectors and all their linear combinations.
The width m counts the reusable work bits. -/
theorem diagonal_phase {f : Reg n → ℝ} {p : Network n m b} (hb : 0 < b)
    (h : Names p f t) :
    ∃ gs : List (Gate n m),
      gs.length ≤ 2*p.program.length + b*(9*scale b^2) ∧
      execute gs ∈ unitaryGroup (Basis n m) ℂ ∧
      ‖execute gs * embed n m - embed n m * HamiltonianEvolution (costHamiltonian f) t‖ ≤
        4*Real.pi/(2:ℝ)^b := by
  obtain ⟨z,hz⟩ := table hb
  refine ⟨gadget p z,cost_gadget p z (fun i => (hz i).1),legal _,?_⟩
  rw [(block_clean p z).error]
  exact block_error hb hz h

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
