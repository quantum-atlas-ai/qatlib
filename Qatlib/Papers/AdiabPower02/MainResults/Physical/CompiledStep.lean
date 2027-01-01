/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.BlockProduct
public import Qatlib.Papers.AdiabPower02.MainResults.Physical.DiagonalGadget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compiling each right-sampled section of the adiabatic gate word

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

variable {h f : Reg n → ℝ} {c d : ℕ}

/-- A name is supplied by a classical circuit on m work bits with at most c NANDs.
This condition is independent of the quantum implementation. -/
def Available (m b c : ℕ) (f : Reg n → ℝ) (t : ℝ) : Prop :=
  ∃ p : Network n m b, p.program.length ≤ c ∧ Names p f t

/-- Cost of one evaluation, rotation and reversal. -/
def charge (b c : ℕ) := 2*c + b*(9*scale b^2)

/-- A real diagonal Hamiltonian is Hermitian. -/
theorem self (f : Reg n → ℝ) : (costHamiltonian f).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro x
  simp [IsSelfAdjoint,RCLike.star_def]

/-- Compile the complete phase from an ordinary NAND circuit. -/
theorem phase (hb : 0 < b) (hn : Available m b c f t) :
    Implements m (HamiltonianEvolution (costHamiltonian f) t) (charge b c)
      (4*Real.pi/(2:ℝ)^b) := by
  obtain ⟨p,hc,hp⟩ := hn
  obtain ⟨z,hz⟩ := table hb
  refine ⟨gadget p z,block p z,?_,block_clean p z,block_unitary p z,
    hamiltonianEvolution_unitary (self _) _,block_error hb hz hp⟩
  exact (cost_gadget p z (fun i => (hz i).1)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc) _)

/-- Right-endpoint time coefficient for the initial Hamiltonian. -/
def leftTime (T : ℝ) (r k : ℕ) := (T/r)*(1-((k+1:ℕ):ℝ)/r)

/-- Right-endpoint time coefficient for the problem Hamiltonian. -/
def rightTime (T : ℝ) (r k : ℕ) := (T/r)*(((k+1:ℕ):ℝ)/r)

/-- Register-level operator for one complete step. -/
def step (h f : Reg n → ℝ) (T : ℝ) (r k : ℕ) :=
  HadamardN n * (HamiltonianEvolution (costHamiltonian h) (leftTime T r k) *
    (HadamardN n * HamiltonianEvolution (costHamiltonian f) (rightTime T r k)))

/-- The rightmost phase acts first. The newly compiled step acts on the
left of all previous steps, exactly as in the paper's product. -/
theorem next (h f : Reg n → ℝ) (T : ℝ) (r k : ℕ) :
    (adiabaticGateWord h f T r (k+1)).prod =
      step h f T r k * (adiabaticGateWord h f T r k).prod := by
  simp [adiabaticGateWord,step,leftTime,rightTime,mul_assoc]

/-- All elementary operations in one step, including both uncomputations. -/
theorem one (hb : 0 < b) (h1 : Available m b c h (leftTime T r k))
    (h2 : Available m b d f (rightTime T r k)) :
    Implements m (step h f T r k) (2*n + charge b c + charge b d)
      (8*Real.pi/(2:ℝ)^b) := by
  have he := (((phase hb h2).seq (had n m)).seq (phase hb h1)).seq (had n m)
  rw [show 2*n + charge b c + charge b d = charge b d+n+charge b c+n by omega,
    show 8*Real.pi/(2:ℝ)^b = 0+(4*Real.pi/2^b+(0+4*Real.pi/2^b)) by ring]
  exact he

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
