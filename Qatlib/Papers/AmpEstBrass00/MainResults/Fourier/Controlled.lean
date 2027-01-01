/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Fourier.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Controlled powers on individual labels and on a superposition
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Fourier

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped Matrix

variable {M : ℕ}


section
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The action on the direct sum indexed by the control register.
The data space need not have a finite basis. -/
def blocks (M : ℕ) (U : E →ₗ[ℂ] E) (x : Fin M → E) (j : Fin M) :=
  (U ^ j.val) (x j)

theorem block_action (U : E →ₗ[ℂ] E) (j : Fin M) (v : E) :
    blocks M U (Pi.single j v) = Pi.single j ((U ^ j.val) v) := by
  funext k
  by_cases h : k = j
  · subst k
    simp [blocks]
  · simp [blocks,h]

theorem block_eigen (U : E →ₗ[ℂ] E) (j : Fin M) (v : E) (ω : ℝ)
    (hv : U v = Complex.exp (2 * pi * Complex.I * ω) • v) :
    blocks M U (Pi.single j v) =
      Complex.exp (2 * pi * Complex.I * ω * j.val) • Pi.single j v := by
  let z := Complex.exp (2 * pi * Complex.I * ω)
  have hp (n : ℕ) : (U ^ n) v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Module.End.mul_apply,hv,map_smul,ih,smul_smul,pow_succ']
  rw [block_action,hp]
  have he : z ^ j.val = Complex.exp (2 * pi * Complex.I * ω * j.val) := by
    unfold z
    rw [← Complex.exp_nat_mul,mul_comm]
  rw [he]
  funext k
  by_cases h : k = j
  · subst k
    simp
  · simp [h]
end

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The finite matrix used in phase estimation implements the block
action of Equation (14) on an arbitrary data state. -/
theorem controlled (U : Matrix I I ℂ) (j : Fin M) (ψ : QState I) :
    ApplyGate (ControlledPowers U M) (TensorState (Ket j) ψ) =
      TensorState (Ket j) (ApplyGate (U ^ j.val) ψ) := by
  funext p
  obtain ⟨x,i⟩ := p
  simp only [ApplyGate,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    ControlledPowers,Matrix.of_apply,TensorState,Ket]
  rw [Finset.sum_eq_single x]
  · by_cases hx : x = j
    · subst x
      simp
    · simp [hx]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- Unitarity, the individual eigenstate action and the phase state
obtained from a uniform control register. -/
theorem kickback (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (j : Fin M) (ψ : QState I) (ω : ℝ)
    (hψ : ApplyGate U ψ = Complex.exp (2 * pi * Complex.I * ω) • ψ) :
    ControlledPowers U M ∈ Matrix.unitaryGroup (Fin M × I) ℂ ∧
    ApplyGate (ControlledPowers U M) (TensorState (Ket j) ψ) =
      Complex.exp (2 * pi * Complex.I * ω * j.val) • TensorState (Ket j) ψ ∧
    ApplyGate (ControlledPowers U M) (TensorState (Uniform (Fin M)) ψ) =
      TensorState (offGridPhase M ω) ψ := by
  refine ⟨controlledPowers_unitary U hU,?_,?_⟩
  · rw [controlled]
    have hp : ApplyGate (U ^ j.val) ψ = (Complex.exp (2 * pi * Complex.I * ω)) ^ j.val • ψ :=
      mulVec_pow_of_eigen hψ _
    rw [hp,← Complex.exp_nat_mul,mul_comm (j.val:ℂ)]
    funext x
    simp only [TensorState,Pi.smul_apply,smul_eq_mul]
    ring
  · unfold Uniform
    rw [Fintype.card_fin]
    exact
      controlledPowers_offgrid_kickback M U ψ ω hψ

end Qatlib.Papers.AmpEstBrass00.MainResults.Fourier
