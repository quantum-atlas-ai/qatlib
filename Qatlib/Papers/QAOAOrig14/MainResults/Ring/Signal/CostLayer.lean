/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Modes
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The physical cost layer in bond coordinates

Flipping a prefix moves the marked clause to the chosen edge.
The difference from the ordinary cut is then the parity on that
edge. Its two possible signs yield conjugate scalar phases.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Matrix Signed SimpleGraph
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Definitions
open Qatlib.Papers.QAOADepthCut22.MainResults.Hyper (spin)

/-- Ordinary unmarked ring cost. -/
def plain (n : ℕ) := cut (cycleGraph (n+3)).edgeFinset

variable {n : ℕ} (γ : ℝ) (ψ : Ket n)

/-- The physical cost evolution of the marked ring. -/
def phased : Ket n := evolve γ (driver (marked n)) *ᵥ ψ

private theorem phase_move (j : Site n) (x : Site n → Bool) :
    Complex.exp (-Complex.I * (γ:ℂ) * marked n (flip (mask j) x)) =
      (if x j = x (j+1) then star (wave γ) else wave γ) *
        Complex.exp (-Complex.I * (γ:ℂ) * plain n x) := by
  have he : marked n (flip (mask j) x) = sgn (x j) (x (j+1)) + plain n x := by
    change (cost (Fin.last (n+2)) ∘ flip (mask j)) x = _
    rw [move_cost,cost_eq]
    rfl
  rw [he,sgn,← wave_neg]
  split <;> rw [wave,← Complex.exp_add] <;> congr 1 <;> push_cast <;> ring

private theorem loss_phase (j : Site n) :
    loss j (phased γ ψ) = wave γ • (evolve γ (driver (plain n)) *ᵥ loss j ψ) := by
  funext x
  rw [loss,phased,evolve_driver,Matrix.mulVec_diagonal,phase_move,Pi.smul_apply,
    smul_eq_mul,evolve_driver,Matrix.mulVec_diagonal,loss]
  split
  · rename_i he
    rw [he,sub_self,zero_mul,zero_mul,mul_zero,mul_zero]
  · ring

private theorem gain_phase (j : Site n) :
    gain j (phased γ ψ) = star (wave γ) • (evolve γ (driver (plain n)) *ᵥ gain j ψ) := by
  funext x
  rw [gain,phased,evolve_driver,Matrix.mulVec_diagonal,phase_move,Pi.smul_apply,
    smul_eq_mul,evolve_driver,Matrix.mulVec_diagonal,gain]
  split
  · ring
  · rename_i he
    have hz : (spin (x j) : ℂ) + spin (x (j+1)) = 0 := by
      cases h : x j <;> cases h' : x (j+1) <;> simp_all [spin]
    rw [hz,zero_mul,zero_mul,mul_zero,mul_zero]

/-- The first mode receives the phase exp(iγ) together with one
ordinary unmarked cost evolution. -/
theorem bondP_phase (k : Site n) :
    bondP k (phased γ ψ) = wave γ • (evolve γ (driver (plain n)) *ᵥ bondP k ψ) :=
  transport_scaled k _ (loss_phase γ ψ)

/-- The second mode receives the conjugate phase under the same evolution. -/
theorem bondQ_phase (k : Site n) :
    bondQ k (phased γ ψ) = star (wave γ) • (evolve γ (driver (plain n)) *ᵥ bondQ k ψ) :=
  transport_scaled k _ (gain_phase γ ψ)

/-- The cost is unchanged on complementing every bit. -/
theorem marked_flip (x : Site n → Bool) : marked n (fun i => !(x i)) = marked n x := by
  simp [marked,cost,reward_eq]

/-- Cost evolution preserves the complement condition needed at the wrap. -/
theorem symmetric_phase (h : symmetric ψ) : symmetric (phased γ ψ) := by
  intro x
  rw [phased,evolve_driver,Matrix.mulVec_diagonal,Matrix.mulVec_diagonal,marked_flip,h]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
