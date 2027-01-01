/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Optimum
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.PlacementKernel
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Paired phases of a single edge

The first two bits are the bra and ket of its first endpoint. The
last two are the corresponding bits at the other endpoint. A single
spin flip contributes the whole cost angle and two flips cancel.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

namespace Transfer

open Definitions
open Message (spin middle left right)
open scoped ComplexConjugate

variable (t : ℝ) (x y x' y' : Bool)

/-- Conjugate and direct cost phases after the common scalar cancels. -/
def phase (t : ℝ) (x' x y' y : Bool) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) / 2 *
    (spin x * spin y - spin x' * spin y'))

/-- The basis sign used by the cost Hamiltonian. -/
theorem signs : (sgn x y : ℂ) = spin x * spin y :=
  Message.zz_factor x y

/-- Negating a bit negates its sign. -/
theorem flip_spin : spin (!x) = -spin x := by
  cases x <;> simp [Message.spin]

/-- The interaction is undirected. -/
theorem phase_swap : phase t x' x y' y = phase t y' y x' x := by
  rw [phase,phase,mul_comm (spin x),mul_comm (spin x')]

/-- A diagonal pair has no residual phase. -/
theorem phase_same : phase t x x y y = 1 := by simp [phase]

/-- Flipping both endpoints has no effect on their product. -/
theorem phase_double : phase t (!x) x (!y) y = 1 := by
  simp [phase,flip_spin]

/-- A single off-diagonal endpoint yields the cosine and sine terms. -/
theorem phase_left :
    phase t (!x) x y y = (Real.cos t : ℂ) + Complex.I * spin x * spin y * Real.sin t := by
  have he : ∀ a : ℝ, Complex.exp (Complex.I * (a : ℂ)) =
      (Real.cos a : ℂ) + Complex.I * Real.sin a := by
    intro a
    rw [mul_comm,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin,mul_comm Complex.I]
  unfold phase
  rw [flip_spin]
  have hl : Complex.I * (t : ℂ) / 2 * (spin x * spin y - -spin x * spin y) =
      Complex.I * ((t * sgn x y : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,signs]
    ring
  rw [hl,he]
  cases x <;> cases y <;> simp [Message.spin,sgn]

/-- The same one-flip identity with the roles of the two sites exchanged. -/
theorem phase_right :
    phase t x x (!y) y = (Real.cos t : ℂ) + Complex.I * spin x * spin y * Real.sin t := by
  rw [phase_swap,phase_left]
  ring

/-- Two phase interactions along a pair of site histories. -/
def link (γ : Fin 2 → ℝ) (a b : Bits 2) :=
  phase (γ 0) (a 0) (a 4) (b 0) (b 4) * phase (γ 1) (a 1) (a 3) (b 1) (b 3)

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
