/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Channel

@[expose] public section

/-!
# The first central interaction

On the two central spins the initial cost phase has only mixed Z,Y
correlations and the one-body X readout. Evaluate both from the
four matrix entries with their full input normalization.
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

open Complex (I)

/-- Initial two-spin readout on a pair of one-site observables. -/
def core (t : ℝ) (A B : Index → ℂ) :=
  (1 / 4 : ℂ) * ∑ a, ∑ b, A a * B b * factor t a b

/-- The first bond treats its endpoints symmetrically. -/
theorem core_symm (t : ℝ) (A B : Index → ℂ) : core t A B = core t B A := by
  rw [core,core,Finset.sum_comm]
  refine congrArg ((1/4 : ℂ) * ·) (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_)
  rw [mul_comm (A b),factor,phase_swap]
  rfl

/-- A real or complex linear combination of the two sign readouts. -/
def zy (p q : ℂ) (a : Index) := p * z a + q * y a

/-- A linear combination of the identity and the flip. -/
def ix (p q : ℂ) (a : Index) := p * one a + q * x a

private theorem zy_terms (p q : ℂ) :
    pairSum (zy p q) one = 0 ∧ pairSum (zy p q) x = 0 ∧
      pairSum (zy p q) z = 2 * p ∧ pairSum (zy p q) y = -2 * q := by
  simp [pairSum,zy,x,y,z,one,Message.spin,Fintype.sum_prod_type]
  ring_nf
  rw [Complex.I_sq]
  constructor <;> first | trivial | ring

private theorem ix_terms (p q : ℂ) :
    pairSum (ix p q) one = 2 * p ∧ pairSum (ix p q) x = 2 * q ∧
      pairSum (ix p q) z = 0 ∧ pairSum (ix p q) y = 0 := by
  simp [pairSum,ix,x,y,z,one,Message.spin,Fintype.sum_prod_type]
  ring

/-- Exact Z and Y correlations after the central phase, for arbitrary
linear combinations of the two measured directions. -/
theorem core_zy (t : ℝ) (a b c d : ℂ) :
    core t (zy a b) (zy c d) = -(Real.sin t : ℂ) * (a*d + b*c) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := zy_terms a b
  obtain ⟨g₁,g₂,g₃,g₄⟩ := zy_terms c d
  rw [core,channel,h₁,h₂,h₃,h₄,g₁,g₂,g₃,g₄]
  ring

/-- The identity contributes one and the remaining X direction
contributes the cosine of the first cost angle. -/
theorem core_ix (t : ℝ) (p q : ℂ) :
    core t one (ix p q) = p + Real.cos t * q := by
  have hi : one = ix 1 0 := by funext a; simp [ix]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ix_terms 1 0
  obtain ⟨g₁,g₂,g₃,g₄⟩ := ix_terms p q
  rw [hi,core,channel,h₁,h₂,h₃,h₄,g₁,g₂,g₃,g₄]
  ring

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
