/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinResponse.Cosine
public import Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency.Cycles

@[expose] public section

/-!
# A two-dimensional spin block gives the encoded real phase
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinResponse

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler

variable {D m : ℕ} {S : Spec D m} {X Y P : Operator D} {a b r : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency

/-- Two basis coherences in a real spin block obey a quadratic
minimal relation, even if the transverse coefficient vanishes. -/
theorem quadratic {H : Operator D}
    (hx : H*X = (a:ℂ) • X + (b:ℂ) • Y)
    (hy : H*Y = (b:ℂ) • X - (a:ℂ) • Y) (hr : r^2 = a^2+b^2) :
    H*(H*X) = (r:ℂ)^2 • X := by
  rw [hx,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,hx,hy,
    ←Complex.ofReal_pow,hr,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow]
  module

def diagonal (k d : ℕ) := 2*Real.pi*((base k:ℝ)*d)

def tilt (k : ℕ) := 2*Real.pi*transverse k

def frequency (k d : ℕ) := 2*Real.pi*cycles k d

theorem frequency_sq (k d : ℕ) :
    frequency k d ^ 2 = diagonal k d ^ 2 + tilt k ^ 2 := by
  rw [frequency,mul_pow,cycles_sq,diagonal,tilt]
  ring

/-- Time-one observation of the spin starting at zero against an
inactive reference. No evolution formula outside this block is used. -/
theorem readout {k d : ℕ} (hd : 0 < d) (hj : ∀ i, S.jump i = 0)
    (hx : X*S.ham = 0)
    (hu : S.ham*X = (diagonal k d:ℂ) • X + (tilt k:ℂ) • Y)
    (hv : S.ham*Y = (tilt k:ℂ) • X - (diagonal k d:ℂ) • Y)
    (hp : P*X = X) (hq : P*Y = 0) :
    ∃ z : ℂ, P*S.flow 1 zero_le_one X = z • X ∧ z.re = Real.cos (frequency k d) := by
  have hr : 0 < frequency k d :=
    mul_pos (by positivity) (cycles_pos k hd)
  have ha : P*(S.ham*X) = (diagonal k d:ℂ) • X := by
    rw [hu,Matrix.mul_add,Matrix.mul_smul,hp,Matrix.mul_smul,hq,smul_zero,add_zero]
  exact ⟨_,project hj hx (quadratic hu hv (frequency_sq k d)) hr hp ha,real_part _ hr⟩

end Qatlib.Papers.LindbladSim16.MainResults.SpinResponse
