/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikePoincare
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Binomial integration by parts for the spike prefactor

The generator is self-adjoint in the binomial law. The same identity
with the linear coordinate removes the first mode in a shifted norm
estimate. All weights include the two boundary states.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant

open Coherent QuantumSpike Finset

/-- Forward difference of a function on the weight layers. -/
def diff (f : ℕ → ℝ) (i : ℕ) := f (i+1) - f i

/-- Variance of the binomial weight at bias p. -/
def variance (n : ℕ) (p : ℝ) := n*p*(1-p)

/-- Bilinear Dirichlet identity, including the size-zero case. -/
theorem green (n : ℕ) (p : ℝ) (f g : ℕ → ℝ) :
    average n p (fun w => f w * generator n p g w) =
      variance n p * average (n-1) p (fun w => diff f w * diff g w) := by
  cases n with
  | zero => simp [average,mass,generator,variance]
  | succ n =>
    have h :
        average (n+1) p (fun w => f w * generator (n+1) p g w) =
        average (n+1) p (fun w => ((n:ℝ)+1-w)*(p*f w*(g w-g (w+1)))) +
        average (n+1) p (fun w => (w:ℝ)*((1-p)*f w*(g w-g (w-1)))) := by
      simp only [average,← sum_add_distrib,generator,Nat.cast_succ]
      exact sum_congr rfl fun _ _ => by ring
    rw [h,vacant_average,occupied_average]
    simp only [variance,diff,average,Nat.add_sub_cancel,Nat.cast_succ,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

/-- Self-adjointness in the exact binomial scalar product. -/
theorem swap (n : ℕ) (p : ℝ) (f g : ℕ → ℝ) :
    average n p (fun w => f w * generator n p g w) =
      average n p (fun w => g w * generator n p f w) := by
  rw [green,green]
  simp only [mul_comm]

/-- The generator preserves total mass under the reference law. -/
theorem stationary (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    average n p (generator n p f) = 0 := by
  simpa [diff,average] using green n p (fun _ => 1) f

/-- Applying the generator to the linear coordinate subtracts its mean. -/
theorem linear (n : ℕ) (p : ℝ) (w : ℕ) :
    generator n p (fun k => (k:ℝ)) w = w - n*p := by
  cases w <;> simp only [generator,Nat.cast_zero,Nat.cast_succ,Nat.add_sub_cancel,
    Nat.zero_sub] <;> ring

/-- The first centered moment measures the mean forward difference. -/
theorem first_mode (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    average n p (fun w => f w * (w - n*p)) = variance n p * average (n-1) p (diff f) := by
  unfold diff
  simpa only [linear,diff,Nat.cast_succ,add_sub_cancel_left,mul_one] using
    green n p f (fun k => (k:ℝ))

end Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeConstant
