/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeBinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A sharp comparison inequality for the spike chain

The conditional variance identity proves the inequality without a
spectral completeness assertion about a family of polynomials.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Finset Coherent
variable {p : ℝ}

/-- Dirichlet energy of the independent-bit comparison operator. -/
def form (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :=
  (n:ℝ)*p*(1-p)*average (n-1) p (fun w => (f (w+1)-f w)^2)

private theorem form_next (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    form (n+1) p f = (1-p)*form n p f+p*form n p (fun w => f (w+1))+
      p*(1-p)*average n p (fun w => (f (w+1)-f w)^2) := by
  cases n with
  | zero => simp [form]
  | succ k =>
    simp only [form,Nat.add_sub_cancel,Nat.cast_succ]
    rw [condition k p (fun w => (f (w+1)-f w)^2)]
    ring

private theorem shift_variance (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    (average n p (fun w => f (w+1))-average n p f)^2 ≤
      average n p (fun w => (f (w+1)-f w)^2) := by
  have h := mean_square hp n (fun w => f (w+1)-f w)
  simpa only [average,mul_sub,sum_sub_distrib] using h

/-- The binomial Poincaré constant is at most one. Conditioning on
a single bit incurs a squared change of conditional means, which
is at most the mean square of the first difference. -/
theorem poincare (hp : p ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    average n p (fun w => (f w)^2)-(average n p f)^2 ≤ form n p f := by
  have hq := sub_pos.mpr hp.2
  induction n generalizing f with
  | zero => simp [average,form,mass]
  | succ n ih =>
    rw [form_next,condition,condition n p f]
    have h₁ := mul_le_mul_of_nonneg_left (ih f) hq.le
    have h₂ := mul_le_mul_of_nonneg_left (ih (fun w => f (w+1))) hp.1.le
    have h₃ := mul_le_mul_of_nonneg_left (shift_variance hp n f) (mul_nonneg hp.1.le hq.le)
    linarith only [h₁,h₂,h₃]

/-- The transformed operator on functions of the weight. The
boundary coefficients vanish, so natural subtraction at zero is safe. -/
def generator (n : ℕ) (p : ℝ) (f : ℕ → ℝ) (w : ℕ) :=
  ((n:ℝ)-w)*p*(f w-f (w+1))+w*(1-p)*(f w-f (w-1))

/-- The weighted quadratic form of the comparison generator is
exactly its edge energy. -/
theorem generator_form (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    average n p (fun w => f w*generator n p f w) = form n p f := by
  cases n with
  | zero => simp [average,mass,generator,form]
  | succ n =>
    have h :
        average (n+1) p (fun w => f w*generator (n+1) p f w) =
        average (n+1) p (fun w => ((n:ℝ)+1-w)*(p*f w*(f w-f (w+1))))+
        average (n+1) p (fun w => (w:ℝ)*((1-p)*f w*(f w-f (w-1)))) := by
      simp only [average,← sum_add_distrib,generator,Nat.cast_succ]
      exact sum_congr rfl fun _ _ => by ring
    rw [h,vacant_average,occupied_average]
    simp only [form,average,Nat.add_sub_cancel,Nat.cast_succ,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
