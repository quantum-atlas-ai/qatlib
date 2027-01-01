/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Excess
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ProductStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Forward laws of the prescribed Metropolis process on the bush

The forward equation counts arrivals from the flipped string and rejected
proposals separately. Its adjoint is the continuation operator used for the
first-visit probabilities.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- The expectation of a continuation payoff for a given state law. -/
def value (p f : State n → ℝ) := ∑ z, p z * f z

/-- Uniform initial distribution over the root and all leaves. -/
def start (n : ℕ) (_ : State n) : ℝ := (1/2:ℝ)^(n+1)

/-- Initially all configurations have nonnegative mass. -/
theorem start_nonneg (z : State n) : 0 ≤ start n z := by
  unfold start
  positivity

/-- The initial law sums to one. -/
theorem start_total (n : ℕ) : ∑ z, start n z = 1 := by
  simp only [start,sum_const,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  rw [mul_comm (2:ℝ),← pow_succ,← mul_pow]
  norm_num

/-- Case split according to the root under the initial distribution. -/
theorem start_value (f : State n → ℝ) :
    value (start n) f =
      (avg (fair n) (fun z => f (false,z)) + avg (fair n) (fun z => f (true,z))) / 2 := by
  rw [value,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [start,avg,fair_mass,pow_succ,← mul_sum]
  ring

/-- Value is additive in the payoff. -/
theorem value_add (p f g : State n → ℝ) :
    value p (fun z => f z + g z) = value p f + value p g := by
  simp only [value,mul_add,sum_add_distrib]

/-- Nonnegative laws preserve comparison of continuation payoffs. -/
theorem value_mono {p f g : State n → ℝ} (hp : ∀ z, 0 ≤ p z) (h : ∀ z, f z ≤ g z) :
    value p f ≤ value p g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (hp z)

/-- A fixed choice of site is involutive, including at the root. -/
theorem symmetric (i : Option (Fin n)) : Function.Involutive (proposal i) := by
  rintro ⟨b,z⟩
  cases i <;> simp [proposal,flip_twice]

/-- Probability of reaching z by an accepted proposal or a rejection. -/
def push (c : Trial n) (p : State n → ℝ) (z : State n) :=
  let y := proposal c.site z
  p y * c.bath.accept (energy z - energy y) +
    p z * (1-c.bath.accept (energy y - energy z))

/-- Forward propagation preserves nonnegativity. -/
theorem push_nonneg (c : Trial n) {p : State n → ℝ} (hp : ∀ z, 0 ≤ p z)
    (z : State n) : 0 ≤ push c p z :=
  add_nonneg (mul_nonneg (hp _) (c.bath.bounds _).1)
    (mul_nonneg (hp _) (sub_nonneg.mpr (c.bath.bounds _).2))

/-- Pointwise domination is preserved under a proposal. -/
theorem push_le (c : Trial n) {p q : State n → ℝ} (h : ∀ z, p z ≤ q z) (z : State n) :
    push c p z ≤ push c q z :=
  add_le_add (mul_le_mul_of_nonneg_right (h _) (c.bath.bounds _).1)
    (mul_le_mul_of_nonneg_right (h _) (sub_nonneg.mpr (c.bath.bounds _).2))

/-- The forward state update and backward continuation are adjoint. -/
theorem adjoint (c : Trial n) (p f : State n → ℝ) :
    value p (step energy proposal c f) = value (push c p) f := by
  simp only [value,step,propose,push,mul_add,add_mul,sum_add_distrib,mul_assoc]
  congr 1
  apply Fintype.sum_equiv (symmetric c.site).toPerm
  intro z
  change _ = p (proposal c.site (proposal c.site z)) *
    (c.bath.accept (energy (proposal c.site z) - energy (proposal c.site (proposal c.site z))) *
      f (proposal c.site z))
  rw [symmetric c.site z]

/-- Total probability is preserved by every bath and site choice. -/
theorem push_total (c : Trial n) (p : State n → ℝ) : ∑ z, push c p z = ∑ z, p z := by
  have h (z : State n) : step energy proposal c (fun _ => 1) z = 1 := by
    simp [step,propose]
  simpa only [value,h,mul_one] using (adjoint c p (fun _ => 1)).symm

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
