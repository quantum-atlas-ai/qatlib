/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.TiltedBits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting an occupied coordinate in a biased product register

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.UnstrRandom10.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults.Physical
open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabaticFail05.MainResults
open Set Filter
variable {n : ℕ} {s t d a b ε M : ℝ} {f : Reg n → ℝ}


namespace Early

variable {p : Bool → ℝ}

/-- Expectation of a function of the total occupation. -/
def mean (p : Bool → ℝ) (n : ℕ) (F : ℝ → ℝ) : ℝ :=
  ∑ x : Reg n, Tail.probability p x * F (weight x)

/-- Separate the first wire of a product register. -/
theorem split (p : Bool → ℝ) (n : ℕ) (F : ℝ → ℝ) :
    mean p (n+1) F = mean p n (fun k => p true * F (k+1) + p false * F k) := by
  unfold mean
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
    Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hp (c : Bool) :
      Tail.probability p (Fin.consEquiv (fun _ : Fin (n+1) => Bool) (c,x)) =
        p c * Tail.probability p x := by
    rw [Tail.probability,Fin.prod_univ_succ]
    simp [Fin.consEquiv,Tail.probability]
  have hw (c : Bool) :
      weight (Fin.consEquiv (fun _ : Fin (n+1) => Bool) (c,x)) =
        weight x + c.toNat := by
    rw [weight,Fin.sum_univ_succ]
    simp [Fin.consEquiv,weight,add_comm]
  simp only [hp,hw,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,Nat.cast_add,Nat.cast_one]
  ring

/-- Counting the same occupied wire before or after revealing it gives a shift
identity for arbitrary test functions. -/
theorem shift (p : Bool → ℝ) (n : ℕ) (F : ℝ → ℝ) :
    mean p (n+1) (fun k => k * F k) =
      ((n:ℝ)+1)*p true * mean p n (fun k => F (k+1)) := by
  induction n generalizing F with
  | zero =>
    rw [split]
    simp [mean,weight,Tail.probability]
  | succ n ih =>
    let G := fun k : ℝ => p true * F (k+1) + p false * F k
    calc
      _ = mean p (n+1) (fun k => k * G k) +
          p true * mean p (n+1) (fun k => F (k+1)) := by
        rw [split,mean,mean,mean,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by dsimp [G]; ring
      _ = _ := by
        rw [ih G,split p n (fun k => F (k+1)),Nat.cast_succ]
        dsimp [G]
        ring

/-- Total mass in the product law. -/
theorem total (n : ℕ) (h : p true + p false = 1) : mean p n (fun _ => 1) = 1 := by
  simpa [mean] using (show (∑ x : Reg n, Tail.probability p x) = 1 by
    simpa [h] using Tail.moment n p 0)

/-- Pointwise order on integer occupations suffices for comparison of means. -/
theorem mono (n : ℕ) (hp : ∀ c, 0 ≤ p c) {F G : ℝ → ℝ}
    (h : ∀ k : ℕ, F k ≤ G k) : mean p n F ≤ mean p n G :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _)
    (Finset.prod_nonneg fun _ _ => hp _)

end Early

end Qatlib.Papers.AdiabPower02.MainResults.Physical
