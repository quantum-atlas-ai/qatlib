/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.JointInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Measuring the original data after early stopping or exhaustion

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
variable {I : Type} [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}
variable {ε r f : ℝ} {q n j : ℕ}


namespace Directed

/-- Total probability of outcome b for the final test P, including all
stopping histories. M is the predicate controlling the oracle. -/
def output (M P : I → Bool) (b : Bool) (ψ : QState I) (q : ℕ) :=
  (∑ j ∈ Finset.range q, mass P b (halt M ψ j)) + mass P b (live M ψ q)

/-- The distribution on the final data bit is normalized even though the
individual branches used to calculate it are unnormalized. -/
theorem output_total (M P : I → Bool) (h : Normalized ψ) (q : ℕ) :
    output M P false ψ q + output M P true ψ q = 1 := by
  rw [output,output,add_add_add_comm,← Finset.sum_add_distrib]
  simp only [split_mass]
  exact exhaustive M h q

/-- Under a one-sided oracle, every positive flag certifies the terminal event. -/
theorem certified {P : I → Bool} (h : ∀ i, P i = false → M i = false)
    (ψ : QState I) (j : ℕ) : mass P false (halt M ψ j) = 0 := by
  rw [mass_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hp : P i = false
  · simp [hp, BornProb,halt_support M ψ j i (h i hp)]
  · simp [hp]

/-- The only error is in the final continuing branch. The oracle need not
recognize all members of the final event. -/
theorem failure {P : I → Bool} (hp : ∀ i, P i = false → M i = false)
    (h : Normalized ψ) (q : ℕ) :
    output M P false ψ q = mass P false ψ * gain M ψ ^ (2*q) := by
  have eq : keep P false (live M ψ q) =
      ((gain M ψ ^ q : ℝ) : ℂ) • keep P false ψ := by
    funext i
    by_cases hi : P i = false
    · simp [keep,hi,live_miss M h q i (hp i hi)]
    · simp [keep,hi]
  rw [output]
  simp only [certified hp,Finset.sum_const_zero,zero_add]
  rw [mass,eq,scale,← pow_mul,Nat.mul_comm q 2,mul_comm]
  rfl

/-- The two-ancilla circuit's final measurement probability on the data alone. -/
def result (M : I → Bool) (b : Bool) (a : QState Bool) (ψ : QState I) (q : ℕ) :=
  output (select M) (readData M) b (joint a ψ) q

/-- The measured search register has the source error multiplied by a signed
power before squaring. No division by an initial success probability is used. -/
theorem law (M : I → Bool) {a : QState Bool} (ha : Normalized a)
    (h : Normalized ψ) (q : ℕ) :
    result M false a ψ q =
      mass M false ψ * (1 - 2 * (BornProb a true * mass M true ψ)) ^ (2*q) := by
  have hp : ∀ i, readData M i = false → select M i = false := by
    rintro ⟨b,i⟩ hi
    change M i = false at hi
    simp [select,hi]
  rw [result,failure hp (normalized ha h),data_mass M ha,gain,fraction]

/-- The hit probability includes the unverified final sample and all the exits. -/
theorem result_total (M : I → Bool) {a : QState Bool} (ha : Normalized a)
    (h : Normalized ψ) (q : ℕ) :
    result M false a ψ q + result M true a ψ q = 1 :=
  output_total _ _ (normalized ha h) _

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
