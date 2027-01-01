/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Readout.Phase
public import Qatlib.Papers.QAOABddOcc14.MainResults.Aggregate
public import Qatlib.Papers.QAOABddOcc14.MainResults.TypicalMath
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section

/-!
# The physical objective as a sum of expectations over the Boolean cube
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Readout

variable {n : ℕ}

open scoped BigOperators
open Real (pi)

/-- The parity factor of the ordered triple on the real cube. -/
def spin (p : Triple n) (x : Basis n) : ℝ := E3Instance.clauseSign x p

/-- Each three-site factor is a sign. -/
theorem spin_cases (p : Triple n) (x : Basis n) :
    spin p x = 1 ∨ spin p x = -1 := by
  unfold spin
  rcases E3Instance.clauseSign_eq_one_or_neg_one x p with hx|hx <;> simp [hx]

/-- The signed clause phase. It vanishes on absent clauses. -/
def term (A : E3Instance n) (p : Triple n) (x : Basis n) :=
  (A.d p : ℝ) * spin p x

/-- Every present clause has a signed phase of magnitude one. -/
theorem term_cases {A : E3Instance n} {p : Triple n} (hp : p ∈ presentTriples A)
    (x : Basis n) : term A p x = 1 ∨ term A p x = -1 := by
  have hn := (Finset.mem_filter.mp hp).2
  rcases A.dval p with e|e|e
  · rcases spin_cases p x with h|h <;> simp [term,e,h]
  · exact (hn e).elim
  · simpa [term,e] using spin_cases p x

/-- The centered objective only counts present equations. -/
theorem objective_sum (A : E3Instance n) (x : Basis n) :
    A.objectiveValue x = 1/2 * ∑ p ∈ presentTriples A, term A p x := by
  rw [E3Instance.objectiveValue,presentTriples,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : A.d p = 0
  · simp [hp]
  · simp [hp,term,spin,E3Instance.clauseSign,mul_assoc]

/-- The change of centered cost under a three-bit flip. -/
def changeAt (A : E3Instance n) (p : Triple n) (x : Basis n) :=
  A.objectiveValue x - A.objectiveValue (flip p.sites x)

/-- Clause contribution in (8), written as a uniform sine average.
The sign convention here and below is the one in (7). -/
def signal (A : E3Instance n) (γ : ℝ) (p : Triple n) :=
  𝔼 x : Basis n, term A p x * Real.sin (γ * changeAt A p x)

/-- The average in the signal is taken over input signs. It equals a
clause score averaged against the nonuniform output law. -/
theorem signal_eq (A : E3Instance n) (γ : ℝ) (p : Triple n) :
    signal A γ p = ∑ z : Basis n, measWeight A (-γ) (pi/4) z * term A p z := by
  rw [signal,Fintype.expect_eq_sum_div_card]
  have h := congrArg ((A.d p : ℝ) * ·) (parity A p γ)
  rw [show Fintype.card (Basis n) = 2^n by simp [Basis],div_eq_inv_mul]
  push_cast
  rw [mul_left_comm (A.d p : ℝ)] at h
  simp_rw [Finset.mul_sum] at h
  rw [Finset.mul_sum]
  refine Eq.trans ?_ (Eq.trans h.symm ?_)
  · exact Finset.sum_congr rfl fun x _ => by unfold term spin changeAt;ring
  · exact Finset.sum_congr rfl fun x _ => by unfold term spin;ring

/-- Equation (35) before Taylor expansion, derived from the actual
finite-register level-one QAOA state. -/
theorem physical (A : E3Instance n) (γ : ℝ) :
    qaoaExp A (-γ) (pi/4) = 1/2 * ∑ p ∈ presentTriples A, signal A γ p := by
  simp_rw [qaoaExp,objective_sum,signal_eq]
  rw [Finset.sum_comm (s := presentTriples A),Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum];ring

end Qatlib.Papers.QAOABddOcc14.MainResults.Readout
