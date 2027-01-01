/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency.Angle

@[expose] public section

/-!
# A single pair of large spin coefficients resolves an arbitrary table
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound (Table)

variable {n k d : ℕ}

open Real

/-- The cosine observed in the returning component of the spin. -/
def observed (k : ℕ) (x : Reg n) := cos (2*π*cycles k (interval x))

/-- One integer fixes all Hamiltonian coefficients needed by an
input truth table. No complexity bound on finding or storing it is
part of this assertion. -/
def selector (f : Table n) : ℕ := Classical.choose (simultaneous f)

theorem observed_sign (f : Table n) (x : Reg n) :
    if f x then 1/2 ≤ observed (selector f) x else observed (selector f) x ≤ -1/2 :=
  margin (interval_lower _) (Classical.choose_spec (simultaneous f) x)

/-- Distinct tables are separated by at least one in the real part
of the output at some address. -/
theorem separate {f g : Table n} (h : f ≠ g) :
    ∃ x : Reg n, 1 ≤ |observed (selector f) x - observed (selector g) x| := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  refine ⟨x,?_⟩
  have hf := observed_sign f x
  have hg := observed_sign g x
  cases a : f x <;> cases b : g x <;> rw [a,b] at hx <;> rw [a] at hf <;> rw [b] at hg
    <;> simp only [ite_true,Bool.false_eq_true,ite_false] at hf hg
  · exact (hx rfl).elim
  · exact (show 1 ≤ -(observed (selector f) x-observed (selector g) x) by
      linarith only [hf,hg]).trans (neg_le_abs _)
  · exact (show 1 ≤ observed (selector f) x-observed (selector g) x by
      linarith only [hf,hg]).trans (le_abs_self _)
  · exact (hx rfl).elim

end Qatlib.Papers.LindbladSim16.MainResults.SpinFrequency
