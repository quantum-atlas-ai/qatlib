/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Selection.Restrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The signed local frequency is an integer of magnitude at most 3D+1
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Selection

variable {n : ℕ}

open scoped BigOperators
open Incidence Readout

variable {A : E3Instance n} {p : Triple n} {D : ℕ}

/-- The energy difference of the full cost circuit, with the half-count
shifts canceled. -/
def frequency (A : E3Instance n) (p : Triple n) (x : Basis n) : ℤ :=
  (A.satisfiedCount x : ℤ) - A.satisfiedCount (Readout.flip p.sites x)

/-- The same frequency is computed by the local phase expression. -/
theorem cast_frequency (A : E3Instance n) (p : Triple n) (x : Basis n) :
    (frequency A p x : ℝ) = changeAt A p x := by
  simp only [frequency,changeAt,A.objectiveValue_eq,Int.cast_sub,Int.cast_natCast]
  ring

/-- The integer can also be obtained without reading nonlocal clauses. -/
theorem local_frequency (hp : p ∈ presentTriples A) (x : Basis n) :
    frequency A p x =
      ∑ q ∈ group (presentTriples A) p, A.d q * E3Instance.clauseSign x q := by
  apply Int.cast_injective (α := ℝ)
  rw [cast_frequency,change_eq hp,Int.cast_sum]
  simp only [term,spin,Int.cast_mul]

/-- The bound on integer frequencies has no dependence on n or m. -/
theorem frequency_bound (hp : p ∈ presentTriples A) (hb : A.BoundedOccurrence D)
    (x : Basis n) : (frequency A p x).natAbs ≤ 3*D+1 := by
  have he : |(frequency A p x : ℝ)| ≤ ((3*D+1 : ℕ) : ℝ) := by
    rw [cast_frequency,change_eq hp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hu (q) (hq : q ∈ group (presentTriples A) p) : |term A q x| = 1 := by
      rcases term_cases (group_subset hp hq) x with h|h <;> simp [h]
    rw [Finset.sum_congr rfl hu,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (group_card ((bounded_iff A D).mpr hb) hp)
  rw [← Int.cast_abs,← Int.natCast_natAbs] at he
  exact_mod_cast he

/-- A row stores the weight of a sine term. -/
def signed (x : Row A p) : ℝ := term A p (extend x)

/-- A row stores the signed frequency of a sine term. -/
def freq (x : Row A p) : ℤ := frequency A p (extend x)

/-- Evaluate a clause from its local Fourier data. -/
theorem expansion (hp : p ∈ presentTriples A) (γ : ℝ) :
    signal A γ p = 𝔼 x : Row A p, signed x * Real.sin (↑(freq x) * γ) := by
  have h := restrict hp (fun u v => u * Real.sin (γ * v))
  simp only [signal,freq,signed,cast_frequency,mul_comm _ γ]
  exact h

/-- The derivative at zero reads out the central frequency moment 1. -/
theorem moment (hp : p ∈ presentTriples A) :
    (𝔼 x : Row A p, signed x * (freq x : ℝ)) = 1 := by
  simp only [signed,freq,cast_frequency]
  exact (restrict hp (fun u v => u*v)).symm.trans (Expansion.first_moment hp)

end Qatlib.Papers.QAOABddOcc14.MainResults.Selection
