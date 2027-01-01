/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Sampling.Algorithm
public import Qatlib.Papers.QAOACSP16.MainResults.Fourier.Examples
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Boolean tests for the two sign models

Score evaluation uses integer parity for XOR and a single
search over the clause scope for SAT. No real-valued angle or
expectation enters either Boolean decision.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Signs

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open PredicateFour.FamilySupport

variable {V : Type} {m : ℕ} (H : Fin m → Finset V)

/-- The integer encoding of a spin for the parity test. -/
def sign (p : Bool) : ℤ := if p then 1 else -1

/-- Check the signed parity of a measured assignment. -/
def xorCheck (i : Fin m) (p : Bool) (x : V → Bool) :=
  decide (sign p * (∏ v ∈ H i, sign (x v)) = 1)

/-- The sole falsifying pattern of this SAT predicate is equality
with all the selected signs on the given scope. -/
def satCheck (i : Fin m) (σ x : V → Bool) :=
  decide (∃ v ∈ H i, σ v ≠ x v)

private theorem cast_sign (p : Bool) : ((sign p : ℤ) : ℝ) = sgn p := by
  cases p <;> norm_num [sign]

variable [Fintype V] [DecidableEq V] (hm : 0 < m)

/-- The integer parity decision realizes the exact XOR predicate. -/
theorem xor_implements : Trial.implements (xorFamily m hm H) (xorCheck H) := by
  intro i p x
  have h : sign p * (∏ v ∈ H i, sign (x v)) = 1 ↔ sgn p * charFun (H i) x = 1 := by
    have he : ((sign p * (∏ v ∈ H i, sign (x v)) : ℤ) : ℝ) =
        sgn p * charFun (H i) x := by
      simp only [Int.cast_mul,Int.cast_prod,cast_sign,charFun]
    rw [← he]
    norm_cast
  change (if xorCheck H i p x then (1:ℝ) else 0) = (1 + sgn p * charFun (H i) x)/2
  simp only [xorCheck,decide_eq_true_eq,h]
  rcases charFun_eq_one_or_neg_one (H i) x with he|he <;> cases p <;> norm_num [he]

/-- The Boolean search realizes the exact SAT predicate. -/
theorem sat_implements : Trial.implements (ksatFamily m hm H) (satCheck H) := by
  intro i σ x
  change (if satCheck H i σ x then (1:ℝ) else 0) = ksatVal (H i) σ x
  simp only [satCheck,decide_eq_true_eq,ksatVal]
  split
  · next h =>
    obtain ⟨v,hv,hn⟩ := h
    rw [Finset.prod_eq_zero hv,sub_zero]
    revert hn
    cases σ v <;> cases x v <;> norm_num
  · next h =>
    rw [Finset.prod_eq_one,sub_self]
    intro v hv
    have he : σ v = x v := Classical.byContradiction fun hn => h ⟨v,hv,hn⟩
    rw [he]
    cases x v <;> norm_num

end Qatlib.Papers.QAOACSP16.MainResults.Signs
