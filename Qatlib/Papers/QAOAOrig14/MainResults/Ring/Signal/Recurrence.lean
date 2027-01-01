/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Angles
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Reflection
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The signal recurrence on the physical register

Both component vectors can carry the same auxiliary ket. A
reflection followed by conjugate phase factors and a common matrix
action realizes one step of the exact response polynomials.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Real Matrix Polynomial
open Qatlib.Concepts.TrotterFormula.SuzukiFourth

variable {n : ℕ} (k : Site n) (b : ℂ) (zs : List ℂ)

/-- The first response multiplies a common ket and the second
multiplies the same ket with the additional factor sin θ. -/
def realizes (P Q : Ket n) :=
  ∃ χ : Ket n,
    P = (responseP b zs).eval (cos (theta k):ℂ) • χ ∧
    Q = ((sin (theta k):ℂ) * (responseQ b zs).eval (cos (theta k):ℂ)) • χ

/-- Multiplying the two reflected components by conjugate phases
implements the response update. The shared matrix is arbitrary. -/
theorem advance {P Q : Ket n} (h : realizes k b zs P Q) (z : ℂ)
    (M : Matrix (Site n → Bool) (Site n → Bool) ℂ) :
    realizes k b (z::zs)
      (z • (M *ᵥ ((cos (theta k):ℂ) • P + (sin (theta k):ℂ) • Q)))
      (star z • (M *ᵥ ((sin (theta k):ℂ) • P - (cos (theta k):ℂ) • Q))) := by
  obtain ⟨χ,rfl,rfl⟩ := h
  refine ⟨M *ᵥ χ,?_,?_⟩
  · simp only [responseP_cons,eval_mul,eval_C,eval_add,eval_sub,eval_X,eval_one,eval_pow,
      smul_smul,← add_smul,Matrix.mulVec_smul]
    rw [← eq_sub_of_add_eq (trig (theta k))]
    congr 1
    ring
  · simp only [responseQ_cons,eval_mul,eval_C,eval_sub,eval_X,smul_smul,← sub_smul,
      Matrix.mulVec_smul]
    congr 1
    ring

/-- A zero of the synthesized first response forces the first
component to vanish, independently of the common ket. -/
theorem first_zero {P Q : Ket n} (h : realizes k b zs P Q)
    (hz : (responseP b zs).eval (cos (theta k):ℂ) = 0) : P = 0 := by
  obtain ⟨χ,hχ,_⟩ := h
  rw [hχ,hz,zero_smul]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
