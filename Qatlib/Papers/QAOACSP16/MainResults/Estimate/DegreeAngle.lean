/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Estimate.Selected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The phase angle of Section 4.2

All constants in the selected and nonselected estimates are
explicit. The order of the remainder does not rely on a formal
expansion of an unbounded product.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Estimate

open Readout

/-- Phase schedule used for the truncated Hamiltonian. -/
def phaseAngle (D : ℕ) : ℝ := 1 / Real.sqrt D

variable {D k : ℕ}

/-- Exact scale relation at positive degree. -/
theorem phase_scale (hd : 0 < D) :
    0 < phaseAngle D ∧ phaseAngle D ≤ 1 ∧ D * phaseAngle D ^ 2 = 1 ∧
      phaseAngle D ^ 2 = 1/D := by
  have h : 1 ≤ (D : ℝ) := by exact_mod_cast hd
  have hs : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr h
  have he : phaseAngle D ^ 2 = 1/D := by
    rw [phaseAngle,div_pow,Real.sq_sqrt (by positivity),one_pow]
  exact ⟨by unfold phaseAngle;positivity, (div_le_one (by positivity)).mpr hs,
    by rw [he,mul_one_div,div_self (by positivity)],he⟩

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {m : ℕ} {A : Drive V P m} (ha : A.bounded) (hc : A.centered)
variable (hd : A.degree (D+1)) (hD : 0 < D) {u : Fin m}
include ha hc hd hD

/-- Explicit version of the marked lower bound (4.17)–(4.18). -/
theorem selected_at_degree (hT : (A.support u).card ≤ k) :
    gain k * A.second u / Real.sqrt D - error k / D ≤
      A.contribution u (A.amplitude u) (phaseAngle D) (A.support u) (angle k) := by
  obtain ⟨hp,hu,hs,he⟩ := phase_scale hD
  refine le_trans (le_of_eq ?_) (selected ha hc hd hp.le hu hs.le hT)
  rw [he,phaseAngle]
  ring

/-- Explicit O(1/D) bound for each centered, bounded term of a
different support, at any mixer angle. -/
theorem other_at_degree {b : P → ℝ} (hb : ∀ p, |b p| ≤ 1)
    (hz : (A.law u).expect b = 0) {S : Finset V} (hS : S.card ≤ k)
    (hne : S ≠ A.support u) (β : ℝ) :
    |A.contribution u b (phaseAngle D) S β| ≤ error k / D := by
  obtain ⟨hp,hu,hs,he⟩ := phase_scale hD
  exact (other ha hc hd hb hz hp.le hu hs.le hS hne β).trans_eq (by rw [he,error];ring)

end Qatlib.Papers.QAOACSP16.MainResults.Estimate
