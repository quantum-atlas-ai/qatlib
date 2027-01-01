/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Pieces
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.LevelFlip
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gauge symmetry of the independent signed clause law

Negating any fixed collection of variables and the corresponding
clause signs preserves every signed energy. The action on the random
input is an involution, valid also for repeated coordinates.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

variable {V E : Type} {k : ℕ}

/-- Flip the marked variables of an assignment. -/
def transform (χ x : V → Bool) (v : V) := if χ v then !(x v) else x v

/-- The transported spin acquires exactly the gauge factor. -/
theorem transform_spin (χ x : V → Bool) (v : V) :
    spin (transform χ x v) = spin (χ v) * spin (x v) := by
  cases h : χ v <;> cases hx : x v <;> simp [transform,h,hx,spin]

/-- Product of all local flip signs over the literal slots of a clause. -/
def multiplier (χ : V → Bool) (e : Fin (k+1) → V) := ∏ i, spin (χ (e i))

/-- The total gauge factor is a sign. -/
theorem multiplier_sq (χ : V → Bool) (e : Fin (k+1) → V) :
    multiplier χ e ^ 2 = 1 := by
  rw [multiplier,← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => by cases h : χ (e i) <;> norm_num [spin]

/-- Adjust one clause sign while leaving the coordinates unchanged. -/
def twist (χ : V → Bool) (z : Signed V k) : Signed V k :=
  (z.1,if multiplier χ z.1 = 1 then z.2 else !z.2)

/-- Adjusting the same coefficient twice has no net effect. -/
theorem untwist (χ : V → Bool) (z : Signed V k) : twist χ (twist χ z) = z := by
  unfold twist
  by_cases h : multiplier χ z.1 = 1 <;> simp [h]

/-- The clause sign changes precisely when its literal multiplier is negative. -/
theorem twist_spin (χ : V → Bool) (z : Signed V k) :
    spin (twist χ z).2 = spin z.2 * multiplier χ z.1 := by
  rcases sq_eq_one_iff.mp (multiplier_sq χ z.1) with h|h
  · simp [twist,h]
  · norm_num [twist,h,spin_not]

/-- Transport of a classical assignment preserves the total energy
for every realized signed instance. -/
theorem invariant [Fintype E] (χ : V → Bool) (z : E → Signed V k) (x : V → Bool) :
    evaluate (twist χ ∘ z) (transform χ x) = evaluate z x := by
  unfold evaluate energy
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold term marks rows
  simp only [Function.comp_apply,transform_spin,Finset.prod_mul_distrib,twist_spin]
  change spin (z e).2 * multiplier χ (z e).1 *
      (multiplier χ (z e).1 * (∏ i, spin (x ((z e).1 i)))) = _
  rw [← mul_assoc, mul_assoc (spin (z e).2),← sq,multiplier_sq,mul_one]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
