/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BitLaw
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The reference process for the spike barrier

Before the first encounter with the barrier in Section 5, the linear
Hamming cost gives the same updates. A deterministic sequence of bit
choices preserves a product law for this reference process.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing

open Finset
variable {n : ℕ}

/-- The plain energy, without the exceptional layer. -/
def linear (z : Bits n) : ℝ := hammingWeight z

/-- The selected coordinate has a new probability of one. -/
def update (c : Choice (Fin n)) (p : Fin n → ℝ) : Fin n → ℝ :=
  Function.update p c.site (c.bath.rate * (1-p c.site))

/-- One selected bit has acceptance one when on and the bath rate when off. -/
theorem linear_accept (b : Bath) (i : Fin n) (z : Bits n) :
    b.accept (linear (flip i z) - linear z) = if z i then 1 else b.rate := by
  have h := flip_weight i z
  unfold linear
  cases e : z i with
  | true =>
    simp [e,bitToNat] at h
    apply b.down
    exact sub_nonpos.mpr (by exact_mod_cast (show hammingWeight (flip i z) ≤ hammingWeight z by omega))
  | false =>
    simp [e,bitToNat] at h
    rw [h,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
    simpa using b.up 1

/-- Applying the same proposal twice is the identity on strings. -/
theorem flip_twice (i : Fin n) (z : Bits n) : flip i (flip i z) = z := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip_here]
  · rw [flip_else h,flip_else h]

private theorem mass_split (p : Fin n → ℝ) (z : Bits n) (i : Fin n) :
    law p z = bern (p i) (z i) * ∏ j ∈ univ.erase i, bern (p j) (z j) :=
  (mul_prod_erase _ (fun j => bern (p j) (z j)) (mem_univ i)).symm

private theorem incoming (c : Choice (Fin n)) (p : Fin n → ℝ) (z : Bits n) :
    law (update c p) z =
      law p (flip c.site z) * c.bath.accept (linear z - linear (flip c.site z)) +
      law p z * (1-c.bath.accept (linear (flip c.site z) - linear z)) := by
  have h₁ :
      (∏ j ∈ univ.erase c.site, bern (update c p j) (z j)) =
      ∏ j ∈ univ.erase c.site, bern (p j) (z j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [update,Function.update_of_ne (mem_erase.mp hj).1]
  have h₂ :
      (∏ j ∈ univ.erase c.site, bern (p j) (flip c.site z j)) =
      ∏ j ∈ univ.erase c.site, bern (p j) (z j) := by
    exact prod_congr rfl fun j hj => by rw [flip_else (mem_erase.mp hj).1]
  have h₃ := linear_accept c.bath c.site (flip c.site z)
  rw [flip_twice,flip_here] at h₃
  rw [mass_split _ _ c.site,mass_split p (flip c.site z) c.site,mass_split p z c.site,
    h₁,h₂,h₃,linear_accept,flip_here]
  cases z c.site <;> simp [bern,update] <;> ring

/-- The whole one-step law is a product again, for every payoff.
The identity includes both accepted and rejected proposals. -/
theorem update_avg (c : Choice (Fin n)) (p : Fin n → ℝ) (f : Bits n → ℝ) :
    avg p (step linear flip c f) = avg (update c p) f := by
  let a (z : Bits n) := c.bath.accept (linear (flip c.site z) - linear z)
  have move : (∑ z, law p z * (a z * f (flip c.site z))) =
      ∑ z, law p (flip c.site z) * (c.bath.accept (linear z - linear (flip c.site z)) * f z) := by
    apply Fintype.sum_equiv (flipPerm c.site)
    intro z
    change law p z * (a z * f (flip c.site z)) =
      law p (flip c.site (flip c.site z)) *
        (c.bath.accept (linear (flip c.site z) - linear (flip c.site (flip c.site z))) *
          f (flip c.site z))
    rw [flip_twice]
  change (∑ z, law p z * (a z * f (flip c.site z) + (1-a z) * f z)) = _
  simp only [mul_add,sum_add_distrib]
  rw [move,← sum_add_distrib]
  unfold avg
  refine sum_congr rfl fun z _ => ?_
  rw [incoming]
  unfold a
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing
