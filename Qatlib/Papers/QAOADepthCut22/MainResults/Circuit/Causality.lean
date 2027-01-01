/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Interaction

@[expose] public section

/-!
# Cancelling paths at a local maximum of the mismatch level

For the locality step in arXiv:2110.14206v3, Sect. 4.1, apply the prime
operation of Appendix A and then reverse all spins at one vertex. This
flips the center and all inner pairs. The level is unchanged, the
one-site weight changes sign at positive level, and interactions with
sites of at most that level are unchanged. The cancellation also
applies to multi-site interactions with the same invariance.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message

variable {p : ℕ} {V : Type}

/-- Reverse exactly the part of the string inward from the last
mismatched pair, including the central spin. -/
def innerFlip (a : Bits p) : Bits p := fun i => !(prime a i)

theorem innerFlip_level (a : Bits p) : T (innerFlip a) = T a := by
  have he (t : ℕ) : T (innerFlip a) ≤ t ↔ T (prime a) ≤ t := by
    have hb (x y : Bool) : ((!x) = !y) ↔ x = y := by cases x <;> cases y <;> decide
    simp only [level_le, innerFlip, hb]
  rw [← prime_level a]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem innerFlip_twice (a : Bits p) : innerFlip (innerFlip a) = a := by
  have h : flips (p := p) (T (innerFlip a)) = flips (p := p) (T a) := by
    rw [innerFlip_level]
  funext i
  change (!(if flips (T (innerFlip a)) i = true then (innerFlip a i == false)
    else innerFlip a i)) = a i
  rw [h]
  simp only [innerFlip,prime]
  split <;> cases a i <;> rfl

theorem innerFlip_ne (a : Bits p) : innerFlip a ≠ a := by
  intro h
  have hm := congrFun h (middle p)
  simp [innerFlip,prime_middle] at hm

theorem innerFlip_weight (β : Fin p → ℝ) {a : Bits p} (ha : 0 < T a) :
    f β (innerFlip a) = -f β a := by
  unfold innerFlip
  rw [neg_weight,prime_weight β (mt (symmetric_iff a).mpr ha.ne')]

/-- The pair interaction is invariant when the flipped vertex has
the larger level, including ties. -/
theorem innerFlip_dot (γ : Fin p → ℝ) {a b : Bits p} (h : T b ≤ T a) :
    dot (Gamma γ) (innerFlip a) b = dot (Gamma γ) a b := by
  unfold innerFlip
  rw [dot_flip,dot_prime γ h,neg_neg]

/-- A positive level must propagate strictly upwards to a neighbour
unless this is one of the measured sites. -/
def propagates (R : V → V → Prop) (read : V → Prop) (z : V → Bits p) (v : V) : Prop :=
  0 < T (z v) → read v ∨ ∃ u, R v u ∧ T (z v) < T (z u)

variable [DecidableEq V]

/-- Change the path on one site. -/
def switchSite (v : V) (z : V → Bits p) : V → Bits p :=
  Function.update z v (innerFlip (z v))

theorem switchSite_twice (v : V) (z : V → Bits p) : switchSite v (switchSite v z) = z := by
  simp [switchSite,innerFlip_twice]

theorem switchSite_level (v : V) (z : V → Bits p) (u : V) :
    T (switchSite v z u) = T (z u) := by
  by_cases h : u = v
  · subst u
    simp [switchSite,innerFlip_level]
  · simp [switchSite,h]

/-- An observable times interactions can be truncated when it is
unchanged by switching any unobserved local level maximum. -/
def PeakInvariant (R : V → V → Prop) (read : V → Prop) (F : (V → Bits p) → ℂ) : Prop :=
  ∀ z v, ¬read v → 0 < T (z v) → (∀ u, R v u → T (z u) ≤ T (z v)) →
    F (switchSite v z) = F z

variable [Fintype V]

theorem switchSite_weight (β : Fin p → ℝ) (v : V) {z : V → Bits p} (h : 0 < T (z v)) :
    ∏ u, f β (switchSite v z u) = -∏ u, f β (z u) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase _ (fun u => f β (z u)) (Finset.mem_univ v)]
  have he : switchSite v z v = innerFlip (z v) := Function.update_self _ _ _
  rw [he,innerFlip_weight β h,neg_mul]
  congr 2
  exact Finset.prod_congr rfl fun u hu =>
    congrArg (f β) (Function.update_of_ne (Finset.mem_erase.mp hu).1 _ _)

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
