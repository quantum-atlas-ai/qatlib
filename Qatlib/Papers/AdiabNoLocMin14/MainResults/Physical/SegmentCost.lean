/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ChainRoutes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Endpoint control of the path resistance and the tie in equation (67)

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {n : ℕ} {i j k z : Fin n} {ψ W : Fin n → ℝ} {a E : ℝ}

namespace Segment

open SimpleGraph Canonical

/-- A uniform positive floor along a route controls every inverse edge weight. -/
theorem short (ha : 0 < a) (p : (pathGraph n).Walk i j) (ht : p.IsTrail)
    (hl : ∀ k ∈ p.support, a ≤ ψ k) :
    a^2*resistance ψ p ≤ p.length := by
  induction p with
  | nil => simp [resistance,tally_nil]
  | @cons i k j h p ih =>
    have ht' := ((Walk.isTrail_cons h p).mp ht).1
    have hl' : ∀ r ∈ p.support, a ≤ ψ r := fun r hr => hl r (by simp [hr])
    have hi := hl i (by simp)
    have hk := hl' k p.start_mem_support
    have he : a^2*(ψ i*ψ k)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv,div_le_iff₀ (mul_pos (ha.trans_le hi) (ha.trans_le hk)),one_mul,sq]
      exact mul_le_mul hi hk ha.le (ha.trans_le hi).le
    rw [resistance_step h p ht,mul_add,Walk.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add (ih ht' hl') he

/-- Multiplication by both endpoint weights leaves the larger squared amplitude. -/
theorem larger (x y : ℝ) :
    x^2*y^2 = (max x y)^2*(min x y)^2 := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h,mul_comm]
  · rw [max_eq_left h,min_eq_right h]

/-- Equation (66), with the maximum assigned to the larger endpoint. -/
theorem endpoint_charge (hs : IsSinglePeaked (pathGraph n) ψ) (hp : ∀ i, 0 < ψ i)
    (i j : Fin n) :
    traffic (routes n) ψ (i,j) ≤ (max (ψ i) (ψ j))^2*(length i j:ℝ) := by
  have he := (exists_segment i j).choose_spec
  have hb := short (lt_min (hp i) (hp j)) _ he.1.isTrail
    (fun k hk => min_endpoint hs (he.2.2 k hk))
  rw [he.2.1] at hb
  change ψ i^2 * ψ j^2 * resistance ψ (exists_segment i j).choose ≤ _
  rw [larger,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

/-- Counting a tie at both endpoints supplies a safe inequality. -/
theorem tie_bound (x y : ℝ) :
    max x y ^ 2 ≤ (if y ≤ x then x^2 else 0)+(if x ≤ y then y^2 else 0) := by
  rcases lt_trichotomy x y with h|h|h
  · rw [max_eq_right h.le,ite_eq_right h.not_ge,ite_eq_left h.le,zero_add]
  · subst y
    simp [sq_nonneg]
  · rw [max_eq_left h.le,ite_eq_right h.not_ge,ite_eq_left h.le,add_zero]

/-- With equal endpoint amplitudes of squared mass 1/2 the two terms in (67)
give one rather than one half, already on the two-site chain. -/
theorem tie :
    let x := Real.sqrt (1/2)
    max x x ^ 2 = 1/2 ∧
      (if x ≤ x then x^2 else 0)+(if x ≤ x then x^2 else 0) = 1 := by
  norm_num

/-- Relaxed endpoint charge, suitable for the outer sum even in the presence of ties. -/
theorem pair_bound (hs : IsSinglePeaked (pathGraph n) ψ) (hp : ∀ i, 0 < ψ i)
    (e : Fin n × Fin n) (i j : Fin n) :
    via (routes n) ψ e (i,j) ≤ (ψ i^2+ψ j^2)*(length i j:ℝ) := by
  have hb : max (ψ i) (ψ j)^2 ≤ ψ i^2+ψ j^2 := by
    rcases le_total (ψ i) (ψ j) with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  rw [via]
  split
  · exact (endpoint_charge hs hp i j).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  · positivity

end Segment

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
