/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Access
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Subenergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cauchy–Schwarz along a superlevel path

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


/-- One edge joined to a tail of length k. -/
theorem extend_bound (a b u v k : ℝ) (hk : 0 ≤ k) (ha : a^2 ≤ u) (hb : b^2 ≤ k*v)
    (hv : 0 ≤ v) : (a+b)^2 ≤ (k+1)*(u+v) := by
  have hm : 2*a*b ≤ k*a^2+v := by
    rcases hk.eq_or_lt with h | h
    · subst k
      have e : b = 0 := by nlinarith
      simpa [e]
    apply le_of_mul_le_mul_left _ h
    nlinarith [sq_nonneg (k*a-b)]
  nlinarith [mul_le_mul_of_nonneg_left ha hk]

omit [Fintype V] in
/-- The squared endpoint difference is at most path length times internal energy.
No repeated vertex, hence no repeated charge for a traversed edge, is allowed. -/
theorem route_energy (hp : ∀ i, 0 < ψ i) (f : V → ℝ)
    (p : G.Walk x y) (hs : p.IsPath) (ha : 0 ≤ a) (hv : ∀ i ∈ p.support, a ≤ ψ i) :
    (a*(f x-f y))^2 ≤ (p.length:ℝ)*internal G ψ f p.support.toFinset := by
  induction p with
  | nil => simp
  | @cons x z y hxz p ih =>
    rw [SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_cons,List.nodup_cons] at hs
    have hvt : ∀ i ∈ p.support, a ≤ ψ i :=
      fun i hi => hv i (by simp [hi])
    have hs' := (SimpleGraph.Walk.isPath_def p).mpr hs.2
    have hz : z ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
    have hx : x ∉ p.support.toFinset := by simpa only [List.mem_toFinset] using hs.1
    have hi : a ≤ ψ x := hv x (by simp)
    have hj := hvt z p.start_mem_support
    have he : (a*(f x-f z))^2 ≤ costEdge G ψ f x z := by
      rw [costEdge,edge,ite_eq_left hxz,mul_pow,sq a]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hi hj ha (hp x).le) (sq_nonneg _)
    have ht := extend_bound _ _ _ _ _ (Nat.cast_nonneg p.length)
      he (ih hs' hvt) (internal_nonneg hp f _)
    rw [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one,SimpleGraph.Walk.support_cons,
      List.toFinset_cons,show a*(f x-f y) = a*(f x-f z)+a*(f z-f y) by ring]
    exact ht.trans (mul_le_mul_of_nonneg_left (prepend_edge hp f hx hz) (by positivity))

/-- One peak controls each individual mass term with a factor of at most |V|−1. -/
theorem peak_difference (hp : ∀ i, 0 < ψ i) (hs : IsSinglePeaked G ψ)
    (hz : IsLocalMax G ψ z) (f : V → ℝ) (x : V) :
    ψ x^2*(f x-f z)^2 ≤ ((Fintype.card V:ℝ)-1)*edgeForm G ψ f := by
  obtain ⟨p,hp',hs'⟩ := to_peak hs hz x
  have hl : (p.length:ℝ)+1 ≤ Fintype.card V := by exact_mod_cast hp'.length_lt
  rw [← mul_pow]
  refine (route_energy hp f p hp' (hp x).le hs').trans ?_
  exact mul_le_mul (by linarith) (internal_le hp _ _) (internal_nonneg hp _ _) (by linarith)

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
