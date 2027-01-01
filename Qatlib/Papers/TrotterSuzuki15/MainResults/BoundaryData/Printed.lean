/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Uniform
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The uniform-order condition directly in equation (17)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Order
variable {c : ℕ → ℝ} {a b X Y : ℝ}


/-- Factor the exact right hand side of (17) into the displayed
order factor, duration and rooted scale ratio. -/
theorem printed_eq (k : ℕ) (hq : 2 ≤ q) (hm : 1 ≤ m) (ht : 0 ≤ t) (he : 0 < ε) :
    eq17Bound (k+1) q m t ε =
      5^(3*(k+1))*(duration q m t * ratio q m t ε ^ rate k) := by
  have hw := zero_le_one.trans (width_ge (a := m) (by exact_mod_cast hm))
  rw [eq17Bound,← width_factor k hq (a := m) (by exact_mod_cast hm),ratio,duration,rate,
    Real.div_rpow (by positivity) he.le,Real.mul_rpow ht (by positivity),
    Real.rpow_add_of_nonneg ht (by norm_num) (by positivity),Real.rpow_one,orderRoot]
  ring

/-- With the stated envelope on local bounds the same outer
constant works in (17) on every schedule in the family once
the two dimensionless scales are at least one. -/
theorem uniform_physical (hc : ∀ k, 0 < c k) (h : Envelope c) (hq : 2 ≤ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k m : ℕ) (t ε : ℝ), 1 ≤ m → 0 < t → 0 < ε →
      1 ≤ ratio q m t ε → 1 ≤ duration q m t →
      ((scheme q k m (c k) t ε).length:ℝ) ≤ K*eq17Bound (k+1) q m t ε := by
  obtain ⟨K,hK,hb⟩ := (uniform_iff hc).mpr h
  refine ⟨K,hK,fun k m t ε hm ht he hx hy => ?_⟩
  rw [← cost_eq,printed_eq k hq hm ht.le he,← mul_assoc]
  exact hb k _ _ hx hy

/-- Conversely, one uniform multiplier even on one positive
physical parameter choice per order already implies this
specific envelope for the prescribed subdivision family. -/
theorem envelope_necessary (hc : ∀ k, 0 < c k) (hq : 2 ≤ q)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, ∃ (m : ℕ) (t ε : ℝ),
      1 ≤ m ∧ 0 < t ∧ 0 < ε ∧
      ((scheme q k m (c k) t ε).length:ℝ) ≤ K*eq17Bound (k+1) q m t ε) : Envelope c := by
  obtain ⟨K,hK,hb⟩ := h
  refine (envelope_iff hc).mpr ⟨125*K/4,by positivity,fun k => ?_⟩
  obtain ⟨m,t,ε,hm,ht,he,hn⟩ := hb k
  have hp : 0 < eq17Bound (k+1) q m t ε := by
    have hm₀ : 0 < m := hm
    unfold eq17Bound
    positivity
  have hi := (mul_le_mul_iff_left₀ hp).mp ((rounded_count k hq (hc k) hm ht.le he).1.trans hn)
  rw [coefficient,div_le_iff₀ (by positivity),show 3*(k+1) = 2*k+k+3 by omega,
    pow_add,pow_add] at hi
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 4*5^k by positivity)).mp
  exact hi.trans_eq (by ring)

end Order

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
