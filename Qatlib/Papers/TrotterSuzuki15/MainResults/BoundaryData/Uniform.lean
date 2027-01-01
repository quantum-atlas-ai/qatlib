/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Accuracy
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact growth condition for the printed uniform order factor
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


/-- A precise envelope on the local error constants that
would suffice to use the geometric order factor uniformly. -/
def Envelope (c : ℕ → ℝ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 2*(c k+1) ≤ (B*5^(2*k))^(2*(k+1))

/-- The printed order factor with a common external constant,
for all the integer schedules and physical scales at least one. -/
def Uniform (c : ℕ → ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
    (cost c X Y k:ℝ) ≤ K*5^(3*(k+1))*(Y*X^rate k)

/-- Taking the exact order root isolates the required
exponential growth threshold. -/
theorem envelope_iff (hc : ∀ k, 0 < c k) :
    Envelope c ↔ ∃ B : ℝ, 0 < B ∧ ∀ k, factor c k ≤ B*5^(2*k) := by
  have hh (B : ℝ) (hB : 0 < B) (k : ℕ) :
      factor c k ≤ B*5^(2*k) ↔ 2*(c k+1) ≤ (B*5^(2*k))^(2*(k+1)) := by
    rw [← pow_le_pow_iff_left₀ (zero_le_one.trans (factor_ge (hc k)))
      (by positivity) (show 2*(k+1) ≠ 0 by positivity)]
    have he : factor c k ^ (2*(k+1)) = 2*(c k+1) :=
      root_power k (by have := hc k;positivity)
    rw [he]
  exact ⟨fun ⟨B,hB,h⟩ => ⟨B,hB,fun k => (hh B hB k).mpr (h k)⟩,
    fun ⟨B,hB,h⟩ => ⟨B,hB,fun k => (hh B hB k).mp (h k)⟩⟩

/-- At the unit scales each actual candidate must already
pay for its order root and its full block. -/
theorem unit_cost (c : ℕ → ℝ) (k : ℕ) :
    factor c k * (4*5^k) ≤ (cost c 1 1 k:ℝ) := by
  rw [cost,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [blocks,Nat.cast_max,one_mul,mul_one]
  exact (Nat.le_ceil _).trans (le_max_right _ _)

/-- A necessary and sufficient condition for the uniform
version of the printed cost on this particular family.
Fixed-order validity alone does not assert this condition. -/
theorem uniform_iff (hc : ∀ k, 0 < c k) : Uniform c ↔ Envelope c := by
  rw [envelope_iff hc]
  constructor
  · rintro ⟨K,hK,h⟩
    refine ⟨125*K/4,by positivity,fun k => ?_⟩
    have hi := (unit_cost c k).trans (h k 1 1 le_rfl le_rfl)
    rw [Real.one_rpow,one_mul,mul_one,show 3*(k+1) = 2*k+k+3 by omega,pow_add,pow_add] at hi
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < 4*5^k by positivity)).mp
    exact hi.trans_eq (by ring)
  rintro ⟨B,hB,h⟩
  refine ⟨8*B/125,by positivity,fun k X Y hx hy => ?_⟩
  refine le_trans (cost_bound (hc k) hx hy).2 ?_
  have he : (8*B/125:ℝ)*5^(3*(k+1)) = 8*5^k*(B*5^(2*k)) := by
    rw [show 3*(k+1) = 2*k+k+3 by omega,pow_add,pow_add]
    ring
  rw [he,scale]
  have hX := zero_lt_one.trans_le hx
  have hY := zero_lt_one.trans_le hy
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h k) (by positivity))
    (by positivity)

end Order

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
