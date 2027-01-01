/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer98.MainResults.Guard.Reading
public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Sharpness.History
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The original integer conclusion and a distinct sufficient rule for the sharper radius
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Guard

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive


open Qatlib.Papers.QSearchBoyer96.MainResults.Table

/-- The event is measured using the actual final clock and both compiled
data-lookup words. Its first component is stronger than a half-unit bound. -/
def certificate {b : ℕ} (hN : 0 < N) (v : BitVec b) (t : ℕ) (c : ℝ) :=
  Finset.univ.filter fun p : Record N c =>
    |estimate N p.2 - t| < radiusAt c t ∧
      rounded N p.2 = t ∧ (readsIn hN v c p:ℝ) < 10*c*sqrt N*sqrt t

/-- On positive counts the corrected precision certifies the strict
radius, the rounded answer, and the lookup budget simultaneously. -/
theorem corrected {b : ℕ} (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b)
    (ht : 0 < (hits T v).card) {c : ℝ} (hc : 14 ≤ c) :
    (8/pi^2)^2 ≤ ∑ p ∈ certificate hN v (hits T v).card c,
      (distribution hN T v c).prob p := by
  refine (near_mass hN T v c).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => (distribution hN T v c).nonneg _))
  intro p hp
  obtain ⟨hz,hw⟩ := Finset.mem_sigma.mp hp
  have hn : (hits T v).card ≤ N :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have he := guarded N c hN ht hn (by linarith) hz hw
  have ha := second_pass_error_lt_half hc
    (by exact_mod_cast ht : (1:ℝ) ≤ (hits T v).card)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,
    count_round_eq_of_error_lt_half rfl (he.trans ha),?_⟩
  rw [reads_in,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [charged N c hN ht hn hc hz]

/-- Precisely locate the qualification in the printed calculation. On
the original choice, both labels can be near, be physically attainable
and give the correct integer while exceeding the simplified radius. -/
theorem distinction :
    ∃ (T : Fin 1331133 → BitVec 1) (p : Pair 1331133 14),
      (hits T 1).card = 67 ∧
      0 < (clock (by decide) T 1 (start 1331133 14)).prob p.1 *
        (clock (by decide) T 1 (sizes 1331133 14 p.1).2).prob p.2 ∧
      p ∈ pairClose 1331133 67 14 ∧
      radiusAt 14 67 < |estimate 1331133 p.2 - 67| ∧
      |estimate 1331133 p.2 - 67| < 1/2 ∧ rounded 1331133 p.2 = 67 := by
  obtain ⟨S,p,hs,hp,hc,hr,he,hi⟩ := Sharpness.attained
  let T : Fin 1331133 → BitVec 1 := fun i => if i ∈ S then 1 else 0
  have hh : hits T 1 = S := by
    ext i
    rw [member]
    by_cases h : i ∈ S <;> simp [T,h]
  refine ⟨T,p,hh.symm ▸ hs,?_,hc,?_,he,hi⟩
  · rw [clock_eq,clock_eq,hh]
    exact hp
  · simpa only [radiusAt,Nat.cast_ofNat] using hr

end Qatlib.Papers.QSearchBoyer98.MainResults.Guard
