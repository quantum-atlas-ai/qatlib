/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Storage.Live
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A polynomial configuration budget for any three bounded counts
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Storage

open scoped Classical
open Real (sqrt pi)

open Real (sin)
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open AmplitudeReadoutRefined BHMTTh17
open Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
open Qatlib.Papers.AmpEstBrass00.MainResults.Access
open Qatlib.Foundations.PureStateMath
variable {M : ℕ}


/-- Configuration space at remaining depth k, including the data and
answer wires during a count and a separate copy for each label afterward. -/
def room (N k : ℕ) := (256 * (N+1))^(k+1)

theorem room_large (N k : ℕ) : N + 1 ≤ room N k := by
  rw [room,pow_succ]
  have hh : 1 ≤ (256*(N+1))^k := one_le_pow₀ (by omega)
  have h := Nat.mul_le_mul_right (256*(N+1)) hh
  omega

theorem room_step (N k : ℕ) (hm : M ≤ 64 * (N+1)) :
    M * (2*N + room N k) ≤ room N (k+1) := by
  have hh : 2*N + room N k ≤ 4 * room N k := by have := room_large N k; omega
  calc
    _ ≤ 64 * (N+1) * (4 * room N k) := Nat.mul_le_mul hm hh
    _ = room N (k+1) := by
      rw [show room N (k+1) = room N k * (256*(N+1)) by
        unfold room
        rw [pow_succ _ (k+1)]]
      ring

theorem code_size (N : ℕ) : room N 3 ≤ Fintype.card (Reg (4*stateBits (N+1)+32)) := by
  have hh : N+1 ≤ 2 ^ stateBits (N+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N+1)).le
  have hc : Fintype.card (Reg (4*stateBits (N+1)+32)) = 2 ^ (4*stateBits (N+1)+32) := by
    simp [Reg]
  rw [hc]
  calc
    room N 3 ≤ (256 * 2 ^ stateBits (N+1)) ^ 4 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) 4
    _ = 2 ^ (4*stateBits (N+1)+32) := by
      rw [show (256:ℕ) = 2^8 by decide,← pow_add,← pow_mul]
      congr 1
      omega

/-- Every pilot clock is linear in the input size. -/
theorem pilot_limit {N : ℕ} (hN : 0 < N) : exactCountM₀ N ≤ 64 * (N+1) := by
  have hh := (rough_grid hN).2
  have hs : sqrt N ≤ (N:ℝ)+1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) N] :
    (exactCountM₀ N:ℝ) ≤ 64 * ((N:ℝ)+1))

/-- Even the largest off-target final clock has linear size. -/
theorem final_limit (N : ℕ) (z : Rough N) : rough N z ≤ 64 * (N+1) := by
  obtain ⟨hl,hu⟩ := count_range N z.1
  have hh : exactCountRough N (estimate N z.1) ≤ (N:ℝ)+1 := by
    rw [exactCountRough,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  rw [rough,exactCountGrid,Nat.ceil_le]
  push_cast
  have hm := (min_le_left _ (exactCountRough N (estimate N z.2))).trans hh
  linarith [Nat.cast_nonneg (α:=ℝ) N]

end Qatlib.Papers.AmpEstBrass00.MainResults.Storage
