/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverSearch97.MainResults.DiffusionDecomposition
public import Qatlib.Papers.GroverSearch97.MainResults.LocalBitReadout
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.SearchCircuit
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Column support and serial cost of the Walsh transform in Grover search

Section 5 of [Grover1997] describes locality using a constant bound on column
support. The full Walsh matrix has no zero entries. Its bit-by-bit realization
uses local gates, and the distinction matters when counting serial gates in
the search word. The bounds below concern this particular implementation.
-/

set_option autoImplicit false

namespace Qatlib.Papers.GroverSearch97.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open scoped Classical

/-- Every column of the full `n`-wire Walsh transform has exactly `2^n` nonzero entries. -/
theorem walsh_column_support (n : ℕ) (z : Reg n) :
    (Finset.univ.filter fun y => HadamardN n y z ≠ 0).card = 2 ^ n := by
  have h (y : Reg n) : HadamardN n y z ≠ 0 := by
    rw [DiffusionDecomposition.source_hadamardN_entry]
    refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero ?_)) (Finset.prod_ne_zero_iff.mpr ?_)
    · exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    · intro i _
      split <;> norm_num
  simp [h]

/-- There is no dimension-independent column-support bound on the matrix
`W` itself. The identity `D = W R W` is unaffected. -/
theorem walsh_support_unbounded (B : ℕ) :
    ∃ n, ∀ z : Reg n, B < (Finset.univ.filter fun y => HadamardN n y z ≠ 0).card := by
  exact ⟨B, fun z => by rw [walsh_column_support]; exact Nat.lt_two_pow_self⟩

/-- The answer-bit preparation adds two gates. Every iteration still contains two
full sets of `n` single-wire Hadamards and the local zero-state reflection. -/
theorem serial_gate_count (n k : ℕ) :
    GateCount (localBitSearch n k) = 2 + ((2 * k + 1) * n + k * localReflectionCost n) := by
  rw [localBitSearch, gateCount_append, gateCount_liftCircuit,
    (Qatlib.Papers.GroverSearch96.MainResults.local_grover_actual_state_and_cost
      n k ∅).2.2.1]
  rfl

/-- Every scheduled readout of the actual bit-query word is bounded by
`(2k + 1)²/N`. This estimate does not require stopping before the first peak. -/
theorem local_bit_success_upper (n k : ℕ) (hn : 0 < n) (w : Reg n) :
    MeasureProb (Run (localMembershipOracle n w) (localBitSearch n k) (localBitInput n))
      (localBitReadout n w) ≤ (2 * (k : ℝ) + 1) ^ 2 / 2 ^ n := by
  have hp : ({w} : Finset (Reg n)).card < Fintype.card (Reg n) := by
    rw [Finset.card_singleton, card_reg]
    exact one_lt_pow₀ (by decide) hn.ne'
  obtain ⟨θ, h0, hπ, hd, _⟩ := search_principal_angle {w} (by simp) hp
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (x := θ) ⟨by linarith [Real.pi_pos], hπ⟩
  rw [local_bit_search_readout,
    measureProb_groverState Fintype.card_pos _ θ hd hs.ne' hc.ne']
  have h := Real.abs_sin_sum_le (Finset.range (2 * k + 1)) (fun _ => θ)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  have hb := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h
  rw [sq_abs, mul_pow, sq_abs, hd, Finset.card_singleton, card_reg, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat, ← mul_div_assoc, mul_one] at hb
  exact hb

/-- Reaching probability one half with the compiled word requires at least
`n * √(N/2)` serial gates. The oracle-query count and the three matrix factors
in a diffusion macro use different units. -/
theorem half_success_serial_cost (n k : ℕ) (hn : 0 < n) (w : Reg n)
    (hs : 1 / 2 ≤ MeasureProb (Run (localMembershipOracle n w) (localBitSearch n k)
      (localBitInput n)) (localBitReadout n w)) :
    (n : ℝ) * Real.sqrt ((2 : ℝ) ^ n / 2) ≤ GateCount (localBitSearch n k) := by
  have hb := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mp
    (hs.trans (local_bit_success_upper n k hn w))
  have hr : Real.sqrt ((2 : ℝ) ^ n / 2) ≤ 2 * k + 1 := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    linarith
  rw [serial_gate_count]
  push_cast
  apply (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n)).trans
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (localReflectionCost n))]

/-- No constant multiple of `√N` bounds the serial gate count of this compilation
at success probability one half. This says nothing about alternative circuits
or the depth of a parallel layer. -/
theorem serial_cost_exceeds_sqrt (C : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∀ (k : ℕ) (w : Reg n),
      1 / 2 ≤ MeasureProb (Run (localMembershipOracle n w) (localBitSearch n k)
        (localBitInput n)) (localBitReadout n w) →
      C * Real.sqrt (2 ^ n : ℝ) < GateCount (localBitSearch n k) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C * Real.sqrt 2))
  have hpos : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  refine ⟨n, hpos, fun k w h => ?_⟩
  apply lt_of_lt_of_le _ (half_success_serial_cost n k hpos w h)
  rw [Real.sqrt_div (by positivity), ← mul_div_assoc, mul_comm (n : ℝ), mul_div_assoc, mul_comm _ ((n : ℝ) / Real.sqrt 2)]
  exact mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mpr
    ((le_max_right _ _).trans_lt hn)) (by positivity)

end Qatlib.Papers.GroverSearch97.MainResults
