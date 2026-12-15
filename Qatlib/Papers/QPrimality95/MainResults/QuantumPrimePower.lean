/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QPrimality95.MainResults.PrimePowerFactorization
public import Qatlib.Concepts.Algebraic.Fourier.PeriodSampling.OrderRecovery.ContinuedFractionOrderConsumers

@[expose] public section

/-!
# Verified quantum prime-power extraction

Appendix B of arXiv:quant-ph/9508005v3 extracts a prime factor from a
recovered order by a gcd quotient. This implementation consumes two actual
modular-order clock readouts, uses the continued-fraction pair decoder,
and returns only a checked nontrivial divisor. The clock's exact query
and gate counts are recorded in the circuit model used here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators
open Qatlib.Concepts.PeriodSampling.OrderRecovery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PrimalityCerts.PrimePowerOrder

noncomputable section

namespace Qatlib.Papers.QPrimality95.MainResults.QuantumPrimePower

/-- Appendix B's quotient, accepted only when it is a nontrivial factor. -/
def checkedQuotient (N r : ℕ) : Option ℕ :=
  let d := N / Nat.gcd N r
  if 1 < d ∧ d < N ∧ d ∣ N then some d else none

/-- Decode two clock readouts and apply the checked gcd quotient. -/
def extract (N M : ℕ) [NeZero N] (a : (ZMod N)ˣ) (yz : Fin M × Fin M) : Option ℕ :=
  (cfPairLCMOrderDecode N M a yz).1.bind (checkedQuotient N)

/-- Any returned value is a proper divisor, even for inaccurate clock labels. -/
theorem extract_sound (N M : ℕ) [NeZero N] (a : (ZMod N)ˣ) (yz : Fin M × Fin M) (d : ℕ)
    (hd : extract N M a yz = some d) : 1 < d ∧ d < N ∧ d ∣ N := by
  cases h : (cfPairLCMOrderDecode N M a yz).1 with
  | none => simp [extract, h] at hd
  | some r =>
    have he : checkedQuotient N r = some d := by simpa [extract, h] using hd
    dsimp only [checkedQuotient] at he
    split at he
    · rename_i hp
      cases he
      exact hp
    · contradiction

/-- The probability of extracting a specified factor from the two independent quantum runs. -/
def extractionMass (N M : ℕ) [NeZero N] (a : (ZMod N)ˣ) (hM : 0 < M) (d : ℕ) : ℝ :=
  ∑ yz ∈ Finset.univ.filter (fun yz : Fin M × Fin M => extract N M a yz = some d),
    (modularOrderLaw N M a hM).prob yz.1 * (modularOrderLaw N M a hM).prob yz.2

private theorem prime_lt_power (p n : ℕ) (hp : p.Prime) (hn : 2 ≤ n) : p < p ^ n := by
  calc
    p = p ^ 1 := (pow_one p).symm
    _ < p ^ n := pow_lt_pow_right₀ hp.one_lt (by omega)

/-- Any good unit has at least the pair-decoder's exact-order probability of yielding the
prime factor under the actual modular-order Born law. -/
theorem extraction_mass_of_good_unit (p n M : ℕ) [NeZero (p ^ n)] (hp : p.Prime)
    (hn : 2 ≤ n) (hM : 0 < M) (hclock : 2 * (p ^ n) ^ 2 < M)
    (a : (ZMod (p ^ n))ˣ) (ha : p ^ (n - 1) ∣ orderOf a) :
    (8 / Real.pi ^ 2) ^ 2 / 4 ≤ extractionMass (p ^ n) M a hM p := by
  have hN := hp.one_lt.trans (prime_lt_power p n hp hn)
  have hq : 1 < p ^ (n - 1) := one_lt_pow₀ hp.one_lt (by omega)
  have hr := hq.trans_le (Nat.le_of_dvd (modular_order_pos (p ^ n) a) ha)
  have hgood := (continued_fraction_actual_fresh_order_probability_and_factor_soundness
    (p ^ n) M a hM hN hr hclock).1
  apply hgood.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro yz hyz
    have he := (Finset.mem_filter.mp hyz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hdiv : p ∣ p ^ n := dvd_pow_self p (by omega)
    simp [extract, he, checkedQuotient, prime_power_gcd p n hp (by omega) a ha,
      hp.one_lt, prime_lt_power p n hp hn, hdiv]
  · intro yz _ _
    exact mul_nonneg ((modularOrderLaw (p ^ n) M a hM).nonneg yz.1)
      ((modularOrderLaw (p ^ n) M a hM).nonneg yz.2)

/-- For a uniformly chosen unit modulo an odd prime power, a two-clock trial returns the
underlying prime with probability at least two thirds of the pair-decoder bound. -/
theorem uniform_extraction_mass (p n M : ℕ) [NeZero (p ^ n)] (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 2 ≤ n) (hM : 0 < M) (hclock : 2 * (p ^ n) ^ 2 < M) :
    (2 : ℝ) / 3 * ((8 / Real.pi ^ 2) ^ 2 / 4) ≤
      (∑ a : (ZMod (p ^ n))ˣ, extractionMass (p ^ n) M a hM p) /
        (Fintype.card (ZMod (p ^ n))ˣ : ℝ) := by
  classical
  let good := Finset.univ.filter (fun a : (ZMod (p ^ n))ˣ => p ^ (n - 1) ∣ orderOf a)
  let c : ℝ := (8 / Real.pi ^ 2) ^ 2 / 4
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have havg := Qatlib.Papers.QPrimality95.MainResults.average_success_ge
    (fun a => extractionMass (p ^ n) M a hM p) good c hc
    (fun a => Finset.sum_nonneg (fun yz _ => mul_nonneg
      ((modularOrderLaw (p ^ n) M a hM).nonneg yz.1)
      ((modularOrderLaw (p ^ n) M a hM).nonneg yz.2)))
    (fun a ha => extraction_mass_of_good_unit p n M hp hn hM hclock a (Finset.mem_filter.mp ha).2)
  have hfracQ : (2 : ℚ) / 3 ≤ (good.card : ℚ) / (Fintype.card (ZMod (p ^ n))ˣ : ℚ) := by
    have hf := prime_power_probability p n hp hp2 hn
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card] at hf
    exact hf
  have hfrac : (2 : ℝ) / 3 ≤ (good.card : ℝ) / (Fintype.card (ZMod (p ^ n))ˣ : ℝ) := by
    have hf := (Rat.cast_le (K := ℝ)).mpr hfracQ
    push_cast at hf
    exact hf
  calc
    _ ≤ ((good.card : ℝ) / (Fintype.card (ZMod (p ^ n))ˣ : ℝ)) * c :=
      mul_le_mul_of_nonneg_right hfrac hc
    _ = c * (good.card : ℝ) / (Fintype.card (ZMod (p ^ n))ˣ : ℝ) := by ring
    _ ≤ _ := havg

/-- Exact aggregate query and fixed-gate charges for the two fresh clock circuits.
The continuation's classical decoding is accounted separately. -/
theorem two_clock_cost (N M : ℕ) [NeZero N] (a : (ZMod N)ˣ) (hM : 0 < M) :
    2 * QueryCount (modularOrderCircuit N M a) = 2 * (M * (M - 1) / 2) ∧
    2 * GateCount (modularOrderCircuit N M a) = 2 * (M * (M - 1) + 2) := by
  have h := modularOrderLoop_counts N M (modularLast M hM)
  rw [modularOrderCircuit, dite_eq_left hM]
  simp only [queryCount_append, queryCount_gate, queryCount_nil,
    gateCount_append, gateCount_gate, gateCount_nil, h.1, h.2]
  omega

end Qatlib.Papers.QPrimality95.MainResults.QuantumPrimePower
