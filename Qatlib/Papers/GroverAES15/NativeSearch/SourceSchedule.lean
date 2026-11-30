/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverAES15.NativeSearch
public import Qatlib.Papers.GroverAES15.GroverLedger
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# The source iteration schedule for a unique marked key

Section 2 of [GrasslEtAl2015] chooses the integer part of `(π/4)√N` when
there is one solution. A Taylor remainder for sine controls the difference
between this schedule and one computed using the exact Grover angle.
The same iteration count controls the abstract oracle circuit and the
quoted AES-128 resource arithmetic.
-/

set_option autoImplicit false

open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Concepts.CipherCircuits.CipherOracle
open Qatlib.Papers.GroverAES15.KeyPredicate
open Qatlib.Papers.GroverAES15.NativeOracle
open Qatlib.Papers.GroverAES15.NativeSearch
open Qatlib.Papers.GroverAES15.GroverLedger

namespace Qatlib.Papers.GroverAES15.NativeSearch

/-- The paper's number of iterations for one marked element among `2^n` candidates. -/
noncomputable def sourceRounds (n : ℕ) : ℕ :=
  ⌊Real.pi / (4 * Real.sqrt (1 / (2 : ℝ)^n))⌋₊

/-- The formula in Section 2, expressed with the square root of the key-space size. -/
theorem source_rounds_eq (n : ℕ) :
    sourceRounds n = ⌊Real.pi / 4 * Real.sqrt ((2 : ℝ)^n)⌋₊ := by
  unfold sourceRounds
  congr 1
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  field_simp

/-- The quoted AES-128 integer ledger uses the same schedule as the counted circuit. -/
theorem source_rounds_128 : sourceRounds 128 = quotedIters128 := by
  rw [source_rounds_eq, show (128 : ℕ) = 64 * 2 from rfl, pow_mul,
    Real.sqrt_sq (by positivity)]
  exact (Nat.floor_eq_iff (by positivity)).mpr quotedIters128_floor

private theorem source_angle_success (t : ℝ) (ht : 0 < t) (hsmall : t ≤ 1/4) :
    let j := ⌊Real.pi / (4*t)⌋₊
    1 - 4*t^2 ≤ Real.sin ((2 * j + 1) * Real.arcsin t)^2 := by
  dsimp only
  let f := Real.pi / (4*t)
  let j := ⌊f⌋₊
  let y : ℝ := 2 * (j : ℝ) + 1
  let θ := Real.arcsin t
  have hθ0 : 0 ≤ θ := by
    simpa only [Real.arcsin_zero] using (Real.arcsin_le_arcsin ht.le)
  have hsin : Real.sin θ = t := Real.sin_arcsin (by linarith) (by linarith)
  have hθle : θ ≤ 2*t := by
    have h := Real.mul_le_sin hθ0 (Real.arcsin_le_pi_div_two t)
    rw [hsin] at h
    have h' : 2*θ ≤ t*Real.pi := (div_le_iff₀ Real.pi_pos).mp (by simpa only [div_mul_eq_mul_div] using h)
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le ht.le]
  have hθt : t ≤ θ := hsin ▸ Real.sin_le hθ0
  have hrem : θ - t ≤ (4/3)*t^3 := by
    have h := Real.sin_ge_sub_cube hθ0
    rw [hsin] at h
    have hh := pow_le_pow_left₀ hθ0 hθle 3
    nlinarith
  have hf : f*t = Real.pi/4 := by dsimp [f]; field_simp
  have hfl : (j:ℝ) * t ≤ Real.pi/4 := hf ▸ mul_le_mul_of_nonneg_right
    (Nat.floor_le (show 0 ≤ f by dsimp [f]; positivity)) ht.le
  have hfh : Real.pi/4 < ((j:ℝ)+1) * t := hf ▸ mul_lt_mul_of_pos_right (Nat.lt_floor_add_one f) ht
  have hylo : Real.pi/2 - t ≤ y*t := by dsimp [y]; linarith
  have hyhi : y*t ≤ Real.pi/2 + t := by dsimp [y]; linarith
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have htail : y * (θ-t) ≤ t := by
    calc
      y * (θ-t) ≤ y * ((4/3)*t^3) := mul_le_mul_of_nonneg_left hrem hy
      _ = (y*t)*((4/3)*t^2) := by ring
      _ ≤ (9/4)*((4/3)*t^2) := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
      _ ≤ t := by nlinarith [mul_le_mul_of_nonneg_left hsmall ht.le]
  let e := y*θ - Real.pi/2
  have hep : y*θ = e+Real.pi/2 := by dsimp [e]; ring
  have herr : |e| ≤ 2*t := abs_le.mpr ⟨by
    dsimp [e]
    linarith [mul_nonneg hy (sub_nonneg.mpr hθt)], by
    dsimp [e]
    linarith⟩
  have habs : |Real.sin e| ≤ 2*t := Real.abs_sin_le_abs.trans herr
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hsq
  change 1 - 4*t^2 ≤ Real.sin (y*θ)^2
  rw [hep, Real.sin_add_pi_div_two]
  nlinarith [Real.sin_sq_add_cos_sq e]

/-- The abstract oracle circuit at the source iteration count, with its existing workspace lift. -/
noncomputable def sourceScheduleProgram (n r : ℕ) : Circuit (Whole (Reg n) (Fin r × Fin 128)) :=
  workCircuit (PreparedGroverCircuit n (sourceRounds n))

/-- For one matching key and `n≥4`, the actual abstract search word at the paper's iteration
count succeeds with probability at least `1-4/2^n`. The word uses exactly that many transcript
oracle calls and one more macro gate than calls. The oracle is supplied as an abstract circuit
interface. -/
theorem source_schedule_success_and_counts {n r : ℕ} (hn : 4 ≤ n)
    (enc : Reg n → Block → Block) (texts ciphertexts : Fin r → Block)
    (hm : (marked enc texts ciphertexts).card = 1) :
    let C := sourceScheduleProgram n r
    let ψ := Run (oracleMatrix (transcript enc texts) (target ciphertexts)) C (initial n r)
    1 - 4 / (2:ℝ)^n ≤ MeasureProb ψ (successEvent enc texts ciphertexts) ∧
    QueryCount C = sourceRounds n ∧ GateCount C = sourceRounds n + 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold sourceScheduleProgram initial
    rw [run_workCircuit, run_ideal, successEvent, measure_embed]
    let t := Real.sqrt (1/(2:ℝ)^n)
    have ht : 0 < t := by dsimp [t]; positivity
    have ht2 : t^2 = 1/(2:ℝ)^n := Real.sq_sqrt (by positivity)
    have hlarge : (16:ℝ) ≤ (2:ℝ)^n := by
      have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn
      norm_num at h
      exact h
    have hsmall : t ≤ 1/4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith⟩
    have hs : Real.sin (Real.arcsin t) = t := Real.sin_arcsin (by linarith) (by linarith)
    have hc : Real.cos (Real.arcsin t) ≠ 0 := by
      rw [Real.cos_arcsin]
      exact (Real.sqrt_pos.2 (by nlinarith [mul_le_mul_of_nonneg_left hsmall ht.le])).ne'
    have hmass : Real.sin (Real.arcsin t)^2 = (↑(marked enc texts ciphertexts).card : ℝ) / Fintype.card (Reg n) := by
      rw [hs, ht2, hm, card_reg]
      norm_num
    have hs0 : Real.sin (Real.arcsin t) ≠ 0 := by rw [hs]; exact ht.ne'
    rw [measureProb_groverState Fintype.card_pos _ _ hmass hs0 hc]
    have h := source_angle_success t ht hsmall
    change 1 - 4*t^2 ≤ Real.sin ((2*(sourceRounds n : ℝ)+1)*Real.arcsin t)^2 at h
    rw [ht2] at h
    convert h using 1
    ring
  · rw [sourceScheduleProgram, workCircuit_queries, queryCount_preparedGroverCircuit]
  · rw [sourceScheduleProgram, workCircuit_macros, gateCount_preparedGroverCircuit]

end Qatlib.Papers.GroverAES15.NativeSearch
