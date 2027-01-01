/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection.Budget

@[expose] public section

/-!
# A shorter integer budget from the bit length of the grid size

The sample count is computed entirely on natural numbers. The real
logarithm appears only in its proof.
-/

set_option autoImplicit false

namespace Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection

variable {m n p N k s : ℕ}

/-- Repetitions sufficient for bounded-observation concentration, using
the binary length of twice the row count times the confidence parameter. -/
def samples (m p N k s : ℕ) :=
  1 + 5*k^2*m^2*(Nat.log2 (2*s*(N+1)^(2*p)) + 1)

/-- Total executions of the shorter sweep. -/
def calls (m n p k s : ℕ) :=
  let N := subdivisions m n p k
  (N+1)^(2*p) * samples m p N k s

/-- A nonempty record is produced even if there are no clauses. -/
theorem samples_pos (m p N k s : ℕ) : 0 < samples m p N k s := by
  unfold samples
  positivity

/-- The natural logarithm of a positive integer does not exceed its bit length. -/
theorem log_le_bits {x : ℕ} (hx : 0 < x) : Real.log x ≤ (x.log2 : ℝ) + 1 := by
  have h : (x : ℝ) ≤ (2:ℝ)^(x.log2+1) := by exact_mod_cast Nat.lt_log2_self.le
  refine (Real.log_le_log (by positivity) h).trans ?_
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
  exact mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

/-- The integer budget pays for all rows at inverse tolerance k and
inverse failure probability s. No positive width assumption is needed. -/
theorem bit_budget (m p N : ℕ) (hk : 0 < k) (hs : 0 < s) :
    (m : ℝ)^2 * Real.log (2*s*((N+1 : ℕ) : ℝ)^(2*p)) ≤
      2*samples m p N k s * (1/(3*k : ℝ))^2 := by
  have hx : (0:ℕ) < 2*s*(N+1)^(2*p) := by positivity
  rw [show (2:ℝ)*s*((N+1 : ℕ) : ℝ)^(2*p) = ((2*s*(N+1)^(2*p) : ℕ) : ℝ) by push_cast; rfl]
  refine (mul_le_mul_of_nonneg_left (log_le_bits hx) (sq_nonneg _)).trans ?_
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),samples]
  push_cast
  linarith only [show (0:ℝ) ≤ (k:ℝ)^2 * m^2 * (Nat.log2 (2*s*(N+1)^(2*p)) + 1) by positivity]

/-- Exact count of the independently prepared circuits in the shorter sweep. -/
theorem calls_eq (m n p k s : ℕ) :
    let N := subdivisions m n p k
    let r := samples m p N k s
    Fintype.card (Row p N × Fin r) = calls m n p k s := by
  intro N r
  exact sweep_size

/-- A polynomial envelope in the two problem sizes at fixed depth. The
actual per-row cost in `samples` grows only with the bit length of the row count. -/
theorem calls_bound (m n p k : ℕ) (hs : 0 < s) :
    calls m n p k s ≤
      (2+24*m*p*(n+2*m)*k)^(4*p) * (1+15*k^2*m^2*s) := by
  let N := subdivisions m n p k
  let g := (N+1)^(2*p)
  have hg : 1 ≤ g := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hs' : 1 ≤ s*g := Nat.mul_pos hs hg
  have hl : Nat.log2 (2*s*g) + 1 ≤ 3*s*g := by
    rw [show 3*s*g = 2*s*g+s*g by ring]
    exact Nat.add_le_add (Nat.log2_le_self _) hs'
  have he : (2+24*m*p*(n+2*m)*k)^(4*p) = g*g := by
    rw [show 2+24*m*p*(n+2*m)*k = N+1 by unfold N subdivisions; omega,
      show 4*p = 2*p+2*p by omega,pow_add]
  rw [he]
  change g*(1+5*k^2*m^2*(Nat.log2 (2*s*g)+1)) ≤ g*g*(1+15*k^2*m^2*s)
  calc
    _ ≤ g*(g+5*k^2*m^2*(3*s*g)) := Nat.mul_le_mul_left _ (Nat.add_le_add hg
      (Nat.mul_le_mul_left _ hl))
    _ = _ := by ring

end Qatlib.Papers.QAOAOrig14.MainResults.Sampling.Selection
