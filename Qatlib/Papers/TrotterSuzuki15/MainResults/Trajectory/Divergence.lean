/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.FactorialGrowth
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of the source commutator series for the sextic oscillator
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]

namespace Fock
open WithLp


/-- The inverse factorial estimate in the form used to compare
the even terms of (12) to a divergent sequence. -/
theorem scaled_factorial {n : ℕ} (hn : 0 < n) :
    1 ≤ (3/(n:ℝ))^n * n.factorial := by
  have h := weight_one_le hn
  rw [weight,one_pow,div_le_iff₀ (by positivity)] at h
  exact h

/-- A scalar identity separating the rate factor from the factorial
growth. It is valid for every positive duration scale. -/
theorem cancel_factor (a x : ℝ) (ha : 0 < a) (n : ℕ) :
    weight ((a^2)⁻¹) n * ((x*a)^(2*n) * ((n.factorial:ℝ)^3/16)) =
      (x^n * n.factorial)^2 / 16 := by
  rw [weight,inv_pow,← pow_mul,mul_pow x a,Nat.mul_comm 2 n,pow_mul x]
  field_simp

/-- For sufficiently high even degrees the product of the source
rate with a sequence tending to zero is still bounded away from zero. -/
theorem VacuumBound.nondecay {b : ℕ → ℝ} (h : VacuumBound b)
    {N n : ℕ} (hN : 0 < N) (hn : N ≤ 2*n) {d : ℝ} (hd : 0 < d) :
    1/16 ≤ weight ((((N:ℝ)*N*d)^2)⁻¹) n * rate N d b (2*n) := by
  have hn' : 0 < n := by omega
  have he : factor N (2*n) * N * d = 3/(n:ℝ) * ((N:ℝ)*N*d) := by
    rw [factor,ite_eq_right (Nat.not_lt_of_le hn),Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  rw [rate,he]
  calc
    _ ≤ ((3/(n:ℝ))^n * n.factorial)^2 / 16 := by
      exact div_le_div_of_nonneg_right (one_le_pow₀ (scaled_factorial hn')) (by norm_num)
    _ = weight ((((N:ℝ)*N*d)^2)⁻¹) n *
      ((3/(n:ℝ)*((N:ℝ)*N*d))^(2*n) * ((n.factorial:ℝ)^3/16)) := by
      rw [cancel_factor _ _ (by positivity)]
    _ ≤ _ := by
      have hw := weight_nn (by positivity : 0 ≤ (((N:ℝ)*N*d)^2)⁻¹) n
      gcongr
      exact h.lower n

/-- The series in (12) diverges at every positive step length on the
sextic vacuum. The obstruction uses a subsequence of its actual even
terms and holds regardless of all nonzero-time measurements. -/
theorem VacuumBound.not_summable {b : ℕ → ℝ} (h : VacuumBound b)
    (p : ℕ) {N : ℕ} (hN : 0 < N) {d : ℝ} (hd : 0 < d) :
    ¬ Summable (fun i : ℕ => rate N d b (2*p+i)) := by
  intro hs
  have ht := (hs.comp_injective (i := fun n : ℕ => 2*n)
    (by intro i j he; change 2*i = 2*j at he; omega)).tendsto_atTop_zero
  have hw := (weight_zero ((((N:ℝ)*N*d)^2)⁻¹)).comp
    (tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n => p+n) (by intro; omega)
      tendsto_id)
  have hu := hw.mul ht
  rw [mul_zero] at hu
  have hn : (1:ℝ)/16 ≤ 0 := by
    apply ge_of_tendsto hu
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [Function.comp_apply,← Nat.mul_add]
    exact h.nondecay hN (by omega) hd
  norm_num at hn

/-- The same failure holds for the unmodified summands of (4),
for all positive segment counts and positive physical durations. -/
theorem VacuumBound.source_diverges {b : ℕ → ℝ} (h : VacuumBound b)
    (p : ℕ) {N r : ℕ} (hN : 0 < N) (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    ¬ Summable (fun i : ℕ => (factor N (2*p+i)*N/r)^(2*p+i) *
      t^(2*p+i+1) * b (2*p+i)) := by
  intro hs
  apply h.not_summable p hN (d := t/r) (by positivity)
  refine (hs.mul_right t⁻¹).congr fun i => ?_
  rw [rate,pow_succ t,show factor N (2*p+i)*N*(t/r) = factor N (2*p+i)*N/r*t by ring,
    mul_pow (factor N (2*p+i)*N/r)]
  field_simp

end Fock

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
