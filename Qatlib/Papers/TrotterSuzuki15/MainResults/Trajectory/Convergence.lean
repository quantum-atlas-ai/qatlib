/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Absolute convergence of the physical source series
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- A factorial majorant for one source term under a geometric bound
on the nested commutator measurements. Both branches of f_j enter. -/
theorem rate_le_weight (N : ℕ) {j : ℕ} {d D C : ℝ} {b : ℕ → ℝ} (hj : 0 < j)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hC : 0 ≤ C) (hb : b j ≤ D^j * C) :
    rate N d b j ≤ weight (6*N*N*d*D) j * C := by
  have hf := factor_nn N j
  have hJ : (0 : ℝ) < j := by positivity
  have he : factor N j * N * d * D ≤ 6*N*N*d*D/j := by
    refine le_trans (b := 6*N/j*N*d*D) ?_ (le_of_eq (by ring))
    gcongr
    exact factor_fraction N hj
  calc
    _ ≤ (factor N j * N * d)^j * (D^j * C) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (factor N j * N * d * D)^j * C := by rw [← mul_assoc,← mul_pow]
    _ ≤ (6*N*N*d*D/j)^j * C := by gcongr
    _ ≤ weight (6*N*N*d*D) j * C := by
      rw [div_pow,weight]
      apply mul_le_mul_of_nonneg_right _ hC
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le_pow j

/-- In finite dimensions the actual trajectory series is summable for
every finite segment duration, without a small-time restriction. -/
theorem rate_summable (hs : List (Matrix I I ℂ)) (v : Space I) (t : ℝ)
    (hskew : ∀ X ∈ hs, Xᴴ = -X) (N : ℕ) {q : ℕ} (hq : 0 < q) {d : ℝ} (hd : 0 ≤ d) :
    Summable fun i : ℕ => rate N d (beta hs v t) (q+i) := by
  let M := suzukiMass hs
  let x := 6*N*N*d*(2*M)
  have hm : 0 ≤ M := general_trotter_mass_nonneg hs
  have hw : Summable (weight x) := by
    simpa only [smul_eq_mul,inv_mul_eq_div,weight] using!
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).summable
  have hs' : Summable fun i : ℕ => weight x (q+i) * (M * ‖v‖) :=
    (hw.mul_right _).comp_injective (i := fun i : ℕ => q+i) (by intro a b h; exact Nat.add_left_cancel h)
  exact Summable.of_nonneg_of_le (fun i => rate_nn N hd (beta_nn hs v t) _)
    (fun i => rate_le_weight N (by omega) hd (by positivity) (by positivity)
      (beta_growth hs v t hskew (q+i))) hs'

/-- The actual series of Eq. (4) converges, so the accuracy hypothesis
cannot be satisfied by assigning zero to a divergent infinite sum. -/
theorem budget_summable (hs : List (Matrix I I ℂ)) (v : Space I) {t : ℝ} (ht : 0 ≤ t)
    (hskew : ∀ X ∈ hs, Xᴴ = -X) (N r : ℕ) {q : ℕ} (hq : 0 < q) :
    Summable fun i : ℕ => (factor N (q+i) * N / r)^(q+i) * t^(q+i+1) * beta hs v t (q+i) := by
  have h := (rate_summable hs v t hskew N hq (d := t/r) (by positivity)).mul_right t
  refine h.congr fun i => ?_
  rw [rate,pow_succ t,show factor N (q+i)*N*(t/r) = factor N (q+i)*N/r*t by ring,mul_pow]
  ring

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
