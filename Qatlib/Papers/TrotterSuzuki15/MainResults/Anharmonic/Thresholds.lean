/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Asymptotic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp fixed-order thresholds for the charged list
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open UniformSpace (Completion)
open Coupled.Schrodinger
variable {q k m r : ℕ} {s t ε δ : ℝ} {U : ℝ → Gate (Hilbert 1)} {z : Hilbert 1}


open SourceTermCount
variable {C b : ℝ}

/-- Any exponent strictly above the fixed-order level exponent
dominates the actual number of pulses. -/
theorem below (hq : 2 ≤ q) (hC : 0 < C) (ht : 0 ≤ t)
    (he : 0 < ε) (hb : exponent q k < b) :
    Tendsto (fun m : ℕ => ((scheme q k m C t ε).length:ℝ)/(m:ℝ)^b) atTop (𝓝 0) := by
  have hh := (leading_limit k hq hC ht he).mul (decay (sub_pos.mpr hb))
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hn : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [neg_sub,Real.rpow_sub hn]
  field_simp

/-- At fixed positive time the threshold is sharp for the
uncompressed list. The assertion has no implication about the
minimum length among alternative words. -/
theorem below_iff (hq : 2 ≤ q) (hC : 0 < C) (ht : 0 < t) (he : 0 < ε) :
    Tendsto (fun m : ℕ => ((scheme q k m C t ε).length:ℝ)/(m:ℝ)^b) atTop (𝓝 0) ↔
      exponent q k < b := by
  refine ⟨fun hh => ?_,below hq hC ht.le he⟩
  by_contra! hle
  have hp : 0 < leading k C t ε := by
    have hh' := coefficient_pos k hC
    unfold leading
    positivity
  have he' := hh.eventually (gt_mem_nhds hp)
  obtain ⟨m,hm,hv⟩ := ((eventually_ge_atTop (1:ℕ)).and he').exists
  have hn : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hn
  exact (show ((scheme q k m C t ε).length:ℝ)/(m:ℝ)^b < leading k C t ε from hv).not_ge
    ((le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hle) hp.le).trans
        (factored_count k hq hC hm ht.le he).1))

/-- For q between three and five, the exponent is below one
exactly when q < (6−q)p, where p=k+1. -/
theorem linear_iff (q k : ℕ) :
    exponent q k < 1 ↔ q + q*(k+1) < 6*(k+1) := by
  have hp : (0:ℝ) < 4*((k+1:ℕ):ℝ) := by positivity
  have he : (q:ℝ) + (q:ℝ)*((k+1:ℕ):ℝ) < 6*((k+1:ℕ):ℝ) ↔
      q + q*(k+1) < 6*(k+1) := by norm_cast
  rw [← he,exponent,← mul_lt_mul_iff_left₀ hp]
  field_simp
  constructor <;> intro h <;> linarith

/-- For q=6 the exponent is below two exactly at p≥2. -/
theorem sextic_iff (k : ℕ) : exponent 6 k < 2 ↔ 1 ≤ k := by
  have hp : (0:ℝ) < 4*((k+1:ℕ):ℝ) := by positivity
  rw [exponent,← mul_lt_mul_iff_left₀ hp]
  field_simp
  push_cast
  constructor
  · intro h
    by_contra! h'
    have hk : k = 0 := by omega
    rw [hk] at h
    norm_num at h
  intro h
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast h
  linarith

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
