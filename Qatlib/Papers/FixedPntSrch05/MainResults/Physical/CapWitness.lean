/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CeilingTie
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.CapExtrema
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ClockMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Attainment of all three exponents and operational minimality

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Real Qatlib.Papers.QuantumSearch05.MainResults
variable {q m n : ℕ} {ε d x : ℝ}

namespace Budget

open Qatlib.Foundations.PureStateMath Cost
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed

/-- Evaluate the actual immediate, six-state, and classical programs on a
two-item input with arbitrary initial success, all with the stated counters. -/
theorem physical (he : ε ∈ Set.Icc (0:ℝ) 1) (q m : ℕ) :
    let V := tilt (1-ε)
    experiment id (1/2) V false q false = ε^(2*q+1) ∧
    1 - Phase.modular id V false (fixedPointTargetWord false m) = ε^(3^m) ∧
    average (sample ε) (q+1) (lost id q) = ε^(q+1) := by
  obtain ⟨hu,hv,hn⟩ := prepare_sample he
  have hp := figure_two id hu false q
  have hm := figure_two id hu false (queries m)
  have he' := (Phase.positive id hu false m).2
  dsimp only
  rw [hp.1,he',hm.2,sub_sub_cancel,hv,sample_error he,three_pow_eq_two_mul_queries,
    classical_error _ hn,sample_error he]
  exact ⟨rfl,rfl,rfl⟩

/-- At a strict tolerance, check the counters on exactly the same physical
input. The recursive variable m records depth, with target count queries m. -/
theorem minimal (hd : 0 < d) (h : d ≤ ε) (hu : ε < 1) (q m : ℕ) :
    let x := demand ε d
    let V := tilt (1-ε)
    (experiment id (1/2) V false q false < d ↔ nextAny x ≤ q) ∧
    (1 - Phase.modular id V false (fixedPointTargetWord false m) < d ↔ nextDepth x ≤ m) ∧
    (average (sample ε) (q+1) (lost id q) < d ↔ nextClassical x ≤ q) := by
  have hp := hd.trans_le h
  obtain ⟨ha,hm,hc⟩ := physical ⟨hp.le,hu.le⟩ q m
  obtain ⟨a,c,p⟩ := strict_criteria hp hu hd h q m
  dsimp only
  rw [ha,hm,hc]
  exact ⟨a,p,c⟩

/-- At the printed caps for x=3 the actual three programs all fail the
strict variant. The classical program consumes at most two tested samples. -/
theorem all_equal :
    let x := demand (1/2) (1/8)
    let V := tilt (1-1/2)
    experiment id (1/2) V false (anyDepth x) false = 1/8 ∧
    1 - Phase.modular id V false (fixedPointTargetWord false (depth x)) = 1/8 ∧
    average (sample (1/2)) (classical x+1) (lost id (classical x)) = 1/8 := by
  have h : 1/2 ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  dsimp only
  rw [three,printed.1,printed.2.1,printed.2.2.2,(physical h 1 1).1,(physical h 1 1).2.1,
    (physical h 2 1).2.2]
  norm_num

end Budget

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
