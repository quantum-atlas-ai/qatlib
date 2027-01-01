/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.BoundarySequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp supremum and infimum for the integer budget ratios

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

open Filter Topology Set

/-- The available phase budgets go to infinity. -/
theorem unbounded : Tendsto (fun m => (queries m:ℝ)) atTop atTop := by
  have hg : ∀ m, m ≤ queries m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => rw [queries_succ]; omega
  exact tendsto_atTop_mono (fun m => by exact_mod_cast hg m) tendsto_natCast_atTop_atTop

/-- Jointly approach three and two thirds along the same demands. -/
theorem sharp :
    Tendsto (fun m => (phase (edge m):ℝ)/anyDepth (edge m)) atTop (𝓝 3) ∧
    Tendsto (fun m => (classical (edge m):ℝ)/phase (edge m)) atTop (𝓝 (2/3)) := by
  have h₁ : Tendsto (fun m => (queries m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) unbounded
  have h₂ : Tendsto (fun m => 3*(3*(queries m:ℝ)+1)) atTop atTop :=
    tendsto_atTop_mono (fun m => by linarith [Nat.cast_nonneg (α:=ℝ) (queries m)]) unbounded
  constructor
  · simp only [(edge_ratios _).1]
    have ht := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop h₁
    simpa only [sub_zero,Pi.div_apply] using ht.const_sub 3
  · simp only [(edge_ratios _).2]
    have ht := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop h₂
    simpa only [add_zero,Pi.div_apply] using ht.const_add (2/3)

/-- The threefold saving is a supremum over x>1. -/
theorem supremum :
    IsLUB {y : ℝ | ∃ x > 1, y = (phase x:ℝ)/anyDepth x} 3 := by
  constructor
  · rintro y ⟨x,hx,rfl⟩
    exact (ratios hx).2.1.le
  · intro y hy
    by_contra hn
    have h := lt_of_not_ge hn
    obtain ⟨m,hm⟩ := (sharp.1.eventually (lt_mem_nhds h)).exists
    exact hm.not_ge (hy ⟨edge m,edge_pos m,rfl⟩)

/-- The ratio of classical to recursive caps has infimum two thirds. -/
theorem infimum :
    IsGLB {y : ℝ | ∃ x > 1, y = (classical x:ℝ)/phase x} (2/3) := by
  constructor
  · rintro y ⟨x,hx,rfl⟩
    exact (ratios hx).2.2.le
  · intro y hy
    by_contra hn
    have h := lt_of_not_ge hn
    obtain ⟨m,hm⟩ := (sharp.2.eventually (gt_mem_nhds h)).exists
    exact hm.not_ge (hy ⟨edge m,edge_pos m,rfl⟩)

end Budget

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
