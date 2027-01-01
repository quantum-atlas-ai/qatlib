/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A nonzero limit for the error at any fixed query multiplier

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

open Filter Topology Real
open RealCircuit

/-- When qf tends to a finite value a and f tends to zero the actual
failure tends to exp(-2a), including the case a=0. -/
theorem finite_limit {F : ℕ → ℝ} {Q : ℕ → ℕ} {a : ℝ}
    (hz : Tendsto F atTop (𝓝 0)) (hp : ∀ᶠ j in atTop, 0 ≤ F j)
    (hq : Tendsto (fun j => (Q j:ℝ)*F j) atTop (𝓝 a)) :
    Tendsto (fun j => miss (F j) (Q j)) atTop (𝓝 (exp (-(2*a)))) := by
  have ht : Tendsto (fun j => -((2*(Q j:ℝ)+1)*F j)) atTop (𝓝 (-(2*a))) := by
    simpa only [add_mul,mul_assoc,one_mul,add_zero] using ((hq.const_mul 2).add hz).neg
  have hl : Tendsto (fun j => exp (-((2*(Q j:ℝ)+1)*F j)/(1-F j))) atTop
      (𝓝 (exp (-(2*a)))) := by
    simpa only [Pi.div_apply,sub_zero,div_one] using (ht.div (hz.const_sub 1) (by norm_num)).rexp
  have hu := hz.eventually (gt_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht.rexp ?_ ?_
  · filter_upwards [hp,hu] with j h₀ h₁
    exact (exponential h₀ h₁ (Q j)).1
  · filter_upwards [hp,hu] with j h₀ h₁
    exact (exponential h₀ h₁ (Q j)).2

/-- Exactly one target among the 2^n items, with no promise made to the search. -/
def uniqueTarget (n : ℕ) (x : Reg n) := decide (x = ZeroStr n)

/-- Uniform marked fraction for the explicit singleton. -/
theorem one_entry (n : ℕ) : density (uniqueTarget n) = 1 / (2:ℝ)^n := by
  have hs : Finset.univ.filter (fun x => uniqueTarget n x = true) = {ZeroStr n} := by
    ext
    simp [uniqueTarget]
  simp [density,hs]

/-- A physical counterexample to reading O(1/f) as a vanishing-error
maximum budget. Even 2^n calls leave a positive limiting error. -/
theorem full_database :
    Tendsto (fun n => experiment (uniqueTarget n) (1/2) (HadamardN n) (ZeroStr n)
      (2^n) false) atTop (𝓝 (exp (-2))) := by
  have ht : Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0) := by
    simp only [one_div,← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : ∀ n : ℕ, ((2^n:ℕ):ℝ) * (1/(2:ℝ)^n) = 1 := by
    intro n
    push_cast
    field_simp
  have hq : Tendsto (fun n : ℕ => ((2^n:ℕ):ℝ)*(1/(2:ℝ)^n)) atTop (𝓝 1) := by
    simp only [he]
    exact tendsto_const_nhds
  simp only [measured_error,one_entry]
  simpa only [miss,mul_one] using finite_limit ht
    (Eventually.of_forall fun _ => by positivity) hq

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
