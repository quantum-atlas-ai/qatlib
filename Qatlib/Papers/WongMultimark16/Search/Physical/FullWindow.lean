/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FullBounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A strict test of the necessity of the printed rate window in Figure 6b

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

/-- The admissible rate error for this single pulse in our estimate. -/
def FullTuned (g : ℕ → ℝ) :=
  Tendsto (fun m : ℕ => Real.sqrt m * (g m-1)) atTop (𝓝 0)

variable {g : ℕ → ℝ}

/-- Any fixed constant in place of the tabulated numerator 3 works. -/
theorem full_family (a : ℝ) : FullTuned (fun m => 1+a/m) := by
  have he := (rho_limit.const_mul a)
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [add_sub_cancel_left,← size_rho]
  field_simp

/-- The center itself is an allowed rate. -/
theorem full_one : FullTuned (fun _ => 1) := by
  simpa using full_family 0

/-- The physical rate tends to one. -/
theorem FullTuned.limit (hg : FullTuned g) : Tendsto g atTop (𝓝 1) := by
  unfold FullTuned at hg
  have he := (rho_limit.mul hg).add_const 1
  rw [zero_mul,zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [← mul_assoc,mul_comm (ρ m),sqrt_rho hm,one_mul,sub_add_cancel]

/-- The time-integrated residual, including the two endpoint corrections,
vanishes throughout the enlarged window. -/
theorem FullTuned.error (hg : FullTuned g) : Tendsto (fun m => fullError m (g m)) atTop (𝓝 0) := by
  have h := rho_limit.mul (hg.limit.abs.add_const 3)
  unfold FullTuned at hg
  have hs := rho_limit.pow 2
  have he := (hs.add (((hg.abs.const_mul 3).add h).const_mul Real.pi)).add hs
  norm_num at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  simp only [fullError,fullResidual,abs_of_nonneg (Real.sqrt_nonneg _)]
  linear_combination -Real.pi * ρ m * (|g m| + 3) * sqrt_rho hm

/-- The single-stage physical measurement tends to certainty. -/
theorem packed_success {f : (m : ℕ) → Finset (Vertex m)}
    (hf : ∀ᶠ m in atTop, ∃ (i : Label m) (v : Vertex m), v.1 ≠ i ∧ f m = packed i v)
    (hg : FullTuned g) :
    Tendsto (fun m => chance (f m) (walk (generator (f m) (g m))
      (Real.pi/2 * Real.sqrt m) (start m))) atTop (𝓝 1) := by
  have he := hg.error.const_mul 2
  rw [mul_zero] at he
  apply converges he
  filter_upwards [hf,eventually_gt_atTop 0] with m h hm
  obtain ⟨i,v,hv,hf⟩ := h
  rw [hf]
  exact full_measure hm hv _

/-- The constant rate is *outside* the printed o(M^(-3/2)) window,
even though the same physical run at the printed time succeeds. -/
theorem printed_full_window_fails :
    ¬ Tendsto (fun m : ℕ => (m:ℝ)*Real.sqrt m*(1-(1+3/(m:ℝ)))) atTop (𝓝 0) := by
  intro ht
  obtain ⟨m,he,hm⟩ := ((ht.eventually_const_lt (show (-1:ℝ) < 0 by norm_num)).and
    (eventually_gt_atTop (0:ℕ))).exists
  have hs : (1:ℝ) ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hx : (m:ℝ)*Real.sqrt m*(1-(1+3/(m:ℝ))) = -3*Real.sqrt m := by
    field_simp
    ring
  linarith

end Qatlib.Papers.WongMultimark16.Search.Physical
