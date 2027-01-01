/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FirstLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Success on the original graph for arbitrary fixed active and marked counts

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

/-- Physical layouts need only be specified for sufficiently large M. -/
def Arranged (p k : ℕ) (f : (m : ℕ) → Finset (Vertex m)) :=
  ∀ᶠ m in atTop, ∃ R : Finset (Label m), R.card = p ∧ Layout R (f m) k

variable {f : (m : ℕ) → Finset (Vertex m)} {g u : ℕ → ℝ}

/-- The two physical pulses succeed at their tabulated times for every
first-stage perturbation o(M^(-3/2)), with independent final detuning. -/
theorem Arranged.success (hf : Arranged p k f) (hp : 0 < p) (hk : 0 < k)
    (hg : Tuned (firstCenter k) g) (hu : Tuned 1 u) :
    Tendsto (fun m => chance (f m) (twoPulses (f m) p k (g m) (u m))) atTop (𝓝 1) := by
  have he := ((hg.first_limit p).add (hu.final_limit k)).const_mul 2
  rw [zero_add,mul_zero] at he
  apply converges he
  filter_upwards [hf,hg.near hk,eventually_gt_atTop 0] with m h hn hm
  obtain ⟨R,rfl,hr⟩ := h
  exact hr.two_pulses hm hp hk hn _

/-- This result includes every fixed next-order coefficient. -/
theorem Arranged.with_offsets (hf : Arranged p k f) (hp : 0 < p) (hk : 0 < k) (a b : ℝ) :
    Tendsto (fun m => chance (f m) (twoPulses (f m) p k
      (firstCenter k/m+a/(m:ℝ)^2) (1/m+b/(m:ℝ)^2))) atTop (𝓝 1) :=
  hf.success hp hk (tuned_second_order _ _) (tuned_second_order _ _)

/-- The rates and times of Table 1 with zero offsets. -/
theorem Arranged.table (hf : Arranged p k f) (hp : 0 < p) (hk : 0 < k) :
    Tendsto (fun m => chance (f m) (twoPulses (f m) p k
      (firstCenter k/m) (1/m))) atTop (𝓝 1) :=
  hf.success hp hk (tuned_center _) (tuned_center _)

/-- The coefficient M^(-2) is outside the printed o(M^(-5/2)) window. -/
theorem outside_first_window (a : ℝ) :
    ¬ Tendsto (fun m : ℕ => (m:ℝ)^2*Real.sqrt m*((a/m+1/(m:ℝ)^2)-a/m)) atTop (𝓝 0) := by
  intro ht
  obtain ⟨m,he,hm⟩ := ((ht.eventually_lt_const (show (0:ℝ) < 1 by norm_num)).and
    (eventually_gt_atTop (0:ℕ))).exists
  rw [add_sub_cancel_left,mul_right_comm,mul_one_div_cancel (by positivity : (m:ℝ)^2 ≠ 0),
    one_mul] at he
  exact he.not_ge (Real.one_le_sqrt.mpr (by exact_mod_cast hm))

/-- The claim of necessity fails while keeping the physical time
unchanged in both stages. -/
theorem Arranged.outside (hf : Arranged p k f) (hp : 0 < p) (hk : 0 < k) :
    Tendsto (fun m => chance (f m) (twoPulses (f m) p k
      (firstCenter k/m+1/(m:ℝ)^2) (1/m))) atTop (𝓝 1) ∧
    ¬ Tendsto (fun m : ℕ => (m:ℝ)^2*Real.sqrt m*
      ((firstCenter k/m+1/(m:ℝ)^2)-firstCenter k/m)) atTop (𝓝 0) :=
  ⟨hf.success hp hk (tuned_second_order _ _) (tuned_center _),outside_first_window _⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
