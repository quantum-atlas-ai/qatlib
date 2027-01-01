/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TwoClocks
public import Qatlib.Papers.WongMultimark16.Search.Physical.PackedCritical
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The common one-clock limiting curve for Figures 6 and 7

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

variable {r s : ℝ}

/-- Physical probability measured after a fraction of the single clock. -/
def oneSample (F : Finset (Vertex m)) (k : ℕ) (γ s : ℝ) :=
  chance F (walk (generator F γ) (s*lastTime m k) (start m))

/-- Converting a single sinusoidal amplitude bound into a probability. -/
theorem one_read (hm : 0 < m)
    (hz : |‖op (oracle F) (walk (generator F γ) (s*lastTime m k) (start m))‖ -
      (|Real.sin (s*(Real.pi/2))|)| ≤ ε) :
    |oneSample F k γ s - Real.sin (s*(Real.pi/2))^2| ≤ 2*ε := by
  have hx : ‖walk (generator F γ) (s*lastTime m k) (start m)‖ = 1 := by
    rw [walk_norm (generator_hermitian _ _),start_norm hm]
  simpa only [oneSample,Real.sin_pi_div_two,one_pow,one_mul] using
    (sine_probability (r := Real.pi/2) (s := s*(Real.pi/2)) hx
      (by simpa only [Real.sin_pi_div_two,abs_one,one_mul] using hz))

/-- A vanishing envelope for every arrangement with equally many marks per row. -/
theorem all_active_curve {f : (m : ℕ) → Finset (Vertex m)} {g : ℕ → ℝ} (hk : 0 < k)
    (hf : ∀ᶠ m in atTop, Layout Finset.univ (f m) k) (hg : Tuned 1 g) (ha : 0 < a) :
    ∀ᶠ m in atTop, ∀ s ∈ Icc (0:ℝ) 1,
      |oneSample (f m) k (g m) s - Real.sin (s*(Real.pi/2))^2| < a := by
  have he := ((hg.final_limit k).add (rho_limit.const_mul (Real.sqrt k))).const_mul 2
  rw [mul_zero,zero_add,mul_zero] at he
  filter_upwards [hf,he.eventually_lt_const ha,eventually_gt_atTop 0] with m h ht hm
  intro s hs
  refine lt_of_le_of_lt (one_read hm ?_) ht
  have hz := h.terminal_read hm (by simp [Label]) hk
    (fraction (by unfold lastTime ρ; positivity) hs) (g m)
  rwa [all_rows,mul_left_comm _ s,last_clock hm hk,lastCoupling] at hz

/-- Uniform error on the whole packed interval at arbitrary rates. -/
theorem full_path (hm : 0 < m) (hv : v.1 ≠ i) (γ : ℝ) (ht : t ∈ Icc 0 (lastTime m 1)) :
    ‖walk (generator (packed i v) γ) t (start m) -
      rotation (-(m*γ)) (ρ m) t (start m) (club i)‖ ≤ fullError m γ + (ρ m)^2 := by
  have hi := full_first_bound hm hv γ
  have hr := rotation_bound (generator_hermitian _ _) ht.1 hi (full_return_bound hm i v γ)
  have ha := flat_error hm
  have hw := (input_error (packed i v) γ t (start m) (flat m)).le.trans ha
  rw [norm_sub_rev] at ha
  have hx := rotation_change ha (full_target hm i).le (-(m*γ)) (ρ m) t
  refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hw ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hr hx)))).trans ?_
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2
    (by norm_num : (0:ℝ) ≤ 2)) ((norm_nonneg _).trans hi)
  rw [lastTime,show ρ 1 = 1 by simp [ρ],mul_one] at he
  unfold fullError
  linarith only [he]

end Qatlib.Papers.WongMultimark16.Search.Physical
