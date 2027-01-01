/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.PulseCurve
public import Qatlib.Papers.WongMultimark16.Search.Physical.TerminalCurve
public import Qatlib.Papers.WongMultimark16.Search.Physical.Stalled
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two independent partial clocks and the final marked amplitude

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

/-- The marked probability when the first and second clocks are stopped
at arbitrary times, without any intermediate observation. -/
def partialChance (F : Finset (Vertex m)) (a b t s : ℝ) :=
  chance F (walk (generator F b) s (walk (generator F a) t (start m)))

/-- The short pulse has negligible marked output on a uniform input,
uniformly up to its deadline and independently of the applied rate. -/
theorem Layout.short_uniform (h : Layout R F k) (hm : 0 < m)
    (hs : s ∈ Icc 0 (lastTime m k)) (b : ℝ) :
    ‖afterWalk F (generator F b) s (start m)‖ ≤ shortLoss m R.card k k := by
  have he := start_shift F b
  rw [shifted_eq] at he
  have hi := h.start_projection hm
  have hd := after_eigen F (generator_hermitian F b) hs.1
    ((congrArg norm he).le.trans ((norm_neg _).le.trans hi))
  refine hd.trans ((add_le_add
    (mul_le_mul_of_nonneg_right hs.2 ((norm_nonneg _).trans hi)) hi).trans_eq ?_)
  unfold shortLoss lastTime
  linear_combination Real.pi/2*ρ k*ρ m*(1+Real.sqrt ((R.card:ℝ)*k)) * sqrt_rho hm

/-- Additive bound for the two clocks. -/
def jointLoss (m p k : ℕ) (a b : ℝ) :=
  pathError m p k (m*a) + shortLoss m p k k + (lastError m k b + lastCoupling m k)

/-- Uniform amplitude approximation by the product of the sines.
The two stopping times need not be chosen in advance. -/
theorem Layout.partial_amplitude (h : Layout R F k) (hm : 0 < m) (hp : 0 < R.card)
    (hk : 0 < k) (ha : Near k (m*a)) (b : ℝ)
    (ht : t ∈ Icc 0 (firstTime m R.card k)) (hs : s ∈ Icc 0 (lastTime m k)) :
    |‖afterWalk F (generator F b) s (walk (generator F a) t (start m))‖ -
      |Real.sin (firstCoupling m R.card k*t)| * (|Real.sin (lastCoupling m k*s)|)| ≤
        jointLoss m R.card k a b := by
  have hh := rotation_read (after_contract F (generator_hermitian F b) s)
    (h.first_path hm hp ha ht)
  have h₁ := hh.trans (add_le_add le_rfl (h.short_uniform hm hs b))
  refine (abs_sub_le _ _ _).trans (add_le_add h₁ ?_)
  rw [← mul_sub,abs_mul,abs_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    (h.terminal_read hm hp hk hs b)

end Qatlib.Papers.WongMultimark16.Search.Physical
