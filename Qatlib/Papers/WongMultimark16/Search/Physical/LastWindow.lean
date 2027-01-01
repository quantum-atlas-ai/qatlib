/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.LastDetuned
public import Qatlib.Papers.WongMultimark16.Search.Physical.RateWindow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Necessity as well as sufficiency of the last-stage rate scale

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

/-- The upper-bound error at the tabulated time. -/
def lastLoss (m k : ℕ) (γ : ℝ) :=
  2*lastCoupling m k + 3*lastTime m k * lastResidual m k γ

/-- Exact simplification keeping the diagonal detuning in the model. -/
theorem last_loss_eq (hm : 0 < m) (hk : 0 < k) (γ : ℝ) :
    lastLoss m k γ = 2*lastCoupling m k +
      (3*Real.pi*ρ k*|Real.sqrt m*γ| + 3*(Real.pi/2)*|(m:ℝ)*γ-1|) := by
  have ht : lastTime m k * |γ| = Real.pi/2*ρ k*|Real.sqrt m*γ| := by
    rw [lastTime,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  rw [lastLoss,lastResidual]
  linear_combination 6 * ht + 3*|(m:ℝ)*γ-1| * last_clock hm hk

variable {g : ℕ → ℝ}

/-- The residual vanishes at any rate with Mg tending to one. -/
theorem last_loss_limit (hk : 0 < k) (hg : Tendsto (fun m : ℕ => (m:ℝ)*g m) atTop (𝓝 1)) :
    Tendsto (fun m => lastLoss m k (g m)) atTop (𝓝 0) := by
  have ha : Tendsto (fun m : ℕ => Real.sqrt m*g m) atTop (𝓝 0) := by
    have he := rho_limit.mul hg
    rw [zero_mul] at he
    exact he.congr (fun m => by rw [← mul_assoc,mul_comm (ρ m),size_rho])
  have hc := ((rho_limit.const_mul (Real.sqrt k)).const_mul 2).add
    ((ha.abs.const_mul (3*Real.pi*ρ k)).add
      (((hg.sub_const 1).abs).const_mul (3*(Real.pi/2))))
  simp only [sub_self,abs_zero,mul_zero,zero_add] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact (last_loss_eq hm hk _).symm

/-- Vanishing last-stage relative detuning is precisely the desired condition. -/
theorem last_ratio_limit (hk : 0 < k)
    (h : Tendsto (fun m => lastRatio m k (g m)) atTop (𝓝 0)) : Tuned 1 g := by
  have he := h.mul_const (2*Real.sqrt k)
  rw [zero_mul] at he
  apply he.congr
  intro m
  unfold lastRatio
  linear_combination (Real.sqrt m*((m:ℝ)*g m-1)) * sqrt_rho hk

/-- The exact tuning equivalence at the final time holds for every placement
of k marks in every row, including the three layouts in Table 2. -/
theorem all_active_iff {f : (m : ℕ) → Finset (Vertex m)} (hk : 0 < k)
    (hf : ∀ᶠ m in atTop, Layout Finset.univ (f m) k)
    (hg : Tendsto (fun m : ℕ => (m:ℝ)*g m) atTop (𝓝 1)) :
    Tendsto (fun m => chance (f m) (walk (generator (f m) (g m))
      (lastTime m k) (start m))) atTop (𝓝 1) ↔ Tuned 1 g := by
  refine ⟨fun hp => last_ratio_limit hk (detuning_necessary hp (last_loss_limit hk hg) ?_),
    all_active hk hf⟩
  filter_upwards [hf,eventually_gt_atTop 0] with m h hm
  have ht : 0 ≤ lastTime m k := by unfold lastTime ρ; positivity
  have he := h.last_ceiling hm (by simp [Label]) hk (g m) ht
  rw [all_rows] at he
  exact he

end Qatlib.Papers.WongMultimark16.Search.Physical
