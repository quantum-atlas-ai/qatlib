/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.CompleteWindows
public import Qatlib.Papers.WongMultimark16.Search.Physical.OffPeak
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform trapping outside the complete graph search window

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n k : ℕ} {F : Finset (Fin n)} {a b c γ β t ω : ℝ} {x y : EuclideanSpace ℂ (Fin n)}


namespace Complete

variable {f : (n : ℕ) → Finset (Fin n)} {g : ℕ → ℝ}

/-- Absolute energy for the branch which approaches the uniform input. -/
def nearEnergy (n k : ℕ) (γ : ℝ) :=
  γ - n*γ + bias (n*γ) - aligned (n*γ) (lastCoupling n k)

/-- The neighboring eigenvector and the uniform-in-time state bound
use exactly the same energy. -/
theorem nearby (hk : 0 < k) (hc : k < n) (hf : F.card = k) (hg : 0 < γ) :
    (∃ x : EuclideanSpace ℂ (Fin n), x ≠ 0 ∧
      op (search F γ) x = (nearEnergy n k γ:ℂ) • x ∧
      |mismatch n k γ| * ‖x-start n‖ ≤ 2) ∧
    ∀ t, |mismatch n k γ| *
      ‖walk (search F γ) t (start n) - phase (nearEnergy n k γ) t • start n‖ ≤ 4 := by
  have hn := hk.trans hc
  have hb : 0 < (n:ℝ)*γ := by positivity
  have h := model hn hk hf γ
  obtain ⟨hp,ht⟩ := overlap_range hk hc
  have hh : (search F γ).IsHermitian := by
    have ha : (allOnes n).IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      simp [allOnes]
    have hr : IsSelfAdjoint (-(γ:ℂ)) := by simp [IsSelfAdjoint,RCLike.star_def]
    exact ((ha.sub Matrix.isHermitian_one).smul hr).sub (oracle_hermitian F)
  refine ⟨⟨_,h.nonzero hp ht _,h.signed hb hp (aligned_sq hb _),?_⟩,h.trapped hh hb hp⟩
  rw [add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    h.2.2.2.2.2,mul_one]
  exact aligned_small hb hp

/-- The original uniform state converges to an eigenstate outside the
precision window, and the walk stays near its initial ray for all times. -/
theorem far (hk : 0 < k) (hf : ∀ᶠ n in atTop, (f n).card = k)
    (hg : ∀ᶠ n in atTop, 0 < g n)
    (hu : Tendsto (fun n => |mismatch n k (g n)|) atTop atTop) (ha : 0 < a) :
    ∀ᶠ n in atTop, (∃ x : EuclideanSpace ℂ (Fin n), x ≠ 0 ∧
      op (search (f n) (g n)) x = (nearEnergy n k (g n):ℂ) • x ∧ ‖x-start n‖ < a) ∧
    ∀ t, ‖walk (search (f n) (g n)) t (start n) -
      phase (nearEnergy n k (g n)) t • start n‖ < a := by
  filter_upwards [hf,hg,hu.eventually (eventually_gt_atTop (4/a)),eventually_gt_atTop k]
    with n hn hp ht hc
  have hb := (div_lt_iff₀ ha).mp ht
  have hv : 0 < |mismatch n k (g n)| := lt_trans (by positivity : 0 < 4/a) ht
  obtain ⟨⟨x,hx,he,hs⟩,hw⟩ := nearby hk hc hn hp
  exact ⟨⟨x,hx,he,(mul_lt_mul_iff_right₀ hv).mp (by linarith)⟩,
    fun t => (mul_lt_mul_iff_right₀ hv).mp ((hw t).trans_lt hb)⟩

/-- Figure 1b's double rate is outside the critical window at fixed k. -/
theorem double_rate (hk : 0 < k) : Tendsto (fun n => |mismatch n k (2/n)|) atTop atTop := by
  have ht := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (ht.atTop_mul_const (rho_pos hk)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [mismatch_eq hn hk,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
    show (2:ℝ)-1=1 by norm_num,mul_one,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rho_pos hk).le)]
  rfl

end Complete

end Qatlib.Papers.WongMultimark16.Search.Physical
