/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Response
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rescaled limits of boundary fields

A derivative at the population scale is enough. All uniform bounds
needed in the series argument follow from pointwise convergence on
the finite alphabet.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message

variable {p : ℕ}

open Filter Topology

/-- Pointwise first-order change of a field at scale n. -/
def tangent (u : ℕ → Bits p → ℂ) (d : Bits p → ℂ) : Prop :=
  ∀ x, Tendsto (fun n => change n (u n) x) atTop (𝓝 (d x))

theorem tends_one {z : ℕ → ℂ} {u : ℂ}
    (h : Tendsto (fun n : ℕ => (n:ℂ) * (z n - 1)) atTop (𝓝 u)) :
    Tendsto z atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_inv,
      Complex.ofReal_natCast] using
      (Complex.continuous_ofReal.tendsto _).comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have he := (h.mul hi).add_const 1
  rw [mul_zero,zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hne : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mul_comm (n:ℂ),mul_inv_cancel_right₀ hne,sub_add_cancel]

theorem tangent.one {u : ℕ → Bits p → ℂ} {d : Bits p → ℂ} (h : tangent u d)
    (x : Bits p) : Tendsto (fun n => u n x) atTop (𝓝 1) :=
  tends_one (h x)

theorem tangent.mul {u v : ℕ → Bits p → ℂ} {d e : Bits p → ℂ}
    (hu : tangent u d) (hv : tangent v e) :
    tangent (fun n x => u n x * v n x) (fun x => d x + e x) := by
  intro x
  have h := ((hu x).mul (hv.one x)).add (hv x)
  rw [mul_one] at h
  refine h.congr fun n => ?_
  simp only [change]
  ring

theorem eventually_bounded {A : Type} [Fintype A] {z : ℕ → A → ℂ} {u : A → ℂ}
    (h : ∀ x, Tendsto (fun n => z n x) atTop (𝓝 (u x))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in atTop, ∀ x, ‖z n x‖ ≤ L := by
  refine ⟨∑ x, (‖u x‖+1),Finset.sum_nonneg (fun _ _ => by positivity),eventually_all.mpr ?_⟩
  intro x
  have he : ‖u x‖ < ∑ y, (‖u y‖+1) := by
    refine lt_of_lt_of_le (lt_add_one _) ?_
    exact Finset.single_le_sum (f := fun y => ‖u y‖+1) (fun _ _ => by positivity) (Finset.mem_univ x)
  exact ((h x).norm.eventually (gt_mem_nhds he)).mono fun _ hn => le_of_lt hn

theorem tangent.bound {u : ℕ → Bits p → ℂ} {d : Bits p → ℂ} (hu : tangent u d)
    (h : ∀ n x, ‖u n x‖ ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, controlled n A (u n) := by
  obtain ⟨A,hA,hb⟩ := eventually_bounded (z := fun n => change n (u n)) hu
  exact ⟨A,hA,hb.mono fun n he => ⟨h n,he⟩⟩

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
