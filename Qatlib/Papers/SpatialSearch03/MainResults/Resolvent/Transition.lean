/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.BranchLoss
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LowTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Finite phase transition with the actual ground and first excited states

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ Δ x L C : ℝ} {w i : V n d}

/-- At a positive coupling the marked walk has a unique negative ground
state. The first excited state has least positive energy. -/
def branch (ground : Bool) (γ : ℝ) (w : V n d) (i : V n d) : Prop :=
  if ground then level γ w i < 0 ∧ ∀ l, l ≠ i → 0 < level γ w l
  else 0 < level γ w i ∧ ∀ l, 0 < level γ w l → level γ w i ≤ level γ w l

/-- A quantified phase-transition estimate. The coefficient C controls
the inverse-square detuning loss in the uniform initial state. -/
def concentration (ground : Bool) (n d : ℕ) [NeZero n] (γ Δ C : ℝ) : Prop :=
  ∀ w : V n d, ∃ i, branch ground γ w i ∧
    (n:ℝ)^d * |level γ w i| * Δ ≤ γ ∧
    (n:ℝ)^d * Δ^2 * (1 - mass γ w i) ≤ C

/-- Transfer to a lower estimate for the distance to the finite center. -/
theorem InnerRoot.concentrates (a : InnerRoot γ n d x) (hg : 0 < γ)
    (he : level γ w i = γ*x) (hL : x ≤ 0 ∧ L = 1 ∨ L = 2)
    (hd : 0 ≤ x * (latSum1 n d - γ))
    (h0 : 0 ≤ Δ) (hΔ : Δ ≤ |latSum1 n d - γ|) :
    (n:ℝ)^d * |level γ w i| * Δ ≤ γ ∧
    (n:ℝ)^d * Δ^2 * (1 - mass γ w i) ≤ L^2 * latSum2 n d := by
  have hv := volume_pos n d
  constructor
  · rw [he,abs_mul,abs_of_pos hg]
    have hh : |x| * |latSum1 n d - γ| = x*(latSum1 n d - γ) :=
      (abs_mul _ _).symm.trans (abs_of_nonneg hd)
    refine (mul_le_mul_of_nonneg_left hΔ (mul_nonneg hv.le
      (mul_nonneg hg.le (abs_nonneg x)))).trans ?_
    have hl := a.detuning hg
    rw [mul_left_comm,← hh] at hl
    linarith only [mul_le_mul_of_nonneg_left hl hg.le]
  have hm : mass γ w i ≤ 1 :=
    (single_le_sum (f:=mass γ w) (fun _ _ => mass_nonneg _ _ _)
      (mem_univ i)).trans_eq (mass_sum γ w)
  have h2 := pow_le_pow_left₀ h0 hΔ 2
  rw [sq_abs] at h2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hv.le)
    (sub_nonneg.mpr hm)).trans (a.transition hg he hL hd)

/-- Above the finite center, the negative level carries the initial state
with loss at most S₂,d/(N Δ²), the content of (47)–(53). -/
theorem ground_transition (hg : 0 < γ) (h0 : 0 ≤ Δ) (h : latSum1 n d + Δ ≤ γ) :
    concentration true n d γ Δ (latSum2 n d) := by
  intro w
  obtain ⟨x,i,hx,a,he,hu⟩ := ground_branch hg w
  have hd : latSum1 n d - γ ≤ 0 := by linarith
  have hh := a.concentrates hg he (Or.inl ⟨hx.le,rfl⟩)
    (mul_nonneg_of_nonpos_of_nonpos hx.le hd) h0 (by rw [abs_of_nonpos hd];linarith)
  rw [one_pow,one_mul] at hh
  exact ⟨i,by rw [branch,ite_eq_left rfl,he];exact ⟨mul_neg_of_pos_of_neg hg hx,hu⟩,hh⟩

/-- Below the finite center, the least positive level carries the initial
state with loss at most 4 S₂,d/(N Δ²), as required in (57)–(59). -/
theorem excited_transition (hn : 1 < n) (hd : 0 < d) (hg : 0 < γ)
    (h0 : 0 ≤ Δ) (h : γ + Δ ≤ latSum1 n d) :
    concentration false n d γ Δ (4 * latSum2 n d) := by
  intro w
  obtain ⟨x,i,hx,a,he,hu⟩ := excited_branch hn hd hg w
  have hs : 0 ≤ latSum1 n d - γ := by linarith
  have hh := a.concentrates hg he (Or.inr rfl) (mul_nonneg hx.le hs)
    h0 (by rw [abs_of_nonneg hs];linarith)
  rw [show (2:ℝ)^2=4 by norm_num] at hh
  exact ⟨i,by simp only [branch,Bool.false_eq_true,ite_false,he];exact ⟨mul_pos hg hx,hu⟩,hh⟩

/-- An overlap estimate remains valid when its numerator is enlarged. -/
theorem concentration.mono {side : Bool} {D : ℝ} (h : concentration side n d γ Δ C)
    (hc : C ≤ D) : concentration side n d γ Δ D := by
  intro w
  obtain ⟨i,h1,h2,h3⟩ := h w
  exact ⟨i,h1,h2,h3.trans hc⟩

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
