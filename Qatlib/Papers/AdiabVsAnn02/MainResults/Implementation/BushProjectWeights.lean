/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Every polynomial moment survives the projection onto the moving root

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- Removing an arbitrary suffix of a positive array preserves the moment bounds. -/
theorem Moments.initial (h : Moments L₁ U V) (hl : ∀ n, L₂ n ≤ L₁ n) :
    Moments L₂ U V := by
  refine ⟨h.nonneg.mono fun n hn i hi => hn _ (hi.trans_le (hl n)),fun k => ?_⟩
  obtain ⟨C,hC,ht⟩ := h.bound k
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,h.nonneg] with n hn hp
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (hl n)) fun i hi _ =>
    mul_nonneg (pow_pos (weight_pos _) _).le (hp _ (mem_range.mp hi))).trans hn

/-- The density of the projected state has all polynomial moments. -/
theorem Low.nodal (h : Low q S F₁) :
    Moments (fun n => n+1) point (fun n i => projected S F₁ n i^2) :=
  h.mass.le (Eventually.of_forall fun _ _ _ => ⟨sq_nonneg _,direction_contract _ _⟩)

/-- A coarse bound on a single projected edge for weighted moments. -/
theorem projection_coarse (hs : Safe n s reserveAt) (hc : 0 ≤ C)
    (ht : turn n s ≤ C*Oscillator.mesh n) (hi : i < n) (u : ℕ → ℝ × ℝ) :
    conduct n s i*(lower n s u (i+1)-lower n s u i)^2 ≤
      2*(conduct n s i*mass₂ (u (i+1)-u i))+(4*C+C^2)*mass₂ (u i) := by
  refine (projection_edge hs hc ht hi u).trans ?_
  have hx : Oscillator.mesh n ≤ 1 := pow_le_one₀ (core_pos _).le (core_le_one _)
  have hh : missing n s u i ≤ mass₂ (u i) := sub_le_self _ (sq_nonneg _)
  have he := mul_nonneg (conduct_bounds hs.inside hi).1 (mass₂_nonneg (u (i+1)-u i))
  change (1+Oscillator.mesh n)*(conduct n s i*mass₂ (u (i+1)-u i))+
      4*C*missing n s u i+C^2*Oscillator.mesh n*mass₂ (u i) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hx he,mul_le_mul_of_nonneg_right hx
    (mul_nonneg (sq_nonneg C) (mass₂_nonneg (u i))),mul_le_mul_of_nonneg_left hh hc]

/-- The kinetic part of the projected state is also controlled at every order. -/
theorem Low.gradient (h : Low q S F₁) (hs : Centered S) :
    Moments id point (fun n i => conduct n (S n) i*
      (projected S F₁ n (i+1)-projected S F₁ n i)^2) := by
  obtain ⟨C,hC,hc⟩ := turn_bound hs
  have hx := (h.mass.initial (L₂ := id) (fun n => Nat.le_succ n)).left
    (by positivity : 0 ≤ 4*C+C^2)
  refine ((h.edges.left zero_le_two).add hx).le ?_
  filter_upwards [hs.safe,hc] with n hn ht i hi
  exact ⟨mul_nonneg (conduct_bounds hn.inside hi).1 (sq_nonneg _),
    projection_coarse hn hC.le ht hi (F₁ n)⟩

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
