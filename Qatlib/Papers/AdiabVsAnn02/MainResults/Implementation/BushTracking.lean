/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushFluxRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common comparison rule for energy and detuning variations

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

/-- A comparison of bounded sequences on a prescribed real scale, including
indices at which that scale vanishes exactly. -/
structure Tracks (Z X Y : ℕ → ℝ) : Prop where
  /-- Bounded first sequence. -/
  lhs : Rate 0 X
  /-- Bounded second sequence. -/
  rhs : Rate 0 Y
  /-- Difference on the designated scale. -/
  diff : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |X n-Y n| ≤ C* |Z n|

/-- The same bounded data in both expressions. -/
theorem tracks_self (Z : ℕ → ℝ) (h : Rate 0 X) : Tracks Z X X :=
  ⟨h,h,1,zero_lt_one,Eventually.of_forall fun _ => by simp⟩

/-- A common constant on both sides. -/
theorem tracks_const (Z : ℕ → ℝ) (a : ℝ) : Tracks Z (fun _ => a) (fun _ => a) :=
  tracks_self Z (constant_rate _)

/-- An existing rate comparison, in the same interface. -/
theorem tracks_power (hx : Rate 0 X) (hy : Rate 0 Y)
    (h : Rate p (fun n => X n-Y n)) : Tracks (fun n => core n^p) X Y := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨hx,hy,C,hC,h.mono fun n hn => by rwa [abs_of_pos (pow_pos (core_pos n) p)]⟩

/-- Recover the corresponding rate. -/
theorem Tracks.rate (h : Tracks (fun n => core n^p) X Y) :
    Rate p (fun n => X n-Y n) := by
  obtain ⟨C,hC,hc⟩ := h.diff
  exact ⟨C,hC,hc.mono fun n hn => by rwa [abs_of_pos (pow_pos (core_pos n) p)] at hn⟩

/-- Addition of paired expressions. -/
theorem Tracks.add (h : Tracks Z X Y) (g : Tracks Z A B) :
    Tracks Z (fun n => X n+A n) (fun n => Y n+B n) := by
  obtain ⟨C,hC,hc⟩ := h.diff
  obtain ⟨D,hD,hd⟩ := g.diff
  refine ⟨h.lhs.add g.lhs,h.rhs.add g.rhs,C+D,by positivity,?_⟩
  filter_upwards [hc,hd] with n hn hm
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add hn hm)

/-- Multiplication uses boundedness on only one side of each difference. -/
theorem Tracks.mul (h : Tracks Z X Y) (g : Tracks Z A B) :
    Tracks Z (fun n => X n*A n) (fun n => Y n*B n) := by
  obtain ⟨C,hC,hc⟩ := h.diff
  obtain ⟨D,hD,hd⟩ := g.diff
  obtain ⟨L,hL,hl⟩ := h.lhs.bound
  obtain ⟨M,hM,hm⟩ := g.rhs.bound
  refine ⟨h.lhs.mul g.lhs,h.rhs.mul g.rhs,L*D+M*C,by positivity,?_⟩
  filter_upwards [hc,hd,hl,hm] with n hx hy hu hv
  rw [show X n*A n-Y n*B n = X n*(A n-B n)+B n*(X n-Y n) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul hu hy (abs_nonneg _) hL.le) (mul_le_mul hv hx (abs_nonneg _) hM.le)

/-- Subtraction of paired expressions. -/
theorem Tracks.sub (h : Tracks Z X Y) (g : Tracks Z A B) :
    Tracks Z (fun n => X n-A n) (fun n => Y n-B n) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((tracks_const _ (-1)).mul g)

/-- Squaring is a special case of the product estimate. -/
theorem Tracks.square (h : Tracks Z X Y) :
    Tracks Z (fun n => X n^2) (fun n => Y n^2) := by
  simpa only [sq] using h.mul h

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
