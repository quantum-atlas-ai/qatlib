/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One-sided comparisons of Rayleigh quotients at mesh accuracy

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

/-- The first sequence lies below the second up to a uniform multiple of
the mesh. Used with variational bounds of either orientation. -/
def Under (X Y : ℕ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, X n ≤ Y n+C*Oscillator.mesh n

/-- Weakening an eventual inequality to a mesh comparison. -/
theorem under_of_le (h : ∀ᶠ n in atTop, X n ≤ Y n) : Under X Y :=
  ⟨1,zero_lt_one,h.mono fun _ hh => hh.trans (le_add_of_nonneg_right
    (mul_nonneg zero_le_one (mesh_pos _).le))⟩

/-- A one-sided error estimate suffices. -/
theorem Rate.under (h : Rate 2 Z) (he : ∀ᶠ n in atTop, X n-Y n ≤ Z n) : Under X Y := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,he] with n hn hm
  change X n ≤ Y n+C*core n^2
  linarith only [hm,(abs_le.mp hn).2]

/-- A two-sided error may be used as an upper error. -/
theorem under_left (h : Rate 2 (fun n => X n-Y n)) : Under X Y :=
  h.under (Eventually.of_forall fun _ => le_rfl)

/-- Or as a lower error. -/
theorem under_right (h : Rate 2 (fun n => X n-Y n)) : Under Y X := by
  refine (h.left (-1)).under ?_
  exact Eventually.of_forall fun _ => by linarith

/-- Chaining one-sided comparisons adds the constants, keeping the same order. -/
theorem Under.trans (h : Under X Y) (g : Under Y Z) : Under X Z := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  exact ⟨C+D,add_pos hC hD,(h.and g).mono fun _ hh => by linarith only [hh.1,hh.2]⟩

/-- A common change of origin preserves the comparison. -/
theorem Under.shift (h : Under X Y) (Z : ℕ → ℝ) :
    Under (fun n => X n+Z n) (fun n => Y n+Z n) := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h.mono fun _ hh => by linarith only [hh]⟩

/-- Recover a two-sided estimate from opposite variational comparisons. -/
theorem Under.pair (h : Under X Y) (g : Under Y X) :
    Rate 2 (fun n => X n-Y n) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h,g] with n hn hm
  have hp := mesh_pos n
  unfold Oscillator.mesh at hn hm hp
  rw [abs_le]
  constructor <;> linarith only [hn,hm,mul_pos hC hp,mul_pos hD hp]

/-- A mass defect of order mesh gives the same error after charging any
uniformly bounded energy. -/
theorem Rate.normalized (h : Rate 0 X) (he : Rate 2 (fun n => Y n-1)) :
    Rate 2 (fun n => X n*Y n-X n) :=
  (h.mul he).congr (Eventually.of_forall fun _ => by ring)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
