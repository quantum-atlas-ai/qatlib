/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A projected gradient estimate accurate to the square of the critical scale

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

variable {X T₁ W : ℕ → ℝ} {C M : ℝ} {v w : ℝ × ℝ} {u₁ u₂ : ℕ → ℝ × ℝ}

/-- A weighted square inequality using precisely one power of the scaled mesh. -/
theorem projection_young (hd : 0 < d) (hu : d ≤ 1) (ht : 0 ≤ T)
    (hx : x^2 ≤ a) (hy : T*y^2 ≤ d*b) :
    T*(x+y)^2 ≤ (1+d)*(T*a)+2*b := by
  have hh := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ d*(1+d)*T)
  apply le_of_mul_le_mul_left _ hd
  linarith only [hh,hy,mul_nonneg ht (sq_nonneg (d*x-y)),
    mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg ht (sq_nonneg y))]

/-- Remove the first-order movement of the ray from a single projected bond. -/
theorem projection_step {v' w' : ℝ × ℝ} (hv : mass₂ v = 1) (hv' : mass₂ v' = 1)
    (hd : 0 < d) (hu : d ≤ 1) (ht : 0 ≤ T) (hc : T*d^2 ≤ 1) (hC : 0 ≤ C)
    (he : mass₂ (v'-v) ≤ C*d*d^2) :
    T*(pair₂ v' w'-pair₂ v w)^2 ≤ (1+d)*(T*mass₂ (w'-w))+
      4*C*(mass₂ w-pair₂ v w^2)+C^2*d*mass₂ w := by
  have hl : 0 ≤ mass₂ w-pair₂ v w^2 := by
    rw [← perpendicular_mass hv]
    exact mass₂_nonneg _
  have hy : T*pair₂ (v'-v) w^2 ≤
      d*(2*C*(mass₂ w-pair₂ v w^2)+C^2*d/2*mass₂ w) := by
    have hh := mul_le_mul_of_nonneg_left (chord_square hv hv' he w) ht
    have h₁ := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ C*d*(mass₂ w-pair₂ v w^2))
    have h₂ : T*d^2*d^2 ≤ 1 := (mul_le_of_le_one_left (sq_nonneg _) hc).trans (pow_le_one₀ hd.le hu)
    have h₃ := mul_le_mul_of_nonneg_right h₂
      (mul_nonneg (mul_nonneg (sq_nonneg C) (sq_nonneg d)) (mass₂_nonneg w))
    linarith only [hh,h₁,h₃]
  have hx := pair_bound₂ v' (w'-w)
  rw [hv',one_mul] at hx
  have hq : pair₂ v' w'-pair₂ v w = pair₂ v' (w'-w)+pair₂ (v'-v) w := by
    simp only [pair₂,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [hq]
  exact (projection_young hd hu ht hx hy).trans_eq (by ring)

/-- The squared root turn is bounded by a constant times the scaled mesh. -/
theorem turn_bound {S : ℕ → ℝ} (h : Centered S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, turn n (S n) ≤ C*Oscillator.mesh n := by
  have ht := h.near.limit.const_sub 1
  have hh : Rate 2 (fun n => turn n (S n)) :=
    ((core_rate.div ht (sub_pos.mpr split_in.2).ne').pow 2).left 8
  obtain ⟨C,hC,hc⟩ := hh
  exact ⟨C,hC,hc.mono fun _ h => (le_abs_self _).trans h⟩

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
