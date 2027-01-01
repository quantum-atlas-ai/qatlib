/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushSlopes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The kinetic coefficient including the half-step shift of each edge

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
open Bifurcation
variable {W V : ℝ → ℝ → ℝ}

/-- The outgoing edge uses the left midpoint in the variable counting zeros. -/
def halfSite (n i : ℕ) := pos n i-core n^3/2

/-- The last outgoing edge vanishes. The midpoint belongs to the closed
physical interval at all sites. -/
theorem half_range (hi : i ≤ n) : halfSite n i ∈ Set.Icc (0:ℝ) 1 := by
  have h : core n^3 = 1/N n := (eq_div_iff (size_pos n).ne').mpr (by rw [mul_comm,core_cube])
  have hp := size_pos n
  have he : halfSite n i = ((n:ℝ)-i)/N n := by
    rw [halfSite,pos,h]
    field_simp
    ring
  rw [he]
  exact ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast hi)) hp.le,
    (div_le_one hp).mpr (by unfold N;linarith only [Nat.cast_nonneg (α := ℝ) i])⟩

/-- The midpoint carries the same first variation as the physical site. -/
theorem jet_half : Jet halfSite Oscillator.center (-1) := by
  have hs : Rate 2 (fun n => core n^3/2-0) := by
    simpa only [sub_zero,div_eq_mul_inv] using ((power_rate 3).lower
      (by decide : 2 ≤ 3)).right (2:ℝ)⁻¹
  simpa only [sub_zero] using! jet_pos.sub (jet_time hs)

/-- Slope of the transverse span in the signed Hamming orientation. -/
def spanTerm := (2*Oscillator.center-1)/(2*Critical.span Oscillator.center)

/-- Linear correction of the kinetic coefficient. -/
def kineticTerm := drive critical*spanTerm

/-- Taking the square root after moving to the actual edge retains
quadratic accuracy even at the remote endpoints. -/
theorem jet_edge : Jet (fun n i => Critical.span (halfSite n i))
    (Critical.span Oscillator.center) spanTerm := by
  have hh := jet_half.mul ((jet_const 1).sub jet_half)
  have hh' := hh.sqrt (mul_pos center_in.1 (sub_pos.mpr center_in.2))
    (Eventually.of_forall fun _ _ hi =>
      mul_nonneg (half_range hi).1 (sub_nonneg.mpr (half_range hi).2))
  have he : (-1:ℝ)*(1-Oscillator.center)+Oscillator.center*(0 - -1) =
      2*Oscillator.center-1 := by ring
  rw [he] at hh'
  exact hh'

/-- Expansion of the physical edge tension with a common first derivative
and a globally polynomial remainder. -/
theorem NearTime.tension (hs : NearTime S) :
    Jet (fun n i => Oscillator.tension n (S n) i) kineticRate kineticTerm := by
  have hv : Rate 2 (fun n => drive (S n)-drive critical) := by
    unfold NearTime at hs
    refine (hs.left (-1/2)).congr (Eventually.of_forall fun n => ?_)
    rw [drive,drive]
    ring
  have hh := (jet_time hv).mul jet_edge
  rw [zero_mul,zero_add] at hh
  simpa only [Oscillator.tension_span,halfSite] using! hh

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
