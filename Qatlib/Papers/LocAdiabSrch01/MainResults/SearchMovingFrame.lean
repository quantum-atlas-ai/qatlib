/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchWorkload
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rotating coordinates for the local search clock

With speed `ε g²` in Eq. (17) of [RolandCerf2002], the search axis
rotates at the constant angular speed `2 ε √(N-1)/N`. Keeping both
directions perpendicular to the axis permits a sharper endpoint
estimate than a maximum over the entire run.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

open Set

/-- Signed projection onto the instantaneous ground axis. -/
def axial (R s : ℝ) (v : QState (Fin 2)) : ℝ := 1 - 2 * leakage R s v

/-- Signed in-plane component perpendicular to the instantaneous ground axis. -/
def lateral (R s : ℝ) (v : QState (Fin 2)) : ℝ :=
  (fieldZ R s * coherence v - fieldX R s * imbalance v) / gap R s

/-- Angular velocity of the axis under the local schedule. -/
def angularSpeed (ε R : ℝ) := 2 * turnFactor R * ε

variable {R ε s T t : ℝ} {σ : ℝ → ℝ} {v : ℝ → QState (Fin 2)}

/-- The change of coordinates is orthogonal, including at both endpoints. -/
theorem moving_sphere (hR : 1 < R) (s : ℝ) {u : QState (Fin 2)} (hu : Normalized u) :
    axial R s u ^ 2 + lateral R s u ^ 2 + transverse u ^ 2 = 1 := by
  have hg : 0 < gap R s := Real.sqrt_pos.mpr (gapSq_pos hR)
  have hsq : gap R s ^ 2 = fieldX R s ^ 2 + fieldZ R s ^ 2 := by
    rw [gap, Real.sq_sqrt (gapSq_pos hR).le, field_length hR]
  have he : axial R s u =
      (fieldZ R s * imbalance u + fieldX R s * coherence u) / gap R s := by
    rw [axial, leakage]
    ring
  rw [he, lateral, div_pow, div_pow, ← add_div, hsq]
  have hp : 0 < fieldX R s ^ 2 + fieldZ R s ^ 2 := hsq ▸ pow_pos hg 2
  field_simp
  linear_combination (fieldX R s^2 + fieldZ R s^2) * sphere hu

private theorem lateral_rule {a b c d g w x y z k : ℝ} (hg : 0 < g)
    (h : g^2 = a^2+b^2) (hr : g*w = a*c+b*d) (hk : a*d-b*c = 2*k) :
    ((d*x + b*(-b*y) - (c*z+a*(a*y)))*g - (b*x-a*z)*w) / g^2 =
      2*k/g^2 * ((b*z+a*x)/g) - g*y := by
  field_simp
  linear_combination (d*x-c*z+g^2*y)*h - (b*x-a*z)*hr + (a*x+b*z)*hk

private theorem lateral_rate (hR : 1 < R) {d : ℝ} (hσ : HasDerivAt σ d t)
    (hv : Evolves (fun t => block R (σ t)) v T) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => lateral R (σ u) (v u))
      (2*(turnFactor R * d) / gap R (σ t)^2 * axial R (σ t) (v t) -
        gap R (σ t) * transverse (v t)) t := by
  obtain ⟨hx, _, hz⟩ := coordinate_motion hv ht
  have h₁ : HasDerivAt (fun u => fieldX R (σ u)) (-(2*d)*turnFactor R) t := by
    convert! (((hσ.const_sub 1).const_mul 2).mul_const (turnFactor R)) using 1
    ring
  have h₂ : HasDerivAt (fun u => fieldZ R (σ u)) (2*d*((R-1)/R)) t := by
    convert! ((((hσ.const_sub 1).const_mul 2).mul_const ((R-1)/R)).const_sub 1) using 1
    ring
  have hg : 0 < gap R (σ t) := Real.sqrt_pos.mpr (gapSq_pos hR)
  have h := gap_rate hR hσ
  have heq : (fun u => gap R (σ u)^2) =
      fun u => fieldX R (σ u)^2 + fieldZ R (σ u)^2 := by
    funext u
    rw [gap, Real.sq_sqrt (gapSq_pos hR).le, field_length hR]
  have h' := h.fun_pow 2
  rw [heq] at h'
  have hr := h'.unique ((h₁.pow 2).add (h₂.pow 2))
  have ha : axial R (σ t) (v t) =
      (fieldZ R (σ t) * imbalance (v t) + fieldX R (σ t) * coherence (v t)) / gap R (σ t) := by
    rw [axial, leakage]
    ring
  rw [ha]
  convert! ((h₂.mul hx).sub (h₁.mul hz)).div h hg.ne' using 1
  symm
  apply lateral_rule hg (congrFun heq t)
  · norm_num at hr
    linarith only [hr]
  · unfold fieldX fieldZ
    ring

/-- Exact precession in the moving frame. The local speed makes the
coupling `angularSpeed ε R` independent of elapsed time. -/
theorem moving_motion (hR : 1 < R)
    (hσ : HasDerivAt σ (localRate ε R (σ t)) t)
    (hv : Evolves (fun t => block R (σ t)) v T) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => axial R (σ u) (v u))
        (-angularSpeed ε R * lateral R (σ t) (v t)) t ∧
    HasDerivAt (fun u => lateral R (σ u) (v u))
        (angularSpeed ε R * axial R (σ t) (v t) - gap R (σ t) * transverse (v t)) t ∧
    HasDerivAt (fun u => transverse (v u))
        (gap R (σ t) * lateral R (σ t) (v t)) t := by
  have hg : 0 < gap R (σ t) := Real.sqrt_pos.mpr (gapSq_pos hR)
  have hs : gap R (σ t)^2 = gapSq R (σ t) := Real.sq_sqrt (gapSq_pos hR).le
  refine ⟨?_, ?_, ?_⟩
  · convert! ((leakage_rate hR hσ hv ht).const_mul 2).const_sub 1 using 1
    rw [angularSpeed, lateral, localRate, ← hs]
    field_simp
  · convert! lateral_rate hR hσ hv ht using 1
    rw [angularSpeed, localRate, ← hs]
    field_simp
  · rw [lateral, mul_div_cancel₀ _ hg.ne']
    exact (coordinate_motion hv ht).2.1

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
