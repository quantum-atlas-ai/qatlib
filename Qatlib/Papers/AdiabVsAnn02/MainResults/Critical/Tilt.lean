/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Correction
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Drift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Shifts of both local amplitudes and their linear variations
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}

/-- Ratio of the shifted and original reference amplitudes. The offset is in lattice units. -/
def tilt (n i : ℕ) (s : ℝ) (b : Fin 2) (t : ℝ) :=
  if b = 0 then ratio s (argument n i+t/N n)/ratio s (argument n i) else 1

/-- Dimensionless derivative of the local root amplitude ratio. -/
def skew (n i : ℕ) (s : ℝ) (b : Fin 2) :=
  if b = 0 then (1-s)*s/radial s (argument n i) else 0

/-- The derivative is bounded uniformly, even when the transverse parameter is small. -/
theorem skew_range (n i : ℕ) (hs : s ∈ Set.Ico (0:ℝ) 1) (b : Fin 2) :
    skew n i s b ∈ Set.Icc (0:ℝ) 1 := by
  have hc := sub_pos.mpr hs.2
  have hr := hc.trans_le (radial_lower s (argument n i))
  rw [skew]
  split
  · exact ⟨div_nonneg (mul_nonneg hc.le hs.1) hr.le,(div_le_one hr).mpr
      ((mul_le_of_le_one_right hc.le hs.2.le).trans (radial_lower _ _))⟩
  exact ⟨le_rfl,zero_le_one⟩

/-- Signed first correction for either root state on a neighboring layer. -/
theorem tilt_remainder (n i : ℕ) (hs : s ∈ Set.Ico (0:ℝ) 1) (b : Fin 2)
    (ht : |t| = 1) :
    tilt n i s b t-1+skew n i s b*t/(N n*(1-s)) ∈
      Set.Icc (0:ℝ) ((1/(N n*(1-s)))^2) := by
  have hn := size_pos n
  have hc := sub_pos.mpr hs.2
  by_cases hb : b = 0
  · rw [tilt,skew,ite_eq_left hb,ite_eq_left hb]
    have hr := hc.trans_le (radial_lower s (argument n i))
    have he := ratio_change hs (argument n i) (argument n i+t/N n)
    rw [add_sub_cancel_left,show s*(t/N n)/radial s (argument n i) =
      (1-s)*s/radial s (argument n i)*t/(N n*(1-s)) by field_simp,
      show t/N n/(1-s)=t/(N n*(1-s)) by field_simp,div_pow,show t^2 = 1 by rw [← sq_abs,ht,one_pow]] at he
    rw [div_pow,one_pow]
    exact he
  simp only [tilt,skew,ite_eq_right hb,sub_self,zero_mul,zero_div,add_zero]
  exact ⟨le_rfl,sq_nonneg _⟩

/-- The reference amplitude at an actual neighboring site. -/
theorem tilt_link (n i j : ℕ) (hs : s < 1) (b : Fin 2)
    (ht : t = (i:ℝ)-j) : tilt n i s b t * axis n i s b = axis n j s b := by
  have he : argument n i+t/N n = argument n j := by
    rw [ht,argument,argument,pos,pos]
    ring
  rw [tilt,axis,axis,he]
  split
  · exact div_mul_cancel₀ _ (ratio_pos hs _).ne'
  exact one_mul _

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
