/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushOccupation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Size-independent control of the three residual powers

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

/-- Crude absolute bounds suffice for the commutator estimates. -/
theorem coefficients (ha : Band a) :
    |fourthPower| ≤ 2 ∧ |a-trap| ≤ 2 ∧ |drift| ≤ 3 := by
  have hh := NumberData.fourth_bounds
  norm_num [NumberData.den,Set.mem_Icc] at hh
  have hu : trap ∈ Set.Icc (0:ℝ) 2 := by
    have hl := slope_range.1
    have hr := slope_range.2
    unfold trap
    rw [Set.mem_Icc,le_div_iff₀ (sq_pos_of_pos width_pos),div_le_iff₀ (sq_pos_of_pos width_pos)]
    unfold width at *
    constructor <;> linarith only [hl,hr]
  have hb := well_coefficients.2
  unfold drift pivot
  simp only [abs_le]
  exact ⟨by constructor <;> linarith only [hh.1,hh.2],
    by constructor <;> linarith only [ha.1,ha.2,hu.1,hu.2],
    by constructor <;> linarith only [hb.1,hb.2,hu.1,hu.2]⟩

/-- Linear control of an arbitrary combination of the three inputs. -/
theorem residual_le (ha : Band a) (hx : |x| ≤ L) (hy : |y| ≤ L) (hz : |z| ≤ L) :
    |fourthPower*x+(a-trap)*y+drift*z| ≤ 7*L := by
  obtain ⟨hu,hv,hw⟩ := coefficients ha
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  linarith only [mul_le_mul hu hx (abs_nonneg _) (by norm_num),
    mul_le_mul hv hy (abs_nonneg _) (by norm_num),mul_le_mul hw hz (abs_nonneg _) (by norm_num)]

/-- The quartic has range four and grows no faster than the square of the
occupation weight, regardless of the spin boundary. -/
theorem remainder_local (ha : Band a) (n i : ℕ) (f : ℕ → ℝ)
    (h : ∀ j, i ≤ j+4 → j ≤ i+4 → |f j| ≤ L) :
    |remainder n a f i| ≤ 175*mark i^2*L := by
  have hh := residual_le ha (power_four n 4 i f le_rfl h)
    (power_four n 2 i f (by decide) h) (power_four n 1 i f (by decide) h)
  simp only [remainder,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [hh]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
