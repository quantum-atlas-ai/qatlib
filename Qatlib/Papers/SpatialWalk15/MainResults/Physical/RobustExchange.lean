/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.UniformTop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Changing the nominal clock in the exchange estimate

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

omit [DecidableEq V] in
/-- Changing the exchange coefficient costs its error times the norm of
the opposite trial vector. -/
theorem coefficient_change (x y : EuclideanSpace ℂ V) (hu : ‖y‖ ≤ 5)
    (hx : ‖x-(a:ℂ) • y‖ ≤ η) (he : |a-b| ≤ δ) :
    ‖x-(b:ℂ) • y‖ ≤ η + 5*δ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((a:ℂ) • y) _).trans (add_le_add hx ?_)
  rw [← sub_smul,← Complex.ofReal_sub,scale_norm,mul_comm]
  exact mul_le_mul hu he (abs_nonneg _) (by norm_num)

/-- The amplitude and its square are both close to one when the
spectral ratio is small. -/
theorem Prepared.high (h : Prepared H s w z c ε) :
    1-(ε+2*c) ≤ amplitude H z ^ 2 ∧ amplitude H z ^ 2 ≤ amplitude H z := by
  obtain ⟨hc,hl⟩ := h.gap.bounds
  have he : 1-2*c ≤ floorProb c := by
    rw [floorProb,le_div_iff₀ (by positivity)]
    nlinarith
  have hu : ε^2 * floorProb c ≤ ε :=
    (mul_le_of_le_one_right (sq_nonneg _) (floor_range hc hl).2).trans
      (by nlinarith [h.small.1,h.small.2])
  exact ⟨by linarith [h.amp_sq],by nlinarith [h.amp_pos,h.amp_le]⟩

/-- A shift in the input overlap and a nonzero spectral ratio both
contribute to the error in the splitting. -/
theorem Prepared.frequency_error (h : Prepared H s w z c ε)
    (ha : 0 < a) (hb : ε ≤ 2*a) (hd : |ε-a| ≤ b*a) :
    |ε*amplitude H z - a| ≤ (4*a+4*c+b)*a := by
  have he : 1-amplitude H z ≤ 2*a+2*c := by linarith [h.high.1,h.high.2]
  have hs := abs_le.mp hd
  have hu := mul_le_mul hb he (sub_nonneg.mpr h.amp_le) (by positivity)
  have hv := mul_le_of_le_one_right h.small.1.le h.amp_le
  have hc := h.gap.bounds.1
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hc ha.le]

/-- The cost of the physical pulse before changing its nominal frequency. -/
theorem Prepared.small_errors (h : Prepared H s w z c ε) (hc : c ≤ 1/2)
    (ha : 0 < a) (hb : ε ≤ 2*a) :
    4*ε/(1-c) ≤ 16*a ∧ 6*ε^2/(1-c) ≤ 48*a^2 := by
  have hp := sub_pos.mpr h.gap.bounds.2
  rw [div_le_iff₀ hp,div_le_iff₀ hp]
  constructor
  · nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg a),pow_le_pow_left₀ h.small.1.le hb 2]

/-- Uniform norm control on the corrected input, independent of dimension. -/
theorem Corrects.norm_le (h : Prepared H s w z c ε)
    (hy : Corrects H s w z y c ε) (hc : c ≤ 1/2) : ‖s+y‖ ≤ 5 := by
  refine (norm_add_le _ _).trans ?_
  rw [h.gap.unit]
  have hv : 4*ε/(1-c) ≤ 4 := by
    rw [div_le_iff₀ (sub_pos.mpr h.gap.bounds.2)]
    linarith [h.small.2]
  linarith [hy.2.2]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
