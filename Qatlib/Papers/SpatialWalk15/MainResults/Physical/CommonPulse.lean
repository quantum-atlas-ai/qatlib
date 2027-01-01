/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RobustExchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common clock for calibrated search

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

/-- At a clock fixed by a nominal overlap a, the state is close to the
same terminal ray. The constants do not depend on the dimension. -/
theorem Prepared.common_state (h : Prepared H s w z c ε)
    (hc : c ≤ 1/2) (ha : 0 < a) (hb : ε ≤ 2*a) (hd : |ε-a| ≤ b*a)
    (ht : 0 ≤ t) (ht' : a*t = Real.pi/2) (hσ : |σ| = 1) :
    ∃ q : ℂ, ‖q‖ = 1 ∧
      ‖walk ((σ:ℂ) • plusOracle H (calibration H z ε) w) t s - q • direction z‖ ≤
        288*a+80*c+20*b := by
  obtain ⟨y,hy⟩ := h.correct
  have hh := oracle_hermitian h.gap.hermitian (calibration H z ε) w
  have he := h.frequency_error ha hb hd
  have hf := coefficient_change _ (direction z) (by rw [h.direction_unit]; norm_num)
    (hy.forward_bound h) he
  have hr := coefficient_change _ (s+y) (hy.norm_le h hc) (hy.residual h) he
  obtain ⟨q,hq,hs⟩ := signed_exchange hh hσ ht ht' hf hr
  have ho := hh.smul (show IsSelfAdjoint (σ:ℂ) from Complex.conj_ofReal σ)
  refine ⟨q,hq,(propagate ho _ hy.input hs).trans ?_⟩
  have h₀ : 0 ≤ b := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hd) ha
  have h₁ := h.gap.bounds.1
  have h₂ : 2*t*a ≤ 4 := by linarith [Real.pi_le_four]
  have hm := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 68*a+20*c+5*b from by positivity)
  obtain ⟨hi,hu⟩ := h.small_errors hc ha hb
  linarith [mul_le_mul_of_nonneg_left hu ht]

/-- A lower bound uniform in the allowed overlap window. -/
theorem Prepared.pulse (h : Prepared H s w z c ε)
    (hc : c ≤ 1/2) (ha : 0 < a) (hb : ε ≤ 2*a) (hd : |ε-a| ≤ b*a)
    (ht : 0 ≤ t) (ht' : a*t = Real.pi/2) (hσ : |σ| = 1) :
    1-(578*a+162*c+40*b) ≤ searchProb H s w (calibration H z ε) t σ := by
  obtain ⟨q,hq,he⟩ := h.common_state hc ha hb hd ht ht' hσ
  have hh := (oracle_hermitian h.gap.hermitian (calibration H z ε) w).smul
    (show IsSelfAdjoint (σ:ℂ) from Complex.conj_ofReal σ)
  have hr := read_error h.unit ((walk_norm hh _ s).trans h.gap.unit) h.direction_unit hq he
  rw [h.direction_target,Complex.norm_real,Real.norm_eq_abs,sq_abs,abs_le] at hr
  unfold searchProb
  linarith [h.high.1,hr.1]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
