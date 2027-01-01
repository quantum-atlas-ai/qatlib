/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.CommonPulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Corrected rates for a fixed target time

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

/-- A full target phase is allowed. The same real rate works for the
two sign conventions. -/
theorem Gap.pulse (h : Gap H s c) (hw : ‖w‖ = 1) (hc : c ≤ 1/2)
    (ha : 0 < a) (hu : a ≤ 1/4) (hb : b ≤ 1/2)
    (hd : |‖⟪s,w⟫_ℂ‖ - a| ≤ b*a)
    (ht : 0 ≤ t) (ht' : a*t = Real.pi/2) :
    ∃ r : ℝ, 1/2 ≤ r ∧ |r-1| ≤ 2*c ∧
      ∀ σ : ℝ, |σ| = 1 → 1-(578*a+162*c+40*b) ≤ searchProb H s w r t σ := by
  have hv := abs_le.mp hd
  have hi := mul_le_mul_of_nonneg_right hb ha.le
  have hp : 0 < ‖⟪s,w⟫_ℂ‖ := by linarith [hv.1]
  have he : ‖⟪s,w⟫_ℂ‖ ≤ 2*a := by linarith [hv.2]
  obtain ⟨q,hq,hr⟩ := align (s := s) (w := w) rfl hp
  obtain ⟨z,hz⟩ := h.prepare (w := q • w) (by rw [norm_smul,hq,hw,one_mul])
    hr hp (by linarith)
  refine ⟨_,hz.half,?_,?_⟩
  · have h₀ := h.bounds.1
    refine abs_le.mpr ⟨le_trans ?_ hz.correction.1,hz.correction.2.trans ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
    rw [div_le_iff₀ (sub_pos.mpr h.bounds.2)]
    nlinarith
  intro σ hσ
  rw [← search_phase hq]
  exact hz.pulse hc ha he hd ht ht' hσ

/-- Changing the normalized input while keeping the oracle fixed costs
at most twice the initial vector distance. -/
theorem search_change (hh : H.IsHermitian) (hv : ‖v‖ = 1) (hs : ‖s‖ = 1)
    (hw : ‖w‖ = 1) (he : ‖v-s‖ ≤ b) (a t σ : ℝ) :
    |searchProb H s w a t σ - searchProb H v w a t σ| ≤ 2*b := by
  have ho := (oracle_hermitian hh a w).smul
    (show IsSelfAdjoint (σ:ℂ) from Complex.conj_ofReal σ)
  refine read_error hw ((walk_norm ho t s).trans hs)
    ((walk_norm ho t v).trans hv) norm_one ?_
  rwa [one_smul,← map_sub,walk_norm ho,norm_sub_rev]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
