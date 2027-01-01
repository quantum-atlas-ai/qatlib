/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Momentum.Endpoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An invariant phase schedule produces matching polynomial absolute values
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Momentum

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Finset
open scoped Matrix
open Complex (I exp)

variable {n k j : ℕ}



/-- Polynomial feasibility in forward powers, with fixed initial and terminal
coefficients and no independent energy or normalization hypothesis. -/
def History (n k : ℕ) : Prop :=
  ∃ a : ℕ → Fin n → ℂ,
    a 0 = tiDirichletVec n ∧ a k = unitVector n ∧
    ∀ t < k, ∀ z : ℂ, z^n = (-1:ℂ)^(t+1) →
      ‖tiPolyEval (a (t+1)) z‖ = ‖tiPolyEval (a t) z‖

variable [NeZero n]

theorem psi_supported (α : ℕ → Idx n → ℝ) (t : ℕ) :
    Supported t (psi n α t) := by
  induction t with
  | zero => exact start_supported _
  | succ t ih =>
    intro p hp
    rw [psi, query_decode ih, phaseApply, supported (t+1) _ p hp, mul_zero]

theorem psi_norm (α : ℕ → Idx n → ℝ) (t : ℕ) :
    ∑ p, Complex.normSq (psi n α t p) = 1 := by
  induction t with
  | zero => exact start_norm n
  | succ t ih =>
    rw [psi, phase_preserves, query_norm (psi_supported α t), ih]

theorem state_encode (α : ℕ → Idx n → ℝ) (t : ℕ) :
    encode t (decode (psi n α t)) = psi n α t := encode_decode (psi_supported α t)

theorem magnitude (α : ℕ → Idx n → ℝ) (t : ℕ) (z : ℂ)
    (hz : z^n = (-1:ℂ)^(t+1)) :
    ‖tiPolyEval (decode (psi n α (t+1))) z‖ =
    ‖tiPolyEval (decode (psi n α t)) z‖ := by
  obtain ⟨p, rfl, hp⟩ := ti_source_root_mode n (t+1) _ hz
  have he : ‖encode (t+1) (decode (psi n α (t+1))) p‖ =
      ‖encode (t+1) (decode (psi n α t)) p‖ := by
    rw [state_encode, ← query_decode (psi_supported α t), psi, phase_norm]
  simp only [encode, ite_eq_left hp, norm_mul] at he
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  exact mul_left_cancel₀ (by simp [hn.ne']) he

theorem necessary (h : ExactInvariantAlgorithm n k) : History n k := by
  obtain ⟨α, hα⟩ := h
  refine ⟨fun t => decode (psi n α t), start_decode n, ?_, fun t _ z hz => magnitude α t z hz⟩
  dsimp only
  rw [show psi n α k = targetAmp n (k%2) from funext hα, target_decode]

end Qatlib.Papers.OrderedInsert99.MainResults.Momentum
