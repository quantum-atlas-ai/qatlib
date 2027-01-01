/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Momentum.History
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Realizing every matching polynomial history by actual momentum phases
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



theorem phase_ratio {z w : ℂ} (h : ‖w‖ = ‖z‖) :
    exp (I * (Complex.arg (w/z):ℂ)) * z = w := by
  by_cases hz : z = 0
  · subst z
    have hw : w = 0 := norm_eq_zero.mp (by simpa using h)
    simp [hw]
  have hu : ‖w/z‖ = 1 := by rw [norm_div, h, div_self (norm_ne_zero_iff.mpr hz)]
  have he := Complex.norm_mul_exp_arg_mul_I (w/z)
  rw [hu, Complex.ofReal_one, one_mul, mul_comm (Complex.arg (w/z):ℂ)] at he
  rw [he, div_mul_cancel₀ _ hz]

/-- The phase is immaterial on an input mode of amplitude zero. -/
def phases (a : ℕ → Fin n → ℂ) (t : ℕ) (p : Idx n) : ℝ :=
  Complex.arg (encode t (a t) p / encode t (a (t-1)) p)

variable [NeZero n]

theorem matched (t : ℕ) (a b : Fin n → ℂ)
    (h : ∀ z : ℂ, z^n = (-1:ℂ)^t → ‖tiPolyEval b z‖ = ‖tiPolyEval a z‖) (p : Idx n) :
    ‖encode t b p‖ = ‖encode t a p‖ := by
  by_cases hp : p.val%2 = t%2
  · simp only [encode, ite_eq_left hp, norm_mul, h _ (ti_momentum_root_active n t p hp)]
  · simp [encode, hp]

theorem trajectory (a : ℕ → Fin n → ℂ) (h₀ : a 0 = tiDirichletVec n)
    (hm : ∀ t < k, ∀ z : ℂ, z^n = (-1:ℂ)^(t+1) →
      ‖tiPolyEval (a (t+1)) z‖ = ‖tiPolyEval (a t) z‖)
    (t : ℕ) (ht : t ≤ k) : psi n (phases a) t = encode t (a t) := by
  induction t with
  | zero => rw [psi, h₀, start_encode]
  | succ t ih =>
    rw [psi, ih (by omega), query_encode]
    ext p : 1
    exact phase_ratio (matched (t+1) _ _ (hm t ht) p)

theorem sufficient (h : History n k) : ExactInvariantAlgorithm n k := by
  obtain ⟨a, h₀, hk, hm⟩ := h
  refine ⟨phases a, fun p => ?_⟩
  rw [trajectory a h₀ hm k le_rfl, hk, target_encode]

theorem history_iff (n k : ℕ) [NeZero n] :
    ExactInvariantAlgorithm n k ↔ History n k := ⟨necessary, sufficient⟩

end Qatlib.Papers.OrderedInsert99.MainResults.Momentum
