/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.PhaseGap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Handling unconstrained translations and global phases
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

/-- The unit phase preserves pointwise magnitudes. -/
theorem kick_norm (P : ℝ[X]) (v : Packet) (x : ℝ) :
    ‖kick P v x‖ = ‖v x‖ := by
  simp [kick_apply,Complex.norm_exp]

/-- Removing the phases from two nonnegative envelopes can only
decrease their Hilbert distance. -/
theorem envelope (b : ContDiffBump (0:ℝ)) (s : ℝ) (P Q : ℝ[X]) :
    ‖translation s (cutoff b) - cutoff b‖ ≤
      ‖kick P (translation s (cutoff b)) - kick Q (cutoff b)‖ := by
  apply Packet.mono
  intro x
  have he := abs_norm_sub_norm_le (kick P (translation s (cutoff b)) x) (kick Q (cutoff b) x)
  rw [kick_norm,kick_norm,translation_eval,cutoff_eval,cutoff_eval,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg b.nonneg,Real.norm_of_nonneg b.nonneg] at he
  rw [sub_eval,translation_eval,cutoff_eval,cutoff_eval,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sub_eval]
  exact he

/-- If a translated phase is accurate, the untranslated
phase already has at most twice that error. -/
theorem discard_shift (b : ContDiffBump (0:ℝ)) (s : ℝ) (P Q : ℝ[X]) :
    error (P-Q) (cutoff b) ≤
      2*‖kick Q (cutoff b) - kick P (translation s (cutoff b))‖ := by
  rw [error_sub,norm_sub_rev (kick Q (cutoff b)),two_mul]
  rw [← sub_add_sub_cancel _ (kick P (translation s (cutoff b)))]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev]
  exact envelope b s P Q

/-- An arbitrary global phase changes only the constant
coefficient of the potential polynomial. -/
theorem phase_adjust (P : ℝ[X]) (c : ℂ) (hc : ‖c‖ = 1) (v : Packet) :
    c • kick P v = kick (P+C (Complex.arg c)) v := by
  have he := Complex.norm_mul_exp_arg_mul_I c
  rw [hc,Complex.ofReal_one,one_mul] at he
  apply Packet.ext
  intro x
  rw [complex_eval,kick_apply,kick_apply,eval_add,eval_C,Complex.ofReal_add,add_mul,
    Complex.exp_add,he,mul_left_comm,mul_assoc]

/-- The positive phase gap persists for every translated
packet and arbitrary free global phase. -/
theorem translated_gap (b : ContDiffBump (0:ℝ)) (n d : ℕ) (hd : n+1 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ l : Nodes, Light l → l.length ≤ n → ∀ s : ℝ,
      ∀ c : ℂ, ‖c‖ = 1 →
        ε ≤ ‖c • kick (derivative ((X:ℝ[X])^d)) (cutoff b) -
          kick (polynomial d l) (translation s (cutoff b))‖ := by
  obtain ⟨ε,he,hf⟩ := phase_gap b n d hd
  refine ⟨ε/2,half_pos he,fun l hl hn s c hc => ?_⟩
  rw [phase_adjust _ c hc]
  have hp := hf l hl hn (Complex.arg c)
  rw [residual,sub_sub] at hp
  linarith only [hp.trans (discard_shift b s _ _)]

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
