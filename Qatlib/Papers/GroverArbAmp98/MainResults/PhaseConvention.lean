/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroverArbAmp98.MainResults.AddressedSearch

@[expose] public section

/-!
# The zero-address sign in the arbitrary-amplitude algorithm

The zero-address phase flip on p. 2 of arXiv:quant-ph/9807027v2
is minus the reflection used for positive mean inversion. This
gives one global minus sign per Grover iteration. We retain that
factor in the amplitudes and remove it only for the Born readout.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroverArbAmp98.MainResults.PhaseConvention

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Papers.GroverSearch96.MainResults
open Qatlib.Papers.GroverArbAmp98.MainResults.AddressedSearch
open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics
open Qatlib.Papers.GroverArbAmp98.MainResults.ReadoutPair

/-- The operation described as rotating the zero address by pi. -/
def flipZero (n : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  diagonal fun i => if i = ZeroStr n then (-1 : ℂ) else 1

/-- The described center pulse has the opposite global sign. -/
theorem flip_sign (n : ℕ) : flipZero n = -ZeroPhaseReflection n := by
  ext i j
  by_cases hi : i = ZeroStr n <;> by_cases h : i = j <;>
    simp [flipZero, ZeroPhaseReflection, diagonal_apply, hi, h] <;> grind

/-- Read the three gates in part 2B literally. -/
def literal (n : ℕ) : Circuit (Reg n) :=
  [Step.query, Step.gate (HadamardN n), Step.gate (flipZero n), Step.gate (HadamardN n)]

private theorem run_scaled {n : ℕ} (O : Matrix (Reg n) (Reg n) ℂ) (C : Circuit (Reg n))
    (c : ℂ) (v : QState (Reg n)) : Run O C (c • v) = c • Run O C v := by
  induction C generalizing v with
  | nil => rfl
  | cons g C ih =>
    cases g <;> simp only [Run, ApplyGate, mulVec_smul, ih]

/-- At an arbitrary number of iterations the two conventions differ by
the scalar `(-1)^t` on the whole state, for every input. -/
theorem repeated_sign (n t : ℕ) (O : Matrix (Reg n) (Reg n) ℂ) (v : QState (Reg n)) :
    Run O (RepeatCircuit (literal n) t) v =
      (-1 : ℂ) ^ t • Run O (GroverCircuit (Reg n) t) v := by
  have he (w : QState (Reg n)) :
      Run O (literal n) w = (-1 : ℂ) • Run O (ExpandedStep n) w := by
    simp only [literal, flip_sign, ExpandedStep, DiffusionCircuit, Run, ApplyGate,
      neg_mulVec, mulVec_neg, neg_one_smul]
  rw [← run_expandedCircuit]
  unfold ExpandedCircuit
  induction t generalizing v with
  | zero => simp [RepeatCircuit]
  | succ t ih =>
    rw [RepeatCircuit, RepeatCircuit, run_append, run_append, he, run_scaled,
      ih, smul_smul, pow_succ']

variable {r m n : ℕ} (e : (Fin r ⊕ Fin m) ≃ Reg n)

/-- The literal circuit and the local clean-workspace implementation
have identical marked readout at all integer times. -/
theorem literal_readout (x : Amps r m) (t : ℕ) :
    MeasureProb (Run (SetOracle (marked e)) (RepeatCircuit (literal n) t)
      (relabelState e (joinSearchAmps x))) (marked e) = read x t := by
  rw [repeated_sign, data_run]
  let v := Run (arbitraryPhaseOracle r m) (RepeatCircuit (arbitraryIteration r m) t)
    (joinSearchAmps x)
  have hp : MeasureProb ((-1 : ℂ) ^ t • relabelState e v) (marked e) =
      MeasureProb (relabelState e v) (marked e) := by
    simp [MeasureProb, BornProb]
  exact hp.trans (measureProb_relabelState e v _)

/-- Normalized amplitudes remain normalized on the entire addressed
register. This checks both the input promise and the output readout model. -/
theorem output_normalized (x : Amps r m)
    (hx : probMarked x + probUnmarked x = 1) (t : ℕ) :
    Normalized (output e x t) := by
  have hv : Normalized (joinSearchAmps x) := by
    simpa only [Normalized, Fintype.sum_sum_type, joinSearchAmps, Sum.elim_inl, Sum.elim_inr,
      probMarked, probUnmarked, Complex.normSq_eq_norm_sq] using hx
  have hc : 0 < Fintype.card (Reg n) := by rw [card_reg]; positivity
  rw [output_data]
  exact normalized_clean_embed _ _ ((isUnitaryCircuit_groverCircuit hc t).normalized_run
    (setOracle_unitary (marked e)) (normalized_relabelState e hv))

end Qatlib.Papers.GroverArbAmp98.MainResults.PhaseConvention
