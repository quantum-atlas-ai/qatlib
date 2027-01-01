/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Probe
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Tables
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Separation in the full diamond norm

Every modified truth table changes a matrix-unit response by a multiple
of 1/m at time one. These are width-one Pauli inputs with the same
normalized time.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W]

/-- Precision used in the packing argument. -/
def accuracy (n : ℕ) : ℝ := 1/(128*2^n)

theorem accuracy_pos (n : ℕ) : 0 < accuracy n := by unfold accuracy; positivity

/-- Fixed wire set of the table family, including one extra sign wire. -/
abbrev Sites (n : ℕ) := Option (Fin n)

/-- The m = 2ⁿ distinct row addresses of an input table. -/
def family (f : Table n) (j : Fin (2^n)) := augment f ((numbering n).symm j)

theorem family_scale (f : Table n) : (input (family f)).scale = 1 :=
  input_scale _ (by positivity)

theorem family_bias (f : Table n) (x : Finset (Fin n)) :
    bias (family f) (query x) = walsh f x := by
  rw [bias,← (numbering n).sum_comp]
  simp only [family,Equiv.symm_apply_apply,query_character,walsh,coefficient,uniformMean,
    card_signCube,Fintype.card_fin]

/-- The time-one channel to be approximated. -/
def target (f : Table n) := (input (family f)).spec.flow 1 zero_le_one

private theorem exp_slope {a b : ℝ} (ha : -1 ≤ a) (h : a ≤ b) :
    b-a ≤ 16*(Real.exp (b-1)-Real.exp (a-1)) := by
  have he : Real.exp (-(2:ℝ)) ≥ 1/16 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9,Real.exp_pos 1]
  have hl : 1/16 ≤ Real.exp (a-1) :=
    he.trans (Real.exp_le_exp.mpr (by linarith))
  have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) (Real.exp_pos (a-1)).le
  rw [← Real.exp_add,show b-a+(a-1) = b-1 by ring] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)]

theorem test_bias {s u : Fin m → SignCube W} (hm : 0 < m) (x : Finset W)
    {ε : ℝ} (he : 0 ≤ ε)
    (h : finiteDiamondNorm ((input s).spec.flow 1 zero_le_one -
      (input u).spec.flow 1 zero_le_one) ≤ ENNReal.ofReal ε) :
    |bias s x - bias u x| ≤ 16*ε := by
  have hh := Reset.test he h (probe x)
  rw [LinearMap.sub_apply,probe_flow s hm,probe_flow u hm,← sub_smul,← Complex.ofReal_sub,
    Matrix.traceNorm_smul,Complex.norm_real,Real.norm_eq_abs] at hh
  have ha := abs_le.mp (le_of_mul_le_mul_right hh (probe_pos x))
  rcases le_total (bias s x) (bias u x) with h₀|h₀
  · rw [abs_of_nonpos (sub_nonpos.mpr h₀)]
    linarith only [ha.1,exp_slope (bias_lower s hm x) h₀]
  · rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
    linarith only [ha.2,exp_slope (bias_lower u hm x) h₀]

/-- The target channels separate all 2^(2ⁿ) input tables. -/
theorem separation {f g : Table n}
    (h : finiteDiamondNorm (target f - target g) ≤ ENNReal.ofReal (4*accuracy n)) :
    f = g := by
  by_contra hn
  obtain ⟨x,hx⟩ := walsh_gap hn
  have hh := test_bias (s := family f) (u := family g) (by positivity) (query x)
    (mul_nonneg (by norm_num) (accuracy_pos _).le) h
  rw [family_bias,family_bias,accuracy] at hh
  have he : 16*(4*(1/(128*2^n:ℝ))) < 2/2^n := by field_simp; norm_num
  exact (not_lt_of_ge hx) (hh.trans_lt he)

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
