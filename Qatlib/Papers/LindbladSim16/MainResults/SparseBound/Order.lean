/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBound.Oracle
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Witness

@[expose] public section

/-!
# Failure of an m-independent sparse query bound

The family has one system qubit and one nonzero per row and column.
The promised global size is 2m and the time is 1/m. Choosing m=4ᵏ
makes every entry integral and lets the requested precision tend to zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBound

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {m q : ℕ}

open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

variable {H : Type} [Fintype H] [DecidableEq H]

open Filter

/-- Restrict the large entry to an exact power of two. -/
theorem integral_amplitude (k : ℕ) :
    Real.sqrt ((2^(2*k):ℕ):ℝ) = 2^k := by
  rw [mul_comm 2 k,pow_mul,Nat.cast_pow,Real.sqrt_sq (by positivity)]
  push_cast
  rfl

theorem error_small (k : ℕ) : GateBound.accuracy k ≤ 1/16 := by
  have he : (1:ℝ) ≤ 2^k := one_le_pow₀ one_le_two
  rw [GateBound.accuracy]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [he])

theorem log_size {k : ℕ} (hk : 0 < k) :
    0 ≤ Real.log (2/GateBound.accuracy k) ∧ Real.log (2/GateBound.accuracy k) ≤ 9*k := by
  have he : 2/GateBound.accuracy k = (2:ℝ)^(8+k) := by
    rw [GateBound.accuracy,pow_add,div_div_eq_mul_div,div_one]
    ring
  rw [he,Real.log_pow]
  push_cast
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨mul_nonneg (by positivity) (Real.log_pos one_lt_two).le,by
    linarith only [h,mul_le_mul_of_nonneg_left
      (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9])
      (show (0:ℝ) ≤ 8+k by positivity)]⟩

private theorem unavailable {C : ℝ} (hc : 0 ≤ C) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℕ,
      (q:ℝ) ≤ C*2*(Real.log (2/GateBound.accuracy k))^d →
      512*(q:ℝ)^2 < ((2^(2*k):ℕ):ℝ) := by
  filter_upwards [GateBound.polynomial (512*(C*2*9^d)^2) (2*d),
    eventually_ge_atTop 1] with k hp hk
  intro q hq
  have hx := log_size hk
  have hu := hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 d)
    (by positivity))
  have hl : (2:ℝ)^k ≤ ((2^(2*k):ℕ):ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_iff_right one_lt_two).mpr (show k ≤ 2*k by omega)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
    (show (0:ℝ) ≤ 512 by norm_num)).trans_lt ?_
  rw [mul_comm 2 d,pow_mul (k:ℝ)] at hp
  exact lt_of_eq_of_lt (by rw [mul_pow (9:ℝ)]; ring) (hp.trans_le hl)

/-- Eq. (13) cannot hold as a uniform query estimate for the stated
position/value model. For every polynomial degree and constant a
promised input forces an error visible in reference dimension two. -/
theorem equation13_false {C : ℝ} (hc : 0 ≤ C) (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (A : Type) [Fintype A] [DecidableEq A]
      (V : Matrix (A × Fin 2) (Fin 2) ℂ) (hv : IsIsometry V)
      (L : List (Access (2^(2*k)) (A × Fin 2))),
      (L.length:ℝ) ≤ C*2*(Real.log (2/GateBound.accuracy k))^d →
      ∃ j b, (1/((2^(2*k):ℕ):ℝ))*(model j b).size = 2 ∧
        ∃ X : Joint 2 2, X.traceNorm = 1 ∧ GateBound.accuracy k <
          (tensorLeft ((output V hv L j b).map - target j b) X).traceNorm := by
  filter_upwards [unavailable hc d] with k hk
  intro A _ _ V hv L hL
  have h : ∃ j b, ¬ finiteDiamondNorm ((output V hv L j b).map - target j b) ≤
      ENNReal.ofReal (GateBound.accuracy k) := by
    by_contra he
    push Not at he
    exact (not_lt_of_ge (sparse_lower hv L (GateBound.accuracy_pos k).le
      (error_small k) he)) (hk _ hL)
  obtain ⟨j,b,hb⟩ := h
  exact ⟨j,b,scaled j b,GateBound.normalized_test (GateBound.accuracy_pos k).le hb⟩

end Qatlib.Papers.LindbladSim16.MainResults.SparseBound
