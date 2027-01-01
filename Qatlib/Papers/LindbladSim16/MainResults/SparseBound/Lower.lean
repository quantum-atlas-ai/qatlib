/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBound.Hybrid
public import Qatlib.Papers.LindbladSim16.MainResults.SparseBound.Signal
public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Packing
public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Segment

@[expose] public section

/-!
# A sparse-query lower bound at normalized time two

The output channel may discard every auxiliary system. Its two possible
responses for a fixed address are far apart, forcing a large difference
of the final isometric columns before discard.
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

open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.RepeatedLind23.MainResults.CoherentBath

variable {A : Type} [Fintype A] [DecidableEq A]

theorem response_gap (j : Fin m) {b : ℝ} (hb : 0 ≤ b)
    (h : finiteDiamondNorm (target j false - target j true) ≤ ENNReal.ofReal b) :
    2/3 ≤ b := by
  have ht := Reset.test hb h lowering
  rw [LinearMap.sub_apply,response,response] at ht
  simp only [Bool.false_eq_true,ite_false,ite_true,← sub_smul,Matrix.traceNorm_smul,
    lowering_norm,mul_one] at ht
  have hv := (Complex.re_le_norm _).trans ht
  rw [Complex.sub_re,Complex.one_re,Complex.ofReal_re,Real.exp_neg,← one_div] at hv
  have he : 3 ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp 2]
  linarith only [hv,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) he]

theorem output_distance {V W : Matrix (A × Fin 2) (Fin 2) ℂ}
    (hv : IsIsometry V) (hw : IsIsometry W) :
    finiteDiamondNorm ((reduced V hv).map - (reduced W hw).map) ≤
      ENNReal.ofReal (2*‖V-W‖) := by
  refine (finiteDiamondNorm_le_iff_uniform _ _ _ _ (by positivity)).mpr ?_
  intro r X
  have hu : ‖V‖+‖W‖ ≤ 2 :=
    (add_le_add (IsIsometry.norm_le_one hv) (IsIsometry.norm_le_one hw)).trans_eq (by norm_num)
  exact (discard_error V W X).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) (Matrix.traceNorm_nonneg _))

/-- The channel of a coherent algorithm followed by discarding all
workspace. V may include any preprocessing independent of the hidden input. -/
def output (V : Matrix (A × Fin 2) (Fin 2) ℂ) (hv : IsIsometry V)
    (L : List (Access m (A × Fin 2))) (j : Fin m) (b : Bool) : QuantumChannel 2 2 :=
  reduced (run V j b L) (run_iso hv j b L)

/-- Any coherent row-query simulator, already at additive full-diamond
error 1/16, needs at least √(m/512) queries to this one-sparse family. -/
theorem sparse_lower {V : Matrix (A × Fin 2) (Fin 2) ℂ} (hv : IsIsometry V)
    (L : List (Access m (A × Fin 2))) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1/16)
    (h : ∀ j b, finiteDiamondNorm ((output V hv L j b).map - target j b) ≤
      ENNReal.ofReal ε) :
    (m:ℝ) ≤ 512*(L.length:ℝ)^2 := by
  refine hybrid_lower hv L ?_
  intro j
  have hu := output_distance (run_iso hv j false L) (run_iso hv j true L)
  have h₁ := diamond_triangle (target j false) (output V hv L j false).map
    (output V hv L j true).map he (by positivity)
    (GateBound.reverse_error he (h j false)) hu
  have h₂ := diamond_triangle _ _ _ (by positivity) he h₁ (h j true)
  linarith only [response_gap j (by positivity) h₂,he']

end Qatlib.Papers.LindbladSim16.MainResults.SparseBound
