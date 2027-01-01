/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Controlled
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.CorollaryTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unrolling all controlled calls and preserving the QPE output
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LocalMachine.LocalTransport


/-- The full threshold QPE circuit after replacing each
query by its actual controlled exponential list. -/
def fullWord (m : ℕ) (δ : ℝ) (xs : List (Matrix (Fin D) (Fin D) ℂ)) (L : ℕ) :=
  unroll (RepeatCircuit (controlledPass m δ xs) L) (countedPhaseCircuit m)

/-- No oracle remains. The gates are two Fourier transforms,
two threshold flips for each of m−1 blocks and one controlled
gate per layer and segment in each block. The flag is clean
on the actual output. -/
theorem full_word_spec (hm : 0 < m) (hl : HermitianLayers xs)
    (δ : ℝ) (L : ℕ) (v : QState (Fin D)) :
    IsUnitaryCircuit (fullWord m δ xs L) ∧ QueryCount (fullWord m δ xs L) = 0 ∧
    GateCount (fullWord m δ xs L) = 2*(m-1)+2+(m-1)*(L*xs.length) ∧
    Run 1 (fullWord m δ xs L)
      (TensorState (Ket (⟨0,hm⟩ : Fin m)) (TensorState (Ket false) v)) =
      phaseFlagEmbed m (qpeOutput m (productStep δ xs ^ L) v) := by
  obtain ⟨he,hq,hg,hu⟩ := counted_offgrid_qpe_clean_flag m hm (productStep δ xs ^ L) v
  have h := controlled_pass m δ xs
  have hc := unroll_cost (RepeatCircuit (controlledPass m δ xs) L)
    (countedPhaseCircuit m)
  refine ⟨unroll_unitary ((controlled_unitary m δ hl).repeatCircuit L) hu,?_,?_,?_⟩
  · rw [fullWord,hc.2,queryCount_repeatCircuit,h.2.1,mul_zero,mul_zero]
  · rw [fullWord,hc.1,hg,hq,gateCount_repeatCircuit,h.1]
  rw [fullWord,unroll_run (controlled_repeat m δ xs L)]
  exact he

/-- A clean flag does not change the distribution of the
phase register. -/
theorem flag_marginal (v : QState (Fin m × Fin D)) (a : Fin m) :
    MarginalProbLeft (phaseFlagEmbed m v) {a} = MarginalProbLeft v {a} := by
  simp [MarginalProbLeft,MeasureProb,BornProb,Fintype.sum_prod_type,
    phaseFlagEmbed]

/-- The finite list of physical gates and the compact
three-block circuit give exactly the same probabilities
on every phase bin and every data input. -/
theorem full_word_readout (hl : HermitianLayers xs) (δ : ℝ) (L n : ℕ)
    (v : QState (Fin D)) (a : Fin (2^n)) :
    MarginalProbLeft (Run 1 (fullWord (2^n) δ xs L)
      (TensorState (Ket (⟨0,by positivity⟩ : Fin (2^n))) (TensorState (Ket false) v))) {a} =
    MarginalProbLeft (Run 1 (phaseWord n (productStep δ xs ^ L))
      (TensorState (Ket (⟨0,by positivity⟩ : Fin (2^n))) v)) {a} := by
  rw [(full_word_spec (Nat.two_pow_pos n) hl δ L v).2.2.2,flag_marginal,phase_word_output]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
