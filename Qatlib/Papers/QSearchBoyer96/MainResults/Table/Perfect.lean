/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Padding
public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Sampler
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Perfect-square counting with two reads per iteration of the original table
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Table

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SparseEvo.RowOracle

variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Squares

/-- The address ancilla and value word are the only added registers. -/
def squareOutput (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b) :=
  Run (lookup _ T) (paddedWord hN (width N) v)
    (TensorState (clean b (initial (positive_size N) (show 2 ≤ width N from Adaptive.two_le _)))
      (Ket (⟨0,hN⟩ : Fin N)))

/-- Exact identity with the ideal padded state, tensor two clean work
registers. This is the state before the clock measurement. -/
theorem square_output (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b) :
    squareOutput hN T v =
      TensorState (clean b (sourceCountingOutput (population N) (width N)
        (positive_size N) (Adaptive.two_le _) (pad (hits T v)))) (Ket (⟨0,hN⟩ : Fin N)) := by
  rw [squareOutput,paddedWord,routed_run,run,padded_mark]
  rfl

/-- Each clock label agrees with the padded analysis, with the same
physical lookup unitary for any target value v. -/
theorem square_label (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b) (z : Fin (width N)) :
    MeasureProb (squareOutput hN T v)
      ((({p | p.1 = z} : Finset (Registers (width N) (Fin (population N)))) ×ˢ
        Finset.univ) ×ˢ Finset.univ) = (experiment (hits T v)).prob z := by
  rw [square_output,measureProb_tensorState_left (normalized_ket _),
    clean,measureProb_tensorState_left (normalized_ket _),experiment,Adaptive.born]

/-- This includes the two routing operations per value lookup. -/
theorem routed_cost (hN : 0 < N) (v : BitVec b) :
    let W := paddedWord hN (width N) v
    IsUnitaryCircuit W ∧ QueryCount W = 2*(width N-1) ∧
      GateCount W = 10*(width N-1)+3 ∧ (QueryCount W:ℝ) < 4*pi*sqrt N := by
  obtain ⟨hq,hg,hu⟩ := Adaptive.counted (positive_size N) ∅ (show 2 ≤ width N from Adaptive.two_le _)
  dsimp only [paddedWord]
  refine ⟨routed_unitary _ _ _ (unitary _ _ hu),?_⟩
  rw [(routing_counts _ _ _).1,(routing_counts _ _ _).2,
    (counts _ _).1,(counts _ _).2,hq,hg]
  refine ⟨rfl,by omega,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have hl : ((width N-1:ℕ):ℝ) ≤ width N := by exact_mod_cast Nat.sub_le (width N) 1
  linarith only [hl,(width_bounds hN).2]

/-- Exact counting on a small square promise with an unknown original
table and no oracle calls to an enlarged table. -/
theorem square_data (hN : 0 < N) (T : Fin N → BitVec b) (v : BitVec b)
    {a : ℕ} (ha : (hits T v).card = a^2) :
    1 - (∑ z ∈ correct (width N) (hits T v).card, MeasureProb (squareOutput hN T v)
      ((({p | p.1 = z} : Finset (Registers (width N) (Fin (population N)))) ×ˢ
        Finset.univ) ×ˢ Finset.univ)) ≤
      (64/3) * (((hits T v).card:ℝ)^3 / (N:ℝ)^2) := by
  simp_rw [square_label]
  exact square_count hN _ ha

end Qatlib.Papers.QSearchBoyer96.MainResults.Table
