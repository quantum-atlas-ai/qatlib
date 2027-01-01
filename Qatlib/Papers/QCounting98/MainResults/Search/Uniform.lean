/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.ActualCounting.OracleTransport
public import Qatlib.Papers.AmpEstBrass00.MainResults.SourceBounds.Search

@[expose] public section

/-!
# A solution-independent uniform preparation for Corollary 1 on arbitrary finite domains
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Search

open Matrix Filter
open Real (sqrt)
open scoped ENNReal Topology
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib.Papers.AmpEstBrass00.MainResults.SourceBounds
open Qatlib.Papers.QCounting98.MainResults.ActualCounting

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

/-- The preparation depends only on the type of an address, never on its mark. -/
def uniformGate (X : Type) [Fintype X] :=
  relabelGate (Fintype.equivFin X).symm (QFTMatrix (Fintype.card X))

/-- Label corresponding to the zero Fourier column. -/
def seed (X : Type) [Fintype X] [Nonempty X] : X :=
  (Fintype.equivFin X).symm ⟨0, Fintype.card_pos⟩

/-- The chosen preparation is unitary even for non-power-of-two address sets. -/
theorem uniform_unitary (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] :
    uniformGate X ∈ unitaryGroup X ℂ :=
  (relabelGate_mem_unitaryGroup _ _).mpr (qftMatrix_unitary Fintype.card_pos)

/-- The actual seed is prepared in a uniform superposition. -/
theorem uniform_state (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] :
    preparedAAState (uniformGate X) (seed X) = Uniform X := by
  let z : Fin (Fintype.card X) := ⟨0, Fintype.card_pos⟩
  have hk : Ket (seed X) = relabelState (Fintype.equivFin X).symm (Ket z) := by
    funext x
    simp only [Qatlib.Foundations.PureStateMath.Ket, relabelState, Function.comp_apply,
      Equiv.symm_apply_eq, seed, z]
    congr 1
  rw [preparedAAState, uniformGate, hk, applyGate_relabelGate]
  unfold z
  rw [qftMatrix_ket_zero]
  rfl

/-- Each marked address contributes exactly the reciprocal domain size. -/
theorem uniform_probability (F : X → Bool) :
    MeasureProb (preparedAAState (uniformGate X) (seed X)) (sourceMarked F) =
      ((sourceMarked F).card : ℝ) / Fintype.card X := by
  rw [uniform_state]
  simp only [MeasureProb, BornProb, Uniform, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end Qatlib.Papers.QCounting98.MainResults.Search
