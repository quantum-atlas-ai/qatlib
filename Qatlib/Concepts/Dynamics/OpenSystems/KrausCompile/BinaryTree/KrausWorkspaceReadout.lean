/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.QueryCircuit
public import Qatlib.Concepts.Linear.Transforms.QspSimulation.Achievability.CircuitWellFormed
public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.QuantumGibbs
public import Mathlib.Analysis.Matrix.Order
import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.State
import Mathlib.Tactic.Abel

/-!
# Exact workspace readout for a complete Kraus family

The workspace completion realizes the entire graded instrument from a
basis seed, with the same coarse flags on an untouched reference.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.KrausCompile.BinaryTree

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Foundations.MatrixGeometry.State
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- A complete finite Kraus family is the set of readout slices of one
unitary with the prescribed seed, and coarse graining commutes with the
chosen enumeration of the labels. -/
public theorem complete_kraus_has_unitary_readout
    {L : Type} [Fintype L] {d M : ℕ} (e : Fin M ≃ L)
    (K : L → Operator d) (hK : (∑ l : L, (K l)ᴴ * K l) = 1)
    (a : Fin M) (flag : L → Bool) :
    ∃ (U : Matrix (Fin M × Fin d) (Fin M × Fin d) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (Fin M × Fin d) ℂ),
      (∀ o, readoutKraus U a o = K (e o)) ∧
        ∀ b : Bool, ((readoutInstrument U hU a).coarsen (flag ∘ e)).branch b =
          ((Instrument.ofKraus K hK).coarsen flag).branch b := by
  let W : Matrix (Fin M × Fin d) (Fin d) ℂ := fun x j => K (e x.1) x.2 j
  have hSum : (∑ o : Fin M, (K (e o))ᴴ * K (e o)) = 1 :=
    (Equiv.sum_comp e (fun l : L => (K l)ᴴ * K l)).trans hK
  have hW : Wᴴ * W = 1 := by
    apply Matrix.ext
    intro i j
    calc
      (Wᴴ * W) i j = ∑ o : Fin M, ((K (e o))ᴴ * K (e o)) i j := by
        change (∑ x : Fin M × Fin d, star (K (e x.1) x.2 i) * K (e x.1) x.2 j) =
          ∑ o : Fin M, ∑ k : Fin d, star (K (e o) k i) * K (e o) k j
        exact Fintype.sum_prod_type (fun x : Fin M × Fin d =>
          star (K (e x.1) x.2 i) * K (e x.1) x.2 j)
      _ = (∑ o : Fin M, (K (e o))ᴴ * K (e o)) i j := by
        simp only [Matrix.sum_apply]
      _ = (1 : Operator d) i j := congrArg (fun A : Operator d => A i j) hSum
  obtain ⟨U, hLeft, _, hCols⟩ :=
    exists_unitary_extend_cols W (fun j : Fin d => (a, j))
      (fun _ _ h => congrArg Prod.snd h) hW
  have hU : U ∈ Matrix.unitaryGroup (Fin M × Fin d) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    simpa only [Matrix.star_eq_conjTranspose] using hLeft
  have hSlices (o : Fin M) : readoutKraus U a o = K (e o) := by
    apply Matrix.ext
    intro i j
    exact hCols (o, i) j
  have hBranch (o : Fin M) :
      (readoutInstrument U hU a).branch o = (Instrument.ofKraus K hK).branch (e o) := by
    change conjBranch (readoutKraus U a o) = conjBranch (K (e o))
    rw [hSlices]
  refine ⟨U, hU, hSlices, ?_⟩
  intro b
  simp only [Instrument.coarsen, Finset.sum_filter, Function.comp_apply, hBranch]
  exact Equiv.sum_comp e (fun l => if flag l = b then (Instrument.ofKraus K hK).branch l else 0)

/-- A single success Kraus operator with a positive residual effect
admits a two-label workspace with the residual square root as the failure
slice. The prescribed success and failure slices need no extra labels. -/
public theorem single_success_has_binary_workspace_readout {d : ℕ}
    (K : Operator d) (hK : ((1 : Operator d) - Kᴴ * K).PosSemidef) :
    ∃ (U : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ),
      U ∈ Matrix.unitaryGroup (Fin 2 × Fin d) ℂ ∧
        readoutKraus U 0 0 = K ∧
        readoutKraus U 0 1 = CFC.sqrt ((1 : Operator d) - Kᴴ * K) := by
  let F := CFC.sqrt ((1 : Operator d) - Kᴴ * K)
  have hFstar : Fᴴ = F := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hF : Fᴴ * F = 1 - Kᴴ * K := by
    rw [hFstar]
    exact CFC.sqrt_mul_sqrt_self _ hK.nonneg
  let B := fun j : Fin 2 => if j = 0 then K else F
  have hB0 : B 0 = K := by simp [B]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hB1 : B 1 = F := by simp only [B, ite_eq_right h10]
  have hComplete : (∑ j : Fin 2, (B j)ᴴ * B j) = 1 := by
    rw [Fin.sum_univ_two, hB0, hB1, hF]; abel
  obtain ⟨U, hU, hSlices, _⟩ := complete_kraus_has_unitary_readout
    (Equiv.refl (Fin 2)) B hComplete 0 (fun j => decide (j = 0))
  refine ⟨U, hU, ?_, ?_⟩
  · exact (hSlices 0).trans hB0
  · exact (hSlices 1).trans hB1

/-- The accepted Kraus effect of a finite instrument determines its raw
joint mass. The reference dimension and input operator are unrestricted. -/
public theorem coarsened_kraus_reference_trace
    {L : Type} [Fintype L] {d r : ℕ} (K : L → Operator d)
    (hK : (∑ l : L, (K l)ᴴ * K l) = 1) (flag : L → Bool) (b : Bool)
    (X : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ) :
    let E : Operator d := ∑ l ∈ Finset.univ.filter (fun l => flag l = b), (K l)ᴴ * K l
    Matrix.trace (ChannelAmplification (((Instrument.ofKraus K hK).coarsen flag).branch b) r X) =
      ∑ a : Fin r, Matrix.trace (E * Matrix.of (fun (i j : Fin d) => X (a, i) (a, j))) := by
  intro E
  let S := ((Instrument.ofKraus K hK).coarsen flag).branch b
  have hTrace (A : Operator d) : Matrix.trace (S A) = Matrix.trace (E * A) := by
    simp only [S, Instrument.coarsen, LinearMap.sum_apply, Instrument.ofKraus_branch,
      Matrix.trace_sum, E, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    exact Matrix.trace_mul_cycle (K l) A (K l)ᴴ
  conv_lhs => rw [Matrix.trace, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun a _ => hTrace (Matrix.of (fun i j => X (a, i) (a, j))))

/-- A complete Kraus family and its coarse flags admit a single forward
call to a supplied workspace unitary. Both branches agree as linear maps;
the counts charge the workspace call as an oracle in this circuit model. -/
public theorem complete_kraus_has_one_call_readout
    {L : Type} [Fintype L] {d M : ℕ} (e : Fin M ≃ L)
    (K : L → Operator d) (hK : (∑ l : L, (K l)ᴴ * K l) = 1)
    (a : Fin M) (flag : L → Bool) :
    let word : List (AdjointStep (Fin M × Fin d)) := [.forward]
    let hWord : WellFormedAdjointCircuit word := by simp [word]
    ∃ (U : Matrix (Fin M × Fin d) (Fin M × Fin d) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (Fin M × Fin d) ℂ),
      adjointQueryCount word = 1 ∧ adjointGateCount word = 0 ∧
        ∀ b : Bool, ((compiledReadout U hU word hWord a).coarsen (flag ∘ e)).branch b =
          ((Instrument.ofKraus K hK).coarsen flag).branch b := by
  intro word hWord
  obtain ⟨U, hU, _, hBranches⟩ := complete_kraus_has_unitary_readout e K hK a flag
  have hEval : evaluate U word = U := by simp [word, evaluate, instructionMatrix]
  have hLabel (o : Fin M) :
      (compiledReadout U hU word hWord a).branch o = (readoutInstrument U hU a).branch o := by
    change conjBranch (readoutKraus (evaluate U word) a o) = conjBranch (readoutKraus U a o)
    rw [hEval]
  refine ⟨U, hU, rfl, rfl, fun b => ?_⟩
  simpa only [Instrument.coarsen, hLabel] using hBranches b

end Qatlib.Concepts.KrausCompile.BinaryTree
