/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Channel

@[expose] public section

/-!
# An exact dense branch of the ordinary gate bound

At extreme values of evolution time or precision the dense synthesis
bound is already below the scale in Remark 3. This branch is nonuniform
and charges the elementary implementation of a full dilation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Native

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable (d : Fin D ≃ Reg n)

include d in
theorem work_card : Fintype.card (Reg (n+n)) = D*D := by
  have hd := Fintype.card_congr d
  rw [Fintype.card_fin] at hd
  rw [Fintype.card_congr (regAppendEquiv n n),Fintype.card_prod,←hd]

include d in
/-- Stack a full Choi factor on exactly two work registers. -/
theorem fixed_columns (T : QuantumChannel D D) :
    ∃ V : Matrix (Reg (n+n) × Fin D) (Fin D) ℂ, Vᴴ * V = 1 ∧ discard V = T.map := by
  obtain ⟨P,hP⟩ := psd_eq_mul_conjTranspose _ (clause2_conj11 T).1
  have hk := krausForm_of_choi_eq T.map hP
  have ht := krausComplete_of_tracePreserving hk T.tracePreserving
  let f : Reg (n+n) ≃ Fin (D*D) := Fintype.equivOfCardEq
    ((work_card d).trans (Fintype.card_fin _).symm)
  let K := krausOfFactor P
  refine ⟨columns (K ∘ f),?_,?_⟩
  · rw [columns_gram]
    exact (f.sum_comp (fun i => (K i)ᴴ * K i)).trans ht
  · apply LinearMap.ext
    intro X
    rw [discard_apply,columns_reduce]
    exact (f.sum_comp (fun i => K i * X * (K i)ᴴ)).trans (hk X).symm

/-- Every input-independent n-qubit channel has a no-query elementary
implementation using exactly two additional n-qubit registers. -/
theorem channel_dense (hn : 0 < n) (T : QuantumChannel D D) :
    Realized d (n+n) T.map (denseCost (n+n+n)) := by
  obtain ⟨V,hv,h⟩ := fixed_columns d T
  rw [←h]
  exact realize_columns d (by omega) hv

/-- Exact ordinary-gate cost independent of time and of the requested
accuracy, with exponential dependence on the number of system qubits. -/
theorem flow_dense (hn : 0 < n) (S : Spec D m) {t : ℝ} (ht : 0 ≤ t) :
    Realized d (n+n) (S.flow t ht) (denseCost (n+n+n)) :=
  channel_dense d hn (S.channel t ht)

end Qatlib.Papers.LindbladSim16.MainResults.Native
