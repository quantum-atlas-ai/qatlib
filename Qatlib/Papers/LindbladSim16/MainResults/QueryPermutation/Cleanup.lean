/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation.Output
public import Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation.Mirror

@[expose] public section

/-!
# Erasing the original input of a reversible computation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (pack pair Placement)

variable {Ω I J K : Type} {n N a b c g h k r s t : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Device Call Moves Compiled)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Signals bits cellPrice)

variable {Q : Device Ω}
  {A B C : Signals (Ω × I)} {p q : Ω × I → Bool}
  {e f u : Ω → I ↪ Reg n}

open Qatlib.Papers.LindbladSim16.MainResults.QueryLogic
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (prefixBits suffix prefix_read suffix_read prefix_place suffix_place)

/-- The original bits themselves can be copied with one CNOT each. -/
theorem duplicate (Q : Device Ω) (e : Ω → I ↪ Reg n) :
    Moves Q (park e) (joined e e) n := by
  refine record_all Q (e:=e) (d:=fun z => e z.1 z.2) ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨i,i.isLt,fun _ _ => rfl⟩

/-- Given clean forward and backward output circuits, uncompute
the original input and return the result to the original wires.
The two register transfers cost two CNOTs per wire. -/
theorem clean (h : Moves Q (park e) (joined e f) g)
    (h' : Moves Q (park f) (joined f e) k) :
    Moves Q (park e) (park f) (g+k+2*n) := by
  have hc := duplicate Q f
  exact (((h.trans (reversed h').symm).trans (reversed hc)).trans hc.symm).mono (by omega)

variable {σ : Ω → I → I}

/-- When the permutation is involutive the very same output
circuit can also erase the input, at the same cost. -/
theorem clean_involution (h : Moves Q (park e) (joined e f) g)
    (hs : ∀ ω, Function.Involutive (σ ω)) (hf : ∀ ω x, f ω x = e ω (σ ω x)) :
    Moves Q (park e) (park f) (2*g+2*n) := by
  rw [two_mul]
  refine clean h ?_
  let j := fun ω => (hs ω).toPerm.toEmbedding
  have ha : (fun ω => (j ω).trans (park e ω)) = park f := by
    funext ω
    ext x : 1
    change (regAppendEquiv n n).symm (e ω (σ ω x),_) =
      (regAppendEquiv n n).symm (f ω x,_)
    rw [hf]
  have hb : (fun ω => (j ω).trans (joined e f ω)) = joined f e := by
    funext ω
    ext x : 1
    change (regAppendEquiv n n).symm (e ω (σ ω x),f ω (σ ω x)) =
      (regAppendEquiv n n).symm (f ω x,e ω x)
    rw [hf,hf,hs ω x]
  simpa only [ha,hb] using reinput h j

end Qatlib.Papers.LindbladSim16.MainResults.QueryPermutation
