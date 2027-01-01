/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Sign

@[expose] public section

/-!
# Keeping the computed tests and the ordered readout in one code
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Wires

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native

variable {I J K : Type} {a b c g h k n s t : ℕ}

/-- The one-way cost of computing every Boolean test and copying the
readout data to their reserved physical fields. -/
def price (k c : ℕ) := cellPrice*k+c

variable [Fintype I] {e : I ↪ Reg b} {A : Signals I} {d : I → Reg c}

/-- An ordinary word on the raw record becomes an ordinary word on the
annotated record by erasing and then recomputing the annotations. -/
theorem Net.bundle (hn : Net (source e) (A ∪ bits d) k) :
    ∃ f : I ↪ Reg (2+b+k), Shows (record f d) (2+b+k+c) A ∧
      ∀ (U : Matrix I I ℂ) (g : ℕ), Compiles e U g →
        Compiles (record f d) U (2*price k c + g) := by
  obtain ⟨f,hf,hs⟩ := hn.execute
  refine ⟨f,fun _ hp => (hs _ (.inl hp)).record d,?_⟩
  intro U g hu
  have hr := record_all (e:=f) (d:=d) (fun _ hx => hs _ (.inr hx))
  have hm := (hf.place (prefix_place (2+b+k) (fun _ : Fin c => false))).trans hr
  exact hm.symm.around (place (pad_code hu k) (prefix_place _ _))

omit [Fintype I] in
/-- Every binary bit in the fixed output record is physically present. -/
theorem record_reads (f : I ↪ Reg b) (d : I → Reg c) :
    Shows (record f d) (b+c) (bits d) := by
  rintro _ ⟨i,rfl⟩
  exact ⟨Fin.natAdd b i,(Fin.natAdd b i).isLt,fun x => suffix_read (f x) (d x) i⟩

end Qatlib.Papers.LindbladSim16.MainResults.Wires
