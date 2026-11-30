/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
public import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
public import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidIncumbentBankRefresh
public import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.FeedbackMachine
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for Paid Machine Support Programs

Consumes the paid machine-support programs of the bit-word compiler: bank refresh and raw machine calls run within their stated budgets, iterated steps compile to a uniform machine with polynomial budgets, and the feedback-write machine executes its bank-write protocol exactly.
-/
set_option autoImplicit false
set_option warningAsError true
namespace QatlibTests.PaidMachineSupportRegression
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM Turing

example (active : Bool) (banks : Bool → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (incoming : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.program
      ⟨some .start,(active,none),Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.state banks incoming []⟩
      ⟨none,(active,none),Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.state (Function.update banks (!active) incoming) [] []⟩
      (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.budget (banks (!active)) incoming) :=
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.source_exec active banks incoming
example (old incoming : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) :
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.budget old incoming≤20*(1+old.length+incoming.length)^2 :=
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.budget_bound old incoming
example : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.state
    (Function.update (fun b => if b then [true,false] else [false]) false [true,true,false]) [] []
      (.bank true)=[true,false] := by decide
example : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.BankRefresh.state
    (Function.update (fun b => if b then [true,false] else [false]) false [true,true,false]) [] []
      (.bank false)=[true,true,false] := by decide
example {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (input output : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (time space : ℕ)
    (h : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs M input output time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial input)
      ⟨none,default,Function.update (fun _ => []) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot output.reverse⟩
      (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget input.length time) :=
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M input output time space h

example {A : Type} {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1)))
    (encode : A → Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (step : A → A) (tf sf : A → ℕ)
    (h : ∀ a,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs M (encode a) (encode (step a)) (tf a) (sf a)) :
    ∃ (r : ℕ) (N : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (r+1))) (C : ℕ),0<C ∧
      ∀ n a,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Runs N (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.natBits n++Qatlib.Concepts.BitWordCompiler.CanonicalCodec.framed (encode a)) (encode ((step^[n]) a))
        (C*(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase encode step tf n a)^2)
        (C*(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase encode step sf n a)^2) :=
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.uniform_iterates M encode step tf sf h
example : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum (fun n : ℕ => n+1) (fun n => n+2) 3 0=9 := by decide

example (front : List (Option Bool)) (old : Option Bool) (suffix : List (Option Bool))
    (saved index : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.Bits) (v : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.FeedbackWrite.Local)
    (hi : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue index=front.length) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.FeedbackWrite.program
      ⟨some (.counter .borrow),v,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.FeedbackWrite.store
        (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.FeedbackWrite.bankBits (front++old::suffix)) saved index []⟩
      ⟨none,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.FeedbackWrite.done v.1,Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.FeedbackWrite.store
        (saved.reverse++Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.FeedbackWrite.bankBits (front++some v.1::suffix)) [] [] []⟩
      (100*(front.length+1)*
        (1+(Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.FeedbackWrite.bankBits (front++old::suffix)).length+saved.length+index.length)^2) :=
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.FeedbackWrite.feedback_machine_execution front old suffix saved index v hi
example : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.FeedbackWrite.bankBits [none,some false,some true]=
    [false,false,true,false,true,true] := by decide
end QatlibTests.PaidMachineSupportRegression
