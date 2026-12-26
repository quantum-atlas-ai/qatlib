/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.PortWord
public import Qatlib.Concepts.Execution.Programs.QPrograms.AdjointProgram

@[expose] public section

/-!
# Replace a bidirectional slot by a circuit over named ports

The input program keeps its fixed unitary gates and final decoder.
Each backward slot receives the reversed adjoint of the whole replacement.
The weighted charge is exact, including all fixed gates and repeated calls.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CircuitLang.QueryWords

namespace Qatlib.Concepts.ProgramKit

variable {P I O : Type*} [Fintype I] [DecidableEq I]

namespace PortWord

/-- Bind each port to a unitary. Reverse product order to obtain execution order. -/
def bind (w : PortWord P I) (decode : I → O) (U : P → Matrix I I ℂ)
    (hU : ∀ p, U p ∈ Matrix.unitaryGroup I ℂ) : Program I O where
  word := (w.map fun s => Step.gate (s.matrix U)).reverse
  unitary := by
    intro V hV
    obtain ⟨s,_,he⟩ := List.mem_map.mp (List.mem_reverse.mp hV)
    cases he
    exact s.unitary hU
  decode := decode

variable (w : PortWord P I) (decode : I → O) (U : P → Matrix I I ℂ)
    (hU : ∀ p, U p ∈ Matrix.unitaryGroup I ℂ)

/-- All named calls become ordinary matrix instructions after binding. -/
theorem size_bind : (bind w decode U hU).size = w.length := by
  simp [bind,Program.size,Size]

/-- No slot remains open after binding. -/
theorem queries_bind : (bind w decode U hU).queries = 0 := by
  simp only [Program.queries,bind]
  induction w with
  | nil => rfl
  | cons s w ih => simp [queryCount_append,ih]

/-- Binding preserves the product of the named gates and queries. -/
theorem denote_bind : Denote 1 (bind w decode U hU).word = matrix U w := by
  simp only [bind]
  induction w with
  | nil => exact denote_nil _
  | cons s w ih =>
    simp only [List.map_cons,List.reverse_cons,denote_append,denote_gate,denote_nil,
      Matrix.one_mul,ih,matrix]

/-- Apply the named word to an arbitrary input state. -/
theorem run_bind (ψ : QState I) :
    (bind w decode U hU).run 1 ψ = ApplyGate (matrix U w) ψ := by
  rw [Program.run,run_denote,denote_bind]

/-- Every fixed instruction in an unbound bidirectional program is unitary. -/
def legalSource (c : List (AdjointStep I)) : Prop :=
  ∀ V, AdjointStep.gate V ∈ c → V ∈ Matrix.unitaryGroup I ℂ

/-- Substitute a named word for the query slots of a certified instruction list. -/
def expand (w : PortWord P I) :
    (c : List (AdjointStep I)) → legalSource c → PortWord P I
  | [], _ => []
  | .gate V :: c, h => .gate V (h V (.head _)) ::
      expand w c (fun A ha => h A (.tail _ ha))
  | .forward :: c, h => w ++ expand w c (fun A ha => h A (.tail _ ha))
  | .backward :: c, h => dagger w ++ expand w c (fun A ha => h A (.tail _ ha))

private theorem matrix_expand (c : List (AdjointStep I)) (h : legalSource c) :
    matrix U (expand w c h) = evaluate (matrix U w) c := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    specialize ih (fun A ha => h A (.tail _ ha))
    cases s <;> simp only [expand,evaluate,instructionMatrix,matrix_append,matrix_dagger,
      matrix,PortStep.matrix,ih]

private theorem bill_expand (c : List (AdjointStep I)) (h : legalSource c) (price : Option P → ℕ) :
    bill price (expand w c h) =
      adjointQueryCount c * bill price w + adjointGateCount c * price none := by
  induction c with
  | nil => simp [expand,bill,adjointQueryCount,adjointGateCount]
  | cons s c ih =>
    specialize ih (fun A ha => h A (.tail _ ha))
    cases s <;> simp only [expand,bill_append,bill_dagger,bill,PortStep.label,
      adjointQueryCount,adjointGateCount,ih,Nat.succ_mul] <;> omega

/-- Replace every forward call by `w` and every inverse call by its adjoint. -/
def compile (p : AdjointProgram I O) (w : PortWord P I) : PortWord P I :=
  expand w p.word p.unitary

/-- Evaluating the expansion is exactly substitution in the original product. -/
theorem matrix_compile (p : AdjointProgram I O) :
    matrix U (compile p w) = evaluate (matrix U w) p.word :=
  matrix_expand w U p.word p.unitary

/-- An arbitrary per-port price separates the cost of the replacement from the
fixed gates of the outer program. -/
theorem bill_compile (p : AdjointProgram I O) (price : Option P → ℕ) :
    bill price (compile p w) = p.queries * bill price w + p.gates * price none :=
  bill_expand w p.word p.unitary price

/-- Binding charges each substituted instruction and each original fixed gate once. -/
theorem size_compile (p : AdjointProgram I O) :
    (bind (compile p w) p.decode U hU).size = p.queries * w.length + p.gates := by
  rw [size_bind,← bill_one,bill_compile,bill_one,Nat.mul_one]

/-- Exact equality on states, with the original decoder. -/
theorem run_compile (p : AdjointProgram I O) (ψ : QState I) :
    (bind (compile p w) p.decode U hU).run 1 ψ =
      (p.bind (matrix U w) (unitary hU w)).run 1 ψ := by
  rw [run_bind,matrix_compile,AdjointProgram.run_bind]

/-- The distribution of the original output is unchanged by substitution. -/
theorem prob_compile [DecidableEq O] (p : AdjointProgram I O) (ψ : QState I) (o : O) :
    (bind (compile p w) p.decode U hU).prob 1 ψ o =
      (p.bind (matrix U w) (unitary hU w)).prob 1 ψ o := by
  rw [Program.prob,Program.prob,run_compile]
  rfl

end PortWord

end Qatlib.Concepts.ProgramKit
