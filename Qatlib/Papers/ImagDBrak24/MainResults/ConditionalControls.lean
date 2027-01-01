/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.BorrowedCircuit
public import Qatlib.Papers.ImagDBrak24.MainResults.ReferencedBranches

/-!
# Conditional-workspace T count with a full last Toffoli

This is the one-clean-bit MCX reduction of Khattar and Gidney
(arXiv:2407.17966v1, Section 5.1, Figure 3) as used for comparison
in Appendix V A of [GluzaEtAl2024ImagDBrak]. The first true clean
flag is erased by measurement. All borrowed input sites are restored
coherently. In the MCP variant the output of the last Toffoli is a
second true clean flag, measured after the variable phase.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.ConditionalControls

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction BorrowedMoves PairedPhase BorrowedPlan BorrowedCircuit

variable {N : ℕ}

variable {a b u t : Fin N} {cs : List (Fin N)}

/-- The true clean flag, the terminal wire and the input controls are distinct. -/
def Distinct (a b u t : Fin N) (cs : List (Fin N)) : Prop :=
  (u :: t :: a :: b :: cs).Nodup

/-- Compute the first AND, borrow input sites, use the terminal operation,
undo the borrowed moves and finally measure the first clean flag. -/
def circuit (a b u t : Fin N) (cs : List (Fin N)) (q : Job) (m : Bool) : Trace N :=
  relative a b u ++ surround (plan a b cs) u (result a b cs) t q ++ erase a b u m

private theorem layout (hd : Distinct a b u t cs) :
    (a :: b :: cs).Nodup ∧ u ∉ a :: b :: cs ∧ t ∉ a :: b :: cs ∧
      a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ a ≠ t ∧ b ≠ t ∧ u ≠ t ∧
      u ≠ result a b cs ∧ result a b cs ≠ t := by
  obtain ⟨hu,hrest⟩ := List.nodup_cons.mp hd
  obtain ⟨ht,hcs⟩ := List.nodup_cons.mp hrest
  have hu' : u ∉ a :: b :: cs := fun h => hu (List.mem_cons_of_mem _ h)
  have hv := result_mem a b cs
  have huv : u ≠ result a b cs := fun e => hu' (e.symm ▸ hv)
  have hvt : result a b cs ≠ t := fun e => ht (e ▸ hv)
  refine ⟨hcs,hu',ht,?_,?_,?_,?_,?_,?_,huv,hvt⟩ <;>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hu hrest <;> grind

/-- The `n−3` borrowed moves cost four T gates both forward and backward.
Only the first clean AND and the last full Toffoli remain unpaired. -/
theorem exact_cost (hd : Distinct a b u t cs) (hne : cs ≠ []) (q : Job) (m : Bool) :
    Costs (circuit a b u t cs q m) (8*(a :: b :: cs).length - 13)
      (6*cs.length+3+feedbackCount q+(if m then 1 else 0)) (extra q+1) (extra q) := by
  obtain ⟨hs,_,_,hab,ha,hb,_,_,hut,huv,hvt⟩ := layout hd
  have h := ((relative_cost ha hb).append
    (surround_cost (plan_safe a b cs hs) huv hut hvt q)).append (erase_cost hab u m)
  have hm := plan_length a b cs hne
  unfold circuit
  simp only [List.length_cons]
  convert h using 1 <;> omega

/-- The computed AND of the first two controls protects all dirty branches.
Only its true branch needs the conditional workspace invariant. -/
theorem reduced_and (hd : Distinct a b u t cs) (hne : cs ≠ []) (x : Reg N) :
    let y := Function.update x u (x a && x b)
    let z := update (plan a b cs) y
    (z u && z (result a b cs)) = (a :: b :: cs).all x := by
  intro y z
  obtain ⟨hs,hu,_,_,ha,hb,_⟩ := layout hd
  have hzu : z u = (x a && x b) :=
    (unchanged (plan_safe a b cs hs) hu y).trans (Function.update_self _ _ _)
  rw [hzu, List.all_cons, List.all_cons, ← Bool.and_assoc]
  by_cases h : (x a && x b) = true
  · have hya : y a = true :=
      (Function.update_of_ne ha _ _).trans (Bool.and_eq_true_iff.mp h).1
    have hyb : y b = true :=
      (Function.update_of_ne hb _ _).trans (Bool.and_eq_true_iff.mp h).2
    have huc : u ∉ cs := fun hi => hu (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
    have he : z (result a b cs) = cs.all x :=
      (plan_result a b cs hs hne y hya hyb).trans (all_update huc x _)
    rw [he]
  · simp [Bool.eq_false_iff.mpr h]

/-- The branch has no relative phase on any untoggled input. In particular
there is no unconditional assumption on any of the borrowed data sites. -/
theorem circuit_basis (hd : Distinct a b u t cs) (hne : cs ≠ []) (q : Job) (m : Bool)
    (x : Reg N) (hx : x u = false) (hr : Ready q (x t)) :
    Acts (circuit a b u t cs q m) q t (extra q+1) x ((a :: b :: cs).all x) := by
  obtain ⟨hs,_,ht,hab,ha,hb,hat,hbt,hut,huv,hvt⟩ := layout hd
  let y := Function.update x u (x a && x b)
  have hy : y t = x t := Function.update_of_ne hut.symm _ _
  have h := surround_basis (plan_safe a b cs hs) huv hut hvt ht q y (by rw [hy]; exact hr)
  have he : (update (plan a b cs) y u && update (plan a b cs) y (result a b cs)) =
      (a :: b :: cs).all x := reduced_and hd hne x
  rw [he] at h
  exact h.withFlag m hx hab ha hb hat hbt hut

/-- The ideal condition depends only on the tested data, never the target. -/
theorem independent (hd : Distinct a b u t cs) :
    Independent (fun x => (a :: b :: cs).all x) t :=
  fun x c => all_update (layout hd).2.2.1 x c

/-- The execution returns the original data and workspace, apart from the
specified target action, on any superposition satisfying the clean promises. -/
theorem circuit_run (hd : Distinct a b u t cs) (hne : cs ≠ []) (q : Job) (m : Bool)
    (ψ : QState (Reg N)) (hx : ∀ x, ψ x ≠ 0 → x u = false ∧ Ready q (x t)) :
    ApplyGate (effect (circuit a b u t cs q m)) ψ =
      scale (extra q + 1) • ApplyGate (ideal q t (fun x => (a :: b :: cs).all x)) ψ :=
  on_state (independent hd) ψ fun x h => circuit_basis hd hne q m x (hx x h).1 (hx x h).2

end Qatlib.Papers.ImagDBrak24.MainResults.ConditionalControls
