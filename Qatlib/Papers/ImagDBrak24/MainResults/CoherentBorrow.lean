/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.CoherentPulse

/-!
# Computing the phase bit without intermediate measurement

The borrowed input bits, the first actual clean AND and the terminal
bit use the same placement as the measured implementation. We expose
two forward words, one ending in a full Toffoli and the other using
a relative Toffoli on the clean last bit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.CoherentBorrow

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction ReferencedBranches

variable {N : ℕ}
open PairedPhase
open BorrowedPlan BorrowedMoves ConditionalControls

variable {a b u t : Fin N} {cs : List (Fin N)}

/-- Select the seven-T last Toffoli or a four-T clean write. -/
def finalWord (exactLast : Bool) (u v t : Fin N) : List (Instruction N) :=
  if exactLast then full u v t else margolus u v t

/-- First reduction, conditional sweep and last write in actual gate order. -/
def forward (exactLast : Bool) (a b u t : Fin N) (cs : List (Fin N)) : List (Instruction N) :=
  margolus a b u ++ word (plan a b cs) ++ finalWord exactLast u (result a b cs) t

private theorem layout (hd : Distinct a b u t cs) :
    (a :: b :: cs).Nodup ∧ t ∉ a :: b :: cs ∧ a ≠ u ∧ b ≠ u ∧
      u ≠ t ∧ u ≠ result a b cs ∧ result a b cs ≠ t := by
  obtain ⟨hu,hrest⟩ := List.nodup_cons.mp hd
  obtain ⟨ht,hcs⟩ := List.nodup_cons.mp hrest
  have hv := result_mem a b cs
  refine ⟨hcs,ht,?_,?_,?_,fun e => hu (List.mem_cons_of_mem _ (e.symm ▸ hv)),
    fun e => ht (e ▸ hv)⟩ <;> simp only [List.mem_cons, not_or] at hu <;> grind

private theorem last_cost (exactLast : Bool) {v : Fin N}
    (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) :
    Costs (emit (finalWord exactLast u v t)) (4 + if exactLast then 3 else 0)
      (3 + if exactLast then 3 else 0) 0 0 := by
  cases exactLast
  · exact relative_cost hut hvt
  · exact full_cost huv hut hvt

private theorem last_write (exactLast : Bool) {v : Fin N}
    (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) (x : Reg N) (ht : x t = false) :
    ApplyGate (effect (emit (finalWord exactLast u v t))) (Ket x) =
      Ket (Function.update x t (x u && x v)) := by
  cases exactLast
  · exact write_clean hut hvt x ht
  · simpa [finalWord,ht] using full_basis huv hut hvt x

private theorem expanded (exactLast : Bool) (a b u t : Fin N) (cs : List (Fin N)) :
    emit (forward exactLast a b u t cs) = relative a b u ++ emit (word (plan a b cs)) ++
      emit (finalWord exactLast u (result a b cs) t) := by
  simp [forward, relative, emit]

/-- Every forward AND uses four T gates except an optional seven-T last gate. -/
theorem forward_cost (hd : Distinct a b u t cs) (hne : cs ≠ []) (exactLast : Bool) :
    Costs (emit (forward exactLast a b u t cs))
      (4*(cs.length+1) + if exactLast then 3 else 0)
      (3*(cs.length+1) + if exactLast then 3 else 0) 0 0 := by
  obtain ⟨hs,_,ha,hb,hut,huv,hvt⟩ := layout hd
  have hc := ((relative_cost ha hb).append (word_cost (plan_safe a b cs hs))).append
    (last_cost exactLast huv hut hvt)
  have hl := plan_length a b cs hne
  rw [expanded]
  convert hc using 1 <;> omega

/-- Whichever last gate is used, the true clean phase bit holds exactly
the original condition. Dirty borrowed inputs may contribute a scalar. -/
theorem forward_basis (hd : Distinct a b u t cs) (hne : cs ≠ []) (exactLast : Bool)
    (x : Reg N) (hu : x u = false) (ht : x t = false) :
    ∃ (y : Reg N) (c : ℂ), y t = (a :: b :: cs).all x ∧
      ApplyGate (effect (emit (forward exactLast a b u t cs))) (Ket x) = c • Ket y := by
  obtain ⟨hs,hto,ha,hb,hut,huv,hvt⟩ := layout hd
  let y := Function.update x u (x a && x b)
  let z := update (plan a b cs) y
  let v := result a b cs
  have safe := plan_safe a b cs hs
  have hzt : z t = y t := unchanged safe hto y
  have ht' : z t = false := hzt.trans ((Function.update_of_ne hut.symm _ _).trans ht)
  obtain ⟨c,hc⟩ := common_sign safe hto y
  have hsign : ApplyGate (effect (emit (word (plan a b cs)))) (Ket y) = c • Ket z := by
    have h := hc (y t)
    rw [Function.update_eq_self, ← hzt, Function.update_eq_self] at h
    exact h
  refine ⟨Function.update z t (z u && z v),c,?_,?_⟩
  · rw [Function.update_self]
    exact reduced_and hd hne x
  · rw [expanded, effect_append, effect_append, applyGate_mul, applyGate_mul,
      write_clean ha hb x hu, hsign, reflectionApplyGate_smul, last_write exactLast huv hut hvt z ht']

end Qatlib.Papers.ImagDBrak24.MainResults.CoherentBorrow
