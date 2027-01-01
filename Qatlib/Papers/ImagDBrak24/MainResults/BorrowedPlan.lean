/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.BorrowedMoves

/-!
# Up and down sweeps on the original controls

We specialize the one-clean-ancilla construction of Khattar and Gidney,
arXiv:2407.17966v1, Theorem 5.1 and Figure 3, cited as Ref. [142] in
[GluzaEtAl2024ImagDBrak]. After the first two input controls have been
combined in a fresh bit, each further pair can use a control from the
preceding pair as a conditional workspace. The return sweep combines
the resulting flags on the other reserved controls.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.BorrowedPlan

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction BorrowedMoves

variable {N : ℕ}

/-- Output site of the reduction of the remaining inputs. -/
def result (a b : Fin N) : List (Fin N) → Fin N
  | [c] => c
  | [_,_] => b
  | [] | _ :: _ :: _ :: _ => a

/-- Greedy forward pairs, followed by the return sweep on their partners.
The one-element tail needs no gate. The empty case is never used in MCX. -/
def plan : Fin N → Fin N → List (Fin N) → List (Move N)
  | _, _, [] => []
  | _, _, [_] => []
  | _, b, [c,d] => [⟨c,d,b⟩]
  | a, b, c :: d :: e :: cs =>
    ⟨c,d,b⟩ :: (plan c d (e :: cs) ++ [⟨b,result c d (e :: cs),a⟩])

/-- No extra site is needed for the reduction output. -/
theorem result_mem (a b : Fin N) (cs : List (Fin N)) : result a b cs ∈ a :: b :: cs := by
  match cs with
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ => simp [result]

/-- For `n≥3` tested inputs the nonempty tail has length `n−2` and
the two sweeps together contain `n−3` relative Toffoli moves. -/
theorem plan_length (a b : Fin N) (cs : List (Fin N)) (hne : cs ≠ []) :
    (plan a b cs).length + 1 = cs.length := by
  match cs with
  | [] => contradiction
  | [_] | [_,_] => rfl
  | c :: d :: e :: cs =>
    have h := plan_length c d (e :: cs) (by simp)
    simp only [plan, List.length_cons, List.length_append, List.length_nil] at h ⊢
    omega

/-- Every gate in the reduction acts only on the input wires, with a
distinct target for each pair of controls. -/
theorem plan_safe (a b : Fin N) (cs : List (Fin N)) (hd : (a :: b :: cs).Nodup) :
    Safe (plan a b cs) (a :: b :: cs) := by
  match cs with
  | [] | [_] => simp [plan, Safe]
  | [c,d] =>
    simp only [plan, Safe, List.forall_mem_singleton]
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd ⊢
    grind
  | c :: d :: e :: cs =>
    have h := plan_safe c d (e :: cs) hd.tail.tail
    have hv := result_mem c d (e :: cs)
    intro s hs
    rw [plan, List.mem_cons, List.mem_append, List.mem_singleton] at hs
    rcases hs with rfl | hs | rfl
    · simp only [List.nodup_cons, List.mem_cons, not_or] at hd ⊢
      grind
    · obtain ⟨hx,hy,hz,hxy,hxz,hyz⟩ := h s hs
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz),hxy,hxz,hyz⟩
    · obtain ⟨ha,hb⟩ := List.nodup_cons.mp hd
      have hnb := (List.nodup_cons.mp hb).1
      have hvb : result c d (e :: cs) ≠ b := fun he => hnb (he ▸ hv)
      have hva : result c d (e :: cs) ≠ a :=
        fun he => ha (List.mem_cons_of_mem _ (he ▸ hv))
      have hba : b ≠ a := fun he => ha (List.mem_cons.mpr (Or.inl he.symm))
      exact ⟨by simp, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv), by simp,
        hvb.symm, hba, hva⟩

private theorem update_append (ms ks : List (Move N)) (x : Reg N) :
    update (ms ++ ks) x = update ks (update ms x) := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih => rw [List.cons_append, update, update, ih]

/-- Under the two reserved bits being one, the final control equals the
AND of every remaining input. No assumption is made on the other bits.
The two reserved wires need be one only when this reduction is used. -/
theorem plan_result (a b : Fin N) (cs : List (Fin N)) (hd : (a :: b :: cs).Nodup)
    (hne : cs ≠ []) (x : Reg N) (ha : x a = true) (hb : x b = true) :
    update (plan a b cs) x (result a b cs) = cs.all x := by
  match cs with
  | [] => contradiction
  | [c] => simp [result, plan, update]
  | [c,d] => simp [result, plan, update, Move.change, hb]
  | c :: d :: e :: cs =>
    let y := (⟨c,d,b⟩ : Move N).change x
    let z := update (plan c d (e :: cs)) y
    let v := result c d (e :: cs)
    have hs := plan_safe c d (e :: cs) hd.tail.tail
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp hd
    have hnb := (List.nodup_cons.mp hnd).1
    have hab : a ≠ b := fun he => hna (List.mem_cons.mpr (Or.inl he))
    have hca : a ∉ c :: d :: e :: cs := fun he => hna (List.mem_cons_of_mem _ he)
    have hcb : c ≠ b := fun he => hnb (List.mem_cons.mpr (Or.inl he.symm))
    have hdb : d ≠ b :=
      fun he => hnb (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl he.symm)))
    have htail : b ∉ e :: cs :=
      fun he => hnb (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
    have hza : z a = true := by
      rw [show z a = y a from unchanged hs hca y]
      exact (Function.update_of_ne hab _ _).trans ha
    have hzb : z b = (x c && x d) := by
      rw [show z b = y b from unchanged hs hnb y]
      simp [y, Move.change, hb]
    have hz : update (plan a b (c :: d :: e :: cs)) x a = (z b && z v) := by
      rw [plan, update, update_append, update, update]
      change (⟨b,v,a⟩ : Move N).change z a = _
      simp [Move.change, hza]
    rw [result, hz, hzb, List.all_cons, List.all_cons, ← Bool.and_assoc]
    by_cases hboth : (x c && x d) = true
    · have hyc : y c = true :=
        (Function.update_of_ne hcb _ _).trans (Bool.and_eq_true_iff.mp hboth).1
      have hyd : y d = true :=
        (Function.update_of_ne hdb _ _).trans (Bool.and_eq_true_iff.mp hboth).2
      have hrest : z v = (e :: cs).all y :=
        plan_result c d (e :: cs) hd.tail.tail (by simp) y hyc hyd
      rw [hrest, show (e :: cs).all y = (e :: cs).all x from all_update htail _ _]
    · simp [Bool.eq_false_iff.mpr hboth]

end Qatlib.Papers.ImagDBrak24.MainResults.BorrowedPlan
