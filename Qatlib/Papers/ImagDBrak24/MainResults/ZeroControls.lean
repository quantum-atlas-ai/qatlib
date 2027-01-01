/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.FreshPrograms
public import Qatlib.Papers.ImagDBrak24.MainResults.ConditionalPulse
import Mathlib.Data.List.Nodup

/-!
# Testing an all-zero address with either phase construction

Equation (208) of [GluzaEtAl2024ImagDBrak] assigns a phase to the all-zero
logical address. Every tested logical bit is conjugated by X. A genuine
clean output flag is separate from those tested bits, and neither the
number of T gates nor the recorded measurement strings change.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.ZeroControls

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

/-- An X gate on each selected wire. -/
def flips (cs : List (Fin N)) : Trace N := cs.flatMap fun i => emit [.x i]

/-- Complement just the selected bits. -/
def complement (cs : List (Fin N)) (x : Reg N) : Reg N :=
  fun i => if i ∈ cs then !x i else x i

/-- The address predicate of the source reflection. -/
def zeroAddress (cs : List (Fin N)) (x : Reg N) : Bool := cs.all fun i => !x i

/-- The condition tests every selected bit and no other bit. -/
theorem zero_iff (cs : List (Fin N)) (x : Reg N) :
    zeroAddress cs x = true ↔ ∀ i ∈ cs, x i = false := by
  simp [zeroAddress]

/-- Compute and undo the input basis change around an actual trace. -/
def wrap (cs : List (Fin N)) (w : Trace N) : Trace N := flips cs ++ w ++ flips cs

private theorem flips_basis {cs : List (Fin N)} (hd : cs.Nodup) (x : Reg N) :
    ApplyGate (effect (flips cs)) (Ket x) = Ket (complement cs x) := by
  induction cs generalizing x with
  | nil =>
    have h : complement [] x = x := by funext i; simp [complement]
    rw [h]
    exact applyGate_one _
  | cons c cs ih =>
    obtain ⟨hc,hd⟩ := List.nodup_cons.mp hd
    rw [show flips (c :: cs) = emit [.x c] ++ flips cs by simp [flips], effect_append,
      applyGate_mul, flip_basis, ih hd]
    congr 1
    funext i
    by_cases hi : i = c
    · subst i
      simp [complement,hc]
    · simp [complement,hi]

private theorem flips_spec (cs : List (Fin N)) :
    Costs (flips cs) 0 0 0 0 ∧ records (flips cs) = [] ∧ phases (flips cs) = [] := by
  induction cs with
  | nil => exact ⟨empty_cost,rfl,rfl⟩
  | cons c cs ih =>
    rw [show flips (c :: cs) = emit [.x c] ++ flips cs by simp [flips]]
    exact ⟨(flip_cost _).append ih.1,by rw [records_append, no_records, ih.2.1]; rfl,
      by rw [phases_append, no_phases, ih.2.2]; rfl⟩

/-- The basis changes add no T, CZ, phase or readout events. -/
theorem wrap_cost {w : Trace N} {a b m r : ℕ} (cs : List (Fin N)) (h : Costs w a b m r) :
    Costs (wrap cs w) a b m r := by
  have hf := (flips_spec cs).1
  simpa only [wrap, zero_add, add_zero] using (hf.append h).append hf

/-- The labels and angles in a wrapped trace occur in the original order. -/
theorem wrap_labels (cs : List (Fin N)) (w : Trace N) :
    records (wrap cs w) = records w ∧ phases (wrap cs w) = phases w := by
  obtain ⟨_,hm,hp⟩ := flips_spec cs
  simp only [wrap, records_append, phases_append, hm, hp, List.nil_append,
    List.append_nil, and_self]

/-- Testing all ones on the complemented bits is equivalent to testing all zeros. -/
theorem all_complement (cs : List (Fin N)) (x : Reg N) :
    cs.all (complement cs x) = zeroAddress cs x := by
  rw [Bool.eq_iff_iff, List.all_eq_true, zero_iff]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ cs <;> simp [hi, complement]

/-- The all-zero predicate is independent of an extra clean output wire. -/
theorem independent {t : Fin N} {cs : List (Fin N)} (ht : t ∉ cs) :
    Independent (zeroAddress cs) t := by
  intro x b
  rw [Bool.eq_iff_iff, zero_iff, zero_iff]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ cs
  · have hit : i ≠ t := fun he => ht (he ▸ hi)
    rw [Function.update_of_ne hit]
  · simp [hi]

/-- The two X sweeps implement the all-zero condition without changing
the common measurement amplitude. -/
theorem wrap_basis {w : Trace N} {t : Fin N} {k : ℕ} {θ : ℝ} {m : Bool}
    {cs : List (Fin N)} (hd : cs.Nodup) (x : Reg N)
    (h : Acts w (.mcp θ m) t k (complement cs x) (cs.all (complement cs x))) :
    Acts (wrap cs w) (.mcp θ m) t k x (zeroAddress cs x) := by
  have hi : complement cs (complement cs x) = x := by
    funext i
    by_cases hs : i ∈ cs <;> simp [complement, hs]
  unfold Acts at h ⊢
  rw [output, Function.update_eq_self, all_complement] at h
  rw [wrap, effect_append, effect_append, applyGate_mul, applyGate_mul,
    flips_basis hd, h, reflectionApplyGate_smul, flips_basis hd, hi, output,
    Function.update_eq_self]

/-- Separating the tested wires and work wires preserves their multiset. -/
theorem fresh_perm (a b t : Fin N) (cs : FreshControls.Tail N) :
    (a :: b :: t :: FreshControls.addresses cs).Perm
      (FreshControls.inputs a b cs ++ t :: cs.map Prod.snd) := by
  have hp : (FreshControls.addresses cs).Perm (cs.map Prod.fst ++ cs.map Prod.snd) := by
    unfold FreshControls.addresses
    induction cs with
    | nil => exact .refl _
    | cons z cs ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons]
      exact List.Perm.cons _ ((ih.cons z.2).trans List.perm_middle.symm)
  exact List.Perm.cons _ (List.Perm.cons _ ((hp.cons t).trans List.perm_middle.symm))

/-- All fresh flags and the separate target are outside the list of
tested data. This follows from the layout, without a state assumption. -/
theorem fresh_layout {a b t : Fin N} {cs : FreshControls.Tail N}
    (hd : FreshControls.Distinct a b t cs) :
    let is := FreshControls.inputs a b cs
    is.Nodup ∧ t ∉ is ∧ ∀ p ∈ cs, p.2 ∉ is := by
  intro is
  obtain ⟨hn,_,hdis⟩ := List.nodup_append'.mp ((fresh_perm _ _ _ _).nodup hd)
  refine ⟨hn, ?_, ?_⟩
  · exact fun ht => hdis ht List.mem_cons_self
  · intro p hpx hi
    exact hdis hi (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hpx,rfl⟩))

end Qatlib.Papers.ImagDBrak24.MainResults.ZeroControls
