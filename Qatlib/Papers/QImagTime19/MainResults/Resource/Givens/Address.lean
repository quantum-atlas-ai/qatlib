/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Canonical

@[expose] public section

/-!
# Selecting and routing a pair of addresses

The address permutations of `KnownFrameLocalSynthesis` can be chosen
with a fixed order. Swap the least differing bit to the last position,
flip bits in increasing order and fan out to the remaining differences.
Only X and CNOT occur. The contents of the two-level block play no role.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab

open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CircuitImpl.MultiControl

variable {m : ℕ} {x y : Reg (m+1)} {U : Matrix Bool Bool ℂ}

/-- Select the least differing bit. The default branch is only used
on an illegal pair of identical addresses. -/
def pivotWire (x y : Reg (m+1)) : Fin (m+1) :=
  let d := Finset.univ.filter (fun i => x i ≠ y i)
  if h : d.Nonempty then d.min' h else Fin.last m

theorem pivotWire_diff (hxy : x ≠ y) : x (pivotWire x y) ≠ y (pivotWire x y) := by
  let d := Finset.univ.filter (fun i => x i ≠ y i)
  have hd : d.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have he : pivotWire x y = d.min' hd := dite_eq_left hd
  rw [he]
  exact (Finset.mem_filter.mp (Finset.min'_mem d hd)).2

/-- List the selected wires in their natural order. -/
def wires (m : ℕ) (p : Fin m → Bool) : List (Fin m) := (List.finRange m).filter p

private theorem wires_nodup {n : ℕ} (p : Fin n → Bool) : (wires n p).Nodup :=
  (List.nodup_finRange n).filter p

private theorem wires_length {n : ℕ} (p : Fin n → Bool) : (wires n p).length ≤ n :=
  (List.length_filter_le _ _).trans_eq List.length_finRange

/-- The X and CNOT routing program. -/
def route (x y : Reg (m+1)) : List (ReflectionGate (m+1)) :=
  let t := pivotWire x y
  let w := Fin.last m
  let u := x ∘ Equiv.swap t w
  let v := y ∘ Equiv.swap t w
  let fs := wires (m+1) fun i => decide (u i ≠ knownControlAddress m false i)
  let cs := wires (m+1) fun i => decide (i ≠ w ∧ u i ≠ v i)
  knownSwapSteps t w ++ knownFlipSteps fs ++ knownFanoutSteps w cs

/-- The selected pair reaches the two canonical addresses. -/
theorem route_spec (hxy : x ≠ y) :
    reflectionLegal (route x y) ∧ (route x y).length ≤ 2*(m+1)+3 ∧
    Run 1 (reflectionCompile (route x y)) (Ket x) = Ket (knownControlAddress m false) ∧
    Run 1 (reflectionCompile (route x y)) (Ket y) = Ket (knownControlAddress m true) := by
  let t := pivotWire x y
  let w := Fin.last m
  let u := x ∘ Equiv.swap t w
  let v := y ∘ Equiv.swap t w
  let a := knownControlAddress m false
  let fs := wires (m+1) fun i => decide (u i ≠ a i)
  let cs := wires (m+1) fun i => decide (i ≠ w ∧ u i ≠ v i)
  have hf (i) : i ∈ fs ↔ u i ≠ a i := by simp [fs,wires]
  have hc (i) : i ∈ cs ↔ i ≠ w ∧ u i ≠ v i := by simp [cs,wires]
  have hw : w ∉ cs := fun h => ((hc _).mp h).1 rfl
  have ha : a w = false := by simp [a,knownControlAddress,w]
  have hd : u w ≠ v w := by simpa [u,v,w,t] using! pivotWire_diff hxy
  obtain ⟨hs,hl,hsw⟩ := knownSwapSteps_spec t w
  have ha' : (fun i => if i ∈ fs then !(u i) else u i) = a := by
    funext i
    rw [if_congr (hf i) rfl rfl]
    cases u i <;> cases a i <;> decide
  have hb : (if w ∈ fs then !(v w) else v w) = true := by
    rw [if_congr (hf w) rfl rfl,ha]
    revert hd
    cases u w <;> cases v w <;> decide
  have hre (z : Reg (m+1)) : Run 1 (reflectionCompile (route x y)) (Ket z) =
      let z' := z ∘ Equiv.swap t w
      let z'' := fun i => if i ∈ fs then !(z' i) else z' i
      Ket (fun i => if i ∈ cs then z'' i ^^ z'' w else z'' i) := by
    change Run 1 (reflectionCompile (knownSwapSteps t w ++ knownFlipSteps fs ++
      knownFanoutSteps w cs)) (Ket z) = _
    rw [reflectionCompile_append,reflectionCompile_append,run_append,run_append,hsw,
      knownFlipSteps_action fs (wires_nodup _),knownFanoutSteps_action w cs (wires_nodup _) hw]
  refine ⟨?_,?_,?_,?_⟩
  · rw [route, reflectionLegal_append, reflectionLegal_append]
    exact ⟨⟨hs,knownFlipSteps_legal fs⟩,knownFanoutSteps_legal w cs hw⟩
  · have hfl : fs.length ≤ m+1 := wires_length _
    have hcl : cs.length ≤ m+1 := wires_length _
    change (knownSwapSteps t w ++ knownFlipSteps fs ++ knownFanoutSteps w cs).length ≤ _
    simp only [List.length_append,knownFlipSteps,knownFanoutSteps,List.length_map]
    omega
  · rw [hre]
    apply congrArg (fun z : Reg (m+1) => Qatlib.Foundations.PureStateMath.Ket z)
    funext i
    change (if i ∈ cs then (if i ∈ fs then !(u i) else u i) ^^
      (if w ∈ fs then !(u w) else u w) else if i ∈ fs then !(u i) else u i) = a i
    have hfi (j) : (if j ∈ fs then !(u j) else u j) = a j := congrFun ha' j
    simp [hfi, ha]
  · rw [hre]
    apply congrArg (fun z : Reg (m+1) => Qatlib.Foundations.PureStateMath.Ket z)
    funext i
    change (if i ∈ cs then (if i ∈ fs then !(v i) else v i) ^^
      (if w ∈ fs then !(v w) else v w) else if i ∈ fs then !(v i) else v i) =
      knownControlAddress m true i
    rw [hb]
    by_cases hi : i = w
    · subst i
      rw [ite_eq_right hw, hb]
      simp [knownControlAddress]
    · have hai : a i = true := by simpa [a,knownControlAddress,w] using! hi
      simp only [hc, hf, hai, hi, ne_eq, not_false_eq_true, true_and]
      cases u i <;> cases v i <;> simp [knownControlAddress]

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
