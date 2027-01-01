/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.TwoWord.Alphabet

@[expose] public section

/-!
# Nonzero coefficients at active slots of compressed addresses
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.TwoWord

open Matrix
open scoped Kronecker Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (bypass lookup Small)
open Qatlib.Papers.LindbladSim16.MainResults.Addressed (access records LabelPair)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (word)

variable {b c n k g D m q r h : ℕ} {t : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (activeList compressed scalar)

private theorem get_or {I : Type} (P : I → Prop) (z : I) (hz : P z) (a : List I)
    (h : ∀ x ∈ a, P x) (i : ℕ) : P (a.getD i z) := by
  induction a generalizing i with
  | nil => simpa using hz
  | cons x xs ih =>
    cases i
    · simpa using h x (by simp)
    · rw [List.getD_cons_succ]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

private theorem active {I : Type} [DecidableEq I] (P : I → Prop) (z : I)
    (u : Fin r → I) (h : ∀ j, P (u j)) :
    ∀ x ∈ activeList z u, P x := by
  induction r with
  | zero => simp [activeList]
  | succ r ih =>
    intro x hx
    rw [activeList,List.mem_append] at hx
    rcases hx with hs | hs
    · exact ih _ (fun i => h i.succ) x hs
    · split at hs
      · contradiction
      · rw [List.mem_singleton] at hs
        exact hs.symm ▸ h 0

/-- If a product coefficient is nonzero, a lookup can only return
a nonzero coefficient or a blank with coefficient one. -/
theorem nonzero {I J : Type} [DecidableEq I] [DecidableEq J]
    (R : Rows D I J) (z : I × J) (hz : R.coeff z.1 z.2 = 1)
    (u : Small z r h) (hu : scalar R u.val ≠ 0) (i : Fin h) :
    R.coeff (lookup u i).1 (lookup u i).2 ≠ 0 := by
  let P := fun x : I × J => R.coeff x.1 x.2 ≠ 0
  have ha : ∀ j, P (u.val j) := by
    intro j hj
    exact hu (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  exact get_or P z (by simp [P,hz]) _ (active P z _ ha) i.val

/-- In a compressed control record the phase flag can only be set
if the single term at that slot has nonzero coefficient. This holds
on the entire logical code space, including all padded addresses. -/
theorem enabled {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (R : Rows D I J) (z : I × J) (hz : R.coeff z.1 z.2 = 1)
    (x : LabelPair z r h) (i : Fin h) :
    let a := records R z x i
    a.1 = true → R.coeff a.2.1 a.2.2 ≠ 0 := by
  let C := compressed R z r h
  dsimp only [records]
  by_cases hp : 0 < C.mass x.1
  · rw [ite_eq_left hp]
    simp only [decide_eq_true_eq]
    intro hx
    have hs := Addressed.nonzero_component R z x hx
    exact nonzero R z hz x.2 (fun e => hx (hs.trans e)) i.rev
  · rw [ite_eq_right hp]
    simp

end Qatlib.Papers.LindbladSim16.MainResults.TwoWord
