/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshCandidates

@[expose] public section

/-!
# Addressed candidates from the scheduled Euclidean slots

[Kitaev1995], Theorem 1. The candidate array uses each quotient slot's
actual activity address. The physical stage realizes the fixed-width
prefix and masking program exactly.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- One request per prefix, including the empty prefix with its
activity flag set. -/
def phaseFreshCandidatePlan {n : ℕ} (one : Fin n) (slots : List (PhaseEuclidDigit n)) :
    List (PhasePrefixInput n) :=
  List.zipWith (fun active j => ⟨active, (slots.map PhaseEuclidDigit.quotient).take j⟩)
    (one :: slots.map PhaseEuclidDigit.active) (List.range (slots.length+1))

/-- The candidate addresses produced by the fixed prefix schedule. -/
def phaseFreshFixedCandidates {n : ℕ} (w : ℕ) (z one : Fin n) (slots : List (PhaseEuclidDigit n)) :
    PhaseFreshBlock n (fun m => List (PhaseContinuantAddresses m)) :=
  phaseFreshCandidateList w (slots.length+1) z one (phaseFreshCandidatePlan one slots)

/-- When the first list is long enough, a selector ignoring the left
member reads the entire second list. -/
private theorem phase_zip_ignore_first {A B C : Type} (as : List A) (bs : List B) (f : B → C)
    (h : bs.length ≤ as.length) : List.zipWith (fun _ b => f b) as bs = bs.map f := by
  induction as generalizing bs with
  | nil =>
    have hb : bs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst bs
    rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.map_cons]
      rw [ih bs (by simpa only [List.length_cons, Nat.succ_le_succ_iff] using h)]

set_option maxHeartbeats 450000 in
/-- All the addressed candidate registers exactly match the fixed
continued-fraction candidate array, with the same total Boolean ledger. -/
theorem phase_fresh_fixed_candidates_spec {n : ℕ} (w : ℕ) (z one : Fin n) (slots : List (PhaseEuclidDigit n))
    (x : Reg n) (hz : x z = false) (hone : x one = true) :
    let p := phaseFreshFixedCandidates w z one slots
    let B := slots.map (phaseReadEuclidDigit x)
    p.size = n+(phaseFixedCandidates w B).2 ∧
      p.outputs.map (phaseReadCandidate (p.program.run x)) = (phaseFixedCandidates w B).1 := by
  let plan := phaseFreshCandidatePlan one slots
  let flags := one :: slots.map PhaseEuclidDigit.active
  let indices := List.range (slots.length+1)
  let B := slots.map (phaseReadEuclidDigit x)
  let digits := B.map Prod.snd
  let evaluated := fun j => bitContinuant w (digits.take j)
  have hfit : plan.length ≤ slots.length+1 := by
    simp [plan, phaseFreshCandidatePlan]
  have hbits (j : ℕ) :
      ((slots.map PhaseEuclidDigit.quotient).take j).map (phaseReadWires x) = digits.take j := by
    simp only [List.map_take, List.map_map, digits, B, Function.comp_def, phaseReadEuclidDigit]
  have hflags : flags.map x = true :: B.map Prod.fst := by
    simp only [flags, B, List.map_cons, hone, List.map_map, Function.comp_def, phaseReadEuclidDigit]
  obtain ⟨hsize, hvalues⟩ :=
    phase_fresh_candidate_list_spec w (slots.length+1) z one plan x hz hone hfit
  have hmap : plan.map (phaseDecodePrefixInput w x) =
      List.zipWith (fun a j => phaseMaskCandidate w (x a) (evaluated j).1.swap) flags indices := by
    change (List.zipWith (fun a j => (⟨a, (slots.map PhaseEuclidDigit.quotient).take j⟩ :
      PhasePrefixInput n)) flags indices).map _ = _
    rw [List.map_zipWith]
    simp only [phaseDecodePrefixInput, hbits, evaluated]
  have hmapWork : plan.map (phasePrefixInputWork w x) =
      indices.map (fun j => (evaluated j).2+6*w) := by
    change (List.zipWith (fun a j => (⟨a, (slots.map PhaseEuclidDigit.quotient).take j⟩ :
      PhasePrefixInput n)) flags indices).map _ = _
    rw [List.map_zipWith]
    simp only [phasePrefixInputWork, hbits]
    change List.zipWith (fun _ j => (evaluated j).2+6*w) flags indices = _
    apply phase_zip_ignore_first
    simp [indices, flags]
  constructor
  · have hconstant : (indices.map (fun _ => 6*w)).sum = 6*w*(slots.length+1) := by
      rw [List.map_const', List.sum_replicate_nat,
        show indices.length = slots.length+1 from List.length_range]
      exact Nat.mul_comm _ _
    rw [show (phaseFreshFixedCandidates w z one slots).size = n+(plan.map (phasePrefixInputWork w x)).sum from hsize,
      hmapWork, List.sum_map_add, hconstant]
    simp [phaseFixedCandidates, phaseBitPrefixes, Function.comp_def, B, evaluated, indices, digits]
  · refine hvalues.trans (hmap.trans ?_)
    calc
      _ = List.zipWith (fun b j => phaseMaskCandidate w b (evaluated j).1.swap) (flags.map x) indices :=
        (List.zipWith_map_left (l₁ := flags) (l₂ := indices) (f := x)
          (g := fun b j => phaseMaskCandidate w b (evaluated j).1.swap)).symm
      _ = (phaseFixedCandidates w B).1 := by
        rw [hflags]
        simp [phaseFixedCandidates, phaseBitPrefixes, List.zipWith_map_right, Function.comp_def,
          B, evaluated, indices, digits]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
