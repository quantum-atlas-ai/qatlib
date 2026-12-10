/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DegenerateQ19.MainResults.EchelonDecode

@[expose] public section

/-!
# Reusing Gaussian elimination for the OSD-w search

[DegenerateQ19], Section 3.1, tries the two possible values of each
selected information coordinate. After eliminating the check matrix,
one flip is repaired by reading one reduced column at the stored pivot
rows. This takes a single pass over a candidate instead of another
matrix elimination. The binary search charges one update per branch
point and one score per leaf.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.DegenerateQ19.MainResults

variable {I R V : Type*}

/-- Apply an information-bit flip and subtract the induced pivot correction. -/
def echelonFlip [DecidableEq I] (work : EchelonWork R I) (j : I) (candidate : Bits I) : Bits I :=
  candidate + Pi.single j 1 - readEchelonRhs work (work.matrix.col j)

section PivotUpdate

variable [Fintype I] [DecidableEq I] [DecidableEq R]

/-- The corrected flip retains the target syndrome when the changed column
lies in the pivot span of the reduced matrix. -/
theorem echelon_flip_syndrome (H : Matrix R I (ZMod 2)) (s : Bits R)
    (work : EchelonWork R I) (hwork : EchelonInvariant H s work) (j : I)
    (hj : InPivotSpan work.matrix work.pivots (columnSyndrome work.matrix j))
    (e : Bits I) (he : H.mulVec e = s) :
    H.mulVec (echelonFlip work j e) = s := by
  obtain ⟨x, hx, hm⟩ := hj
  have hm' : work.matrix.mulVec x = work.matrix.col j := by
    simpa only [columnSyndrome, Matrix.mulVec_single_one] using hm
  have hr := read_echelon_rhs_eq H s (work.matrix.col j) work hwork x hx hm'
  apply (hwork.sameSystem _).mp
  rw [echelonFlip, hr, Matrix.mulVec_sub, Matrix.mulVec_add, hm',
    Matrix.mulVec_single_one, (hwork.sameSystem e).mpr he, add_sub_cancel_right]

/-- The corrected flip changes just the chosen bit among the information coordinates. -/
theorem echelon_flip_information (H : Matrix R I (ZMod 2)) (s : Bits R)
    (work : EchelonWork R I) (hwork : EchelonInvariant H s work) (j : I) (e : Bits I)
    (i : I) (hi : i ∉ work.pivots) :
    echelonFlip work j e i = e i + (Pi.single j (1 : ZMod 2) : Bits I) i := by
  have hnone : work.rowFor i = none := by
    cases h : work.rowFor i with
    | none => rfl
    | some p => exact (hi (hwork.marked i p h).1).elim
  simp [echelonFlip, readEchelonRhs, hnone]

end PivotUpdate

/-- A candidate is reachable by leaving or flipping each tested position
exactly once in order. -/
def TrialCandidate (flip : I → V → V) : List I → V → V → Prop
  | [], initial, result => result = initial
  | i :: rest, initial, result =>
    TrialCandidate flip rest initial result ∨ TrialCandidate flip rest (flip i initial) result

/-- The chosen vector, its score, and the search's work counts. -/
structure TrialMinimum (V : Type*) where
  candidate : V
  score : ℕ
  scored : ℕ
  updates : ℕ

/-- Search both assignments at each tested position and keep the minimum score. -/
def chooseTrials (flip : I → V → V) (score : V → ℕ) : List I → V → TrialMinimum V
  | [], v => ⟨v, score v, 1, 0⟩
  | i :: rest, v =>
    let a := chooseTrials flip score rest v
    let b := chooseTrials flip score rest (flip i v)
    let best := if a.score ≤ b.score then a else b
    ⟨best.candidate, best.score, a.scored + b.scored, a.updates + b.updates + 1⟩

/-- For `w` tested bits the search scores `2^w` candidates and performs
`2^w-1` single-bit updates. -/
theorem choose_trials_counts (flip : I → V → V) (score : V → ℕ) (tests : List I) (v : V) :
    (chooseTrials flip score tests v).scored = 2 ^ tests.length ∧
      (chooseTrials flip score tests v).updates + 1 = 2 ^ tests.length := by
  induction tests generalizing v with
  | nil => exact ⟨rfl, rfl⟩
  | cons i rest ih =>
    have ha := ih v
    have hb := ih (flip i v)
    simp only [chooseTrials, List.length_cons, pow_succ]
    omega

/-- The recorded minimum is an actual trial, its score is correct, and
every allowed trial has at least its score. -/
theorem choose_trials_spec (flip : I → V → V) (score : V → ℕ) (tests : List I) (v : V) :
    let best := chooseTrials flip score tests v
    TrialCandidate flip tests v best.candidate ∧ best.score = score best.candidate ∧
      ∀ u, TrialCandidate flip tests v u → best.score ≤ score u := by
  induction tests generalizing v with
  | nil =>
    exact ⟨rfl, rfl, fun u hu => (congrArg score hu.symm).le⟩
  | cons i rest ih =>
    obtain ⟨hca, hsa, hminA⟩ := ih v
    obtain ⟨hcb, hsb, hminB⟩ := ih (flip i v)
    by_cases h : (chooseTrials flip score rest v).score ≤ (chooseTrials flip score rest (flip i v)).score
    · simp only [chooseTrials, ite_eq_left h, TrialCandidate]
      exact ⟨Or.inl hca, hsa, fun u hu => hu.elim (hminA u) (fun hh => h.trans (hminB u hh))⟩
    · simp only [chooseTrials, ite_eq_right h, TrialCandidate]
      exact ⟨Or.inr hcb, hsb, fun u hu => hu.elim (fun hh => (Nat.le_of_not_ge h).trans (hminA u hh))
        (hminB u)⟩

/-- A traversal choosing which tested positions to flip is among
the candidates visited by the search. -/
theorem filtered_trial_candidate (flip : I → V → V) (tests : List I) (test : I → Bool) (v : V) :
    TrialCandidate flip tests v ((tests.filter test).foldl (fun x i => flip i x) v) := by
  induction tests generalizing v with
  | nil => rfl
  | cons i rest ih =>
    by_cases h : test i
    · simp only [List.filter_cons, h, TrialCandidate]
      exact Or.inr (ih (flip i v))
    · simp only [List.filter_cons, h, TrialCandidate]
      exact Or.inl (ih v)

/-- The number of coordinate visits for the update and scoring passes is
bounded by twice the word width times the number of tried assignments.
Each dense update and score can be performed in one pass over that word. -/
theorem choose_trials_coordinate_visits (flip : I → V → V) (score : V → ℕ) (width : ℕ)
    (tests : List I) (v : V) :
    ((chooseTrials flip score tests v).updates + (chooseTrials flip score tests v).scored) * width ≤
      (2 * 2 ^ tests.length) * width := by
  have h := choose_trials_counts flip score tests v
  exact Nat.mul_le_mul_right _ (by omega)

/-- A property preserved by each allowed flip holds at each tested leaf. -/
theorem trial_candidate_preserves (flip : I → V → V) (tests : List I) (v u : V) (P : V → Prop)
    (hv : P v) (hflip : ∀ i ∈ tests, ∀ x, P x → P (flip i x))
    (hu : TrialCandidate flip tests v u) : P u := by
  induction tests generalizing v with
  | nil => exact hu.symm ▸ hv
  | cons i rest ih =>
    have ht (j : I) (hj : j ∈ rest) := hflip j (List.mem_cons_of_mem _ hj)
    rcases hu with hu | hu
    · exact ih v hv ht hu
    · exact ih (flip i v) (hflip i List.mem_cons_self v hv) ht hu

end Qatlib.Papers.DegenerateQ19.MainResults
