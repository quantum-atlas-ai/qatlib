/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DegenerateQ19.MainResults.EchelonCost
public import Qatlib.Papers.DegenerateQ19.MainResults.EchelonTrials
public import Qatlib.Papers.DegenerateQ19.MainResults.OrderedSearch

@[expose] public section

/-!
# Dense OSD-w with a shared elimination

[DegenerateQ19], Algorithm 1, optimizes over the assignments to the
least reliable information positions. The implementation below uses
one augmented elimination for all trials. At an internal search node
it updates a single information bit, and repairs its syndrome using
the corresponding column of the reduced matrix.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.DegenerateQ19.MainResults

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

/-- Apply OSD-w using the computed pivot set and the first information
positions from the original reliability order. -/
def echelonOrderedSearch (H : Matrix R I (ZMod 2)) (rows : List R) (order : List I)
    (s : Bits R) (hard : Bits I) (w : ℕ) (score : Bits I → ℕ) : TrialMinimum (Bits I) :=
  let work := echelonScan rows order (echelonStart H (s - H.mulVec hard))
  let xs := ((order.filter fun i => i ∉ work.pivots).take w)
  let best := chooseTrials (echelonFlip work) (fun x => score (x + hard)) xs
    (readEchelonRhs work work.rhs)
  { best with candidate := best.candidate + hard }

omit [Fintype R] in
private theorem fold_echelon_information (H : Matrix R I (ZMod 2)) (s : Bits R)
    (work : EchelonWork R I) (hwork : EchelonInvariant H s work) (tests : List I) (hn : tests.Nodup)
    (i : I) (hi : i ∉ work.pivots) (x : Bits I) :
    (tests.foldl (fun e j => echelonFlip work j e) x) i =
      x i + if i ∈ tests then 1 else 0 := by
  induction tests generalizing x with
  | nil => simp
  | cons j rest ih =>
    rw [List.foldl_cons, ih (List.nodup_cons.mp hn).2,
      echelon_flip_information H s work hwork j x i hi]
    by_cases h : i = j
    · subst j
      simp [(List.nodup_cons.mp hn).1]
    · simp [h]

private theorem binary_toggle_to (desired original : ZMod 2) :
    (if desired = original then 0 else 1) + original = desired := by
  have hbit (x : ZMod 2) : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hbit desired with hd | hd <;> rcases hbit original with ho | ho <;> rw [hd, ho] <;> decide

/-- The dense search realizes the requested syndrome and returns a candidate
of minimum weight among all the assignments specified by the source. -/
theorem echelon_ordered_search_spec (H : Matrix R I (ZMod 2)) (rows : List R) (order : List I)
    (hrows : ∀ r, r ∈ rows) (horder : ∀ i, i ∈ order) (hdistinct : order.Nodup)
    (s : Bits R) (hs : s ∈ Set.range H.mulVec) (hard : Bits I) (w : ℕ) (score : Bits I → ℕ) :
    let result := echelonOrderedSearch H rows order s hard w score
    H.mulVec result.candidate = s ∧ result.score = score result.candidate ∧
      ∀ a, result.score ≤ score (osdCandidate H order horder s hs w hard a) := by
  let residual := s - H.mulVec hard
  let work := echelonScan rows order (echelonStart H residual)
  let expected := testedCoordinates order (greedyPivots H order ∅) w
  let tests := ((order.filter fun i => i ∉ work.pivots).take w)
  let initial := readEchelonRhs work work.rhs
  let trialScore := fun x : Bits I => score (x + hard)
  let best := chooseTrials (echelonFlip work) trialScore tests initial
  obtain ⟨hwork, hpivots⟩ := echelon_scan_spec H residual rows hrows order _
    (echelon_start_invariant H residual)
  have hp : work.pivots = greedyPivots H order ∅ := hpivots
  have hcoords : tests.toFinset = expected := by
    change ((order.filter fun i => i ∉ work.pivots).take w).toFinset = _
    rw [hp]
    rfl
  have hnodup : tests.Nodup := (hdistinct.filter _).take
  have hr : residual ∈ Set.range H.mulVec := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨x - hard, by rw [Matrix.mulVec_sub, hx]⟩
  have hinit := echelon_solve_spec H residual hr rows order hrows horder
  have hzero : PivotSupported work.pivots initial := by rw [hp]; exact hinit.1
  have hspan (j : I) : InPivotSpan work.matrix work.pivots (columnSyndrome work.matrix j) := by
    apply (hwork.sameTest _ _).mpr
    rw [hp]
    exact visited_column_in_span H order ∅ j (horder j)
  have hvalid (u : Bits I) (hu : TrialCandidate (echelonFlip work) tests initial u) :
      H.mulVec (u + hard) = s := by
    have hh : H.mulVec u = residual := trial_candidate_preserves (echelonFlip work) tests initial u
      (fun x => H.mulVec x = residual) hinit.2
      (fun j _ v hv => echelon_flip_syndrome H residual work hwork j (hspan j) v hv) hu
    rw [Matrix.mulVec_add, hh]
    exact sub_add_cancel _ _
  have hm := choose_trials_spec (echelonFlip work) trialScore tests initial
  change H.mulVec (best.candidate + hard) = s ∧ best.score = score (best.candidate + hard) ∧ _
  refine ⟨hvalid best.candidate hm.1, hm.2.1, ?_⟩
  intro a
  let desired := assignTested expected hard a
  let mask := fun i => decide (desired i ≠ hard i)
  let flips := tests.filter mask
  let tried := flips.foldl (fun x j => echelonFlip work j x) initial
  have ht : TrialCandidate (echelonFlip work) tests initial tried :=
    filtered_trial_candidate _ _ mask initial
  have hmemb (i : I) : i ∈ flips ↔ desired i ≠ hard i := by
    change i ∈ tests.filter mask ↔ _
    rw [List.mem_filter]
    constructor
    · exact fun h => of_decide_eq_true h.2
    · intro h
      have hi : i ∈ expected := by
        by_contra hn
        exact h (by simp [desired, assignTested, hn])
      exact ⟨List.mem_toFinset.mp (hcoords.symm ▸ hi), decide_eq_true h⟩
  have hinfo (i : I) (hi : i ∉ greedyPivots H order ∅) : (tried + hard) i = desired i := by
    have hi' : i ∉ work.pivots := by rw [hp]; exact hi
    have he := fold_echelon_information H residual work hwork flips (hnodup.filter _) i hi' initial
    change tried i = _ at he
    change tried i + hard i = _
    rw [he, hzero i hi', zero_add]
    by_cases h : desired i = hard i
    · simp [hmemb, h]
    · simpa [hmemb, h] using binary_toggle_to (desired i) (hard i)
  have hmatch : tried + hard = osdCandidate H order horder s hs w hard a :=
    (syndrome_encode_iff H _ (greedy_pivots_basis H order horder) s hs desired _).mp
      ⟨hvalid tried ht, hinfo⟩
  rw [← hmatch]
  exact hm.2.2 tried ht

/-- Dense trials add at most `2n·2^w` coordinate visits after the shared
elimination, for `n` information and pivot positions together. -/
theorem echelon_ordered_trial_cost (H : Matrix R I (ZMod 2)) (rows : List R) (order : List I)
    (s : Bits R) (hard : Bits I) (w : ℕ) (score : Bits I → ℕ) :
    let result := echelonOrderedSearch H rows order s hard w score
    (result.updates + result.scored) * Fintype.card I ≤ 2 * 2^w * Fintype.card I := by
  let work := echelonScan rows order (echelonStart H (s - H.mulVec hard))
  let tests := (order.filter fun i => i ∉ work.pivots).take w
  let best := chooseTrials (echelonFlip work) (fun x => score (x + hard)) tests
    (readEchelonRhs work work.rhs)
  have hlen : tests.length ≤ w := by simp [tests, List.length_take]
  change (best.updates + best.scored) * Fintype.card I ≤ _
  exact (choose_trials_coordinate_visits _ _ (Fintype.card I) tests _).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hlen)))

/-- The dense implementation pays one cubic elimination charge and at most
`2n·2^w` coordinate visits in the trial search. This counts the scan and
the trial passes, with the input already supplied in reliability order. -/
theorem echelon_ordered_dense_cost {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (s : Bits (Fin m)) (hard : Bits (Fin n)) (w : ℕ) (score : Bits (Fin n) → ℕ)
    (hmn : m ≤ n) :
    let work := denseEchelon H (s - H.mulVec hard)
    let result := echelonOrderedSearch H (List.finRange m) (List.finRange n) s hard w score
    work.rowTests + work.fieldOps + (result.updates + result.scored) * n ≤
      3 * (n + 1)^3 + 2 * 2^w * n :=
  Nat.add_le_add (dense_echelon_cubic H (s - H.mulVec hard) hmn)
    (by simpa only [Fintype.card_fin] using
      echelon_ordered_trial_cost H (List.finRange m) (List.finRange n) s hard w score)

end Qatlib.Papers.DegenerateQ19.MainResults
