/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NANDTrees15.MainResults.ChoiceResistance

@[expose] public section

/-!
# Fault complexity over winning paths

For equation (6) of [JefferyKimmel2015NANDTrees], enumerate the fault count of
each winning path. A player can choose any winning branch. The opponent can
choose either branch, so a strategy wins only when both branches are winnable.
At a player turn with exactly one winnable branch, every retained path gains
one fault. This computes finite fault values for arbitrary even-depth instances
and proves the fault inequality of Lemma 3 using the existing choice recursion.
-/

set_option autoImplicit false

open Qatlib.Papers.NANDTrees15.MainResults
open scoped ENNReal

namespace Qatlib.Papers.NANDTrees15.MainResults

/-- Combine paths at a turn of the player whose winning paths are being counted. -/
def playerPaths : List ℕ → List ℕ → List ℕ
  | [], right => right.map Nat.succ
  | left, [] => left.map Nat.succ
  | left, right => left ++ right

/-- At an opponent turn the strategy must win after either choice. -/
def opponentPaths : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | left, right => left ++ right

/-- Fault counts of all A-winning paths, with A choosing first in each two-turn block. -/
def faultPathsA : {d : ℕ} → Instance d → List ℕ
  | _, .leaf b => if b then [0] else []
  | _, .node4 a b c e => playerPaths (opponentPaths (faultPathsA a) (faultPathsA b))
      (opponentPaths (faultPathsA c) (faultPathsA e))

/-- Fault counts of all B-winning paths, with A acting as opponent in the first turn. -/
def faultPathsB : {d : ℕ} → Instance d → List ℕ
  | _, .leaf b => if b then [] else [0]
  | _, .node4 a b c e => opponentPaths (playerPaths (faultPathsB a) (faultPathsB b))
      (playerPaths (faultPathsB c) (faultPathsB e))

/-- Equation (6): take the largest `2^k` over winning paths, or infinity upon loss. -/
noncomputable def pathFaultWeight (paths : List ℕ) : ℝ≥0∞ :=
  match paths.max? with
  | none => ⊤
  | some k => 2^k

/-- The source fault measure takes the smaller of the two player values. -/
noncomputable def winningFaultComplexity {d : ℕ} (x : Instance d) : ℝ≥0∞ :=
  min (pathFaultWeight (faultPathsA x)) (pathFaultWeight (faultPathsB x))

private theorem player_paths_empty (L R : List ℕ) : playerPaths L R = [] ↔ L = [] ∧ R = [] := by
  cases L <;> cases R <;> simp [playerPaths]

private theorem opponent_paths_empty (L R : List ℕ) : opponentPaths L R = [] ↔ L = [] ∨ R = [] := by
  cases L <;> cases R <;> simp [opponentPaths]

/-- The winning path lists are nonempty precisely on the corresponding source instances. -/
theorem fault_paths_empty_iff {d : ℕ} (x : Instance d) :
    (faultPathsA x = [] ↔ x.nandEval = false) ∧ (faultPathsB x = [] ↔ x.nandEval = true) := by
  induction x with
  | leaf b => cases b <;> simp [faultPathsA, faultPathsB, Instance.nandEval]
  | node4 a b c e ha hb hc he =>
      simp only [faultPathsA, faultPathsB, player_paths_empty, opponent_paths_empty,
        ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, he.1, he.2, Instance.nandEval]
      cases a.nandEval <;> cases b.nandEval <;> cases c.nandEval <;> cases e.nandEval <;> decide

private theorem max_append {L R : List ℕ} {i j : ℕ}
    (hi : L.max? = some i) (hj : R.max? = some j) : (L ++ R).max? = some (max i j) := by
  rcases List.max?_eq_some_iff.mp hi with ⟨hiMem, hiMax⟩
  rcases List.max?_eq_some_iff.mp hj with ⟨hjMem, hjMax⟩
  apply List.max?_eq_some_iff.mpr
  refine ⟨?_, ?_⟩
  · rcases le_total i j with h | h
    · exact List.mem_append_right _ (by simpa only [max_eq_right h] using hjMem)
    · exact List.mem_append_left _ (by simpa only [max_eq_left h] using hiMem)
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact (hiMax _ h).trans (le_max_left _ _)
    · exact (hjMax _ h).trans (le_max_right _ _)

private theorem max_succ {L : List ℕ} {i : ℕ} (h : L.max? = some i) :
    (L.map Nat.succ).max? = some (i+1) := by
  rcases List.max?_eq_some_iff.mp h with ⟨hmem, hmax⟩
  apply List.max?_eq_some_iff.mpr
  refine ⟨List.mem_map_of_mem hmem, ?_⟩
  intro j hj
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
  exact Nat.succ_le_succ (hmax _ hk)

private theorem weight_nil : pathFaultWeight [] = ⊤ := rfl

private theorem two_mul_inv_eq (x : ℝ≥0∞) : (x * 2)⁻¹ = x⁻¹ * (2 : ℝ≥0∞)⁻¹ :=
  ENNReal.mul_inv (Or.inr ENNReal.ofNat_ne_top) (Or.inr two_ne_zero)

private theorem parallel_le_left (a b : ℝ≥0∞) : parallelRes a b ≤ a := by
  rw [parallelRes, ← inv_inv a, ENNReal.inv_le_inv]
  simp only [inv_inv]
  exact le_add_right le_rfl

private theorem parallel_le_right (a b : ℝ≥0∞) : parallelRes a b ≤ b := by
  rw [show parallelRes a b = parallelRes b a by simp [parallelRes, add_comm]]
  exact parallel_le_left b a

private theorem parallel_mono {a b c e : ℝ≥0∞} (ha : a ≤ c) (hb : b ≤ e) :
    parallelRes a b ≤ parallelRes c e :=
  ENNReal.inv_le_inv.mpr (add_le_add (ENNReal.inv_le_inv.mpr ha) (ENNReal.inv_le_inv.mpr hb))

private theorem parallel_self (x : ℝ≥0∞) : parallelRes x x = x / 2 := by
  rw [parallelRes, ← mul_two, two_mul_inv_eq, inv_inv, div_eq_mul_inv]

private theorem parallel_double (a b : ℝ≥0∞) :
    parallelRes (a * 2) (b * 2) = parallelRes a b * 2 := by
  simp only [parallelRes, two_mul_inv_eq, ← add_mul]
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp)), inv_inv]

private theorem mul_two_div_two (x : ℝ≥0∞) : x * 2 / 2 = x := by
  rw [div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

private theorem div_two_mul_two (x : ℝ≥0∞) : x / 2 * 2 = x := by
  rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

private theorem le_half_iff {a b : ℝ≥0∞} : a ≤ b / 2 ↔ a * 2 ≤ b :=
  ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)

private theorem opponent_weight_bound (L R : List ℕ) {a b : ℝ≥0∞}
    (ha : a ≤ pathFaultWeight L) (hb : b ≤ pathFaultWeight R) :
    (a+b) / 2 ≤ pathFaultWeight (opponentPaths L R) := by
  rcases hi : L.max? with _ | i
  · rw [List.max?_eq_none_iff.mp hi, opponentPaths, weight_nil]
    exact le_top
  rcases hj : R.max? with _ | j
  · rw [List.max?_eq_none_iff.mp hj]
    cases L <;> exact le_top
  have h : opponentPaths L R = L ++ R := by
    cases L <;> cases R <;> simp_all [opponentPaths]
  rw [h, pathFaultWeight, max_append hi hj]
  have hl : a ≤ (2 : ℝ≥0∞)^max i j := ha.trans (by
    rw [pathFaultWeight, hi]
    exact pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  have hr : b ≤ (2 : ℝ≥0∞)^max i j := hb.trans (by
    rw [pathFaultWeight, hj]
    exact pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  exact (ENNReal.div_le_div_right (add_le_add hl hr) 2).trans_eq (by rw [← mul_two, mul_two_div_two])

private theorem player_weight_bound (L R : List ℕ) {a b : ℝ≥0∞}
    (ha : a ≤ pathFaultWeight L) (hb : b ≤ pathFaultWeight R) :
    parallelRes a b ≤ pathFaultWeight (playerPaths L R) / 2 := by
  rcases hi : L.max? with _ | i <;> rcases hj : R.max? with _ | j
  · simp [List.max?_eq_none_iff.mp hi, List.max?_eq_none_iff.mp hj, playerPaths, weight_nil,
      ENNReal.top_div]
  · rw [List.max?_eq_none_iff.mp hi, playerPaths, pathFaultWeight, max_succ hj]
    change parallelRes a b ≤ (2 : ℝ≥0∞)^(j+1) / 2
    rw [pow_succ, mul_two_div_two]
    exact (parallel_le_right a b).trans (by simpa only [pathFaultWeight, hj] using hb)
  · rw [List.max?_eq_none_iff.mp hj]
    have he : playerPaths L [] = L.map Nat.succ := by cases L <;> rfl
    rw [he, pathFaultWeight, max_succ hi]
    change parallelRes a b ≤ (2 : ℝ≥0∞)^(i+1) / 2
    rw [pow_succ, mul_two_div_two]
    exact (parallel_le_left a b).trans (by simpa only [pathFaultWeight, hi] using ha)
  · have h : playerPaths L R = L ++ R := by cases L <;> cases R <;> simp_all [playerPaths]
    rw [h, pathFaultWeight, max_append hi hj, ← parallel_self]
    refine parallel_mono (ha.trans ?_) (hb.trans ?_)
    · rw [pathFaultWeight, hi]
      exact pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    · rw [pathFaultWeight, hj]
      exact pow_le_pow_right₀ (by norm_num) (le_max_right _ _)

/-- The two source choice values are bounded by their winning-path fault measures. -/
theorem choice_le_winning_path_fault {d : ℕ} (x : Instance d) :
    avgChoiceA x ≤ pathFaultWeight (faultPathsA x) ∧
      avgChoiceB x ≤ pathFaultWeight (faultPathsB x) := by
  induction x with
  | leaf b => cases b <;> simp [avgChoiceA, avgChoiceB, faultPathsA, faultPathsB, pathFaultWeight]
  | node4 a b c e ha hb hc he =>
      constructor
      · have h₀ := opponent_weight_bound _ _ ha.1 hb.1
        have h₁ := opponent_weight_bound _ _ hc.1 he.1
        have h := le_half_iff.mp (player_weight_bound _ _ h₀ h₁)
        rw [← parallel_double, div_two_mul_two, div_two_mul_two] at h
        exact h
      · have h₀ := le_half_iff.mp (player_weight_bound _ _ ha.2 hb.2)
        have h₁ := le_half_iff.mp (player_weight_bound _ _ hc.2 he.2)
        have h := opponent_weight_bound _ _ h₀ h₁
        rw [← add_mul, mul_two_div_two] at h
        exact h

/-- The fault clause of Lemma 3 with equation (6)'s maximum over winning paths. -/
theorem choice_le_winning_fault_complexity {d : ℕ} (x : Instance d) :
    choiceComplexity x ≤ winningFaultComplexity x :=
  min_le_min (choice_le_winning_path_fault x).1 (choice_le_winning_path_fault x).2

end Qatlib.Papers.NANDTrees15.MainResults
