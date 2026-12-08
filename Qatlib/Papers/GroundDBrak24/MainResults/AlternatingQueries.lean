/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.FoldedQueries
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Hamiltonian calls after fusing the diagonal pulses

[GroundDBrak24], Section II.C, uses adjacent diagonal fusion before
counting the physical Hamiltonian simulations. For a product that
starts and ends with a diagonal evolution and alternates with the
current Hamiltonian, the recursion preserves this fusion structure.
The count includes both physical Hamiltonians. The warm-start gates,
elimination of zero pulses, and synthesis costs are separate.
-/

namespace Qatlib.Papers.GroundDBrak24.MainResults.AlternatingQueries

open FoldedQueries

/-- One leading diagonal pulse followed by paired current and diagonal pulses. -/
def alternating (lead : ℝ) : List (ℝ × ℝ) → List (Factor ℝ)
  | [] => [.diagonal lead]
  | (current, following) :: rest => .diagonal lead :: .current current :: alternating following rest

/-- The final diagonal time in the alternating product. -/
def trailingTime (lead : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => lead
  | (_, following) :: rest => trailingTime following rest

/-- The alternating product has one current evolution per pair. -/
theorem alternating_calls (lead : ℝ) (pairs : List (ℝ × ℝ)) :
    formulaCalls (alternating lead pairs) = pairs.length := by
  induction pairs generalizing lead with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨current, following⟩
      simpa [alternating, formulaCalls] using ih following

/-- The compact expansion fuses the adjacent diagonal factors around each adjoint. -/
def fusedChunks (initial : List (Gate ℝ)) (lead : ℝ) : List (ℝ × ℝ) → List (Gate ℝ)
  | [] => []
  | (current, following) :: rest =>
      [.diagonal lead] ++ adjointWord initial ++ [.hamiltonian current] ++ initial ++
        fusedChunks initial following rest

/-- The fused word stores the final diagonal pulse separately from the initial. -/
def fusedExpansion (lead : ℝ) (pairs : List (ℝ × ℝ)) : ℕ → List (Gate ℝ) × ℝ
  | 0 => ([.warm false], 0)
  | k + 1 =>
      let previous := fusedExpansion lead pairs k
      (previous.1 ++ fusedChunks previous.1 lead pairs,
       previous.2 + trailingTime lead pairs)

/-- Close the fused word by appending its final pulse, of time zero at level zero. -/
def fusedWord (lead : ℝ) (pairs : List (ℝ × ℝ)) (k : ℕ) : List (Gate ℝ) :=
  let result := fusedExpansion lead pairs k
  result.1 ++ [.diagonal result.2]

/-- Count the physical input and diagonal Hamiltonian simulations. -/
def simulations (word : List (Gate ℝ)) : ℕ := count .hamiltonian word + count .diagonal word

/-- Physical simulation cost is additive on actual words. -/
@[simp] theorem simulations_append (left right : List (Gate ℝ)) :
    simulations (left ++ right) = simulations left + simulations right := by
  simp only [simulations, count_append]
  omega

/-- Adjointing the physical word keeps the number of simulation calls. -/
@[simp] theorem simulations_adjoint (word : List (Gate ℝ)) :
    simulations (adjointWord word) = simulations word := by
  simp [simulations]

/-- Each fused chunk retains two copies of its initial and two physical simulations. -/
theorem chunk_simulations (initial : List (Gate ℝ)) (lead : ℝ) (pairs : List (ℝ × ℝ)) :
    simulations (fusedChunks initial lead pairs) = (2 * simulations initial + 2) * pairs.length := by
  induction pairs generalizing lead with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨current, following⟩
      have hd : simulations [.diagonal lead] = 1 := rfl
      have hh : simulations [.hamiltonian current] = 1 := rfl
      simp only [fusedChunks, simulations_append, simulations_adjoint, ih following,
                 hd, hh, List.length_cons]
      ring

/-- One plus the initial count satisfies the power recursion on the fused word. -/
theorem prefix_simulations (lead : ℝ) (pairs : List (ℝ × ℝ)) (k : ℕ) :
    simulations (fusedExpansion lead pairs k).1 + 1 = (2 * pairs.length + 1) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change simulations ((fusedExpansion lead pairs k).1 ++
        fusedChunks (fusedExpansion lead pairs k).1 lead pairs) + 1 = _
      rw [simulations_append, chunk_simulations, pow_succ, ← ih]
      ring

/-- The actual fused word contains the printed power of physical simulations. -/
theorem fused_simulations (lead : ℝ) (pairs : List (ℝ × ℝ)) (k : ℕ) :
    simulations (fusedWord lead pairs k) = (2 * pairs.length + 1) ^ k := by
  have last : simulations [.diagonal (fusedExpansion lead pairs k).2] = 1 := rfl
  rw [fusedWord, simulations_append, last, prefix_simulations]

section Semantics

variable {G : Type} [Group G]

/-- Evaluate a physical word in the order of its printed product. -/
def evaluate (warm : G) (diag ham : ℝ → G) (word : List (Gate ℝ)) : G :=
  (word.map (Gate.evaluate warm diag ham)).prod

/-- Concatenation evaluates as multiplication in the unitary group. -/
@[simp] theorem evaluate_append (warm : G) (diag ham : ℝ → G) (left right : List (Gate ℝ)) :
    evaluate warm diag ham (left ++ right) =
      evaluate warm diag ham left * evaluate warm diag ham right := by
  simp [evaluate]

/-- A singleton diagonal word evaluates to the corresponding evolution. -/
@[simp] theorem evaluate_diagonal (warm : G) (diag ham : ℝ → G) (time : ℝ) :
    evaluate warm diag ham [.diagonal time] = diag time := by
  simp [evaluate, Gate.evaluate]

/-- A singleton input-Hamiltonian word evaluates to the corresponding evolution. -/
@[simp] theorem evaluate_hamiltonian (warm : G) (diag ham : ℝ → G) (time : ℝ) :
    evaluate warm diag ham [.hamiltonian time] = ham time := by
  simp [evaluate, Gate.evaluate]

/-- The leading diagonal and current-Hamiltonian factors separate from the remaining step. -/
theorem evaluate_step_cons (warm : G) (diag ham : ℝ → G)
    (hd : ∀ t, diag (-t) = (diag t)⁻¹) (hh : ∀ t, ham (-t) = (ham t)⁻¹)
    (word : List (Gate ℝ)) (lead current following : ℝ) (rest : List (ℝ × ℝ)) :
    evaluate warm diag ham (expandStep (alternating lead ((current, following) :: rest)) word) =
      (evaluate warm diag ham word * diag lead * (evaluate warm diag ham word)⁻¹ *
        ham current) * evaluate warm diag ham (expandStep (alternating following rest) word) := by
  have adj : evaluate warm diag ham (adjointWord word) = (evaluate warm diag ham word)⁻¹ :=
    eval_adjoint warm diag ham hd hh word
  simp only [expandStep, alternating, List.flatMap_cons, expandFactor, evaluate_append,
    evaluate_diagonal, evaluate_hamiltonian, adj, mul_assoc]

/-- A closed compact step is physically equal to the full conjugation substitution. -/
theorem evaluate_fused_step (warm : G) (diag ham : ℝ → G)
    (hd : ∀ t, diag (-t) = (diag t)⁻¹) (hh : ∀ t, ham (-t) = (ham t)⁻¹)
    (hadd : ∀ s t, diag (s + t) = diag s * diag t)
    (initial : List (Gate ℝ)) (last lead : ℝ) (pairs : List (ℝ × ℝ)) :
    evaluate warm diag ham (expandStep (alternating lead pairs) (initial ++ [.diagonal last])) =
      evaluate warm diag ham (initial ++ fusedChunks initial lead pairs ++
        [.diagonal (last + trailingTime lead pairs)]) := by
  induction pairs generalizing lead with
  | nil =>
      simp [expandStep, alternating, expandFactor, fusedChunks, trailingTime, hadd,
        evaluate, Gate.evaluate]
  | cons pair rest ih =>
      rcases pair with ⟨current, following⟩
      have commute : diag last * diag lead = diag lead * diag last := by
        rw [← hadd, add_comm last lead, hadd]
      have cancel (x : G) : diag last * (diag lead * ((diag last)⁻¹ * x)) = diag lead * x := by
        rw [← mul_assoc, commute, mul_assoc, mul_inv_cancel_left]
      have adj : evaluate warm diag ham (adjointWord initial) =
          (evaluate warm diag ham initial)⁻¹ :=
        eval_adjoint warm diag ham hd hh initial
      rw [evaluate_step_cons warm diag ham hd hh, ih following]
      simp only [fusedChunks, trailingTime, evaluate_append, evaluate_diagonal, evaluate_hamiltonian,
        adj, mul_inv_rev, mul_assoc, cancel]

/-- An expansion step depends on the previous word through its evaluated unitary. -/
theorem evaluate_step_congr (warm : G) (diag ham : ℝ → G)
    (hd : ∀ t, diag (-t) = (diag t)⁻¹) (hh : ∀ t, ham (-t) = (ham t)⁻¹)
    (factors : List (Factor ℝ)) {left right : List (Gate ℝ)}
    (same : evaluate warm diag ham left = evaluate warm diag ham right) :
    evaluate warm diag ham (expandStep factors left) = evaluate warm diag ham (expandStep factors right) := by
  simp only [expandStep, evaluate_append, same]
  congr 1
  induction factors with
  | nil => rfl
  | cons factor rest ih =>
      simp only [List.flatMap_cons, evaluate_append, ih]
      cases factor with
      | diagonal time => rfl
      | current time =>
          have adjLeft : evaluate warm diag ham (adjointWord left) =
              (evaluate warm diag ham left)⁻¹ := eval_adjoint warm diag ham hd hh left
          have adjRight : evaluate warm diag ham (adjointWord right) =
              (evaluate warm diag ham right)⁻¹ := eval_adjoint warm diag ham hd hh right
          simp only [expandFactor, evaluate_append, adjLeft, adjRight, same]

/-- Fusing the diagonal evolutions preserves the full recursive product at every level. -/
theorem evaluate_fused_unfolding (warm : G) (diag ham : ℝ → G)
    (hd : ∀ t, diag (-t) = (diag t)⁻¹) (hh : ∀ t, ham (-t) = (ham t)⁻¹)
    (hadd : ∀ s t, diag (s + t) = diag s * diag t)
    (hzero : diag 0 = 1) (lead : ℝ) (pairs : List (ℝ × ℝ)) (k : ℕ) :
    evaluate warm diag ham (unfolded (alternating lead pairs) k) =
      evaluate warm diag ham (fusedWord lead pairs k) := by
  induction k with
  | zero => simp [unfolded, fusedWord, fusedExpansion, evaluate, Gate.evaluate, hzero]
  | succ k ih =>
      rw [unfolded, evaluate_step_congr warm diag ham hd hh _ ih]
      simpa only [fusedWord, fusedExpansion, List.append_assoc] using
        evaluate_fused_step warm diag ham hd hh hadd (fusedExpansion lead pairs k).1
          (fusedExpansion lead pairs k).2 lead pairs

/-- A positive number of alternating unfolding steps admits the printed simulation schedule. -/
theorem alternating_simulation_schedule (warm : G) (diag ham : ℝ → G)
    (hd : ∀ t, diag (-t) = (diag t)⁻¹) (hh : ∀ t, ham (-t) = (ham t)⁻¹)
    (hadd : ∀ s t, diag (s + t) = diag s * diag t)
    (hzero : diag 0 = 1) (lead : ℝ) (pairs : List (ℝ × ℝ)) (k : ℕ) :
    ∃ word : List (Gate ℝ),
      evaluate warm diag ham word = evaluate warm diag ham (unfolded (alternating lead pairs) (k + 1)) ∧
        simulations word = (2 * pairs.length + 1) ^ (k + 1) := by
  exact ⟨fusedWord lead pairs (k + 1),
    (evaluate_fused_unfolding warm diag ham hd hh hadd hzero lead pairs (k + 1)).symm,
    fused_simulations lead pairs (k + 1)⟩

end Semantics

end Qatlib.Papers.GroundDBrak24.MainResults.AlternatingQueries
