/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Window.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixing the prescribed endpoints in a spectral factorization
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Window

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset Polynomial

variable {n k j : ℕ}



theorem last_eval (n : ℕ) [NeZero n] (z : ℂ) (hz : ‖z‖ = 1) :
    laurentEvalWindow n (fun r => if r = 0 then 1 else 0) z =
      ((‖eval z (X^(n-1):Polynomial ℂ)‖^2:ℝ):ℂ) := by
  rw [show (fun r : ℤ => if r = 0 then (1:ℂ) else 0) = pack (Circle.last n)
      from funext (fun r => (final n r).symm), evaluate, Circle.terminal_value]
  simp [hz]

/-- Specify the factor at each endpoint directly. This avoids any phase
or root-selection ambiguity in the intermediate spectral factors. -/
theorem choose_factor [NeZero n] (hk : 0 < k) (Q : ℕ → ℤ → ℂ)
    (hs : ∀ t, t ≤ k → ∀ r : ℤ, r < -(n:ℤ)+1 ∨ (n:ℤ)-1 < r → Q t r = 0)
    (hh : ∀ t, t ≤ k → ∀ r : ℤ, Q t (-r) = star (Q t r))
    (hp : ∀ t, t ≤ k → ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ (laurentEvalWindow n (Q t) z).re)
    (h₀ : ∀ r : ℤ, Q 0 r = Q0Coeff n r)
    (hl : ∀ r : ℤ, Q k r = if r = 0 then 1 else 0) (t : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n-1 ∧
      (t = 0 → P = P0poly n) ∧ (t = k → P = X^(n-1)) ∧
      (t ≤ k → ∀ z : ℂ, ‖z‖ = 1 → laurentEvalWindow n (Q t) z = ((‖P.eval z‖^2:ℝ):ℂ)) := by
  by_cases ht : t = 0
  · subst t
    refine ⟨P0poly n, ?_, fun _ => rfl, fun h => by omega, ?_⟩
    · rw [← Polynomials.dirichlet]
      exact Polynomials.degree_bound _
    · rw [funext h₀]
      exact fun _ => first_eval n
  by_cases he : t = k
  · subst t
    refine ⟨X^(n-1), by simp, fun h => by omega, fun _ => rfl, ?_⟩
    rw [show Q k = fun r => if r = 0 then 1 else 0 from funext hl]
    exact fun _ => last_eval n
  by_cases hu : t ≤ k
  · obtain ⟨P, hd, ha⟩ := window_factor (Q t) (hs t hu) (hh t hu) (hp t hu)
    exact ⟨P, hd, fun h => (ht h).elim, fun h => (he h).elim, fun _ => ha⟩
  · exact ⟨0, by simp, fun h => (ht h).elim, fun h => (he h).elim, fun h => (hu h).elim⟩

end Qatlib.Papers.OrderedInsert99.MainResults.Window
