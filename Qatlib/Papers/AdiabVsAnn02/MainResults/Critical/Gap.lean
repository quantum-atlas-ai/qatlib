/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An inverse-polynomial gap for the unmodified bush Hamiltonian

The theorem is uniform over the entire closed physical interpolation
in the two-root symmetric ordinary-spin sector. It does not identify
the leading coefficient of the numerical expansion in Eq. (47).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- Replacing the root multiplier by one recovers the physical pointwise gap. -/
theorem gap_eq (n : ℕ) (s : ℝ) : bushLamGapAt n 1 s = bushGapAt n s := by
  unfold bushLamGapAt bushGapAt
  congr 1
  exact bushHLam_one n s

/-- The minimum over interpolation times is that of the original problem. -/
theorem minimum_eq (n : ℕ) : bushLamGap n 1 = bushGap n := by
  simp only [bushLamGap,funext (gap_eq n),bushGap]

/-- The original physical gap is bounded below by one fixed inverse
power at every point on the path for all sufficiently large sizes. -/
theorem uniform_gap : ∃ p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1,
    1/N n^p ≤ bushGapAt n s := by
  obtain ⟨p,hp⟩ := lower_of_rows all_rows
  refine ⟨p,hp.mono fun n hn s hs => ?_⟩
  rw [← gap_eq,div_le_iff₀ (pow_pos (size_pos n) _),mul_comm]
  exact hn s hs

/-- The true path minimum, with the minimizing parameter allowed to vary
with the number of spins, is inverse-polynomially bounded from below. -/
theorem polynomial_gap : ∃ p : ℕ, ∀ᶠ n : ℕ in atTop, 1/N n^p ≤ bushGap n := by
  obtain ⟨p,hp⟩ := uniform_gap
  refine ⟨p,hp.mono fun n hn => ?_⟩
  obtain ⟨s,hs,he⟩ := bush_attains n 1
  exact (hn s hs).trans_eq ((gap_eq n s).symm.trans (he.trans (minimum_eq n)))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
