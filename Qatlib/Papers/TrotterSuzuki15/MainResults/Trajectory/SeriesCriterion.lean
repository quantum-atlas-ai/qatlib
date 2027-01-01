/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Construction
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Defect
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The source series criterion for the original recursive product
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- The directly measured defect contributes N t times the series,
which is bounded by the more conservative source prefactor 2 N² t. -/
theorem series_cost (q N r : ℕ) {t : ℝ} (ht : 0 ≤ t) {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) :
    N * series q N (t/r) b * t ≤ budget q N r t b := by
  rw [budget_eq,mul_assoc]
  have hs : 0 ≤ series q N (t/r) b :=
    tsum_nonneg fun i => rate_nn N (by positivity) hb _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases N.eq_zero_or_pos with rfl|h
  · simp
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast h
  nlinarith

/-- Eq. (4) bounds the actual physical state error of the segmented
recursive product for any positive segment count. The upper bound
uses precisely the source's two branches and trajectory maxima. -/
theorem state_error (hs : List (Matrix I I ℂ)) (v : Space I) (k : ℕ)
    {r : ℕ} {t : ℝ} (hskew : ∀ X ∈ hs, Xᴴ = -X) (ht : 0 ≤ t) (hr : 0 < r) :
    ‖onState v (NormedSpace.exp (t • hs.sum) - (recursiveSuzukiWord hs k t r).prod)‖ ≤
      budget (2*(k+1)) (2*hs.length*5^k) r t (beta hs v t) := by
  rcases hs.length.eq_zero_or_pos with hl|hl
  · have hw := (recursive_suzuki_actual_simulation_and_cost I hs k r t hskew hr).2.1
    have he := List.length_eq_zero_iff.mp (show (recursiveSuzukiWord hs k t r).length = 0 by
      rw [hw,hl]; simp)
    rw [he,List.length_eq_zero_iff.mp hl]
    simp [budget]
  have hw : (recursiveSuzukiWord hs k t r).prod =
      suzukiExponentialWord (recursiveSuzukiGenerators hs k) (t / r) ^ r :=
    pf_segment_word_prod _ t r
  rw [hw,map_sub,norm_sub_rev]
  refine le_trans ?_ (series_cost _ _ r ht (beta_nn hs v t))
  exact segmented _ hs.sum v (recursiveSuzukiGenerators_antiHermitian hs k hskew) hr ht
    fun _ hs' _ hu => recursive_defect hs v k hl hskew hs' hu

/-- Eqs. (2)–(4) of arXiv:1512.03416v1 for skew-Hermitian matrices.
The same r and order 2p = 2(k+1) give state accuracy, unitarity,
individual real-time generator pulses and the exact length r Nₚ.
Absolute convergence of the criterion follows from budget_summable. -/
theorem series_criterion (hs : List (Matrix I I ℂ)) (v : Space I) (k : ℕ)
    {r : ℕ} {t ε : ℝ} (hskew : ∀ X ∈ hs, Xᴴ = -X) (ht : 0 ≤ t) (hr : 0 < r)
    (h : budget (2*(k+1)) (2*hs.length*5^k) r t (beta hs v t) ≤ ε) :
    Simulates hs v k r t ε := by
  obtain ⟨hu,hl,_⟩ := recursive_suzuki_actual_simulation_and_cost I hs k r t hskew hr
  exact ⟨hu,hl,pulses hs k t r hskew,(state_error hs v k hskew ht hr).trans h⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
