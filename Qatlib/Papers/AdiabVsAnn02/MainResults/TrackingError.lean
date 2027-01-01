/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two all-time tracking criteria

The physical lower bound only needs accurate measurement statistics
at every point on the linear path. Approximation in Euclidean norm
up to a freely chosen phase implies that weaker condition. Neither
condition follows from success at the final endpoint alone.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking

open Finset Tunneling
variable {n : ℕ} {T : ℝ} {ψ : ℝ → Fin (n+1) → ℂ}

/-- At each parameter, the weight measurement is within the specified
ℓ¹ distance of that of a normalized instantaneous ground state. -/
def TracksProbabilities (ψ : ℝ → Fin (n+1) → ℂ) (ε : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ x, Ground (symH 3 n s) x ∧
    ∑ i, |‖ψ s i‖^2-(x i)^2| ≤ ε

/-- At each parameter, the Euclidean distance to a normalized
ground state up to an arbitrary global phase is at most ε.
The distance is expressed by a sum of squares. -/
def TracksState (ψ : ℝ → Fin (n+1) → ℂ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ x, Ground (symH 3 n s) x ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∑ i, ‖ψ s i-c*(x i:ℂ)‖^2 ≤ ε^2

private theorem single_error (z c : ℂ) (r : ℝ) (hc : ‖c‖ = 1) :
    |‖z‖^2-r^2| ≤ 2000*‖z-c*(r:ℂ)‖^2 + (‖z‖^2+r^2)/4000 := by
  have hh : ‖c*(r:ℂ)‖ = |r| := by rw [norm_mul,hc,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hx := abs_norm_sub_norm_le z (c*(r:ℂ))
  rw [hh] at hx
  calc
    _ = abs (‖z‖-|r|)*(‖z‖+|r|) := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ ‖z‖+|r|),← abs_mul,
        show (‖z‖-|r|)*(‖z‖+|r|) = ‖z‖^2-|r|^2 by ring,sq_abs]
    _ ≤ ‖z-c*(r:ℂ)‖*(‖z‖+|r|) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ ≤ _ := by
      linarith only [sq_nonneg (4000*‖z-c*(r:ℂ)‖-‖z‖-|r|),
        sq_nonneg (‖z‖-|r|),sq_abs r]

/-- A global phase can be chosen independently at every parameter.
Norm error 1/2000 suffices for probability ℓ¹ error 1/1000. -/
theorem state_implies_probabilities (he : Evolution T ψ) (ht : TracksState ψ (1/2000)) :
    TracksProbabilities ψ (1/1000) := by
  intro s hs
  obtain ⟨x,hx,c,hc,hd⟩ := ht.2 s hs
  refine ⟨x,hx,?_⟩
  apply (sum_le_sum (fun i _ => single_error (ψ s i) c (x i) hc)).trans
  rw [sum_add_distrib,← mul_sum,← sum_div,sum_add_distrib,(he.2 s hs).1,hx.1]
  linarith only [hd]

/-- Scaled expected problem cost in a physical complex state. -/
def observed (z : Fin (n+1) → ℂ) := ∑ i, ‖z i‖^2 * problemLayer n i.val

/-- Tracking the probability distribution controls this bounded
observable uniformly in the number of bits. -/
theorem observable_error (hn : 1000000 ≤ n) {z : Fin (n+1) → ℂ}
    {v : Fin (n+1) → ℝ} {ε : ℝ} (h : ∑ i, |‖z i‖^2-(v i)^2| ≤ ε) :
    |observed z - problem v| ≤ 18*ε := by
  rw [observed,problem_mean,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 18))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hp := problem_bounds hn (Nat.le_of_lt_succ i.isLt)
  rw [← sub_mul,abs_mul,abs_of_nonneg hp.1,mul_comm]
  exact mul_le_mul_of_nonneg_right hp.2 (abs_nonneg _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking
