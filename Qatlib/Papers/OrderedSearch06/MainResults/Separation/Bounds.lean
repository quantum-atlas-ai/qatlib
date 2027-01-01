/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Separation.Positivity
public import Qatlib.Papers.OrderedSearch06.MainResults.Trajectory.Matching
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A finite uniform bound on the diagonal coefficients of trace-one inputs
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation


open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k : ℕ}

/-- On a normalized factor every entry of the associated Gram matrix has norm at most one. -/
theorem entry_bound {p : Fin n → ℂ} (hp : ∑ i, Complex.normSq (p i) = 1) (i j : Fin n) :
    ‖gramOuter p i j‖ ≤ 1 := by
  have hv (r : Fin n) : ‖p r‖ ≤ 1 := by
    have h := single_le_sum (f := fun l => Complex.normSq (p l))
      (fun l _ => Complex.normSq_nonneg _) (mem_univ r)
    rw [hp,Complex.normSq_eq_norm_sq] at h
    nlinarith
  rw [gramOuter,Matrix.of_apply,norm_mul,norm_star]
  exact (mul_le_mul (hv i) (hv j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- A coarse bound suffices for controlling all residual terms in the
integer witness, even when the feasibility problem is ill-conditioned. -/
theorem coeff_bound [NeZero n] {A : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (h : SolvesPaperSDP n k A) (t : ℕ) (ht : t ≤ k) (j : ℕ) :
    |coeff (A t) j| ≤ (n:ℝ)^2 := by
  obtain ⟨p,_,_,hc⟩ := Trajectory.factors h
  have hp := Trajectory.normalized_factor (hc t ht) (h.2.2.2.1 t (by simp [ht]))
  rw [coeff,← hc t ht]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold genTrace
  rw [← sum_product']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)), (1 : ℝ) := by
      refine sum_le_sum fun e _ => ?_
      split
      · exact entry_bound hp _ _
      · simp
    _ = _ := by simp [sq]

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
