/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.ComponentError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A matching lower bound from a block of unresolved components
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- A positive constant from the normalization and the
width of the block of unresolved channels. -/
def tailConstant := (1 / (16*‖raw‖*2^6))^2

/-- The lower coefficient is independent of the requested
precision, the phase and every proposed word. -/
theorem tail_positive : 0 < tailConstant := by
  have h := zero_lt_one.trans_le raw_norm
  unfold tailConstant
  positivity

/-- Every channel from m inclusive to 2m exclusive makes a
uniform minimum contribution when the list is short. -/
theorem unresolved_cost (hm : 0 < m) (xs : List (Gate Space))
    (hw : ∀ G ∈ xs, Legal G) {c : ℂ} (hc : ‖c‖ = 1)
    (hl : (xs.length:ℝ) < (m:ℝ)^4/8) (hn : n ∈ Finset.Ico m (2*m)) :
    1/(16*‖raw‖*(2*m)^6) ≤ ‖residual xs c n‖ := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hn
  have hu : resolution n ≤ 2*(m:ℝ) := by
    unfold resolution
    exact_mod_cast (show n+1 ≤ 2*m from h₂)
  have hs : (m:ℝ) ≤ resolution n := by
    unfold resolution
    exact_mod_cast (show m ≤ n+1 by omega)
  have hp := zero_lt_one.trans_le raw_norm
  have hi := zero_lt_one.trans_le (resolution_ge n)
  refine le_trans ?_ (residual_ge xs hw hc (n := n) (hl.trans_le (by gcongr)))
  rw [tolerance_formula]
  gcongr

/-- Summing just one block of the unresolved tail gives the
matching inverse eleventh power lower bound on the squared
error of every sufficiently short legal word. -/
theorem lower_tail (hm : 0 < m) (xs : List (Gate Space))
    (hw : ∀ G ∈ xs, Legal G) {c : ℂ} (hc : ‖c‖ = 1)
    (hl : (xs.length:ℝ) < (m:ℝ)^4/8) :
    tailConstant/(m:ℝ)^11 ≤ ‖residual xs c‖^2 := by
  have hr := zero_lt_one.trans_le raw_norm
  let A : ℝ := 1/(16*‖raw‖*(2*m)^6)
  have hA : 0 ≤ A := by unfold A; positivity
  refine le_trans ?_ (partial_squares (residual xs c) (Finset.Ico m (2*m)))
  calc
    _ = ∑ _n ∈ Finset.Ico m (2*m), A^2 := by
      rw [Finset.sum_const,Nat.card_Ico,show 2*m-m = m by omega,nsmul_eq_mul]
      unfold tailConstant A
      exact (by field_simp)
    _ ≤ _ := Finset.sum_le_sum (fun _ hn => pow_le_pow_left₀ hA
      (unresolved_cost hm xs hw hc hl hn) 2)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
