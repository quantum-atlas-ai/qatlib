/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.GridBound.Output
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Page 9 sampling guarantee without an optimum-angle oracle
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.GridBound

open Real (log exp sqrt)

open Qatlib.Papers.QAOAOrig14.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open FinDist Physical

variable {n D d r : ℕ} {A : E3Instance n}

/-- Probability that the returned observed assignment reaches (45).
The number d used to construct the grid may be less than the announced D. -/
def chance (A : E3Instance n) (D d r : ℕ) : ℝ :=
  (records A d r).expect (fun ω =>
    if target D A.numEquations ≤ (A.satisfiedCount (output A ω) : ℝ) then 1 else 0)

/-- The full search needs no advance knowledge of the good row. -/
theorem row_le_chance (hr : 0 < r) (i : Fin (order d + 1)) {y : ℝ}
    (hy : target D A.numEquations ≤ y) :
    (Sampling.law (clauses A) (point i).1 (point i).2).probEvent
      (fun v : Fin r → Basis n => ∃ j, y ≤ (clauses A).cost (v j)) ≤ chance A D d r := by
  rw [← row, chance]
  unfold expect
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ ((records A d r).nonneg ω)
  dsimp only
  by_cases h : ∃ j, y ≤ (clauses A).cost (ω i j)
  · rw [ite_eq_left h]
    obtain ⟨j,hj⟩ := h
    rw [cost] at hj
    rw [ite_eq_left (hy.trans (hj.trans (Nat.cast_le.mpr ((selected A hr ω).2 i j))))]
  · rw [ite_eq_right h]
    split <;> simp

/-- Number of trials per setting, rounded up. -/
def shots (m : ℕ) : ℕ := ⌈(m:ℝ) * log m⌉₊

/-- With the surplus of two equations, the paper's m log m trials
suffice for failure probability at most 1/m. -/
theorem shots_bound {m : ℕ} (hm : 2 ≤ m) :
    0 < shots m ∧ log m * ((m:ℝ) + 2) / 2 ≤ shots m := by
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h : 0 < log m := Real.log_pos (by linarith)
  have ht := Nat.le_ceil ((m:ℝ) * log m)
  constructor
  · exact Nat.ceil_pos.mpr (mul_pos (by linarith) h)
  · refine le_trans ?_ ht
    nlinarith only [mul_le_mul_of_nonneg_left hm' h.le]

/-- The advertised probability for a scan of all candidate circuits, each
run for the advertised number of trials. The threshold concerns min(D,m). -/
theorem success (hb : A.BoundedOccurrence D) (hd : 0 < d) (hx : 10^9 ≤ log d)
    (he : d = min D A.numEquations) (hm : 2 ≤ A.numEquations) :
    1 - 1/(A.numEquations:ℝ) ≤ chance A D d (shots A.numEquations) := by
  obtain ⟨i,hi⟩ := good_row hb hd hx he
  obtain ⟨hr,hreps⟩ := shots_bound hm
  refine le_trans ?_ (row_le_chance hr i hi)
  have hp : 0 < (A.numEquations:ℝ) := by exact_mod_cast (show 0 < A.numEquations by omega)
  refine Sampling.success (clauses A) (point i).1 (point i).2 (by norm_num) hp ?_
  rw [count]
  exact hreps

end Qatlib.Papers.QAOABddOcc14.MainResults.GridBound
