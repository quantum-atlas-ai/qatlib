/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Search
public import Qatlib.Concepts.Search.Amplitude.SearchStopping.GroverSuccess.Section2HalfIterationsSubgoal
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.SearchCircuit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed lookup budgets at success one half
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Table

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}


open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SparseEvo.RowOracle
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.SearchStopping.GroverSuccess

/-- Explicit comparison including both integer floors in Theorem 8.
The input r is a fixed query limit satisfying the corrected lower bound. -/
theorem comparison {r : ℕ} (ht : 0 < t)
    (hl : ⌊Real.sin (pi/8)*sqrt (N/t:ℕ)⌋ ≤ (r:ℤ)) :
    pi/4 * sqrt ((N:ℝ)/t) + 2 < 2.06*(r:ℝ)+5 := by
  have hx : Real.sin (pi/8) * sqrt (N/t:ℕ) < (r:ℝ)+1 := by
    have he := Int.lt_floor_add_one (Real.sin (pi/8)*sqrt (N/t:ℕ))
    exact he.trans_le (by exact_mod_cast add_le_add_left hl (1:ℤ))
  have hc : (0.382:ℝ) < Real.sin (pi/8) := by
    have hu : (pi/8)^3 ≤ (0.393:ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d6]) 3
    linarith [Real.pi_gt_d6,Real.sin_ge_sub_cube (by positivity : 0 ≤ pi/8)]
  have he : (N:ℝ)/t ≤ ((N/t:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ (by positivity)]
    have hr := Nat.mod_lt N ht
    have hn := Nat.mod_add_div N t
    have h : N ≤ (N/t+1)*t := by rw [add_mul,one_mul,mul_comm (N/t)]; omega
    exact_mod_cast h
  have hz : 0 ≤ sqrt (N/t:ℕ) := by positivity
  have hp : sqrt ((N:ℝ)/t) ≤ sqrt (N/t:ℕ)+1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ (N/t:ℕ) by positivity)]⟩
  have ha := mul_le_mul_of_nonneg_left hp (show 0 ≤ pi/4 by positivity)
  have hb := mul_le_mul_of_nonneg_right (Real.pi_lt_d6.le) hz
  have hd := mul_le_mul_of_nonneg_right hc.le hz
  linarith [Real.pi_lt_d6]

private theorem time {θ : ℝ} (hθ : 0 < θ) (hu : θ < pi/2)
    (hd : (Real.sin θ)^2 = (t:ℝ)/N) (ht : 0 < t) (hn : 0 < N) :
    pi/(8*θ) ≤ pi/8 * sqrt ((N:ℝ)/t) := by
  have hp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have he : sqrt ((N:ℝ)/t) = 1/Real.sin θ := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity),← pow_two,div_pow,one_pow]
    rw [hd]
    field_simp
  rw [he]
  exact (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity : 0 < 8*Real.sin θ)
    (by linarith [Real.sin_le hθ.le] : 8*Real.sin θ ≤ 8*θ)).trans_eq (by field_simp)

/-- The length depends only on the dimensions, before the table is given.
For every such table the measured two-read word attains the target, and
for every admissible fixed-query lower bound the cost comparison holds. -/
theorem half (ht : 0 < t) (hn : t < N) :
    ∃ j : ℕ, (∀ r : ℕ, ⌊Real.sin (pi/8)*sqrt (N/t:ℕ)⌋ ≤ (r:ℤ) →
      2*(j:ℝ) < 2.06*r+5) ∧
      ∀ (b : ℕ) (v : BitVec b) (T : Fin N → BitVec b), (hits T v).card = t →
        QueryCount (search (Fin N) v j) = 2*j ∧
        1/2 ≤ MeasureProb (Run (fetch T) (search (Fin N) v j) (clean b (Uniform (Fin N))))
          (hits T v ×ˢ Finset.univ) := by
  let S := Finset.univ.map (Fin.castLEEmb hn.le)
  have hs : S.card = t := by simp [S]
  obtain ⟨θ,hθ,hu,hd,_⟩ := search_principal_angle S (by omega) (by simpa [hs] using hn)
  rw [hs,Fintype.card_fin] at hd
  obtain ⟨j,hj,hp⟩ := half_budget_angle θ hθ hu
  refine ⟨j,?_,?_⟩
  · intro r hr
    linarith only [comparison (N := N) ht hr,time hθ hu hd ht (ht.trans hn),hj]
  intro b v T he
  have h : 0 < Fintype.card (Fin N) := by rw [Fintype.card_fin];omega
  refine ⟨(search_counts h v j).2.1,?_⟩
  rw [search_success h T v θ (by rw [he,Fintype.card_fin];exact hd)
    (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])).ne'
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hu⟩).ne']
  exact hp

end Qatlib.Papers.QSearchBoyer96.MainResults.Table
