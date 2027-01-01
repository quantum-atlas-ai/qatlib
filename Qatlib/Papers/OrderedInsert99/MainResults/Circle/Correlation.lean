/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.OrderedOracle.TiSdpBridge.LaurentGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer autocorrelations as nonnegative Laurent polynomials
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Circle

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}



/-- Sum of products at displacement j in the first m positions.
All arithmetic used to generate the certificate is over the integers. -/
def accum (v : ℕ → ℤ) (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | m+1 => accum v j m + v m * v (m+j)

/-- Integer autocorrelation of the first n entries at offset j. -/
def corr (n : ℕ) (v : ℕ → ℤ) (j : ℕ) := accum v j (n-j)

theorem sum_accum (v : ℕ → ℤ) (j m : ℕ) :
    accum v j m = ∑ i ∈ range m, v i * v (i+j) := by
  induction m with
  | zero => simp [accum]
  | succ m ih => rw [accum,ih,sum_range_succ]

/-- The generalized trace agrees with the integer calculation at every
nonnegative displacement, including the constant term. -/
theorem trace_corr (n : ℕ) (v : ℕ → ℤ) (j : ℕ) :
    genTrace (gramOuter (fun i : Fin n => (v i.val:ℂ))) (j : ℤ) =
      (corr n v j : ℂ) := by
  unfold genTrace corr
  rw [← sum_product',sum_accum,Int.cast_sum,← sum_filter]
  refine sum_bij (fun e _ => e.1.val) ?_ ?_ ?_ ?_
  · intro e he
    have h := (mem_filter.mp he).2
    exact mem_range.mpr (by omega)
  · intro e he f hf h
    have h₁ := (mem_filter.mp he).2
    have h₂ := (mem_filter.mp hf).2
    exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
  · intro i hi
    have h := mem_range.mp hi
    refine ⟨(⟨i,by omega⟩,⟨i+j,by omega⟩),?_,rfl⟩
    simp
  · intro e he
    have h := (mem_filter.mp he).2
    have hr : e.2.val = e.1.val+j := by omega
    simp [gramOuter,hr]

/-- Positive semidefiniteness of the rank-one Gram matrix proves
nonnegativity simultaneously on the full unit circle. -/
theorem corr_nonneg (n : ℕ) (v : ℕ → ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ (laurentEval (fun i : Fin n => (corr n v i.val:ℝ)) z).re := by
  have h := laurentEval_real_genTrace_nonneg _
    (gramOuter_posSemidef (fun i : Fin n => (v i.val:ℂ))) hz
  simpa only [trace_corr,Complex.intCast_re] using h

end Qatlib.Papers.OrderedInsert99.MainResults.Circle
