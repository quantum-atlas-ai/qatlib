/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Trajectory.Endpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit cosine-sum inequality at each stage of the prescribed SDP
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Separation


open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset
open scoped ComplexOrder

variable {n k : ℕ} [NeZero n]

/-- Real diagonal coefficient for a nonnegative displacement. -/
def coeff (A : Matrix (Fin n) (Fin n) ℂ) (j : ℕ) : ℝ := (genTrace A (j:ℤ)).re

/-- The real symmetric expansion of a Laurent function on the unit circle. -/
theorem cosine (f : ℕ → ℝ) (hf : f 0 = 1) (z : ℂ) (hz : ‖z‖ = 1) :
    (laurentEval (fun i : Fin n => f i.val) z).re =
      1 + ∑ j ∈ Ico 1 n, 2 * f j * (z^j).re := by
  let g (j : ℕ) : ℝ := if j = 0 then 1 else 2 * f j * (z^j).re
  have he : (laurentEval (fun i : Fin n => f i.val) z).re = ∑ i : Fin n, g i.val := by
    rw [laurentEval,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.val = 0
    · simp [hi,hf,g]
    have hv : z ^ (-(i.val:ℤ)) = star (z^i.val) := by
      rw [zpow_neg,zpow_natCast,← inv_pow,star_pow]
      exact congrArg (· ^ i.val) (Complex.inv_eq_conj hz)
    simp only [hi,ite_false,g,hv,zpow_natCast,Complex.re_ofReal_mul,Complex.add_re,
      Complex.star_def,Complex.conj_re]
    ring
  have hn := NeZero.pos n
  rw [he,Fin.sum_univ_eq_sum_range g,← sum_range_add_sum_Ico g (by omega : 1 ≤ n),
    sum_range_one,show g 0 = 1 by simp [g]]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  exact ite_eq_right (by have := mem_Ico.mp hj; omega : j ≠ 0)

variable {A : ℕ → Matrix (Fin n) (Fin n) ℂ}

/-- A nonnegative cosine sum is necessary at every sample point. -/
theorem test_positive (h : SolvesPaperSDP n k A) (t : ℕ) (ht : t ≤ k)
    (z : ℂ) (hz : ‖z‖ = 1) :
    0 ≤ 1 + ∑ j ∈ Ico 1 n, 2 * coeff (A t) j * (z^j).re := by
  have hf : coeff (A t) 0 = 1 := by
    rw [coeff,Nat.cast_zero,genTrace_zero,h.2.2.2.1 t (by simp [ht]),Complex.one_re]
  rw [← cosine _ hf z hz]
  exact laurentEval_real_genTrace_nonneg _ (h.1 t) hz

end Qatlib.Papers.OrderedSearch06.MainResults.Separation
