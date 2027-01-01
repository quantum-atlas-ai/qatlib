/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Window

@[expose] public section

/-!
# Reality on the unit circle forces conjugate symmetry
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Laurent

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

variable {n : ℕ}

/-- Reflecting and conjugating coefficients conjugates the value on the circle. -/
theorem reflect (q : ℤ → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    paperLaurent n (fun i => star (q (-i))) z = star (paperLaurent n q z) := by
  have hv : star z = z⁻¹ := (Complex.inv_eq_conj hz).symm
  unfold paperLaurent
  rw [star_sum]
  refine Finset.sum_bij' (fun i _ => -i) (fun i _ => -i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · exact fun i _ => neg_neg i
  · exact fun i _ => neg_neg i
  · intro i _
    rw [star_mul,star_zpow₀,hv,inv_zpow',neg_neg,mul_comm]

/-- No conjugate symmetry hypothesis is needed in the finite Gram problem. -/
theorem conjugacy {q : ℤ → ℂ}
    (hq : ∀ z : ℂ, ‖z‖ = 1 → (paperLaurent n q z).im = 0)
    (j : ℤ) (hj : j.natAbs < n) : q (-j) = star (q j) := by
  have h := identify (n := n) (fun k => star (q (-k))) q
    (fun z hz => (reflect q z hz).trans (Complex.conj_eq_iff_im.mpr (hq z hz))) j hj
  simpa only [star_star] using congrArg star h

/-- Restrict an arbitrary two-sided array to its nonnegative indices. -/
def pack (n : ℕ) (q : ℤ → ℂ) (i : Fin n) : ℂ := q (i.val : ℤ)

/-- All coefficients in the specified range can be recovered from the
nonnegative half of an array whose Laurent values are real on the circle. -/
theorem recover {q : ℤ → ℂ}
    (hq : ∀ z : ℂ, ‖z‖ = 1 → (paperLaurent n q z).im = 0)
    (j : ℤ) (hj : j.natAbs < n) :
    complexLaurentCoefficient (pack n q) j = q j := by
  unfold complexLaurentCoefficient
  rw [dite_eq_left hj]
  by_cases h : j < 0
  · rw [ite_eq_left h,pack,show (j.natAbs : ℤ) = -j by omega,
        conjugacy hq j hj,star_star]
  · rw [ite_eq_right h,pack,show (j.natAbs : ℤ) = j by omega]

/-- The recovered Laurent expression agrees at every argument, including
points away from the unit circle. -/
theorem pack_eval {q : ℤ → ℂ}
    (hq : ∀ z : ℂ, ‖z‖ = 1 → (paperLaurent n q z).im = 0) (z : ℂ) :
    complexLaurentEval (pack n q) z = paperLaurent n q z := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [recover hq i (by simp only [Finset.mem_Icc] at hi; omega)]

/-- Nonnegativity for the original two-sided array gives the input
required by the finite spectral factorization theorem. -/
theorem pack_nonnegative {q : ℤ → ℂ} (hq : PaperNonnegative n q) :
    complexLaurentNonnegative (pack n q) := by
  constructor
  · by_cases hn : 0 < n
    · rw [recover hq.1 _ (by simpa using hn)]
      have h := conjugacy hq.1 0 (by simpa using hn)
      rw [neg_zero] at h
      exact Complex.conj_eq_iff_im.mp h.symm
    · simp [complexLaurentCoefficient,hn]
  · intro z hz
    rw [pack_eval hq.1]
    exact hq.2 z hz

end Qatlib.Papers.OrderedSearch06.MainResults.Laurent
