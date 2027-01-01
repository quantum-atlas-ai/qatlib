/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Mean
public import Qatlib.Papers.OrderedSearch06.MainResults.Laurent.Gram
public import Qatlib.Papers.OrderedSearch06.SdpForm.SourceEndpoints

@[expose] public section

/-!
# Equations (20)–(23) with the integral and the pointwise reciprocal symmetry
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Laurent

open Qatlib.Papers.OrderedSearch06.LaurentDefs
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

variable {n : ℕ}

open Qatlib.Papers.OrderedSearch06.SdpForm

variable {k : ℕ}

/-- The constraints on the actual Laurent functions in Theorem 1.
Only values in the displayed coefficient window enter these expressions. -/
structure Printed (n k : ℕ) (q : ℕ → ℤ → ℂ) : Prop where
  positive : ∀ t ≤ k, PaperNonnegative n (q t)
  symmetric : ∀ t ≤ k, ∀ z : ℂ, z ≠ 0 → paperLaurent n (q t) z = paperLaurent n (q t) z⁻¹
  first : ∀ z : ℂ, paperLaurent n (q 0) z = paperLaurent n (paperHermite n) z
  matching : ∀ t ∈ Finset.Icc 1 k, ∀ z : ℂ, z ^ n = (-1 : ℂ) ^ t →
    paperLaurent n (q t) z = paperLaurent n (q (t-1)) z
  last : ∀ z : ℂ, paperLaurent n (q k) z = 1
  normalized : ∀ t ≤ k, angularMean n (q t) = 1

/-- The coefficient array of the constant unit Laurent polynomial,
including all the zero modes in the printed window. -/
def unitCoeffs (j : ℤ) : ℂ := if j = 0 then 1 else 0

/-- A one-point window also represents the constant polynomial. -/
theorem unit_eval (hn : 0 < n) (z : ℂ) : paperLaurent n unitCoeffs z = 1 := by
  have hm : (0 : ℤ) ∈ Finset.Icc (-(n:ℤ)+1) ((n:ℤ)-1) :=
    Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  simp [paperLaurent,unitCoeffs,ite_mul,hm]

/-- Reflection-invariant coefficients give pointwise reciprocal symmetry. -/
theorem invert {v : ℤ → ℂ} (h : PaperSymmetric v) (z : ℂ) :
    paperLaurent n v z = paperLaurent n v z⁻¹ := by
  unfold paperLaurent
  rw [sum_laurent_window, sum_laurent_window]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val = 0
  · simp [hi]
  · simp only [hi,ite_false,inv_zpow',neg_neg,h (i.val : ℤ),add_comm]

/-- The constant coefficient of every admissible stage is one. -/
theorem Printed.zero {q : ℕ → ℤ → ℂ} (h : Printed n k q) (hn : 0 < n)
    {t : ℕ} (ht : t ≤ k) : q t 0 = 1 :=
  (angular_mean hn (q t)).symm.trans (h.normalized t ht)

/-- A reciprocal and real-valued sequence has real symmetric entries
on the whole window, independent of values outside that window. -/
theorem Printed.entry {q : ℕ → ℤ → ℂ} (h : Printed n k q) {t : ℕ} (ht : t ≤ k)
    (j : ℤ) (hj : j.natAbs < n) : q t (-j) = q t j ∧ ((q t j).re : ℂ) = q t j := by
  have he := even_coeff (q := q t) (n := n) (fun z hz => h.symmetric t ht z
    (by intro e; simp [e] at hz)) j hj
  have hs := (conjugacy (h.positive t ht).1 j hj).symm.trans he
  exact ⟨he,Complex.conj_eq_iff_re.mp hs⟩

end Qatlib.Papers.OrderedSearch06.MainResults.Laurent
