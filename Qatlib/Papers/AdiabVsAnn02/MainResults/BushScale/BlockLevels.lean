/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.BlockForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reading the lowest two ordered levels from strict pivot signs
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

variable {n : ℕ}

open Matrix Finset Coherent Tunneling BushGap

namespace BlockTest

open Inertia
variable {C : BlockTest n} {u : Site n → ℝ}

/-- A singleton in transformed coordinates gives the corresponding pivot. -/
theorem singleton (C : BlockTest n) (r : Site n) :
    C.diagSum (Pi.single r 1) = C.pivot r := by
  rw [diagSum,sum_eq_single r]
  · simp
  · intro j _ hj
    simp [hj]
  simp

/-- A pair of strictly negative pivots gives a negative direction
in the kernel of any linear constraint. -/
theorem two_negative {r s : Site n} (hrs : r ≠ s) (hr : C.pivot r < 0) (hs : C.pivot s < 0)
    (v : Site n → ℝ) :
    ∃ x, v ⬝ᵥ x = 0 ∧ C.diagSum (C.move x) < 0 := by
  obtain ⟨x,hx⟩ := C.bijective.2 (Pi.single r 1)
  obtain ⟨y,hy⟩ := C.bijective.2 (Pi.single s 1)
  by_cases hv : v ⬝ᵥ x = 0
  · exact ⟨x,hv,by rwa [hx,singleton]⟩
  let z := (v ⬝ᵥ x) • y - (v ⬝ᵥ y) • x
  refine ⟨z,?_,?_⟩
  · simp only [z,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    ring
  simp only [z,map_sub,map_smul,hx,hy,diagSum,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_neg'
  · intro i _
    by_cases hi : i = r
    · exact mul_nonpos_of_nonpos_of_nonneg (hi.symm ▸ hr.le) (sq_nonneg _)
    by_cases hj : i = s
    · exact mul_nonpos_of_nonpos_of_nonneg (hj.symm ▸ hs.le) (sq_nonneg _)
    simp [hi,hj]
  refine ⟨s,mem_univ _,mul_neg_of_neg_of_pos hs (sq_pos_of_ne_zero ?_)⟩
  simpa [hrs.symm] using hv

/-- With no negative pivot the bottom of the spectrum is at least the test value. -/
theorem low (hb : 0 < C.b) (h : C.Accepted) (ha : ∀ i, C.negative (index (n := n) i) = false)
    (hu : Ground (bushHLam n 1 C.time) u) : C.level ≤ mean u (bushHLam n 1 C.time) := by
  have he := nonnegative hb h (v := u)
    (sum_nonneg fun i _ => mul_nonneg (pos h i (ha i)).le (sq_nonneg _))
  simpa only [excess,Inertia.mass,hu.1,mul_one,sub_nonneg] using he

/-- One negative pivot gives a strict upper bound on the ground energy. -/
theorem high (hb : 0 < C.b) (h : C.Accepted) {r : Site n} (hr : C.negative (index r) = true)
    (hu : Ground (bushHLam n 1 C.time) u) : mean u (bushHLam n 1 C.time) < C.level := by
  obtain ⟨x,hx⟩ := C.bijective.2 (Pi.single r 1)
  exact first_lt hu ⟨x,negative_excess hb h (by rw [hx,singleton];exact neg h r hr)⟩

/-- If only one pivot is allowed to be negative, the second energy
is at least the test value. -/
theorem next_low (hb : 0 < C.b) (h : C.Accepted) {r : Site n}
    (hr : ∀ i, i ≠ r → C.negative (index i) = false)
    (hu : Ground (bushHLam n 1 C.time) u) :
    C.level ≤ mean u (bushHLam n 1 C.time)+bushLamGapAt n 1 C.time := by
  obtain ⟨v,hv⟩ := C.normal r
  refine QuantumSpike.second_level (bushHLam_isHermitian n 1 C.time) (size n)
    v C.level (fun z hz => sub_nonneg.mp (nonnegative hb h (v := z) ?_)) hu
  apply sum_nonneg
  intro i _
  by_cases hi : i = r
  · rw [hi,← hv,hz]
    simp
  exact mul_nonneg (pos h i (hr i hi)).le (sq_nonneg _)

/-- Two strictly negative pivots bound the second energy from above. -/
theorem next_high (hb : 0 < C.b) (h : C.Accepted) {r s : Site n} (hrs : r ≠ s)
    (hr : C.negative (index r) = true) (hs : C.negative (index s) = true)
    (hu : Ground (bushHLam n 1 C.time) u) :
    mean u (bushHLam n 1 C.time)+bushLamGapAt n 1 C.time < C.level := by
  refine second_lt (bushHLam_isHermitian n 1 C.time) (size n) hu ?_
  intro v
  obtain ⟨x,ho,hx⟩ := two_negative hrs (neg h r hr) (neg h s hs) v
  exact ⟨x,ho,negative_excess hb h hx⟩

end BlockTest

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
