/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalTurn

@[expose] public section

/-!
# Factor a bounded polynomial into rotations and controlled shifts

The output records each rotation. The recursion uses one shift per
degree, including the degree bounds where an endpoint coefficient vanishes.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Polynomial
open scoped ComplexConjugate

/-- Pair of amplitude polynomials produced by an initial rotation and a
sequence of controlled shifts, each followed by another rotation. -/
inductive Sequence : ℕ → ℂ[X] → ℂ[X] → Type
  | base (r : Turn) : Sequence 0 (C (left r)) (C (right r))
  | next {n : ℕ} {p q : ℂ[X]} (r : Turn) (s : Sequence n p q) :
      Sequence (n+1) (C (left r) * p - C (conj (right r)) * (X * q))
        (C (right r) * p + C (conj (left r)) * (X * q))

private theorem drop_shift {z a b : ℂ} (hz : ‖z‖ = 1)
    (h : UnitPair a (z*b)) : UnitPair a b := by
  have he : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hz]
    simp
  unfold UnitPair at h ⊢
  rw [map_mul] at h
  linear_combination h - (conj b * b) * he

/-- One inverse rotation eliminates the top and bottom terms needed to
reduce the degree bound by one. -/
theorem reduce_pair {n : ℕ} {p q : ℂ[X]} (h : Pair (n+1) p q) :
    ∃ (r : Turn) (u v : ℂ[X]), Pair n u v ∧
      p = C (left r) * u - C (conj (right r)) * (X * v) ∧
      q = C (right r) * u + C (conj (left r)) * (X * v) := by
  obtain ⟨r,ht,hb⟩ := turn_exists _ _ _ _ (endpoints h)
  let u := C (conj (left r)) * p + C (conj (right r)) * q
  let w := C (left r) * q - C (right r) * p
  have hw : X * w.divX = w := by
    have hc : w.coeff 0 = 0 := by
      simp only [w,coeff_sub,coeff_C_mul,hb]
    simpa [hc] using X_mul_divX_add w
  refine ⟨r,u,w.divX,⟨?_,?_,?_⟩,?_,?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases he : i = n+1
    · subst i
      simpa only [u,coeff_add,coeff_C_mul] using ht
    simp only [u,coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
      (show p.natDegree < i from h.1.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (show q.natDegree < i from h.2.1.trans_lt (by omega)),
      mul_zero,add_zero]
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_divX]
    simp only [w,coeff_sub,coeff_C_mul,coeff_eq_zero_of_natDegree_lt
      (show p.natDegree < i+1 from h.1.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (show q.natDegree < i+1 from h.2.1.trans_lt (by omega)),
      mul_zero,sub_zero]
  · intro z hz
    apply drop_shift hz
    rw [show z * w.divX.eval z = w.eval z by simpa using congrArg (eval z) hw]
    simpa only [u,w,eval_add,eval_sub,eval_mul,eval_C] using unrotate r (h.2.2 z hz)
  · have hc : C (conj (left r)) * C (left r) + C (conj (right r)) * C (right r) =
        (1 : ℂ[X]) := by rw [← map_mul,← map_mul,← map_add,r.property,map_one]
    rw [hw]
    unfold u w
    linear_combination -p * hc
  · have hc : C (conj (left r)) * C (left r) + C (conj (right r)) * C (right r) =
        (1 : ℂ[X]) := by rw [← map_mul,← map_mul,← map_add,r.property,map_one]
    rw [hw]
    unfold u w
    linear_combination -q * hc

/-- Every normalized polynomial pair of degree at most n has a sequence
with exactly n controlled shifts and n+1 single-qubit rotations. -/
theorem factor_pair {n : ℕ} {p q : ℂ[X]} (h : Pair n p q) : Nonempty (Sequence n p q) := by
  induction n generalizing p q with
  | zero =>
    have hp := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h.1)
    have hq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h.2.1)
    have ha := h.2.2 1 (by simp)
    rw [hp,hq,eval_C,eval_C] at ha
    rw [hp,hq]
    exact ⟨Sequence.base ⟨(p.coeff 0,q.coeff 0),ha⟩⟩
  | succ n ih =>
    obtain ⟨r,u,v,h',rfl,rfl⟩ := reduce_pair h
    obtain ⟨s⟩ := ih h'
    exact ⟨Sequence.next r s⟩

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
