/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Readout.Kernel

@[expose] public section

/-!
# Contract the measured three-site parity on an arbitrary input
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Readout

variable {n : ℕ}

open Real (pi)

/-- The signed expectation depends on the input amplitudes only through
pairs at the prescribed three-bit flip, even for unnormalized inputs. -/
theorem columns (p : Triple n) (a : Basis n → ℂ) :
    (∑ z : Basis n, (E3Instance.clauseSign z p : ℂ) *
      (Complex.normSq (∑ w, mixAmp (pi/4) z w * a w) : ℂ)) =
    ∑ x, (Complex.I * (E3Instance.clauseSign x p : ℂ)) *
      ((starRingEnd ℂ) (a x) * a (flip p.sites x)) := by
  let U := mixAmp (n := n) (pi/4)
  let F (z x y : Basis n) := (E3Instance.clauseSign z p : ℂ) *
    ((starRingEnd ℂ) (U z x) * U z y)
  let B (x y : Basis n) := (starRingEnd ℂ) (a x) * a y
  have h (z : Basis n) :
      (E3Instance.clauseSign z p : ℂ) * (Complex.normSq (∑ w, U z w * a w) : ℂ) =
        ∑ x, ∑ y, F z x y * B x y := by
    rw [Complex.normSq_eq_conj_mul_self,map_sum,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul]
    unfold F B
    ring
  change (∑ z, (E3Instance.clauseSign z p : ℂ) *
    (Complex.normSq (∑ w, U z w * a w) : ℂ)) = _
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  unfold F U
  simp only [kernel,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

/-- Contract the actual state in Equation (8), with its source phase sign. -/
theorem signed_moment (A : E3Instance n) (p : Triple n) (γ : ℝ) :
    (∑ z : Basis n, (E3Instance.clauseSign z p : ℂ) *
      (measWeight A (-γ) (pi/4) z : ℂ)) =
    ∑ x, (Complex.I * (E3Instance.clauseSign x p : ℂ)) *
      ((starRingEnd ℂ) (phaseAmp A (-γ) x * plusAmp n) *
        (phaseAmp A (-γ) (flip p.sites x) * plusAmp n)) := by
  simpa only [measWeight,qaoaAmp,mul_assoc] using
    columns p (fun x => phaseAmp A (-γ) x * plusAmp n)

end Qatlib.Papers.QAOABddOcc14.MainResults.Readout
