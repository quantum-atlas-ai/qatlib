/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchTrajectory
import Qatlib.Papers.LocAdiabSrch01.MainResults.MainResult.GlobalBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The transition matrix element and the local rate

The Hamiltonian derivative in Eq. (12) of [RolandCerf2002] is a
difference of projections. Half the difference of their two unitary
reflections gives Eq. (14) on arbitrary normalized states. This verifies
the scalar rate conditions without treating them as a general theorem
on the probability of success.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.AdiabLimit07.MainResults

/-- Derivative of the source Hamiltonian in the interpolation coordinate. -/
def slope (m : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  outerProduct (Uniform (Fin N)) - outerProduct (Ket m)

/-- Eq. (12) for any differentiable timing law. -/
theorem hamiltonian_derivative (m : Fin N) {σ : ℝ → ℝ} {t d : ℝ} (h : HasDerivAt σ d t) :
    HasDerivAt (fun u => hamiltonian m (σ u)) ((d:ℂ) • slope m) t := by
  have hu : HasDerivAt (fun u => (σ u:ℂ)) (d:ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
  have he (u : ℝ) : hamiltonian m (σ u) =
      (1 - outerProduct (Uniform (Fin N))) + (σ u:ℂ) • slope m := by
    rw [hamiltonian, slope, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul,
      smul_sub, smul_sub, smul_sub]
    abel
  simp_rw [he]
  exact (hu.smul_const (slope m)).const_add _

private theorem reflected_le {u v w : QState (Fin N)} (hu : Normalized u)
    (hv : Normalized v) (hw : Normalized w) :
    ‖QInner u (ApplyGate (ReflectionAbout (outerProduct w)) v)‖ ≤ 1 := by
  have he := normalized_applyGate (outerProduct_reflection_unitary hw) hv
  have h := inner_norm_le u (ApplyGate (ReflectionAbout (outerProduct w)) v)
  rwa [show nrmSq u = 1 from hu, show nrmSq _ = 1 from he, Real.sqrt_one, one_mul] at h

/-- The full matrix element satisfies Eq. (14) even without requiring
the two normalized vectors to be eigenvectors. -/
theorem slope_element_le (m : Fin N) {u v : QState (Fin N)}
    (hu : Normalized u) (hv : Normalized v) : ‖QInner u (slope m *ᵥ v)‖ ≤ 1 := by
  have hs : Normalized (Uniform (Fin N)) :=
    normalized_uniform (by simp; exact Nat.zero_lt_of_lt m.isLt)
  have h := norm_sub_le (QInner u (ApplyGate (ReflectionAbout (outerProduct (Uniform (Fin N)))) v))
    (QInner u (ApplyGate (ReflectionAbout (outerProduct (Ket m))) v))
  have hb := h.trans (add_le_add (reflected_le hu hv hs) (reflected_le hu hv (normalized_ket m)))
  rw [← AdiabLimit07.MainResults.inner_sub_right, applyGate_reflectionAbout, applyGate_reflectionAbout,
    sub_sub_sub_cancel_right, ← smul_sub, AdiabLimit07.MainResults.inner_smul_right, norm_mul,
    Complex.norm_ofNat] at hb
  rw [slope, Matrix.sub_mulVec]
  unfold ApplyGate at hb
  linarith

/-- The linear clock satisfies the global minimum-gap rate test at the
stated runtime threshold in Eq. (15). -/
theorem linear_rate_test (m : Fin N) {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hbudget : N/ε ≤ T) {u v : QState (Fin N)} (hu : Normalized u) (hv : Normalized v) :
    ‖QInner u (slope m *ᵥ v)‖ / (T * (gap N (1/2))^2) ≤ ε := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt m.isLt
  have hg : gap N (1/2) ^ 2 = 1 / (N:ℝ) := by
    rw [gap_half hn, div_pow, one_pow, Real.sq_sqrt hn.le]
  simpa [abs_of_nonneg (norm_nonneg _)] using MainResult.global_adiabatic_condition
    hn hε hT hg (dHds := ‖QInner u (slope m *ᵥ v)‖)
    (by rw [abs_of_nonneg (norm_nonneg _)]; exact slope_element_le m hu hv) hbudget

/-- The physical local clock satisfies Eq. (16) in product form,
including the case of a vanishing transition matrix element. -/
theorem local_rate_test (hN : 1 < N) (m : Fin N) {ε t : ℝ} (hε : 0 < ε)
    (ht : t ∈ Set.Ioo 0 (localAdiabaticTime ε N))
    {u v : QState (Fin N)} (hu : Normalized u) (hv : Normalized v) :
    ‖QInner u (deriv (fun r => hamiltonian m (clock ε N r)) t *ᵥ v)‖ ≤
      ε * gapSq N (clock ε N t) := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp := mul_pos hε (gapSq_pos hn (s := clock ε N t))
  rw [(hamiltonian_derivative m (clock_rate hε hn ht)).deriv, smul_mulVec,
    AdiabLimit07.MainResults.inner_smul_right, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, localRate, abs_of_pos hp]
  exact mul_le_of_le_one_right hp.le (slope_element_le m hu hv)

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
