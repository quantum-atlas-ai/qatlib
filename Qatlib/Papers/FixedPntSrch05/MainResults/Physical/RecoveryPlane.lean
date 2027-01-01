/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ReducedState
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.StoppingLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovery of target probability inside the intended invariant plane

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}
open Qatlib.Foundations.PureStateMath.Reflection
variable [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}

namespace Ensemble

open Filter Topology

/-- Subsequent ideal operations after a possibly perturbed continuing state v.
Only the input changes. Diffusion is still about the intended ψ. -/
def resumeRun (M : I → Bool) (ψ v : QState I) (n : ℕ) :=
  (advance M ψ)^[n] v

/-- As before, any correct later test that halts does so on marked data. -/
theorem certifies (M : I → Bool) (ψ v : QState I) (n : ℕ) (i : I) (h : M i = false) :
    keep M true (resumeRun M ψ v n) i = 0 := by simp [keep,h]

omit [Fintype I] [DecidableEq I] in
/-- Every vector in the two-component plane satisfies the rejection condition. -/
theorem in_plane (M : I → Bool) (ψ : QState I) (a b : ℂ) :
    keep M false (a • keep M true ψ + b • keep M false ψ) = b • keep M false ψ := by
  funext i
  cases hi : M i <;> simp [keep,hi]

/-- After one negative measurement even an arbitrary marked component is
eliminated, provided the unmarked component was on the intended ray. -/
theorem reset {v : QState I} {z : ℂ}
    (hv : keep M false v = z • keep M false ψ) (q : ℕ) :
    resumeRun M ψ v (q+1) = z • live M ψ (q+1) := by
  have hs (w : QState I) : advance M ψ (z • w) = z • advance M ψ w := by
    rw [advance,keep_smul,Matrix.mulVec_smul,advance]
  induction q with
  | zero =>
    change advance M ψ v = z • advance M ψ ψ
    rw [advance,hv,Matrix.mulVec_smul,advance]
  | succ q ih =>
    rw [resumeRun,Function.iterate_succ_apply',← resumeRun,ih,hs,next_live _ _ (q+1)]

omit [DecidableEq I] in
/-- The probability multiplier for an arbitrary complex scalar. -/
theorem scale_complex (z : ℂ) (v : QState I) :
    total (z • v) = ‖z‖^2 * total v := by
  simp only [total,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

/-- The probability of never obtaining a later positive flag vanishes
for a vector satisfying the plane condition. Previously written flags
are not changed by this result. -/
theorem recover {v : QState I} {z : ℂ} (h : Normalized ψ) (hc : gain M ψ ^ 2 < 1)
    (hv : keep M false v = z • keep M false ψ) :
    Tendsto (fun q => total (resumeRun M ψ v q)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [reset hv,scale_complex]
  have ht := (tendsto_add_atTop_iff_nat 1).mpr (Deferred.vanishes h hc)
  simpa using ht.const_mul (‖z‖^2)

end Ensemble

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
