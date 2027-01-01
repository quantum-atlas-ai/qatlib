/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.RecordReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Final data measurement with all intermediate measurements removed

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I C : Type} {q n : ℕ}

namespace Deferred

variable [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]

/-- The Born probability of any event on the data register alone. -/
def probability (R : Record q C) (M P : I → Bool) (ψ : QState I) (b : Bool) :=
  mass (fun x => P x.2) b (circuit R M ψ q *ᵥ pack R.start ψ)

/-- Probabilities calculated directly on the entire final state agree with
discarding the coherent record after reading it. -/
theorem marginal (R : Record q C) (M P : I → Bool) (ψ : QState I) (b : Bool) :
    probability R M P ψ b = output M P b ψ q := by
  rw [← discard R M P ψ b,probability,mass_sum,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => (mass_sum _ _ _).symm

/-- One final data readout agrees exactly with the full measured loop at every
bias r, for either result including at zero or unit initial error. -/
theorem identical (R : Record q C) (M : I → Bool) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ) (i : I) (b : Bool) :
    probability R (select M) (readData M) (joint (coin r) (ApplyGate U (Ket i))) b =
      experiment M r U i q b := by
  rw [marginal,operational M hu hr]
  rfl

/-- The same odd-power failure law holds without intermediate measurements. -/
theorem no_measurement (q : ℕ) (M : I → Bool) {ψ : QState I} (h : Normalized ψ) :
    probability (flags q) (select M) (readData M) (joint (coin (1/2)) ψ) false =
      mass M false ψ ^ (2*q+1) :=
  (marginal (flags q) _ _ _ _).trans (odd_error M h q)

/-- The separate clock construction has the same output distribution. -/
theorem storage (q : ℕ) (M P : I → Bool) (ψ : QState I) (b : Bool) :
    probability (flags q) M P ψ b = probability (clock q) M P ψ b :=
  (marginal _ _ _ _ _).trans (marginal _ _ _ _ _).symm

/-- The position of the sole positive flag has the measured first-hit law. -/
theorem timing (q : ℕ) (M : I → Bool) (ψ : QState I) (k : Fin q) :
    mass (fun x => decide (x.1 = singletonFlag k)) true
        (circuit (flags q) M ψ q *ᵥ pack (flags q).start ψ) =
      total (halt M ψ k.val) := by
  rw [← recorded (flags q) M ψ k,mass_sum,Fintype.sum_prod_type,
    Finset.sum_eq_single (singletonFlag k)]
  · simp only [decide_true,ite_true]
    rfl
  · intro w _ hw
    simp [hw]
  · simp

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
