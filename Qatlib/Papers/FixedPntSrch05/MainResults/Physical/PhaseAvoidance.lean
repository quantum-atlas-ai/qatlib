/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.AvoidanceWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The original-target readout after complementing the membership condition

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
open Qatlib.Papers.QuantumSearch05.MainResults
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
variable [Fintype I] [DecidableEq I] {U P : Matrix I I ℂ} {ψ : QState I}

namespace Phase

/-- Every counted inverse and forward step composes unitarily. -/
theorem unitary (b : Bool) (M : I → Bool) (hu : U ∈ unitaryGroup I ℂ) (s : I) (n : ℕ) :
    circuit b M U s n ∈ unitaryGroup I ℂ := by
  induction n with
  | zero => rw [base]; exact hu
  | succ n ih =>
    rw [next]
    exact reverse_unitary b M ih s

/-- The actual output suppression at every depth, for either single sign reversal. -/
theorem suppression (b : Bool) (M : I → Bool) (hu : U ∈ unitaryGroup I ℂ)
    (s : I) (n : ℕ) :
    mass M true (circuit b M U s n *ᵥ Ket s) = mass M true (U *ᵥ Ket s)^(3^n) := by
  induction n with
  | zero => rw [base,pow_zero,pow_one]
  | succ n ih =>
    rw [next,cube b M (unitary b M hu s n),ih,← pow_mul,pow_succ]

omit [DecidableEq I] in
/-- Original target data are exactly the data misses in the complemented problem. -/
theorem swap_event (M : I → Bool) (v : QState (Bool × I)) :
    mass (readData M) true v = mass (readData (fun i => !(M i))) false v := by
  have he : keep (readData M) true v = keep (readData (fun i => !(M i))) false v := by
    funext a
    cases h : M a.2 <;> simp [keep,readData,h]
  rw [mass,mass,he]

/-- Read the *original* target on the experiment with flipped membership. -/
def avoided (M : I → Bool) (ψ : QState I) (q : ℕ) :=
  output (select (fun i => !(M i))) (readData M) true (joint (coin (1/2)) ψ) q

/-- The originally marked probability is driven down to the odd power. -/
theorem flipped (M : I → Bool) (h : Normalized ψ) (q : ℕ) :
    avoided M ψ q = mass M true ψ ^ (2*q+1) := by
  rw [complement M h,← avoid M h]
  simp only [avoided,result,output,swap_event M]

/-- At each available phase-search budget, inverting either one of the
phase signs is equivalent in outcome to flipping membership in the new algorithm. -/
theorem same_avoidance (b : Bool) (M : I → Bool) (hu : U ∈ unitaryGroup I ℂ)
    (s : I) (n : ℕ) :
    mass M true (circuit b M U s n *ᵥ Ket s) =
      avoided M (ApplyGate U (Ket s)) (preparedDataQueries (reversed b s n)) := by
  rw [suppression b M hu,flipped M (normalized_applyGate hu (normalized_ket s)),
    (counts b s n).1,three_pow_eq_two_mul_queries]
  rfl

/-- The original target is asymptotically avoided unless its initial weight is one. -/
theorem avoids (M : I → Bool) (h : Normalized ψ) (hf : mass M true ψ < 1) :
    Filter.Tendsto (avoided M ψ) Filter.atTop (nhds 0) := by
  rw [funext (flipped M h)]
  have ht : Filter.Tendsto (fun q : ℕ => 2*q+1) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun k => ?_
    filter_upwards [Filter.eventually_ge_atTop k] with j hj
    omega
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (mass_nonneg _ _ _) hf).comp ht

/-- If all initial support is marked, swapping the test cannot remove it. -/
theorem unavoidable (M : I → Bool) (h : Normalized ψ) (hf : mass M true ψ = 1) (q : ℕ) :
    avoided M ψ q = 1 := by rw [flipped M h,hf,one_pow]

end Phase

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
