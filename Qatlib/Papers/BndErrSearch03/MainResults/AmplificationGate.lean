/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Experiment
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.PreparedRotation

@[expose] public section

/-!
# One exact recursive amplification step

We realize −A S₀ A⁻¹ S₁ A from [HoyerMoscaDeWolf2003, p. 5] and
compute its action on every flagged record. The factor 3−4p works for
all p in [0,1], including p = 0 and the regime where the sign reverses.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {X I W Y Z : Type} [Fintype W] [DecidableEq W] {V : Verifier X I W}

open Reflection Qatlib.Concepts.LchsSimulation.StaticLchs

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Phase reversal on exactly the records with a positive flag. -/
def phase (f : R → Bool) : Gate R := diagonal (fun r => bitSign (f r))

/-- Reversing the selected phases preserves the inner product. -/
theorem phase_unitary (f : R → Bool) : phase f ∈ unitaryGroup R ℂ :=
  diagonal_mem_unitaryGroup _ fun i => by cases f i <;> simp [bitSign]

/-- The overlap of a normalized state with its phase reversal is one
minus twice its flagged Born mass. -/
theorem phase_overlap {v : QState R} (h : Normalized v) (f : R → Bool) :
    Qatlib.Foundations.PureStateMath.Inner v (phase f *ᵥ v) = 1 - 2 * (mass v f : ℂ) := by
  rw [inner_apply, ← inner_self_eq_one h, inner_apply, mass, Complex.ofReal_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [phase, Matrix.mulVec_diagonal]
  by_cases hr : f r
  · rw [ite_eq_left hr, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [bitSign, hr, ↓reduceIte]
    ring
  simp [bitSign, hr]

namespace Experiment

variable (P : Experiment V Y)

/-- Apply the checker circuit, reverse the flag phase, uncompute, reflect
about the initial basis state, and prepare once more. -/
def amplify (f : Y → Bool) : Experiment V Y where
  Record := P.Record
  seed := P.seed
  run := fun x => P.run x * ReflectionAbout (outerProduct (Ket P.seed)) * (P.run x)ᴴ *
    phase (fun r => f (P.read r)) * P.run x
  read := P.read
  calls := 3 * P.calls
  circuit := by
    have hs := P.circuit.mul (.free _ (outerProduct_reflection_unitary (normalized_ket P.seed)))
    have ht := hs.mul P.circuit.adjoint
    have h := (ht.mul (.free _ (phase_unitary (fun r => f (P.read r))))).mul P.circuit
    convert h using 1
    omega

/-- The amplified amplitude at every flagged record is multiplied by 3−4p,
where p includes true and false positives. -/
theorem amplify_amplitude (x : X) (f : Y → Bool) (r : P.Record) (hr : f (P.read r)) :
    (P.amplify f).state x r = ((3 - 4 * P.prob x f : ℝ) : ℂ) * P.state x r := by
  let g := fun y => f (P.read y)
  have hc : P.run x * ReflectionAbout (outerProduct (Ket P.seed)) * (P.run x)ᴴ =
      ReflectionAbout (outerProduct (P.state x)) := by
    rw [P.state_eq]
    exact (prepared_aa_reflection_and_access (P.run x) P.seed ∅ (P.unitary x)).2.2.1
  have he : (P.amplify f).state x =
      ReflectionAbout (outerProduct (P.state x)) *ᵥ phase g *ᵥ P.state x := by
    rw [(P.amplify f).state_eq]
    change ((P.run x * ReflectionAbout (outerProduct (Ket P.seed)) * (P.run x)ᴴ *
      phase g * P.run x : Gate P.Record) *ᵥ Ket P.seed) =
      ReflectionAbout (outerProduct (P.state x)) *ᵥ phase g *ᵥ P.state x
    rw [hc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg (fun w => ReflectionAbout (outerProduct (P.state x)) *ᵥ phase g *ᵥ w)
      (P.state_eq x).symm
  have hn := phase_overlap (P.normalized x) g
  rw [he, reflectionAbout_mulVec, outerProduct_mulVec, hn, Pi.sub_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, phase, Matrix.mulVec_diagonal]
  have hg : g r = true := hr
  simp only [bitSign, hg, ↓reduceIte, prob, g]
  push_cast
  ring

/-- Every subevent of the flagged records inherits the same squared gain.
The readout can distinguish candidates after amplification. -/
theorem amplify_mass (x : X) (f g : Y → Bool) (hg : ∀ y, g y → f y) :
    (P.amplify f).prob x g = (3 - 4 * P.prob x f) ^ 2 * P.prob x g := by
  change (∑ r : P.Record, if g (P.read r) then ‖(P.amplify f).state x r‖ ^ 2 else 0) =
    _ * ∑ r : P.Record, if g (P.read r) then ‖P.state x r‖ ^ 2 else 0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : g (P.read r)
  · rw [ite_eq_left h, ite_eq_left h, P.amplify_amplitude x f r (hg _ h), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [ite_eq_right h, ite_eq_right h, mul_zero]

end Experiment

end Qatlib.Papers.BndErrSearch03.MainResults.Search
