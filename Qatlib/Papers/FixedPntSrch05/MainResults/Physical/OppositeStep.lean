/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.SignedPhase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single opposite-sign step cubes the probability of the original target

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

/-- Negate exactly one phase in the recursive word. True selects the
positive source and negative target. False selects the other choice. -/
def reverseStep (b : Bool) (M : I → Bool) (V : Matrix I I ℂ) (s : I) :=
  V * shift b (outerProduct (Ket s)) * Vᴴ * shift (!b) (Projector (marked M)) * V

/-- The modified step is unitary, even outside the two-dimensional plane. -/
theorem reverse_unitary (b : Bool) (M : I → Bool) (hu : U ∈ unitaryGroup I ℂ) (s : I) :
    reverseStep b M U s ∈ unitaryGroup I ℂ := by
  have hs := signed_unitary b (isOrthogonalProjector_outerProduct (normalized_ket s))
  have hm := signed_unitary (!b) (projector_isOrthogonalProjector (marked M))
  have hv : Uᴴ ∈ unitaryGroup I ℂ := Unitary.star_mem hu
  exact (unitaryGroup _ _).mul_mem ((unitaryGroup _ _).mul_mem
    ((unitaryGroup _ _).mul_mem ((unitaryGroup _ _).mul_mem hu hs) hv) hm) hu

omit [DecidableEq I] in
/-- The prepared-vector projector on the phase-shifted target amplitude. -/
theorem source_action (M : I → Bool) (h : Normalized ψ) (z : ℂ) :
    outerProduct ψ *ᵥ (ψ + z • keep M true ψ) =
      (1 + z * (mass M true ψ : ℂ)) • ψ := by
  have h₁ : Qatlib.Foundations.PureStateMath.Inner ψ ψ = 1 := by
    rw [Qatlib.Foundations.PureStateMath.inner_self,← Complex.ofReal_sum,h,Complex.ofReal_one]
  rw [mulVec_add,mulVec_smul,outerProduct_mulVec,outerProduct_mulVec,h₁,
    overlap,add_smul,mul_smul]

/-- The coefficient in the original marked subspace is exactly p. -/
theorem cancellation (b : Bool) (p : ℂ) :
    root (!b) + (root b-1) * (1+(root (!b)-1)*p) = p := by
  obtain ⟨he,hp⟩ := opposite b
  linear_combination (1-p)*he + p*hp

/-- The original marked component, coordinate by coordinate, is rescaled
by its own mass regardless of which phase was inverted. -/
theorem amplitude (b : Bool) (M : I → Bool) (hu : U ∈ unitaryGroup I ℂ) (s : I) :
    let v := U *ᵥ Ket s
    keep M true (reverseStep b M U s *ᵥ Ket s) =
      (mass M true v : ℂ) • keep M true v := by
  have hn : Normalized (U *ᵥ Ket s) := normalized_applyGate hu (normalized_ket s)
  dsimp only
  rw [reverseStep,conjugate b hu,affine _ (projector_isOrthogonalProjector _),
    ← mulVec_mulVec,← mulVec_mulVec,add_mulVec,one_mulVec,smul_mulVec,
    add_mulVec,one_mulVec,smul_mulVec,mark_action,source_action M hn]
  funext i
  cases hi : M i
  · simp [keep,hi]
  · simp only [keep,hi,ite_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination (U *ᵥ Ket s) i * cancellation b (mass M true (U *ᵥ Ket s))

/-- The one-step avoidance law from the actual two-phase product. -/
theorem cube (b : Bool) (M : I → Bool) (hu : U ∈ unitaryGroup I ℂ) (s : I) :
    mass M true (reverseStep b M U s *ᵥ Ket s) = mass M true (U *ᵥ Ket s)^3 := by
  rw [mass,amplitude b M hu,scale]
  change mass M true (U *ᵥ Ket s) ^ 2 * mass M true (U *ᵥ Ket s) = _
  ring

end Phase

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
