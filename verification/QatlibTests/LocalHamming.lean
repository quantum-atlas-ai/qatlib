module

public import Qatlib.Papers.ElbenRandMeas19.MainResults.ProductMeasurement
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Two-site Bell and measured-purity consumers

The Bell projector in the product basis has unit purity. A second check evaluates
the physical two-arm law on a native four-dimensional pure input.
-/

@[expose] public section

namespace QatlibTests.LocalHamming
open Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath
open scoped BigOperators Matrix
set_option autoImplicit false
set_option warningAsError true

/-- Density matrix of the maximally entangled two-qubit vector supported on 00 and 11. -/
noncomputable def bellMatrix : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  Matrix.of fun x y => if x 0 = x 1 ∧ y 0 = y 1 then 1/2 else 0

/-- The two-site Bell projector has unit purity in the product outcome basis. -/
theorem bell_trace_square : (bellMatrix * bellMatrix).trace = 1 := by
  let e := finTwoArrowEquiv (Fin 2)
  have row (x : Fin 2 → Fin 2) : (∑ y, bellMatrix x y * bellMatrix y x) =
      if x 0=x 1 then (1:ℂ)/2 else 0 := by
    rw [← e.symm.sum_comp (fun y => bellMatrix x y * bellMatrix y x)]
    by_cases h : x 0=x 1 <;> norm_num [e,finTwoArrowEquiv,Fintype.sum_prod_type,
      Fin.sum_univ_two,bellMatrix,h]
  change (∑ x,∑ y,bellMatrix x y * bellMatrix y x) = _
  simp_rw [row]
  rw [← e.symm.sum_comp (fun x => if x 0=x 1 then (1:ℂ)/2 else 0)]
  norm_num [e,finTwoArrowEquiv,Fintype.sum_prod_type,Fin.sum_univ_two]

/-- On two measured sites the signed kernel returns one for two preparations of the Bell state. -/
theorem bell_hamming {S : Type} [Fintype S] (μ : Fin 2 → FinDist S)
    (U : Fin 2 → S → Operator 2) (hU : ∀ i s, U i s ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (mom : ∀ i (b : Fin 2), HasProjectiveMoment (μ i) (fun s => ensembleProjector (U i) (s,b))) :
    (∑ z : Fin 2 → S × Fin 2 × Fin 2,
      ((∏ i, ((μ i).prob (z i).1 : ℂ)) *
        ((2:ℂ)^2 / (-(2:ℂ))^(mismatchCount (fun i => (z i).2.1) (fun i => (z i).2.2)))) *
      (bellMatrix * productOperator (fun i => ensembleProjector (U i) ((z i).1,(z i).2.1))).trace *
      (bellMatrix * productOperator (fun i => ensembleProjector (U i) ((z i).1,(z i).2.2))).trace) = 1 := by
  simpa using (local_hamming_overlap (by decide) μ U hU mom bellMatrix bellMatrix).trans bell_trace_square


/-- Native two-site product-basis readouts on an arbitrary pure state have mean purity one. -/
theorem native_pure_pair {S : Type} [Fintype S] [DecidableEq S]
    (e : Fin 4 ≃ (Fin 2 → Fin 2)) (μ : Fin 2 → FinDist S)
    (U : Fin 2 → S → Operator 2) (hU : ∀ i s, U i s ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (mom : ∀ i (b : Fin 2), HasProjectiveMoment (μ i) (fun s => ensembleProjector (U i) (s,b)))
    (ρ : Operator 4) (hρ : IsDensityOperator ρ) (pure : ρ*ρ=ρ) :
    (sharedSettingPair (independentSampleLaw μ)
      (rotatedBornLaw (localUnitary e U) (local_unitary_valid e U hU) ρ hρ)
      (rotatedBornLaw (localUnitary e U) (local_unitary_valid e U hU) ρ hρ)).expect
      (fun t => (2:ℝ)^2 * (-(2:ℝ))^(-(mismatchCount (e t.2.1) (e t.2.2) : ℤ))) = 1 := by
  simpa [pure,hρ.2] using measured_hamming_overlap e (by decide) μ U hU mom ρ ρ hρ hρ

end QatlibTests.LocalHamming
