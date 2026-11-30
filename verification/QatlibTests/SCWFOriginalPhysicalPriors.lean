/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SCWFPrep24.Estimation.Confidence.OriginalQuantum

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder
namespace QatlibTests.SCWFOriginalPhysicalPriors
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.OriginalPhysical
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.PriorBasis
open Qatlib.Papers.SCWFPrep24.Estimation.Confidence.MatchingEnergy
open Qatlib.Concepts.SpinorSampling.Model
open Qatlib.Concepts.SpinorSampling.Retained.RetainedSpin
open Qatlib.Papers.SCWFPrep24.Estimation.NullRisk

/-- Every complete original Q-copy input from the true physical prior is normalized, with no supplied vector or marginal normalization certificate. -/
theorem actual_complete_input_normalization (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N) (Q : ℕ)
    (z : (PairLabels d N → Fin 4) × ((Fin (d+1) → Fin N) → Fin (Q+1))) :
    Normalized (encodedOriginalInput d N h4 (128/((N : ℝ)^2)) Q z) := by
  have hb := original_weak_excitation N hN
  exact encodedOriginalInput_normalized d N h4 _ hb.1 (by linarith [hb.2]) Q z

/-- The actual complete original-grid quantum prior is precisely the true sign/shared-phase law mixed over the same full vectors. -/
theorem actual_quantum_prior_mixture (d N : ℕ) (h4 : 4∣N) (b ρ : ℝ) (hlo : -1≤ρ) (hhi : ρ≤1) (Q : ℕ) :
    encodedGridPrior (GridMatching.originalGrid d N h4) b ρ Q=
      ∑ z,((originalPriorLaw d N ρ hlo hhi Q).prob z : ℂ) • outerProduct (encodedOriginalInput d N h4 b Q z) :=
  original_quantum_prior_mixture d N h4 b ρ hlo hhi Q

/-- Every actual original prior member obeys every direction of the original public Bell promise. -/
theorem actual_original_bell_promise (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N)
    (κ : PairLabels d N → Fin 4) (Q : ℕ) (ω : (Fin (d+1) → Fin N) → Fin (Q+1)) (j : Fin (d+1)) :
    bellMean (real0 (originalField d N h4 (128/((N : ℝ)^2)) κ Q ω))
      (imag0 (originalField d N h4 (128/((N : ℝ)^2)) κ Q ω))
      (real1 (originalField d N h4 (128/((N : ℝ)^2)) κ Q ω))
      (imag1 (originalField d N h4 (128/((N : ℝ)^2)) κ Q ω)) (periodicDoubleShift (d+1) N j)≤256/((N : ℝ)^2) :=
  original_field_bell_promise d N hN h4 κ Q ω j

/-- The actual joint physical input prior pays its genuine full-loss bad-event mass at every original collision confidence, with both actual hidden fields averaged. -/
theorem actual_joint_bad_input_mass (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N)
    (hd : d+1=2 ∨ d+1=3) (ρ δ : ℝ) (hlo : -1≤ρ) (hhi : ρ≤1)
    (hδ : 0<δ) (hmax : δ≤1/10) (hL : Real.log (1/δ)≤(N^(d+1) : ℕ)/(N : ℝ)^2) (Q : ℕ) :
    (∑ z ∈ Finset.univ.filter (fun z : (PairLabels d N → Fin 4) × ((Fin (d+1) → Fin N) → Fin (Q+1)) =>
      badFieldLoss d N h4 (128/((N : ℝ)^2)) ((N : ℝ)^2) ρ (2*Real.pi/N) N Q z.2 z.1),
      (originalPriorLaw d N ρ hlo hhi Q).prob z)≤δ :=
  original_joint_bad_prior_paid d N hN h4 hd ρ δ hlo hhi hδ hmax hL Q

/-- The actual low-loss original input is correctly separated by the same common real threshold whenever its original complete loss is accurately estimated. -/
theorem actual_low_threshold (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N) (hd : d+1≤3)
    (κ : PairLabels d N → Fin 4) (Q : ℕ) (ω : (Fin (d+1) → Fin N) → Fin (Q+1)) (z : ℝ)
    (hgood : ¬badFieldLoss d N h4 (128/((N : ℝ)^2)) ((N : ℝ)^2) (3/4) (2*Real.pi/N) N Q ω κ)
    (herr : |z-originalFieldLoss d N h4 (128/((N : ℝ)^2)) κ Q ω (2*Real.pi/N) N|≤(N : ℝ)^2) :
    z<physicalThreshold (d+1) N :=
  original_low_threshold d N hN h4 hd κ Q ω z hgood herr

/-- The actual high-loss original input is separated above that same threshold with the same original tolerance. -/
theorem actual_high_threshold (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N) (hd : d+1≤3)
    (κ : PairLabels d N → Fin 4) (Q : ℕ) (ω : (Fin (d+1) → Fin N) → Fin (Q+1)) (z : ℝ)
    (hgood : ¬badFieldLoss d N h4 (128/((N : ℝ)^2)) ((N : ℝ)^2) (-3/4) (2*Real.pi/N) N Q ω κ)
    (herr : |z-originalFieldLoss d N h4 (128/((N : ℝ)^2)) κ Q ω (2*Real.pi/N) N|≤(N : ℝ)^2) :
    physicalThreshold (d+1) N<z :=
  original_high_threshold d N hN h4 hd κ Q ω z hgood herr

/-- The same actual original physical priors have the complete all-Q quantum-input fidelity lower bound at the literal original M=N^dimension. -/
theorem actual_original_full_fidelity (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N) (Q : ℕ) :
    Real.exp (-(216/7 : ℝ)*(128/((N : ℝ)^2))*
      min (Q : ℝ) ((Q : ℝ)*((Q : ℝ)-1)/(N^(d+1) : ℕ)))≤
    (Qatlib.Concepts.MixedFidelity.FidelityMetric.Froot
      (encodedGridPrior (GridMatching.originalGrid d N h4) (128/((N : ℝ)^2)) (3/4) Q)
      (encodedGridPrior (GridMatching.originalGrid d N h4) (128/((N : ℝ)^2)) (-3/4) Q))^2 :=
  original_physical_full_fidelity d N hN h4 Q

/-- Actual original physical-prior density operators are legal without supplied positivity or trace certificates. -/
theorem actual_original_prior_legal (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N)
    (ρ : ℝ) (hlo : -1≤ρ) (hhi : ρ≤1) (Q : ℕ) :
    IsDensityOperator (encodedGridPrior (GridMatching.originalGrid d N h4) (128/((N : ℝ)^2)) ρ Q) :=
  original_physical_prior_legal d N hN h4 ρ hlo hhi Q

/-- For every actual original sign/phase input the literal complete loss pays its same graph energy and its whole velocity nuisance, without a zero-global-Bloch premise. -/
theorem actual_original_full_loss (d N : ℕ) [NeZero N] (hN : 256≤N) (h4 : 4∣N)
    (b : ℝ) (hb0 : 0≤b) (hb1 : b≤1) (κ : PairLabels d N → Fin 4)
    (Q : ℕ) (ω : (Fin (d+1) → Fin N) → Fin (Q+1)) (h lam : ℝ) (hh : h≠0) :
    0≤originalFieldLoss d N h4 b κ Q ω h lam-spinEnergy b (2*lam^2/h^2) (originalGraph d N h4) κ ∧
    originalFieldLoss d N h4 b κ Q ω h lam-spinEnergy b (2*lam^2/h^2) (originalGraph d N h4) κ≤(d+1 : ℕ)/h^2 :=
  original_field_full_loss d N hN h4 b hb0 hb1 κ Q ω h lam hh

end QatlibTests.SCWFOriginalPhysicalPriors
