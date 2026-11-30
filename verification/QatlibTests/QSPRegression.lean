/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.AnnulusFourierDecay
public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.PositiveLaurentAnnulus
public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.PositiveLaurentOuterFactor
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for Annulus Fourier Decay and Outer Factors

Re-proves two analysis statements: the Fourier coefficients of a function bounded and analytic on an annulus are absolutely summable, and a Laurent polynomial positive on the unit circle factors as the squared modulus of a zero-free polynomial of the same degree.
-/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Concepts.OrderedOracle.TiSdpBridge Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
namespace QatlibTests.QSPRegression
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
open scoped FourierTransform
example (f : ℂ → ℂ) (r B : ℝ) (hr : 1<r) (hB : 0≤B)
    (ha : AnalyticOnNhd ℂ f {z | r⁻¹≤‖z‖ ∧ ‖z‖≤r})
    (hb : ∀ z ∈ {z : ℂ | r⁻¹≤‖z‖ ∧ ‖z‖≤r}, ‖f z‖≤B) :
    Summable (fun k : ℤ => ‖fourierCoeff (T:=2*Real.pi)
      (fun theta : AddCircle (2*Real.pi) => f (theta.toCircle : ℂ)) k‖) :=
  (Qatlib.Concepts.LaurentPolys.ProfileFftBound.AnnulusFourierDecay.annulus_fourier_decay f r B hr hB ha hb).2.1
example (m : ℕ) (c : Fin (m+1) → ℝ) (k : ℝ) (hk : 0<k)
    (hcircle : ∀ z : ℂ, ‖z‖=1 → k≤(Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z).re) :
    ∃ R : Polynomial ℂ, R.natDegree≤m ∧ 0<(R.eval 0).re ∧ (R.eval 0).im=0 ∧
      (∀ z : ℂ, ‖z‖≤1 → R.eval z≠0) ∧
      (∀ z : ℂ, ‖z‖=1 → Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentEval c z=((‖R.eval z‖^2 : ℝ):ℂ)) :=
  Qatlib.Concepts.LaurentPolys.ProfileFftBound.PositiveLaurentOuterFactor.positive_laurent_outer_factor_exists m c k hk hcircle
end QatlibTests.QSPRegression
