module

public import Qatlib.Papers.ZhangBoundEnt23.SourceStatements

/-!
# Consume the two-outcome record estimator at a fixed setting

Ordinary imports give the paired parity moment and the measured count
estimator, both at one setting and after finite setting averaging.
-/

public section

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Concepts.ShadowModels.UStatBackend
open Qatlib.Papers.ZhangBoundEnt23.PairedMoments

namespace QatlibTests.Papers.ZhangBoundEnt23

/-- The conditioned parity mean is estimated from distinct pairs of parity records. -/
theorem parity_second (p : FinDist Bool) (m : ℕ) (hm : 2 ≤ m) :
    let score : Bool → ℝ := fun b => if b then 1 else -1
    (∑ ω : Fin m → Bool, p.probOf ω * pairUStatistic (fun x y => score x * score y) ω) =
      p.expect score ^ 2 :=
  fixed_setting_second p m (fun b => if b then 1 else -1) hm

open Qatlib.Papers.ZhangBoundEnt23.CountedParity

/-- The ordinary consumer checks the exact count form rather than a square of the empirical mean. -/
theorem counted_parity_second (p : FinDist Bool) (m : ℕ) (hm : 2 ≤ m) :
    (∑ ω : Fin m → Bool, p.probOf ω * countEstimator ω) = p.expect parity ^ 2 :=
  counted_second p hm

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.ZhangBoundEnt23.MeasuredParity

/-- An ordinary measured consumer uses the actual Born probabilities before counting. -/
theorem born_counted_second {D : ℕ} (U : Operator D)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (label : Fin D → Bool)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (m : ℕ) (hm : 2 ≤ m) :
    (∑ ω : Fin m → Bool, (measuredParity U hU label ρ hρ).probOf ω * countEstimator ω) =
      (∑ j, instrumentProb (measuredInstrument U hU) ρ j * parity (label j)) ^ 2 :=
  measured_parity_second U hU label ρ hρ m hm

open Qatlib.Papers.ZhangBoundEnt23.SourceStatements

/-- Average the counted estimators over the fixed settings as in the source. -/
theorem born_counted_average : SettingAverage := measured_setting_average

end QatlibTests.Papers.ZhangBoundEnt23
