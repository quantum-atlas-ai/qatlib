module

import Qatlib.Foundations.DiscreteSteps.AdditiveBudget.AdditiveBudget
import Qatlib.Foundations.DiscreteSteps.AffineError.AffineIteration
import Qatlib.Foundations.DiscreteSteps.Alternation.AlternatingIteration
import Qatlib.Foundations.DiscreteSteps.OrderedDefect.OrderedIterationDefect
import Qatlib.Foundations.FiniteCertCore.EnergyBounds.IntegerEnergyBounds
import Qatlib.Foundations.FiniteCertCore.ErrorBounds.FiniteErrorBounds
import Qatlib.Foundations.FiniteCertCore.PolyWindow.RationalPolynomial
import Qatlib.Foundations.FiniteCertCore.SignedMarginal.FiniteMarginal
import Qatlib.Foundations.FiniteCertCore.ThresholdBands.RationalThresholdIntervals
import Qatlib.Foundations.FiniteCertCore.WeightedRation.RationalWeightedBounds
import Qatlib.Foundations.FiniteCombin.DirectedWalk.DirectedWalk
import Qatlib.Foundations.FiniteCombin.FejerWeights.FejerWeightMass
import Qatlib.Foundations.MatrixObserve.PowerObserve.MatrixPowerObservation

meta import Qatlib.Foundations.FiniteCertCore.PolyWindow.RationalPolynomial
meta import Qatlib.Foundations.FiniteCertCore.SignedMarginal.FiniteMarginal

/-! Ordinary consumers of finite certificate arithmetic and discrete dynamics. -/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations

def signedWeight : Int :=
  FiniteCertCore.SignedMarginal.marginal id [5, -2, 4]

example : signedWeight = 7 := by rfl

def integratedPolynomial : Rat :=
  FiniteCertCore.PolyWindow.windowIntegral 0 2 0 [3, 2]

example : integratedPolynomial = 10 := by decide +kernel

#eval signedWeight
#eval integratedPolynomial

example : FiniteCertCore.PolyWindow.mulLinear 1 2 [3, 4] = [3, 10, 8] := by rfl

example : FiniteCertCore.WeightedRation.weighted [(2, 3), (1, -5)] = 1 := by decide +kernel

example :
    DiscreteSteps.Alternation.moment Nat.succ 0 3 = 3 := by rfl

example (f : Nat → Nat) (step : ∀ i, f (i + 1) ≤ f i + 3) (n : Nat) :
    f n ≤ f 0 + n * 3 :=
  DiscreteSteps.AdditiveBudget.le_initial_add_mul_of_le_succ f 3 step n

example (lo hi x : Rat) :
    ((∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ y ≤ x) ∧
      (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ x < y)) ↔ lo ≤ x ∧ x < hi :=
  FiniteCertCore.ThresholdBands.ambiguous_iff lo hi x

example (n : Nat) :
    (List.range n).sum + ((List.range n).map (fun k => n - k)).sum = n * n :=
  FiniteCombin.FejerWeights.fejer_numerator_mass n

#check DiscreteSteps.AffineError.le_geometric_of_affine_step
#check DiscreteSteps.Alternation.matchedModeMoments
#check DiscreteSteps.OrderedDefect.ordered_defect
#check FiniteCertCore.EnergyBounds.trace_assembly
#check FiniteCertCore.ErrorBounds.weighted_interval
#check FiniteCertCore.SignedMarginal.marginal_step
#check FiniteCertCore.WeightedRation.weighted_mem_scaled_interval
#check FiniteCombin.DirectedWalk.two_leg_bound
#check MatrixObserve.PowerObserve.moment_eq_return
