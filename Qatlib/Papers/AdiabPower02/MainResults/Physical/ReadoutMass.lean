/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Distance
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Success probabilities of arbitrary subsets of the measured basis

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open Qatlib.Papers.AdiabLimit07.MainResults
open Set Filter
variable {n : ℕ} {t s T a b ε d M : ℝ} {f : Reg n → ℝ}


namespace Motion

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Probability of observing any element of the specified event in a normalized state. -/
def chance (S : Finset V) (v : QState V) := ∑ x ∈ S, BornProb v x

omit [Fintype V] [DecidableEq V] in
/-- Positivity also holds before normalization. -/
theorem chance_nonneg (S : Finset V) (v : QState V) : 0 ≤ chance S v :=
  Finset.sum_nonneg fun _ _ => bornProb_nonneg _ _

omit [Fintype V] [DecidableEq V] in
/-- Enlarging the event cannot decrease its measurement probability. -/
theorem chance_mono {S R : Finset V} (h : S ⊆ R) (v : QState V) :
    chance S v ≤ chance R v :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => bornProb_nonneg _ _

/-- Zero all coordinates outside an event. -/
def project (S : Finset V) (v : QState V) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun x => if x ∈ S then v x else 0

/-- The projected norm is the square root of the event probability. -/
theorem projected (S : Finset V) (v : QState V) :
    ‖project S v‖ = Real.sqrt (chance S v) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, chance]
  congr 1
  change ∑ x, ‖if x ∈ S then v x else (0:ℂ)‖^2 = _
  simp [BornProb, apply_ite norm]

/-- The norm on a fixed event is bounded by the total norm. -/
theorem subset_norm (S : Finset V) (v : QState V) :
    ‖project S v‖ ≤ Real.sqrt (nrmSq v) := by
  rw [projected]
  exact Real.sqrt_le_sqrt (chance_mono (Finset.subset_univ S) v)

/-- A comparison of amplitudes transfers to the full event, with no factor
for the number of successful computational basis outcomes. -/
theorem readout (S : Finset V) (v w : QState V) :
    Real.sqrt (chance S v) ≤ Real.sqrt (chance S w) + Real.sqrt (nrmSq (v-w)) := by
  rw [← projected, ← projected]
  have e : project S v = project S w + project S (v-w) := by
    ext x
    by_cases hx : x ∈ S <;> simp [project,hx]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add_right (subset_norm S (v-w)) _)

/-- Pointwise amplitude comparison is the singleton case. -/
theorem pointwise (x : V) (v w : QState V) :
    ‖v x‖ ≤ ‖w x‖ + Real.sqrt (nrmSq (v-w)) := by
  simpa [chance, BornProb, Real.sqrt_sq] using readout {x} v w

end Motion

end Qatlib.Papers.AdiabPower02.MainResults.Physical
