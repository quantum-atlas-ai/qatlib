/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeWhole
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikePath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A separation for the actual spike cost

The quantum success event is measured at the final time on the
full bit space. The classical success event counts even a visit
to the optimum that is subsequently lost. The two budgets count
physical time and single-site proposals respectively.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Annealing Filter
open scoped Topology
variable {d : ℝ}

/-- The counterexample to the implication from classical failure
to quantum failure is an actual family of measurements. The quantum
run has a fixed positive field and a quartic physical duration.
The classical run is allowed any prescribed polynomial number of
one-bit proposals under a cooling schedule. -/
theorem separation (hd : 0 < d) (l : ∀ m, List (Choice (Fin (4*m)))) (a k : ℕ)
    (hc : ∀ m, Cooling (l m)) (hl : ∀ m, (l m).length ≤ a*m^k) :
    Tendsto (fun m : ℕ => readout (4*m) d (coefficient d*((4*m:ℕ):ℝ)^4))
      atTop (𝓝 1) ∧
    Tendsto (fun m => avg (fair (4*m)) (hit (step Spike.energy Annealing.flip)
      Spike.goal (l m))) atTop (𝓝 0) := by
  refine ⟨?_,Spike.polynomial_failure l a k hc hl⟩
  simpa only [readout_eq] using high_probability hd

/-- With the retained growing field the same separation holds for
a sixth-degree duration and every prescribed polynomial classical
proposal count. -/
theorem legacy_separation (l : ∀ m, List (Choice (Fin (4*m)))) (a k : ℕ)
    (hc : ∀ m, Cooling (l m)) (hl : ∀ m, (l m).length ≤ a*m^k) :
    Tendsto (fun m : ℕ => readout (4*m) ((((4*m:ℕ):ℝ)-1)/2)
      (coefficient 1*((4*m:ℕ):ℝ)^6)) atTop (𝓝 1) ∧
    Tendsto (fun m => avg (fair (4*m)) (hit (step Spike.energy Annealing.flip)
      Spike.goal (l m))) atTop (𝓝 0) := by
  refine ⟨?_,Spike.polynomial_failure l a k hc hl⟩
  simpa only [readout_eq] using legacy_probability

/-- The finite comparison also permits any independent finite
randomization of classical sites and temperatures. The starting bit
law is the same for each member of the mixture. -/
theorem finite_separation {Ω : Type} [Fintype Ω] {m M : ℕ} (hm : 0 < m) (hd : 0 < d)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    (l : Ω → List (Choice (Fin (4*m)))) (hc : ∀ ω, Cooling (l ω))
    (hl : ∀ ω, (l ω).length ≤ M) :
    1-1/((4*m:ℕ):ℝ) ≤ readout (4*m) d (coefficient d*((4*m:ℕ):ℝ)^4) ∧
    (∑ ω, p ω*avg (fair (4*m)) (hit (step Spike.energy Annealing.flip)
      Spike.goal (l ω))) ≤ 4*((M:ℝ)+1)*Spike.decay^m :=
  ⟨full_polynomial hm hd,Spike.mixture hm p hp ht l hc hl⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
