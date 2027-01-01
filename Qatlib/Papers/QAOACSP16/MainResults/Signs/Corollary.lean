/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Signs.Models
public import Qatlib.Papers.QAOACSP16.MainResults.Sampling.Nondegenerate

@[expose] public section

/-!
# Typical signed XOR and SAT instances

Use the full scope for every phase term and the full Boolean
predicate for evaluating the observed strings. The hypotheses
on arity, degree and the scalar threshold involve no algorithmic
success or expected-score premise.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Signs

open PredicateFour.CSPModel PredicateFour.FamilySupport Trial Selection Estimate
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {V : Type} [Fintype V] [DecidableEq V] {m k D : ℕ} {s : ℝ}
variable (H : Fin m → Finset V) (hm : 0 < m) (hn : ∀ i, (H i).Nonempty)
variable (hw : ∀ i, (H i).card = k)
variable (hd : ∀ v, (Finset.univ.filter fun i => v ∈ H i).card ≤ D)
variable (hk : 0 < k) (hD : 0 < D) (hs : 0 < s)
include hw hd hk hD hs

/-- Corollary 5 for independent uniform XOR signs. -/
theorem xor_typical (hl : slack k ≤ rate k (1/4) * Real.sqrt D) :
    1 - (32*(k:ℝ)^2 / rate k (1/4)^2)*((D:ℝ)^3/m) ≤
      eventMass (xorFamily m hm H).instanceLaw (fun ω =>
        1 - 1/s ≤ (shots ((xorSelection H hm hn).drive.cost ω) (angle k) (phaseAngle D)).probEvent
          (fun y => 1/2 + gap k D (1/4) ≤ satFraction ((xorFamily m hm H).instance ω)
            (answer (xorCheck H) ω (rounds_pos k D (1/4) s) y))) := by
  have h := with_mass (xorSelection H hm hn) (xor_implements H hm)
    (xorFamily_typical m hm H hn) (k := k) (D := D) (fun i => (hw i).le) hd hk hD
    (by norm_num : (0:ℝ) < 1/4)
    ((xorSelection H hm hn).mass_lower fun i => (xor_second H hm hn i).ge) hl s hs
  have he (ω : Fin (xorFamily m hm H).m → Bool) := xor_baseline H hm hn ω
  simp only [he] at h
  exact h

/-- Corollary 5 for independent uniform signs on SAT literals. -/
theorem sat_typical (hl : slack k ≤ rate k (1/(4:ℝ)^k) * Real.sqrt D) :
    1 - (32*(k:ℝ)^2 / rate k (1/(4:ℝ)^k)^2)*((D:ℝ)^3/m) ≤
      eventMass (ksatFamily m hm H).instanceLaw (fun ω =>
        1 - 1/s ≤ (shots ((satSelection H hm hn).drive.cost ω) (angle k) (phaseAngle D)).probEvent
          (fun y => 1 - 1/(2:ℝ)^k + gap k D (1/(4:ℝ)^k) ≤
            satFraction ((ksatFamily m hm H).instance ω)
              (answer (satCheck H) ω (rounds_pos k D (1/(4:ℝ)^k) s) y))) := by
  have h := with_mass (satSelection H hm hn) (sat_implements H hm)
    (ksatFamily_typical m hm H) (k := k) (D := D) (fun i => (hw i).le) hd hk hD
    (by positivity : (0:ℝ) < 1/(4:ℝ)^k)
    ((satSelection H hm hn).mass_lower fun i => by rw [sat_second H hm hn i,hw i]) hl s hs
  have he (ω : Fin (ksatFamily m hm H).m → V → Bool) := sat_baseline H hm hw ω
  simp only [he] at h
  exact h

end Qatlib.Papers.QAOACSP16.MainResults.Signs
