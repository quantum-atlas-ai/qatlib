/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Generalized.Return
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rescaling arbitrary bounded coefficients

A single deterministic change of the phase angle accounts
for rescaling every preparation coefficient by the same factor.
The output probability of every individual string is preserved.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Generalized

open Readout Trial
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOAOrig14.MainResults

variable {V P : Type} [Fintype P] {m : ℕ} (A : Drive V P m) (B : ℝ)

/-- Normalize a uniform amplitude bound B to 1/2. -/
def normalize : Drive V P m :=
  { A with amplitude := fun i p => A.amplitude i p / (2*B) }

/-- The preparation amplitudes are bounded after normalization. -/
theorem normalized_bound (hB : 0 < B) (hb : ∀ i p, |A.amplitude i p| ≤ B) :
    (normalize A B).bounded := by
  intro i p
  change |A.amplitude i p / (2*B)| ≤ 1/2
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*B),div_le_iff₀ (by positivity)]
  linarith [hb i p]

/-- Each normalized mean still vanishes. -/
theorem normalized_center (hc : A.centered) : (normalize A B).centered := by
  intro i
  simp only [normalize,FinDist.expect,← mul_div_assoc,← Finset.sum_div]
  change (A.law i).expect (A.amplitude i) / (2*B) = 0
  rw [hc i,zero_div]

/-- Normalized variance, including the scale factor. -/
theorem normalized_mass : mass (normalize A B) = mass A / (2*B)^2 := by
  simp only [mass,Drive.second,normalize,FinDist.expect,div_pow,← mul_div_assoc,
    ← Finset.sum_div]

/-- Cost of each observed assignment after normalization. -/
theorem normalized_cost (ω : Fin m → P) (z : V → Bool) :
    (normalize A B).cost ω z = A.cost ω z / (2*B) := by
  simp only [Drive.cost,normalize,div_mul_eq_mul_div,← Finset.sum_div]

variable [Fintype V] [DecidableEq V]

/-- Rescaling and adding a constant preserve the entire distribution
when the phase angle is rescaled accordingly. -/
theorem rescale (c : (V → Bool) → ℝ) (a b β γ : ℝ) :
    shots (fun z => a*c z + b) β γ = shots c β (a*γ) := by
  have hp (z : V → Bool) : Readout.law (fun x => a*c x + b) β γ z =
      Readout.law c β (a*γ) z := by
    have he := affine_cost (OneStep.single β) (OneStep.single γ) c
      (fun x => if x = z then 1 else 0) a b
    rw [expectation_born,expectation_born] at he
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
    exact Complex.ofReal_inj.mp he
  unfold shots
  congr 1
  funext z
  exact hp z

/-- The original real cost at phase angle γ/(2B) has exactly
the prescribed normalized output distribution. -/
theorem normalized_shots (ω : Fin m → P) (β γ : ℝ) :
    shots ((normalize A B).cost ω) β γ = shots (A.cost ω) β (γ/(2*B)) := by
  have h : (normalize A B).cost ω = fun z => (1/(2*B))*A.cost ω z + 0 := by
    funext z
    rw [normalized_cost]
    ring
  rw [h,rescale,show 1/(2*B)*γ = γ/(2*B) by ring]

end Qatlib.Papers.QAOACSP16.MainResults.Generalized
