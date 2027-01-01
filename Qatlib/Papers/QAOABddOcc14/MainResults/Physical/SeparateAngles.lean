/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.LayerBudget
public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.State

@[expose] public section

/-!
# Independent clause angles as an extension of the level-one ansatz
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Physical

variable {n : ℕ}

open Qatlib.Papers.QAOABddOcc14.LayerBudget

variable (A : E3Instance n)

/-- Use one parameter per present equation. Values at absent triples
are ignored by the phase circuit. -/
def varied (θ : Triple n → ℝ) (x : Basis n) :=
  ∏ p ∈ presentTriples A, clausePhase A (θ p) x p

/-- The local gates have unit norm for every independent assignment. -/
theorem varied_norm (θ : Triple n → ℝ) (x : Basis n) :
    Complex.normSq (varied A θ x) = 1 := by
  rw [varied,map_prod]
  apply Finset.prod_eq_one
  intro p _
  rw [Complex.normSq_eq_norm_sq]
  simp [clausePhase,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

/-- The independently controlled phase layer followed by the same mixer. -/
def independentAmp (θ : Triple n → ℝ) (β : ℝ) (x : Basis n) :=
  ∑ y : Basis n, mixAmp β x y * (varied A θ y * plusAmp n)

/-- The enlarged family remains a normalized quantum experiment. -/
theorem independent_norm (θ : Triple n → ℝ) (β : ℝ) :
    (∑ x, Complex.normSq (independentAmp A θ β x)) = 1 := by
  unfold independentAmp
  rw [normPreserved _ (mixOrth β)]
  simp_rw [map_mul,varied_norm,one_mul]
  have hz := normPreserved (fun x y : Basis n => mixAmp β x y)
    (mixOrth β) (fun y => phaseAmp A 0 y * plusAmp n)
  simp_rw [map_mul,phaseNorm,one_mul] at hz
  rw [← hz]
  simpa only [measWeight,qaoaAmp,mul_assoc] using qaoaNormalized A 0 β

/-- The shared-angle preparation occurs exactly on the diagonal. -/
theorem embed (γ β : ℝ) : independentAmp A (fun _ => γ) β = qaoaAmp A γ β := by
  funext x
  simp only [independentAmp,varied,phase_layer_amp,qaoaAmp,mul_assoc]

/-- Every achievable mean in the original family occurs in the larger
one. Section IV's inclusion does not imply strict improvement. -/
theorem enlarged (β : ℝ) : Set.range (fun γ => qaoaExp A γ β) ⊆
    Set.range (fun θ => ∑ x, Complex.normSq (independentAmp A θ β x) * A.objectiveValue x) := by
  rintro _ ⟨γ,rfl⟩
  exact ⟨fun _ => γ,by simp only [embed,qaoaExp,measWeight]⟩

end Qatlib.Papers.QAOABddOcc14.MainResults.Physical
