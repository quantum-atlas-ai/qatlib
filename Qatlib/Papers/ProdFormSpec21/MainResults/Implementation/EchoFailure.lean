/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An all-small-steps failure of a uniform bound at unit Hamiltonian norm

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace EchoFamily

variable {a r : ℕ}
variable {ρ : Fin D ≃ (Fin (size a + 1) → Bool)} {p q : Fin D}
open PhaseCircuit
open Filter
variable {C c : ℝ}


/-- For any positive step factor and any proposed error constant, every sufficiently
large register has an entire small-step interval of violations, for every possible
principal energy. The hypotheses used here do not bound the interaction strength at
each qubit. -/
theorem failure (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ a : ℕ in atTop, let ρ := Star.register (3*a)
    ∃ η : ℝ, 0 < η ∧ η ≤ c*spacing (size a)/count a ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ η →
      (∃! F, Effective (productStep δ (labelledLayers (term ρ) (groups a))) F δ) ∧
      ∀ F, ∀ hf : Effective (productStep δ (labelledLayers (term ρ) (groups a))) F δ, ∀ j,
        C*(count a:ℝ)^2*δ^2*max 1 (1/spacing (size a)^2) <
          |hf.1.eigenvalues j-level ρ (top ρ)| := by
  filter_upwards [exceeds hC,eventually_ge_atTop 3] with a h ha
  intro ρ
  have hp : 0 < a := by omega
  obtain ⟨η,hη,ht,hh⟩ := interval hp hc
  refine ⟨η,hη,ht,fun δ hδ hu => ⟨generator ρ ha hδ (hh δ hu),fun F hf j => ?_⟩⟩
  refine lt_of_lt_of_le ?_ (drift ρ ha hδ (hh δ hu) hf (hermitian_basis hf.1) j)
  have ht' := mul_lt_mul_of_pos_right h (sq_pos_of_pos hδ)
  rw [mul_assoc C 16,← energy_scale hp] at ht'
  linarith only [ht']

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
