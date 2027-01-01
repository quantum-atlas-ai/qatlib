/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Procedure
public import Qatlib.Papers.QAOACSP16.MainResults.Pauli.Typical
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The original Pauli operator with real coefficients

The geometry is fixed, while the independent weights range
over a real interval. All statements about Hermiticity, the
trace and the energy below refer to this real input operator.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights

open Matrix Pauli Grid Quadratic
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The fixed Pauli words of a traceless Hamiltonian. -/
structure Hamiltonian (V : Type) [Fintype V] (m : ℕ) where
  /-- Each local symbol is one of I,X,Y,Z. -/
  symbol : Fin m → V → Fin 4
  /-- The source expansion contains distinct words. -/
  distinct : Function.Injective symbol
  /-- There is no identity-only term. -/
  active : ∀ i, (sites (symbol i)).Nonempty

namespace Hamiltonian

variable {V : Type} [Fintype V] {m k d : ℕ} (H : Hamiltonian V m)

/-- Actual Hermitian matrix on the physical register. -/
def operator (w : Fin m → ℝ) :=
  ∑ i, (w i : ℂ) • word (H.symbol i)

/-- For the matrix identities, freeze one coefficient vector at
a time. The statistical input law is introduced separately. -/
private def fixed (w : Fin m → ℝ) : Model V Unit m where
  symbol := H.symbol
  active := H.active
  distinct := H.distinct
  law _ := {prob := fun _ => 1,nonneg := fun _ => zero_le_one,sum_one := by simp}
  weight i _ := w i

/-- Classical terms for maximizing the negative product-state energy. -/
def terms : Terms (V × Bool) m where
  support i := support (H.symbol i)
  active i := nonempty _ (H.active i)
  scale i := -radius ^ (sites (H.symbol i)).card
  bounded i := by
    rw [abs_neg,abs_of_nonneg (pow_nonneg radius_pos.1.le _)]
    exact pow_le_one₀ radius_pos.1.le radius_pos.2.le

/-- The negative orientation and the attenuation count are
combinatorial data on the word. -/
def pattern : Pattern m where
  orientation _ := false
  degree i := (sites (H.symbol i)).card

/-- Each grid score can be compared in integer arithmetic. -/
theorem encodes (hw : ∀ i, (sites (H.symbol i)).card ≤ k) :
    describes H.pattern k H.terms := by
  intro i
  exact ⟨hw i,by simp [terms,pattern]⟩

/-- At most 2k bits enter any encoded term. -/
theorem arity (hw : ∀ i, (sites (H.symbol i)).card ≤ k) (i : Fin m) :
    (H.terms.support i).card ≤ 2*k :=
  (width _).trans (Nat.mul_le_mul_left _ (hw i))

/-- Every instance of the true operator is Hermitian. -/
theorem hermitian (w : Fin m → ℝ) : (H.operator w).IsHermitian :=
  (H.fixed w).hermitian (fun _ => ())

variable [DecidableEq V]

/-- The classical incidence degree never exceeds the qubit incidence degree. -/
theorem degree (hd : ∀ j, (Finset.univ.filter fun i => j ∈ sites (H.symbol i)).card ≤ d)
    (x : V × Bool) :
    (Finset.univ.filter fun i => x ∈ H.terms.support i).card ≤ d := by
  exact (H.fixed fun _ => 0).degree hd x

/-- Each actual operator has trace zero. -/
theorem trace (w : Fin m → ℝ) : (H.operator w).trace = 0 :=
  (H.fixed w).trace_zero (fun _ => ())

/-- Energy of the normalized output product state on the true matrix. -/
def energy (w : Fin m → ℝ) (x : V × Bool → Bool) :=
  (star (state x) ⬝ᵥ H.operator w *ᵥ state x).re

/-- The energy identity is valid for all real input weights. -/
theorem energy_eq (w : Fin m → ℝ) (x : V × Bool → Bool) :
    H.energy w x = -H.terms.value w x := by
  have he : (H.fixed w).drive.cost (fun _ => ()) x = H.terms.value w x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [fixed,Model.drive,terms]
    ring
  have ha : star (state x) ⬝ᵥ H.operator w *ᵥ state x =
      ↑(-((H.fixed w).drive.cost (fun _ => ()) x)) := (H.fixed w).energy _ _
  rw [energy,ha,Complex.ofReal_re,he]

/-- Every decoded product state witnesses an upper bound on
the least eigenvalue of the original real-weight matrix. -/
theorem ground_upper (w : Fin m → ℝ) (x : V × Bool → Bool) :
    ground (H.operator w) ≤ H.energy w x := ground_le _ (state_unit x)

end Hamiltonian

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights
