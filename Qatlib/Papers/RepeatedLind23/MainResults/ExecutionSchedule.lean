/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ExecutionCost
public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalGenerator

@[expose] public section

/-!
# Thermal bath implementation with the error charged to every location

The number of passes is chosen from the matched generator. Input data
may specify the actual Gibbs qubit at an arbitrary inverse temperature
for each label. The schedule exposes a local target for unitary simulation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Execution

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv

variable {D m : ℕ}

/-- The schedule reserves half of the target error for the RI approximation. -/
def count (hm : 0 < m) (G : GKSL D) (V : Fin m → Operator D) (ω : Fin m → ℝ)
    (t ε : ℝ) := Thermal.rounds t (Thermal.cost hm G V ω) (ε / 2)

/-- Exact system-bath pulse at the time and coupling of this run. -/
def pulse (M : Joint D) (τ : ℝ) := NormedSpace.exp (Collision.exponent M τ)

theorem pulse_unitary {M : Joint D} (hh : M.IsHermitian) (τ : ℝ) :
    pulse M τ ∈ Matrix.unitaryGroup _ ℂ := by
  rw [pulse, Collision.exponent, ← neg_mul]
  exact hermitian_exp_mem_unitaryGroup M hh τ

theorem baths_hermitian (G : GKSL D) (V : Fin m → Operator D) (ω : Fin m → ℝ)
    (t : ℝ) (n : ℕ) (i : Fin m) : (Thermal.baths G.ham V ω t n i).IsHermitian :=
  Thermal.joint_hermitian (Thermal.share_hermitian G.hamHermitian m) _ _ _

/-- Any local simulation reaching its per-location operator tolerance can
be inserted into the same circuit, with actual synthesized qubit words. -/
theorem schedule {G : GKSL D} {V : Fin m → Operator D} {p : Fin m → ℝ}
    (hm : 0 < m) (h : Thermal.Matches G V p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Fin m → ℝ) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    let n := count hm G V ω t ε
    let M := Thermal.baths G.ham V ω t n
    0 < n ∧ ((m*n : ℕ) : ℝ) < m * (max t (t ^ 2 * Thermal.cost hm G V ω / (ε/2)) + 1) ∧
    ∀ U : Fin m → Joint D, (∀ i, U i ∈ Matrix.unitaryGroup _ ℂ) →
      (∀ i, ‖pulse (M i) (t/n) - U i‖ ≤ tolerance m n ε / 2) → Executes G U p n t ε := by
  obtain ⟨hn,hc,_,hk⟩ := Thermal.schedule hm h hp ω ht (half_pos he)
  refine ⟨hn,hk,?_⟩
  intro U hu ha
  exact implement G hm hn ht.le he (baths_hermitian G V ω t _) hu hp hc ha

/-- From Hamiltonians and temperatures to a finite implementation in the
model with exact joint pulses, charging the preparation precision. -/
theorem gibbs_run {H : Operator D} (hh : H.IsHermitian) (hm : 0 < m)
    (V : Fin m → Operator D) (ω β : Fin m → ℝ) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    let p := fun i => Thermal.ground (β i)
    ∃ G : GKSL D, G.ham = H ∧ Thermal.Matches G V p ∧
      let n := count hm G V ω t ε
      let M := Thermal.baths H V ω t n
      0 < n ∧ Executes G (fun i => pulse (M i) (t/n)) p n t ε := by
  let p := fun i => Thermal.ground (β i)
  have hp (i) : 0 ≤ p i ∧ p i ≤ 1 :=
    ⟨(Thermal.ground_range _).1.le,(Thermal.ground_range _).2.le⟩
  obtain ⟨G,rfl,h⟩ := Thermal.realize hh V hp
  obtain ⟨hn,_,ha⟩ := schedule hm h hp ω ht he
  refine ⟨G,rfl,h,hn,ha _ (fun i => pulse_unitary (baths_hermitian G V ω t _ i) _) ?_⟩
  intro i
  rw [sub_self, norm_zero]
  exact (half_pos (tolerance_pos hm hn he)).le

end Qatlib.Papers.RepeatedLind23.MainResults.Execution
