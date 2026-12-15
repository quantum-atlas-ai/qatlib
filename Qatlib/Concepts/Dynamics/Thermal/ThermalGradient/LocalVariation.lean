/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupCoreDefs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# One-sided thermal variations and local optimality

[ChenEtAl2023LocalMinima], Equation (2.3), Definitions 3 and 5, and Lemma D.1.
The caller supplies the finite-time thermal generators and their Taylor estimate.
-/

@[expose] public section

namespace Qatlib.Concepts.ThermalGradient.LocalVariation

open Qatlib.Foundations.PureStateMath

/-- Sum of the absolute timing coefficients. -/
def l1 {m : Nat} (α : Fin m → ℝ) : ℝ := ∑ a, |α a|

/-- Thermal variations are restricted to nonnegative time in every direction. -/
def ThermalFeasible {m : Nat} (α : Fin m → ℝ) : Prop := ∀ a, 0 ≤ α a

/-- The signed timing convention for unitary directions is represented by the supplied
tangent predicate. Thermal variations use `ThermalFeasible`. -/
def ApproxLocal {m : Nat} (feasible : (Fin m → ℝ) → Prop)
    (energy : (Fin m → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∃ radius > 0, ∀ α, feasible α → l1 α ≤ radius → energy 0 - ε * l1 α ≤ energy α

/-- The finite bath parameters and the corresponding Schrödinger generators. -/
structure ThermalSystem (d m : Nat) where
  inverseTemperature : ℝ
  timeScale : ℝ
  inverseTemperature_nonneg : 0 ≤ inverseTemperature
  timeScale_nonneg : 0 ≤ timeScale
  generator : Fin m → Operator d →ₗ[ℂ] Operator d

/-- The weighted generator in the exponential in Equation (2.3). -/
noncomputable def ThermalSystem.combined {d m : Nat} (system : ThermalSystem d m)
    (α : Fin m → ℝ) : Operator d →ₗ[ℂ] Operator d :=
  ∑ a, (α a : ℂ) • system.generator a

/-- Evolution by the exponential series of the combined generator. -/
noncomputable def ThermalSystem.evolve {d m : Nat} (system : ThermalSystem d m)
    (α : Fin m → ℝ) (ρ : Operator d) : Operator d :=
  ∑' k : Nat, (1 / (k.factorial : ℂ)) • ((⇑(system.combined α))^[k]) ρ

/-- Zero timings leave the state unchanged. -/
theorem ThermalSystem.evolve_zero {d m : Nat} (system : ThermalSystem d m) (ρ : Operator d) :
    system.evolve 0 ρ = ρ := by
  have generatorZero : system.combined 0 = 0 := by simp [ThermalSystem.combined]
  unfold ThermalSystem.evolve
  rw [generatorZero, tsum_eq_single 0]
  · simp
  · intro k hk
    cases k with
    | zero => contradiction
    | succ k => simp [Function.iterate_succ_apply']

/-- Real expectation of a finite operator against a density matrix. -/
noncomputable def expectation {d : Nat} (observable ρ : Operator d) : ℝ :=
  Complex.re (Matrix.trace (observable * ρ))

/-- Energy after a finite thermal perturbation with the prescribed timings. -/
noncomputable def ThermalSystem.energy {d m : Nat} (system : ThermalSystem d m)
    (h ρ : Operator d) (α : Fin m → ℝ) : ℝ := expectation h (system.evolve α ρ)

/-- Definition 3 for the thermal system, Hamiltonian and density matrix. -/
def ThermalSystem.IsApproxMin {d m : Nat} (system : ThermalSystem d m)
    (h ρ : Operator d) (ε : ℝ) : Prop := ApproxLocal ThermalFeasible (system.energy h ρ) ε

/-- The Schrödinger trace formula for an energy-gradient coordinate in Equation (2.5). -/
noncomputable def ThermalSystem.gradient {d m : Nat} (system : ThermalSystem d m)
    (h ρ : Operator d) (a : Fin m) : ℝ := expectation h (system.generator a ρ)

/-- One-sided Taylor lower estimate sufficient for the local minimum proof. -/
def TaylorLower {m : Nat} (energy : (Fin m → ℝ) → ℝ) (g : Fin m → ℝ) (c : ℝ) : Prop :=
  ∀ α, ThermalFeasible α →
    energy 0 + (∑ a, α a * g a) - c * (l1 α) ^ 2 ≤ energy α

/-- Lemma D.1 with an explicit quadratic remainder bound and strict gradient margin. -/
theorem approxLocal_of_small_negative_gradient {m : Nat} {energy : (Fin m → ℝ) → ℝ}
    {g : Fin m → ℝ} {c margin ε : ℝ} (hc : 0 ≤ c) (less : margin < ε)
    (gradientBound : ∀ a, -margin ≤ g a) (taylor : TaylorLower energy g c) :
    ApproxLocal ThermalFeasible energy ε := by
  have hc' : 0 < c + 1 := by linarith
  refine ⟨(ε - margin) / (c + 1), div_pos (sub_pos.mpr less) hc', ?_⟩
  intro α feasible small
  have mass_nonneg : 0 ≤ l1 α := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have gradientSum : -margin * l1 α ≤ ∑ a, α a * g a := by
    unfold l1
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [abs_of_nonneg (feasible a), mul_comm (-margin)]
    exact mul_le_mul_of_nonneg_left (gradientBound a) (feasible a)
  have scaled := (le_div_iff₀ hc').mp small
  have weighted := mul_le_mul_of_nonneg_right scaled mass_nonneg
  have rem := taylor α feasible
  nlinarith [sq_nonneg (l1 α)]

/-- The certified trace gradient and Taylor remainder imply a thermal minimum. -/
theorem ThermalSystem.isApproxMin_of_gradient {d m : Nat} (system : ThermalSystem d m)
    (h ρ : Operator d) {c margin ε : ℝ} (hc : 0 ≤ c) (less : margin < ε)
    (gradientBound : ∀ a, -margin ≤ system.gradient h ρ a)
    (taylor : TaylorLower (system.energy h ρ) (system.gradient h ρ) c) :
    system.IsApproxMin h ρ ε :=
  approxLocal_of_small_negative_gradient hc less gradientBound taylor

end Qatlib.Concepts.ThermalGradient.LocalVariation
