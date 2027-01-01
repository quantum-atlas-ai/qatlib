/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SuzukiRounding
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers

@[expose] public section

/-!
# Even-order compiled words with their physical norm and cost

Level zero is the symmetric order-two product. Level `k` uses order
`2(k+1)` and `2·5^k` sweeps. The recursive order condition is the one
proved by the public Suzuki implementation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki

variable {D L : ℕ}

/-- Skew-Hermitian terms, without the time already paid in the word. -/
def generators (H : Fin L → Joint D) : List (Joint D) :=
  List.ofFn fun j => (-Complex.I) • H j

theorem skew {H : Fin L → Joint D} (hh : ∀ j, (H j).IsHermitian) :
    ∀ A ∈ generators H, Aᴴ = -A := by
  intro A ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  rw [Matrix.conjTranspose_smul, (hh i).eq]
  simp

theorem generator_sum (H : Fin L → Joint D) :
    (generators H).sum = (-Complex.I) • ∑ i, H i := by
  rw [generators, List.sum_ofFn, Finset.smul_sum]

theorem generator_mass (H : Fin L → Joint D) :
    suzukiMass (generators H) = ∑ i, ‖H i‖ := by
  simp [suzukiMass,generators,List.map_ofFn,List.sum_ofFn,norm_smul]

theorem word_target (H : Fin L → Joint D) (τ : ℝ) :
    NormedSpace.exp (τ • (generators H).sum) = pulse (∑ i, H i) τ := by
  rw [generator_sum, pulse, Collision.exponent]
  have hs (M : Joint D) : τ • M = (τ : ℂ) • M :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  rw [hs, smul_smul, mul_neg, mul_comm (τ : ℂ)]

/-- The argument of the public exponential remainder on one collision. -/
def mass (H : Fin L → Joint D) (k : ℕ) (τ : ℝ) :=
  ((3 : ℝ) ^ k * (∑ j, ‖H j‖) + ‖∑ j, H j‖) * |τ|

theorem mass_nonneg (H : Fin L → Joint D) (k : ℕ) (τ : ℝ) :
    0 ≤ mass H k τ := by unfold mass; positivity

/-- Use the rounded local order bound and the actual generator list. -/
def suzukiWord (H : Fin L → Joint D) (k : ℕ) (τ δ : ℝ) :=
  recursiveSuzukiWord (generators H) k τ (subdivisions (2*k+2) (mass H k τ) δ)

theorem suzuki_spec {H : Fin L → Joint D} (hh : ∀ j, (H j).IsHermitian)
    (k : ℕ) (τ : ℝ) {δ : ℝ} (hd : 0 < δ) :
    let r := subdivisions (2*k+2) (mass H k τ) δ
    let W := suzukiWord H k τ δ
    W.prod ∈ Matrix.unitaryGroup _ ℂ ∧ W.length = L * suzukiStages (k+1) * r ∧
    ‖pulse (∑ i, H i) τ - W.prod‖ ≤ δ / 2 ∧
    0 < r ∧ (r : ℝ) ≤ threshold (2*k+2) (mass H k τ) δ + 1 := by
  let r := subdivisions (2*k+2) (mass H k τ) δ
  obtain ⟨hr,hl,he⟩ := rounded_bound (by omega : 0 < 2*k+2) (mass_nonneg H k τ) hd
  obtain ⟨hu,hw,hb⟩ := recursive_suzuki_actual_simulation_and_cost _
    (generators H) k r τ (skew hh) hr
  refine ⟨hu,hw.trans ?_,?_,hr,hl⟩
  · rw [generators, List.length_ofFn, suzukiStages, Nat.add_sub_cancel]
    ring
  · rw [norm_sub_rev, ← word_target]
    refine hb.trans ?_
    unfold recursiveSuzukiError
    simp only [generator_mass, generator_sum, norm_smul, norm_neg, Complex.norm_I, one_mul,
      abs_div, Nat.abs_cast, ← mul_div_assoc]
    exact he

end Qatlib.Papers.RepeatedLind23.MainResults.ProductFormula
