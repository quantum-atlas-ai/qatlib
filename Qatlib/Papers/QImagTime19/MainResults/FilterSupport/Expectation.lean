/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterSupport.Factor

@[expose] public section

/-!
# Multiplicativity of product expectations on separated filter components
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterSupport

open Matrix Finset LocalSupport LocalFilter
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Laws active neighbors)
open Qatlib.Papers.QImagTime19.MainResults.OrderedFilters (run ratio)

variable {ι : Type} [DecidableEq ι] {N : ℕ} {S T : Finset (Fin N)}
  {P D U : Finset ι} {γ : List ι} {s : ι → Finset (Fin N)}
  {ψ : State (Bits N)}
variable {V : ι → Op N → Op N} {i : ι}

/-- A test on the normalized product input. -/
def mean (ψ : State (Bits N)) (A : Op N) := inner ℂ ψ (act A ψ)

theorem mean_add (ψ : State (Bits N)) (A B : Op N) :
    mean ψ (A+B) = mean ψ A + mean ψ B := by
  simp [mean,act,Matrix.add_mulVec]

theorem mean_one (hψ : ‖ψ‖ = 1) : mean ψ 1 = 1 := by
  rw [mean,act_one,inner_self_eq_norm_sq_to_K,hψ]
  norm_num

theorem mean_bound (hψ : ‖ψ‖ = 1) (A : Op N) : ‖mean ψ A‖ ≤ ‖A‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hψ,one_mul]
  have h : ‖act A ψ‖ ≤ ‖A‖ * ‖ψ‖ := Matrix.l2_opNorm_mulVec _ _
  rwa [hψ,mul_one] at h

theorem mean_mul (hψ : ‖ψ‖ = 1) (hprod : ProductClustering.Product ψ)
    {A B : Op N} (ha : Supported S A) (hb : Supported T B) (hd : Disjoint S T) :
    mean ψ (A*B) = mean ψ A * mean ψ B := by
  obtain ⟨X,rfl⟩ := ha
  obtain ⟨Y,rfl⟩ := BackwardTest.as_exterior hd.symm hb
  obtain ⟨x,y,hxy⟩ := ProductClustering.across hprod S
  exact sub_eq_zero.mp (ProductClustering.separated _ hψ hxy X Y)

/-- A disconnected group of updates cancels between the numerator
and the normalizing factor, even for an entangled intermediate state. -/
theorem separate (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ)
    (hv : ∀ i, Local (s i) (V i)) (hD : D ⊆ U) (hd : Disjoint P D)
    (he : active (overlap s U) P D = ∅) (γ : List ι) :
    mean ψ (run V P D γ) = mean ψ (run V P ∅ γ)*mean ψ (run V ∅ D γ) := by
  have hst := disjoint_wires hD he
  have h₁ : ∀ i ∈ P, s i ⊆ wires s P := fun _ hi => subset_wires _ hi
  have h₂ : ∀ i ∈ D, s i ⊆ wires s D := fun _ hi => subset_wires _ hi
  rw [factor hv hd h₁ h₂ hst]
  exact mean_mul hψ hp (run_support hv h₁ (by simp) γ) (run_support hv (by simp) h₂ γ) hst

/-- The abstract perturbation hypotheses reduced to local operator
identities, norm bounds and nonvanishing of physical trajectories. -/
theorem laws {w : ι → ℝ} (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ)
    (hg : γ.Nodup) (hall : ∀ i, i ∈ γ) (hl : ∀ i, Local (s i) (V i))
    (ha : ∀ j x y, V j (x+y) = V j x + V j y)
    (hv : ∀ i x, ‖V i x‖ ≤ w i * ‖x‖) (hn : ∀ i, 0 ≤ w i)
    (hz : ∀ D ⊆ U, mean ψ (run V ∅ D γ) ≠ 0) :
    Laws U (overlap s U) w (ratio V (mean ψ) γ) :=
  OrderedFilters.laws hg hall ha hv hn (mean_add ψ) (mean_bound hψ)
    (mean_one hψ) hz (fun _ _ hu hd he => separate hψ hp hl hu hd he γ)

end Qatlib.Papers.QImagTime19.MainResults.FilterSupport
