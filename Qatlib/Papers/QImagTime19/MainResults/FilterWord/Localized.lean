/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterWord.Readout
public import Qatlib.Papers.QImagTime19.MainResults.FilterWord.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A high-temperature local test with no prefix data oracle
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterWord

open Matrix Finset LocalSupport LocalFilter FilterScale
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Laws Weak Away)
open Qatlib.Papers.QImagTime19.MainResults.OrderedFilters (run ratio)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op Local mean overlap)

variable {N L : ℕ} {S : Finset (Fin N)} {s : Fin L → Finset (Fin N)}
  {H : Fin L → Op N} {A : Op N} {D : Finset (Option (Fin L))}
  {ψ : State (Bits N)} {τ : ℝ}

theorem laws_of_filters (hs : ∀ i, Supported (s i) (H i)) (ha : Supported S A)
    (hH : ∀ i, ‖H i‖ ≤ 1) (hA : ‖A‖ ≤ 1) (ht : |τ| ≤ 1/2)
    (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ) :
    Laws (updates L) (overlap (supports S s) (updates L)) (size τ)
      (ratio (perturb H τ A) (mean ψ) (order (List.finRange L))) :=
  FilterSupport.laws hψ hp (distinct L) complete (local_action hs ha τ)
    (additive H τ A) (norm_action hH hA ht) (nonneg τ)
    (fun _ hD => denominator H τ A hψ hD _)

/-- If at most v time labels overlap any one local filter,
a step size bounded by 1/(192v) suffices. Keeping all interactions
up to distance d changes the expected value of a norm-one test on S
by at most 2^(|S|+1-d), independently of the other qubits. -/
theorem localized {v d : ℕ} (hv : 0 < v) (ht : 192*v*|τ| ≤ 1)
    (hs : ∀ i, Supported (s i) (H i)) (ha : Supported S A)
    (hH : ∀ i, ‖H i‖ ≤ 1) (hA : ‖A‖ ≤ 1)
    (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ)
    (hm : ∀ i, (overlap (supports S s) (updates L) (some i)).card ≤ v)
    (hr : (overlap (supports S s) (updates L) none).card ≤ v*S.card)
    (hd : Away (overlap (supports S s) (updates L)) D d {none}) :
    2^d * ‖mean (path H τ (List.finRange L) ψ) A -
      mean (path (keep H (updates L \ D)) τ (List.finRange L) ψ) A‖ ≤ 2*2^S.card := by
  have ht' : |τ| ≤ 1/2 := by
    have hu : 1 ≤ (v:ℝ) := by exact_mod_cast hv
    linarith only [ht,mul_le_mul_of_nonneg_right hu (abs_nonneg τ)]
  have hw : 32*v*(6*|τ|) ≤ 1 := by linarith only [ht]
  have hn : Weak (updates L) (overlap (supports S s) (updates L)) (size τ) (6*|τ|) := by
    apply FilterDeletion.weak_of_degree hv (by positivity) hw _ (nonneg τ)
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact le_rfl
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact hm j
  have hl := FilterDeletion.local_error hn (laws_of_filters hs ha hH hA ht' hψ hp)
    (Subset.refl _) (not_update L) hd (show size (L:=L) τ none ≤ 1 from le_rfl) hr hw
  rw [readout H τ A hψ (Subset.refl _),keep_all,readout H τ A hψ sdiff_subset] at hl
  exact hl

end Qatlib.Papers.QImagTime19.MainResults.FilterWord
