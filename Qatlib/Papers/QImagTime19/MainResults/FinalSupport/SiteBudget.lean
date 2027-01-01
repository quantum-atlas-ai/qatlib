/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SeparationScale
import Qatlib.Papers.QImagTime19.MainResults.LayerGeometry

@[expose] public section

/-!
# At most a bounded number of sites fail the one-qubit test

This consequence of arXiv:1901.07653v3, Equation (24), uses the
specified pure state only. For Equation (38) the state to which the
bound is applied is the terminal normalized Trotter state. The budget
depends on dimension, correlation length and tolerance only. It makes
no reference to the number, order or spatial density of the terms.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport.EntryProduct
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport.SeparationScale

/-- Integer lattice budget for all sites failing the test. -/
def budget (d : ℕ) (C η : ℝ) : ℕ :=
  (SeparationScale.count C η - 1) * (2 * ⌊distance C η⌋₊ + 1) ^ d

variable {N d : ℕ} {p : Fin N ↪ (Fin d → ℤ)} {ψ : State (Bits N)} {C η v : ℝ}

private theorem enlarge_separated {S : Finset (Fin N)} (hs : Separated p v S)
    {i : Fin N} (hi : i ∉ neighborhood p S v) : Separated p v (insert i S) := by
  have hh (j : Fin N) (hj : j ∈ S) : v ≤ (manhattan (p i) (p j) : ℝ) :=
    le_of_not_ge fun he => hi (mem_neighborhood.mpr ⟨j,hj,he⟩)
  intro a ha₀ b hb₀ hab
  rcases Finset.mem_insert.mp ha₀ with rfl | ha <;> rcases Finset.mem_insert.mp hb₀ with rfl | hb
  · exact (hab rfl).elim
  · rw [LayerGeometry.symmetric]
    exact hh b hb
  · exact hh a ha
  · exact hs a ha b hb hab

/-- A maximal separated subset covers the original set by lattice
balls of the chosen radius. -/
theorem covering (p : Fin N ↪ (Fin d → ℤ)) (hv : 0 ≤ v) (A : Finset (Fin N)) :
    ∃ S ⊆ A, Separated p v S ∧ A ⊆ neighborhood p S v := by
  classical
  let sets := A.powerset.filter (Separated p v)
  have hm (S : Finset (Fin N)) : S ∈ sets ↔ S ⊆ A ∧ Separated p v S := by
    simp only [sets,Finset.mem_filter,Finset.mem_powerset]
  have hn : sets.Nonempty :=
    ⟨∅,(hm _).mpr ⟨Finset.empty_subset _,by simp [Separated]⟩⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image sets Finset.card hn
  obtain ⟨hs,he⟩ := (hm _).mp hS
  refine ⟨S,hs,he,?_⟩
  intro i hi
  by_contra h
  have hx : i ∉ S := fun hm => h (subset_neighborhood p S hv hm)
  have hb := hmax (insert i S) ((hm _).mpr
    ⟨Finset.insert_subset hi hs,enlarge_separated he h⟩)
  rw [Finset.card_insert_of_notMem hx] at hb
  omega

/-- An explicit, system-size-independent bound on the number of
exceptions in any prescribed subset of the physical sites. -/
theorem exceptions (hC : 0 < C) (hη : 0 < η) (ht : η ≤ 1)
    (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ) (A : Finset (Fin N)) :
    ∃ E ⊆ A, E.card ≤ budget d C η ∧ ∀ i ∈ A, i ∉ E → PureEnough η ψ i := by
  classical
  let E := A.filter (fun i => ¬ PureEnough η ψ i)
  obtain ⟨S,hs,he,hcov⟩ := covering p (SeparationScale.nonneg (η := η) hC) E
  have hb := SeparationScale.small hC hη ht hψ hc he
    (fun _ hi => (Finset.mem_filter.mp (hs hi)).2)
  refine ⟨E,Finset.filter_subset _ _,?_,?_⟩
  · exact (Finset.card_le_card hcov).trans ((neighborhood_card _ _ _).trans
      (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hb)))
  · exact fun _ hi h => by_contra fun hn => h (Finset.mem_filter.mpr ⟨hi,hn⟩)

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
