/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.MarginalControl
public import Qatlib.Papers.QImagTime19.MainResults.TwoSiteTrajectory
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# No one-site gate realizes the two-site update

For the instance in `TwoSiteTrajectory`, each single-site Z expectation
changes by 7/25. Any gate on at most one site misses one of the two
tests. The reduced-state and global lower bounds hold for all choices
of the gate and of the site, without restricting its parameterization.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TwoSiteReadout

open Matrix
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
open Qatlib.Papers.QImagTime19.MainResults.MarginalControl
open Qatlib.Papers.QImagTime19.MainResults.TwoSiteTerm
open Qatlib.Papers.QImagTime19.MainResults.TwoSiteTrajectory

variable {N : ℕ}

/-- The sign returned by a measurement in the computational basis. -/
def sign (b : Bool) : ℂ := if b then -1 else 1

/-- Test one specified physical site. -/
def Z (i : Fin N) : Matrix (Bits N) (Bits N) ℂ :=
  Matrix.diagonal fun x => sign (x i)

private theorem insert_diagonal {ι E D : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq D]
    (e : ι ≃ E × D) (f : D → ℂ) :
    lift e (Matrix.diagonal f) = Matrix.diagonal fun x => f (e x).2 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [lift]
  · simp only [lift, Matrix.of_apply, Matrix.diagonal_apply, ite_eq_right_iff, h, ↓reduceIte]
    intro h₁ h₂
    exact (h (e.injective (Prod.ext h₁ h₂))).elim

/-- A local unitary leaves the expectation of every omitted site unchanged. -/
theorem unchanged {S : Finset (Fin N)} {U : Matrix (Bits N) (Bits N) ℂ}
    (hu : LocalUnitary (splitSites S) U) {i : Fin N} (hi : i ∉ S) (ψ : State (Bits N)) :
    inner ℂ (act U ψ) (act (Z i) (act U ψ)) = inner ℂ ψ (act (Z i) ψ) := by
  obtain ⟨V,hV,rfl⟩ := hu
  let e := splitSites S
  let f (x : {j // j ∉ S} → Bool) := sign (x ⟨i,hi⟩)
  have hz : Z i = FilterIdentity.exterior e (Matrix.diagonal f) :=
    (insert_diagonal (e.trans (Equiv.prodComm _ _)) f).symm
  have he : Commute (Z i) (lift e V) := by
    rw [hz]
    exact FilterIdentity.disjoint _ _ _
  have h := Matrix.mem_unitaryGroup_iff'.mp (lift_unitary e hV)
  rw [Matrix.star_eq_conjTranspose] at h
  rw [FilterIdentity.move, ← act_mul (Z i), he.eq, ← act_mul, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The one-site Z test is admissible for the marginal trace distance. -/
theorem statistic (i : Fin N) (ψ φ : State (Bits N)) :
    ‖inner ℂ ψ (act (Z i) ψ) - inner ℂ φ (act (Z i) φ)‖ ≤
      traceDist (marginal {i} ψ) (marginal {i} φ) := by
  let S : Finset (Fin N) := {i}
  let f (x : S → Bool) := sign (x ⟨i,Finset.mem_singleton_self _⟩)
  have h : Matrix.diagonal f ∈ Matrix.unitaryGroup (S → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext x y
    by_cases h : x = y
    · subst y
      cases hx : x ⟨i,Finset.mem_singleton_self _⟩ <;> simp [f, sign, hx]
    · simp [h]
  have hz : lift (splitSites S) (Matrix.diagonal f) = Z i :=
    insert_diagonal (splitSites S) f
  have hv := region_ge S ψ φ h
  rwa [hz] at hv

/-- Expectations before and after the single normalized Trotter factor. -/
theorem expectations (i : Fin 2) :
    inner ℂ initial (act (Z i) initial) = 0 ∧
      inner ℂ finalState (act (Z i) finalState) = 7/25 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, TwoSiteTerm.sum]
  fin_cases i <;> norm_num [act, Z, Matrix.mulVec_diagonal, point, sign, initial,
    finalState, digit]

/-- Simultaneous obstruction to Equations (26) and (38) for one update
allowed to act on at most one original site. -/
theorem omitted {S : Finset (Fin 2)} (hs : S.card ≤ 1) {U : Matrix Register Register ℂ}
    (hu : LocalUnitary (splitSites S) U) :
    7 / 50 ≤ ‖path 1 - act U initial‖ ∧
    ∃ i : Fin 2, 7 / 25 ≤ traceDist (marginal {i} (path 1)) (marginal {i} (act U initial)) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Finset (Fin 2)).card by simpa using hs)
  rw [evolved]
  have h := statistic i finalState (act U initial)
  rw [unchanged hu hi, (expectations i).1, (expectations i).2, sub_zero] at h
  norm_num at h
  refine ⟨?_,i,h⟩
  have hn : ‖act U initial‖ = 1 := by
    obtain ⟨V,hV,rfl⟩ := hu
    rw [norm_act_unitary (lift_unitary _ hV), initial_norm]
  linarith [region_le {i} final_norm hn]

end Qatlib.Papers.QImagTime19.MainResults.TwoSiteReadout
