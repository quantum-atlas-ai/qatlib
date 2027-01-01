/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Canonical
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Initial level cutoffs and local energy norms
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {M : ℕ} {x p : Fin M → Operator D}

/-- Twice the one-mode oscillator energy along the given
coordinate. Its eigenvalue at local occupation n is 2n+1. -/
def twiceEnergy (x p : Fin M → Operator D) (i : Fin M) :=
  x i*x i + p i*p i

/-- Finite low-occupation expansion in joint orthonormal local
oscillator eigenstates. A projected state may have norm below
one, so normalization is not built into this predicate. -/
def Low (x p : Fin M → Operator D) (m : ℕ) (v : D) :=
  ∃ (n : ℕ) (e : Fin n → D) (a : Fin n → ℂ) (ν : Fin n → Fin M → ℕ),
    Orthonormal ℂ e ∧ (∀ j i, ν j i ≤ m) ∧
    (∀ j i, twiceEnergy x p i (e j) = ((2*(ν j i:ℝ)+1:ℝ):ℂ) • e j) ∧
    v = ∑ j, a j • e j

/-- Pythagoras for a finite orthonormal expansion on the dense
domain in its inherited physical norm. -/
theorem expansion_norm {n : ℕ} {e : Fin n → D} (he : Orthonormal ℂ e) (a : Fin n → ℂ) :
    ‖∑ j, a j • e j‖^2 = ∑ j, ‖a j‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),he.inner_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  rfl

/-- A local occupation cutoff controls the norm of each local
energy on the entire superposition, with no factor for the
number of populated basis elements. -/
theorem Low.energy {v : D} {m : ℕ} (h : Low x p m v) (hv : ‖v‖ ≤ 1) (i : Fin M) :
    ‖twiceEnergy x p i v‖ ≤ 2*(m:ℝ)+1 := by
  obtain ⟨n,e,a,ν,he,hν,hn,rfl⟩ := h
  let level := fun j => 2*(ν j i:ℝ)+1
  have hi (j) : level j ≤ 2*(m:ℝ)+1 := by
    unfold level
    gcongr
    exact hν _ _
  have hh : ∑ j, ‖a j‖^2 ≤ 1 := by
    rw [← expansion_norm he]
    exact pow_le_one₀ (norm_nonneg _) hv
  have ha : twiceEnergy x p i (∑ j, a j • e j) = ∑ j, (a j * (level j:ℂ)) • e j := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,hn,← mul_smul]
  rw [ha,← sq_le_sq₀ (norm_nonneg _) (by positivity),expansion_norm he]
  calc
    _ ≤ ∑ j, ‖a j‖^2 * (2*(m:ℝ)+1)^2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by unfold level;positivity),mul_pow]
      have hz : 0 ≤ level j := by unfold level;positivity
      gcongr
      exact hi j
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) hh

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
