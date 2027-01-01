/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Line

@[expose] public section

/-!
# Diagonal costs and computational basis states

The largest classical score is the operator maximum. A unique optimal
string gives a simple eigenvalue for the initial diagonal stage of a walk.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}


variable (c : ι → ℝ)

/-- The real diagonal observable carried by an arbitrary finite score table. -/
abbrev table := diagonal fun i => (c i : ℂ)

/-- The diagonal real score gives a self-adjoint operator. -/
theorem table_self : IsSelfAdjoint (op (table c)) := by
  apply self_op
  simp [table,diagonal_conjTranspose]

/-- Componentwise action of the score operator. -/
theorem table_apply (x : EuclideanSpace ℂ ι) (i : ι) :
    op (table c) x i = (c i : ℂ) * x i := by
  change (table c *ᵥ x.ofLp) i = _
  rw [table,mulVec_diagonal]

/-- A computational basis ket has exactly its classical score. -/
theorem basis_energy (i : ι) :
    energy (op (table c)) (EuclideanSpace.single i 1) = c i := by
  apply energy_eq
  · simp
  · ext j
    rw [table_apply]
    by_cases h : j = i <;> simp [PiLp.single_apply,h]

omit [DecidableEq ι] in
private theorem active {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) :
    ∃ i, x i ≠ 0 := by
  by_contra! h
  have hz : x = 0 := by ext i; exact h i
  simp [hz] at hx

variable [Nonempty ι]

private theorem value_on_support {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1)
    (he : energy (op (table c)) x = peak (op (table c))) {i : ι} (hi : x i ≠ 0) :
    c i = peak (op (table c)) := by
  have h := congrArg (fun y : EuclideanSpace ℂ ι => y i)
    (peak_eigen (table_self c) hx he)
  change op (table c) x i = (peak (op (table c)) : ℂ) * x i at h
  rw [table_apply] at h
  exact Complex.ofReal_injective (mul_right_cancel₀ hi h)

/-- For a diagonal cost the largest eigenvalue equals any attained upper bound. -/
theorem table_peak {M : ℝ} (h : ∀ i, c i ≤ M) {i : ι} (hi : c i = M) :
    peak (op (table c)) = M := by
  obtain ⟨x,hx,he⟩ := peak_witness (op (table c))
  obtain ⟨j,hj⟩ := active hx
  refine le_antisymm ((value_on_support c hx he hj).symm.le.trans (h j)) ?_
  exact (hi.symm.trans (basis_energy c i).symm).le.trans
    (energy_le _ (x := EuclideanSpace.single i 1) (by simp))

/-- A strict classical maximizer makes the upper edge simple. -/
theorem simple_table (i : ι) (h : ∀ j, j ≠ i → c j < c i) :
    SimpleTop (op (table c)) := by
  have hp : peak (op (table c)) = c i := table_peak c
    (fun j => if e : j = i then by rw [e] else (h j e).le) rfl
  have hs (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1)
      (he : energy (op (table c)) x = peak (op (table c))) :
      (∀ j, j ≠ i → x j = 0) ∧ x i ≠ 0 := by
    have hh (j : ι) (hj : x j ≠ 0) : j = i := by
      by_contra hn
      exact (h j hn).ne ((value_on_support c hx he hj).trans hp)
    obtain ⟨j,hj⟩ := active hx
    exact ⟨fun k hk => by_contra fun hn => hk (hh k hn), (hh j hj) ▸ hj⟩
  intro x y hx hy ex ey
  obtain ⟨hz,hi⟩ := hs x hx ex
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Finset.sum_eq_single i]
  · simp [hi,(hs y hy ey).2]
  · intro j _ hj
    simp [hz j hj]
  · simp

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
