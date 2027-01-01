/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A simple eigenvalue at one with a size-independent gap

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

open PhaseCircuit

variable {D n w m r L : ℕ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)}
variable {i k : Fin n} {j q : Fin (n+1)} {x y : Fin D}
variable {us vs : List (Fin n)} {gs : List (List (Fin n))}
variable {v u : Fin D → ℂ} {A B : Matrix (Fin D) (Fin D) ℂ}
variable {t a E : ℝ}

variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {a₀ b₀ : Fin D} {p : Fin D → ℝ}

/-- Every coordinate is represented by some nonzero basis entry. -/
theorem coordinate_present (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
    (x : Fin D) : ∃ j, (e j).ofLp x ≠ 0 := by
  by_contra! h
  have hx := e.sum_repr (EuclideanSpace.single x (1:ℂ))
  have hu := congrArg (fun z : EuclideanSpace ℂ (Fin D) => z.ofLp x) hx
  simp [h] at hu

/-- Two nonzero orthogonal vectors cannot both be supported at the same site. -/
theorem other_entry (hab : b₀ ≠ a₀)
    (ha : ∀ x, x ≠ y → (e a₀).ofLp x = 0) (hy : (e a₀).ofLp y ≠ 0) :
    ∃ x, x ≠ y ∧ (e b₀).ofLp x ≠ 0 := by
  by_contra! h
  have hb : (e b₀).ofLp y ≠ 0 := by
    intro hz
    have he : e b₀ = 0 := by
      apply WithLp.ofLp_injective 2
      funext x
      by_cases hx : x = y
      · exact hx.symm ▸ hz
      exact h _ hx
    have hu := e.orthonormal.1 b₀
    simp [he] at hu
  have h₁ : e a₀ = EuclideanSpace.single y ((e a₀).ofLp y) := by
    apply WithLp.ofLp_injective 2
    funext x
    by_cases hx : x = y
    · simp [hx]
    simp [hx, ha x hx]
  have h₂ := e.inner_eq_ite a₀ b₀
  rw [h₁, EuclideanSpace.inner_single_left, ite_eq_right hab.symm] at h₂
  exact mul_ne_zero (by simpa using hy) hb h₂

/-- Any diagonalization has a unique ground label of energy one, at distance
at least one from every other energy, including repeated excited levels. -/
theorem isolated (hn : 0 < n) (he : Energies (total σ) e p) :
    ∃ i : Fin D, p i = 1 ∧ (∀ j, j ≠ i → 2 ≤ p j) ∧ EnergyGap p {i} 1 := by
  obtain ⟨i, hi⟩ := coordinate_present e (vacuum σ)
  have H (j : Fin D) : total σ *ᵥ (e j).ofLp = (p j:ℂ) • (e j).ofLp :=
    congrArg WithLp.ofLp (he j)
  have hv := vacuum_energy hn (H i) hi
  have hall (j : Fin D) (hj : j ≠ i) : 2 ≤ p j :=
    occupied_energy hn (H j) (other_entry hj (only_vacuum hn (H i) hv) hi)
  refine ⟨i, hv, hall, ?_⟩
  intro j hj k hk
  rw [Finset.mem_singleton.mp hj, hv]
  exact le_trans (by linarith only [hall k (by simpa using hk)] : 1 ≤ p k-1) (le_abs_self _)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.ChainDepth
