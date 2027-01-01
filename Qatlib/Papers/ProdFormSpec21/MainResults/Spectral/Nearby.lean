/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Choosing an actual nearby eigenvalue and its eigenvector
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace


/-- The full spectral region is the identity on every vector. -/
theorem full_region (e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D)))
    (v : EuclideanSpace ℂ (Fin D)) : act (region e Finset.univ) v = v := by
  rw [region_action,e.sum_repr']

/-- At least one eigenvalue of the perturbed Hermitian
operator is within the norm perturbation of the specified
original eigenvalue. This needs no eigenvalue ordering. -/
theorem Energies.nearby {r : Fin D → ℝ} (he : Energies F e u) (hf : Energies G f r)
    (i : Fin D) : ∃ j, |r j-u i| ≤ ‖F-G‖ := by
  let dist := fun j => |r j-u i|
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ dist
    (show (Finset.univ : Finset (Fin D)).Nonempty from ⟨i,Finset.mem_univ _⟩)
  refine ⟨j,?_⟩
  by_contra! hh
  have hd : Diagonalizes G f (fun l => (r l:ℂ)) := hf
  have hs (l : Fin D) (hl : l ∈ Finset.univ) : dist j ≤ ‖(r l:ℂ) - (u i:ℂ)‖ := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hj l hl
  have hp : 0 < dist j := (norm_nonneg _).trans_lt hh
  have hx := hd.transfer hp hs (e.orthonormal.1 i) (he i)
  rw [full_region,e.orthonormal.1 i,norm_sub_rev,le_div_iff₀ hp,one_mul] at hx
  exact hh.not_ge hx

/-- A nearby eigenvector has small orthogonal component
relative to the original isolated state. -/
theorem nearby_remainder (he : Energies F e u)
    (hg : 0 < gap) (hs : EnergyGap u {i} gap)
    (hv : ‖v‖ = 1) (hf : act G v = (E:ℂ) • v)
    (hx : |E-u i| ≤ gap/2) :
    ‖remainder (e i) v‖ ≤ 2*‖F-G‖/gap := by
  have hi (j : Fin D) (hj : j ∈ ({i} : Finset (Fin D))ᶜ) :
      gap/2 ≤ ‖(u j:ℂ)-(E:ℂ)‖ := by
    have hh := hs i (Finset.mem_singleton_self _) j (Finset.mem_compl.mp hj)
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    linarith only [hh,hx,abs_sub_le (u j) E (u i)]
  have hd : Diagonalizes F e (fun j => (u j:ℂ)) := he
  rw [singleton_remainder,show 2*‖F-G‖/gap = ‖F-G‖/(gap/2) by ring]
  exact hd.transfer (half_pos hg) hi hv hf

/-- When the orthogonal component is small, the original
component is bounded safely away from zero. -/
theorem overlap_half (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hh : ‖remainder v w‖ ≤ 1/2) : 1/2 ≤ ‖⟪v,w⟫_ℂ‖ := by
  have hx := fidelity_identity hv hw
  have hu := pow_le_pow_left₀ (norm_nonneg _) hh 2
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith only [hx,hu]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
