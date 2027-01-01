/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unique spectral matching and a quantitative second-order energy shift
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
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}


/-- The index of an effective eigenstate with at most
one half orthogonal amplitude is unique in any orthonormal
basis. Phases of the candidate state may be arbitrary. -/
theorem unique_large_overlap (hv : ‖v‖ = 1)
    (hi : ‖remainder v (f i)‖ ≤ 1/2) (hj : ‖remainder v (f j)‖ ≤ 1/2) :
    i = j := by
  by_contra hn
  have hh : ∑ k ∈ ({i,j} : Finset (Fin D)), ‖⟪v,f k⟫_ℂ‖^2 ≤ 1 := by
    have he := f.sum_sq_norm_inner_left v
    rw [hv,one_pow] at he
    exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)).trans_eq he
  rw [Finset.sum_insert (by simpa using hn : i ∉ ({j} : Finset (Fin D))),
    Finset.sum_singleton] at hh
  linarith only [hh,fidelity_identity hv (f.orthonormal.1 i),
    fidelity_identity hv (f.orthonormal.1 j),
    pow_le_pow_left₀ (norm_nonneg _) hi 2,pow_le_pow_left₀ (norm_nonneg _) hj 2]

/-- A norm perturbation below one quarter of the true energy
gap gives exactly one effective label in the half-gap window.
This certifies the correspondence used in (19). -/
theorem matched {r : Fin D → ℝ} (he : Energies F e u) (hf : Energies G f r)
    (hg : 0 < gap) (hs : EnergyGap u {i} gap) (hn : ‖F-G‖ ≤ gap/4) :
    ∃! j, |r j-u i| ≤ gap/2 := by
  obtain ⟨a,ha⟩ := he.nearby hf i
  have ha' : |r a-u i| ≤ gap/2 := by linarith only [hn,ha,hg]
  have hi (j : Fin D) (hj : |r j-u i| ≤ gap/2) :
      ‖remainder (e i) (f j)‖ ≤ 1/2 := by
    refine (nearby_remainder he hg hs (f.orthonormal.1 j) (hf j) hj).trans ?_
    rw [div_le_iff₀ hg]
    linarith only [hn]
  exact ⟨a,ha',fun j hj => unique_large_overlap (e.orthonormal.1 i) (hi j hj) (hi a ha')⟩

/-- Exact parameters for the shift of the matched effective
energy under cancellation. All quantities except the physical
step and true energy gap are finite layer sums. -/
theorem matched_bound {r : Fin D → ℝ} (hl : HermitianLayers xs) (ht : 0 < t)
    (hm : t*mass xs ≤ 1/10) (he : Energies xs.sum e u)
    (hg : 0 < gap) (hs : EnergyGap u {i} gap) (hb : t*budget xs ≤ gap/4)
    (hf : Effective (productStep t xs) F t) (hr : Energies F f r)
    (hc : Cancels xs (e i)) (hj : |r j-u i| ≤ gap/2) :
    |r j-u i| ≤ 8*t^2*mass xs*budget xs + 4*t^2*(budget xs)^2/gap := by
  have hp := generator_difference hl ht hm hf
  have hp' : ‖xs.sum-F‖ ≤ t*budget xs := by rwa [norm_sub_rev]
  have hx := nearby_remainder he hg hs (f.orthonormal.1 j) (hr j) hj
  have hw : ‖remainder (e i) (f j)‖ ≤ 2*(t*budget xs)/gap :=
    hx.trans (by gcongr)
  have hy := hw.trans (by rw [div_le_iff₀ hg]; linarith only [hb] : 2*(t*budget xs)/gap ≤ 1/2)
  have ho := overlap_half (e.orthonormal.1 i) (f.orthonormal.1 j) hy
  have hd := diagonal_energy hl ht hm hf (e.orthonormal.1 i) hc
  refine (shift_bound hl.total (he i) (hr j) (e.orthonormal.1 i) ho).trans (add_le_add hd ?_)
  have h₀ := (sums_nonneg xs).2
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
    hw (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
