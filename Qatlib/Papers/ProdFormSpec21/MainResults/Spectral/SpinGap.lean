/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpinSeparation
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PauliRate
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RelativeBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform gaps for the unsplit and principal two-pulse generators
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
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
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- Every principal interpolation has bounded generator norm
and stays close to the unsplit drive throughout the cell. -/
theorem short_effective (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1)
    (hδ : 0 < δ) (h' : δ ≤ 1/256) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (he : Effective (pulse F G δ (δ*s)) H δ) :
    ‖H‖ ≤ 4 ∧ ‖H-drive F G s‖ ≤ 6*δ := by
  have h₁ := (cell_distances hf hg ha hb hδ.le hs hs').2
  have h₂ : ‖drive F G s‖ ≤ 1 := by
    rw [drive_weights]
    exact (norm_add_le _ _).trans (weighted_norms ha hb hs hs')
  refine ⟨(he.norm_le hδ).trans ((div_le_iff₀ hδ).mpr (by linarith only [h₁])),?_⟩
  have hu := he.quarter hδ (h₁.trans (by linarith only [h']))
  have hv := (mul_le_of_le_one_right hδ.le h₂).trans (show δ ≤ 5/12 by linarith only [h'])
  have hh := inverse_lipschitz he.1 (drive_hermitian hf hg s) hδ hu hv
  rw [he.2.1] at hh
  apply le_of_mul_le_mul_left _ hδ
  linarith only [hh,cell_error hf hg ha hb δ hs hs']

/-- Any effective spin generator has an isolated level of the
same rank throughout the interpolation, for every positive lower
gap up to one half. The statement also applies to the sample
generators constructed directly from the discrete pulse pair. -/
theorem spin_effective_gap {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hδ : 0 < δ) (h' : δ ≤ 1/256) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (he : Effective (pulse pauliZ pauliX δ (δ*s)) H δ) (i : Fin 2) (hg : gap ≤ 1/2) :
    EnergyGap he.1.eigenvalues {i} gap := by
  have hz : pauliZ.IsHermitian := pauliZ_conjTranspose
  have hx : pauliX.IsHermitian := pauliX_conjTranspose
  have hd := (short_effective hz hx
    (l2_norm_unitary_le_one QubitPauli.pauliZ_unitary)
    (l2_norm_unitary_le_one QubitPauli.pauliX_unitary) hδ h' hs hs' he).2
  let h := drive_hermitian hz hx s
  intro j hj k hk
  have hh := spin_gap hz hx i s j hj k hk
  have hu := ordered_label he.1 h j
  have hv := ordered_label he.1 h k
  have hw := abs_sub_le (h.eigenvalues k) (he.1.eigenvalues k) (h.eigenvalues j)
  rw [abs_sub_comm (h.eigenvalues k) (he.1.eigenvalues k)] at hw
  linarith only [hd,h',hg,hu,hv,hw,hh,abs_sub_le (he.1.eigenvalues k)
    (he.1.eigenvalues j) (h.eigenvalues j)]

/-- The duration in the counterexample satisfies the short-pulse
condition for every grid, not only in the asymptotic tail. -/
theorem spin_cutoff (ht : 0 < t) (h' : t ≤ 1/256) (hm : 0 < M) :
    (‖pauliZ‖+3*‖pauliZ-pauliX‖/2)*t < (M:ℝ)/4 := by
  have hh : (1:ℝ) ≤ M := by exact_mod_cast hm
  rw [CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary]
  linarith only [hh,h',mul_le_mul_of_nonneg_right spin_distance.2 ht.le]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
