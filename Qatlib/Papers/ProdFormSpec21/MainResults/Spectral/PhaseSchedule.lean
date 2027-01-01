/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PhaseGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantitative phase bias and overlap loss under the same schedule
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


/-- In the fine-resolution regime (38) simultaneously
respects the inverse-size and gap-to-size cutoffs. -/
theorem phase_small {N : ℕ} {K : ℝ} (hn : 0 < N) (hk : 0 < K)
    (hg : 0 < gap) (hε : 0 < ε) (he : ε ≤ t)
    (hd : δ ≤ Real.sqrt (ε/t)*min 1 gap/(10*K*N)) :
    δ*(K*N) ≤ 1/10 ∧ δ*(K*N) ≤ gap/4 := by
  have ht := hε.trans_le he
  have hx : Real.sqrt (ε/t) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one ht).mpr he)
  apply sufficient_step hn hk hg
  exact hd.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hx)
    (by positivity))

/-- The constant in the schedule gives a strict phase
budget even with the explicit factor in (19). -/
theorem phase_bias {N : ℕ} {K : ℝ} (hn : 0 < N) (hk : 0 < K)
    (hg : 0 < gap) (hε : 0 < ε) (ht : 0 < t)
    (hδ : 0 < δ) (hd : δ ≤ Real.sqrt (ε/t)*min 1 gap/(10*K*N)) :
    t*(12*K^2*N^2*δ^2*max 1 (1/gap^2)) < ε := by
  have hb := pow_le_pow_left₀ hδ.le hd 2
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 12*K^2*N^2))
      (by positivity : 0 ≤ max 1 (1/gap^2))) ht.le) ?_
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have he := min_sq_mul_max gap hg
  calc
    _ = (12/100:ℝ)*ε*((min 1 gap)^2*max 1 (1/gap^2)) := by field_simp;ring
    _ < ε := by rw [he]; linarith only [hε]

/-- The probability lost by replacing the input eigenstate
with the matching effective eigenstate is at most ε/(25t).
This estimate is independent of the phase register. -/
theorem phase_overlap {N : ℕ} {K : ℝ} {p : Fin D → ℝ}
    (hn : 0 < N) (hk : 0 < K) (hg : 0 < gap) (hε : 0 < ε) (he : ε ≤ t)
    (hδ : 0 < δ) (hd : δ ≤ Real.sqrt (ε/t)*min 1 gap/(10*K*N))
    (hl : HermitianLayers xs) (hx : LinearSize xs N K)
    (hu : Energies xs.sum e u) (hs : EnergyGap u {i} gap)
    (hf : Effective (productStep δ xs) F δ) (hr : Energies F f p)
    (hj : |p j-u i| ≤ gap/2) :
    1-ε/(25*t) ≤ ‖⟪f j,e i⟫_ℂ‖^2 := by
  have ht := hε.trans_le he
  have hm := (phase_small hn hk hg hε he hd).1
  have hb := (mul_le_mul_of_nonneg_left hx.1 hδ.le).trans hm
  have hv : ‖xs.sum-F‖ ≤ δ*(K*N) := by
    rw [norm_sub_rev]
    exact (generator_difference hl hδ hb hf).trans (mul_le_mul_of_nonneg_left hx.2 hδ.le)
  have hd' := (le_div_iff₀ (by positivity)).mp hd
  have hp := hd'.trans (mul_le_mul_of_nonneg_left (min_le_right 1 gap)
    (Real.sqrt_nonneg _))
  have hw : ‖remainder (e i) (f j)‖ ≤ Real.sqrt (ε/t)/5 := by
    refine (nearby_remainder hu hg hs (f.orthonormal.1 j) (hr j) hj).trans ?_
    rw [div_le_iff₀ hg]
    linarith only [hv,hp]
  have ha := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [div_pow,Real.sq_sqrt (by positivity)] at ha
  rw [norm_inner_symm]
  have hb' : ε/(25*t) = ε/t/5^2 := by field_simp;ring
  linarith only [fidelity_identity (e.orthonormal.1 i) (f.orthonormal.1 j),ha,hb']

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
