/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.DirectEnergy
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.CoherenceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The cubic step factor in the actual principal argument for any repetition count

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace DirectPhase

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}


/-- A unique isolated match with a small generator perturbation prevents
a zero return amplitude at every total time. -/
theorem nonzero (he : Energies F e u) (hr : Energies G f r)
    (hp : 0 < gap) (hs : EnergyGap u {i} gap) (hl : |r l-u i| ≤ gap/2)
    (hb : ‖F-G‖ ≤ gap/4) (t : ℝ) : 1/2 ≤ ‖coherence F G (e i) t‖ := by
  have hh := nearby_remainder he hp hs (f.orthonormal.1 l) (hr l) hl
  have ht : ‖remainder (e i) (f l)‖ ≤ 1/2 := hh.trans
    ((div_le_iff₀ hp).mpr (by linarith only [hb]))
  have hv := coherence_bound (he i) hr (e.orthonormal.1 i) t l
  rw [norm_inner_symm,fidelity_identity (e.orthonormal.1 i) (f.orthonormal.1 l),norm_sub_rev] at hv
  have hy := (norm_sub_norm_le _ _).trans hv
  rw [phase_norm] at hy
  linarith only [hy,pow_le_pow_left₀ (norm_nonneg _) ht 2]

/-- Keep both the matched energy shift and the residual norm contribution.
The second correction is essential even at a vanishing matched shift. -/
theorem complete (hl : HermitianLayers xs) (hδ : 0 < δ)
    (hm : δ*mass xs ≤ 1/10) (he : Energies xs.sum e u) (hg : 0 < gap)
    (hs : EnergyGap u {i} gap) (hb : δ*budget xs ≤ gap/4)
    (hf : Effective (productStep δ xs) F δ) (hr : Energies F f r)
    (hc : Cancels xs (e i)) (hj : |r l-u i| ≤ gap/2) (ht : 0 ≤ t) :
    |(coherence xs.sum F (e i) t).arg| ≤
      4*t*δ^2*(8*mass xs*budget xs + 6*(budget xs)^2/gap) := by
  have hp := generator_difference hl hδ hm hf
  rw [norm_sub_rev] at hp
  have hh := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp 2) hg.le
  have hu := matched_bound hl hδ hm he hg hs hb hf hr hc hj
  refine (argument hl.total hf.1 he hr ht hg hs hj).trans ?_
  rw [mul_assoc (4*t)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [div_eq_mul_inv] at hh hu ⊢
  linarith only [hu,hh]

/-- The improvement stated on page one for the phase in (6), with its coefficient,
for the actual product raised to any integer power. The argument is well-defined. -/
theorem cubic (hl : HermitianLayers xs) (hδ : 0 < δ)
    (hm : δ*mass xs ≤ 1/10) (he : Energies xs.sum e u) (hg : 0 < gap)
    (hs : EnergyGap u {i} gap) (hb : δ*budget xs ≤ gap/4)
    (hc : Cancels xs (e i)) (L : ℕ) :
    let z := ⟪act (HamiltonianEvolution xs.sum (L*δ)) (e i),
      act (productStep δ xs ^ L) (e i)⟫_ℂ
    1/2 ≤ ‖z‖ ∧ |z.arg| ≤ L*δ^3*(32*mass xs*budget xs+24*(budget xs)^2/gap) := by
  obtain ⟨F,hf⟩ := effective_exists (product_step_unitary δ xs hl) hδ
  have hp : ‖xs.sum-F‖ ≤ gap/4 := by
    rw [norm_sub_rev]
    exact (generator_difference hl hδ hm hf).trans hb
  have hr := hermitian_basis hf.1
  obtain ⟨l,hj,_⟩ := matched he hr hg hs hp
  dsimp only
  rw [step_coherence hf]
  exact ⟨nonzero he hr hg hs hj hp _,(complete hl hδ hm he hg hs hb hf hr hc hj
    (by positivity : 0 ≤ L*δ)).trans_eq (by ring)⟩

end DirectPhase

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
