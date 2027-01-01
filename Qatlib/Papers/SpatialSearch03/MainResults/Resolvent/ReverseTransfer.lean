/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PhysicalPreparation
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LocalPreparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# What reversing the walk actually transfers

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

open Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
  (rankOneProjector inner_mulVec_adjoint inner_conj_state hamiltonianEvolution_conjTranspose)
variable (γ : ℝ) (w : V n d) (t : ℝ)

/-- Running the walk backward from a known marked state gives exactly
the same transfer probability as the forward search. -/
theorem reverse_probability :
    ‖Inner (Uniform (V n d)) (HamiltonianEvolution (H γ w) (-t) *ᵥ Ket w)‖^2 =
      success γ w t := by
  rw [inner_mulVec_adjoint,hamiltonianEvolution_conjTranspose _ (H_hermitian γ w),
    neg_neg,← inner_conj_state,success,signal]
  simp

theorem search_symmetric : (H γ w).IsSymm := by
  have hr (x y : V n d) : star (H γ w x y) = H γ w x y := by
    simp [H,periodicLap,rankOneProjector,Ket,apply_ite star]
  change (H γ w)ᵀ = _
  calc
    _ = (H γ w)ᴴ := by
      ext x y
      rw [transpose_apply,conjTranspose_apply,hr]
    _ = _ := (H_hermitian γ w).eq

theorem walk_symmetric : (HamiltonianEvolution (H γ w) t).IsSymm :=
  ((search_symmetric γ w).smul (-Complex.I * (t:ℂ))).exp

/-- Symmetric unitaries that transfer a real basis vector exactly to the
uniform ray also transfer back, with the conjugated scalar on the left. -/
theorem transfer_converse {p : ℂ}
    (h : HamiltonianEvolution (H γ w) t *ᵥ Ket w = p • Uniform (V n d)) :
    conj p • (HamiltonianEvolution (H γ w) t *ᵥ Uniform (V n d)) = Ket w := by
  let U := HamiltonianEvolution (H γ w) t
  have hu : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp
    (hamiltonianEvolution_unitary (H_hermitian γ w) t)
  have he : Uᴴ *ᵥ (p • Uniform (V n d)) = Ket w := by
    rw [← h]
    change Uᴴ *ᵥ (U *ᵥ Ket w) = _
    rw [mulVec_mulVec,hu,one_mulVec]
  have hm : star (Ket w) = Ket w := by funext i;simp [Ket]
  have hs : star (Uniform (V n d)) = Uniform (V n d) := by funext i;simp [Uniform]
  have hz : Uᵀ = U := walk_symmetric γ w t
  apply_fun star at he
  rw [mulVec_smul,star_smul,star_mulVec,conjTranspose_conjTranspose,hs,hm,
    ← mulVec_transpose,hz] at he
  exact he

/-- Exact preparation by the unmodified reverse evolution would require the
marked column of the generator to be nonzero everywhere. -/
theorem transfer_column {p : ℂ}
    (h : HamiltonianEvolution (H γ w) t *ᵥ Ket w = p • Uniform (V n d))
    (x : V n d) : (H γ w *ᵥ Ket w) x ≠ 0 := by
  let U := HamiltonianEvolution (H γ w) t
  have he := transfer_converse γ w t h
  have hp : p ≠ 0 := by
    intro h0
    have hj := congrFun he w
    simp [h0] at hj
  have hc : H γ w * U = U * H γ w :=
    ((Commute.refl (H γ w)).smul_right (-Complex.I * (t:ℂ))).exp_right.eq
  have hh : H γ w *ᵥ Ket w = conj p •
      ((-(Real.sqrt ((n:ℝ)^d):ℂ)⁻¹) • (p • Uniform (V n d))) := by
    rw [← he,mulVec_smul]
    change conj p • (H γ w *ᵥ (U *ᵥ Uniform (V n d))) = _
    rw [mulVec_mulVec,hc,← mulVec_mulVec,H_uniform,mulVec_smul]
    exact congrArg (fun v : QState (V n d) =>
      conj p • ((-(Real.sqrt ((n:ℝ)^d):ℂ)⁻¹) • v)) h
  rw [hh]
  have hn : (Real.sqrt ((n:ℝ)^d):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (scale_pos n d).ne'
  simp [Pi.smul_apply,Uniform,hp,hn]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
