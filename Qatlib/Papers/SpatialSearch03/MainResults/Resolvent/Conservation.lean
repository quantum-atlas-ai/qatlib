/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Evolved
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Conservation of search energy and kinetic Fourier mass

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
  (inner_smul_state inner_smul_left_state inner_conj_state inner_sub_state
    inner_mulVec_adjoint hamiltonianEvolution_conjTranspose hamiltonianEvolution_eigenvector spectral_weights_sum)

variable (γ : ℝ) (w : V n d)

theorem quadratic_form (ψ : QState (V n d)) :
    Inner ψ (H γ w *ᵥ ψ) =
      ∑ i, ((level γ w i * ‖Inner (state γ w i) ψ‖^2 : ℝ) : ℂ) := by
  rw [parseval_pair (basis_unitary γ w)]
  refine sum_congr rfl fun i _ => ?_
  change conj (Inner (state γ w i) ψ) * Inner (state γ w i) (H γ w *ᵥ ψ) = _
  rw [state_energy,mul_left_comm,Complex.ofReal_mul,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]

theorem energy_conserved (t : ℝ) :
    Inner (evolved γ w t) (H γ w *ᵥ evolved γ w t) =
      Inner (Uniform (V n d)) (H γ w *ᵥ Uniform (V n d)) := by
  rw [quadratic_form,quadratic_form]
  simp_rw [evolved_mass,mass]

theorem kinetic_form (ψ : QState (V n d)) :
    Inner ψ (periodicLap n d *ᵥ ψ) =
      ∑ m : V n d, ((energy m * ‖Inner (mode m) ψ‖^2 : ℝ) : ℂ) := by
  rw [parseval_pair (modes_unitary n d)]
  refine sum_congr rfl fun m _ => ?_
  change conj (Inner (mode m) ψ) * Inner (mode m) (periodicLap n d *ᵥ ψ) = _
  rw [inner_mulVec_adjoint,(periodicLap_hermitian n d).eq,periodicLap_mode,
    inner_smul_left_state,Complex.star_def,Complex.conj_ofReal,mul_left_comm,
    Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]

theorem total_energy (ψ : QState (V n d)) :
    Inner ψ (H γ w *ᵥ ψ) = (γ:ℂ) * Inner ψ (periodicLap n d *ᵥ ψ) -
      ((‖ψ w‖ ^ 2 : ℝ) : ℂ) := by
  rw [H_apply,inner_sub_state,inner_smul_state,inner_smul_state,← inner_conj_state (Ket w),
    marked_inner,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
