/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Distribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reconstruction of the marked-site resolvent from the periodic Fourier basis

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
    inner_mulVec_adjoint hamiltonianEvolution_eigenvector spectral_weights_sum)

variable (γ : ℝ) (w : V n d)

/-- Resolvent applied to the point mass at w. We use its formula away from all poles. -/
def green (E : ℝ) : QState (V n d) :=
  modes n d *ᵥ fun m => (((γ * energy m - E)⁻¹ : ℝ) : ℂ) * conj (mode m w)

theorem green_mode (E : ℝ) (m : V n d) :
    Inner (mode m) (green γ w E) =
      (((γ * energy m - E)⁻¹ : ℝ) : ℂ) * conj (mode m w) := by
  have h : (modes n d)ᴴ * modes n d = 1 :=
    mem_unitaryGroup_iff'.mp (modes_unitary n d)
  change ((modes n d)ᴴ *ᵥ green γ w E) m = _
  rw [green,mulVec_mulVec,h,one_mulVec]

/-- The lattice secular function is exactly the diagonal matrix element at every mark. -/
theorem green_at_mark (E : ℝ) : green γ w E w = (secular γ n d E : ℂ) := by
  rw [secular,mul_sum,Complex.ofReal_sum,green]
  change (∑ m, mode m w * ((((γ * energy m - E)⁻¹ : ℝ) : ℂ) * conj (mode m w))) = _
  refine sum_congr rfl fun m _ => ?_
  rw [mul_left_comm,mode_diagonal,mul_comm,← Complex.ofReal_mul]
  rfl

theorem modes_ext {ψ φ : QState (V n d)}
    (h : ∀ m, Inner (mode m) ψ = Inner (mode m) φ) : ψ = φ := by
  have he : (modes n d)ᴴ *ᵥ ψ = (modes n d)ᴴ *ᵥ φ := funext h
  apply_fun (fun v => modes n d *ᵥ v) at he
  simpa only [mulVec_mulVec,modes_complete,one_mulVec] using he

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
