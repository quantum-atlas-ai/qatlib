/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Stencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A unitary diagonalization of the periodic stencil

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


/-- Normalized modes as columns, taking momentum amplitudes to positions. -/
def modes (n d : ℕ) [NeZero n] : Matrix (V n d) (V n d) ℂ := .of fun x m => mode m x

theorem modes_unitary (n d : ℕ) [NeZero n] :
    modes n d ∈ Matrix.unitaryGroup (V n d) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext x y
  rw [Matrix.one_apply]
  exact mode_orthogonal x y

theorem modes_complete (n d : ℕ) [NeZero n] :
    modes n d * (modes n d)ᴴ = 1 := mem_unitaryGroup_iff.mp (modes_unitary n d)

/-- Exact finite-volume Fourier expansion, with no spectral truncation. -/
theorem periodicLap_spectral (n d : ℕ) [NeZero n] :
    periodicLap n d = modes n d * diagonal (fun m => (energy m : ℂ)) * (modes n d)ᴴ := by
  have h : periodicLap n d * modes n d =
      modes n d * diagonal (fun m => (energy m : ℂ)) := by
    ext x m
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrFun (periodicLap_mode m) x
  rw [← h,Matrix.mul_assoc,modes_complete,Matrix.mul_one]

theorem periodicLap_hermitian (n d : ℕ) [NeZero n] : (periodicLap n d).IsHermitian := by
  rw [periodicLap_spectral]
  apply isHermitian_mul_mul_conjTranspose
  rw [isHermitian_diagonal_iff]
  intro m
  simp [IsSelfAdjoint]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
