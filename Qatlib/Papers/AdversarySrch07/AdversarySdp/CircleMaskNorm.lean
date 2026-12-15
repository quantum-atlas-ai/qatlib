/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.CircleWeights
import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.ComplexToReal.RealSpectralNorm
import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

/-!
# Query mask norms for cyclic ordered search

[ChildsLee2008], Section 4, reduces every query-mask norm to the real Toeplitz norm.
After reindexing the cyclic labels, the masked matrix is a complexified Toeplitz matrix
tensored with the two-element permutation that exchanges the half labels.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

open Qatlib.Concepts.ReferenceError.RefTraceError (l2_norm_kronecker)
open Qatlib.Foundations.PureStateMath.BornBridge (l2_norm_relabelGate relabelGate)
open Qatlib.Papers.AdversarySrch07.MainResults (ospDelta)
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound (toeplitz)
open Qatlib.Foundations.MatrixAlgebra.ComplexToReal (norm_complexify_symmetric)
open Qatlib.Papers.AdversarySrch07.MainResults (circleAddressEquiv)

/-- Every coordinate mask in the cyclic adversary model has the same Euclidean operator norm
as the real Toeplitz matrix, for arbitrary signed weights. -/
theorem cyclic_weights_mask_norm (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ) (j : Fin (2 * n)) :
    ‖(cyclicWeights n γ).map Complex.ofRealHom ⊙ ospDelta n j‖ = ‖toeplitz n γ‖ := by
  let e := (circleAddressEquiv (n := n)).trans (circleShift j).symm
  let masked := (cyclicWeights n γ).map Complex.ofRealHom ⊙ ospDelta n j
  let toeplitzComplex := (toeplitz n γ).map Complex.ofRealHom
  let exchange := Equiv.swap false true
  have exchange_entry (b c : Bool) :
      exchange.permMatrix ℂ b c = (if b = c then 0 else 1) := by
    cases b <;> cases c <;> rfl
  have hblocks : relabelGate e.symm masked = toeplitzComplex ⊗ₖ exchange.permMatrix ℂ := by
    ext p q
    change (cyclicWeights n γ (e p) (e q) : ℂ) * ospDelta n j (e p) (e q) =
      (toeplitz n γ p.1 q.1 : ℂ) * exchange.permMatrix ℂ p.2 q.2
    rw [exchange_entry]
    have h := cyclic_weights_mask_shift n hn γ j p q
    change (cyclicWeights n γ (e p) (e q) : ℂ) * ospDelta n j (e p) (e q) =
      (if p.2 = q.2 then 0 else (toeplitz n γ p.1 q.1 : ℂ)) at h
    rw [h]
    split <;> simp
  have hT : (toeplitz n γ).IsHermitian :=
    Matrix.IsHermitian.ext fun i j => by
      simpa only [star_trivial] using toeplitz_weights_symm n γ j i
  calc
    ‖masked‖ = ‖relabelGate e.symm masked‖ := (l2_norm_relabelGate e.symm masked).symm
    _ = ‖toeplitzComplex‖ := by
      rw [hblocks, l2_norm_kronecker, Matrix.permMatrix_l2_opNorm_eq, mul_one]
    _ = ‖toeplitz n γ‖ := norm_complexify_symmetric hT

/-- Bounding every cyclic mask norm by a common threshold is equivalent to the single
real Toeplitz constraint with the same threshold. -/
theorem cyclic_weights_mask_norm_le_iff (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ) (c : ℝ) :
    (∀ j : Fin (2 * n), ‖(cyclicWeights n γ).map Complex.ofRealHom ⊙ ospDelta n j‖ ≤ c) ↔
      ‖toeplitz n γ‖ ≤ c := by
  simp only [cyclic_weights_mask_norm n hn γ]
  exact ⟨fun h => h (circleOrigin hn), fun h _ => h⟩

end Qatlib.Papers.AdversarySrch07.AdversarySdp
