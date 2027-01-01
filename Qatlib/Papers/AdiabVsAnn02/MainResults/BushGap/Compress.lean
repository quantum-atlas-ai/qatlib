/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Embedding
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Compression of a full-space comparison vector

The adjoint of the weight expansion is a contraction, independently of
whether the vector it compresses is symmetric. A full-space minimizer
surviving compression will therefore provide a sector minimizer close
to the actual trajectory.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open LinearEvolution
open scoped Matrix.Norms.L2Operator

/-- Restrict a real vector by the adjoint of the weight embedding. -/
def compress (v : FullSite n → ℝ) := (matrix n)ᵀ *ᵥ v

/-- The complex adjoint compresses real amplitudes by the same matrix. -/
theorem compress_ket (v : FullSite n → ℝ) :
    (expand n).adjoint (ket v) = ket (compress v) := by
  have hm : ((matrix n).map Complex.ofRealHom)ᴴ =
      (matrix n)ᵀ.map Complex.ofRealHom := by
    ext i j
    simp
  rw [expand,← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,hm]
  apply WithLp.ofLp_injective
  funext z
  change (((matrix n)ᵀ.map Complex.ofRealHom) *ᵥ (Complex.ofRealHom ∘ v)) z = _
  rw [← RingHom.map_mulVec]
  rfl

/-- Compression exactly recovers every sector vector. -/
theorem adjoint_expand (x : Sector n) :
    (expand n).adjoint (expand n x) = x := by
  have h := (expand n).norm_map_iff_adjoint_comp_self.mp expand_norm
  exact DFunLike.congr_fun h x

/-- Compression cannot enlarge an error vector from the full space. -/
theorem compress_bound (v : Full n) : ‖(expand n).adjoint v‖ ≤ ‖v‖ := by
  have h : ‖(expand n).adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (expand n).opNorm_le_bound zero_le_one (fun x => by rw [expand_norm,one_mul])
  simpa only [one_mul] using (expand n).adjoint.le_of_opNorm_le h v

/-- The real expansion has orthonormal columns. -/
theorem compress_expand (x : Site n → ℝ) :
    compress (matrix n *ᵥ x) = x := by
  have h := adjoint_expand (ket x)
  rw [expand_ket,compress_ket] at h
  funext i
  have he := congrArg (fun y : Sector n => y i) h
  exact Complex.ofReal_injective he

/-- Preservation of real inner products, including on two
distinct vectors. -/
theorem matrix_dot (x y : Site n → ℝ) :
    (matrix n *ᵥ x) ⬝ᵥ (matrix n *ᵥ y) = x ⬝ᵥ y := by
  have h : (matrix n *ᵥ x) ᵥ* matrix n = x := by
    rw [← mulVec_transpose]
    exact compress_expand x
  rw [dotProduct_mulVec,h]

/-- The adjoint intertwines the Hamiltonians in the other direction. -/
theorem compress_action (d s : ℝ) (v : FullSite n → ℝ) :
    bushHLam n d s *ᵥ compress v = compress (fullMatrix n d s *ᵥ v) := by
  have he := congrArg Matrix.transpose (intertwine n d s)
  have hf : (fullMatrix n d s)ᵀ = fullMatrix n d s := by
    ext i j
    simpa using (full_hermitian n d s).apply i j
  have hr : (bushHLam n d s)ᵀ = bushHLam n d s := by
    ext i j
    simpa using (bushHLam_isHermitian n d s).apply i j
  rw [transpose_mul,transpose_mul,hf,hr] at he
  rw [compress,compress,mulVec_mulVec,mulVec_mulVec,matrix,he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
