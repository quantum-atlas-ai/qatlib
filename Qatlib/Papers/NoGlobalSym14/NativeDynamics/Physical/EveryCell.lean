/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transport of all vertex amplitudes through the exponential series

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient


open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.Operator

namespace Cells

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Matrix-vector multiplication with a fixed input. -/
def evaluate (z : V → ℂ) : Matrix V V ℂ →ₗ[ℂ] (V → ℂ) where
  toFun A := A *ᵥ z
  map_add' A B := add_mulVec A B z
  map_smul' a A := smul_mulVec a A z

/-- Intertwining on vectors passes to all powers. -/
theorem iterate {H : Matrix V V ℂ} {K : Matrix W W ℂ}
    (f : (W → ℂ) →ₗ[ℂ] (V → ℂ))
    (h : ∀ z, H *ᵥ f z = f (K *ᵥ z)) (z : W → ℂ) (p : ℕ) :
    H^p *ᵥ f z = f (K^p *ᵥ z) := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ',pow_succ',← mulVec_mulVec,← mulVec_mulVec,ih,h]

/-- Intertwining also passes to finite-dimensional evolution, without
assuming the smaller matrix is Hermitian for the ordinary inner product. -/
theorem exponential {H : Matrix V V ℂ} {K : Matrix W W ℂ}
    (f : (W → ℂ) →ₗ[ℂ] (V → ℂ))
    (h : ∀ z, H *ᵥ f z = f (K *ᵥ z)) (z : W → ℂ) (t : ℝ) :
    HamiltonianEvolution H t *ᵥ f z = f (HamiltonianEvolution K t *ᵥ z) := by
  let c : ℂ := -Complex.I * (t:ℂ)
  let u := evaluate (f z)
  let v := f.comp (evaluate z)
  have hu := ((NormedSpace.expSeries_summable' (𝕂 := ℂ) (c • H)).hasSum.map
    u.toAddMonoidHom u.continuous_of_finiteDimensional).tsum_eq
  have hv := ((NormedSpace.expSeries_summable' (𝕂 := ℂ) (c • K)).hasSum.map
    v.toAddMonoidHom v.continuous_of_finiteDimensional).tsum_eq
  change u (NormedSpace.exp (c • H)) = v (NormedSpace.exp (c • K))
  rw [NormedSpace.exp_eq_tsum ℂ,NormedSpace.exp_eq_tsum ℂ]
  refine hu.symm.trans (Eq.trans ?_ hv)
  apply tsum_congr
  intro p
  change ((p.factorial:ℂ)⁻¹ • (c • H)^p) *ᵥ f z =
    f (((p.factorial:ℂ)⁻¹ • (c • K)^p) *ᵥ z)
  simp only [smul_pow,smul_mulVec,iterate f h,map_smul]

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
