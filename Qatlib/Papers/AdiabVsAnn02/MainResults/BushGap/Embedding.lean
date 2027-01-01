/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Blocks
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Evolution
public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightDynamics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The root-preserving isometric embedding into all bit strings

The embedding does not depend on the path parameter. Acting separately
on the two root branches preserves the complete Euclidean norm, and the
full qubit Hamiltonian intertwines with the ordered sector Hamiltonian.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Annealing LinearEvolution
open scoped Matrix.Norms.L2Operator

/-- Full Hilbert space with the root and all ordinary strings. -/
abbrev Full (n : ℕ) := EuclideanSpace ℂ (FullSite n)

/-- Real expansion to the two ordinary-bit cubes. -/
def matrix (n : ℕ) := both (WeightSector.basis n)

/-- Complex linear extension of the real expansion matrix. -/
def expand (n : ℕ) : Sector n →L[ℂ] Full n :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℂ)
    ((matrix n).map Complex.ofRealHom))

/-- Leaf-weight amplitudes in one of the two root branches. -/
def slice (v : Sector n) (a : Fin 2) : EuclideanSpace ℂ (Fin (n+1)) :=
  WithLp.toLp 2 (fun i => v (a,i))

/-- Expansion at a root label acts only on its own leaf vector. -/
theorem expand_apply (v : Sector n) (a : Fin 2) (z : Bits n) :
    expand n v (a,z) = WeightSector.embed n (slice v a) z := by
  change (((matrix n).map Complex.ofRealHom) *ᵥ v.ofLp) (a,z) =
    (((WeightSector.basis n).map Complex.ofRealHom) *ᵥ (slice v a).ofLp) z
  unfold mulVec dotProduct
  rw [Fintype.sum_prod_type]
  fin_cases a <;> simp [Fin.sum_univ_two,matrix,both,slice]

/-- Expansion is an isometry on the entire complex sector. -/
theorem expand_norm (v : Sector n) : ‖expand n v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [expand_apply]
  have h := congrArg (fun x : ℝ => x^2) (WeightSector.isometry (slice v a))
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h

/-- Expansion of a real vector agrees with ordinary matrix multiplication. -/
theorem expand_ket (v : Site n → ℝ) :
    expand n (ket v) = ket (matrix n *ᵥ v) := by
  apply WithLp.ofLp_injective
  funext z
  change (((matrix n).map Complex.ofRealHom) *ᵥ (Complex.ofRealHom ∘ v)) z = _
  rw [← RingHom.map_mulVec]
  rfl

/-- The full physical action on expanded states equals expansion of
the actual two-chain Hamiltonian action. -/
theorem expand_action (d s : ℝ) (v : Sector n) :
    lift (fullMatrix n d s) (expand n v) = expand n (generator n d s v) := by
  apply WithLp.ofLp_injective
  change ((fullMatrix n d s).map Complex.ofRealHom) *ᵥ
      (((matrix n).map Complex.ofRealHom) *ᵥ v.ofLp) =
    ((matrix n).map Complex.ofRealHom) *ᵥ
      (((bushHLam n d s).map Complex.ofRealHom) *ᵥ v.ofLp)
  rw [mulVec_mulVec,mulVec_mulVec,← Matrix.map_mul,← Matrix.map_mul,matrix,intertwine]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
