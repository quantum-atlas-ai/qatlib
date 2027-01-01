/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightPath
public import Qatlib.Papers.AdiabVsAnn02.MainResults.LinearMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Complex isometry and Hamiltonian action

The embedding is independent of time, field and cost function.
The intertwining relation transfers the prescribed spin evolution
to the actual bit Hamiltonian.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.WeightSector

open Annealing Matrix LinearEvolution Real
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

/-- The complex linear embedding of the symmetric weight coordinates
in the Hilbert space indexed by all bit strings. -/
def embed (n : ℕ) : EuclideanSpace ℂ (Fin (n+1)) →L[ℂ] EuclideanSpace ℂ (Bits n) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℂ)
    ((basis n).map Complex.ofRealHom))

/-- The restriction to a single string divides its layer amplitude
by the square root of the number of strings on that layer. -/
theorem embed_apply (v : EuclideanSpace ℂ (Fin (n+1))) (z : Bits n) :
    embed n v z = ((√(Nat.choose n (index z).val:ℝ):ℝ):ℂ)⁻¹*v (index z) := by
  change (((basis n).map Complex.ofRealHom) *ᵥ v.ofLp) z = _
  unfold mulVec dotProduct
  rw [Finset.sum_eq_single_of_mem (index z) (Finset.mem_univ _)]
  · simp [basis]
  · intro i _ hi
    simp [basis,hi]

/-- Expansion preserves the physical Hilbert norm for every complex
vector in the compressed space. -/
theorem isometry (v : EuclideanSpace ℂ (Fin (n+1))) :
    ‖embed n v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  let f (i : Fin (n+1)) := ‖((√(Nat.choose n i.val:ℝ):ℝ):ℂ)⁻¹*v i‖^2
  have he (z : Bits n) : ‖(embed n v).ofLp z‖^2 = f (index z) := by
    rw [embed_apply]
  simp only [he]
  rw [grouped]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := Nat.choose_pos (show i.val ≤ n by omega)
  unfold f
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    mul_pow,inv_pow,sq_sqrt (by positivity),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

/-- The complexified physical Hamiltonian applied to an expanded
vector is expansion of the reduced spin Hamiltonian applied first. -/
theorem action (F : ℕ → ℝ) (d s : ℝ) (v : EuclideanSpace ℂ (Fin (n+1))) :
    lift (full n F d s) (embed n v) = embed n (lift (reduced n F d s) v) := by
  apply WithLp.ofLp_injective
  change ((full n F d s).map Complex.ofRealHom) *ᵥ
      (((basis n).map Complex.ofRealHom) *ᵥ v.ofLp) =
    ((basis n).map Complex.ofRealHom) *ᵥ
      (((reduced n F d s).map Complex.ofRealHom) *ᵥ v.ofLp)
  rw [mulVec_mulVec,mulVec_mulVec,← Matrix.map_mul,← Matrix.map_mul,intertwines]

/-- At the unique all-zero string no multiplicity correction occurs. -/
theorem zero_string (v : EuclideanSpace ℂ (Fin (n+1))) :
    embed n v (fun _ => false) = v 0 := by
  have h : index (fun _ : Fin n => false) = 0 := by
    exact Fin.ext ((weight_zero _).mpr rfl)
  simp [embed_apply,h]

end Qatlib.Papers.AdiabVsAnn02.MainResults.WeightSector
