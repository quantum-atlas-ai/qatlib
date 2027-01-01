/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Realization
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Decoupling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The rotated third direction in the full vertex space

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Cells

open Qatlib.Foundations.PureStateMath
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t : ℝ}

/-- The normalized three-cell map as a complex linear isometry. -/
def inclusion (h : G.IsSRGWith n k l m) (hk : 0 < k) (hb : 0 < n-k-1) (w : V) :
    EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] EuclideanSpace ℂ V where
  toFun x := normalizedEmbed G w k (n-k-1) x.ofLp
  map_add' x y := by
    ext i
    simp [normalizedEmbed,unscale,embed,add_div]
    ring
  map_smul' a x := by
    ext i
    simp [normalizedEmbed,unscale,embed]
    ring
  norm_map' x := normalized_isometry G w h hk hb x.ofLp

/-- The prepared vector is the exact image of its three coefficients. -/
theorem include_start (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : 0 < n-k-1) (w : V) :
    inclusion h hk hb w (start3 n k (n-k-1)) = initial V := by
  change normalizedEmbed G w k (n-k-1) (uniformCoeffs n k (n-k-1)) = _
  rw [actual_uniform G w hk hb]
  ext i
  rw [initial_at h]
  simp [ρ]

/-- The marked ket is the image of the first coordinate vector. -/
theorem include_mark (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : 0 < n-k-1) (w : V) :
    inclusion h hk hb w (ket 0) = ket w := by
  change normalizedEmbed G w k (n-k-1) (ket 0).ofLp = _
  ext i
  by_cases hi : i = w <;> simp [normalizedEmbed,unscale,embed,marked,ket_at,hi]

/-- Third column with the sign convention in the original change of basis. -/
def perpendicular (k b : ℕ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (fun i => (rotate k b i 2:ℂ))

/-- Orthogonality in the three-coordinate space. -/
theorem third_orthogonal (n k b : ℕ) :
    ⟪perpendicular k b,start3 n k b⟫_ℂ = 0 ∧
    ⟪perpendicular k b,ket 0⟫_ℂ = 0 := by
  constructor <;> rw [EuclideanSpace.inner_eq_star_dotProduct] <;>
    simp [dotProduct,Fin.sum_univ_three,perpendicular,start3,uniformCoeffs,rotate,frame,
      cellScales,ket_at]
  ring

/-- Normalization in the three-coordinate space. -/
theorem third_norm {k b : ℕ} (hk : 0 < k) (hb : 0 < b) :
    ‖perpendicular k b‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three,perpendicular,rotate,frame,Complex.norm_real,
    Real.norm_eq_abs,div_pow,sq_abs,Real.sq_sqrt (by positivity : (0:ℝ) ≤ k+b)]
  field_simp
  ring

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
