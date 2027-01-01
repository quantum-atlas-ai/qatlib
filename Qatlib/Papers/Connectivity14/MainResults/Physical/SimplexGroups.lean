/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexStates
public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact projections on the normalized color states

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

/-- One of the seven normalized color states, embedded on actual vertices. -/
def group (u : Vertex m) (k : Fin 7) : Vec m := embed u (ket k)

/-- A normalized color state is constant exactly on its own group. -/
theorem group_at (u v : Vertex m) (k : Fin 7) :
    group u k v = if cell u v = k then (Real.sqrt (sizes m k):ℂ)⁻¹ else 0 := by
  rw [group,embed_coord,pull,unscale,mulVec_diagonal,ket_at]
  by_cases h : cell u v = k <;> simp [h]

/-- Each normalized color state has unit norm. -/
theorem group_norm (hm : 3 ≤ m) (u : Vertex m) (k : Fin 7) :
    ‖group u k‖ = 1 := (norm_embed hm u (ket k)).trans (ket_norm _)

/-- The projection coefficient of a vector constant on a cell is its
common amplitude multiplied by the square root of the cell size. -/
theorem overlap (hm : 3 ≤ m) (u : Vertex m) (k : Fin 7) (w : Vec m) {z : ℂ}
    (hw : ∀ v, cell u v = k → w v = z) :
    ⟪group u k,w⟫_ℂ = (Real.sqrt (sizes m k):ℂ) * z := by
  have hp := sizes_pos hm k
  have hn : (Real.sqrt (sizes m k):ℂ) ≠ 0 := by positivity
  have hc : ((Finset.univ.filter (fun v => cell u v = k)).card:ℂ) =
      (Real.sqrt (sizes m k):ℂ)^2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hp.le,← counts u k,Complex.ofReal_natCast]
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  have he : ∀ v, w v * (star (group u k v)) =
      if cell u v = k then z*(Real.sqrt (sizes m k):ℂ)⁻¹ else 0 := by
    intro v
    rw [group_at]
    by_cases hv : cell u v = k
    · simp [hv,hw v hv]
    · simp [hv]
  simp only [Pi.star_apply,he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hc]
  field_simp

/-- The actual target of the first stage, excluding the marked vertex. -/
def blue (u : Vertex m) := group u 1

/-- All vertices of the blue group belong to the marked clique. -/
theorem blue_club (h : cell u v = 1) : v.1 = u.1 := by
  unfold cell at h
  split_ifs at h <;> grind

/-- The target is the normalized superposition of all unmarked members
of the marked clique. -/
theorem blue_at (u v : Vertex m) :
    blue u v = if v.1 = u.1 ∧ v ≠ u then (Real.sqrt ((m:ℝ)-1):ℂ)⁻¹ else 0 := by
  have hc : cell u v = 1 ↔ v.1 = u.1 ∧ v ≠ u := by
    rw [ne_eq,same]
    unfold cell
    split_ifs <;> grind
  simp [blue,group_at,hc,sizes]

/-- Explicit transfer error incurred by using a complete row in place
of the marked vertex's unmarked clique-neighbor superposition. -/
theorem blue_error (hm : 3 ≤ m) (u : Vertex m) : ‖club u.1 - blue u‖ ≤ 2*ρ m := by
  have hp : 0 < m := by omega
  have hn : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs : 0 ≤ (m:ℝ)-1 := by linarith
  have hb : ⟪blue u,club u.1⟫_ℂ = ((Real.sqrt ((m:ℝ)-1)*ρ m:ℝ):ℂ) := by
    rw [Complex.ofReal_mul]
    exact overlap hm u 1 (club u.1) (fun v h => by rw [club_at,ite_eq_left (blue_club h)])
  have he : (Real.sqrt ((m:ℝ)-1)*ρ m)^2 = 1-(ρ m)^2 := by
    rw [mul_pow,Real.sq_sqrt hs,sub_mul,rho_square hp,one_mul]
  have hx := norm_sub_sq (𝕜:=ℂ) (blue u) (club u.1)
  rw [hb,RCLike.re_to_complex,Complex.ofReal_re,club_norm hp,blue,group_norm hm] at hx
  have hz := mul_nonneg (Real.sqrt_nonneg ((m:ℝ)-1)) (rho_pos hp).le
  have hh : Real.sqrt ((m:ℝ)-1)*ρ m ≤ 1 := by nlinarith
  rw [norm_sub_rev,blue]
  nlinarith [mul_nonneg hz (sub_nonneg.mpr hh),rho_pos hp]

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
