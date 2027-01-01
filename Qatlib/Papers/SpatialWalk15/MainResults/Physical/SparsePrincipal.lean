/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TopNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Testing the reciprocal of the observed largest eigenvalue

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε δ η σ : ℝ}
variable {G : Sample m} {v y z : EuclideanSpace ℂ (Site m)} {i j : Site m}


/-- The actual adjacency matrix, including the scale d. -/
theorem Controls.unscaled (h : Controls G v a t) :
    Principal (G.adjMatrix ℂ) v (a*degree m) := by
  have hu := h.principal
  rw [bulk_eq G h.1] at hu
  exact principal_adjacency G (degree_pos h.1) hu

/-- The normalized free generator has small absolute spectral ratio. -/
theorem Controls.gap (h : Controls G v a t) :
    Gap (byTop (bulk G) a) v (10*radius (order m) (density m)) :=
  h.aligned.gap (radius_small h.1 h.2.1 h.2.2.1)

/-- The outgoing column at scale λ₁ remains large compared with the
square root of the prepared overlap. -/
theorem Controls.column_lower (h : Controls G v a t) (i : Site m) :
    small m^8/2 ≤ ‖op (byTop (bulk G) a) (ket i)‖ := by
  have ha : 0 < a := by linarith [h.aligned.levels.2.1]
  have hd := degree_pos h.1
  have hs := small_pos h.1
  rw [byTop,map_smul,_root_.smul_apply,scale_norm,abs_of_pos (inv_pos.mpr ha),
    le_inv_mul_iff₀ ha]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [h.local_square,le_div_iff₀ (by positivity)]
  have he : (a*(small m^8/2))^2 * degree m^2 = a^2/4*degree m := by
    have := h.1
    rw [small_pow,degree]
    field_simp
    norm_num
  rw [he]
  have hb : a^2/4 ≤ 9/10 := by nlinarith [h.aligned.levels.2.2.1]
  exact (mul_le_mul_of_nonneg_right hb hd.le).trans (h.degree_interval i).1

/-- At this uncorrected rate even the true top eigenstate has small
success amplitude at every mark and time. -/
theorem Controls.principal_peak (h : Controls G v a t) (i : Site m) (r : ℝ) :
    ‖⟪ket i,walk (((-1:ℝ):ℂ) • plusOracle (byTop (bulk G) a) 1 (ket i)) r v⟫_ℂ‖ ≤
      8*small m^24 := by
  have hs := small_pos h.1
  have he : ⟪ket i,op (byTop (bulk G) a) (ket i)⟫_ℂ = 0 := by
    rw [byTop,bulk_eq G h.1,map_smul,_root_.smul_apply,inner_smul_right,scaled_loopless,mul_zero]
  have hf := fixed_amplitude h.gap.hermitian h.gap.contract h.gap.unit h.gap.top
    (ket_norm i) he r (-1)
  have hu := h.component i
  rw [← inner_conj_symm,Complex.norm_conj] at hu
  have hv : Real.sqrt (2*‖⟪ket i,v⟫_ℂ‖) ≤ 2*small m^32 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    linarith
  have hx := (mul_le_mul_of_nonneg_left (h.column_lower i) (norm_nonneg _)).trans hf
  apply le_of_mul_le_mul_right _ (show 0 < small m^8/2 by positivity)
  linarith [h.lower_power (by decide : 32 ≤ 64)]

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
