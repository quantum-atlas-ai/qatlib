/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparseControls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local power bounds from the principal direction and the spectral remainder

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


/-- Bound higher powers of the same small parameter by lower ones. -/
theorem Controls.lower_power (h : Controls G v a t) {l r : ℕ} (hk : l ≤ r) :
    small m^r ≤ small m^l :=
  pow_le_pow_of_le_one (small_pos h.1).le (by linarith [h.2.1]) hk

/-- The actual input may replace the principal vector at a small cost. -/
theorem Controls.input (h : Controls G v a t) :
    ‖v-initial (Site m)‖ ≤ 8*small m^7 := by
  linarith [h.aligned.close,h.2.2.1]

/-- Pointwise bound simultaneously for every possible mark. -/
theorem Controls.component (h : Controls G v a t) (i : Site m) :
    ‖⟪v,ket i⟫_ℂ‖ ≤ 2*small m^64 := by
  have hu := h.2.2.2.1.entry i
  rw [show Fintype.card (Site m) = order m from Fintype.card_fin _,rho_order,abs_le] at hu
  have hw := radius_small h.1 h.2.1 h.2.2.1
  linarith [hu.2,mul_le_mul_of_nonneg_right hw (pow_nonneg (small_pos h.1).le 64)]

/-- The norm of bulk adjacency on the entire register. -/
theorem Controls.operator (h : Controls G v a t) (z : EuclideanSpace ℂ (Site m)) :
    ‖op (bulk G) z‖ ≤ 2*‖z‖ := by
  refine (h.aligned.1.contract z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith [radius_small h.1 h.2.1 h.2.2.1]

/-- Exact degree dependence of the one-step return. -/
theorem Controls.local_square (h : Controls G v a t) (i : Site m) :
    ‖op (bulk G) (ket i)‖^2 = valence G i/degree m^2 := by
  rw [bulk_eq G h.1,outgoing]

/-- One-step outgoing norm at every vertex. -/
theorem Controls.first (h : Controls G v a t) (i : Site m) :
    ‖op (bulk G) (ket i)‖ ≤ 2*small m^8 := by
  have hp := degree_pos h.1
  have hu := small_pos h.1
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [h.local_square,div_le_iff₀ (by positivity)]
  have he : (2*small m^8)^2 * degree m^2 = 4*degree m := by
    have := h.1
    rw [small_pow,degree]
    field_simp
    ring
  rw [he]
  linarith [(h.degree_interval i).2]

/-- Short powers up to the third are already small in vector norm. -/
theorem Controls.short (h : Controls G v a t) (i : Site m) (k : ℕ) :
    ‖op (bulk G^(k+1)) (ket i)‖ ≤ 2^(k+1)*small m^8 := by
  induction k with
  | zero =>
    simpa using h.first i
  | succ k ih =>
    rw [pow_succ' (bulk G) (k+1),map_mul,pow_succ' (2:ℝ) (k+1),mul_assoc]
    exact (h.operator _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- Despite an order-one top level, the fourth local vector has norm
of order at most m⁻²⁸. -/
theorem Controls.fourth (h : Controls G v a t) (i : Site m) :
    ‖op (bulk G^4) (ket i)‖ ≤ 20032*small m^28 := by
  have hr := h.aligned.levels.1
  have hu : 5 * radius (order m) (density m) ≤ 10*small m^7 := by linarith [h.2.2.1]
  have hv := pow_le_pow_left₀ (by positivity) hu 4
  refine (h.aligned.site_power (ket_norm i) 4).trans ?_
  linarith [h.component i,h.lower_power (by decide : 28 ≤ 64)]

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
