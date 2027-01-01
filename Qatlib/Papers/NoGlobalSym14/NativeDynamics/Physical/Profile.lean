/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Graph
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Correction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounded correction on the neighbor set

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E : ℝ}

/-- Each vertex adjacent to w occurs with amplitude one. -/
def neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 (near G w)

/-- The vertex-space solution anchored to zero off the closed
neighborhood of the mark. -/
def partner (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (n k m : ℕ) :=
  ket w + (offset n k m:ℂ) • neighbors G w

omit [Fintype V] [DecidableEq V] in
/-- The neighbor shell is an indicator function. -/
theorem neighbors_at (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) :
    neighbors G w v = if G.Adj v w then 1 else 0 := by
  simp [neighbors,near,SimpleGraph.adjMatrix_apply]

omit [Fintype V] in
/-- The correction is supported away from the marked point. -/
theorem partner_at (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (n k m : ℕ) :
    partner G w n k m w = 1 := by
  simp [partner,ket_at,neighbors_at]

omit [DecidableEq V] in
/-- Exact norm of the neighbor indicator. -/
theorem neighbors_norm (h : G.IsSRGWith n k l m) (w : V) : ‖neighbors G w‖ = Real.sqrt k := by
  have he : ‖neighbors G w‖^2 = (k:ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [neighbors_at,apply_ite norm,norm_one,norm_zero,ite_pow,one_pow,
      zero_pow (by decide : 2 ≠ 0),mul_one] using sum_near G w h 1
  rw [← he,Real.sqrt_sq (norm_nonneg _)]

/-- An explicit small norm without knowing the graph family. -/
theorem partner_close (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) :
    ‖partner G w n k m - ket w‖ ≤ 2*ρ k := by
  obtain ⟨hp,he,_⟩ := offset_bound h hk hb hm
  rw [partner,add_sub_cancel_left,norm_smul,neighbors_norm h,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)).trans_eq ?_
  have ht : (0:ℝ) < k := by exact_mod_cast hk
  unfold ρ
  field_simp
  rw [Real.sq_sqrt ht.le]

/-- Physical adjacency on the marked ket. -/
theorem adjacent (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    op (G.adjMatrix ℂ) (ket w) = neighbors G w := by
  ext v
  rw [at_vertex,mulVec,dotProduct]
  simp only [ket_at,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

/-- Physical adjacency on the full neighbor shell. -/
theorem adjacent_twice (h : G.IsSRGWith n k l m) (w : V) :
    op (G.adjMatrix ℂ) (neighbors G w) =
      (k:ℂ) • ket w + (l:ℂ) • neighbors G w + (m:ℂ) • WithLp.toLp 2 (far G w) := by
  ext v
  rw [at_vertex]
  have he := congrFun (adjacency_near G w h) v
  simp only [Pi.add_apply,Pi.smul_apply,marked,Pi.single_apply] at he
  rw [PiLp.add_apply,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,PiLp.smul_apply,ket_at]
  exact he

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
