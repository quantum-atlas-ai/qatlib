/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Disconnected
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Terminal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Success restricted to the component of the mark

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Boundary

open ScalarModels
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E s q : ℝ}

/-- Marked readout of the stationary nonneighbor part vanishes. -/
theorem outside (h : G.IsSRGWith n k l 0) (w : V) (γ t : ℝ) :
    walk (generator G w γ) t (WithLp.toLp 2 (far G w)) w = 0 := by
  have hv : op (generator G w γ) (WithLp.toLp 2 (far G w)) =
      ((0:ℝ):ℂ) • WithLp.toLp 2 (far G w) := by
    rw [immobile h w γ,Complex.ofReal_zero,zero_smul]
  rw [eigen hv,PiLp.smul_apply]
  simp [far]

/-- Every finite uniform search on such a graph is limited by the
initial mass of the marked component. -/
theorem accessible (h : G.IsSRGWith n k l 0) (w : V) (γ t : ℝ) :
    success G w γ t ≤ ((k:ℝ)+1)/n := by
  rw [laplacian h,split h w,map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,
    outside h,smul_zero,add_zero]
  have he := (PiLp.norm_apply_le (walk (generator G w γ) t (localInput G w n)) w).trans_eq
    (walk_norm (generator_hermitian h w γ) t _)
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (mass h w)

/-- With at least two components the probability cannot tend to one,
even when both parameters are chosen separately for each graph. -/
theorem half (h : G.IsSRGWith n k l 0) (hb : k+1 < n) (w : V) (γ t : ℝ) :
    success G w γ t ≤ 1/2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine (accessible h w γ t).trans ?_
  have he : 2*((k:ℝ)+1) ≤ n := by exact_mod_cast size_bound h hb
  rw [div_le_iff₀ hn]
  linarith

/-- In degree zero the marked ket has eigenvalue minus one. -/
theorem isolated (h : G.IsSRGWith n 0 l m) (w : V) (γ : ℝ) :
    op (generator G w γ) (ket w) = ((-1:ℝ):ℂ) • ket w := by
  have ha : neighbors G w = 0 := by
    ext v
    simp [neighbors_at,edgeless h]
  rw [action h,adjacent,ha,ket_at,ite_eq_left rfl,one_smul,Nat.cast_zero,
    zero_smul,sub_zero,smul_zero,zero_sub,Complex.ofReal_neg,Complex.ofReal_one,
    neg_smul,one_smul]

/-- For a zero degree graph the position of the marked vertex never
receives additional mass. -/
theorem empty (h : G.IsSRGWith n 0 l 0) (w : V) (γ t : ℝ) :
    success G w γ t = 1/(n:ℝ) := by
  have he : localInput G w n = (ρ n:ℂ) • ket w := by
    ext v
    simp [localInput,embed,near,SimpleGraph.adjMatrix_apply,edgeless h,marked,ket_at]
  rw [laplacian h,split h w,he,map_add,map_smul,map_smul,PiLp.add_apply,PiLp.smul_apply,
    PiLp.smul_apply,outside h,smul_zero,add_zero,eigen (isolated h w γ),PiLp.smul_apply,
    ket_at,ite_eq_left rfl,norm_smul,norm_smul,phase_norm,norm_one,one_mul,mul_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,rho_sq]

end Boundary

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
