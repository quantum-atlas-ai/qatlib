/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Overlaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full trajectory from two genuine orthogonal eigenstates

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open ScalarModels
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E s q : ℝ}

/-- Equal coefficients in the two-branch approximation. -/
def equal (u v : EuclideanSpace ℂ V) :=
  ((Real.sqrt 2:ℂ) / 2) • (u+v)

/-- The equal combination is close to the physical input uniformly
over every graph with the given parameters. -/
theorem initial_pair {u v : EuclideanSpace ℂ V} {r : ℝ}
    (hu : accurate G w n k m (-1) r u) (hv : accurate G w n k m 1 s v) :
    ‖initial V - equal u v‖ ≤ radius n k := by
  have h := (norm_add_le _ _).trans (add_le_add hu.2.2.2 hv.2.2.2)
  have he : (Real.sqrt 2:ℂ) • u - (initial V - ((-1:ℝ):ℂ) • ket w) +
      ((Real.sqrt 2:ℂ) • v - (initial V - ((1:ℝ):ℂ) • ket w)) =
      (2:ℂ) • (equal u v - initial V) := by
    unfold equal
    push_cast
    module
  rw [he,norm_smul,Complex.norm_ofNat,norm_sub_rev] at h
  linarith only [h]

omit [DecidableEq V] in
/-- Remove the component in a given unit direction. -/
theorem deflate {u v : EuclideanSpace ℂ V} (hu : ‖u‖ = 1) :
    ‖v - ⟪u,v⟫_ℂ • u‖ ≤ ‖v‖ := by
  have he := norm_sub_sq (𝕜:=ℂ) (⟪u,v⟫_ℂ • u) v
  rw [norm_sub_rev,norm_smul,hu,mul_one,inner_smul_left,RCLike.re_to_complex,
    Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re] at he
  nlinarith only [he,sq_nonneg ‖⟪u,v⟫_ℂ‖,norm_nonneg v]

omit [DecidableEq V] in
/-- The two exact projections minimize the norm of the discarded
component compared with the proposed equal combination. -/
theorem residual {u v : EuclideanSpace ℂ V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : ⟪u,v⟫_ℂ = 0) (x : EuclideanSpace ℂ V) :
    ‖x - (⟪u,x⟫_ℂ • u + ⟪v,x⟫_ℂ • v)‖ ≤ ‖x - equal u v‖ := by
  let d := x - equal u v
  have hp : ⟪v,u⟫_ℂ = 0 := by rw [← inner_conj_symm,ho,map_zero]
  have h := (deflate (v:=d-⟪u,d⟫_ℂ • u) hv).trans (deflate (v:=d) hu)
  have he : d - ⟪u,d⟫_ℂ • u - ⟪v,d-⟪u,d⟫_ℂ • u⟫_ℂ • v =
      x - (⟪u,x⟫_ℂ • u + ⟪v,x⟫_ℂ • v) := by
    unfold d equal
    simp only [inner_sub_right,inner_add_right,inner_smul_right,ho,hp,
      inner_self_eq_norm_sq_to_K,hu,hv,one_pow,RCLike.ofReal_one]
    module
  rwa [he] at h

/-- The true eigenvalues and the actual projection coefficients
describe the entire evolution, uniformly even beyond search times. -/
theorem all_times (h : G.IsSRGWith n k l m) (hn : 65536 ≤ n)
    {u v : EuclideanSpace ℂ V} {r : ℝ}
    (hu : accurate G w n k m (-1) r u) (hv : accurate G w n k m 1 s v) (t : ℝ) :
    ‖walk (driven G w n k m) t (initial V) -
      (⟪u,initial V⟫_ℂ • (phase (ρ n*r) t • u) +
       ⟪v,initial V⟫_ℂ • (phase (ρ n*s) t • v))‖ ≤ radius n k := by
  have hh : (driven G w n k m).IsHermitian := generator_hermitian h w _
  have he := residual hu.1 hv.1 (distinct h hn hu hv) (initial V)
  rw [← eigen hu.2.1 t,← eigen hv.2.1 t,← map_smul,← map_smul,← map_add,
    ← map_sub,walk_norm hh]
  exact he.trans (initial_pair hu hv)

/-- Decay of the error in the exact two-mode expansion. -/
theorem radius_limit {N K : ℕ → ℕ} (hn : Tendsto N atTop atTop) (hk : Tendsto K atTop atTop) :
    Tendsto (fun i => radius (N i) (K i)) atTop (𝓝 0) := by
  simpa [radius] using ((rho_limit.comp hk).const_mul 4).add ((rho_limit.comp hn).const_mul 238)

end Spectrum

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
