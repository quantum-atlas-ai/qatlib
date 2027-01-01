/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Diagram
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dimension and normalization of every colored vertex space

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}
variable {D : Diagram s d} {r : Label m → Fin s} {f : Vertex m → Fin d}


/-- Sizes as positive real normalization factors. -/
def Diagram.mass (D : Diagram s d) (c : Fin d) : ℝ := D.size c

/-- The coefficient used to expand a single normalized cell. -/
def Diagram.scale (D : Diagram s d) (c : Fin d) : ℂ := (Real.sqrt (D.mass c):ℂ)⁻¹

/-- Isometric embedding of normalized coordinates. -/
def Diagram.embed (D : Diagram s d) (f : Vertex m → Fin d) := colors f D.mass

/-- The actual d-dimensional subspace of the physical Hilbert space. -/
def Diagram.space (D : Diagram s d) (f : Vertex m → Fin d) :=
  LinearMap.range (D.embed f).toLinearMap

/-- Entry of a normalized color vector in the original coordinates. -/
theorem Diagram.embed_at (D : Diagram s d) (f : Vertex m → Fin d)
    (x : EuclideanSpace ℂ (Fin d)) (v : Vertex m) :
    D.embed f x v = D.scale (f v) * x (f v) := rfl

/-- Positivity of every normalization factor. -/
theorem Realized.positive (h : Realized D r f) (c : Fin d) : 0 < D.mass c := by
  unfold Diagram.mass
  exact_mod_cast h.2.2.2.2 c

/-- The interval of valid parameters is enforced by nonempty colors. -/
theorem Realized.width_pos (h : Realized D r f) (c : Fin d) : 0 < D.width c :=
  Nat.pos_of_mul_pos_left (h.2.2.2.2 c)

/-- Each normalized color basis vector is precisely the uniform state
on its physical cell. -/
theorem Realized.basis (h : Realized D r f) (c : Fin d) :
    D.embed f (ket c) = uniform (classes f {c}) := by
  have he : (classes f {c}).card = D.size c := by
    simpa [classes] using h.counts c
  ext1 v
  rw [Diagram.embed_at,ket_at,uniform,he,PiLp.smul_apply,smul_eq_mul,ind_at]
  by_cases hv : f v = c <;> simp [classes,hv,Diagram.scale,Diagram.mass,ρ]

/-- The normalized cell embedding preserves the full Hilbert norm. -/
theorem Realized.isometry (h : Realized D r f) (x : EuclideanSpace ℂ (Fin d)) :
    ‖D.embed f x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [Diagram.embed_at]
  rw [h.counts.sum (fun c => ‖D.scale c * x c‖^2)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hp := h.positive c
  change D.mass c * ‖D.scale c * x c‖^2 = ‖x c‖^2
  rw [Diagram.scale,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,inv_pow,Real.sq_sqrt hp.le,
    ← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

/-- Every displayed direction is an independent direction of the physical space. -/
theorem Realized.dimension (h : Realized D r f) :
    Module.finrank ℂ (D.space f) = d := by
  have hi : Function.Injective (D.embed f).toLinearMap := by
    intro x y e
    have he : D.embed f x = D.embed f y := e
    have hz := h.isometry (x-y)
    rw [map_sub,he,sub_self,norm_zero] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp hz.symm)
  rw [Diagram.space,LinearMap.finrank_range_of_inj hi,finrank_euclideanSpace_fin]

end Qatlib.Papers.WongMultimark16.Search.Physical
