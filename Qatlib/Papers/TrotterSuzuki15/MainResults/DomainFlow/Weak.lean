/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Finite
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weak derivatives and closed sublevels from the skew pairings
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Skew symmetry on the common domain, without any closure or
bounded-operator assumption. -/
def Skew (Y : Operator D) := ∀ u v, ⟪u, Y v⟫ = -⟪Y u, v⟫

/-- Every generator of the domain flows is skew by differentiation
of the preserved inner product at zero. -/
theorem Flow.skew (g : Flow D) : Skew g.gen := by
  intro u v
  have h := (g.origin u).inner ℂ (g.origin v)
  simp only [g.zero,LinearIsometryEquiv.inner_map_map] at h
  exact eq_neg_of_add_eq_zero_left (h.unique (hasDerivAt_const 0 _))

/-- Norm bounds may be checked against all vectors of the same
domain, by taking the vector itself as the final test. -/
theorem weak_iff (v : D) {C : ℝ} (hc : 0 ≤ C) :
    ‖v‖ ≤ C ↔ ∀ w : D, ‖⟪w, v⟫‖ ≤ ‖w‖ * C := by
  refine ⟨fun h w => (norm_inner_le_norm w v).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)),?_⟩
  intro h
  have hh := h v
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg
    (norm_nonneg _),sq] at hh
  rcases (norm_nonneg v).eq_or_lt with hz|hp
  · exact hz ▸ hc
  exact le_of_mul_le_mul_left hh hp

/-- A fixed test vector moves the unbounded observable to the
other side. The scalar derivative hence needs only the domain
group law and the skew pairing. -/
theorem Skew.weak_derivative {Y : Operator D} (h : Skew Y) (g : Flow D)
    (w v : D) (t : ℝ) :
    HasDerivAt (fun s => ⟪w, Y (g.act s v)⟫) ⟪w, Y (g.act t (g.gen v))⟫ t := by
  have he := ((hasDerivAt_const t (Y w)).inner ℂ (g.velocity v t)).neg
  simpa only [h w,inner_zero_left,add_zero] using! he

/-- Pointwise height as a finite maximum over represented directions. -/
def observed {J : Type} [Fintype J] (H : J → Operator D) (g : Flow D)
    (v : D) (s : ℝ) := ‖fun i => H i (g.act s v)‖

/-- Skew symmetry implies closed height sublevels before any
strong continuity of the observed orbit is known. -/
theorem observed_closed {J : Type} [Fintype J] {H : J → Operator D}
    (h : ∀ i, Skew (H i)) (g : Flow D) (v : D) (n : ℕ) :
    IsClosed {s | observed H g v s ≤ n} := by
  have he : {s | observed H g v s ≤ n} =
      ⋂ i, ⋂ w : D, {s | ‖⟪w, H i (g.act s v)⟫‖ ≤ ‖w‖*(n:ℝ)} := by
    ext s
    simp only [mem_ofPred_eq,observed,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n),
      weak_iff _ (Nat.cast_nonneg n),mem_iInter]
  rw [he]
  refine isClosed_iInter fun i => isClosed_iInter fun w => ?_
  have hc : Continuous (fun s => ⟪w, H i (g.act s v)⟫) :=
    continuous_iff_continuousAt.mpr fun s => ((h i).weak_derivative g w v s).continuousAt
  exact isClosed_le hc.norm continuous_const

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
