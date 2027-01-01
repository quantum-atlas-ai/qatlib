/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Execution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Telescoping over the shifted exact inputs

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Each local defect is tested on the corresponding exact trajectory
input, including when the actual intermediate vectors leave the algebraic
domain. This only uses unitarity on the full space between steps. -/
theorem propagate (hU : Generated X U) (hz : Along U v z (Icc 0 t))
    (gs : List (Gate (Completion D))) {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ s ∈ Icc 0 t, ‖product gs (z s) - U δ (z s)‖ ≤ C)
    (r : ℕ) (hr : (r:ℝ)*δ ≤ t) :
    ‖product (List.replicate r gs).flatten (v : Completion D) - U (r*δ) v‖ ≤ r*C := by
  induction r with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_mul,hU.zero]
    change ‖(v : Completion D) - v‖ ≤ 0
    rw [sub_self,norm_zero]
  | succ r ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hr
    have hw : (r:ℝ)*δ ≤ t := by linarith
    have hi : (r:ℝ)*δ ∈ Icc 0 t := ⟨by positivity,hw⟩
    have hd := he _ hi
    rw [hz _ hi] at hd
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,add_comm ((r:ℝ)*δ),hU.add,
      List.replicate_succ,List.flatten_cons,compose]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (product gs (U (r*δ) v)) _).trans
      (add_le_add ?_ hd)
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact ih hw

/-- Dividing a homogeneous remainder of degree m+1 over a positive
integer number of segments gives exactly the factor r⁻ᵐ. -/
theorem mesh (hr : 0 < h) (t C : ℝ) (m : ℕ) :
    h * (C * (t/h)^(m+1)) = C * t^(m+1) / h^m := by
  rw [div_pow,pow_succ h]
  field_simp

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
