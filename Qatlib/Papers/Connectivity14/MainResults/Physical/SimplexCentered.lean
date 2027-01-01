/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The centered physical operator at either resonance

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

/-- Positive rescaling of the adjacency plus the mark, with the
unmarked uniform energy removed. -/
def centered (u : Vertex m) (b : ℝ) :=
  op (adjacency m + (b:ℂ) • mark u - (m:ℂ) • 1)

/-- Action on any input state. -/
theorem center_act (u : Vertex m) (b : ℝ) (w : Vec m) :
    centered u b w = op (adjacency m) w + (b:ℂ) • (w u • ket u) - (m:ℂ) • w := by
  rw [← mark_value]
  simp only [centered,map_sub,map_add,map_smul,map_one]
  rfl

/-- The physical energy of the unmarked uniform eigenstate. -/
def energy (m : ℕ) (γ : ℝ) := -γ*(m:ℝ)

/-- The Schrodinger generator differs by an exact shift and scaling. -/
theorem shift (u : Vertex m) (w : Vec m) (hb : γ*b = 1) :
    op (search u γ) w - (energy m γ:ℂ) • w = (-(γ:ℂ)) • centered u b w := by
  have he : (γ:ℂ)*b = 1 := by exact_mod_cast hb
  have h : op (search u γ) w =
      (-(γ:ℂ)) • op (adjacency m) w - op (mark u) w := by
    simp only [search,map_sub,map_smul]
    rfl
  rw [h,center_act,← mark_value,smul_sub,smul_add,← mul_smul,neg_mul,he]
  unfold energy
  push_cast
  module

/-- Centered action on the constant amplitude. -/
theorem center_flat (u : Vertex m) (b : ℝ) :
    centered u b (flat m) = ((b:ℂ)*(ρ m:ℂ)^2) • ket u := by
  rw [center_act,flat_action,flat_at]
  module

/-- Centered action on the marked clique. -/
theorem center_club (u : Vertex m) (b : ℝ) :
    centered u b (club u.1) = -club u.1 + column u.1 + ((b:ℂ)*ρ m) • ket u := by
  rw [center_act,club_action,club_at,ite_eq_left rfl]
  module

/-- Centered action on the column pointing into the marked clique. -/
theorem center_column (hm : 0 < m) (u : Vertex m) (b : ℝ) :
    centered u b (column u.1) = ((m:ℂ)*ρ m) • flat m -
      ((m:ℂ)+1) • column u.1 := by
  rw [center_act,column_action hm,column_at,ite_eq_right u.2.property,zero_smul,smul_zero]
  module

/-- Centered action on the marked vertex. -/
theorem center_ket (hm : 0 < m) (u : Vertex m) (b : ℝ) :
    centered u b (ket u) = ((m:ℂ)*ρ m) • club u.1 +
      ((b:ℂ)-m-1) • ket u + ket (flip u) := by
  rw [center_act,ket_action hm,ket_at,ite_eq_left rfl,one_smul]
  module

/-- The reversed marked vertex has a different row. -/
theorem center_flip (hm : 0 < m) (u : Vertex m) (b : ℝ) :
    centered u b (ket (flip u)) = ((m:ℂ)*ρ m) • club u.2.val -
      ((m:ℂ)+1) • ket (flip u) + ket u := by
  rw [center_act,ket_action hm,flip_flip,ket_at,ite_eq_right (flip_self u).symm,
    zero_smul,smul_zero]
  change ((m:ℂ)*ρ m) • club u.2.val - ket (flip u) + ket u + 0 -
    (m:ℂ) • ket (flip u) = _
  module

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
