/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Root
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An orthogonal parametrization of every physical two-chain vector
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Real Matrix Finset BushGap Tunneling Coherent

variable {n : ℕ} {d s : ℝ}

/-- Any sequence of n+1 amplitudes extends to ordinary natural indices. -/
theorem extend_clip (v : Fin (n+1) → ℝ) : ∃ x : ℕ → ℝ, clip n x = v := by
  refine ⟨fun i => if h : i < n+1 then v ⟨i,h⟩ else 0,?_⟩
  funext i
  simp only [clip,dite_eq_left i.isLt]

namespace Frame
variable (F : Frame d s)

/-- Each of the two rotated root components is further rotated on
the n ordinary sites and placed in its correct physical branch. -/
def physical (n : ℕ) (x y : ℕ → ℝ) (z : Site n) :=
  if z.1 = 0 then F.leafVec n (fun j => F.onRoot (x j) (y j)) z.2
  else F.leafVec n (fun j => F.offRoot (x j) (y j)) z.2

/-- The first chain has the root on. -/
theorem physical_on (n : ℕ) (x y : ℕ → ℝ) :
    branch (F.physical n x y) 0 = F.leafVec n (fun j => F.onRoot (x j) (y j)) := rfl

/-- The second chain has the root off. -/
theorem physical_off (n : ℕ) (x y : ℕ → ℝ) :
    branch (F.physical n x y) 1 = F.leafVec n (fun j => F.offRoot (x j) (y j)) := rfl

/-- Every vector of the physical sector is represented without loss.
No eigenspace restriction is imposed. -/
theorem full (v : Site n → ℝ) : ∃ x y : ℕ → ℝ, F.physical n x y = v := by
  obtain ⟨a,ha⟩ := extend_clip (turn F.P (branch v 0))
  obtain ⟨b,hb⟩ := extend_clip (turn F.P (branch v 1))
  refine ⟨fun j => F.onRoot (a j) (b j),fun j => F.offRoot (a j) (b j),?_⟩
  funext z
  rcases z with ⟨i,j⟩
  fin_cases i <;>
    simp [physical,F.on_twice,F.off_twice,leafVec,ha,hb,turn_twice F.leaf_axis,branch]

/-- Orthogonality of the two-chain change of coordinates. -/
theorem physical_dot (n : ℕ) (x y a b : ℕ → ℝ) :
    F.physical n x y ⬝ᵥ F.physical n a b =
      ∑ j ∈ range (n+1), (x j*a j+y j*b j) := by
  rw [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]
  change branch (F.physical n x y) 0 ⬝ᵥ branch (F.physical n a b) 0 +
    branch (F.physical n x y) 1 ⬝ᵥ branch (F.physical n a b) 1 = _
  rw [F.physical_on,F.physical_on,F.physical_off,F.physical_off,
    F.leaf_dot,F.leaf_dot,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => F.root_dot _ _ _ _

/-- Norm matching for the subsequent Rayleigh comparisons. -/
theorem physical_norm (n : ℕ) (x y : ℕ → ℝ) :
    (∑ z, (F.physical n x y z)^2) = normSq n x y := by
  simpa only [dotProduct,normSq,mass,sum_add_distrib,sq] using F.physical_dot n x y x y

/-- Orthogonality to the selected product vector is exactly the
single vanishing-amplitude condition. -/
theorem vacuum_dot (n : ℕ) (x y : ℕ → ℝ) :
    F.physical n (fun j => if j=0 then 1 else 0) (fun _ => 0) ⬝ᵥ
      F.physical n x y = x 0 := by
  rw [F.physical_dot]
  simp [ite_mul]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
