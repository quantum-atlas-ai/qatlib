/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Ceiling
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Compressed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact spin rotation exchanging position and number coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

open Matrix
open StrongField (clip)
variable {f₁ g₁ f₂ g₂ : ℕ → ℝ}

/-- The two sequences represent the same finite vector in bases related by
the symmetric tensor power of the real Hadamard transformation. -/
def Dual (n : ℕ) (f g : ℕ → ℝ) :=
  clip n g = StrongField.turn 0 (clip n f)

/-- The finite rotation can be realized for any sequence. -/
theorem dual_exists (n : ℕ) (f : ℕ → ℝ) : ∃ g, Dual n f g := by
  let v := StrongField.turn 0 (clip n f)
  refine ⟨fun i => if h : i ≤ n then v ⟨i,by omega⟩ else 0,?_⟩
  funext i
  simp [clip,Nat.le_of_lt_succ i.isLt,v]

/-- Interchanging the two coordinate systems reverses the rotation. -/
theorem Dual.symm (h : Dual n f g) : Dual n g f := by
  rw [Dual,h,StrongField.turn_twice ⟨le_rfl,zero_le_one⟩]

/-- Clipping to the weight interval commutes with real linear combinations. -/
theorem clip_combo (n : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    clip n (a • f+b • g) = a • clip n f+b • clip n g := rfl

/-- Rotation is linear in the input coefficients. -/
theorem Dual.combo (h : Dual n f₁ g₁) (k : Dual n f₂ g₂) (a b : ℝ) :
    Dual n (a • f₁+b • f₂) (a • g₁+b • g₂) := by
  rw [Dual,clip_combo,clip_combo,h,k]
  simp only [StrongField.turn,mulVec_add,mulVec_smul]

/-- Norm of a clipped sequence. -/
theorem clip_square (n : ℕ) (f : ℕ → ℝ) : clip n f ⬝ᵥ clip n f = mass₁ n f := by
  simp only [StrongField.clip_dot,mass₁,sq]

/-- Rotation preserves finite squared norms. -/
theorem Dual.mass (h : Dual n f g) : mass₁ n g = mass₁ n f := by
  rw [← clip_square,← clip_square,h,StrongField.turn_dot ⟨le_rfl,zero_le_one⟩]

/-- Multiplication by the spatial coordinate. -/
def multiply (n : ℕ) (σ : ℝ) (f : ℕ → ℝ) (i : ℕ) := location n σ i*f i

/-- The coordinate observable in number coordinates. -/
def op (n : ℕ) (σ : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  (-σ/radius n)*(prevEdge n i*f (i-1)+Coherent.edge n i*f (i+1))

/-- The exact tridiagonal matrix represents the coordinate observable
on the clipped space, with both boundary rows included. -/
theorem clip_op (n : ℕ) (σ : ℝ) (f : ℕ → ℝ) :
    clip n (op n σ f) = (-σ/radius n) • StrongField.hop (clip n f) := by
  funext i
  have hi := Nat.le_of_lt_succ i.isLt
  have hh : 2*(spinSx n *ᵥ clip n f) i =
      prevEdge n i*f (i.val-1)+Coherent.edge n i*f (i.val+1) := Critical.spin_row hi f
  simp only [StrongField.hop,Pi.smul_apply,smul_eq_mul,hh]
  rfl

/-- Each coordinate multiplication is conjugate to the nearest-neighbor
observable in the dual basis. -/
theorem Dual.position (h : Dual n f g) (σ : ℝ) : Dual n (op n σ f) (multiply n σ g) := by
  have hc : clip n (multiply n σ g) = (-σ/radius n) • StrongField.polar (clip n g) := by
    funext i
    simp only [StrongField.polar,clip,multiply,location,node,Pi.smul_apply,smul_eq_mul]
    ring
  rw [Dual,hc,clip_op,h,
    StrongField.turn_Z ⟨le_rfl,zero_le_one⟩ zero_le_one (by norm_num)]
  simp only [neg_zero,zero_smul,one_smul,zero_add,StrongField.turn,mulVec_smul]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
