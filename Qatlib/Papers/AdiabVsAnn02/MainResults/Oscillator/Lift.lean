/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Rotation
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Refinement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lift scalar trial sequences to the two-component physical model
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

/-- Multiply each trial amplitude by the exact minimizing spin in its own layer. -/
def lift (n : ℕ) (s : ℝ) (f : ℕ → ℝ) (i : ℕ) := f i • ray n s i

/-- Lifting commutes with every trial combination. -/
theorem lift_linear (n : ℕ) (s : ℝ) (f g : ℕ → ℝ) (a b : ℝ) :
    lift n s (a • f+b • g) = a • lift n s f+b • lift n s g := by
  ext i <;> simp [lift,add_smul,mul_smul]

/-- The lift is an isometry on each layer. -/
theorem mass_lift (n i : ℕ) (s : ℝ) (f : ℕ → ℝ) :
    mass₂ (lift n s f i) = f i^2 := by
  have h : mass₂ (ray n s i) = 1 := direction_unit _
  simp only [lift,mass₂,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,← mul_add]
  rw [← mass₂,h,mul_one]

/-- The squared norm is preserved over the full trial. -/
theorem total_lift (n : ℕ) (s : ℝ) (f : ℕ → ℝ) : total n (lift n s f) = mass₁ n f :=
  sum_congr rfl fun _ _ => mass_lift _ _ _ _

/-- Each lifted trial has zero excitation cost. -/
theorem layer_lift (n i : ℕ) (s β : ℝ) (f : ℕ → ℝ) :
    layer n s β i (lift n s f i) = weight n s β i*f i^2 := by
  have he : deviation (axisRatio n s i) (lift n s f i) = 0 := by
    have hv : deviation (axisRatio n s i) (ray n s i) = 0 := direction_zero _
    simp only [lift,deviation,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
    linarith only [congrArg (f i * ·) hv]
  rw [layer,mass_lift,he]
  ring

/-- Uniform bound on the scaled link stiffness. -/
theorem tension_le (hn : 1 ≤ n) (hi : i ≤ n) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    tension n s i ≤ 1 := by
  have hv : edge n i/N n ≤ 1 := (div_le_one (size_pos _)).mpr
    ((le_add_of_nonneg_left (show 0 ≤ prevEdge n i from sqrt_nonneg _)).trans (link_sum hn hi))
  have hh := mul_le_of_le_one_right (half_pos (sub_pos.mpr hs.2)).le hv
  rw [tension,drive]
  linarith only [hh,hs.1]

/-- Rotation of the root contributes at most the directional variation
times the mass on the two ends of an edge. -/
theorem link_lift (hn : 1 ≤ n) (hi : i ≤ n) (hs : s ∈ Set.Ioo (0:ℝ) 1) (f : ℕ → ℝ) :
    link n s i (lift n s f i) (lift n s f (i+1)) ≤
      tension n s i/mesh n^2*(f (i+1)-f i)^2+turn n s*(f i^2+f (i+1)^2) := by
  let m := f i^2+f (i+1)^2
  have hv : f i*f (i+1) ≤ m := by
    unfold m
    linarith only [sq_nonneg (f i-f (i+1)),sq_nonneg (f i),sq_nonneg (f (i+1))]
  have hm : 0 ≤ m := by unfold m;positivity
  have ht : 0 ≤ turn n s := by unfold turn;positivity
  have hd := mul_le_mul hv (ray_step hs n i) (mass₂_nonneg _) hm
  have hu := mul_le_mul_of_nonneg_left hd
    (div_nonneg (tension_nonneg hs.2.le n i) (sq_nonneg (mesh n)))
  rw [link,lift,lift,ray,ray,lift_distance,mul_add]
  apply add_le_add_right
  refine hu.trans ?_
  calc
    _ = tension n s i*(turn n s*m) := by
      have hp := mesh_pos n
      field_simp
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg ht hm) (tension_le hn hi hs)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
