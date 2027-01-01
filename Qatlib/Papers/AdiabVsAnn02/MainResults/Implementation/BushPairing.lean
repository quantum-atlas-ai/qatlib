/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushLadder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite inner products for comparisons across the two spin bases

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

/-- Real inner product up to and including site n. -/
def dot (n : ℕ) (f g : ℕ → ℝ) := ∑ i ∈ range (n+1), f i*g i

/-- Inner products are symmetric. -/
theorem exchange (n : ℕ) (f g : ℕ → ℝ) : dot n f g = dot n g f :=
  sum_congr rfl fun _ _ => mul_comm _ _

/-- A diagonal inner product is the original nodal mass. -/
theorem dot_self (n : ℕ) (f : ℕ → ℝ) : dot n f f = mass₁ n f := by
  simp only [dot,mass₁,sq]

/-- Nonnegative nodal mass for arbitrary sequences. -/
theorem mass_nn (n : ℕ) (f : ℕ → ℝ) : 0 ≤ mass₁ n f :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Restriction to the finite spin preserves inner products. -/
theorem clip_dot (n : ℕ) (f g : ℕ → ℝ) :
    StrongField.clip n f ⬝ᵥ StrongField.clip n g = dot n f g :=
  StrongField.clip_dot n f g

/-- The same rotation on both arguments preserves inner products. -/
theorem dot_dual (hf : Dual n f F) (hg : Dual n g G) : dot n F G = dot n f g := by
  rw [← clip_dot,hf,hg,StrongField.turn_dot ⟨le_rfl,zero_le_one⟩,clip_dot]

/-- Additivity in the first variable. -/
theorem add_dot (n : ℕ) (f g F : ℕ → ℝ) : dot n (f+g) F = dot n f F+dot n g F := by
  simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]

/-- Additivity in the second variable. -/
theorem dot_add (n : ℕ) (f g F : ℕ → ℝ) : dot n F (f+g) = dot n F f+dot n F g := by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

/-- Subtraction in the first variable. -/
theorem sub_dot (n : ℕ) (f g F : ℕ → ℝ) : dot n (f-g) F = dot n f F-dot n g F := by
  simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]

/-- Subtraction in the second variable. -/
theorem dot_sub (n : ℕ) (f g F : ℕ → ℝ) : dot n F (f-g) = dot n F f-dot n F g := by
  simp only [dot,Pi.sub_apply,mul_sub,sum_sub_distrib]

/-- Homogeneity in the first variable. -/
theorem scale_dot (n : ℕ) (a : ℝ) (f g : ℕ → ℝ) : dot n (a • f) g = a*dot n f g := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

/-- Homogeneity in the second variable. -/
theorem dot_scale (n : ℕ) (a : ℝ) (f g : ℕ → ℝ) : dot n f (a • g) = a*dot n f g := by
  rw [exchange,scale_dot,exchange]

/-- Finite Cauchy inequality without square roots. -/
theorem cauchy (n : ℕ) (f g : ℕ → ℝ) : dot n f g^2 ≤ mass₁ n f*mass₁ n g :=
  sum_mul_sq_le_sq_mul_sq _ _ _

/-- Cauchy inequality for two prescribed upper bounds on the norms. -/
theorem dot_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : mass₁ n f ≤ a^2)
    (hg : mass₁ n g ≤ b^2) : |dot n f g| ≤ a*b := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ha hb)).mp
  rw [sq_abs,mul_pow]
  exact (cauchy n f g).trans (mul_le_mul hf hg (mass_nn _ _) (sq_nonneg _))

/-- The mass of a displacement, for vectors of any normalization. -/
theorem mass_sub (n : ℕ) (f g : ℕ → ℝ) :
    mass₁ n (f-g) = mass₁ n f-2*dot n f g+mass₁ n g := by
  rw [← dot_self,sub_dot,dot_sub,dot_sub,dot_self,dot_self,exchange n g f]
  ring

/-- The mass of a scalar multiple. -/
theorem mass_scale (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    mass₁ n (a • f) = a^2*mass₁ n f := by
  rw [← dot_self,scale_dot,dot_scale,dot_self]
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
