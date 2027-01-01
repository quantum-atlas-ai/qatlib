/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bilinear forms of the finite translated spin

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

/-- Bilinear form of the auxiliary scalar Hamiltonian. -/
def mix (n : ℕ) (a : ℝ) (f g : ℕ → ℝ) :=
  (∑ i ∈ range (n+1), diagonal n a i*f i*g i) +
  ∑ i ∈ range n, Hermite.slope width*Coherent.edge n i*(f (i+1)-f i)*(g (i+1)-g i)

/-- Symmetry of the mixed form. -/
theorem mix_comm (n : ℕ) (a : ℝ) (f g : ℕ → ℝ) : mix n a f g = mix n a g f := by
  unfold mix
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

/-- The diagonal of the bilinear form recovers the nodal energy. -/
theorem mix_self (n : ℕ) (a : ℝ) (f : ℕ → ℝ) : mix n a f f = bench n a f := by
  simp only [mix,bench,weighted,Hermite.kinetic,sq,mul_assoc]

/-- Addition in the first input. -/
theorem add_mix (n : ℕ) (a : ℝ) (f g F : ℕ → ℝ) :
    mix n a (f+g) F = mix n a f F+mix n a g F := by
  unfold mix
  rw [add_add_add_comm,
    ← sum_add_distrib,← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
  all_goals simp only [Pi.add_apply]; ring

/-- Addition in the second input. -/
theorem mix_add (n : ℕ) (a : ℝ) (f g F : ℕ → ℝ) :
    mix n a F (f+g) = mix n a F f+mix n a F g := by
  rw [mix_comm,add_mix,mix_comm n a f,mix_comm n a g]

/-- Scalar multiplication in the first input. -/
theorem scale_mix (n : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    mix n a (b • f) g = b*mix n a f g := by
  unfold mix
  rw [mul_add,mul_sum,mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
  all_goals simp only [Pi.smul_apply,smul_eq_mul]; ring

/-- Scalar multiplication in the second input. -/
theorem mix_scale (n : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    mix n a f (b • g) = b*mix n a f g := by
  rw [mix_comm,scale_mix,mix_comm]

/-- Subtraction in the first input. -/
theorem sub_mix (n : ℕ) (a : ℝ) (f g F : ℕ → ℝ) :
    mix n a (f-g) F = mix n a f F-mix n a g F := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ g,add_mix,scale_mix,neg_one_mul,sub_eq_add_neg]

/-- Subtraction in the second input. -/
theorem mix_sub (n : ℕ) (a : ℝ) (f g F : ℕ → ℝ) :
    mix n a F (f-g) = mix n a F f-mix n a F g := by
  rw [mix_comm,sub_mix,mix_comm n a f,mix_comm n a g]

/-- Exact dependence of the form on the quadratic coefficient. -/
theorem mix_shift (n : ℕ) (a b : ℝ) (f g : ℕ → ℝ) :
    mix n b f g = mix n a f g+(b-a)*(dot n (change n f) g+0.25*dot n f g) := by
  rw [mix,mix,add_right_comm,dot,dot,mul_sum,← sum_add_distrib,
    mul_sum,← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
  rw [diagonal,diagonal,quartic,quartic,change,probe]
  ring

/-- Polarization of the auxiliary energy. -/
theorem bench_add (n : ℕ) (a : ℝ) (f g : ℕ → ℝ) :
    bench n a (f+g) = bench n a f+bench n a g+2*mix n a f g := by
  rw [← mix_self,add_mix,mix_add,mix_add,mix_self,mix_self,mix_comm n a g f]
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
