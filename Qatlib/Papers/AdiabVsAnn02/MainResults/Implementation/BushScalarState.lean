/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushScalarChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Testing the translated spin equation on arbitrary squared multipliers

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

variable {X T₁ W : ℕ → ℝ} {C M : ℝ} {v w : ℝ × ℝ} {u₁ u₂ : ℕ → ℝ × ℝ}

/-- Scalar form after testing against a weighted copy of the eigenstate. -/
theorem scalar_test (h : State n a E f) (w : ℕ → ℝ) :
    (∑ i ∈ range (n+1), diagonal n a i*(w i^2*f i^2)) +
      (∑ i ∈ range n, stiffness n i*
        mass₂ (w (i+1) • single f (i+1)-w i • single f i)) =
    E*(∑ i ∈ range (n+1), w i^2*f i^2) +
      ∑ i ∈ range n, stiffness n i*(w (i+1)-w i)^2*pair₂ (single f i) (single f (i+1)) := by
  let g := fun i => w i^2*f i
  have hh := h.2 g
  have hd : dot n g f = ∑ i ∈ range (n+1), w i^2*f i^2 := by
    simp only [g,dot,sq,mul_assoc]
  rw [hd] at hh
  rw [← hh,mix,add_assoc]
  rw [← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
  · unfold g;ring
  rw [edge_identity]
  simp only [g,stiffness,single,pair₂,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- Uniform moment estimates apply to both ordered auxiliary eigenstates. -/
theorem Regular.chain {P : Doublet n a} (h : Regular P) (q : Bool) :
    ChainState n (site n) (stiffness n) (single (P.vec q)) (spacing n width) 5 := by
  refine ⟨?_,spacing_small n,?_,fun _ hi => stiffness_bounds hi,?_⟩
  · simpa only [total,single_norm,mass₁] using P.unit q
  · intro i _
    rw [site_step,abs_of_pos (spacing_pos _ width_pos)]
  intro w
  simp only [single_norm]
  have hu : (∑ i ∈ range (n+1), weightAt (site n i)*(w i^2*P.vec q i^2)) ≤
      (∑ i ∈ range (n+1), diagonal n a i*(w i^2*P.vec q i^2))+
        4*(∑ i ∈ range (n+1), w i^2*P.vec q i^2) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (scalar_site h.band h.size (Nat.le_of_lt_succ
      (mem_range.mp hi))) (by positivity)
  have ht : 0 ≤ ∑ i ∈ range (n+1), w i^2*P.vec q i^2 := sum_nonneg fun _ _ => by positivity
  linarith only [hu,scalar_test (P.state q) w,ht,mul_le_mul_of_nonneg_right (h.ceiling q) ht]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
