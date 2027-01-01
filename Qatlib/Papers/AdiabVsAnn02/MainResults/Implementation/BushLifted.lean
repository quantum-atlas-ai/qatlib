/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushAccuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact identification and norm of a column transplanted to a larger occupation basis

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

variable {A B D : ℕ → ℝ} {P : Doublet n a} {Q : Doublet m b}


/-- On a short sequence, enlarging the dot product introduces only zero terms. -/
theorem dot_extend (hn : n ≤ m) (hf : Short (n+1) f) (g : ℕ → ℝ) :
    dot m g f = dot n g f := by
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ hn)) fun i _ h => ?_
  rw [hf i (Nat.le_of_not_gt fun h' => h (mem_range.mpr h')),mul_zero]

/-- A single envelope for the whole regular family. -/
def envelope : ℕ → ℝ := Classical.choose rapid

/-- Every zero-extended low column has this same envelope. -/
theorem Regular.major (h : Regular P) (hf : Dual n f (P.vec q)) (hs : Short (n+1) f) :
    Major envelope f := Classical.choose_spec rapid _ _ P q f h hf hs

/-- A positive norm cap supplied by a rapid envelope. -/
def cap (A : ℕ → ℝ) := |2*A 1|+1

/-- All norm caps can be used as strictly positive constants. -/
theorem cap_pos (A : ℕ → ℝ) : 0 < cap A := by unfold cap;positivity

/-- A square-norm cap for all finite restrictions. -/
theorem Major.capped (h : Major A f) (n : ℕ) : mass₁ n f ≤ cap A^2 := by
  refine (h.mass n).trans (sq_le_sq.mpr ?_)
  rw [abs_of_pos (cap_pos _),cap]
  exact le_add_of_nonneg_right zero_le_one

/-- Normalize an estimate obtained after multiplication by the smaller length. -/
theorem Major.unscale (h : Major A (N n • f)) (m : ℕ) :
    mass₁ m f ≤ (cap A/N n)^2 := by
  have ht := h.capped m
  rw [mass_scale] at ht
  rw [div_pow,le_div_iff₀' (sq_pos_of_pos (size_pos n))]
  exact ht

/-- Norm of the same column in the larger spin. -/
theorem larger_unit (hn : n ≤ m) (hf : Dual n f (P.vec q)) (hs : Short (n+1) f)
    (hg : Dual m f g) : mass₁ m g = 1 := by
  rw [hg.mass,← dot_self,dot_extend hn hs,dot_self,← hf.mass,P.unit]

/-- Constant for the reciprocal-size Hamiltonian residual. -/
def defectCap := cap (actBound envelope)

/-- A low column transported by equality of occupation amplitudes is an
approximate eigenstate for the larger Hamiltonian, uniformly in its size. -/
theorem Regular.accurate (h : Regular P) (hn : n ≤ m) (hf : Dual n f (P.vec q))
    (hs : Short (n+1) f) (hg : Dual m f g) :
    Accurate m a (P.val q) (defectCap/N n) g := by
  refine ⟨larger_unit hn hf hs hg,fun G => ?_⟩
  obtain ⟨F,hF⟩ := dual_exists m G
  have hr := ((h.major hf hs).act_rate hn h.band).unscale m
  have he : mix m a G g-P.val q*dot m G g = dot m F (act m a f-act n a f) := by
    rw [← act_mix hF.symm hg,dot_dual hF.symm hg,dot_sub,
      dot_extend hn (short_act hs a),act_weak hf (P.state q),dot_extend hn hs]
  rw [he,exchange,← hF.mass]
  exact (cauchy _ _ _).trans (mul_le_mul_of_nonneg_right hr (mass_nn _ _))

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
