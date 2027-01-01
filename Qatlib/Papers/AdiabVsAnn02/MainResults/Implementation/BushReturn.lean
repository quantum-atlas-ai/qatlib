/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The translated test yields a single admissible scalar variational plane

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

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
variable {D : Grid} {w : ℕ → ℝ}

/-- Uniform cost and mass control under the cutoff and forward translation.
The two trial directions may depend on the spin size. -/
theorem forward_test (hU : (U : Filter ℕ) ≤ atTop) (ha : Band a) (he : 0 < ε) :
    ∀ᶠ n in U, ∃ w, (forward n).Covers (time a) (shiftBy (time a)) w ∧
      ∀ f, Dirichlet n (cut n width ε f) ∧
        mass₁ n f-2*ε*positiveBench n a f ≤ capacity n (cut n width ε f) ∧
        (forward n).cost w (cut n width ε f) ≤ loss ε*positiveBench n a f := by
  have hh := ((((spacing_zero hU width).pow 2).div_const kineticRate).mul_const (loss ε))
  rw [zero_pow (by decide),zero_div,zero_mul] at hh
  filter_upwards [forward_field hU ha he,cut_kinetic hU width_pos he,
    cut_ends hU width_pos he,hh.eventually (gt_mem_nhds he),
    (eventually_ge_atTop 1).filter_mono hU] with n hv hk hd hm hn
  obtain ⟨w,hc,ht⟩ := hv
  refine ⟨w,hc,fun f => ?_⟩
  have hp := positive_bound ha hn f
  have hu : (forward n).cost w (cut n width ε f) ≤ loss ε*positiveBench n a f := by
    have hh := kinetic_pos
    have hb := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (1+ε)*kineticRate*ε)
    refine (add_le_add (ht f) (hk f)).trans ?_
    rw [positiveBench] at hb ⊢
    rw [loss]
    linarith only [hb]
  refine ⟨hd f,?_,hu⟩
  have h₁ := lost_mass ha hn he.le f
  have h₂ := (hc.difference (cut n width ε f)).trans
    (mul_le_mul_of_nonneg_left hu (div_nonneg (sq_nonneg _) kinetic_pos.le))
  have hy := mul_le_mul_of_nonneg_right hm.le ((mass_nn n f).trans hp)
  rw [← mul_assoc] at h₂
  have hj : jumps n (cut n width ε f) ≤ ε*positiveBench n a f := h₂.trans hy
  rw [capacity]
  linarith only [h₁,hj]

/-- A uniform cap on a sequence of finite levels yields a limiting scalar trial. -/
theorem forward_candidate (hU : (U : Filter ℕ) ≤ atTop) (ha : Band a)
    (he : 0 < ε) (hm : 0 < 1-2*ε*(E+origin a))
    (hb : ∀ᶠ n in U, ∃ P : Doublet n a, P.val q ≤ E) :
    loss ε*(E+origin a)/(1-2*ε*(E+origin a)) ∈ candidates q (time a) (shiftBy (time a)) := by
  obtain ⟨n,⟨P,hp⟩,w,hc,hv⟩ := (hb.and (forward_test hU ha he)).exists
  refine ⟨forward n,w,cut n width ε (P.vec false),cut n width ε (P.vec true),_,hc,
    (hv _).1,(hv _).1,hm,?_⟩
  intro x y h
  obtain ⟨h₁,h₂⟩ := P.test h
  obtain ⟨_,hl,hr⟩ := hv (x • P.vec false+y • P.vec true)
  have hu : positiveBench n a (x • P.vec false+y • P.vec true) ≤ E+origin a := by
    rw [positive_eq,h₁,mul_one]
    exact add_le_add_left (h₂.trans hp) _
  rw [← cut_linear,div_mul_cancel₀ _ hm.ne']
  rw [h₁] at hl
  exact ⟨(sub_le_sub_left (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*ε)) 1).trans hl,
    hr.trans (mul_le_mul_of_nonneg_left hu (loss_pos he).le)⟩

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
