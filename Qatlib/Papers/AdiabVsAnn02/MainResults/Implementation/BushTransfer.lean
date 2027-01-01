/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushPlaced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variational upper bounds for the two translated levels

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

/-- The ordered lower test with an arbitrary positive normalization. -/
theorem Doublet.ray (P : Doublet n a) (hf : 0 < mass₁ n f)
    (ho : q = true → dot n (P.vec false) f = 0) :
    P.val q*mass₁ n f ≤ bench n a f := by
  let x := (√(mass₁ n f))⁻¹
  have hx : x^2*mass₁ n f = 1 := by
    unfold x
    rw [inv_pow,sq_sqrt hf.le,inv_mul_cancel₀ hf.ne']
  have hm : mass₁ n (x • f) = 1 := (mass_scale _ _ _).trans hx
  have hh := P.lower q _ hm fun h => by rw [dot_scale,ho h,mul_zero]
  rw [← mix_self,scale_mix,mix_scale,mix_self,← mul_assoc,← sq] at hh
  have hw := mul_le_mul_of_nonneg_right hh hf.le
  rwa [mul_right_comm (x^2),hx,one_mul] at hw

/-- Selection of the second direction can be performed in the sampled plane
without any a priori lower bound on the smallest angle in that plane. -/
theorem Doublet.select (P : Doublet n a) (q : Bool) (f g : ℕ → ℝ) :
    ∃ x y, Mode q x y ∧ (q = true → dot n (P.vec false) (x • f+y • g) = 0) := by
  cases q
  · exact ⟨1,0,first_mode _,by simp⟩
  obtain ⟨x,y,hm,he⟩ := plane (dot n (P.vec false) f) (dot n (P.vec false) g)
  exact ⟨x,y,hm,fun _ => by rw [dot_add,dot_scale,dot_scale,he]⟩

/-- Every strict upper test on the limiting problem eventually lies above
the auxiliary ordered level on each sequence tending to infinity. -/
theorem spin_upper (hU : (U : Filter ℕ) ≤ atTop) (ha : Band a) (hh : energy q a < E) :
    ∀ᶠ n in U, ∀ P : Doublet n a, P.val q < E := by
  rw [Hermite.energy] at hh
  obtain ⟨A,hA,hE⟩ := test_below (shift_high (time a)) (sub_lt_iff_lt_add.mp hh)
  have hp := zero_lt_one.trans_le (candidate_ge hA)
  have hc : 0 < E+origin a := hp.trans hE
  let ε := (E+origin a-A)/(2*A)
  have he : 0 < ε := div_pos (sub_pos.mpr hE) (by positivity)
  have ht : (1+ε)*A < E+origin a := by
    have hl : ε*(2*A) = E+origin a-A := div_mul_cancel₀ _ (by positivity)
    linarith only [hl,hE]
  obtain ⟨D,w,f,g,μ,hw,hf,hg,hμ,hd⟩ := hA
  filter_upwards [placed_cost hU ha he hw] with n hn P
  obtain ⟨l,p,d,hh⟩ := hn
  obtain ⟨x,y,hm,ho⟩ := P.select q (Oscillator.sample D.last l p f) (Oscillator.sample D.last l p g)
  rw [← sample_linear] at ho
  let z := x • f+y • g
  let v := Oscillator.sample D.last l p z
  have hz := hf.combo hg x y
  obtain ⟨hl,hu⟩ := hd _ _ hm
  have hr : 0 < (p:ℝ) := by exact_mod_cast d.count
  have hm' : (p:ℝ)*μ ≤ mass₁ n v :=
    (mul_le_mul_of_nonneg_left hl hr.le).trans (hz.sample_mass d.count d.valid)
  have hv := (mul_pos hr hμ).trans_le hm'
  have hk : positiveBench n a v < (E+origin a)*mass₁ n v := by
    refine (hh _ hz).trans_lt ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (by positivity)) hr.le) ?_
    rw [show p*((1+ε)*(A*μ)) = ((1+ε)*A)*(p*μ) by ring]
    exact (mul_lt_mul_of_pos_right ht (mul_pos hr hμ)).trans_le
      (mul_le_mul_of_nonneg_left hm' hc.le)
  rw [positive_eq,add_mul] at hk
  exact lt_of_mul_lt_mul_right ((P.ray hv ho).trans_lt (lt_of_add_lt_add_right hk)) hv.le

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
