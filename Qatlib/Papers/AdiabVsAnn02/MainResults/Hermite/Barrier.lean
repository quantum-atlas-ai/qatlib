/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Sample
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite min-max barriers transfer to the limiting variational spectrum
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Every selected family of finite spin vectors contains a unit combination
whose Rayleigh quotient is at least E. The test does not divide by its norm. -/
def Barrier (q : Bool) (n : ℕ) (σ a E : ℝ) : Prop :=
  ∀ f g : ℕ → ℝ, ∃ x y, Mode q x y ∧
    E*mass₁ n (x • f+y • g) ≤ cost n σ a (x • f+y • g)

/-- A limiting lower estimate from finite spin barriers. -/
theorem barrier_bound (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ)
    (hb : ∀ᶠ n in U, Barrier q n σ a E) : E ≤ energy q a := by
  by_contra! hh
  rw [energy] at hh
  obtain ⟨A,ha,hA⟩ := test_below (shift_high (time a)) (sub_lt_iff_lt_add.mp hh)
  have hp := zero_lt_one.trans_le (candidate_ge ha)
  have hc : 0 < E+origin a := hp.trans hA
  let ε := (E+origin a-A)/(2*A)
  have he : 0 < ε := div_pos (sub_pos.mpr hA) (by positivity)
  have he' : (1+ε)*A < E+origin a := by
    have hl : ε*(2*A) = E+origin a-A := div_mul_cancel₀ _ (by positivity)
    linarith only [hl,hA]
  obtain ⟨D,c,f,g,μ,hw,hf,hg,hμ,ht⟩ := ha
  obtain ⟨n,hn,⟨l,p,d⟩,h₁,h₂⟩ := (hb.and ((placements hU hs D).and
    ((sampled_field hU hs he hw).and (sampled_kinetic hU hs he D)))).exists
  obtain ⟨x,y,hm,h₀⟩ := hn (sample D.last l p f) (sample D.last l p g)
  rw [← sample_linear] at h₀
  let z := x • f+y • g
  let v := sample D.last l p z
  have hd := hf.combo hg x y
  obtain ⟨hl,hu⟩ := ht _ _ hm
  have hr : 0 < (p:ℝ) := by exact_mod_cast d.count
  have hf' : (p:ℝ)*μ ≤ mass₁ n v :=
    (mul_le_mul_of_nonneg_left hl hr.le).trans (hd.sample_mass d.count d.valid)
  have hq : (E+origin a)*((p:ℝ)*μ) ≤ positiveCost n σ a v := by
    rw [adjusted]
    refine (mul_le_mul_of_nonneg_left hf' hc.le).trans ?_
    rw [add_mul]
    exact add_le_add_left h₀ _
  have hk : positiveCost n σ a v ≤ p*((1+ε)*D.cost c z) := by
    rw [Grid.cost,mul_add,mul_add]
    exact add_le_add (h₁ _ _ d _ hd) (h₂ _ _ d _ hd)
  have hz : (E+origin a)*(p*μ) ≤ ((1+ε)*A)*(p*μ) := by
    refine (hq.trans hk).trans ?_
    rw [show (1+ε)*A*(p*μ) = p*((1+ε)*(A*μ)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) hr.le
  exact not_lt_of_ge (le_of_mul_le_mul_right hz (mul_pos hr hμ)) he'

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
