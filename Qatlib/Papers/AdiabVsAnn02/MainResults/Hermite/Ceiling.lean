/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Return
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Barrier
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Upper bounds on the scalar levels from normalized finite spin trials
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

/-- A single finite-dimensional trial space with energy at most E. -/
def Ceiling (q : Bool) (n : ℕ) (σ a E : ℝ) : Prop :=
  ∃ f g : ℕ → ℝ, ∀ x y, Mode q x y →
    mass₁ n (x • f+y • g) = 1 ∧ cost n σ a (x • f+y • g) ≤ E

/-- Transfer a normalized auxiliary test to an actual scalar candidate. -/
theorem candidate (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ)
    (he : 0 < ε) (hm : 0 < 1-2*ε*(E+origin a))
    (hb : ∀ᶠ n in U, Ceiling q n σ a E) :
    loss ε*(E+origin a)/(1-2*ε*(E+origin a)) ∈ candidates q (time a) (shiftBy (time a)) := by
  obtain ⟨n,⟨f,g,ht⟩,c,hc,hv⟩ := (hb.and (transfer hU hs a he)).exists
  refine ⟨trialGrid n σ hs,c,cut n σ ε f,cut n σ ε g,_,hc,
    (hv f).1,(hv g).1,hm,?_⟩
  intro x y h
  obtain ⟨h₁,h₂⟩ := ht x y h
  obtain ⟨_,hl,hr⟩ := hv (x • f+y • g)
  have hp : positiveCost n σ a (x • f+y • g) ≤ E+origin a := by
    rw [adjusted,h₁,mul_one]
    exact add_le_add_left h₂ _
  rw [← cut_linear,div_mul_cancel₀ _ hm.ne']
  rw [h₁] at hl
  exact ⟨(sub_le_sub_left (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*ε)) 1).trans hl,
    hr.trans (mul_le_mul_of_nonneg_left hp (loss_pos he).le)⟩

/-- A single fixed level which bounds all sufficiently large spin
trials from above also bounds the exact limiting level. -/
theorem ceiling_bound (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ)
    (hb : ∀ᶠ n in U, Ceiling q n σ a E) : energy q a ≤ E := by
  by_contra! he
  rw [energy,lt_sub_iff_add_lt] at he
  let A := E+origin a
  let f (ε : ℝ) := loss ε*A/(1-2*ε*A)
  have hh : ContinuousAt f 0 := by
    unfold f loss;fun_prop (disch := norm_num)
  have ht := hh.tendsto
  rw [show f 0 = A by simp [f,loss]] at ht
  have hu : Continuous (fun ε : ℝ => 1-2*ε*A) := by fun_prop
  have hm := (hu.tendsto 0).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1-2*0*A))
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨_,hε,hv,hl⟩ := (hp.and ((hm.and (ht.eventually
    (gt_mem_nhds he))).filter_mono nhdsWithin_le_nhds)).exists
  exact not_le_of_gt hl (scalar_le (candidate hU hs hε hv hb))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
