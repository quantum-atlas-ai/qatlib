/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.LiftCost
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Upper limits for both physical levels from all admissible scalar trials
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

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Each certified variational value gives an eventual upper bound,
with an arbitrary positive relative slack. -/
theorem Window.test_bound (w : Window U S α β) (h : L ∈ candidates q α β)
    (he : 0 < ε) :
    ∀ᶠ n in U, value q n (S n) β ≤ (1+ε)^2*L := by
  have hL := zero_lt_one.trans_le (candidate_ge h)
  obtain ⟨D,c,f,g,μ,hc,hf,hg,hμ,hv⟩ := h
  filter_upwards [fits w.large D,w.refined hc he,w.inside] with n hn hu hs
  obtain ⟨l,p,hd⟩ := hn
  let A (f : ℕ → ℝ) := lift n (S n) (sample D.last l p f)
  have hp : 0 < (p:ℝ) := by exact_mod_cast hd.count
  apply test_scale hs.2 (mul_pos hp hμ) (by positivity) (A f) (A g)
  intro a b hm
  have h₀ := hf.combo hg a b
  obtain ⟨h₁,h₂⟩ := hv a b hm
  unfold A
  rw [← lift_linear,← sample_linear,total_lift]
  refine ⟨(mul_le_mul_of_nonneg_left h₁ hp.le).trans (h₀.sample_mass hd.count hd.valid),
    (hu _ _ hd _ h₀).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (sq_nonneg (1+ε)))
    hp.le).trans_eq ?_
  ring

/-- The upper limit of each physical level is at most the corresponding
scalar variational value, along every critical sequence of times. -/
theorem Window.upper (w : Window U S α β) (h : scalar q α β < L) :
    ∀ᶠ n in U, value q n (S n) β < L := by
  obtain ⟨K,hK,hl⟩ := test_below w.high h
  have ht := ((((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0))).const_add 1).pow 2).mul_const K
  rw [add_zero,one_pow,one_mul] at ht
  have hp' : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨ε,hp,he⟩ := (hp'.and
    ((ht.eventually (gt_mem_nhds hl)).filter_mono nhdsWithin_le_nhds)).exists
  exact (w.test_bound hK hp).mono fun _ hv => hv.trans_lt he

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
