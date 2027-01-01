/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Convergence at both central samples of either exact eigenfunction

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}
variable {r : ℝ}
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {I J₁ : ℕ → ℕ}
  {X Y : ℕ → ℕ → ℝ} {S T Z A B K₁ K₂ : ℕ → ℝ} {α β γ : ℝ}
open Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
  (margin band nearest nearest_nonneg margin_bounds potential_change)
variable {P : ℕ → Finset ℕ} {F G : ℝ → ℝ}
variable {μ ν p l₀ r₀ : ℝ}
variable {σ D H G₀ W : ℝ} {I₁ I₂ : ℕ → ℕ}
variable {e τ ρ ξ η : ℝ}

/-- Median with action G₀ from both ends and enough room for the two caps. -/
structure Median (q : ℕ) (t a b c G₀ : ℝ) : Prop where
  inner : c ∈ Set.Ioo a b
  left : path q t a b c = G₀
  right : path q t b a c = G₀
  caps : ∃ d e, c < d ∧ e < c ∧ Reach q t a b 1 d G₀ ∧ Reach q t b a (-1) e G₀

/-- The action is that of Eq. (26), in the paper's angular convention. -/
theorem has_median (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∃ c, Median q t (weight θ) (weight φ) c (instantonAction q t θ φ/2) := by
  obtain ⟨c,d,e,hc,hd,he,hl,hr,hu,hv⟩ := reaches hw hq
  exact ⟨c,hc,hl,hr,d,e,hd,he,hu,hv⟩

/-- The approximating sequences may depend on the tolerance, provided
that their limiting scale factor is independent of it. -/
theorem arbitrarily_small (C : ℝ) (h : ∀ ε : ℝ, 0 < ε →
    ∃ T : ℕ → ℝ, Tendsto T l (𝓝 (ε*C)) ∧ ∀ᶠ n in l, |S n| ≤ T n) :
    Tendsto S l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hd
  let ε := δ/(|C|+1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨T,ht,hb⟩ := h ε he
  have h₁ : ε*C < δ := by
    have hg : C < |C|+1 := (le_abs_self _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    exact (mul_lt_mul_of_pos_left hg he).trans_eq (div_mul_cancel₀ _ (by positivity))
  filter_upwards [hb,ht.eventually (gt_mem_nhds h₁)] with n hn hu
  rw [Real.dist_eq,sub_zero]
  exact hn.trans_lt hu

/-- Normalize a sampled eigenstate by its expected exponential and
polynomial size at the median. -/
def observed (n : ℕ) (G₀ : ℝ) (f : ℕ → ℝ) (i : ℕ) := exp (n*G₀)*(f i/unitAt n)

/-- The limiting superposition at an arbitrary signed offset. -/
def combine (p l₀ r₀ α β τ : ℝ) := α*exp (l₀-τ*p)+β*exp (r₀+τ*p)

/-- Convergence of the signed amplitude, including the generally nonzero
fractional shift of the nearest lattice point. -/
theorem Branch.observed_limit (h : Branch U q t κ S A X) (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hm : Median q t (weight θ) (weight φ) c G₀) (hi : LatticeAt U c τ I)
    (ha : Accurate U q t (weight θ) (weight φ) S A)
    (hb : Accurate U q t (weight φ) (weight θ) S A)
    (hx : AtWell U q t (weight θ) (weight φ) α X)
    (hy : AtWell U q t (weight φ) (weight θ) β X) :
    Tendsto (fun n => observed n G₀ (X n) (I n)) U (𝓝 (combine (momentum q t c)
      (gain q t (weight θ) (weight φ) κ c) (gain q t (weight φ) (weight θ) κ c) α β τ)) := by
  obtain ⟨d,e,hd,he,hl,hr⟩ := hm.caps
  obtain ⟨hc₁,hc₂⟩ := lanes hw hm.inner
  have f₁ := hl.central h.large h.shift hi hc₁ (by linarith only [hd]) hm.left
  have f₂ := hr.central h.large h.shift hi hc₂ (by linarith only [he]) hm.right
  have h₁ := (hl.pitch_sign hc₁).1 hm.inner.1.le
  have h₂ := (hr.pitch_sign hc₂).2 hm.inner.2.le
  rw [← h₁] at f₁
  rw [show pitch q t (weight φ) (weight θ) c = -momentum q t c by rw [h₂,neg_neg],
    mul_neg,sub_neg_eq_add] at f₂
  let L := gain q t (weight θ) (weight φ) κ c
  let R := gain q t (weight φ) (weight θ) κ c
  let P := momentum q t c
  let Z := fun n => difference n α β (X n)
    (capped q n t (weight θ) (weight φ) 1 d (S n) 0)
    (capped q n t (weight φ) (weight θ) (-1) e (S n) 0) (I n)
  have hz : Tendsto (fun n : ℕ => exp (n*G₀)*Z n) U (𝓝 0) := by
    apply arbitrarily_small (exp (L-τ*P)+exp (R+τ*P))
    intro ε hε
    obtain ⟨D,H,hc⟩ := h.propagate hw hq hl hr ha hb hx hy ⟨c,hm.inner,hi.point⟩ hε
    have ht := (((f₁ D).add (f₂ H)).const_mul ε).add ((step_limit.mono_left h.large).const_mul 3)
    rw [mul_zero,add_zero] at ht
    refine ⟨_,ht,?_⟩
    filter_upwards [hc] with n hn
    rw [abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans_eq
    unfold cover
    rw [mul_add,mul_left_comm _ ε,mul_add,mul_left_comm _ (3*step n),
      ← exp_add,add_neg_cancel,exp_zero,mul_one]
  have ht := hz.add (((f₁ 0).const_mul α).add ((f₂ 0).const_mul β))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with n
  unfold Z difference observed
  ring

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
