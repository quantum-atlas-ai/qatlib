/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitLevels
public import Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.PanelBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A continuous gap lower bound between certified mesh points

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

/-- Endpoint ground bound and a two-state bound in physical units. -/
def Endpoint (q n : ℕ) (s a b : ℝ) :=
  ∀ v, Ground (symH q n s) v →
    a ≤ mean v (symH q n s) ∧ b ≤ mean v (symH q n s)+symGapAt q n s

/-- Decode the two lower tests at a node. -/
theorem endpoint {B : ℕ} {z : Node} (hn : 0 < n) (hb : 0 < B) (h : z.valid q n B = true) :
    Endpoint q n (time B z.x) (level B z.lo) (level B z.hi) := by
  simp only [Node.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact fun _ hv => ⟨ground_lower_bound hb h.1.2 hv,next_lower_bound hb hn h.1.1 h.2 hv⟩

private theorem Endpoint.bounds (hn : 0 < n) (h : Endpoint q n s a b)
    {f g w : Fin (n+1) → ℝ} (hf : ∑ i, f i^2 = 1) (hg : ∑ i, g i^2 = 1)
    (ho : f ⬝ᵥ g = 0) (hw : ∑ i, w i^2 = 1) :
    a+b ≤ mean f (symH q n s)+mean g (symH q n s) ∧ a ≤ mean w (symH q n s) := by
  have hc : 2 ≤ Fintype.card (Fin (n+1)) := by rw [Fintype.card_fin]; omega
  have ha := symH_isHermitian q n s
  obtain ⟨v,hv,_⟩ := separated ha hc
  have hh : 2*mean v (symH q n s)+symGapAt q n s ≤ mean f (symH q n s)+mean g (symH q n s) :=
    pair_bound ha hc hv hf hg ho
  obtain ⟨h₁,h₂⟩ := h v hv
  exact ⟨by linarith only [h₁,h₂,hh],h₁.trans (hv.2 _ hw)⟩

private theorem affine (q : ℕ) (f : Fin (n+1) → ℝ) (l r t : ℝ) :
    mean f (symH q n ((1-t)*l+t*r)) =
      (1-t)*mean f (symH q n l)+t*mean f (symH q n r) := by
  simp only [symH,mean_add,mean_smul]
  ring

/-- Interpolate the two-state lower bound, and reflect the ground-state
competitor at the midpoint to bound the other term in the gap. -/
theorem whole_segment (hn : 0 < n) (hl : Endpoint q n l a b) (hr : Endpoint q n r c d)
    (hm : ∀ v, Ground (symH q n ((l+r)/2)) v → mean v (symH q n ((l+r)/2)) < h)
    (h₁ : g+4*h < a+b+2*c) (h₂ : g+4*h < c+d+2*a) (hlt : l < r)
    (hs : s ∈ Set.Icc l r) : g < symGapAt q n s := by
  let t := (s-l)/(r-l)
  have hp := sub_pos.mpr hlt
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hs.1) hp.le,(div_le_one hp).mpr (by linarith only [hs.2])⟩
  have hi : s = (1-t)*l+t*r := by unfold t; field_simp; ring
  have hc : 2 ≤ Fintype.card (Fin (n+1)) := by rw [Fintype.card_fin]; omega
  obtain ⟨x,y,hx,hy,ho,_,he⟩ := ground_pair (symH_isHermitian q n s) hc
  obtain ⟨w,hw,_⟩ := separated (symH_isHermitian q n ((l+r)/2)) hc
  obtain ⟨ha,hc⟩ := hl.bounds hn hx.1 hy ho hw.1
  obtain ⟨hb,hd⟩ := hr.bounds hn hx.1 hy ho hw.1
  have hz : mean y (symH q n s) = mean x (symH q n s)+symGapAt q n s := mean_of_eigen he hy
  have hv := hx.2 _ hw.1
  have hh : 2*mean w (symH q n ((l+r)/2)) = mean w (symH q n l)+mean w (symH q n r) := by
    simp only [symH,mean_add,mean_smul]
    ring
  have hg : g+4*h ≤ mean x (symH q n s)+mean y (symH q n s)+
      2*(mean w (symH q n l)+mean w (symH q n r)-mean w (symH q n s)) := by
    rw [hi,affine,affine,affine]
    have h₃ := mul_le_mul_of_nonneg_left
      (h₁.le.trans (add_le_add ha (mul_le_mul_of_nonneg_left hd (by norm_num)))) (sub_nonneg.mpr ht.2)
    have h₄ := mul_le_mul_of_nonneg_left
      (h₂.le.trans (add_le_add hb (mul_le_mul_of_nonneg_left hc (by norm_num)))) ht.1
    linarith only [h₃,h₄]
  linarith only [hz,hv,hh,hg,hm w hw]

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
