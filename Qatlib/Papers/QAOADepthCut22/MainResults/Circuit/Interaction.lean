/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Cost
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Finite
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential interactions in the full graph expansion

The diagonal phase of a history is a product with one factor per
edge. These are the factors of Eq. (4.5) before integrating any
leaves. Pairing opposite paths gives the cosine and sine forms.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message

variable {V : Type} {p : ℕ} (γ : Fin p → ℝ) (D : ℕ)

/-- The complex interaction of two site histories in Eq. (4.5). -/
def link (a b : Bits p) : ℂ :=
  Complex.exp ((↑(-(dot (Gamma γ) a b / Real.sqrt D : ℝ)) : ℂ) * Complex.I)

theorem link_comm (a b : Bits p) : link γ D a b = link γ D b a := by
  rw [link,link,dot_comm]

/-- Interaction over all edges in the given set. -/
def links (E : Finset (Sym2 V)) (z : V → Bits p) : ℂ :=
  ∏ e ∈ E, Sym2.lift ⟨fun u v => link γ D (z u) (z v),fun _ _ => link_comm γ D _ _⟩ e

theorem links_empty (z : V → Bits p) : links γ D ∅ z = 1 := Finset.prod_empty

theorem links_insert [DecidableEq V] {u v : V} {E : Finset (Sym2 V)}
    (h : s(u,v) ∉ E) (z : V → Bits p) :
    links γ D (insert s(u,v) E) z = link γ D (z u) (z v) * links γ D E z := by
  rw [links,Finset.prod_insert h]
  rfl

theorem links_union [DecidableEq V] {E F : Finset (Sym2 V)} (h : Disjoint E F)
    (z : V → Bits p) :
    links γ D (E ∪ F) z = links γ D E z * links γ D F z := Finset.prod_union h

theorem links_eq (E : Finset (Sym2 V)) {z w : V → Bits p}
    (h : ∀ x y, s(x,y) ∈ E → z x = w x ∧ z y = w y) :
    links γ D E z = links γ D E w := by
  unfold links
  refine Finset.prod_congr rfl fun e => ?_
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    change link γ D (z x) (z y) = link γ D (w x) (w y)
    rw [(h x y he).1,(h x y he).2]

/-- Eq. (4.5), including the minus sign and the `1/√D` scale. -/
theorem phase_links (E : Finset (Sym2 V)) (z : V → Bits p) :
    pathPhase γ (scaledCost D E) z = links γ D E z := by
  simp only [pathPhase,pathAngle,scaledCost,Finset.mul_sum]
  rw [Finset.sum_comm,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  unfold links
  refine Finset.prod_congr rfl fun e => ?_
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro _
    rw [Sym2.lift_mk]
    change _ = link γ D (z x) (z y)
    rw [link,dot,Finset.sum_div,← Finset.sum_neg_distrib]
    congr 1
    rw [mul_comm Complex.I]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [interaction,parity_mk]
    unfold slice
    ring

/-- Real and imaginary parts of one link. -/
theorem link_expand (a b : Bits p) :
    link γ D a b = kernel γ D a b -
      Complex.I * (Real.sin (dot (Gamma γ) a b / Real.sqrt D) : ℂ) := by
  rw [link,Complex.exp_mul_I,kernel]
  simp
  ring

theorem link_flip (a b : Bits p) :
    link γ D a (fun i => !(b i)) = kernel γ D a b +
      Complex.I * (Real.sin (dot (Gamma γ) a b / Real.sqrt D) : ℂ) := by
  rw [link_expand,kernel,kernel,dot_comm γ a,dot_flip,dot_comm γ b a,neg_div,Real.cos_neg,
    Real.sin_neg,Complex.ofReal_neg,mul_neg,sub_neg_eq_add]

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
