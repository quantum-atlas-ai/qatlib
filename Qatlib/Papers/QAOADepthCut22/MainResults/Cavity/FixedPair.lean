/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Population
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reducing a marked observable to two exposed paths

Symmetry in this step is exchangeability of the vertex labels. No
symmetry under negation of a coupling is required.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


variable {n : ℕ} {A : Type} {K R O : A → A → ℂ}

theorem marked_relabel (hk : ∀ x y, K x y = K y x) (hr : ∀ x y, R x y = R y x)
    (s : Equiv.Perm (Fin n)) (z : Fin n → A) (e : Bond n) :
    markedWeight K R z (relabel s e) = markedWeight K R (z ∘ s) e := by
  rw [markedWeight,markedWeight,← Equiv.prod_comp (relabel s)]
  refine Finset.prod_congr rfl fun d _ => ?_
  simp only [Equiv.apply_eq_iff_eq,onPair_relabel hr,onPair_relabel hk]

variable [Fintype A]

/-- Sum the histories with one symmetric two-site observable. -/
def pairSum (K R O : A → A → ℂ) (w : A → ℂ) (e : Bond n) :=
  ∑ z : Fin n → A, (∏ i, w (z i)) * onPair O z e * markedWeight K R z e

theorem common_value (hk : ∀ x y, K x y = K y x) (hr : ∀ x y, R x y = R y x)
    (ho : ∀ x y, O x y = O y x) (w : A → ℂ) (e : Bond (n+2)) :
    pairSum K R O w e = pairSum K R O w (first n) := by
  obtain ⟨s,rfl⟩ := transitive e
  apply Fintype.sum_equiv (Equiv.arrowCongr s.symm (Equiv.refl A))
  intro z
  rw [marked_relabel hk hr,onPair_relabel ho]
  have hp : ∏ i, w (z i) = ∏ i, w ((z ∘ s) i) :=
    (Equiv.prod_comp s (fun j => w (z j))).symm
  rw [hp]
  rfl

theorem first_value (K R O : A → A → ℂ) (w : A → ℂ) (n : ℕ) :
    pairSum K R O w (first n) =
      ∑ a, ∑ b, O a b * w a * w b * R a b *
        partition K Finset.univ n (fun x => w x * (K a x * K b x)) := by
  rw [pairSum,← (Fin.consEquiv (fun _ : Fin (n+2) => A)).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [population,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  let y : Fin (n+2) → A := Fin.cons a (Fin.cons b z)
  change (∏ i, w (y i)) * onPair O y (first n) * markedWeight K R y (first n) = _
  have ho : onPair O y (first n) = O a b := by
    simp only [y,onPair,first,incident,Fin.cons_zero,Fin.cons_succ]
  rw [ho]
  unfold y
  rw [marked_weight,vertex_weight,vertex_weight,Finset.prod_mul_distrib
    (f := fun i => w (z i))]
  ring

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
