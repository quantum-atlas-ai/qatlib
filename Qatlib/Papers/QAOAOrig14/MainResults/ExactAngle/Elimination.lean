/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Specialize

@[expose] public section

/-!
# Finite sign projection on the compact interval

An outer induction decreases the degree and an inner induction removes
one polynomial of the current degree. The comparison list is fixed before
the input parameters are specialized.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

open Polynomial Set
open scoped Classical

variable {R : Type} [CommRing R]

/-- Uniformly project any finite family of univariate tests. -/
theorem chart_degree (d : ℕ) (s : Finset R[X]) (hs : ∀ p ∈ s, p.natDegree ≤ d) : Chart s := by
  induction d generalizing s with
  | zero => exact chart_zero s hs
  | succ d ih =>
    suffices ∀ (t : Finset R[X]) (_ : ∀ p ∈ t, p.natDegree ≤ d + 1)
        (a : Finset R[X]) (_ : ∀ p ∈ a, p.natDegree ≤ d), Chart (t ∪ a) by
      simpa using this s hs ∅ (by simp)
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ a ha
      simpa using ih a ha
    | @insert p t _ it =>
      intro ht a ha
      rw [Finset.insert_union]
      have ht' (q) (hq : q ∈ t) : q.natDegree ≤ d + 1 :=
        ht _ (Finset.mem_insert_of_mem hq)
      refine chart_step (t ∪ a) p d ?_ (ht _ (Finset.mem_insert_self _ _)) ?_
      · intro q hq
        rcases Finset.mem_union.mp hq with hq|hq
        · exact ht' _ hq
        exact (ha _ hq).trans d.le_succ
      intro b hb
      rw [Finset.union_assoc]
      refine it ht' _ fun q hq => ?_
      rcases Finset.mem_union.mp hq with hq|hq
      · exact ha _ hq
      exact hb _ hq

/-- The finite family fixes the degree budget. -/
theorem chart (s : Finset R[X]) : Chart s :=
  chart_degree (s.sup natDegree) s fun _ h => Finset.le_sup h

/-- A predicate of real specializations is decidable by a fixed finite
list of three-way sign tests in the parameter ring. -/
def Decided (P : (R →+* ℝ) → Prop) : Prop :=
  ∃ t : Finset R, ∀ u v : R →+* ℝ, Tests t u v → (P u ↔ P v)

/-- A sign at the next level is literal evaluation of the new variable. -/
theorem at_lift (u : R →+* ℝ) (x : ℝ) (p : R[X]) :
    (eval₂RingHom u x) p = atPoint u p x := by
  rw [atPoint, eval_map]
  rfl

/-- Eliminate one real existential variable over the closed unit interval.
The number and degrees of the resulting tests are independent of u. -/
theorem Decided.exists_unit {P : (R[X] →+* ℝ) → Prop} (h : Decided P) :
    Decided (fun u : R →+* ℝ => ∃ x ∈ Icc (0 : ℝ) 1, P (eval₂RingHom u x)) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := chart s
  refine ⟨t, fun u v he => ?_⟩
  have hg := ht u v he
  constructor
  · rintro ⟨x,hx,hp⟩
    obtain ⟨y,hy,hm⟩ := hg.transfer hx
    refine ⟨y,hy,(hs _ _ ?_).mp hp⟩
    intro p hq
    rw [at_lift, at_lift]
    exact hm _ hq
  rintro ⟨y,hy,hp⟩
  obtain ⟨x,hx,hm⟩ := hg.reverse.transfer hy
  refine ⟨x,hx,(hs _ _ ?_).mpr hp⟩
  intro p hq
  rw [at_lift, at_lift]
  exact hm _ hq

end Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle
