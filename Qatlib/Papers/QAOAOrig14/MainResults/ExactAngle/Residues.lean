/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Remainder
public import Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle.Insert

@[expose] public section

/-!
# Sign tests at moving algebraic roots

The largest nonvanishing coefficient may depend on the input. Recursing
through all lower tails retains a finite set of tests valid for every
specialization, including zero polynomials.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle

open Polynomial
open scoped Classical

variable {R : Type} [CommRing R]

/-- Agreement on finitely many signs of parameter polynomials. -/
def Tests (s : Finset R) (u v : R →+* ℝ) : Prop := ∀ i ∈ s, Same (u i) (v i)

/-- Restrict a matching parameter record to a smaller test family. -/
theorem Tests.restrict {s t : Finset R} {u v : R →+* ℝ} (h : Tests t u v)
    (hs : s ⊆ t) : Tests s u v := fun i hi => h i (hs hi)

/-- Restrict a matching point record to a smaller test family. -/
theorem Agree.restrict {ι : Type} {s t : Finset ι} {f g : ι → ℝ → ℝ} {x y : ℝ}
    (h : Agree t f g x y) (hs : s ⊆ t) : Agree s f g x y := fun i hi => h i (hs hi)

/-- The value of p at a nontrivial zero of q is determined by parameter
signs and lower-degree remainders at the same point. -/
theorem at_root (p q : R[X]) :
    ∃ (t : Finset R) (s : Finset R[X]),
      (∀ r ∈ s, r.natDegree < q.natDegree) ∧
      ∀ (u v : R →+* ℝ) (x y : ℝ), Tests t u v → Agree s (atPoint u) (atPoint v) x y →
        atPoint u q x = 0 → atPoint v q y = 0 → (∃ w, atPoint u q w ≠ 0) →
        Same (atPoint u p x) (atPoint v p y) := by
  classical
  induction q using WellFounded.induction (measure fun q : R[X] => q.natDegree).wf with
  | h q ih =>
    by_cases hz : q.natDegree = 0
    · refine ⟨∅, ∅, by simp, ?_⟩
      rintro u v x y _ _ hu _ ⟨w,hw⟩
      apply (hw _).elim
      rw [eq_C_of_natDegree_eq_zero hz] at hu ⊢
      simpa [atPoint] using hu
    have hq := Nat.pos_of_ne_zero hz
    have hl := (eraseLead_natDegree_le q).trans_lt (show q.natDegree - 1 < q.natDegree by omega)
    obtain ⟨t,s,hd,h⟩ := ih q.eraseLead hl
    obtain ⟨r,e,hr,he⟩ := remainder q hq p
    refine ⟨insert q.leadingCoeff t, insert r s, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|hm
      · exact hr
      exact (hd _ hm).trans hl
    intro u v x y ht hs hu hv hn
    have lc := ht _ (Finset.mem_insert_self _ _)
    by_cases h₀ : u q.leadingCoeff = 0
    · apply h u v x y (ht.restrict (Finset.subset_insert _ _))
        (hs.restrict (Finset.subset_insert _ _))
      · rwa [at_erase u q h₀]
      · rwa [at_erase v q (lc.eq_zero.mp h₀)]
      rwa [at_erase u q h₀]
    have j := hs _ (Finset.mem_insert_self _ _)
    rw [he u x hu, he v y hv] at j
    exact j.of_mul (lc.power e) (pow_ne_zero _ h₀)

/-- Combine the finite remainder certificates needed at all retained cuts. -/
theorem residues (p : R[X]) (b : Finset R[X]) (d : ℕ) (h : ∀ q ∈ b, q.natDegree ≤ d) :
    ∃ (t : Finset R) (s : Finset R[X]),
      (∀ r ∈ s, r.natDegree < d) ∧
      ∀ (u v : R →+* ℝ) (x y : ℝ), Tests t u v → Agree (b ∪ s) (atPoint u) (atPoint v) x y →
        Marked b (atPoint u) x y → Same (atPoint u p x) (atPoint v p y) := by
  classical
  choose ts ss hd hr using at_root p
  refine ⟨b.biUnion ts, b.biUnion ss, ?_, ?_⟩
  · intro r hm
    obtain ⟨q,hq,hr⟩ := Finset.mem_biUnion.mp hm
    exact (hd q _ hr).trans_le (h _ hq)
  rintro u v x y ht e ⟨q,hq,hu,hn⟩
  have hv := (e q (Finset.mem_union_left _ hq)).eq_zero.mp hu
  apply hr q u v x y _ _ hu hv hn
  · exact ht.restrict fun i hi => Finset.mem_biUnion.mpr ⟨q,hq,hi⟩
  exact e.restrict fun i hi => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,hi⟩)

end Qatlib.Papers.QAOAOrig14.MainResults.ExactAngle
