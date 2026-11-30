/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

/-!
# The marked branch of a flagged uniform state

In [FarhiHarrow2016], Section 4, Eqs. (22)–(24), a Boolean query toggles
a clean flag on a uniform state. The flag-one branch has Born mass equal
to the marked fraction. With positive marked cardinality, normalizing
this branch gives the uniform marked state of Eq. (24). An empty marked
set gives zero success mass.

[Fixed preprint](https://arxiv.org/abs/1602.07674v2)
-/

set_option autoImplicit false

open scoped BigOperators

namespace Qatlib.Papers.QAOASupremacy16.CountGadgets

variable {X : Type*} [Fintype X]

/-- The computational-basis permutation that toggles a flag on marked inputs. -/
def markPermutation (f : X → Bool) : Equiv.Perm (X × Bool) :=
  Function.Involutive.toPerm (fun p => (p.1, p.2 ^^ f p.1)) (by
    rintro ⟨x, b⟩
    cases b <;> cases h : f x <;> simp [h])

/-- The flag-zero state with a uniform input amplitude. -/
noncomputable def uniformFlagSeed (X : Type*) [Fintype X] : X × Bool → ℂ :=
  fun p => if p.2 then 0 else (Real.sqrt (Fintype.card X) : ℂ)⁻¹

/-- The amplitude of the oracle-permuted state at flag one. -/
noncomputable def markedAmplitude (f : X → Bool) (x : X) : ℂ :=
  uniformFlagSeed X ((markPermutation f).symm (x, true))

/-- The flag-one sector keeps precisely the marked input amplitudes. -/
theorem marked_amplitude_eq (f : X → Bool) (x : X) :
    markedAmplitude f x = if f x then (Real.sqrt (Fintype.card X) : ℂ)⁻¹ else 0 := by
  cases h : f x <;>
    simp [markedAmplitude, uniformFlagSeed, markPermutation, Function.Involutive.toPerm, h]

/-- The Born mass of the selected flag. -/
noncomputable def selectionMass (f : X → Bool) : ℝ := ∑ x, ‖markedAmplitude f x‖ ^ 2

/-- The flag-one Born mass is exactly the marked fraction. -/
theorem selection_mass_eq (f : X → Bool) :
    selectionMass f = ((Finset.univ.filter fun x => f x = true).card : ℝ) / Fintype.card X := by
  classical
  have hnorm : ‖(Real.sqrt (Fintype.card X) : ℂ)⁻¹‖ ^ 2 = ((Fintype.card X : ℝ))⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity)]
  unfold selectionMass
  simp_rw [marked_amplitude_eq, apply_ite (fun z : ℂ => ‖z‖ ^ 2), hnorm]
  simp [← Finset.sum_filter, div_eq_mul_inv]

/-- A marked input makes the conditioning event possible. -/
theorem selection_mass_pos (f : X → Bool) (h : ∃ x, f x = true) :
    0 < selectionMass f := by
  classical
  obtain ⟨x, hx⟩ := h
  have hcard : 0 < (Finset.univ.filter fun y => f y = true).card :=
    Finset.card_pos.mpr ⟨x, by simp [hx]⟩
  have hspace : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [selection_mass_eq]
  positivity

/-- The selected branch scaled by the reciprocal square root of its Born mass. -/
noncomputable def conditionedAmplitude (f : X → Bool) (x : X) : ℂ :=
  (Real.sqrt (selectionMass f) : ℂ)⁻¹ * markedAmplitude f x

/-- Conditioning on flag one gives the uniform amplitude over the marked inputs. -/
theorem conditioned_amplitude_eq (f : X → Bool) (h : ∃ x, f x = true) (x : X) :
    conditionedAmplitude f x =
      if f x then (Real.sqrt (Finset.univ.filter fun y => f y = true).card : ℂ)⁻¹ else 0 := by
  obtain ⟨w, _⟩ := h
  have hX : 0 < (Fintype.card X : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨w⟩ : 0 < Fintype.card X)
  have hs :
      Real.sqrt (((Finset.univ.filter fun y => f y = true).card : ℝ) / Fintype.card X) *
        Real.sqrt (Fintype.card X) = Real.sqrt (Finset.univ.filter fun y => f y = true).card := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hX.ne']
  cases hx : f x
  · simp [conditionedAmplitude, marked_amplitude_eq, hx]
  · simp only [conditionedAmplitude, marked_amplitude_eq, hx, ite_true, selection_mass_eq]
    rw [← mul_inv, ← Complex.ofReal_mul, hs]

end Qatlib.Papers.QAOASupremacy16.CountGadgets
