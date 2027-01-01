/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Squares
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact finite number-basis form and both variational transports
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

open Matrix
open StrongField (clip)
variable {f₁ g₁ f₂ g₂ : ℕ → ℝ}

/-- Finite occupation-basis form. All but a diagonal ladder are positive
squares when b is positive. -/
def rotated (n : ℕ) (σ a b : ℝ) (f : ℕ → ℝ) :=
  weighted n (diagonal σ a b) f+
    b*mass₁ n (linear n σ b f)+fourthPower*mass₁ n (quadratic n σ a b f)

/-- Equality of the exact physical input form and the rotated form on the
entire symmetric sector of the auxiliary spin. -/
theorem Dual.form (h : Dual n f g) (hs : 0 < σ) (a : ℝ) (hb : 0 < b) :
    cost n σ a g = rotated n σ a b f := by
  have hd : weighted n (diagonal σ a b) f =
      weighted n (number σ) f+base σ a b*mass₁ n f := by
    simp only [weighted,diagonal,add_mul,mass₁,sum_add_distrib,mul_sum]
  rw [h.number_cost hs,rotated,hd,h.linear_mass,h.quadratic_mass,← h.mass]
  have hv : weighted n (fun i => residual σ a (location n σ i)) g =
      base σ a b*mass₁ n g+
      b*weighted n (fun i => (location n σ i-lCenter b)^2) g+
      fourthPower*weighted n (fun i => (location n σ i^2-qCenter σ a b)^2) g := by
    simp only [weighted,mass₁,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [complete hs hb]
    ring
  rw [hv]
  ring

/-- An occupation-space lower test applies to every finite spatial family. -/
theorem lower_test (hs : 0 < σ) (hb : 0 < b)
    (h : ∀ f g : ℕ → ℝ, ∃ x y, Mode q x y ∧
      E*mass₁ n (x • f+y • g) ≤ rotated n σ a b (x • f+y • g)) :
    Barrier q n σ a E := by
  intro f g
  obtain ⟨u,hu⟩ := dual_exists n f
  obtain ⟨v,hv⟩ := dual_exists n g
  obtain ⟨x,y,hm,hc⟩ := h u v
  have ht := hu.symm.combo hv.symm x y
  exact ⟨x,y,hm,by rw [ht.mass,ht.form hs a hb];exact hc⟩

/-- An occupation-space upper trial also provides a normalized spatial trial. -/
theorem upper_test (hs : 0 < σ) (hb : 0 < b) (f g : ℕ → ℝ)
    (h : ∀ x y, Mode q x y → mass₁ n (x • f+y • g) = 1 ∧
      rotated n σ a b (x • f+y • g) ≤ E) : Ceiling q n σ a E := by
  obtain ⟨u,hu⟩ := dual_exists n f
  obtain ⟨v,hv⟩ := dual_exists n g
  refine ⟨u,v,?_⟩
  intro x y hm
  have ht := hu.combo hv x y
  rw [ht.mass,ht.form hs a hb]
  exact h x y hm

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
