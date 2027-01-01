/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Levels
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Four tests enclose the first two levels

The brackets refer to unshifted energies. The definition uses any
normalized minimizing vector, with the same energy by minimality.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

open Coherent Tunneling

/-- Ordered spectral enclosure in the real symmetric sector at unit field. -/
def Bracket (n : ℕ) (s a b c d : ℝ) : Prop :=
  ∀ u : Fin (n+1) → ℝ, Ground (spikeField n 1 s) u →
    let e := mean u (spikeField n 1 s)
    a ≤ e ∧ e < b ∧ c ≤ e + spikeFieldGap n 1 s ∧ e + spikeFieldGap n 1 s < d

/-- Turn four finite sign checks into a pair of spectral brackets. -/
theorem of_tests {n a b e f g j : ℕ} (hn : 0 < n) (hb : 0 < b)
    (r s t u : Fin (n+1)) (htu : t ≠ u)
    (h₁ : (Test.mk a b e (fun _ => false) : Test n).Accepted)
    (h₂ : (Test.mk a b f (fun i => i == r.val) : Test n).Accepted)
    (h₃ : (Test.mk a b g (fun i => i == s.val) : Test n).Accepted)
    (h₄ : (Test.mk a b j (fun i => i == t.val || i == u.val) : Test n).Accepted) :
    Bracket n ((a:ℝ)/b) (e/(2*(b:ℝ))) (f/(2*(b:ℝ))) (g/(2*(b:ℝ))) (j/(2*(b:ℝ))) := by
  intro x hx
  have hs (i : Fin (n+1)) (hi : i ≠ s) : (i.val == s.val) = false :=
    by simp [show i.val ≠ s.val from fun h => hi (Fin.ext h)]
  exact ⟨Test.low _ hb h₁ (fun _ => rfl) hx,
    Test.one _ hb h₂ r (beq_self_eq_true _) hx,
    Test.next_lower _ hb h₃ hn s hs hx,
    Test.two _ hb h₄ hn htu (by simp) (by simp) hx⟩

namespace Bracket

variable {n : ℕ} {s a b c d : ℝ}

/-- Subtract the brackets using opposite endpoints. -/
theorem gap (h : Bracket n s a b c d) (hn : 0 < n) :
    c - b < spikeFieldGap n 1 s ∧ spikeFieldGap n 1 s < d - a := by
  obtain ⟨u,hu,_⟩ := separated (spikeField_isHermitian n 1 s)
    (by rw [Fintype.card_fin];omega)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h u hu
  constructor <;> linarith

end Bracket

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
