/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Pairing
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.PathCode
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cancellation without symmetry of the coupling distribution

Use minus prime at the highest positive level. Prime negates every
interaction phase with a remaining vertex. Global reversal restores it.
Consequently the kernel may be an arbitrary function of that phase,
including a characteristic function with nonzero imaginary part.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


open Definitions Message

variable {p : ℕ}

/-- A layer indexed by its positive disagreement level. -/
def shell (p t : ℕ) := Finset.univ.filter (fun a : Bits p => T a = t+1)

theorem stack (p t : ℕ) : histories p (t+1) = shell p t ∪ histories p t := by
  ext a
  simp only [histories,shell,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

theorem separate (p t : ℕ) : Disjoint (shell p t) (histories p t) := by
  refine Finset.disjoint_left.mpr fun a ha hb => ?_
  have h : T a = t+1 := (Finset.mem_filter.mp ha).2
  have h' : T a ≤ t := (Finset.mem_filter.mp hb).2
  omega

/-- Negate just the coordinates that prime left undisturbed. -/
def reflect (a : Bits p) : Bits p := fun j => !(prime a j)

theorem reflect_level (a : Bits p) : T (reflect a) = T a := by
  have h : T (reflect a) = T (prime a) := by
    apply le_antisymm
    · rw [level_le]
      exact fun r hr => congrArg Bool.not (matched _ hr)
    · rw [level_le]
      intro r hr
      simpa only [reflect,Bool.not_not] using congrArg Bool.not (matched (reflect a) hr)
  exact h.trans (prime_level a)

theorem reflect_twice : Function.Involutive (reflect (p := p)) := by
  intro a
  funext i
  have he : flips (T (reflect a)) i = flips (T a) i := by rw [reflect_level]
  change (!(prime (reflect a) i)) = a i
  rw [prime,he]
  simp only [reflect,prime]
  cases flips (T a) i <;> cases a i <;> rfl

/-- Pair interaction for an arbitrary single-edge response function. -/
def interaction (γ : Fin p → ℝ) (g : ℝ → ℂ) (a b : Bits p) := g (dot (Gamma γ) a b)

theorem interaction_comm (γ : Fin p → ℝ) (g : ℝ → ℂ) (a b : Bits p) :
    interaction γ g a b = interaction γ g b a := by rw [interaction,interaction,dot_comm]

theorem reflect_left (γ : Fin p → ℝ) (g : ℝ → ℂ) {a b : Bits p} (h : T b ≤ T a) :
    interaction γ g (reflect a) b = interaction γ g a b := by
  unfold reflect
  rw [interaction,interaction,dot_flip,dot_prime γ h,neg_neg]

theorem reflect_sign (β : Fin p → ℝ) {t : ℕ} {a : Bits p} (ha : a ∈ shell p t) :
    f β (reflect a) = -f β a := by
  have hz : T a = t+1 := (Finset.mem_filter.mp ha).2
  have h : ¬ InB0 a := fun hx => by have := (symmetric_iff a).mpr hx;omega
  unfold reflect
  rw [neg_weight,prime_weight β h]

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
