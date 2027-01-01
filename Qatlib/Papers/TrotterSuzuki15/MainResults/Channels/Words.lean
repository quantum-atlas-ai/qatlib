/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Every signed product restricts to a word of the same length
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}

/-- A physical signed-duration exponential of one of the
two fixed original summands. -/
def Legal (G : Gate Space) :=
  ∃ (i : Fin 2) (t : ℝ), G = physical i.castSucc t

/-- A full pulse acts in each component through its own signed
physical factor, with the very same real duration. -/
theorem restrict_gate {G : Gate Space} (h : Legal G) (n : ℕ) :
    ∃ F : Gate Ambient, Factor (pos n) F ∧
      (∀ z : Space, G z n = F (z n)) ∧
      (∀ a : Ambient, G (channel n a) = channel n (F a)) := by
  obtain ⟨i,t,rfl⟩ := h
  exact ⟨_,(active_iff _ _).mpr ⟨i,t,rfl⟩,fun _ => rfl,fun _ => action_one _ _ _ _⟩

/-- A full signed product restricts to a product of exactly the
same length on every component, including when the input has
components elsewhere. -/
theorem restrict_word (n : ℕ) (xs : List (Gate Space)) (h : ∀ G ∈ xs, Legal G) :
    ∃ ys : List (Gate Ambient), ys.length = xs.length ∧ (∀ F ∈ ys, Factor (pos n) F) ∧
      (∀ z : Space, product xs z n = product ys (z n)) ∧
      (∀ a : Ambient, product xs (channel n a) = channel n (product ys a)) := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp,fun _ => rfl,fun _ => rfl⟩
  | cons G gs ih =>
    obtain ⟨F,hF,ha,hb⟩ := restrict_gate (h G List.mem_cons_self) n
    obtain ⟨ys,hl,hw,h₁,h₂⟩ := ih (fun H hH => h H (List.mem_cons_of_mem _ hH))
    refine ⟨F::ys,by simp only [List.length_cons,hl],?_,?_,?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl|h'
      · exact hF
      exact hw _ h'
    · intro z
      rw [product,product,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,ha,h₁]
    intro a
    rw [product,product,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,h₂,hb]

/-- For the nth input the physical error norm for the entire
direct sum is exactly the error on one component. -/
theorem restrict_error (n : ℕ) (xs : List (Gate Space)) (h : ∀ G ∈ xs, Legal G) :
    ∃ ys : List (Gate Ambient), ys.length = xs.length ∧ (∀ F ∈ ys, Factor (pos n) F) ∧
      ∀ c : ℂ, ‖c • evolution clock (state n) - product xs (state n)‖ =
      ‖c • target clock (inputState (pos n) (small n)) -
        product ys (inputState (pos n) (small n))‖ := by
  obtain ⟨ys,hl,hw,_,hh⟩ := restrict_word n xs h
  refine ⟨ys,hl,hw,fun c => ?_⟩
  rw [evolution,state,action_one,hh,← map_smul,← map_sub,channel_norm]

/-- The quartic lower bound holds on one fixed triple of
physical groups as only the initial input changes. -/
theorem lower (n : ℕ) (xs : List (Gate Space)) (h : ∀ G ∈ xs, Legal G)
    {c : ℂ} (hc : ‖c‖ = 1)
    (he : ‖c • evolution clock (state n) - product xs (state n)‖ ≤ 1/16) :
    resolution n^4/8 ≤ (xs.length:ℝ) := by
  obtain ⟨ys,hl,hw,hx⟩ := restrict_error n xs h
  rw [hx] at he
  have hN := necessary (pos n) (small n) ys hw hc he
  have hp := zero_lt_one.trans_le (resolution_ge n)
  rw [hl,width,spacing,← div_eq_mul_one_div,le_div_iff₀ (by positivity)] at hN
  linarith

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
