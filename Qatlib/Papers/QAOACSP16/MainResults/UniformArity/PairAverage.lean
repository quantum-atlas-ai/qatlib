/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.TwoFrozen
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The two-label response under independent table draws

The mixed product and both deleted-label sign terms have zero
expectation. The remaining lower bound is the product of the two
squared derivatives on the same frozen assignment.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Arity

open PredicateFour.CSPFamily PredicateFour.Typicality Greedy Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable (F : CSPFamily V P) (j : V) (b : V → Bool)
variable (ht : F.Typical)
include ht

private theorem fresh_score (x : V → Bool) {i l : Fin F.m} (hn : i ≠ l) (f : P → ℝ) :
    F.instanceLaw.expect (fun ω => f (ω l) * gradient F j x i (ω i)) = 0 := by
  have hf : uses {l} (fun ω : Fin F.m → P => f (ω l)) :=
    fun _ _ h => congrArg f (h l (Finset.mem_singleton_self _))
  exact cancel (fun _ => F.law) (gradient F j x i) hf
    (by simp [hn]) (MeanRule.gradient_zero F j x ht i)

variable (hb : ∀ i p x, (F.pred i p).val x = 0 ∨ (F.pred i p).val x = 1)
variable (h₂ : ∀ i, 2 ≤ (F.scope i).card)
variable (htop : ∀ i p, Walsh.coeff (F.pred i p).val (F.scope i) ≠ 0)
include hb h₂ htop

/-- The mean over input labels before averaging any frozen bits. -/
theorem pair_average {r : V → Bool} {i l : Fin F.m} (hne : i ≠ l)
    (he : active F.scope r j = {i,l}) (x : V → Bool) :
    8 * F.instanceLaw.expect (fun ω =>
      gradient F j x i (ω i) ^ 2 * gradient F j x l (ω l) ^ 2) ≤
      MeanRule.response F j r x b := by
  have hi : j ∈ F.scope i := site F.scope
    (show i ∈ active F.scope r j by simp [he])
  have hl : j ∈ F.scope l := site F.scope
    (show l ∈ active F.scope r j by simp [he])
  let u := gradient F j x
  let z := MeanRule.centered F j x
  let f (t : Fin F.m) (p : P) := Smooth.sign (b j) (z t p)
  have hh (ω : Fin F.m → P) :
      8*(u i (ω i)^2*u l (ω l)^2) - 2*(u i (ω i)*u l (ω l)) ≤
        (u i (ω i)+u l (ω l))*Smooth.sign (b j) (z i (ω i)+z l (ω l)) -
          f l (ω l)*u i (ω i) - f i (ω i)*u l (ω l) :=
    pair_score _ _ j (hb i (ω i)) (hb l (ω l))
      (by rw [F.pred_scope];exact hi) (by rw [F.pred_scope];exact hl)
      (by rw [F.pred_scope];exact h₂ i) (by rw [F.pred_scope];exact h₂ l)
      (by rw [F.pred_scope];exact htop i _) (by rw [F.pred_scope];exact htop l _) x (b j)
  have h := Avg.mono F.instanceLaw hh
  unfold u at h
  rw [Avg.sub,Avg.mul,Avg.mul,Avg.sub,Avg.sub,
    fresh_score F j ht x hne.symm (gradient F j x i),
    fresh_score F j ht x hne (f l),fresh_score F j ht x hne.symm (f i),
    mul_zero,sub_zero,sub_zero,sub_zero] at h
  rw [MeanRule.score_eq,he]
  simp only [Smooth.score,subtotal,Finset.sum_insert (by simp [hne] : i ∉ ({l}:Finset _)),
    Finset.sum_singleton]
  exact h

/-- Integrate the two-label bound using compatible derivative witnesses. -/
theorem two_gain {k : ℕ} (hw : F.BoundedArity k)
    (hs : ∀ i t, i ≠ t → (F.scope i ∩ F.scope t).card ≤ 1)
    {r : V → Bool} {i l : Fin F.m} (hne : i ≠ l) (he : active F.scope r j = {i,l}) :
    1/2*(1/(4:ℝ)^k) ≤ uniformCube.expect (fun x => MeanRule.response F j r x b) := by
  have hi : j ∈ F.scope i := site F.scope
    (show i ∈ active F.scope r j by simp [he])
  have hl : j ∈ F.scope l := site F.scope
    (show l ∈ active F.scope r j by simp [he])
  let g (x : V → Bool) (ω : Fin F.m → P) :=
    gradient F j x i (ω i)^2 * gradient F j x l (ω l)^2
  have h (ω : Fin F.m → P) : (1/16)*(1/(4:ℝ)^k) ≤
      uniformCube.expect (fun x => g x ω) :=
    two_frozen _ _ j (hb i (ω i)) (hb l (ω l))
      (by rw [F.pred_scope];exact hi) (by rw [F.pred_scope];exact hl)
      (by rw [F.pred_scope];exact hw i) (by rw [F.pred_scope];exact hw l)
      (by rw [F.pred_scope,F.pred_scope];exact hs i l hne)
      (by rw [F.pred_scope];exact htop i _) (by rw [F.pred_scope];exact htop l _)
  have h₁ := Avg.mono F.instanceLaw h
  rw [Avg.constant,← Avg.swap uniformCube F.instanceLaw g] at h₁
  have h₂' := Avg.mono uniformCube (pair_average F j b ht hb h₂ htop hne he)
  rw [Avg.mul] at h₂'
  refine le_trans ?_ h₂'
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 8))

end Qatlib.Papers.QAOACSP16.MainResults.Arity
