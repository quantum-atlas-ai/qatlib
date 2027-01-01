/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Phase
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Phase factors incident to a single flipped site

The marked edge must be retained until the last average. Its parity
changes the sine term and contributes no cosine term.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {u v : V}

namespace OneStep


open Definitions

/-- The product of the edge phases on a fan with center u. -/
def fan (γ : ℝ) (u : V) (s : Finset V) (x : V → Bool) : ℂ :=
  ∏ i ∈ s, link γ (x u) (x i)

omit [Fintype V] in
/-- A product over disjoint neighbor groups splits exactly. -/
theorem fan_union (γ : ℝ) (u : V) {s t : Finset V} (h : Disjoint s t)
    (x : V → Bool) : fan γ u (s ∪ t) x = fan γ u s x * fan γ u t x :=
  Finset.prod_union h

omit [Fintype V] in
/-- An unrelated toggle does not affect any phase in the fan. -/
theorem fan_fixed (γ : ℝ) {s : Finset V} (hu : v ≠ u) (hs : v ∉ s) (x : V → Bool) :
    fan γ u s (toggle v x) = fan γ u s x := by
  unfold fan
  refine Finset.prod_congr rfl fun i hi => ?_
  have hv : i ≠ v := fun e => hs (e ▸ hi)
  simp [toggle,hu.symm,hv]

/-- Integrate one independent cosine factor for each neighbor in s. -/
theorem fan_average (γ : ℝ) (s : Finset V) (hu : u ∉ s)
    (f : (V → Bool) → ℂ) (hf : ∀ i ∈ s, ∀ x, f (toggle i x) = f x) :
    avg (fun x => f x * fan γ u s x) = (Real.cos γ : ℂ)^s.card * avg f := by
  have hn (i) (hi : i ∈ s) : u ≠ i := fun e => hu (e.symm ▸ hi)
  refine Eq.trans (eliminate s f (fun i x => link γ (x u) (x i))
    (fun _ _ => (Real.cos γ : ℂ)) hf ?_ (fun _ _ _ _ _ _ => rfl) ?_) ?_
  · intro i hi j _ hij x
    simp [toggle,hn i hi,hij.symm]
  · intro i hi x
    simp only [toggle,Function.update_of_ne (hn i hi),Function.update_self]
    exact link_sum _ _ _
  · simp only [Finset.prod_const,mul_comm (f _) _,avg_mul]

/-- Averaging just the two endpoint signs kills the bare parity. -/
theorem bare (h : u ≠ v) :
    avg (fun x : V → Bool => (sgn (x u) (x v) : ℂ)) = 0 := by
  rw [← avg_const (V := V) 0]
  refine by_toggle v _ _ fun x => ?_
  simp only [toggle,Function.update_of_ne h,Function.update_self]
  cases x u <;> cases x v <;> norm_num [sgn]

/-- A marked edge produces a sine and all other edges produce cosines. -/
theorem one_flip (γ : ℝ) (s : Finset V) (hu : u ∉ s) (hv : v ∈ s) :
    avg (fun x => (sgn (x u) (x v) : ℂ) * fan γ u s x) =
      (Real.cos γ : ℂ)^(s.card - 1) * (-Complex.I * Real.sin γ) := by
  have h : u ≠ v := fun e => hu (e.symm ▸ hv)
  let f := fun x : V → Bool => (sgn (x u) (x v) : ℂ) * link γ (x u) (x v)
  have he (x : V → Bool) : (sgn (x u) (x v) : ℂ) * fan γ u s x =
      f x * fan γ u (s.erase v) x := by
    rw [fan,← Finset.mul_prod_erase _ _ hv,← mul_assoc]
    rfl
  have hf : avg f = -Complex.I * Real.sin γ := by
    rw [← avg_const (V := V) (-Complex.I * Real.sin γ)]
    refine by_toggle v _ _ fun x => ?_
    simp only [f,toggle,Function.update_of_ne h,Function.update_self]
    exact marked_sum _ _ _
  simp_rw [he]
  rw [fan_average γ _ (fun ht => hu (Finset.mem_of_mem_erase ht)) f ?_,
    Finset.card_erase_of_mem hv,hf]
  intro i hi x
  have h₁ : u ≠ i := fun e => hu (e.symm ▸ Finset.mem_of_mem_erase hi)
  simp [f,toggle,h₁,(Finset.mem_erase.mp hi).1.symm]

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
