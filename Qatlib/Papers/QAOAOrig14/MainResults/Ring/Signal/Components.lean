/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signed
public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Spin

@[expose] public section

/-!
# Amplitudes with a flipped initial segment

Write a pair of site components as a spin times an amplitude
evaluated after flipping the sites strictly before or through j.
Moving the second endpoint to j+1 gives the bond components.
At the wrap this uses invariance under a global bit flip.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Signed
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOADepthCut22.MainResults.Hyper (spin)

/-- Sites of the auxiliary signed ring. -/
abbrev Site (n : ℕ) := Fin (n+3)

/-- Amplitudes in the full physical basis. -/
abbrev Ket (n : ℕ) := (Site n → Bool) → ℂ

/-- Reverse exactly the sign of the closing edge in the objective. -/
def marked (n : ℕ) := cost (Fin.last (n+2))

variable {n : ℕ} (j : Site n) (ψ : Ket n)

/-- Invariance under complementing all sites. -/
def symmetric := ∀ x, ψ (fun i => !(x i)) = ψ x

/-- Initial segment ending just before j. -/
def prior (i : Site n) := decide (i.val < j.val)

/-- First site component. -/
def left (x : Site n → Bool) := (spin (x j) : ℂ) * ψ (flip (prior j) x)

/-- Second site component. -/
def right (x : Site n → Bool) := (spin (x j) : ℂ) * ψ (flip (mask j) x)

/-- Difference at a bond after the initial-segment flip. -/
def loss (x : Site n → Bool) :=
  ((spin (x j) : ℂ) - (spin (x (j+1)) : ℂ)) * ψ (flip (mask j) x)

/-- Sum at the same bond. -/
def gain (x : Site n → Bool) :=
  ((spin (x j) : ℂ) + (spin (x (j+1)) : ℂ)) * ψ (flip (mask j) x)

/-- Toggling j converts the shorter initial segment into the longer one. -/
theorem through (x : Site n → Bool) : flip (prior j) (toggle j x) = flip (mask j) x := by
  funext i
  by_cases h : i = j
  · subst i
    simp [flip,prior,mask,toggle]
  · have hh : i < j ↔ i ≤ j := ⟨le_of_lt,fun hle => lt_of_le_of_ne hle h⟩
    simp [flip,prior,mask,toggle,h,hh]

/-- A cyclic shift of the first site component gives the right
endpoint spin times the same flipped amplitude as the second. -/
theorem shifted_left (hψ : symmetric ψ) (x : Site n → Bool) :
    left (j+1) ψ x = (spin (x (j+1)) : ℂ) * ψ (flip (mask j) x) := by
  rw [left]
  by_cases h : j = Fin.last (n+2)
  · subst j
    have hl : flip (prior (Fin.last (n+2)+1)) x = x := by
      funext i
      simp [flip,prior]
    have hr : flip (mask (Fin.last (n+2))) x = (fun i => !(x i)) := by
      funext i
      have hi : i.val ≤ n+2 := by omega
      simp [flip,mask,hi]
    rw [hl,hr,hψ]
  · have hm : prior (j+1) = mask j := by
      funext i
      have hj : j < Fin.last (n+2) := lt_of_le_of_ne (Fin.le_last _) h
      simp only [prior,mask,Fin.val_add_one_of_lt hj,Nat.lt_succ_iff]
    rw [hm]

/-- Difference of shifted site components. -/
theorem loss_eq (hψ : symmetric ψ) : loss j ψ = right j ψ - left (j+1) ψ := by
  funext x
  rw [Pi.sub_apply,shifted_left j ψ hψ,loss,right,sub_mul]

/-- Sum of shifted site components. -/
theorem gain_eq (hψ : symmetric ψ) : gain j ψ = right j ψ + left (j+1) ψ := by
  funext x
  rw [Pi.add_apply,shifted_left j ψ hψ,gain,right,add_mul]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
