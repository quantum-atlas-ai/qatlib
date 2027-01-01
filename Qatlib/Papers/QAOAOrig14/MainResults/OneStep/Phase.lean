/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Eliminate
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact single-edge and two-edge phase averages

For an edge attached to an eliminated wire the phase average is a
cosine. Two edges with a shared wire instead see a doubled angle
when their retained endpoints agree and zero angle otherwise.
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

/-- Phase supplied by a single incident edge when its endpoint flips. -/
def link (γ : ℝ) (a b : Bool) : ℂ :=
  Complex.exp (-Complex.I * γ * (sgn a b : ℂ))

/-- The surviving factor for a common neighbor. -/
def shared (γ : ℝ) (a b : Bool) : ℂ :=
  if a = b then (Real.cos (2*γ) : ℂ) else 1

/-- Resolve an edge phase into its even and odd parts. -/
theorem link_eq (γ : ℝ) (a b : Bool) :
    link γ a b = (Real.cos γ : ℂ) - Complex.I * Real.sin γ * (sgn a b : ℂ) := by
  unfold link sgn
  split
  · rw [Complex.ofReal_one,mul_one,
      show -Complex.I * (γ:ℂ) = -(γ:ℂ) * Complex.I by ring,Complex.exp_mul_I]
    simp only [Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos,Complex.ofReal_sin]
    ring
  · rw [Complex.ofReal_neg,Complex.ofReal_one,
      show -Complex.I * (γ:ℂ) * -1 = (γ:ℂ) * Complex.I by ring,Complex.exp_mul_I]
    simp only [Complex.ofReal_cos,Complex.ofReal_sin]
    ring

/-- Flipping the free endpoint cancels the odd part. -/
theorem link_sum (γ : ℝ) (a b : Bool) :
    link γ a b + link γ a (!b) = 2 * (Real.cos γ : ℂ) := by
  rw [link_eq,link_eq]
  cases a <;> cases b <;> simp [sgn] <;> ring

/-- At a common neighbor the same bit occurs in both link phases. -/
theorem shared_sum (γ : ℝ) (a b c : Bool) :
    link γ a c * link γ b c + link γ a (!c) * link γ b (!c) =
      2 * shared γ a b := by
  by_cases h : a = b
  · subst b
    have hd (d) : link γ a d * link γ a d = link (2*γ) a d := by
      unfold link
      rw [← Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
      congr 1
      ring
    rw [hd,hd,link_sum]
    simp [shared]
  · have hd (d) : link γ a d * link γ b d = 1 := by
      have hn : sgn b d = -sgn a d := by
        cases a <;> cases b <;> cases d <;> simp_all [sgn]
      unfold link
      rw [← Complex.exp_add,hn,Complex.ofReal_neg,mul_neg,add_neg_cancel,Complex.exp_zero]
    rw [hd,hd,shared,ite_eq_right h]
    norm_num

/-- The phase on the observed edge has an extra parity factor. -/
theorem marked_sum (γ : ℝ) (a b : Bool) :
    (sgn a b : ℂ) * link γ a b + (sgn a (!b) : ℂ) * link γ a (!b) =
      2 * (-Complex.I * Real.sin γ) := by
  rw [link_eq,link_eq]
  cases a <;> cases b <;> simp [sgn] <;> ring

end OneStep

end Qatlib.Papers.QAOAOrig14.MainResults
