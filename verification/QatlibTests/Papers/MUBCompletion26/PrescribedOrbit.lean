/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MUBCompletion26.Completion.PrescribedOrbit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option warningAsError true
set_option autoImplicit false

open Matrix
open Qatlib.Papers.SpinFreeSim13.GroupFourier
open Qatlib.Papers.MUBCompletion26.Completion

private def phases : ZMod 4 → ℂ := fun _ => Complex.I

example (g : BlockCoordinate 4 → ℂ)
    (hflat : ∀ p, Complex.normSq (g p) = flatMass 4)
    (hanchor : ∀ q, Complex.normSq (blockOverlap (phaseColumn phases q) g) = flatMass 4) :
    (phaseCompletion phases g)ᴴ * phaseCompletion phases g = 1 ∧
      (∀ p, phaseCompletion phases g p (0, false) = g p) ∧
      (∀ q t, Complex.normSq (blockOverlap (phaseColumn phases q)
        (fun p => phaseCompletion phases g p t)) = flatMass 4) := by
  have hphases : ∀ j, Complex.normSq (phases j) = 1 := by
    intro j
    simp [phases]
  obtain ⟨_, _, hgram, hseed, _, hunbiased⟩ :=
    theorem6_1_prescribed_completion phases hphases g hflat hanchor
  exact ⟨hgram, hseed, hunbiased⟩

private noncomputable def qubitSeed (p : BlockCoordinate 1) : ℂ :=
  if p.2 then phaseScale 1 * Complex.I else phaseScale 1

private theorem qubitSeed_flat (p : BlockCoordinate 1) :
    Complex.normSq (qubitSeed p) = flatMass 1 := by
  obtain ⟨j, b⟩ := p
  cases b
  · exact phaseScale_normSq 1
  · simp [qubitSeed, Complex.normSq_mul, phaseScale_normSq]

private theorem qubitSeed_unbiased (q : BlockCoordinate 1) :
    Complex.normSq (blockOverlap (phaseColumn (fun _ => 1) q) qubitSeed) = flatMass 1 := by
  obtain ⟨r, b⟩ := q
  have hr : r = 0 := Subsingleton.elim _ _
  subst r
  have hform : blockOverlap (phaseColumn (fun _ : ZMod 1 => 1) (0, b)) qubitSeed =
      phaseScale 1 * phaseScale 1 * (if b then 1 - Complex.I else 1 + Complex.I) := by
    unfold blockOverlap
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool]
    cases b <;> simp [phaseColumn, qubitSeed, char, phaseScale_star] <;> ring
  have hsq : phaseScale 1 * phaseScale 1 = (1 / 2 : ℂ) := by
    have h := Complex.mul_conj (phaseScale 1)
    change phaseScale 1 * star (phaseScale 1) = (Complex.normSq (phaseScale 1) : ℂ) at h
    rw [phaseScale_star, phaseScale_normSq] at h
    simpa [flatMass] using h
  have hnorm : Complex.normSq (if b then 1 - Complex.I else 1 + Complex.I) = 2 := by
    cases b <;> norm_num [Complex.normSq_apply]
  rw [hform, hsq, Complex.normSq_mul, Complex.normSq_div, hnorm]
  norm_num [flatMass]

example :
    (phaseCompletion (fun _ : ZMod 1 => 1) qubitSeed)ᴴ *
      phaseCompletion (fun _ => 1) qubitSeed = 1 :=
  (theorem6_1_prescribed_completion (fun _ => 1) (fun _ => by simp)
    qubitSeed qubitSeed_flat qubitSeed_unbiased).2.2.1
