/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.OneEdge
import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.EvolutionBridge
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Modes reached from the empty set

On K₁ ⊔ K₂ the walk from the empty vertex occupies the
endpoint-symmetric subspace. Four explicit eigenvectors in that
subspace suffice to compute the full walk on the input ket.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Independent.OneEdge

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit (evolve)

/-- On each row the walk flips the isolated bit or changes the
occupied endpoint through the empty edge configuration. -/
theorem mixer_row (v : Legal graph → ℂ) (a : Bool) (j : Option Bool) :
    (mixer graph *ᵥ v) (label a j) = v (label (!a) j) +
      match j with
      | none => v (label a (some true)) + v (label a (some false))
      | some _ => v (label a none) := by
  rw [Matrix.mulVec,dotProduct,sum_legal]
  simp only [Fintype.sum_bool,Fintype.sum_option]
  cases a <;> rcases j with _|(_|_) <;>
    simp only [mixer,Matrix.of_apply,distance,Finset.card_filter,Fintype.sum_option,
      Fintype.sum_bool,label] <;> norm_num <;> ring

/-- Candidate eigenvector with separate weights for the isolated
vertex and for a selected endpoint. -/
def mode (s t : ℂ) (x : Legal graph) : ℂ :=
  (if x.bits none then s else 1) *
    (if x.bits (some false) || x.bits (some true) then t else 1)

/-- The two weights multiply on product labels. -/
theorem mode_label (s t : ℂ) (a : Bool) (j : Option Bool) :
    mode s t (label a j) = (if a then s else 1) * (if j.isSome then t else 1) := by
  rcases j with _|(_|_) <;> simp [mode,label]

/-- Eigenvalue equation for the four sign choices. -/
theorem mixer_mode (s t : ℂ) (hs : s^2 = 1) (ht : t^2 = 1/2) :
    mixer graph *ᵥ mode s t = (s+2*t) • mode s t := by
  funext x
  obtain ⟨⟨a,j⟩,rfl⟩ := labels.surjective x
  change (mixer graph *ᵥ mode s t) (label a j) = _
  rw [mixer_row,Pi.smul_apply,smul_eq_mul]
  change _ = (s+2*t) * mode s t (label a j)
  cases a <;> rcases j with _|(_|_) <;> simp [mode_label] <;>
    ring_nf <;> simp [hs,ht] <;> ring

/-- The empty label is the sum of the four modes, with equal coefficient. -/
theorem decompose (d : ℂ) :
    start graph = (1/4:ℂ) •
      ((mode 1 d + mode 1 (-d)) + (mode (-1) d + mode (-1) (-d))) := by
  funext x
  obtain ⟨⟨a,j⟩,rfl⟩ := labels.surjective x
  have he : empty graph = labels (false,none) := by
    apply Legal.ext
    funext v
    cases v <;> rfl
  simp only [start,Pi.single_apply,he,labels.injective.eq_iff]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  change _ = (1/4:ℂ) * ((mode 1 d (label a j) + mode 1 (-d) (label a j)) +
    (mode (-1) d (label a j) + mode (-1) (-d) (label a j)))
  cases a <;> rcases j with _|(_|_) <;> simp [mode_label]
  ring

/-- Matrix exponential on a mode of the actual restricted driver. -/
theorem evolve_mode (b : ℝ) (s t : ℂ) (hs : s^2 = 1) (ht : t^2 = 1/2) :
    evolve b (mixer graph) *ᵥ mode s t =
      Complex.exp (-Complex.I * (b:ℂ) * (s+2*t)) • mode s t := by
  unfold evolve
  apply Qatlib.Papers.AnalogDigital96.MainResults.matrix_exp_mulVec_of_eigen
  rw [Matrix.smul_mulVec,Matrix.smul_mulVec,mixer_mode s t hs ht,smul_smul]
  funext x
  simp only [Pi.smul_apply,Complex.real_smul,Complex.ofReal_neg,smul_eq_mul]
  ring

end Qatlib.Papers.QAOAOrig14.MainResults.Independent.OneEdge
