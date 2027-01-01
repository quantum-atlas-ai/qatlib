/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Conditional.Drift
public import Qatlib.Papers.LindbladSim16.MainResults.Conditional.Product
public import Qatlib.Papers.LindbladSim16.MainResults.Conditional.Sampler
public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Laws

@[expose] public section

/-!
# The product of jump marks and extra coefficients is the joint mass
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Conditional

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (Groups)
open Qatlib.Papers.LindbladSim16.MainResults.Mass
  (freeMass normalization activeMass jump background)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (compressed compressed_pos identity_branch bypass)
open scoped Classical

variable (L : Lists D m q) {t : ℝ}

set_option synthInstance.maxSize 4096

open Qatlib.Papers.LindbladSim16.MainResults.Draw
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (labels)
open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Papers.LindbladSim16.MainResults.Truncation (address)
open Qatlib.Papers.LindbladSim16.MainResults.Mass (jointMass indicator)

variable {s : Sample (Option (Fin m)) r h}

/-- Nonnegative weight of a coefficient conditional on the row label. -/
def coefficients (t : ℝ) (j : Option (Fin m)) (a : Label m q) :=
  ‖(L.rows t).coeff j a‖

theorem jump_factor (t : ℝ) (j : Option (Fin m)) (hj : j ≠ none) (a : Label m q) :
    jump L t j * categorical (zeroLabel m q) (coefficients L t j) a =
      coefficients L t j a := by
  have hm : (∑ b, coefficients L t j b) = jump L t j := by
    cases j with
    | none => contradiction
    | some i => exact L.jump_mass t i
  rw [←hm]
  exact scale_categorical _ (fun _ => norm_nonneg _) _

/-- Separate the forced jump normalizers, conditional jump marks, and
extra drift product. No division by a zero jump rate is used. -/
theorem factors (t : ℝ) (a : Small (bypass m q) r h) :
    (∏ i ∈ support (address a), jump L t ((address a).val i)) *
      (∏ i ∈ support (address a), categorical (zeroLabel m q)
        (coefficients L t ((address a).val i)) (a.val i).2) *
      (∏ i ∈ support (extras a), ‖(L.rows t).coeff none ((extras a).val i)‖) =
    jointMass L t a := by
  have he := separate (z:=(none : Option (Fin m))) (u:=zeroLabel m q) a (coefficients L t)
  rw [←Finset.prod_mul_distrib]
  refine Eq.trans ?_ he.symm
  refine congrArg (· * (∏ i ∈ support (extras a),
    ‖(L.rows t).coeff none ((extras a).val i)‖)) (Finset.prod_congr rfl fun i hi => ?_)
  exact jump_factor L t _ (Finset.mem_filter.mp hi).2 _

end Qatlib.Papers.LindbladSim16.MainResults.Conditional
