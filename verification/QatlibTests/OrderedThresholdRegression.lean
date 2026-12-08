/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.SortDistinct01.MainResults.CutoffIndex
import Qatlib.Papers.SortDistinct01.MainResults.ThreeBitPotential
import Qatlib.Papers.SortDistinct01.MainResults.ThresholdAlgorithm

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.SortDistinct01.MainResults
open Qatlib.Papers.SortDistinct01.MainResults.OrderedSearch (orderedPotential phaseOracle signOf)
open scoped ComplexInnerProductSpace BigOperators

example :
    orderedPotential (fun x j => if j = 0 then lastAddressKet
      else phaseOracle (signOf x.val) lastAddressKet) 0 -
    orderedPotential (fun x j => if j = 0 then lastAddressKet
      else phaseOracle (signOf x.val) lastAddressKet) 1 = 12 :=
  public_last_address_progress

example : (Hilbert.orderedSearchMatrix 3 1 1 - Hilbert.orderedSearchMatrix 2 1 1) = (3 : ℂ)⁻¹ := by
  simpa using padded_kernel_difference (1 : Fin 2) (1 : Fin 2)

example (U : SearchSpace 2 3 ℂ ≃ₗᵢ[ℂ] SearchSpace 2 3 ℂ)
    (u : SearchSpace 2 3 ℂ) (hu : ‖u‖ = 1)
    (P : Fin 3 → SearchSpace 2 3 ℂ →L[ℂ] SearchSpace 2 3 ℂ)
    (hi : ∀ k x, P k (P k x) = P k x) (hs : ∀ k x y, ⟪P k x,y⟫ = ⟪x,P k y⟫)
    (hsep : ∀ k l, k ≠ l → ∀ v, P k (P l v) = 0) (T : ℕ)
    (hok : ∀ k, 3/4 ≤ ‖P k (searchRun U u k T)‖ ^ 2) :
    (1 - 2 * Real.sqrt ((1/4) * (1 - 1/4))) * (1 / Real.pi) * ((harmonic 3 : ℝ) - 1) ≤ T := by
  exact ordered_algorithm_query_lower_bound (by decide) U u hu P hi hs hsep (1/4)
    (by norm_num) (by norm_num) (by norm_num at *; exact hok)

example (k l i : Fin 3) (hki : k ≤ i) (hil : i < l) :
    (i.val - k.val) + (l.val - i.val - 1) + 1 ≤ 2 :=
  (threshold_displacement_cutoff k l i hki hil).2
