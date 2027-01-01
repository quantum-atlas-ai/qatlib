/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Euler
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Position

@[expose] public section

/-!
# Reading only the occupied entries of each short word
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Mass

open Polynomial
open Matrix
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {A I J : Type} {D r h k l m q : ℕ}

theorem sparse_product [DecidableEq I] {z : I} (f : I → ℝ) (hz : f z = 1)
    (a : Small z r h) :
    (∏ i, f (a.val i)) = ∏ i ∈ support a, f (a.val i) := by
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun i hi hn => ?_
  have he : a.val i = z := by
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨hi,hne⟩)
  rw [he,hz]

variable (L : Lists D m q) {t : ℝ}

/-- The forced product needs at most h jump factors. -/
def activeMass (t : ℝ) (j : Small (none : Option (Fin m)) r h) :=
  (∏ i ∈ support j, jump L t (j.val i)) *
    freeMass (background L t) (r-(support j).card) (h-(support j).card)

theorem active_mass (ht : 0 ≤ t) (j : Small (none : Option (Fin m)) r h) :
    (compressed (L.rows t) (bypass m q) r h).mass j = activeMass L t j := by
  rw [row_mass L ht j,rowMass,sparse_product (jump L t) rfl j,count_support]
  rfl

/-- Joint weight as a product over at most h occupied positions. -/
def jointMass (t : ℝ) (a : Small (bypass m q) r h) :=
  ∏ i ∈ support a, ‖(L.rows t).coeff (a.val i).1 (a.val i).2‖

theorem joint_mass (t : ℝ) (j : Small (none : Option (Fin m)) r h)
    (a : Small (bypass m q) r h) :
    ‖(compressed (L.rows t) (bypass m q) r h).coeff j a‖ =
      if labels a.val = j.val then jointMass L t a else 0 := by
  change ‖component (L.rows t) j.val a.val‖ = _
  rw [component,apply_ite norm,norm_zero,Truncation.scalar,norm_prod]
  rw [sparse_product (fun x => ‖(L.rows t).coeff x.1 x.2‖) _ a]
  · rfl
  · rw [identity_branch,norm_one]

end Qatlib.Papers.LindbladSim16.MainResults.Mass
