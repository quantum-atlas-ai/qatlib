/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A replacement step with exactly the original generator and ordered signed sum

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

variable {D N k d w m n L : ℕ} {τ υ : Type*}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {xs ys zs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs hs : List (List τ)}
variable {ps : List (τ × τ)} {bs : List (List (τ × τ))}
variable {t ε gap δ J C : ℝ}

/-- Concatenating all the four-row blocks adds their signed coefficients. -/
theorem correction_spec (h : Supported op sites us)
    (hs : ∀ z ∈ bs.flatten, z.1 ∈ us ∧ z.2 ∈ us)
    (hd : DisjointGroups (footprint sites) w bs) :
    (labelledLayers (pulse op) (bs.flatMap block)).sum = 0 ∧
      leading (labelledLayers (pulse op) (bs.flatMap block)) =
        (bs.flatten.map (value op)).sum := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons ps bs ih =>
    rw [List.flatten_cons] at hs
    obtain ⟨ha, hb⟩ := block_spec h (fun p hp => hs p (List.mem_append.mpr (.inl hp)))
      (hd ps List.mem_cons_self).2
    obtain ⟨hc, he⟩ := ih (fun p hp => hs p (List.mem_append.mpr (.inr hp)))
      (fun l hl => hd l (List.mem_cons_of_mem _ hl))
    rw [List.flatMap_cons, layer_append, List.sum_append, zero_sum_blocks ha, ha, hb,
      hc, he, List.flatten_cons, List.map_append, List.sum_append]
    simp

/-- An arbitrary initial order survives in the full quadratic coefficient.
The two chosen schedules may be any valid permutations of their inputs. -/
theorem preserve (h : Supported op sites gs.flatten)
    (ht : hs.flatten.Perm gs.flatten) (hp : bs.flatten.Perm (edges sites gs))
    (hd : DisjointGroups (footprint sites) w bs) :
    (labelledLayers (pulse op) (program hs bs)).sum = (labelledLayers op gs).sum ∧
    leading (labelledLayers (pulse op) (program hs bs)) = leading (labelledLayers op gs) := by
  obtain ⟨ha, hb⟩ := correction_spec h (fun z hz => endpoints (hp.mem_iff.mp hz)) hd
  rw [program, layer_append, List.sum_append, leading_append, ha, hb,
    mirror_sum, mirror_leading, (ht.map op).sum_eq, (hp.map (value op)).sum_eq,
    ordered_sum h, labelled_sum]
  simp [pfComm]

/-- Leading cancellation transfers in both directions, for arbitrary input vectors. -/
theorem cancellation_iff (h : Supported op sites gs.flatten)
    (ht : hs.flatten.Perm gs.flatten) (hp : bs.flatten.Perm (edges sites gs))
    (hd : DisjointGroups (footprint sites) w bs) (v : EuclideanSpace ℂ (Fin D)) :
    Cancels (labelledLayers (pulse op) (program hs bs)) v ↔
      Cancels (labelledLayers op gs) v := by
  unfold Cancels
  rw [(preserve h ht hp hd).2]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
