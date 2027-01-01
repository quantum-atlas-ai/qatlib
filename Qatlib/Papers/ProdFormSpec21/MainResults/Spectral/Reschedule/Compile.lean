/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Parallel signed step from an arbitrary local ordering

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

/-- The list of terms is preserved in the underlying Hamiltonian. For an arbitrary
prescribed ordered product, its entire signed quadratic coefficient is preserved too.
The output steps have bounded width, row count, gate count and per-site weight. -/
theorem compile_order (hn : 0 < N) (h : Supported op sites gs.flatten)
    (ha : ∀ a ∈ gs.flatten, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j gs.flatten ≤ d) :
    ∃ (hs : List (List τ)) (bs : List (List (τ × τ))),
      hs.flatten.Perm gs.flatten ∧ bs.flatten.Perm (edges sites gs) ∧
      DisjointGroups (area sites) (slotCount N) (program hs bs) ∧
      ((program hs bs).length:ℝ) ≤ rowFactor k d * Real.sqrt N ∧
      (program hs bs).flatten.length ≤ (2*d + 4*(k*d*d))*N ∧
      (∀ j, strength (pulse op) (area sites) j (program hs bs).flatten ≤
        overhead k d * strength op sites j gs.flatten) ∧
      (labelledLayers (pulse op) (program hs bs)).sum = (labelledLayers op gs).sum ∧
      leading (labelledLayers (pulse op) (program hs bs)) =
        leading (labelledLayers op gs) := by
  obtain ⟨hs, ht, hp, _, hl⟩ := assignment_counts hn ha hd
  obtain ⟨bs, hb, hq, hc⟩ := pair_rounds hn ha hd
  exact ⟨hs, bs, hp, hq, program_rows ht hb, row_count hl hc, serial_count ha hd hp hq,
    program_weight op (fun a hx => (ha a hx).2) hd hp hq, preserve h hp hq hb⟩

/-- The rescheduled linear-size constant is independent of the number of sites. -/
def factor (k d : ℕ) (J : ℝ) :=
  max (overhead k d * J) ((overhead k d * J)^2)

/-- The multiplier that enters the step-size choice is positive. -/
theorem factor_pos (k d : ℕ) (hj : 0 < J) : 0 < factor k d J := by
  refine lt_max_of_lt_left ?_
  unfold overhead
  positivity

/-- The commutator budget and the sum of the row norms remain linear in size. -/
theorem program_size (hj : 0 < J) (h : Supported op sites gs.flatten)
    (hk : ∀ a ∈ gs.flatten, (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j gs.flatten ≤ d)
    (ht : hs.flatten.Perm gs.flatten) (hp : bs.flatten.Perm (edges sites gs))
    (hJ : ∑ j, (strength op sites j gs.flatten)^2 ≤ J^2*N) :
    LinearSize (labelledLayers (pulse op) (program hs bs)) N (factor k d J) :=
  strength_size (by unfold overhead; positivity)
    (program_supported h ht hp) (program_rms hk hd ht hp hJ)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
