/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Solve
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# Classical preprocessing for the full physical mean in Section II
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization Accounting
open scoped Classical

variable {p D : ℕ}
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [G.LocallyFinite] [Fintype G.edgeSet] (hd : ∀ j, G.degree j ≤ D+1)

/-- Any multiplicity is bounded by the number of input edges. -/
theorem count_le (k : Kind (2 * widthSum D p)) :
    occurrences hd p k ≤ G.edgeFinset.card := by
  unfold occurrences
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_coe _)

/-- A valid magnitude-bit bound for the histogram of any classified
graph with this many input edges. -/
theorem count_bits (m : ℕ) : m < 2^(m.log2+1) := by
  rcases m.eq_zero_or_pos with rfl|h
  · decide
  exact (Nat.log2_lt h.ne').mp (Nat.lt_succ_self _)

section
variable [Fintype (Kind (2 * widthSum D p))]

/-- Run the existing one-pass histogram and feed the counts to
the fixed integer program. The interpreted data refer to this
run, with no precision or real-angle oracle in the input. -/
def graphAnswer (hd : ∀ j, G.degree j ≤ D+1) (p : ℕ)
    [Fintype (Kind (2 * widthSum D p))] : Coord p → Record ℚ :=
  solve (catalogue p (2 * widthSum D p)) (count hd p).1.2

/-- The finite records emitted for the actual instance have a
single simultaneous interpretation. -/
theorem graph_unique : ∃! x, Reads (graphAnswer hd p) x := solve_unique _ _

/-- Every interpretation of the emitted records decodes to admissible
angles with exactly the globally maximal measured mean of the
original QAOA circuit, over the entire box of Eq. (8). -/
theorem graph_exact {x : Coord p → ℝ} (hx : Reads (graphAnswer hd p) x) :
    (∀ i, IsAlgebraic ℚ (x i)) ∧ decode x ∈ box p ∧
      (instanceOf G).mean (decode x).1 (decode x).2 = maximum (instanceOf G) p := by
  rw [graphAnswer,count_spec] at hx
  obtain ⟨ha,hs⟩ := solve_correct _ _ hx
  exact ⟨ha,winner_value hd hs⟩

/-- Fixed-depth graph algorithm after classification. The same
histogram updates and integer computation return the exact angle
codes. The fixed machine and all of its factors depend only on
depth and degree. Magnitude bits grow at most logarithmically in m. -/
theorem graph_work :
    let P := catalogue p (2 * widthSum D p)
    let m := machine P
    let hist := count hd p
    let result := produce m hist.1.2
    let L := G.edgeFinset.card.log2 + 1
    hist.2 + result.2 = G.edgeFinset.card + instructions m ∧
    (∀ s, 0 < (result.1 s).2 ∧ (result.1 s).2 < 2^(widthFactor m * (L+1)) ∧
      Arithmetic.peak hist.1.2 (m s).1 < 2^(widthFactor m * (L+1))) ∧
    (∃! x, Reads (interpret (templates P) result.1) x) := by
  have h := solve_cost (catalogue p (2 * widthSum D p))
    (w := occurrences hd p) (L := G.edgeFinset.card.log2 + 1)
    (fun k => (count_le hd k).trans_lt (count_bits _))
  rw [count_spec]
  exact ⟨congrArg (G.edgeFinset.card + ·) h.1,h.2⟩

end

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
