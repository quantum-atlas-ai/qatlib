/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Bisect
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Solve

@[expose] public section

/-!
# Optional numerical readout of the exact global optimizer
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

variable {K : Type} [Fintype K] {p : ℕ}
variable (P : K → MvPolynomial (Coord p) ℚ)

/-- The companion finite integer program for comparing coordinates
of the exact answer to arbitrary rational cuts. -/
def reader : Machine (threshold P) :=
  Classical.choose (compile_exists (threshold P))

/-- The companion uses the very same integer instruction model. -/
theorem reader_correct : Compiles (threshold P) (reader P) :=
  Classical.choose_spec (compile_exists (threshold P))

/-- Integer data produced once, followed by k rational midpoint
comparisons, enclose the selected exact coordinate. No comparison
takes the unknown optimizer as an input. -/
theorem rational_access (w : K → ℕ) {x : Coord p → ℝ} (hx : Reads (solve P w) x)
    (i : Coord p) (k : ℕ) :
    let data := interpret (threshold P) (produce (reader P) w).1
    let a := bisect (data i) k
    0 ≤ a.1 ∧ a.2 ≤ 1 ∧ (a.1:ℝ) ≤ x i ∧ x i ≤ (a.2:ℝ) ∧
      a.2-a.1 = (1/2:ℚ)^k := by
  have hs := (solve_correct P w hx).2
  refine bisect_correct (cube_of_allowed hs.1 i) ?_ k
  intro z hz
  rw [compiled_output (reader_correct P)]
  exact rational_test P hs i hz

/-- The additional comparison data also have a graph-independent
instruction count and the same linear dependence on input width. -/
theorem reader_cost {w : K → ℕ} {L : ℕ} (hw : ∀ k, w k < 2^L) :
    let m := reader P
    let result := produce m w
    result.2 = instructions m ∧
    ∀ s, 0 < (result.1 s).2 ∧ (result.1 s).2 < 2^(widthFactor m * (L+1)) ∧
      Arithmetic.peak w (m s).1 < 2^(widthFactor m * (L+1)) := by
  have h := data_bound (reader_correct P) hw
  exact ⟨h.1,fun s => ⟨(h.2 s).1,(h.2 s).2.1,(produced_width _ hw s).1⟩⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
