/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Resource
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Algebraic

@[expose] public section

/-!
# A fixed finite integer computation returning the preferred global optimizer
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

variable {K : Type} [Fintype K] {p : ℕ}
variable (P : K → MvPolynomial (Coord p) ℚ)

/-- Fix the complete integer machine at the same time as the
finite family of rational objective polynomials. -/
def machine : Machine (templates P) := Classical.choose (compile_exists (templates P))

/-- The same integer machine works for every input histogram. -/
theorem machine_correct : Compiles (templates P) (machine P) :=
  Classical.choose_spec (compile_exists (templates P))

/-- Read the actual integer output with the fixed polynomial
layout and fixed sign tables. -/
def solve (w : K → ℕ) : Coord p → Record ℚ :=
  interpret (templates P) (produce (machine P) w).1

/-- Actual integer outputs agree with exact rational specialization. -/
theorem solve_eq (w : K → ℕ) : solve P w = output P w :=
  funext fun i => compiled_output (machine_correct P) w i

/-- A simultaneous interpretation of all finite coordinate records. -/
def Reads (data : Coord p → Record ℚ) (x : Coord p → ℝ) : Prop :=
  ∀ i, Denotes (data i) (x i)

/-- Exactly one phase vector is encoded, including for empty
registers and for objectives with a continuum of maximizers. -/
theorem solve_unique (w : K → ℕ) : ∃! x, Reads (solve P w) x := by
  rw [solve_eq]
  have h (i : Coord p) := (output_unique P w i).exists
  choose x hx using h
  exact ⟨x,hx,fun y hy => funext fun i => (output_unique P w i).unique (hy i) (hx i)⟩

/-- The unique vector uses algebraic coordinates and maximizes
the weighted objective on the original angular domain. -/
theorem solve_correct (w : K → ℕ) {x : Coord p → ℝ} (hx : Reads (solve P w) x) :
    (∀ i, IsAlgebraic ℚ (x i)) ∧ Wins P (fun k => w k) x := by
  rw [solve_eq] at hx
  exact ⟨fun i => output_algebraic P w i (hx i),output_wins P w hx⟩

/-- Size and arithmetic guarantees apply to exactly the same program
that emits the unique solution. Every intermediate integer and every
denominator is covered. -/
theorem solve_cost {w : K → ℕ} {L : ℕ} (hw : ∀ k, w k < 2^L) :
    let m := machine P
    let result := produce m w
    result.2 = instructions m ∧
    (∀ s, 0 < (result.1 s).2 ∧ (result.1 s).2 < 2^(widthFactor m * (L+1)) ∧
      Arithmetic.peak w (m s).1 < 2^(widthFactor m * (L+1))) ∧
    (∃! x, Reads (interpret (templates P) result.1) x) := by
  have h := data_bound (machine_correct P) hw
  exact ⟨h.1,fun s => ⟨(h.2 s).1,(h.2 s).2.1,(produced_width _ hw s).1⟩,solve_unique P w⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
