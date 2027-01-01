/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Records

@[expose] public section

/-!
# Graph-independent templates for the exact phase codes
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open ExactAngle Polynomial
variable {K : Type} [Fintype K] {p : ℕ}
variable (P : K → MvPolynomial (Coord p) ℚ)

/-- The symbolic coefficient ring contains just one indeterminate
per histogram count. -/
abbrev Counts (K : Type) := MvPolynomial K ℚ

/-- A single set of templates works for all weight vectors. The
rational polynomials and finite Boolean tables are independent of
the graph, and the only open variable in each record is one output
coordinate. -/
theorem template_exists (i : Coord p) :
    ∃ r : Record (Counts K), ∀ (v : Counts K →+* ℝ) (z : ℝ),
      Accepts r v z ↔ z ∈ Set.Icc (0:ℝ) 1 ∧
        Answer P (fun k => v (MvPolynomial.X k)) i z := by
  let q : ℚ →+* (Counts K)[X] := C.comp MvPolynomial.C
  let w : K → (Counts K)[X] := fun k => C (MvPolynomial.X k)
  obtain ⟨r,hr⟩ := tabulate (answer_decided P q w i X)
  exact ⟨r,fun v z => by simpa only [w,coe_eval₂RingHom,eval₂_C,eval₂_X] using hr v z⟩

/-- Fix a template for each coordinate before specializing any weights. -/
def templates (i : Coord p) : Record (Counts K) :=
  Classical.choose (template_exists P i)

/-- Substitute the actual natural counts in every rational coefficient. -/
def countsMap (w : K → ℕ) : Counts K →+* ℚ :=
  MvPolynomial.eval (fun k => (w k : ℚ))

/-- The finite output data consist entirely of rational polynomials
and finite Boolean tables. The only graph input is the histogram. -/
def output (w : K → ℕ) (i : Coord p) : Record ℚ :=
  specialize (countsMap w) (templates P i)

/-- Semantic relation between such a finite record and a real number. -/
def Denotes (r : Record ℚ) (z : ℝ) : Prop :=
  Accepts r (algebraMap ℚ ℝ) z

/-- Each specialized output describes precisely the corresponding
coordinate of the unique selected maximizer. -/
theorem output_spec (w : K → ℕ) (i : Coord p) (z : ℝ) :
    Denotes (output P w i) z ↔ z ∈ Set.Icc (0:ℝ) 1 ∧
      Answer P (fun k => w k) i z := by
  have he (k : K) : ((algebraMap ℚ ℝ).comp (countsMap w)) (MvPolynomial.X k) =
      (w k : ℝ) := by
    simp [countsMap]
  rw [Denotes,output,accepts_map]
  simpa only [he,templates] using Classical.choose_spec (template_exists P i)
    ((algebraMap ℚ ℝ).comp (countsMap w)) z

/-- The code is unambiguous. Every output coordinate has exactly
one real interpretation. -/
theorem output_unique (w : K → ℕ) (i : Coord p) :
    ∃! z, Denotes (output P w i) z := by
  simp only [output_spec]
  exact answer_unique P _ i

/-- Every consistent reading of the coordinate records is globally
optimal for the same weight vector. -/
theorem output_wins (w : K → ℕ) {x : Coord p → ℝ}
    (hx : ∀ i, Denotes (output P w i) (x i)) :
    Wins P (fun k => w k) x :=
  assemble P fun i => ((output_spec P w i _).mp (hx i)).2

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
