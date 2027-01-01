/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Tests

@[expose] public section

/-!
# Projecting one coordinate of the global optimum
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open ExactAngle MvPolynomial
variable {R K : Type} [CommRing R] [Fintype K] {p : ℕ}
variable (P : K → MvPolynomial (Coord p) ℚ)

/-- Project the entire competitor cube. The resulting signs
recognize the uniquely preferred global maximum. -/
theorem winner_decided (q : ℚ →+* R) (w : K → R) (x : Coord p → R) :
    Decided (fun v : R →+* ℝ =>
      Wins P (fun k => v (w k)) (fun i => v (x i))) := by
  unfold Wins
  refine (allowed_decided x).and (forall_cube ?_)
  intro S _ a y
  exact challenger_decided P (a.comp q) (a ∘ w) (a ∘ x) y

/-- A univariate coordinate question on the preferred answer.
Each coordinate is projected from the very same tie rule. -/
def Answer (w : K → ℝ) (i : Coord p) (r : ℝ) : Prop :=
  ∃ x, Cube x ∧ Wins P w x ∧ x i = r

/-- Keep one candidate coordinate and eliminate all phase variables.
The comparison family is independent of the input graph. -/
theorem answer_decided (q : ℚ →+* R) (w : K → R) (i : Coord p) (z : R) :
    Decided (fun v : R →+* ℝ => Answer P (fun k => v (w k)) i (v z)) := by
  unfold Answer
  apply exists_cube
  intro S _ a x
  exact (winner_decided P (a.comp q) (a ∘ w) x).and (Decided.equal (x i) (a z))

/-- For fixed weights there is exactly one answer to every
coordinate query, and it belongs to the closed unit interval. -/
theorem answer_unique (w : K → ℝ) (i : Coord p) :
    ∃! r, r ∈ Set.Icc (0:ℝ) 1 ∧ Answer P w i r := by
  obtain ⟨x,hx,he⟩ := winner_unique P w
  have h := cube_of_allowed hx.1
  refine ⟨x i,⟨h i,x,h,hx,rfl⟩,?_⟩
  rintro _ ⟨_,y,_,hy,rfl⟩
  exact congrFun (he y hy) i

/-- Answers obtained one coordinate at a time assemble into a
single valid maximizer even when the original objective has ties. -/
theorem assemble {w : K → ℝ} {x : Coord p → ℝ}
    (hx : ∀ i, Answer P w i (x i)) : Wins P w x := by
  obtain ⟨y,hy,he⟩ := winner_unique P w
  have eq : x = y := by
    funext i
    obtain ⟨z,_,hz,h⟩ := hx i
    exact h.symm.trans (congrFun (he z hz) i)
  exact eq.symm ▸ hy

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
