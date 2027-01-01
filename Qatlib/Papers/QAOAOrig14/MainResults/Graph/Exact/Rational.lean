/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Threshold

@[expose] public section

/-!
# Exact threshold queries using only rational polynomial operations
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open ExactAngle Polynomial

/-- A three-way comparison of rational numbers. -/
def rationalDirection (z : ℚ) : Ordering :=
  if z < 0 then .lt else if 0 < z then .gt else .eq

/-- A rational comparison gives the corresponding real sign. -/
theorem rationalDirection_eq (z : ℚ) :
    rationalDirection z = direction ((algebraMap ℚ ℝ) z) := by
  simp [rationalDirection,direction]

/-- Read one Boolean flag by rational polynomial evaluation alone. -/
def compareAt (r : Record ℚ) (z : ℚ) : Bool :=
  r.2.2 fun i => rationalDirection ((r.2.1 i).eval z)

/-- The finite rational computation agrees with the real sign
semantics, even at a zero of several tests. -/
theorem compareAt_eq (r : Record ℚ) {z : ℚ} (hz : z ∈ Set.Icc (0:ℚ) 1) :
    compareAt r z = true ↔ Denotes r (z:ℝ) := by
  have h : (z:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by exact_mod_cast hz.1,by exact_mod_cast hz.2⟩
  have he (p : ℚ[X]) :
      rationalDirection (p.eval z) = direction (eval₂RingHom (algebraMap ℚ ℝ) z p) := by
    rw [rationalDirection_eq]
    congr 1
    exact Polynomial.hom_eval₂ p (RingHom.id _) (algebraMap ℚ ℝ) z
  simp only [Denotes,Accepts,h,true_and,compareAt,he]

variable {K : Type} [Fintype K] {p : ℕ}
variable (P : K → MvPolynomial (Coord p) ℚ)

/-- Every rational cut is answered correctly from the fixed table
without evaluating any unknown algebraic number. -/
theorem rational_test {w : K → ℕ} {x : Coord p → ℝ} (hx : Wins P (fun k => w k) x)
    (i : Coord p) {z : ℚ} (hz : z ∈ Set.Icc (0:ℚ) 1) :
    compareAt (specialize (countsMap w) (threshold P i)) z = true ↔ x i ≤ (z:ℝ) :=
  (compareAt_eq _ hz).trans (threshold_correct P hx i
    ⟨by exact_mod_cast hz.1,by exact_mod_cast hz.2⟩)

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
