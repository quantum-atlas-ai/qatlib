/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Template

@[expose] public section

/-!
# A finite comparison table for each uniquely chosen coordinate
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open ExactAngle Polynomial
variable {R K : Type} [CommRing R] [Fintype K] {p : ℕ}
variable (P : K → MvPolynomial (Coord p) ℚ)

/-- Ask if the same preferred optimum has a coordinate below a
given threshold. The projection is carried out once for a free
threshold as well as free graph counts. -/
theorem threshold_decided (q : ℚ →+* R) (w : K → R) (i : Coord p) (z : R) :
    Decided (fun v : R →+* ℝ => ∃ x, Cube x ∧
      Wins P (fun k => v (w k)) x ∧ x i ≤ v z) := by
  apply exists_cube
  intro S _ a x
  exact (winner_decided P (a.comp q) (a ∘ w) x).and (Decided.le (x i) (a z))

/-- A uniformly valid finite sign record for threshold comparisons. -/
theorem threshold_exists (i : Coord p) :
    ∃ r : Record (Counts K), ∀ (v : Counts K →+* ℝ) (z : ℝ),
      Accepts r v z ↔ z ∈ Set.Icc (0:ℝ) 1 ∧
        ∃ x, Cube x ∧ Wins P (fun k => v (MvPolynomial.X k)) x ∧ x i ≤ z := by
  let q : ℚ →+* (Counts K)[X] := C.comp MvPolynomial.C
  let w : K → (Counts K)[X] := fun k => C (MvPolynomial.X k)
  obtain ⟨r,hr⟩ := tabulate (threshold_decided P q w i X)
  exact ⟨r,fun v z => by simpa only [w,coe_eval₂RingHom,eval₂_C,eval₂_X] using hr v z⟩

/-- The additional finite table is fixed before the graph and
before any numerical precision is requested. -/
def threshold (i : Coord p) : Record (Counts K) := Classical.choose (threshold_exists P i)

/-- A specialized record accepts exactly the thresholds above the
coordinate encoded by the unique exact answer. -/
theorem threshold_correct {w : K → ℕ} {x : Coord p → ℝ}
    (hx : Wins P (fun k => w k) x) (i : Coord p) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Denotes (specialize (countsMap w) (threshold P i)) z ↔ x i ≤ z := by
  have he (k : K) : ((algebraMap ℚ ℝ).comp (countsMap w)) (MvPolynomial.X k) =
      (w k : ℝ) := by
    simp [countsMap]
  have ht := Classical.choose_spec (threshold_exists P i)
    ((algebraMap ℚ ℝ).comp (countsMap w)) z
  simp only [he,hz,true_and] at ht
  rw [Denotes,accepts_map,threshold,ht]
  constructor
  · rintro ⟨y,_,hy,h⟩
    exact (winner_unique P _).unique hy hx ▸ h
  exact fun h => ⟨x,cube_of_allowed hx.1,hx,h⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
