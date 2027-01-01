/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Quantify
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Winner

@[expose] public section

/-!
# Finite polynomial sign tests for feasibility and pairwise comparison
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open ExactAngle MvPolynomial
variable {R K ι : Type} [CommRing R] {p : ℕ}

/-- Feasibility is decided by polynomial equalities and weak
inequalities in the formal coordinates. -/
theorem allowed_decided (x : Coord p → R) :
    Decided (fun v : R →+* ℝ => Admissible (fun k => v (x k))) := by
  let z : Coord p → R := fun k => 2*x k-1
  have he (v : R →+* ℝ) (k : Coord p) : v (z k) = signed (fun i => v (x i)) k := by
    simp only [z,signed,map_sub,map_mul,map_ofNat,map_one]
  have hc (b : Bool) (i : Fin p) : Decided (fun v : R →+* ℝ =>
      signed (fun k => v (x k)) (b,false,i)^2 +
      signed (fun k => v (x k)) (b,true,i)^2 = 1) :=
    (Decided.equal (z (b,false,i)^2 + z (b,true,i)^2) 1).congr
      fun v => by rw [map_add,map_pow,map_pow,map_one,he,he]
  have hs (i : Fin p) : Decided (fun v : R →+* ℝ =>
      0 ≤ signed (fun k => v (x k)) (false,true,i)) :=
    (Decided.le 0 (z (false,true,i))).congr fun v => by rw [map_zero,he]
  exact (Decided.all (fun b => Decided.all (hc b))).and (Decided.all hs)

/-- Priority among tied objective values uses a finite nested
comparison of symbolic coordinates. -/
theorem priority_decided (is : List ι) (x y : ι → R) :
    Decided (fun v : R →+* ℝ => Priority is (fun i => v (x i)) (fun i => v (y i))) := by
  induction is with
  | nil => exact ⟨∅,fun _ _ _ => Iff.rfl⟩
  | cons i is ih =>
    exact (Decided.le (y i) (x i)).and ((Decided.equal (y i) (x i)).implies ih)

variable [Fintype K] (P : K → MvPolynomial (Coord p) ℚ)

/-- The weighted circuit objective evaluated symbolically in any
commutative ring with a rational coefficient map. -/
def symbol (q : ℚ →+* R) (w : K → R) (x : Coord p → R) : R :=
  ∑ k, w k * eval₂Hom q x (P k)

/-- Real specialization commutes with the complete objective,
including the as yet unspecified histogram weights. -/
theorem symbol_apply (q : ℚ →+* R) (w : K → R) (x : Coord p → R) (v : R →+* ℝ) :
    v (symbol P q w x) = total P (fun k => v (w k)) (fun i => v (x i)) := by
  unfold symbol total
  simp only [map_sum,map_mul,map_eval₂Hom,RingHom.ext_rat (v.comp q) (algebraMap ℚ ℝ)]
  rfl

/-- One competitor and the proposed answer can be compared by
a finite collection of polynomial signs. -/
theorem challenger_decided (q : ℚ →+* R) (w : K → R) (x y : Coord p → R) :
    Decided (fun v : R →+* ℝ =>
      let f := total P (fun k => v (w k))
      let a := fun i => v (x i)
      let b := fun i => v (y i)
      Admissible b → f b ≤ f a ∧
        (f b = f a → Priority (order (Coord p)) a b)) := by
  let d := symbol P q w
  have h := (allowed_decided y).implies ((Decided.le (d y) (d x)).and
    ((Decided.equal (d y) (d x)).implies (priority_decided (order (Coord p)) x y)))
  exact h.congr fun _ => by simp only [d,symbol_apply]

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
