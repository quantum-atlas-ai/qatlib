/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.History

@[expose] public section

/-!
# A dyadic enclosure for the determinant

Only additions, negations and outward-rounded multiplications on the
certified responses are needed. The test does not estimate an angle
by differentiating through a numerical optimizer.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Definitions Ternary

namespace Terminal

/-- Evaluate a mixed scalar on a pair of interval rows. -/
def form (T : Table) (u v : ℕ → Ball × Ball) (m : ℕ) :=
  Ball.total (fun i => -(T.gamma i) * ((u i).1*(v i).2 + (u i).2*(v i).1)) m

/-- Interval of the response at zero last mixer. -/
def start (T : Table) (p : ℕ) := form T (previous T p) (previous T p) (p+1)

/-- Interval of the mixed readout on the old and new rows. -/
def between (T : Table) (p : ℕ) := form T (previous T p) (T.value (p+1)) (p+1)

/-- Enclosure of the determinant at a test value. -/
def bound (T : Table) (p : ℕ) (m : Ball) :=
  let x := T.drive.c p * m - between T p
  (m - start T p) * (m - T.scalar (p+1)) - x*x

namespace Replayed

variable {p : ℕ} {T : Table} {β γ : Fin (p+1) → ℝ} (h : Replayed T β γ)
include h

private theorem mixed_holds {u v : ℕ → Ball × Ball} {x y : Fin (p+1) → ℂ}
    (hu : ∀ i : Fin (p+1), Table.Encloses (u i) (x i))
    (hv : ∀ i : Fin (p+1), Table.Encloses (v i) (y i)) :
    (form T u v (p+1)).Holds (mixed γ x y) := by
  apply Ball.holds_total
  intro i
  have hg : (T.gamma i).Holds (γ i) := by
    simpa only [Input.physical,dite_eq_left i.isLt] using (h.1 i i.isLt).2
  exact hg.neg.mul (((hu i).1.mul (hv i).2).add ((hu i).2.mul (hv i).1))

/-- The interval at the zero mixer encloses the physical score. -/
theorem start_holds : (start T p).Holds (score (Fin.init β) γ 0) := by
  rw [score,← read]
  exact h.mixed_holds h.zero h.zero

/-- The calculated determinant interval encloses the physical test. -/
theorem bound_holds {a : ℝ} {m : Ball} (hm : m.Holds a) :
    (bound T p m).Holds (test (Fin.init β) γ (β (Fin.last p)) a) := by
  have hb : (between T p).Holds (mixed γ (row (append (Fin.init β) 0) γ) (row β γ)) :=
    h.mixed_holds h.zero h.supplied
  have hx := (h.cosine.mul hm).sub hb
  have hs := Table.scalar_holds β γ h.1 h.2
  have eq : append (Fin.init β) (β (Fin.last p)) = β := Fin.snoc_init_self _
  simp only [test,score,eq,det,sq]
  exact ((hm.sub h.start_holds).mul (hm.sub hs)).sub (hx.mul hx)

end Replayed

end Terminal

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
