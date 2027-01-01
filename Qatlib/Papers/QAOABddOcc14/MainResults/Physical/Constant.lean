/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Physical.Projector
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The constant-string test following (58)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Physical

variable {n : ℕ}

variable (A : E3Instance n)

/-- The two possible right-hand sides in the parity encoding (5). -/
def side (b : Bool) := Finset.univ.filter (fun p : Triple n => A.d p = bitSign (fun _ => b) p.first)

/-- The all-zero or all-one assignment satisfies exactly those equations
having the corresponding right-hand side. -/
theorem constant_count (b : Bool) :
    A.satisfiedCount (fun _ => b) = (side A b).card := by
  unfold E3Instance.satisfiedCount side
  congr 1
  ext p
  cases b <;> rcases A.dval p with he|he|he <;>
    simp [E3Instance.ClauseSat,E3Instance.clauseSign,bitSign,he]

/-- The two easy solutions have complementary counts, even for an empty
instance and regardless of its degree bound. -/
theorem complementary :
    A.satisfiedCount (fun _ => false) + A.satisfiedCount (fun _ => true) =
      A.numEquations := by
  rw [constant_count,constant_count]
  have hd : Disjoint (side A false) (side A true) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp [side,bitSign] at hp hq
    omega
  rw [← Finset.card_union_of_disjoint hd,E3Instance.numEquations]
  congr 1
  ext p
  rcases A.dval p with he|he|he <;> simp [side,bitSign,he]

/-- If neither constant string achieves a proposed fraction, both parity
classes have counts strictly inside the resulting symmetric interval. -/
theorem balanced {u : ℝ}
    (h : ∀ b : Bool, (A.satisfiedCount (fun _ => b) : ℝ) < u * A.numEquations)
    (b : Bool) : (1-u)*A.numEquations < (side A b).card ∧
      ((side A b).card:ℝ) < u * A.numEquations := by
  rw [← constant_count]
  have hs := congrArg (fun m : ℕ => (m:ℝ)) (complementary A)
  rw [Nat.cast_add] at hs
  cases b <;> constructor <;> linarith only [hs,h false,h true]

end Qatlib.Papers.QAOABddOcc14.MainResults.Physical
