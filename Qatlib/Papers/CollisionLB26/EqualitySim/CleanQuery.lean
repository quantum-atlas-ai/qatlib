/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.EqualityOracle
public import Mathlib.Algebra.Group.Defs

@[expose] public section

/-!
# Clean simulation of a pairwise equality query

The four-call implementation in [MagniezZur2026], Section 5.2, loads both labels
by addition, compares them reversibly, and applies the two inverse translations.
On the subspace with both label registers clean, this implements the coherent
equality oracle of Eq. (45). The word counts additions and inverse additions
as standard oracle calls. It does not assign a gate cost to the comparison.

[Fixed preprint](https://arxiv.org/abs/2609.10808v1)
-/

set_option autoImplicit false

namespace Qatlib.Papers.CollisionLB26.EqualitySim

open Qatlib.Concepts.QueryComplexity.EqualityOracle (Basis basisMap)

variable {A X L : Type*} [AddGroup L] [DecidableEq L]

/-- The equality-oracle registers with two additional label registers. -/
abbrev Workspace (A X L : Type*) := Basis A X × (L × L)

/-- The five instructions of the load–compare–uncompute word. -/
inductive Step
  | loadFirst | loadSecond | compare | eraseSecond | eraseFirst

/-- Compute both labels, toggle the answer when they agree, and erase both labels. -/
def cleanWord : List Step :=
  [.loadFirst, .loadSecond, .compare, .eraseSecond, .eraseFirst]

/-- Count the forward and inverse ordinary queries in a word. -/
def queryCount (word : List Step) : ℕ :=
  (word.filter fun step => match step with
    | .compare => false
    | _ => true).length

/-- Translate the first auxiliary label register by the value at the first position. -/
def loadFirst (f : X → L) : Equiv.Perm (Workspace A X L) where
  toFun w := (w.1, w.2.1 + f w.1.2.1, w.2.2)
  invFun w := (w.1, w.2.1 - f w.1.2.1, w.2.2)
  left_inv w := by simp
  right_inv w := by simp

/-- Translate the second auxiliary label register by the value at the second position. -/
def loadSecond (f : X → L) : Equiv.Perm (Workspace A X L) where
  toFun w := (w.1, w.2.1, w.2.2 + f w.1.2.2.1)
  invFun w := (w.1, w.2.1, w.2.2 - f w.1.2.2.1)
  left_inv w := by simp
  right_inv w := by simp

/-- Reversibly toggle the answer bit by equality of the two stored labels. -/
def compareStored : Equiv.Perm (Workspace A X L) :=
  Function.Involutive.toPerm
    (fun w => ((w.1.1, w.1.2.1, w.1.2.2.1,
      if w.2.1 = w.2.2 then !w.1.2.2.2 else w.1.2.2.2), w.2))
    (fun w => by by_cases h : w.2.1 = w.2.2 <;> simp [h])

/-- Interpret each instruction as a reversible computational-basis permutation. -/
def stepPerm (f : X → L) : Step → Equiv.Perm (Workspace A X L)
  | .loadFirst => loadFirst f
  | .loadSecond => loadSecond f
  | .compare => compareStored
  | .eraseSecond => (loadSecond f).symm
  | .eraseFirst => (loadFirst f).symm

/-- Compose the interpreted instructions in execution order. -/
def runWord (f : X → L) : List Step → Equiv.Perm (Workspace A X L)
  | [] => Equiv.refl _
  | step :: rest => (stepPerm f step).trans (runWord f rest)

/-- The 5-step circuit charges exactly four ordinary oracle calls. -/
theorem clean_word_query_count : queryCount cleanWord = 4 := rfl

/-- On clean scratch registers, the word implements Eq. (45) and restores both scratch values. -/
theorem run_clean_word (f : X → L) (v : Basis A X) :
    runWord f cleanWord (v, 0, 0) = (basisMap f v, 0, 0) := by
  rcases v with ⟨a, x, y, b⟩
  by_cases h : f x = f y <;>
    simp [cleanWord, runWord, stepPerm, loadFirst, loadSecond, compareStored,
      Function.Involutive.toPerm, basisMap, h]

variable [Fintype A] [Fintype X] [Fintype L] [DecidableEq A] [DecidableEq X]

/-- The reversible word acts coherently by permuting an orthonormal basis. -/
noncomputable def simulate (f : X → L) :
    EuclideanSpace ℂ (Workspace A X L) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Workspace A X L) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (runWord f cleanWord)

/-- The coherent simulation maps each scratch-clean basis vector to the equality-query output. -/
theorem simulate_single (f : X → L) (v : Basis A X) (c : ℂ) :
    simulate f (EuclideanSpace.single (v, (0 : L), 0) c) =
      EuclideanSpace.single (basisMap f v, 0, 0) c := by
  rw [simulate, EuclideanSpace.piLpCongrLeft_single, run_clean_word]

end Qatlib.Papers.CollisionLB26.EqualitySim
