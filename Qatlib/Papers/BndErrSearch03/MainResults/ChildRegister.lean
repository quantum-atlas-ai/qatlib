/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.TreeCircuit
public import Qatlib.Papers.BndErrSearch03.MainResults.VerifierAccuracy

@[expose] public section

/-!
# Independent workspace types for sibling subtrees

The recursive definition in [HoyerMoscaDeWolf2003, p. 8] fixes
the number of variables per subtree. It need not prescribe common
workspace dimensions. A dependent product embeds every evaluator,
and a fresh bit gives all of them the same output interface.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath

variable {L I : Type}

/-- Relabeling the computational record does not change the Born law of
a correspondingly relabeled event. -/
theorem rename_measure {R S : Type} [Fintype R] [Fintype S] (e : R ≃ S)
    (U : Gate S) (seed : R) (b : S → Bool) :
    mass (fun r => reindex e.symm e.symm U r seed) (fun r => b (e r)) =
    mass (fun s => U s (e seed)) b :=
  Fintype.sum_equiv e _ _ fun _ => rfl

namespace Evaluator

variable [Fintype I] [DecidableEq I] (P : I → Evaluator L)

/-- One full register per child. The register types may all differ. -/
abbrev Bank := (i : I) → (P i).Record

/-- The tensor-product blank for a family of child algorithms. -/
def start : Bank P := fun i => (P i).seed

/-- The complement of the active register. -/
abbrev Rest (i : I) := (j : {j // j ≠ i}) → (P j).Record

/-- Run just child i, leaving all other records unchanged. -/
def active (i : I) (x : L → Bool) : Gate (Bank P) :=
  let e : Bank P ≃ (P i).Record × Rest P i := Equiv.piSplitAt i (fun j => (P j).Record)
  reindex e.symm e.symm (TensorGate ((P i).run x) (1 : Gate (Rest P i)))

/-- The cost on the whole bank is exactly the cost of the active algorithm. -/
theorem active_routes (i : I) : Routes (P i).cost (active P i) :=
  ((P i).routes.onLeft (Rest P i)).rename (Equiv.piSplitAt i (fun j => (P j).Record)).symm

/-- The output of the chosen child is read from its own workspace. -/
def childBit (i : I) (r : Bank P) : Bool := (P i).read (r i)

/-- Measuring the active child through the bank gives exactly its own law. -/
theorem active_measure (i : I) (x : L → Bool) (b : Bool → Bool) :
    mass (fun r => active P i x r (start P)) (fun r => b (childBit P i r)) =
    (P i).prob x b := by
  let e := Equiv.piSplitAt i (fun j => (P j).Record)
  let U := TensorGate ((P i).run x) (1 : Gate (Rest P i))
  have he := rename_measure e U (start P) (fun z => b ((P i).read z.1))
  exact he.trans (spectator_measure ((P i).run x) (P i).seed (e (start P)).2
    (fun r => b ((P i).read r)))

/-- A parent OR searches for children returning true. A parent AND searches
for children returning false. The polarity is a fixed circuit parameter. -/
def childGate (p : Bool) (i : I) (x : L → Bool) : Gate (Bank P × Bool) :=
  writeGate (fun r => childBit P i r == p) (active P i x)

/-- Copying the answer to a standard bit has no input cost. -/
theorem child_routes (p : Bool) (i : I) :
    Routes (P i).cost (childGate P p i) :=
  (active_routes P i).write _

/-- A coherent family of bounded-error verifiers sharing a common blank
and a common answer bit. -/
def verifier (p : Bool) : Verifier (L → Bool) I (Bank P × Bool) where
  gate x i := childGate P p i x
  unitary x i := (child_routes P p i).unitary x
  blank := (start P, false)
  answer := Prod.snd

/-- The verifier for a chosen child has its actual output distribution,
with just a fixed change of polarity. -/
theorem child_measure (p : Bool) (i : I) (x : L → Bool) (b : Bool → Bool) :
    mass ((verifier P p).column x i) (fun w => b ((verifier P p).answer w)) =
      (P i).prob x (fun a => b (a == p)) :=
  (write_measure (active P i x) (start P) (fun r => childBit P i r == p) b).trans
    (active_measure P i x fun a => b (a == p))

/-- Mark the children that return the desired truth value. -/
def marks (p : Bool) (f : I → (L → Bool) → Bool) (x : L → Bool) (i : I) : Bool :=
  f i x == p

/-- The shared coherent verifier inherits each child's error guarantee. -/
theorem reliable (p : Bool) (f : I → (L → Bool) → Bool)
    (h : ∀ i, (P i).computes (f i)) (x : L → Bool) :
    (verifier P p).Reliable x (marks p f x) := by
  intro i
  rw [child_measure P p i x (fun b => decide (b ≠ marks p f x i))]
  have he : (fun a => decide ((a == p) ≠ marks p f x i)) =
      (fun a => decide (a ≠ f i x)) := by
    funext a
    unfold marks
    cases a <;> cases p <;> cases f i x <;> rfl
  rw [he]
  exact h i x

end Evaluator

end Qatlib.Papers.BndErrSearch03.MainResults.Search
