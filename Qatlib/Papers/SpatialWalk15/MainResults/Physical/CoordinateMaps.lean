/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.LetterSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Commuting coordinate sums and the constant mode

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Hamming

variable {q r k : ℕ} {a b c d ε γ t : ℝ}


/-- Linear operator associated with a list of q vertices at each word. -/
def line (e : Word q → Fin q → Word q) : Module.End ℂ (Word q → ℂ) where
  toFun := fun f i => ∑ j, f (e i j)
  map_add' := by intro f g; funext i; simp [Finset.sum_add_distrib]
  map_smul' := by intro a f; funext i; simp [Finset.mul_sum]

/-- Linear sum over the first letter. -/
def A (q : ℕ) := line (q := q) (fun i r => (r,i.2))

/-- Linear sum over the second letter. -/
def B (q : ℕ) := line (q := q) (fun i r => (i.1,r,i.2.2))

/-- Linear sum over the third letter. -/
def C (q : ℕ) := line (q := q) (fun i r => (i.1,i.2.1,r))

/-- Three line sums give adjacency plus three times the identity. -/
def lines (f : Word q → ℂ) := A q f+B q f+C q f

/-- Sum over each of the three coordinate planes. -/
def planes (f : Word q → ℂ) := A q (B q f)+A q (C q f)+B q (C q f)

/-- A second sum on the same line counts each element q times. -/
theorem repeat_A (f : Word q → ℂ) : A q (A q f) = (q:ℂ) • A q f := by
  funext i
  change X (X f) i = (q:ℂ)*X f i
  simp [X]

/-- The second letter has the same count. -/
theorem repeat_B (f : Word q → ℂ) : B q (B q f) = (q:ℂ) • B q f := by
  funext i
  change Y (Y f) i = (q:ℂ)*Y f i
  simp [Y]

/-- The third letter has the same count. -/
theorem repeat_C (f : Word q → ℂ) : C q (C q f) = (q:ℂ) • C q f := by
  funext i
  change Z (Z f) i = (q:ℂ)*Z f i
  simp [Z]

/-- Interchange sums on the first two letters. -/
theorem BA (f : Word q → ℂ) : B q (A q f) = A q (B q f) := by
  funext i
  change Y (X f) i = X (Y f) i
  exact Finset.sum_comm

/-- Interchange sums on the first and third letters. -/
theorem CA (f : Word q → ℂ) : C q (A q f) = A q (C q f) := by
  funext i
  change Z (X f) i = X (Z f) i
  exact Finset.sum_comm

/-- Interchange sums on the last two letters. -/
theorem CB (f : Word q → ℂ) : C q (B q f) = B q (C q f) := by
  funext i
  change Z (Y f) i = Y (Z f) i
  exact Finset.sum_comm

/-- All three line sums together annihilate every vector of zero sum. -/
theorem no_constant {f : Word q → ℂ} (hf : ∑ i, f i = 0) :
    A q (B q (C q f)) = 0 := by
  funext i
  change X (Y (Z f)) i = 0
  simpa only [Fintype.sum_prod_type,X,Y,Z] using hf

end Hamming

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
