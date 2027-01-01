/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Mask
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Computing coefficients from a local truth table

The global expectation defining the Walsh coefficient is exactly
the uniform average over only the declared input bits. The sum
on the right has 2 to the power of the arity many terms.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Complexity.Table

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [DecidableEq V] (S : Finset V)

/-- The input address on the local scope. -/
def address (x : V → Bool) (v : S) := x v

/-- Fill unused wires with zero. -/
def extend (y : S → Bool) (v : V) := if h : v ∈ S then y ⟨v,h⟩ else false

/-- Number of addresses in the table on S. -/
theorem size : Fintype.card (S → Bool) = 2^S.card := by
  simp

/-- The extension agrees with the original input on all used wires. -/
theorem original (x : V → Bool) {v : V} (hv : v ∈ S) : extend S (address S x) v = x v := by
  simp [extend,address,hv]

/-- Matching the extended address is exactly equality of the local records. -/
theorem match_iff (x : V → Bool) (y : S → Bool) :
    matchOn S (extend S y) x ↔ address S x = y := by
  constructor
  · intro h
    funext v
    simpa [extend,v.property,address] using h v v.property
  · rintro rfl v hv
    exact (original S x hv).symm

variable [Fintype V]

/-- Each local row has the uniform probability 2⁻|S| independently
of the ambient register size. -/
theorem uniform (f : (S → Bool) → ℝ) :
    uniformExpect (fun x => f (address S x)) =
      (∑ y, f y) / (2:ℝ)^S.card := by
  have he : uniformExpect (fun x => f (address S x)) =
      uniformCube.expect (fun x => f (address S x)) := by
    rw [uniformCube_expect,uniformExpect,one_div,mul_comm,div_eq_mul_inv]
  let g (y : S → Bool) (x : V → Bool) :=
    f y * (if matchOn S (extend S y) x then (1:ℝ) else 0)
  have hs (x) : f (address S x) = ∑ y, g y x := by
    simp [g,match_iff]
  rw [he,funext hs,Avg.collect uniformCube Finset.univ g]
  have hg (y) : uniformCube.expect (g y) = f y / (2:ℝ)^S.card := by
    unfold g
    rw [Avg.mul,match_probability]
    ring
  simp only [hg,← Finset.sum_div]

omit [Fintype V] in
/-- Opposite choices outside S do not affect any character supported
on a subset of S. -/
theorem character {T : Finset V} (h : T ⊆ S) (x : V → Bool) :
    charFun T (extend S (address S x)) = charFun T x := by
  exact Finset.prod_congr rfl fun v hv => congrArg sgn (original S x (h hv))

/-- Restriction to the local table preserves the exact signed
Fourier coefficient, including zero and proper-subset terms. -/
theorem projection (Q : Predicate V) (hq : Q.scope = S) {T : Finset V} (h : T ⊆ S) :
    Walsh.coeff Q.val T = (∑ y : S → Bool, Q.val (extend S y) * charFun T (extend S y)) /
      (2:ℝ)^S.card := by
  rw [← uniform S (fun y => Q.val (extend S y) * charFun T (extend S y))]
  apply congrArg uniformExpect
  funext x
  have he := Q.locality (extend S (address S x)) x (fun v hv =>
    original S x (hq ▸ hv))
  rw [he,character S h]

end Qatlib.Papers.QAOACSP16.MainResults.Complexity.Table
