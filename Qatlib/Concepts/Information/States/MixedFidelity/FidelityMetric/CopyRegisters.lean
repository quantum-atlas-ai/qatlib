/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Logic.Equiv.Fin.Basic
public import QuantumInfo.ForMathlib.Matrix
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ordinary-copy registers and padding

Split independent copies into two blocks and extend prefix measurements
by an identity on the remaining registers. The normalized suffix
contributes a factor of one to the trace.

The tensor product and trace conventions follow [Watrous2018].

## References

* [Watrous, 2018][Watrous2018]
-/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators Matrix ComplexOrder MatrixOrder Kronecker

namespace Qatlib.Concepts.MixedFidelity.FidelityMetric.CopyBudgetPadding

/-- All coordinates of q ordinary copies, including the unique zero-copy coordinate. -/
abbrev Copies (I : Type*) (q : ℕ) := Fin q → I

/-- The full ordinary-copy tensor amplitude contains every unknown input amplitude. -/
def copies {I : Type*} (v : I → ℂ) (q : ℕ) : Copies I q → ℂ := fun x => ∏ j,v (x j)

/-- A pure physical state has its literal rank-one density matrix. -/
def pure {I : Type*} (v : I → ℂ) : Matrix I I ℂ := fun x y => v x*star (v y)

/-- A known prefix/suffix basis splits copy coordinates without measuring them. -/
def splitCopies (I : Type*) (q r : ℕ) : Copies I (q+r) ≃ Copies I q × Copies I r :=
  (Fin.appendEquiv q r).symm

/-- The complete tensor amplitude factors through the known prefix/suffix basis. -/
theorem copies_split {I : Type*} (v : I → ℂ) (q r : ℕ) (x : Copies I (q+r)) :
    copies v (q+r) x=copies v q (splitCopies I q r x).1*copies v r (splitCopies I q r x).2 :=
  Fin.prod_univ_add (fun j => v (x j))

/-- Tensoring the prefix effect with the identity discards only unused copies at readout. -/
def pad {I : Type*} [Fintype I] [DecidableEq I] (q r : ℕ)
    (A : Matrix (Copies I q) (Copies I q) ℂ) : Matrix (Copies I (q+r)) (Copies I (q+r)) ℂ :=
  (A ⊗ₖ (1 : Matrix (Copies I r) (Copies I r) ℂ)).submatrix (splitCopies I q r) (splitCopies I q r)

/-- Padding is positive for arbitrary collective prefix effects, without any separability requirement on those effects. -/
theorem pad_positive {I : Type*} [Fintype I] [DecidableEq I] (q r : ℕ)
    (A : Matrix (Copies I q) (Copies I q) ℂ) (hA : A.PosSemidef) : (pad q r A).PosSemidef :=
  (hA.kronecker Matrix.PosSemidef.one).submatrix _

/-- Padding the identity gives the identity on all complete copy coordinates. -/
theorem pad_one {I : Type*} [Fintype I] [DecidableEq I] (q r : ℕ) :
    pad q r (1 : Matrix (Copies I q) (Copies I q) ℂ)=1 := by
  simp only [pad,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]

/-- Zero stopping probability stays zero when copies are appended. -/
theorem pad_zero {I : Type*} [Fintype I] [DecidableEq I] (q r : ℕ) :
    pad q r (0 : Matrix (Copies I q) (Copies I q) ℂ)=0 := by
  simp [pad]

/-- Padding is additive on actual stopping and continuation effects. -/
theorem pad_add {I : Type*} [Fintype I] [DecidableEq I] (q r : ℕ)
    (A B : Matrix (Copies I q) (Copies I q) ℂ) : pad q r (A+B)=pad q r A+pad q r B := by
  ext x y
  simp [pad,Matrix.add_kronecker,Matrix.add_apply]

/-- The full pure density splits into the actual prefix and unused-copy densities, with no input registers removed. -/
theorem pure_copies_split {I : Type*} [Fintype I] (v : I → ℂ) (q r : ℕ) :
    pure (copies v (q+r))=
      (pure (copies v q) ⊗ₖ pure (copies v r)).submatrix (splitCopies I q r) (splitCopies I q r) := by
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,pure,copies_split,star_mul]
  ring

/-- Trace is invariant under a complete known basis bijection. -/
theorem trace_submatrix_equiv {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix J J ℂ) (e : I ≃ J) : Matrix.trace (A.submatrix e e)=Matrix.trace A :=
  Equiv.sum_comp e (fun j => A j j)

/-- The unused ordinary copies have trace one, derived from the physical one-copy normalization. -/
theorem copies_trace_one {I : Type*} [Fintype I] (v : I → ℂ)
    (hv : ∑ i,v i*star (v i)=1) (q : ℕ) : Matrix.trace (pure (copies v q))=1 := by
  simp only [Matrix.trace,Matrix.diag,pure,copies,star_prod,←Finset.prod_mul_distrib]
  rw [show (∑ x : Fin q → I,∏ j,v (x j)*star (v (x j)))=
      ∏ _j : Fin q,∑ i : I,v i*star (v i) from
    (Fintype.prod_sum (fun (_j : Fin q) (i : I) => v i*star (v i))).symm]
  simp only [hv,Finset.prod_const_one]

/-- Padding unused ordinary copies preserves every actual complex Born event probability, uniformly in the unknown physical state. -/
theorem pad_probability {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℂ)
    (hv : ∑ i,v i*star (v i)=1) (q r : ℕ) (A : Matrix (Copies I q) (Copies I q) ℂ) :
    Matrix.trace (pad q r A*pure (copies v (q+r)))=Matrix.trace (A*pure (copies v q)) := by
  simp only [pure_copies_split v q r]
  simp only [pad,Matrix.submatrix_mul_equiv,trace_submatrix_equiv,
    ←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_kronecker,copies_trace_one v hv,mul_one]

end Qatlib.Concepts.MixedFidelity.FidelityMetric.CopyBudgetPadding
