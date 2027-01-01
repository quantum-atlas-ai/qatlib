/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.MomentScale
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Using the actual Hermitian eigenbasis in the trace estimate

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
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Lift a real matrix to the complex physical register. -/
def liftC (M : Matrix V V ℝ) := M.map Complex.ofReal

omit [Fintype V] [DecidableEq V] in
/-- Real symmetry yields complex Hermiticity. -/
theorem liftC_hermitian (h : M.IsSymm) : (liftC M).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp [liftC,h.apply j i]

/-- Integer powers commute with changing scalar field. -/
theorem liftC_pow (M : Matrix V V ℝ) (k : ℕ) :
    liftC (M^k) = liftC M ^ k := M.map_pow Complex.ofRealHom k

/-- Hermitian basis equations using the physical action. -/
theorem basis_level (hh : H.IsHermitian) (i : V) :
    op H (hh.eigenvectorBasis i) = (hh.eigenvalues i:ℂ) • hh.eigenvectorBasis i := by
  ext1 j
  rw [at_vertex,hh.mulVec_eigenvectorBasis,PiLp.smul_apply,Pi.smul_apply]
  simp [Complex.real_smul]

/-- Trace of a power from the same basis, without reordering levels. -/
theorem power_trace (hh : H.IsHermitian) (k : ℕ) :
    Matrix.trace (H^k) = ((∑ i, hh.eigenvalues i ^ k : ℝ):ℂ) := by
  conv_lhs => rw [hh.spectral_theorem]
  rw [← map_pow,Matrix.trace_map,Matrix.diagonal_pow,Matrix.trace_diagonal]
  simp [Complex.ofReal_sum]

/-- An even trace is the sum of even powers of the absolute levels. -/
theorem even_trace (h : M.IsSymm) (k : ℕ) :
    Matrix.trace (M^(2*k)) =
      ∑ i, |(liftC_hermitian h).eigenvalues i|^(2*k) := by
  apply Complex.ofReal_injective
  have ht : ((Matrix.trace (M^(2*k)):ℝ):ℂ) = Matrix.trace (liftC (M^(2*k))) := by
    simp [liftC,Matrix.trace]
  rw [ht,liftC_pow,power_trace (liftC_hermitian h)]
  simp only [pow_abs_two_mul]

/-- Nonnegativity for the test function in Markov's inequality. -/
theorem even_trace_nonneg (h : M.IsSymm) (k : ℕ) : 0 ≤ Matrix.trace (M^(2*k)) := by
  rw [even_trace h]
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- A trace certificate controls every eigenvalue. -/
theorem levels_bounded (h : M.IsSymm) (hk : 0 < k) (hb : 0 ≤ b)
    (ht : Matrix.trace (M^(2*k)) ≤ b^(2*k)) (i : V) :
    |(liftC_hermitian h).eigenvalues i| ≤ b := by
  rw [even_trace h] at ht
  by_contra! he
  have hl := Finset.single_le_sum (f := fun j => |(liftC_hermitian h).eigenvalues j|^(2*k))
    (fun _ _ => by positivity) (Finset.mem_univ i)
  exact (pow_lt_pow_left₀ he hb (by positivity : 2*k ≠ 0)).not_ge (hl.trans ht)

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
