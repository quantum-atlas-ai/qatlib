/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DenseSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite Fourier test for concentration of graph degrees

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
variable {x z b d a t : ℝ} {ι : Type} [Fintype ι]

/-- Complex counterpart of the finite graph expectation. -/
def cmean (p : unitInterval) (f : SimpleGraph V → ℂ) :=
  ∑ G, (atom p G:ℂ)*f G

/-- The characteristic function with real phase. -/
def unitExp (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

/-- Modulus of one Fourier character. -/
theorem unitExp_norm (x : ℝ) : ‖unitExp x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Evaluation of the real part. -/
theorem unitExp_re (x : ℝ) : (unitExp x).re = Real.cos x :=
  Complex.exp_ofReal_mul_I_re _

/-- The real expectation of the cosine is the real part of the
complex expectation. -/
theorem mean_cos (p : unitInterval) (f : SimpleGraph V → ℝ) :
    mean p (fun G => Real.cos (f G)) =
      (cmean p (fun G => unitExp (f G))).re := by
  rw [mean,cmean,Complex.re_sum]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [mul_comm (atom p G:ℂ),Complex.re_mul_ofReal,unitExp_re,mul_comm]

/-- A phase difference equals the product with the conjugate phase. -/
theorem unitExp_sub (x y : ℝ) : unitExp (x-y) = unitExp x * star (unitExp y) := by
  rw [unitExp,unitExp,unitExp,Complex.star_def,← Complex.exp_conj,
    map_mul,Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

/-- The finite graph expectation of a product of independent
single-edge complex factors. -/
theorem factor_complex (p : unitInterval) (f : EdgeIndex V → Bool → ℂ) :
    cmean p (fun G => ∏ e, f e (bits G e)) =
      ∏ e, (((p:ℝ):ℂ)*f e true + ((1-p:ℝ):ℂ)*f e false) := by
  have hu := Fintype.prod_sum (κ := fun _ : EdgeIndex V => Bool)
    (fun e b => (weight p b:ℂ) * f e b)
  simp only [Fintype.sum_bool,show weight p true = (p:ℝ) from rfl,
    show weight p false = 1-p from rfl] at hu
  rw [hu,cmean]
  apply Fintype.sum_equiv (edgeCode V)
  intro G
  rw [atom_product,Complex.ofReal_prod,Finset.prod_mul_distrib]
  rfl

/-- One-edge characteristic function. -/
def coinPhase (p : unitInterval) (x : ℝ) :=
  ((p:ℝ):ℂ)*unitExp x + ((1-p:ℝ):ℂ)

/-- Product formula for the characteristic function of a linear
combination of edge indicators, with arbitrary real coefficients. -/
theorem characteristic (p : unitInterval) (f : EdgeIndex V → ℝ) :
    cmean p (fun G => unitExp (∑ e, if bits G e then f e else 0)) =
      ∏ e, coinPhase p (f e) := by
  have he : ∀ G : SimpleGraph V, unitExp (∑ e, if bits G e then f e else 0) =
      ∏ e, unitExp (if bits G e then f e else 0) := by
    intro G
    simp only [unitExp,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  simp_rw [he]
  have hu := factor_complex p (fun e b => unitExp (if b then f e else 0))
  simpa [show unitExp 0 = 1 by simp [unitExp],coinPhase] using hu

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
