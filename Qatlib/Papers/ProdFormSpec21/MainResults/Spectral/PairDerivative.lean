/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Exchange
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Derivative of the true two-layer second-order defect
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
open Set
open scoped Topology

/-- Complex rotation commutes with multiplication on the right. -/
theorem rotate_mul (F G : Matrix (Fin D) (Fin D) ℂ) :
    rotate F * G = rotate (F*G) := by rw [rotate,Matrix.smul_mul,rotate]

/-- The rotation is additive over differences. -/
theorem rotate_sub (F G : Matrix (Fin D) (Fin D) ℂ) :
    rotate (F-G) = rotate F - rotate G := smul_sub _ _ _

/-- Complex rotation commutes with real time scaling. -/
theorem rotate_scale (F : Matrix (Fin D) (Fin D) ℂ) (t : ℝ) :
    rotate (t • F) = t • rotate F := smul_comm _ _ _

/-- The two linear corrections combine into a term vanishing
quadratically in the derivative of the two-layer defect. -/
theorem extract_pair (F G R : Matrix (Fin D) (Fin D) ℂ) (t : ℝ) :
    rotate ((F-t • rotate G)*R) - t • (G*(R-1)) = rotate (F*R) + t • G := by
  rw [sub_mul,Matrix.smul_mul,rotate_mul,rotate_sub,rotate_scale,rotate_twice,
    mul_sub,mul_one,smul_sub,smul_neg]
  abel

/-- Two-layer defect after subtracting its leading signed
commutator, in matrix multiplication order. -/
def pairRest (F G : Matrix (Fin D) (Fin D) ℂ) (t : ℝ) :=
  HamiltonianEvolution F t * HamiltonianEvolution G t -
    HamiltonianEvolution (F+G) t + (t^2/2) • pfComm F G

/-- Rate of change in a form suitable for a uniform norm
estimate on the whole segment. -/
def pairRate (F G : Matrix (Fin D) (Fin D) ℂ) (t : ℝ) :=
  let U := HamiltonianEvolution F t
  let V := HamiltonianEvolution G t
  let W := HamiltonianEvolution (F+G) t
  rotate ((F+G)*(U*V-W)) +
    (rotate (exchangeRest F G t*V) - t • (pfComm F G*(V-1)))

/-- The derivative formula includes the actual exponential
of the sum as well as both layer exponentials. -/
theorem pair_derivative (F G : Matrix (Fin D) (Fin D) ℂ) (t : ℝ) :
    HasDerivAt (pairRest F G) (pairRate F G t) t := by
  have hd : HasDerivAt (fun s : ℝ => s^2/2) t t := by
    convert! ((hasDerivAt_id' t).pow 2).div_const 2 using 1
    ring
  have hh := (((generator_derivative F t).mul (generator_derivative G t)).sub
    (generator_derivative (F+G) t)).add (hd.smul_const (pfComm F G))
  convert! hh using 1
  dsimp only [pairRate,exchangeRest]
  rw [extract_pair,← add_assoc,rotate_mul]
  simp only [rotate,Matrix.mul_smul,← smul_add,← smul_sub]
  congr 2
  unfold pfComm
  noncomm_ring

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
