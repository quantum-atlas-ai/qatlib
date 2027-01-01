/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The five exact adjacency eigenvalues in the supplement

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

open Polynomial

/-- Higher and lower roots of the symmetric bridge equation, selected
with sign s = ±1 and N the total number of vertices. -/
def evenRoot (N s : ℝ) := (N-2+s*Real.sqrt (N^2-4*N+20))/4

/-- Corresponding pair for the antisymmetric bridge equation. -/
def oddRoot (N s : ℝ) := (N-6+s*Real.sqrt ((N+6)*(N-2)))/4

/-- Sum and product of the even roots. -/
theorem even_pair (m : ℕ) :
    evenRoot (2*m) 1 + evenRoot (2*m) (-1) = (m:ℝ)-1 ∧
    evenRoot (2*m) 1 * evenRoot (2*m) (-1) = -1 := by
  have hs : 0 ≤ (2*(m:ℝ))^2-4*(2*m)+20 := by nlinarith [sq_nonneg ((m:ℝ)-1)]
  unfold evenRoot
  constructor
  · ring
  · nlinarith only [Real.sq_sqrt hs]

/-- Sum and product of the odd roots. -/
theorem odd_pair (hm : 1 ≤ m) :
    oddRoot (2*m) 1 + oddRoot (2*m) (-1) = (m:ℝ)-3 ∧
    oddRoot (2*m) 1 * oddRoot (2*m) (-1) = 3-2*(m:ℝ) := by
  have hn : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs : 0 ≤ (2*(m:ℝ)+6)*(2*m-2) := by nlinarith
  unfold oddRoot
  constructor
  · ring
  · nlinarith only [Real.sq_sqrt hs]

/-- Polynomial factor for two real eigenvalues. -/
theorem pair_factor (a b : ℝ) :
    (X-C (a:ℂ))*(X-C (b:ℂ)) =
      X^2 - C ((a+b:ℝ):ℂ)*X + C ((a*b:ℝ):ℂ) := by
  rw [Complex.ofReal_add,Complex.ofReal_mul,map_add,map_mul]
  ring

/-- All five eigenvalues with exact multiplicities. Although the
adjacency calculation is valid, the two nonconstant degrees matter for
the actual Laplacian. -/
theorem characteristic (hm : 3 ≤ m) :
    (five m).charpoly = (X+1) *
      ((X-C (evenRoot (2*m) 1:ℂ))*(X-C (evenRoot (2*m) (-1):ℂ))) *
      ((X-C (oddRoot (2*m) 1:ℂ))*(X-C (oddRoot (2*m) (-1):ℂ))) := by
  have hp : 1 ≤ m := by omega
  rw [similar hm,polynomial,pair_factor,pair_factor (oddRoot _ _),
    (even_pair m).1,(even_pair m).2,(odd_pair hp).1,(odd_pair hp).2]
  simp [map_ofNat]
  ring

/-- Identify the exact five-row problem at order N=2m, including its
normalization and the marked oracle. -/
theorem exact_five (hm : 3 ≤ m) (hi : i ≠ j) (g : EuclideanSpace ℂ (Fin 5)) :
    ‖embed j i g‖ = ‖g‖ ∧
    op (adjacency j) (embed j i g) = embed j i (op (five m) g) ∧
    op (mark (false,i)) (embed j i g) = embed j i (op (mark 0) g) ∧
    (five m).charpoly = (X+1)*(X^2-(C (m:ℂ)-1)*X-1) *
      (X^2-(C (m:ℂ)-3)*X-2*C (m:ℂ)+3) :=
  ⟨norm_embed hm hi g,intertwine hm hi g,oracle_intertwine j i g,
    (similar hm).trans (polynomial m)⟩

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
