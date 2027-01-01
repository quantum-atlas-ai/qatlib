/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Kets
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Scale
public import Qatlib.Papers.Connectivity14.MainResults.JoinedComplete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform initial state on two cliques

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

/-- Two equally sized cliques with independent vertex labels. -/
abbrev Vertex (m : ℕ) := Bool × Fin m

/-- Full vertex state space of the joined graph. -/
abbrev Vec (m : ℕ) := EuclideanSpace ℂ (Vertex m)

/-- One uniform clique, embedded in the full register. -/
def side (m : ℕ) (p : Bool) : Vec m :=
  WithLp.toLp 2 fun v => if v.1 = p then (ρ m:ℂ) else 0

/-- Uniform initial input, before any approximation. -/
def start (m : ℕ) : Vec m :=
  (halfSqrt:ℂ) • (side m false + side m true)

/-- The graph has exactly twice the clique size in vertices. -/
theorem card (m : ℕ) : Fintype.card (Vertex m) = 2*m := by simp [Vertex]

/-- Coordinate description of a clique vector. -/
theorem coord (m : ℕ) (p q : Bool) (i : Fin m) :
    side m p (q,i) = if q = p then (ρ m:ℂ) else 0 := rfl

/-- The initial state agrees with the uniform amplitude on every vertex. -/
theorem uniform (m : ℕ) (v : Vertex m) :
    start m v = (ρ (2*m):ℂ) := by
  have he : ρ (2*m) = halfSqrt * ρ m := by
    simp only [ρ,halfSqrt,Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [mul_inv]
  rcases v with ⟨_ | _,i⟩ <;> simp [start,coord,he]

/-- The common register has total probability one. -/
theorem start_norm (hm : 0 < m) : ‖start m‖ = 1 := by
  have ht : 0 < 2*m := by omega
  have he : ‖start m‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniform, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rho_pos ht),
      Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
    exact rho_square ht
  nlinarith only [he,norm_nonneg (start m)]

/-- The weight on either normalized side is 1/2. -/
theorem half_scale : 0 < halfSqrt ∧ halfSqrt ≤ 1 := by
  have hp : 0 < halfSqrt := by unfold halfSqrt; positivity
  exact ⟨hp, by nlinarith [halfSqrt_sq]⟩

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
