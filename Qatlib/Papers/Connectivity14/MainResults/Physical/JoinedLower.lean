/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedMode
public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedActual
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Unmarked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Time lower bounds for either joined-clique walk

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

/-- Arbitrary piecewise-constant jumping rates in the adjacency convention. -/
def graphRate (j i : Fin m) := oracle (adjacency j) (false,i) (fun γ => -γ)

/-- Arbitrary piecewise-constant rates with the two exact degree shifts. -/
def laplaceRate (j i : Fin m) := oracle (laplacian j) (false,i) id

/-- The critical-rate pulses are exactly the two Hamiltonians used above. -/
theorem critical (j i : Fin m) :
    graphRate j i (1/(m:ℝ)) = adjacencySearch j i ∧
    laplaceRate j i (1/(m:ℝ)) = laplacianSearch j i := by
  simp [graphRate,laplaceRate,oracle,adjacencySearch,laplacianSearch]

/-- Symmetry of the full joined adjacency. -/
theorem self_adjoint (j : Fin m) : (adjacency j).IsHermitian :=
  ((block_symm m).sub Matrix.isHermitian_one).add (bridge_symm j)

/-- The exact graph Laplacian is self-adjoint as well. -/
theorem laplace_symm (j : Fin m) : (laplacian j).IsHermitian := by
  rw [laplacian,diagonal_form]
  have hh : IsSelfAdjoint ((m:ℂ)-1) := by simp [IsSelfAdjoint]
  have hd : (extra j).IsHermitian :=
    (mark_hermitian _).add (mark_hermitian _)
  exact ((Matrix.isHermitian_one.smul hh).add hd).sub (self_adjoint j)

/-- No rate changes, including arbitrarily large hopping terms, can
avoid the square-root time scale for a nonbridge mark. -/
theorem graph_bound (hi : i ≠ j) (L : List Pulse) :
    ‖run (graphRate j i) L (start m) (false,i)‖ ≤
      (Physical.elapsed L+3)*ρ (2*m) := by
  have hm := Nat.zero_lt_of_lt i.isLt
  obtain ⟨d,hd,hb,he⟩ := root hm
  have ha := oracle_bound (self_adjoint j) (false,i) (fun γ => -γ) L (start m)
    (reference_mode j he)
  rw [reference_at hi,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rho_pos (by positivity))] at ha
  refine ha.trans ?_
  linarith [reference_error j hd hb]

/-- The combinatorial Laplacian permits the uncorrected uniform state. -/
theorem laplace_bound (j i : Fin m) (L : List Pulse) :
    ‖run (laplaceRate j i) L (start m) (false,i)‖ ≤
      (Physical.elapsed L+1)*ρ (2*m) := by
  have hm := Nat.zero_lt_of_lt i.isLt
  have he : op (laplacian j) (start m) = ((0:ℝ):ℂ) • start m := by
    rw [laplace_uniform,Complex.ofReal_zero,zero_smul]
  have ha := oracle_bound (laplace_symm j) (false,i) id L (start m) he
  rwa [sub_self,norm_zero,zero_add,uniform,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rho_pos (by positivity))] at ha

/-- Measuring with probability at least a² requires time at least
a√N−3. This holds for either convention and any number of segments. -/
theorem necessary_time (hi : i ≠ j) (L : List Pulse) (ha : 0 < a)
    (hs : a^2 ≤ ‖run (graphRate j i) L (start m) (false,i)‖^2 ∨
          a^2 ≤ ‖run (laplaceRate j i) L (start m) (false,i)‖^2) :
    a*Real.sqrt (Fintype.card (Vertex m)) ≤ Physical.elapsed L+3 := by
  have hm := Nat.zero_lt_of_lt i.isLt
  have hp := rho_pos (show 0 < 2*m by positivity)
  have hu : a ≤ (Physical.elapsed L+3)*ρ (2*m) := by
    rcases hs with h|h
    · exact le_trans (by nlinarith [norm_nonneg (run (graphRate j i) L (start m) (false,i))])
        (graph_bound hi L)
    · have he := laplace_bound j i L
      have hv : a ≤ ‖run (laplaceRate j i) L (start m) (false,i)‖ := by
        nlinarith [norm_nonneg (run (laplaceRate j i) L (start m) (false,i))]
      linarith
  rw [card]
  rw [ρ,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hu
  exact hu

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
