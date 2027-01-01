/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.TimeEvolution
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Kets
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Energy
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Scale
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical state, oracle and energy convention

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E : ℝ}

open Qatlib.Foundations.PureStateMath

/-- Normalized input in the native vertex space. -/
def initial (V : Type) [Fintype V] : EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun _ => (ρ (Fintype.card V):ℂ)

/-- The marked weight measured in the adjacency convention. -/
def success (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (γ t : ℝ) :=
  ‖walk (hamiltonian G w γ) t (initial V) w‖^2

/-- The Laplacian convention of Eq. (1), with graph Laplacian D−A
and the positive rate outside it. -/
def generator (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (γ : ℝ) :=
  (γ:ℂ) • G.lapMatrix ℂ - markProjector w

omit [DecidableEq V] in
/-- Uniform coordinates for the actual order. -/
theorem initial_at (h : G.IsSRGWith n k l m) (w : V) : initial V w = (ρ n:ℂ) := by
  change (ρ (Fintype.card V):ℂ) = _
  rw [h.card]

omit [DecidableEq V] in
/-- The true initial vector has norm one. -/
theorem initial_norm (h : G.IsSRGWith n k l m) (hn : 0 < n) : ‖initial V‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq]
  simp only [initial_at h,Complex.norm_real,Real.norm_eq_abs,sq_abs,Finset.sum_const,
    Finset.card_univ,h.card,nsmul_eq_mul,rho_square hn,one_pow]

omit [Fintype V] in
/-- Matching the matrix inherited from the native reduction with the
coordinate projector used in the energy estimates. -/
theorem oracle (w : V) : markProjector w = mark w := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [markProjector,mark]
  by_cases hi : i = w
  · subst i
    simp [markProjector,mark,hij,Ne.symm hij]
  simp [markProjector,mark,hij,hi]

/-- Uniform adjacency action directly on the whole vertex space. -/
theorem constant (h : G.IsSRGWith n k l m) :
    op (G.adjMatrix ℂ) (initial V) = (k:ℂ) • initial V := by
  ext i
  rw [at_vertex]
  exact G.adjMatrix_mulVec_const_apply_of_regular h.regular

/-- Removing the unmarked energy yields exactly the Laplacian generator. -/
theorem shift (h : G.IsSRGWith n k l m) (w : V) (γ : ℝ) :
    shifted (hamiltonian G w γ) (-γ*k) = generator G w γ := by
  have hd : G.degMatrix ℂ = (k:ℂ) • (1 : Matrix V V ℂ) := by
    ext u v
    by_cases huv : u = v
    · subst v
      simp [SimpleGraph.degMatrix, Matrix.smul_apply, h.regular u]
    · simp [SimpleGraph.degMatrix, Matrix.smul_apply, huv]
  rw [generator,SimpleGraph.lapMatrix,hd,shifted,hamiltonian,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_natCast]
  module

/-- In particular the success probability is exactly that of (1), also
when the nonneighbor cell is empty. -/
theorem laplacian (h : G.IsSRGWith n k l m) (w : V) (γ t : ℝ) :
    success G w γ t = ‖walk (generator G w γ) t (initial V) w‖^2 := by
  rw [success,shift_phase (hamiltonian G w γ) (-γ*k),shift h,PiLp.smul_apply,
    norm_smul,phase_norm,one_mul]

/-- The action on any input separates the graph and oracle terms. -/
theorem action (h : G.IsSRGWith n k l m) (w : V) (γ : ℝ) (u : EuclideanSpace ℂ V) :
    op (generator G w γ) u =
      (γ:ℂ) • ((k:ℂ) • u - op (G.adjMatrix ℂ) u) - u w • ket w := by
  rw [← shift h,shifted_eval,hamiltonian,oracle,map_sub,map_smul,
    _root_.sub_apply,_root_.smul_apply,mark_value,
    Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_natCast]
  module

/-- The first exact exchange equation is independent of the chosen
jumping rate. -/
theorem initial_action (h : G.IsSRGWith n k l m) (w : V) (γ : ℝ) :
    op (generator G w γ) (initial V) = -((ρ n:ℂ) • ket w) := by
  rw [action h,constant h,sub_self,smul_zero,zero_sub,initial_at h]

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
