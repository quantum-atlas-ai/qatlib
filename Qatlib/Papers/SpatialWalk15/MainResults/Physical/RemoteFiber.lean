/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ExpandGraph
public import Qatlib.Papers.Connectivity14.MainResults.Physical.Restriction
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equal amplitudes in unmarked fibers for every real time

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

namespace Decoration

variable {δ₀ D : ℝ} {i j : V}
variable {q l : ℕ} {γ : ℝ}
variable {G : SimpleGraph V} {α β : Label} {f : V × Label → ℂ}

/-- Equality across all seven labels at one base vertex. -/
def EvenAt (j : V) (x : EuclideanSpace ℂ (V × Label)) :=
  ∀ a b, x (j,a) = x (j,b)

variable {X : EuclideanSpace ℂ (V × Label)}

omit [Fintype V] [DecidableEq V] in
/-- The internal sum is independent of the output label when all
input coordinates in the fiber agree. -/
theorem same_internal (h : EvenAt j X) (a : Label) :
    internal (fun b => X (j,b)) a = 2*X (j,first) := by
  have he (b : Label) (_ : b ∈ piece.neighborFinset a) :
      X (j,b) = X (j,first) := h _ _
  rw [internal,Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,
    card_neighborFinset_eq_degree,piece_regular,Nat.cast_ofNat]

/-- The marked generator preserves equality on every other fiber,
even though the triangle and square have no symmetry exchanging them. -/
theorem same_action (h : EvenAt j X) (hj : j ≠ i) (G : SimpleGraph V) (a : Label)
    (γ : ℝ) : EvenAt j (op (graphWalk (expanded G) (i,a) γ) X) := by
  intro b c
  simp only [graphWalk,map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,PiLp.sub_apply,
    PiLp.smul_apply,mark_value,ket_at,Prod.mk.injEq,hj,false_and,ite_false,
    smul_zero,sub_zero,at_vertex,expanded_action,same_internal h]

/-- Every term of the propagator on a marked ket is uniform in the
labels at j. -/
theorem same_power (hj : j ≠ i) (G : SimpleGraph V) (a : Label) (γ : ℝ) (p : ℂ)
    (n : ℕ) :
    EvenAt j (op ((p • graphWalk (expanded G) (i,a) γ)^n) (ket (i,a))) := by
  induction n with
  | zero =>
    rw [pow_zero,map_one]
    change EvenAt j (ket (i,a))
    intro b c
    simp [ket_at,hj]
  | succ n ih =>
    rw [pow_succ',map_mul]
    change EvenAt j (op (p • graphWalk (expanded G) (i,a) γ) _)
    rw [map_smul,_root_.smul_apply]
    intro b c
    rw [PiLp.smul_apply,PiLp.smul_apply]
    exact congrArg (p • ·) (same_action ih hj G a γ b c)

/-- Coordinate evaluation as a continuous functional. -/
def read (j : V) (a : Label) : EuclideanSpace ℂ (V × Label) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => x (j,a)
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

/-- The full reverse measurement vector is uniform at each unmarked
fiber. No approximation to the matrix exponential is made. -/
theorem same_walk (hj : j ≠ i) (G : SimpleGraph V) (a : Label) (γ t : ℝ) :
    EvenAt j (walk (graphWalk (expanded G) (i,a) γ) t (ket (i,a))) := by
  intro b c
  let p := -Complex.I*(t:ℂ)
  let H := p • graphWalk (expanded G) (i,a) γ
  let w := ket (i,a)
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) H).mapL (sample w)
  have hb := hs.mapL (read j b)
  have hc := hs.mapL (read j c)
  have he : (fun n : ℕ => read j b (sample w ((n.factorial:ℂ)⁻¹ • H^n))) =
      (fun n : ℕ => read j c (sample w ((n.factorial:ℂ)⁻¹ • H^n))) := by
    funext n
    rw [map_smul,map_smul,map_smul]
    exact congrArg ((n.factorial:ℂ)⁻¹ • ·) (same_power hj G a γ p n b c)
  rw [he] at hb
  exact hb.unique hc

end Decoration

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
