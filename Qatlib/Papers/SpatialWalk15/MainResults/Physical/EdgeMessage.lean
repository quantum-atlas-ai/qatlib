/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.RadialSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Directed edge amplitudes on the rooted neighborhood

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)
variable {S D : Finset V} {x y z₀ f g : V → ℝ} {q t B M K C L₀ : ℝ}
variable {E : ℝ}


/-- Difference between the scaled amplitude at each child and a
single contribution from its parent. The index r counts the parent layer. -/
def message (G : SimpleGraph V) (i : V) (B q : ℝ) (r : ℕ) (x : V → ℝ) (w : V) :=
  x w/q - x (parent G i r w)/B

/-- Recover the amplitude at the child. -/
theorem from_message (hq : q ≠ 0) (G : SimpleGraph V) (i : V) (B : ℝ)
    (r : ℕ) (x : V → ℝ) (w : V) :
    x w = q*message G i B q r x w + q*(x (parent G i r w)/B) := by
  rw [message,mul_sub,mul_div_cancel₀ _ hq]
  ring

/-- At the outermost layer this identity avoids a division by q. -/
theorem Wave.end_value (h : Wave G i R B η E K x y) (he : E = q+1/q)
    (hr : r+1 ≤ R) (hv : v ∈ layer G i (r+1)) :
    message G i B q r x v = childSum G i B (r+1) x v + (-q)*x v + y v := by
  have ht := h.interior hr hv
  rw [he,add_mul,one_div,inv_mul_eq_div] at ht
  rw [message]
  linarith

/-- Summing the message over the children at one parent. -/
theorem Geometry.child_message (h : Geometry G i R B η) (hq : q ≠ 0)
    (hr : r+1 ≤ R) (hv : v ∈ layer G i r) (x : V → ℝ) :
    q*childSum G i B r (message G i B q r x) v =
      childSum G i B r x v - q*((children G i r v).card/B^2)*x v := by
  have hs (w : V) (hw : w ∈ children G i r v) :
      message G i B q r x w = x w/q-x v/B := by
    obtain ⟨hw',ha⟩ := child_iff.mp hw
    rw [message,← (h.tree.parent_iff hr hv hw').mp ha]
  rw [childSum,childSum,Finset.sum_congr rfl hs,Finset.sum_sub_distrib,
    ← Finset.sum_div,Finset.sum_const,nsmul_eq_mul]
  have hb := h.base
  field_simp

/-- Contractive recurrence on directed edges with the precise
branching error retained at the parent. -/
theorem Wave.message_step (h : Wave G i R B η E K x y) (he : E = q+1/q)
    (hq : q ≠ 0) (hr : r+2 ≤ R) (hv : v ∈ layer G i (r+1)) :
    message G i B q r x v =
      q*childSum G i B (r+1) (message G i B q (r+1) x) v +
        q*(excess G i (r+1) (B^2) v*x v) + y v := by
  rw [h.end_value he (by omega) hv,h.geo.child_message hq hr hv,excess]
  ring

omit [Fintype V] [DecidableEq V] in
/-- Bound a linear combination whose identity is known only on the layer. -/
theorem mass_three (he : ∀ v ∈ S, x v = a*f v+b*g v+y v) :
    mass S x ≤ |a| * mass S f + |b| * mass S g + mass S y := by
  rw [mass_congr he]
  refine (mass_add S _ _).trans (add_le_add_left ((mass_add S _ _).trans ?_) _)
  exact add_le_add (mass_mul (abs_nonneg _) (fun _ _ => le_rfl) f)
    (mass_mul (abs_nonneg _) (fun _ _ => le_rfl) g)

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
