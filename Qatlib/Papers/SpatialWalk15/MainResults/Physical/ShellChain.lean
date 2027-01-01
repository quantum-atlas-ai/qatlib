/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ShellMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An approximate mode on a regular ball yields a scalar chain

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
namespace Regular
open Forest Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j u v w x y z : V}
variable {G A : SimpleGraph V} {k r n m R L : ℕ}
variable {a b c d ε δ η σ E B K C M T q : ℝ}
variable {D : ℝ} {f g : V → ℝ} {u₀ : ℕ → ℝ} {e : ℝ}


/-- The rescaled local equation at degree k, including the oracle
term at the root and a small norm error. -/
structure Signal (G : SimpleGraph V) (i : V) (k R : ℕ) (B b D E η : ℝ)
    (f g : V → ℝ) : Prop where
  /-- Geometry of the inner ball. -/
  ball : Neighborhood G i k R B b D
  /-- Norm bound for real parts. -/
  unit : mass Finset.univ f ≤ 1
  /-- Error bound after rescaling. -/
  error : mass Finset.univ g ≤ η
  /-- Component equation. -/
  equation : ∀ v, E*f v = (∑ w ∈ G.neighborFinset v, f w)/B +
    (if v = i then D*f v else 0) + g v

/-- Root condition for the first two coordinates. -/
theorem Signal.start (h : Signal G i k R B b D E η f g) (hr : 1 ≤ R) :
    shell G i B b f 0 = b*f i ∧ shell G i B b f 1 = (E-D)*f i-g i := by
  have he := h.equation i
  rw [ite_eq_left rfl] at he
  constructor
  · rw [shell,factor,ite_eq_left rfl,radial_start]
  rw [← h.ball.forward (r := 0) hr,radial_start,childSum,root_children]
  linarith

/-- Interior equation split at the unique predecessor. -/
theorem Signal.interior (h : Signal G i k R B b D E η f g) (hr : r+1 ≤ R)
    (hv : v ∈ layer G i (r+1)) :
    E*f v = f (parent G i r v)/B + childSum G i B (r+1) f v + g v := by
  have hn : v ≠ i := fun he =>
    (in_next.mp hv).2 (further (show reaches G i 0 v from he) (Nat.zero_le _))
  have hp : parent G i r v ∈ G.neighborFinset v := by
    rw [mem_neighborFinset]
    exact (parent_spec hv).2.symm
  rw [h.equation v,ite_eq_right hn,add_zero,childSum,h.ball.tree.children_eq hr hv,
    ← Finset.sum_erase_add _ f hp,add_div,add_comm (_ / B)]

/-- A second-order difference equation with only the original
residual as a source. -/
theorem Signal.step (h : Signal G i k R B b D E η f g) (hr : r+2 ≤ R) :
    shell G i B b f (r+2)-E*shell G i B b f (r+1)+shell G i B b f r =
      -radial G i B (r+1) g := by
  have hu : r+1 ≤ R := by omega
  have hs (v : V) (hv : v ∈ layer G i (r+1)) :
      f (parent G i r v)/B = E*f v+(-1)*childSum G i B (r+1) f v + (-g v) := by
    linarith [h.interior hu hv]
  have he := radial_linear (x := fun v => f (parent G i r v)/B)
    (g := fun v => -g v) hs B
  have hy : radial G i B (r+1) (fun v => -g v) = -radial G i B (r+1) g := by
    rw [radial,radial,Finset.sum_neg_distrib,neg_div]
  have hx : shell G i B b f (r+1) = radial G i B (r+1) f := by
    rw [shell,factor,ite_eq_right (by omega),one_mul]
  rw [hy,h.ball.backward hu,h.ball.forward hr,← hx] at he
  linarith

/-- All hypotheses of the finite near-conservation lemma. -/
theorem Signal.chain (h : Signal G i k R B b D E η f g) :
    Chain (shell G i B b f) R η E := by
  refine ⟨h.ball.total h.unit,?_,?_⟩
  · intro r hr
    have hf := (mass_mono (Finset.subset_univ (layer G i r)) _).trans h.unit
    exact (h.ball.shell_le hr f).trans (by linarith)
  intro r hr
  have hg := (mass_mono (Finset.subset_univ (layer G i (r+1))) _).trans h.error
  rw [h.step hr,abs_neg]
  exact (h.ball.radial_le (by omega) g).trans (by
    linarith [mass_nonneg (layer G i (r+1)) g])

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
