/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.BranchRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Mass estimates and the two parent-child sum identities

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


/-- Control of an uncorrected radial sum. -/
theorem Neighborhood.radial_le (h : Neighborhood G i k R B b D)
    (hr : r ≤ R) (f : V → ℝ) :
    |radial G i B r f| ≤ 2*mass (layer G i r) f := by
  have hp := h.units.pos
  have hf : Real.sqrt ((layer G i r).card:ℝ) ≤ 2*B^r := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,(h.card hr).trans ?_⟩
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm 2 r]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [radial,abs_div,abs_of_pos (by positivity : 0 < B^r),div_le_iff₀ (by positivity)]
  exact (sum_mass _ _).trans ((mul_le_mul_of_nonneg_right hf (mass_nonneg _ _)).trans_eq
    (by ring))

/-- Root correction gives the same pointwise bound as the other layers. -/
theorem Neighborhood.shell_le (h : Neighborhood G i k R B b D)
    (hr : r ≤ R) (f : V → ℝ) :
    |shell G i B b f r| ≤ 2*mass (layer G i r) f := by
  by_cases hr' : r = 0
  · subst r
    rw [shell,factor,ite_eq_left rfl,radial_start,abs_mul,
      abs_of_pos (lt_of_lt_of_le zero_lt_one h.units.lower)]
    exact mul_le_mul h.units.upper (mass_at (by simp [layer_zero]) _) (abs_nonneg _)
      (by norm_num)
  rw [shell,factor,ite_eq_right hr',one_mul]
  exact h.radial_le hr f

/-- Total mass available to all terms of the corrected sequence. -/
theorem Neighborhood.total (h : Neighborhood G i k R B b D)
    (hf : mass Finset.univ f ≤ 1) :
    ∑ r ∈ Finset.range (R+1), shell G i B b f r ^ 2 ≤ 4 := by
  have hn (r : ℕ) (hr : r ∈ Finset.range (R+1)) :
      shell G i B b f r ^ 2 ≤ 4*mass (layer G i r) f ^ 2 := by
    have ht : r ≤ R := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (h.shell_le ht f) 2).trans_eq (by ring)
  refine (Finset.sum_le_sum hn).trans ?_
  rw [← Finset.mul_sum]
  linarith [layer_total G i (R+1) f,pow_le_one₀ (n := 2) (mass_nonneg _ _) hf]

omit [DecidableEq V] in
/-- Sum over all children, normalized at their own depth. -/
theorem Neighborhood.forward (h : Neighborhood G i k R B b D)
    (hr : r+1 ≤ R) (f : V → ℝ) :
    radial G i B r (childSum G i B r f) = shell G i B b f (r+1) := by
  rw [shell,factor,ite_eq_right (by omega),one_mul,radial,radial]
  simp only [childSum,← Finset.sum_div,h.tree.reindex hr,pow_succ B r]
  ring

/-- Sum over the previous layer including the different count
at the root. -/
theorem Neighborhood.backward (h : Neighborhood G i k R B b D)
    (hr : r+1 ≤ R) (f : V → ℝ) :
    radial G i B (r+1) (fun v => f (parent G i r v)/B) = shell G i B b f r := by
  rw [radial,shell,radial,← h.tree.fibers hr (fun v _ => f v/B),pow_succ B r,
    Finset.sum_div,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_const,nsmul_eq_mul,h.count (by omega) hv]
  have hp := h.units.pos
  field_simp

end Regular

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
