/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Pencil
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Shifted
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact physical low modes at the second rate

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Spectrum

open ScalarModels
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E s q : ℝ}

/-- The scaled spectral equation on the small interval. -/
def root (n k m : ℕ) (s : ℝ) : Prop :=
  cubic (ρ n) (small n) (gain n k m) (weight n k m) s = 0

/-- A scaled energy near each of the two predicted levels, obtained
by a sign change on the exact polynomial. -/
theorem admits (h : G.IsSRGWith n k l m) (hn : 65536 ≤ n) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (hq : |q| = 1) :
    ∃ s, root n k m s ∧ 1/2 < |s| ∧ |s| < 2 ∧ |s-q| ≤ 56*ρ n := by
  obtain ⟨hp,hd,ha,ha'⟩ := small_bounds hn
  obtain ⟨hg,hg',hu,hu'⟩ := gain_bound h hk hb hm
  exact bracket hp hd ha ha' hg hg' hu hu' hq

/-- The scalar cancellation needed for the coordinate at the oracle. -/
theorem cancel (hn : 1 < n) (hk : 0 < k) (hm : 0 < m) (hs : s ≠ 0)
    (hr : root n k m s) :
    small n + (1+small n)/s*ρ n - (gain n k m*(ρ n*s))*(gammaC2 k n m*k-1) =
      ρ n*s*(1-gain n k m*(ρ n*s)) := by
  unfold root cubic at hr
  have he := (shift_identity hn hk hm).2
  apply mul_right_cancel₀ hs
  rw [sub_mul,add_mul,mul_right_comm ((1+small n)/s),div_mul_cancel₀ _ hs]
  linear_combination ρ n * hr - s * small_eq hn - ρ n * s^2 * he

/-- The ansatz solves the actual shifted eigenproblem in the native
vertex space, irrespective of graph automorphisms. -/
theorem solution (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (hs : s ≠ 0) (hr : root n k m s) :
    op (driven G w n k m) (candidate G w n k m s) =
      ((ρ n*s:ℝ):ℂ) • candidate G w n k m s := by
  have hn : 1 < n := by omega
  have hc := cancel hn hk hm hs hr
  have hg : gain n k m*(ρ n*s)*gammaC2 k n m = ρ n*s*offset n k m := by
    rw [mul_right_comm,(shift_identity hn hk hm).1,mul_comm]
  have hi : (1+small n)*ρ n = ρ n*s*((1+small n)/s) := by field_simp
  have h₀ : op (driven G w n k m) (initial V) = -((ρ n:ℂ) • ket w) :=
    initial_action h w _
  rw [candidate,map_sub,map_sub,map_smul,map_smul,trial h hk hb hm,column h,h₀]
  calc
    _ = ((small n + (1+small n)/s*ρ n -
        (gain n k m*(ρ n*s))*(gammaC2 k n m*k-1):ℝ):ℂ) • ket w +
      ((gain n k m*(ρ n*s)*gammaC2 k n m:ℝ):ℂ) • neighbors G w -
      (((1+small n)*ρ n:ℝ):ℂ) • initial V := by push_cast; module
    _ = _ := by
      rw [hc,hg,hi,partner]
      push_cast
      module

end Spectrum

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
