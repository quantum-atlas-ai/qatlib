/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Detection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Every low energy solves the same cubic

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

/-- The unscaled real equation on the three-dimensional invariant sector. -/
def polynomial3 (n k m : ℕ) (x : ℝ) : ℝ :=
  small n*(1+x) - x^2*(1+weight n k m-x*gain n k m)

/-- Rescaling the small energies preserves the exact vanishing equation. -/
theorem rescale (hn : 1 < n) (s : ℝ) :
    polynomial3 n k m (ρ n*s) =
      (ρ n)^2 * cubic (ρ n) (small n) (gain n k m) (weight n k m) s := by
  rw [polynomial3,cubic]
  linear_combination -(1+ρ n*s) * small_eq hn

/-- A polynomial test vector for the residual. It is regular at zero
and uses no inverse of the physical spectral pencil. -/
def probe (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (n k m : ℕ) (x : ℝ) :=
  (x:ℂ) • partner G w n k m - ((gain n k m*x^2:ℝ):ℂ) • ket w -
    (((1+small n)*ρ n:ℝ):ℂ) • initial V

/-- The residual of this test vector is a multiple of the marked ket. -/
theorem test_vector (h : G.IsSRGWith n k l m) (hk : 0 < k)
    (hb : k+1 < n) (hm : 0 < m) (w : V) (x : ℝ) :
    op (shifted (driven G w n k m) x) (probe G w n k m x) =
      (polynomial3 n k m x:ℂ) • ket w := by
  obtain ⟨h₁,h₂⟩ := shift_identity (n:=n) (by omega) hk hm
  have he := small_eq (n:=n) (by omega)
  have h₀ : op (driven G w n k m) (initial V) = -((ρ n:ℂ) • ket w) :=
    initial_action h w _
  rw [shifted_eval,probe,map_sub,map_sub,map_smul,map_smul,map_smul,
    trial h hk hb hm,column h,h₀,partner]
  have hx : polynomial3 n k m x = x*small n + (1+small n)*(ρ n)^2 -
      x^2*(1+gain n k m*(gammaC2 k n m*k-1)-x*gain n k m) := by
    rw [polynomial3,h₂,he]
    ring
  rw [hx,← h₁]
  push_cast
  module

/-- Necessity on the full graph via the Hermitian test, including
energies which might have come from a nonradial state. -/
theorem required (h : G.IsSRGWith n k l m) (hk : 8 ≤ k)
    (hb : k+1 < n) (hm : 0 < m) {v : EuclideanSpace ℂ V} {x : ℝ}
    (hx : x < 1/4) (hv : op (driven G w n k m) v = (x:ℂ) • v) (hne : v ≠ 0) :
    polynomial3 n k m x = 0 := by
  have hz : v w ≠ 0 := fun e => hne (detect h hk hb hm hx hv e)
  have hh : (driven G w n k m).IsHermitian := generator_hermitian h w _
  have he := test_hermitian (shifted_hermitian hh x) v (probe G w n k m x)
  rw [test_vector h (by omega) hb hm,inner_smul_left,Complex.conj_ofReal,read_at,
    shifted_eval,hv,sub_self,inner_zero_right] at he
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hz)

/-- The two constructed physical modes also satisfy the unscaled
equation. -/
theorem accurate_equation (h : G.IsSRGWith n k l m) (hn : 65536 ≤ n)
    (hk : 8 ≤ k) (hb : k+1 < n) (hm : 0 < m)
    {v : EuclideanSpace ℂ V} (hq : |q| = 1) (hv : accurate G w n k m q s v) :
    ρ n*s ≤ 1/16 ∧ polynomial3 n k m (ρ n*s) = 0 := by
  obtain ⟨hp,hu,_⟩ := small_bounds hn
  have he : s ≤ 2 := by linarith [(abs_le.mp hv.2.2.1).2,le_abs_self q]
  have he' : ρ n*s ≤ 1/16 := by nlinarith
  exact ⟨he',required h hk hb hm (by linarith) hv.2.1
    (norm_pos_iff.mp (by rw [hv.1];norm_num))⟩

end Spectrum

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
