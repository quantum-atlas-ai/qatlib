/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChainBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite exclusion estimate near both edges of the spectral band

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
variable {u₀ : ℕ → ℝ} {κ : ℝ}

/-- The invariant bounds the change of absolute amplitude even
when the two signs alternate. -/
theorem Chain.increment (h : Chain u₀ m η E) (hk : 0 ≤ κ) (he : |E| ≤ 2+κ)
    (hr : r < m) :
    (|u₀ (r+1)|-|u₀ r|)^2 ≤ invariant u₀ E r + 4*κ := by
  have hu := mul_le_mul_of_nonneg_right he (abs_nonneg (u₀ r*u₀ (r+1)))
  rw [← abs_mul,abs_mul (u₀ r)] at hu
  have hv : |u₀ r| * |u₀ (r+1)| ≤ 4 :=
    (mul_le_mul (h.bound _ hr.le) (h.bound _ hr) (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  rw [sub_sq,sq_abs,sq_abs,invariant]
  linarith [(abs_le.mp hu).2,mul_le_mul_of_nonneg_left hv hk]

/-- When successive amplitudes vary by at most δ, a large root
forces an entire interval of nonnegligible coordinates. -/
theorem Chain.cannot_persist (h : Chain u₀ m η E) (hl : L ≤ m) (hd : 0 ≤ δ)
    (hc : 0 < c) (h0 : c ≤ u₀ 0) (hs : L*δ ≤ c/2) (hb : 4 < L*(c/2)^2)
    (hv : ∀ r < m, (|u₀ (r+1)|-|u₀ r|)^2 ≤ δ^2) : False := by
  have ht (r : ℕ) (hr : r ≤ m) : c-r*δ ≤ |u₀ r| := by
    induction r with
    | zero => simpa using h0.trans (le_abs_self _)
    | succ j ih =>
      have he := (sq_le_sq₀ (abs_nonneg _) hd).mp
        (show (abs (|u₀ (j+1)|-|u₀ j|))^2 ≤ δ^2 by rw [sq_abs]; exact hv j hr)
      rw [Nat.cast_succ]
      linarith [ih (by omega),(abs_le.mp he).1]
  have hx (r : ℕ) (hr : r ∈ Finset.range L) : (c/2)^2 ≤ u₀ r^2 := by
    have hr' := (Finset.mem_range.mp hr).le
    rw [← sq_abs (u₀ r)]
    exact pow_le_pow_left₀ (by positivity) (by
      linarith [ht r (hr'.trans hl),mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr') hd]) 2
  have hu := (Finset.sum_le_sum hx).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show L ≤ m+1 by omega))
      (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hu
  exact hb.not_ge (hu.trans h.total)

/-- A quantitative finite band exclusion under a small tolerance budget. -/
theorem Chain.outside (h : Chain u₀ m η E) (ha : 0 ≤ η)
    (hl : L ≤ m) (hd : 0 ≤ δ) (hc : 0 < c) (h0 : c ≤ u₀ 0)
    (hs : L*δ ≤ c/2) (hb : 4 < L*(c/2)^2) (hk : 0 ≤ κ) (hu : κ ≤ 1)
    (ht : 24/m+64*η*m+4*κ ≤ δ^2) : 2+κ < |E| := by
  by_contra! he
  refine h.cannot_persist hl hd hc h0 hs hb (fun j hj => ?_)
  exact (h.increment hk he hj).trans
    ((add_le_add_left (h.low ha (by linarith) hj) _).trans ht)

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
