/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.RootChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Combining amplitude and coefficient comparisons
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
variable {X Y : Shape} {x y₀ : Site n → ℝ}

private theorem charge {q K u v w x : ℝ} (hK : 0 ≤ K)
    (hu : 0 ≤ u) (hx : 0 ≤ x)
    (ht : q ≤ K*u) (ha : x ≤ r*v) (hb : x ≤ r*w) :
    q*x^2 ≤ K*r^2*(u*v*w) := by
  rw [sq x]
  exact (mul_le_mul ht (mul_le_mul ha hb hx (hx.trans ha)) (mul_nonneg hx hx)
    (mul_nonneg hK hu)).trans_eq (by ring)

/-- A coefficient comparison and transfer up to the pin give the full
set of weighted path bounds. -/
theorem path_charges {q K : ℝ} (h : Band n s X) (hij : i ≤ j)
    (hr : 1 ≤ r) (hK : 0 ≤ K)
    (hx : ∀ l, i ≤ l → l ≤ j → X c₀ i ≤ r*X 1 l)
    (ht : q ≤ K*rootHop n s)
    (he : ∀ k, i ≤ k → k < j → q ≤ K*(drive s*edge n k)) :
    Charges n s X i j c₀ q (K*r^2) := by
  constructor
  · intro hh
    subst c₀
    exact charge hK (zero_le_one.trans h.path.root)
      (h.pos _ _).le ht (hx i le_rfl hij) (le_mul_of_one_le_left (h.pos _ _).le hr)
  intro k hi hj
  have hp := mul_nonneg (show 0 ≤ drive s from (half_pos (sub_pos.mpr h.path.time.2)).le)
    (show 0 ≤ edge n k from sqrt_nonneg _)
  exact charge hK hp (h.pos _ _).le (he k hi hj)
    (hx k hi hj.le) (hx (k+1) (hi.trans (Nat.le_succ _)) hj)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
