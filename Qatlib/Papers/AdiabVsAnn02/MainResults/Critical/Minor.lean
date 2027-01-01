/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Jumps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform control of every two-site minor from the cut estimates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open StrongField (clip)

variable {X Y : Shape} {E : ℝ} {c : Fin 2}
variable {m : ℕ} {M : ℝ}

private theorem three_jumps {a b c d e r : ℝ}
    (h₁ : (a*(b-c))^2 ≤ r) (h₂ : (a*(c-d))^2 ≤ r) (h₃ : (a*(e-d))^2 ≤ r) :
    (a*(b-e))^2 ≤ 9*r := by
  linarith only [h₁,h₂,h₃,sq_nonneg (a*(b-c)-a*(c-d)),sq_nonneg (a*(b-c)+a*(e-d)),
    sq_nonneg (a*(c-d)+a*(e-d))]

/-- A two-row determinant is bounded by the sum of the three path sections. -/
theorem Rival.minor (h : Rival n s X Y) (hc : Crossing n X m)
    (a b : Fin 2) (hij : i ≤ j) (hj : j ≤ n) :
    (Y a i*X b j-X a i*Y b j)^2 ≤ 9*(N n^(m+3)*(2*bushLamGapAt n 1 s)) := by
  have hx := h.band.pos a i
  have hy := h.band.pos b j
  have hu := hij.trans hj
  have he : Y a i*X b j-X a i*Y b j = X a i*X b j*(quotient X Y a i-quotient X Y b j) := by
    unfold quotient
    field_simp
  rw [he]
  have hp := h.nonneg
  have hr := h.root_jump b hj ⟨hx.le,h.band.unit hu a⟩
  rw [mul_comm (X b j)] at hr
  exact three_jumps (power_weaken (h.root_jump a hu ⟨hy.le,h.band.unit hj b⟩)
    (by positivity) (by omega)) (h.segment hc a b hij hj) (power_weaken hr (by positivity) (by omega))

/-- A uniform physical bound, with no order required on the vertices. -/
theorem Rival.minor_all (h : Rival n s X Y) (hc : Crossing n X m) (z w : Site n) :
    (restrict n Y z*restrict n X w-restrict n X z*restrict n Y w)^2 ≤
      9*(N n^(m+3)*(2*bushLamGapAt n 1 s)) := by
  rcases z with ⟨a,i⟩
  rcases w with ⟨b,j⟩
  rcases le_total i.val j.val with hi|hi
  · exact h.minor hc a b hi (Nat.le_of_lt_succ j.isLt)
  rw [sub_sq_comm,mul_comm (restrict n X _),mul_comm (restrict n Y (a,i))]
  exact h.minor hc b a hi (Nat.le_of_lt_succ i.isLt)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
