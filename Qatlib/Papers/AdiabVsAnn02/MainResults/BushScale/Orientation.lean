/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact two-component ground direction on the final layer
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

open StrongField (coupling localCost coupling_nonneg form edge_half)
variable {x y c : ℝ} {f v : Site n → ℝ} {z₀ : Fin (n+1)}
  {A B D E F G H : ℕ → ℝ}

/-- Total transverse coefficient of the distinguished bit. -/
def driverScale (n : ℕ) (s : ℝ) := (1-s)*N n

/-- Two-level splitting when every ordinary bit is true. -/
def pairGap (s t : ℝ) := √(s^2+t^2)

/-- Ratio of the false-root amplitude to the true-root amplitude. -/
def turnRatio (s t : ℝ) := t/(s+pairGap s t)

/-- Ground energy in this root pair, omitting the common ordinary shift. -/
def lowest (s t : ℝ) := (s+t-pairGap s t)/2

/-- The physical root strength is half the scaled field. -/
theorem coupling_eq (n : ℕ) (s : ℝ) : coupling n 1 s = driverScale n s/2 := by
  unfold coupling strength drive driverScale N
  ring

/-- The two-level splitting dominates the transverse coefficient. -/
theorem transverse_le (s t : ℝ) : t ≤ pairGap s t := by
  exact (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.trans_le
    (sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg s))))

/-- The two-level splitting dominates the longitudinal coefficient. -/
theorem longitudinal_le (s t : ℝ) : s ≤ pairGap s t := by
  exact (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.trans_le
    (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg t))))

/-- The ratio is between zero and one for positive longitudinal field
and nonnegative transverse field. -/
theorem turn_bounds (hs : 0 < s) (ht : 0 ≤ t) :
    turnRatio s t ∈ Set.Icc (0:ℝ) 1 := by
  have hh := hs.trans_le (longitudinal_le s t)
  refine ⟨div_nonneg ht (by positivity),(div_le_one (by positivity : 0 < s+pairGap s t)).mpr ?_⟩
  exact (transverse_le s t).trans (le_add_of_nonneg_left hs.le)

/-- The smaller eigenvalue is at most the equal superposition energy. -/
theorem lowest_le (s t : ℝ) : lowest s t ≤ s/2 := by
  unfold lowest
  linarith only [transverse_le s t]

/-- Two identities for completing the square in the physical root pair. -/
theorem turn_equations (hs : 0 < s) (t : ℝ) :
    (s+pairGap s t)*turnRatio s t = t ∧
    (s+pairGap s t)*turnRatio s t^2 = pairGap s t-s := by
  have hp := hs.trans_le (longitudinal_le s t)
  have hh : s+pairGap s t ≠ 0 := by positivity
  have ha : (s+pairGap s t)*turnRatio s t = t := mul_div_cancel₀ _ hh
  refine ⟨ha,?_⟩
  apply mul_left_cancel₀ hh
  rw [← mul_assoc,← sq,← mul_pow,ha]
  have he : pairGap s t^2 = s^2+t^2 := sq_sqrt (by positivity)
  linarith only [he]

/-- Exact nonnegative excess above the lowest energy on the final layer. -/
theorem pair_square (n : ℕ) (hs : 0 < s) (x y : ℝ) :
    localCost 1 s (Fin.last n) x y = lowest s (driverScale n s)*(x^2+y^2)+
      (s+pairGap s (driverScale n s))/2*(y-turnRatio s (driverScale n s)*x)^2 := by
  obtain ⟨ha,hb⟩ := turn_equations hs (driverScale n s)
  rw [localCost,coupling_eq,Fin.val_last,lowest]
  linarith only [congrArg (fun a => a*x*y) ha,congrArg (fun a => a*x^2) hb]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
