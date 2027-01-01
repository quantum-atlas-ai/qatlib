/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Steps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Iteration of the physical step comparisons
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

variable {m p : ℕ}

/-- Composition of two size-power comparisons. -/
theorem power_comp (ha : a ≤ N n^m*b) (hb : b ≤ N n^p*d) : a ≤ N n^(m+p)*d := by
  rw [pow_add,mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left hb (pow_nonneg (size_pos _).le _))

/-- Increasing the degree of a size bound. -/
theorem power_weaken (ha : a ≤ N n^m*b) (hb : 0 ≤ b) (h : m ≤ p) : a ≤ N n^p*b :=
  ha.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_size _) h) hb)

/-- The transverse links are uniformly bounded below by the inverse size. -/
theorem Regular.leaf (h : Regular n s) (hi : i < n) : 1 ≤ N n*(BushGap.drive s*edge n i) := by
  rw [← mul_assoc]
  exact one_le_mul_of_one_le_of_one_le h.drive (edge_range hi).1

/-- A three-power cost suffices for moving by one ordinary layer in either direction. -/
theorem Band.step (h : Band n s X) (hi : i < n) (b : Fin 2) :
    X b i ≤ N n^3*X b (i+1) ∧ X b (i+1) ≤ N n^3*X b i := by
  have hh {u v : ℝ} (hu : 0 ≤ u) (he : BushGap.drive s*edge n i*u ≤ N n^2*v) :
      u ≤ N n^3*v := by
    have hp := le_mul_of_one_le_left hu (h.path.leaf hi)
    linarith only [hp,mul_le_mul_of_nonneg_left he (size_pos n).le]
  have ht := (h.contributions (show i+1 ≤ n from hi) b).2.1
  rw [prev_next,Nat.add_sub_cancel] at ht
  exact ⟨hh (h.pos b i).le ht,hh (h.pos b (i+1)).le (h.contributions hi.le b).2.2⟩

/-- A bounded number of steps costs a bounded number of powers. -/
theorem Band.walk (h : Band n s X) (hij : i ≤ j) (hj : j ≤ n) (b : Fin 2) :
    X b i ≤ N n^(3*(j-i))*X b j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show 3*(k+1-i) = 3*(k-i)+3 by omega]
    exact power_comp (ih (by omega)) (h.step hj b).1

/-- Comparing different branches after the moving normalization. -/
theorem Band.switch (h : Band n s X) (hi : i ≤ n) (a b : Fin 2) :
    amplitude n s X a i ≤ N n^4*amplitude n s X b i := by
  have he := h.compare hi a
  have hf := h.compare hi b
  have hl : amplitude n s X a i ≤ N n^1*X a i := by simpa using he.2
  have hr : X b i ≤ N n^1*amplitude n s X b i := by simpa using hf.1
  exact power_comp (power_comp hl (h.root_step hi a b)) hr

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
