/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.PeakPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weight product estimates along paths between arbitrary physical vertices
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

/-- Squared product of endpoint amplitudes compared to the product on every
crossed link, with a polynomial cost. -/
def Crossing (n : ℕ) (X : Shape) (m : ℕ) :=
  ∀ a b i j k, i ≤ k → k < j → j ≤ n →
    (X a i*X b j)^2 ≤ N n^m*(X 1 k*X 1 (k+1))

private theorem square_product (ha : 0 ≤ a) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (he : a ≤ N n^m*u) (hu : 0 ≤ u) (ht : u ≤ N n^3*v) :
    (a*b)^2 ≤ N n^(m*2+3)*(u*v) := by
  have hh := (mul_le_of_le_one_right ha hb.2).trans he
  apply (pow_le_pow_left₀ (mul_nonneg ha hb.1) hh 2).trans
  rw [mul_pow,← pow_mul,pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (size_pos n).le _)
  linarith only [mul_le_mul_of_nonneg_left ht hu]

/-- From a comparison of peaks to the physical product bound at every crossed link. -/
theorem Band.crossing (g : Band n s X) (hm : 0 < m) (hd : M ≤ m)
    (hM : M+M*m < chooseTwo m) (h : PeakControl n s X M) :
    Crossing n X ((5+3*m)*2+3) := by
  intro a b i j k hi hj hn
  have hk := hj.trans_le hn
  rcases g.one_side hk hm hd hM h with hl|hr
  · exact square_product (g.pos _ _).le ⟨(g.pos _ _).le,g.unit hn b⟩ (hl a i hi)
      (g.pos _ _).le (g.step hk 1).1
  rw [mul_comm (X a i),mul_comm (X 1 k)]
  exact square_product (g.pos _ _).le ⟨(g.pos _ _).le,g.unit (hi.trans hk.le) a⟩ (hr b j hj hn)
    (g.pos _ _).le (g.step hk 1).2

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
