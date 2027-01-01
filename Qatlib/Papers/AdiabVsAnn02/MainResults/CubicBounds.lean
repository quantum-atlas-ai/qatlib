/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingKinetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Diagonal estimates for the symmetric triple cost

The cost is comparable to n² times the Hamming weight everywhere
on the chain. Together with elementary variational comparisons,
these bounds keep track of the approaching diagonal endpoint.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Coherent Finset
variable {n q w : ℕ} {s : ℝ} {x : Fin (n+1) → ℝ}

/-- The field multiplying the transverse operator at parameter s. -/
def field (n : ℕ) (s : ℝ) := (1-s)*(Nat.choose (n-1) 2:ℝ)

/-- A fixed coefficient controlling forward growth at a given q. -/
def ratioCost (q : ℕ) := 100*((q:ℝ)+3)

/-- The coarse growth coefficient is at least one. -/
theorem ratioCost_one (q : ℕ) : 1 ≤ ratioCost q := by
  unfold ratioCost
  linarith [Nat.cast_nonneg (α := ℝ) q]

/-- The transverse coefficient is positive before the endpoint. -/
theorem field_lower (hn : 4 ≤ n) (hs : s < 1) : 0 < 1-s ∧ 1-s ≤ field n s := by
  have hh : 1 ≤ (Nat.choose (n-1) 2:ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n-1)
  exact ⟨sub_pos.mpr hs,le_mul_of_one_le_right (sub_nonneg.mpr hs.le) hh⟩

/-- Uniform lower estimate on the triple cost, including the last
two layers where a leading-term comparison alone is insufficient. -/
theorem cubic_lower (hn : 4 ≤ n) (hq : 3 ≤ q) (hw : w ≤ n) :
    (n:ℝ)^2*w/24 ≤ cost13 q n w := by
  rcases Nat.eq_zero_or_pos w with h|h
  · simp [h,cost13_zero]
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast h
  have ha : (n:ℝ)^2/24 ≤ ((n:ℝ)-1)*(n-2:ℝ)/6 := by
    nlinarith [sq_nonneg ((n:ℝ)-4)]
  have hb : 0 ≤ (w:ℝ)*((n:ℝ)-w)*
      ((3*(q:ℝ)-1)*((n:ℝ)-w-1)+((w:ℝ)-1)) := by
    rcases hw.eq_or_lt with rfl|hl
    · simp
    have ht : (w:ℝ)+1 ≤ n := by exact_mod_cast hl
    have h₁ : 0 ≤ (n:ℝ)-w := by linarith
    have h₂ : 0 ≤ (n:ℝ)-w-1 := by linarith
    have h₃ : 0 ≤ 3*(q:ℝ)-1 := by linarith
    have h₄ : 0 ≤ (w:ℝ)-1 := by linarith
    positivity
  unfold cost13
  linarith only [hb,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg w)]

/-- A matching coarse upper estimate with an explicit q-dependent
coefficient and the same linear behavior near weight zero. -/
theorem cubic_upper (q : ℕ) (hw : w ≤ n) :
    cost13 q n w ≤ ((q:ℝ)+2)*(n:ℝ)^2*w := by
  rcases Nat.eq_zero_or_pos w with h|h
  · simp [h,cost13_zero]
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast h
  have ha : (w:ℝ) ≤ n := by exact_mod_cast hw
  have hv : 0 ≤ (n:ℝ)-w := sub_nonneg.mpr ha
  have hu : (n:ℝ)-w ≤ n := sub_le_self _ (by positivity)
  have hb : 0 ≤ (w:ℝ)-1 := by linarith
  have hc : (w:ℝ)-1 ≤ n := by linarith
  have h₁ : ((n:ℝ)-w)*((n:ℝ)-w-1) ≤ (n:ℝ)^2 := by
    linarith [pow_le_pow_left₀ hv hu 2]
  have h₂ : ((w:ℝ)-1)*((n:ℝ)-w) ≤ (n:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul hc hu hv (Nat.cast_nonneg _)
  have h₃ : ((w:ℝ)-1)*((w:ℝ)-2) ≤ (n:ℝ)^2 := by
    linarith [pow_le_pow_left₀ hb hc 2]
  unfold cost13
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (q:ℝ)*w),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg w),
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg w),
    show 0 ≤ (q:ℝ)*(n:ℝ)^2*w by positivity,show 0 ≤ (n:ℝ)^2*w by positivity]

/-- The weight-zero trial bounds the ground energy from above. -/
theorem energy_upper (hx : Ground (symH q n s) x) :
    mean x (symH q n s) ≤ field n s*((n:ℝ)/2) := by
  let y : Fin (n+1) → ℝ := Pi.single 0 1
  have hy : ∑ i, (y i)^2 = 1 := by simp [y,Pi.single_apply]
  apply (hx.2 y hy).trans_eq
  change y ⬝ᵥ (symH q n s *ᵥ y) = _
  simp [y,single_dotProduct,symH,spinH0,unitDriver,spinSx,symHP,field,cost13_zero,mul_assoc]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
