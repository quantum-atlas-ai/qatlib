/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite row comparisons for both localized trial vectors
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

/-- A dimensionless upper bound on a trial row. -/
def RowCap (n j : ℕ) (s E d M : ℝ) (c : Fin 2) (i : ℕ) :=
  let q := rel j (radius n d) i
  (site n i s c-E)/d*bump q+kinetic n i s d q c ≤ M*bump q

/-- The central differences at an interior row include both zero endpoints. -/
theorem envelope_difference (hp : 0 < p) (hl : p ≤ j) (hi : i ∈ Set.Ioo (j-p) (j+p))
    (a b : ℝ) :
    a*(envelope j p i-envelope j p (i-1))+b*(envelope j p i-envelope j p (i+1)) =
      (a+b)*(1/p:ℝ)^2*evenPart (rel j p i) (1/p)+
      (a-b)*(1/p:ℝ)*oddPart (rel j p i) (1/p) := by
  obtain ⟨h₁,h₂⟩ := hi
  rw [envelope_eq hp hl ⟨h₁.le,h₂.le⟩,
    envelope_eq hp hl (show i-1 ∈ Set.Icc (j-p) (j+p) from ⟨by omega,by omega⟩),
    envelope_eq hp hl (show i+1 ∈ Set.Icc (j-p) (j+p) from ⟨by omega,h₂⟩)]
  have he : rel j p (i-1) = rel j p i-1/p := by
    rw [rel,rel,Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]
    ring
  have hf : rel j p (i+1) = rel j p i+1/p := by
    rw [rel,rel,Nat.cast_add,Nat.cast_one]
    ring
  rw [he,hf,bump_identity]

/-- A row cap bounds the exact unscaled matrix action on the trial. -/
theorem RowCap.action (h : RowCap n j s E d M c₀ i) (hd : 0 < d) (hs : s < 1)
    (hp : 0 < radius n d) (hl : radius n d ≤ j)
    (hi : i ∈ Set.Ioo (j-radius n d) (j+radius n d)) (hn : i ≤ n) :
    (bushHLam n 1 s *ᵥ localized n s j (radius n d)) (c₀,⟨i,by omega⟩) ≤
    (E+M*d)*localized n s j (radius n d) (c₀,⟨i,by omega⟩) := by
  let f := envelope j (radius n d)
  have he : d*kinetic n i s d (rel j (radius n d) i) c₀ =
      leftHop n i s c₀*(f i-f (i-1))+rightHop n i s c₀*(f i-f (i+1)) := by
    have hx := size_pos n
    have hv : 0 < (radius n d:ℝ) := by positivity
    rw [kinetic]
    unfold f
    rw [envelope_difference hp hl hi]
    field_simp
  have hh := mul_le_mul_of_nonneg_left h hd.le
  rw [mul_add,← mul_assoc d,mul_div_cancel₀ _ hd.ne',he,← envelope_eq hp hl
    (Set.Ioo_subset_Icc_self hi)] at hh
  change (bushHLam n 1 s *ᵥ trial n s f) _ ≤ (E+M*d)*(axis n i s c₀*f i)
  rw [trial_action hs c₀ hn,mul_left_comm (E+M*d)]
  apply mul_le_mul_of_nonneg_left _ (axis_pos n i hs _).le
  unfold f at *
  linarith only [hh]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
