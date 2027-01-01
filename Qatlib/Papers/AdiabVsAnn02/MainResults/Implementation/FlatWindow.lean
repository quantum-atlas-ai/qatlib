/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatRight
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatLeft
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A nonempty interval with a well crossing

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
open scoped Classical
variable {n m k j w a b : ℕ} {s t x y z r E C ε : ℝ}
variable {v u : Fin (n+1) → ℝ}

namespace Profiles



/-- The dyadic width dominates the fixed cubic used in the field estimate. -/
theorem dominates (hk : 6 ≤ k) : 512*((k:ℝ)+2)^3 ≤ span k := by
  have he : k+2 ≤ (2:ℕ)^(k+1) := by
    have h := Nat.lt_two_pow_self (n:=k+1)
    omega
  have hh : 512*(k+2)^3 ≤ span k := by
    apply (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left he 3)).trans
    rw [show (512:ℕ) = 2^9 by decide,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  exact_mod_cast hh

/-- Explicit numerical bounds solely in terms of the branch index. -/
theorem field_bounds (hk : 6 ≤ k) : 0 < ratio k ∧ ratio k < 1 ∧
    stop k*√(width k:ℝ)*ratio k ≤ 1 := by
  have h := dominates hk
  have ha : (0:ℝ) < span k := by exact_mod_cast (range k).1
  have h₁ : (4:ℝ) < span k := by
    have he := one_le_pow₀ (n:=3) (show 1 ≤ (k:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) k])
    linarith
  have hr : 0 < ratio k := by unfold ratio;positivity
  refine ⟨hr,(div_lt_one ha).mpr h₁,?_⟩
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),one_pow]
  unfold width point ratio stop
  push_cast
  field_simp
  nlinarith

/-- Some nonnegative field below the test value gives equal ground amplitudes
at the wells. This is the actual discrete problem. -/
theorem equal_peaks (hk : 6 ≤ k) :
    ∃ s ∈ Set.Icc (0:ℝ) (stop k), ∃ i : Fin (width k+1), i.val = point k ∧
      ∀ v, Ground (chain (width k) s) v → |v 0| = |v i| := by
  obtain ⟨_,hm,hn⟩ := range k
  let i : Fin (width k+1) := ⟨point k,by omega⟩
  have hp : 0 < width k := by omega
  have hh : 0 ≤ stop k := by unfold stop;positivity
  have hl : 2 ≤ i.val := hm
  have h := field_bounds hk
  obtain ⟨s,hs,he⟩ := balance hp hh (initial hp hh i (by omega))
    (terminal hp (notch_at k) hl hh (field_eq k).le h.2.1 h.2.2 (right_energy k))
  exact ⟨s,hs,i,rfl,he⟩

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
