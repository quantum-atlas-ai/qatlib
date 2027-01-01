/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A moving test strength and the second well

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



/-- End of the interval on which the two wells exchange dominance. -/
def stop (k : ℕ) := 4*((k:ℝ)+2)

/-- A common contraction factor for every high row on the interval. -/
def ratio (k : ℕ) : ℝ := 4/(span k:ℝ)

/-- The chosen terminal field gives an exact relation between width and contraction. -/
theorem field_eq (k : ℕ) : 2*stop k = (width k:ℝ)*ratio k := by
  have hs : (0:ℝ) < span k := by exact_mod_cast (range k).1
  unfold stop width point ratio
  push_cast
  field_simp

/-- A low site before half weight has a left hopping coefficient at least its weight. -/
theorem large_edge (hm : 0 < m) (hn : 2*m ≤ n) : (m:ℝ) ≤ edge n (m-1) := by
  have he : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by rw [Nat.cast_sub hm,Nat.cast_one]
  have h₁ : 2*(m:ℝ) ≤ n := by exact_mod_cast hn
  rw [edge,he,sub_add_cancel]
  apply le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Despite its unit diagonal cost, the second well already admits energies
below −1 at the terminal strength. -/
theorem right_energy (k : ℕ) (v : Fin (width k+1) → ℝ)
    (hv : Ground (chain (width k) (stop k)) v) : mean v (chain (width k) (stop k)) < -1 := by
  obtain ⟨_,hm,hn⟩ := range k
  let i : Fin (width k) := ⟨point k-1,by omega⟩
  refine below i ?_ ?_ ?_ hv
  · apply ceiling (by omega)
    rw [notch_at]
    exact Nat.sub_le _ _
  · rw [show i.val+1 = point k by dsimp [i];omega,cost_one]
  · change 4*(width k:ℝ) ≤ stop k*edge (width k) (point k-1)
    have hp : 0 ≤ stop k := by unfold stop;positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (large_edge (by omega) hn) hp)
    unfold stop width
    push_cast
    exact le_of_eq (by ring)

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
