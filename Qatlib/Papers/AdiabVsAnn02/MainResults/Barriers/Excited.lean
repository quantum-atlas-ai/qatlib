/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A codimension-one lower bound for the second variational level

This is an independent estimate of the scalar gap in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {c f g : ℕ → ℝ} {D : Grid}

/-- The two halves account for the whole deficit without losing a
factor of two on either kinetic term. -/
theorem joined (hK : 0 < K) (hh : 0 < h) (hT : H^2 ≤ 4*K*kineticRate)
    (hk : k ≤ m) (hf : f k = 0)
    (hl : ∀ j, j ≤ k → E-c (k-j) ≤ deficit H K h j)
    (hr : ∀ j, j ≤ m-k → E-c (k+j) ≤ deficit H K h j) :
    E*mass₁ m f ≤ weighted m c f+kineticRate/h^2*jumps m f := by
  have ht : (∑ i ∈ range (m+1), (E-c i)*f i^2) = E*mass₁ m f-weighted m c f := by
    simp only [mass₁,weighted,sub_mul,sum_sub_distrib,mul_sum]
  rw [← sub_le_iff_le_add',← ht]
  rw [split_sum (g := fun i => (E-c i)*f i^2) hk (by simp [hf]),split_jumps hk,mul_add]
  exact add_le_add
    (pinned_side (f := fun j => f (k-j)) (c := fun j => c (k-j))
      (by simpa using hf) hK hh hT hl)
    (pinned_side (f := fun j => f (k+j)) (c := fun j => c (k+j))
      (by simpa using hf) hK hh hT hr)

/-- One normalized linear combination of any pair of trials vanishes
at the chosen node. Hence every second-level test obeys the bound. -/
theorem Truncated.test (ht : Truncated a t H K) (hK : 0 < K)
    (hH : 0 ≤ H) (hT : H^2 ≤ 4*K*kineticRate)
    (hc : D.Covers (time a) (shiftBy (time a)) c)
    (htest : D.Tests true c f g u L) (hu : 0 < u) :
    quartic a t+origin a+H ≤ L := by
  obtain ⟨k,hk,hl,hr⟩ := ht.sides hK.le hc
  obtain ⟨x,y,hm,hz⟩ := plane (f k) (g k)
  let F := x • f+y • g
  have hf : F k = 0 := hz
  obtain ⟨hb,hw⟩ := htest x y hm
  have hb' : u ≤ mass₁ D.last F :=
    hb.trans (sub_le_self _ (jumps_nonneg _ _))
  have h₀ : 0 ≤ quartic a t+origin a+H := by
    linarith only [potential_bound a t,hH,sq_nonneg t]
  apply le_of_mul_le_mul_right _ hu
  exact (mul_le_mul_of_nonneg_left hb' h₀).trans
    ((joined hK D.positive hT hk hf hl hr).trans hw)

/-- A truncated quadratic floor at a single well gives a lower bound
for the actual second variational energy, uniform in all trial meshes. -/
theorem Truncated.excited (ht : Truncated a t H K) (hK : 0 < K)
    (hH : 0 ≤ H) (hT : H^2 ≤ 4*K*kineticRate) :
    quartic a t+H ≤ energy true a := by
  rw [energy,le_sub_iff_add_le,add_right_comm]
  refine le_csInf (feasible (shift_high _) _) ?_
  rintro L ⟨D,c,f,g,u,hc,_,_,hu,hh⟩
  exact ht.test hK hH hT hc hh hu

end Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers
