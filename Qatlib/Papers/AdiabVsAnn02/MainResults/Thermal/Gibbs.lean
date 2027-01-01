/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal.Layers
public import Qatlib.Papers.AdiabVsAnn02.MainResults.WeightBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The exact Gibbs probability law on bit strings

The temperature convention is Eq. (31) of [FarhiGoldstoneGutmann2002].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal

open Finset Filter Real
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {l s w : ℝ}

open Annealing
open scoped Classical

/-- The physical mass of an individual string. -/
def gibbs (a : ℝ) (z : Bits n) :=
  exp (-cost13 3 n (hammingWeight z)/bath a n)/partition a n

/-- Regroup a weighted observable by its Hamming layers. -/
theorem grouped (a : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    ∑ z : Bits n, gibbs a z*f (hammingWeight z) =
      ∑ i ∈ range (n+1), share a n i*f i := by
  let g (i : Fin (n+1)) :=
    exp (-cost13 3 n i.val/bath a n)/partition a n*f i.val
  have hh := WeightSector.grouped g
  refine hh.trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  unfold share weight boltzmannWeight g
  ring

/-- Equation (28) follows from the normalized distribution on the
actual string space. -/
theorem layer_mass (a : ℝ) (hi : i ≤ n) :
    ∑ z : Bits n, gibbs a z*Barrier.mark i z = share a n i := by
  have he := grouped a n (fun j => if j=i then 1 else 0)
  simpa [Barrier.mark,← ite_mul,mem_range,Nat.lt_succ_of_le hi] using he

/-- The Gibbs law on individual strings sums to one. -/
theorem gibbs_total (a : ℝ) (n : ℕ) : ∑ z : Bits n, gibbs a z = 1 := by
  simpa [normalized] using grouped a n (fun _ => 1)

/-- The mass used for concentration equals that of the corresponding
string event, including every multiplicity. -/
theorem gibbs_event (a : ℝ) (n : ℕ) (S : Set ℝ) :
    ∑ z : Bits n, gibbs a z*(if fraction n (hammingWeight z) ∈ S then 1 else 0) =
      mass a n S := by
  simpa only [mass,mul_ite,mul_one,mul_zero] using
    grouped a n (fun i => if fraction n i ∈ S then 1 else 0)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Thermal
