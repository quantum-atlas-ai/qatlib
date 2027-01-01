/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite iteration through the barrier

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



/-- A site j steps inside the interval from zero to m carries at most rʲ
amplitude. The proof uses only the eigenvalue equation and normalization. -/
theorem decay (hn : 0 < n) (hm : notch n = m) (ht : 0 ≤ t) (hr : 2*t ≤ n*r) (hp : 0 ≤ r)
    (hv : Ground (chain n t) v) (he : chain n t *ᵥ v = mean v (chain n t) • v)
    (j : ℕ) (i : Fin (n+1)) (hi : j ≤ i.val) (hj : i.val+j ≤ m) :
    |v i| ≤ r^j := by
  induction j generalizing i with
  | zero => simpa using component_bound hv.1 i
  | succ j ih =>
    rw [pow_succ']
    apply contract hn ht hr he (energy_nonpos hv) i (by omega) (by omega) (by positivity)
    intro l hl
    exact ih l (by omega) (by omega)

/-- No high site can realize a positive maximum when the contraction is strict. -/
theorem peak (hn : 0 < n) {l : Fin (n+1)} (hl : notch n = l.val)
    (ht : 0 ≤ t) (hr : 2*t ≤ n*r) (hb : r < 1)
    (hv : Ground (chain n t) v) (he : chain n t *ᵥ v = mean v (chain n t) • v)
    (h : |v l| ≤ |v 0|) (i : Fin (n+1)) : |v i| ≤ |v 0| := by
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (Fin (n+1))) (fun w => |v w|) univ_nonempty
  apply (hj i (mem_univ _)).trans
  change |v j| ≤ |v 0|
  by_cases a : j = 0
  · exact a ▸ le_rfl
  by_cases b : j = l
  · rwa [b]
  have hh := contract hn ht hr he (energy_nonpos hv) j (fun hj => a (Fin.ext hj))
    (by rw [hl];exact fun e => b (Fin.ext e)) (abs_nonneg (v j))
    (fun i _ => hj i (mem_univ _))
  nlinarith [abs_nonneg (v j),abs_nonneg (v 0)]

/-- A peak is large enough for the signed Rayleigh test. -/
theorem peak_weight (hv : Ground (chain n t) v) (h : ∀ i, |v i| ≤ |v 0|) :
    1 ≤ ((n:ℝ)+1)*(v 0)^2 := by
  have he : ∑ i, (v i)^2 ≤ ∑ _i : Fin (n+1), (v 0)^2 := by
    apply sum_le_sum
    intro i _
    simpa using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  simpa [hv.1] using he

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
