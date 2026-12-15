/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Init.Data.List.Nat.Range
import Lean.Elab.Tactic.Omega

/-! Normalization of the triangular Fejér weights.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.FiniteCombin.FejerWeights

@[expose] public section

/-- Pair each ramp entry with its complement at the same bandwidth. -/
private theorem ramp_mass (n : Nat) (ks : List Nat) (hk : ∀ k ∈ ks, k ≤ n) :
    ks.sum + (ks.map (fun k => n - k)).sum = ks.length * n := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hfirst := hk k (by simp)
    have htail := ih (fun t ht => hk t (by simp [ht]))
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The unnormalized triangular Fourier weights of the modulated Fejér
detector sum to the square of the bandwidth parameter. -/
theorem fejer_numerator_mass (n : Nat) :
    (List.range n).sum + ((List.range n).map (fun k => n - k)).sum = n * n := by
  have h := ramp_mass n (List.range n) (fun _ hk => Nat.le_of_lt (List.mem_range.mp hk))
  simpa using h

end
end Qatlib.Foundations.FiniteCombin.FejerWeights
