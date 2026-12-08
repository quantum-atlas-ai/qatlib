/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.YepezCovariant.LatticeStep.GridConditions
public import Qatlib.Papers.YepezCovariant.LatticeStep.ModeRotations
import Mathlib.Tactic

/-!
# Continuum limit at a constructed grid of one Fourier mode

[YepezCovariant2011], Eqs. (9), (17a)–(17b), and (21b). Fix a positive
longitudinal momentum and a physical duration. For n steps the principal
spatial cell gives both finite matching conditions once n is large
enough. The actual nth power then converges to the Dirac propagator.
-/

@[expose] public section

namespace Qatlib.Papers.YepezCovariant

open Qatlib.Papers.YepezCovariant Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology

/-- At fixed positive momentum and on-shell energy, the explicitly
chosen spatial cells yield convergence over fixed positive physical time
without assuming the finite matching equations. -/
theorem principal_cell_limit {p m E T : ℝ} (hp : 0 < p) (hE : 0 < E) (hT : 0 < T)
    (hon : E ^ 2 = p ^ 2 + m ^ 2) :
    Tendsto (fun n : ℕ => (streamMode (principalCell p m (T/n)*p) *
      collideMode (principalCell p m (T/n)*p) (m*(T/n))) ^ n) atTop
      (𝓝 (NormedSpace.exp (T • diracGenerator p m))) := by
  apply matched_mode_limit hE hT hon (fun n => principalCell p m (T/n))
  have hsmall := (tendsto_const_div_atTop_nhds_zero_nat (E*T)).eventually
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hsmall, eventually_gt_atTop 0] with n hn hn₀
  have het : |E*(T/n)| ≤ 1 := by
    rw [← mul_div_assoc]
    exact abs_le.mpr ⟨hn.1.le, hn.2.le⟩
  exact ⟨het, (single_mode_cell hp (div_pos hT (by exact_mod_cast hn₀)) hon het).2⟩

end Qatlib.Papers.YepezCovariant
