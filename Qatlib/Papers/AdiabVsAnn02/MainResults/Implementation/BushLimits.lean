/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushReturn
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushTransfer
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Both ordered eigenvalues of the displaced spin converge to the scalar levels

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
variable {D : Grid} {w : ℕ → ℝ}

/-- A sublevel below the exact scalar value cannot contain arbitrarily
large translated spins along the chosen ultrafilter. -/
theorem spin_lower (hU : (U : Filter ℕ) ≤ atTop) (ha : Band a) (hh : E < energy q a) :
    ∀ᶠ n in U, ∀ P : Doublet n a, E < P.val q := by
  by_contra hn
  have hb : ∀ᶠ n in U, ∃ P : Doublet n a, P.val q ≤ E := by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with n h
    push Not at h
    exact h
  rw [Hermite.energy,lt_sub_iff_add_lt] at hh
  let A := E+origin a
  let f (ε : ℝ) := loss ε*A/(1-2*ε*A)
  have hc : ContinuousAt f 0 := by
    unfold f loss;fun_prop (disch := norm_num)
  have ht := hc.tendsto
  rw [show f 0 = A by simp [f,loss]] at ht
  have hu : Continuous (fun ε : ℝ => 1-2*ε*A) := by fun_prop
  have hm := (hu.tendsto 0).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1-2*0*A))
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨_,hε,hv,hl⟩ := (hp.and ((hm.and (ht.eventually
    (gt_mem_nhds hh))).filter_mono nhdsWithin_le_nhds)).exists
  exact not_le_of_gt hl (scalar_le (forward_candidate hU ha hε hv hb))

/-- An upper estimate uniform in the choice of the finite eigenvectors. -/
theorem spin_upper_atTop (ha : Band a) (hh : energy q a < E) :
    ∀ᶠ n in atTop, ∀ P : Doublet n a, P.val q < E :=
  ActionRate.all_limits fun _ hU => spin_upper hU ha hh

/-- The corresponding lower estimate. -/
theorem spin_lower_atTop (ha : Band a) (hh : E < energy q a) :
    ∀ᶠ n in atTop, ∀ P : Doublet n a, E < P.val q :=
  ActionRate.all_limits fun _ hU => spin_lower hU ha hh

/-- Convergence is independent of the rounding of the diverging auxiliary sizes. -/
theorem spin_limit (hI : Tendsto I atTop atTop) (P : ∀ n, Doublet (I n) a)
    (ha : Band a) (q : Bool) : Tendsto (fun n => (P n).val q) atTop (𝓝 (energy q a)) := by
  apply tendsto_order.2
  constructor
  · intro E hE
    exact (hI.eventually (spin_lower_atTop ha hE)).mono fun n h => h (P n)
  intro E hE
  exact (hI.eventually (spin_upper_atTop ha hE)).mono fun n h => h (P n)

/-- In particular the finite spin splittings converge to the unshifted scalar gap. -/
theorem delta_limit (hI : Tendsto I atTop atTop) (P : ∀ n, Doublet (I n) a)
    (ha : Band a) : Tendsto (fun n => delta (P n)) atTop (𝓝 (Hermite.separation a)) :=
  (spin_limit hI P ha true).sub (spin_limit hI P ha false)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
