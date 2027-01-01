/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Statement
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed Hilbert sum for all scales
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}


/-- A single Hilbert direct sum of countably many physical
packet spaces. No choice of input changes this space. -/
abbrev Space := lp (fun _ : ℕ => Ambient) 2

/-- Embed one physical channel isometrically. -/
def channel (n : ℕ) : Ambient →L[ℂ] Space :=
  lp.singleContinuousLinearMap ℂ (fun _ : ℕ => Ambient) 2 n

/-- Project onto one component of the Hilbert sum. -/
def component (n : ℕ) : Space →L[ℂ] Ambient :=
  lp.evalCLM ℂ (fun _ : ℕ => Ambient) 2 n

/-- The norm is unchanged on a single component. -/
theorem channel_norm (n : ℕ) (a : Ambient) : ‖channel n a‖ = ‖a‖ :=
  lp.norm_single (by norm_num) _ _

/-- Projection undoes the embedding. -/
theorem channel_self (n : ℕ) (a : Ambient) : channel n a n = a :=
  lp.single_apply_self _ _ _

/-- The other components are all zero. -/
theorem channel_other (h : m ≠ n) (a : Ambient) : channel n a m = 0 :=
  lp.single_apply_ne _ _ _ h

/-- Every state is the unconditionally convergent sum of its
orthogonal components. -/
theorem expansion (v : Space) : HasSum (fun n => channel n (v n)) v :=
  lp.hasSum_single (by norm_num) v

/-- Apply one specified isometry on every component. -/
def parallel (G : ℕ → Gate Ambient) (v : Space) : Space :=
  ⟨fun n => G n (v n),(lp.memℓp v).mono' (fun n => (G n).norm_map _ |>.le)⟩

/-- Norm conservation for a componentwise action, including
states with infinitely many populated components. -/
theorem parallel_norm (G : ℕ → Gate Ambient) (v : Space) : ‖parallel G v‖ = ‖v‖ :=
  le_antisymm (lp.norm_mono (by norm_num) (fun n => ((G n).norm_map _).le))
    (lp.norm_mono (by norm_num) (fun n => ((G n).norm_map _).ge))

/-- The direct sum of the component unitaries is one unitary
on the whole space, with its inverse acting componentwise. -/
def joint (G : ℕ → Gate Ambient) : Gate Space where
  toFun := parallel G
  invFun := parallel (fun n => (G n).symm)
  left_inv := by intro v;apply lp.ext;funext n; exact (G n).symm_apply_apply (v n)
  right_inv := by intro v;apply lp.ext;funext n; exact (G n).apply_symm_apply (v n)
  map_add' := by intro v w;apply lp.ext;funext n;exact map_add (G n) (v n) (w n)
  map_smul' := by intro c v;apply lp.ext;funext n;exact map_smul (G n) c (v n)
  norm_map' := parallel_norm _

/-- The chosen action seen in one component. -/
theorem joint_apply (G : ℕ → Gate Ambient) (v : Space) (n : ℕ) :
    joint G v n = G n (v n) := rfl

/-- No amplitude is transferred between different channels. -/
theorem joint_channel (G : ℕ → Gate Ambient) (n : ℕ) (v : Ambient) :
    joint G (channel n v) = channel n (G n v) := by
  apply lp.ext
  funext j
  rw [joint_apply]
  by_cases h : j = n
  · rw [h,channel_self,channel_self]
  rw [channel_other h,channel_other h,map_zero]

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
