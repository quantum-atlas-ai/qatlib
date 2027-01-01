/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatEntries
public import Qatlib.Papers.AdiabVsAnn02.MainResults.OrderedRigidity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuous dependence of the ground probability law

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

open Set

/-- The energy is jointly continuous in field and trial vector. -/
theorem energy_continuous (v : ℝ × (Fin (n+1) → ℝ) → Fin (n+1) → ℝ)
    (hv : Continuous v) : Continuous (fun p => mean (v p) (chain n p.1)) := by
  simp only [mean,mulVec,dotProduct,chain,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

/-- Compactness of the normalized minimizing pairs on a bounded strength interval. -/
theorem compact (n : ℕ) (t : ℝ) : IsCompact
    {p : ℝ × (Fin (n+1) → ℝ) | p.1 ∈ Icc (0:ℝ) t ∧ Ground (chain n p.1) p.2} := by
  have h : IsClosed {p : ℝ × (Fin (n+1) → ℝ) | Ground (chain n p.1) p.2} := by
    simp only [Ground,ofPred_and,ofPred_forall]
    refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const) ?_
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (energy_continuous _ continuous_snd) (energy_continuous _ continuous_const)
  have hc : IsCompact (Icc (0:ℝ) t ×ˢ Icc (fun _ : Fin (n+1) => (-1:ℝ)) (fun _ => 1)) :=
    isCompact_Icc.prod isCompact_Icc
  refine hc.of_isClosed_subset ((isClosed_Icc.preimage continuous_fst).inter h) ?_
  intro p hp
  exact ⟨hp.1,fun i => (abs_le.mp (component_bound hp.2.1 i)).1,
    fun i => (abs_le.mp (component_bound hp.2.1 i)).2⟩

/-- Field parameters allowing a trial statistic with a specified weak sign. -/
def side (t : ℝ) (f : (Fin (n+1) → ℝ) → ℝ) :=
  {s : ℝ | s ∈ Icc (0:ℝ) t ∧ ∃ v, Ground (chain n s) v ∧ f v ≤ 0}

/-- A sign change cannot be lost in the limit. -/
theorem closed (t : ℝ) {f : (Fin (n+1) → ℝ) → ℝ} (hf : Continuous f) :
    IsClosed (side t f) := by
  let K := {p : ℝ × (Fin (n+1) → ℝ) | p.1 ∈ Icc (0:ℝ) t ∧ Ground (chain n p.1) p.2}
  have he : side t f = Prod.fst '' (K ∩ {p | f p.2 ≤ 0}) := by
    ext s
    constructor
    · rintro ⟨hs,v,hv,hv'⟩
      exact ⟨(s,v),⟨⟨hs,hv⟩,hv'⟩,rfl⟩
    · rintro ⟨⟨s,v⟩,⟨⟨hs,hv⟩,hv'⟩,rfl⟩
      exact ⟨hs,v,hv,hv'⟩
  rw [he]
  exact (((compact n t).inter_right (isClosed_le (hf.comp continuous_snd)
    continuous_const)).image continuous_fst).isClosed

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
