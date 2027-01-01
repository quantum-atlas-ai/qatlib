/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint.Peaks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unimodality of the confined ground vector up to the double endpoint
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow Trap
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n w : ℕ} {s δ : ℝ}

variable {u : Fin (n+1) → ℝ}

/-- A positive ground vector cannot dip below both endpoints of any subinterval.
Taking extrema over closed subintervals also handles flat peaks. -/
theorem no_valley (hn : 10000 ≤ n) (hs : s ∈ Icc (9999/10000:ℝ) 1)
    (hu : ∀ i, 0 < u i) (he : well n s *ᵥ u = groundEnergy (aux n s) • u)
    {i j k : Fin (n+1)} (hi : i ≤ j) (hk : j ≤ k) :
    min (u i) (u k) ≤ u j := by
  by_contra! hj
  obtain ⟨a,ha,ha'⟩ := Finset.exists_max_image (Finset.Iic j) u
    ⟨i,Finset.mem_Iic.mpr hi⟩
  obtain ⟨c,hc,hc'⟩ := Finset.exists_max_image (Finset.Ici j) u
    ⟨k,Finset.mem_Ici.mpr hk⟩
  have hx := (lt_min_iff.mp hj).1.trans_le (ha' i (Finset.mem_Iic.mpr hi))
  have hy := (lt_min_iff.mp hj).2.trans_le (hc' k (Finset.mem_Ici.mpr hk))
  have haj : a < j := lt_of_le_of_ne (Finset.mem_Iic.mp ha)
    (fun e => hx.ne (congrArg u e.symm))
  have hjc : j < c := lt_of_le_of_ne (Finset.mem_Ici.mp hc)
    (fun e => hy.ne (congrArg u e))
  obtain ⟨b,hb,hb'⟩ := Finset.exists_min_image (Finset.Icc a c) u
    ⟨j,Finset.mem_Icc.mpr ⟨haj.le,hjc.le⟩⟩
  have hz := hb' j (Finset.mem_Icc.mpr ⟨haj.le,hjc.le⟩)
  have hab : a < b := lt_of_le_of_ne (Finset.mem_Icc.mp hb).1
    (fun e => (hz.trans_lt hx).ne (congrArg u e.symm))
  have hbc : b < c := lt_of_le_of_ne (Finset.mem_Icc.mp hb).2
    (fun e => (hz.trans_lt hy).ne (congrArg u e))
  apply no_peaks hn hs hu he hab hbc
  · intro r hr
    unfold near at hr
    exact ha' r (Finset.mem_Iic.mpr (by omega))
  · intro r hr
    unfold near at hr
    exact hb' r (Finset.mem_Icc.mpr (by constructor <;> omega))
  · intro r hr
    unfold near at hr
    exact hc' r (Finset.mem_Ici.mpr (by omega))

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Endpoint
