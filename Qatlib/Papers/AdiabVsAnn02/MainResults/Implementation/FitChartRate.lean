/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitChart
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitMarkers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Different last digits for physical data and displayed markers

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Finset Real
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

variable {N H M J B L U : ℕ} {ξ η : ℝ}

namespace Display

open Qatlib.Papers.AdiabVsAnn02.MainResults.TripleNumeric.NumericTriple (diamonds ordinate)

/-- Use the original abscissae with the printed responses. -/
def readings : List (Row × ℕ × ℕ) → Totals
  | [] =>
    let z := Box.exactInt 0
    ⟨z,z,z,z,z,z,z,z,z⟩
  | (w,_,i)::ps => (readings ps).add w.first w.second (shown i)

private theorem readings_sound {ps : List (Row × ℕ × ℕ)}
    (hp : ∀ r ∈ ps, r ∈ graph) :
    (readings ps).Has (plotted (ps.map (fun p => (p.1.n,p.2)))) := by
  induction ps with
  | nil =>
    have he : (Box.exactInt 0).Has 0 := by simpa using Box.integer 0
    exact ⟨he,he,he,he,he,he,he,he,he⟩
  | cons t ps ih =>
    rcases t with ⟨w,k,i⟩
    have hu := ih fun z hz => hp z (List.mem_cons_of_mem _ hz)
    have hw : w.Sound 3 := row_sound (hp _ List.mem_cons_self)
    have hx := hw.first
    have hz := hw.second
    have hy : (shown i).Has (precision*source i) := by
      refine ((Box.integer (vertical i)).times decade_log).congr ?_
      unfold source
      ring
    have ho : (Box.exactInt 1).Has 1 := by simpa using Box.integer 1
    exact ⟨ho.plus hu.count,hx.plus hu.x,hz.plus hu.z,hy.plus hu.y,
      (hx.times hx).plus hu.xx,(hx.times hz).plus hu.xz,(hz.times hz).plus hu.zz,
      (hx.times hy).plus hu.xy,(hz.times hy).plus hu.zy⟩

private theorem check_chart :
    (readings graph).check 88905395622137 88905395631282 = true := by
  decide +kernel

/-- With the indicated size labels and equal log weights, direct regression
on the visible marker centers gives 0.2020 when rounded to four places. -/
theorem chart_rate :
    ∃ a p c : ℝ, OptimalChart a p c ∧ c ∈ Set.Icc (0.20201088752:ℝ) 0.20201088755 := by
  have he := readings_sound (ps := graph) (fun _ h => h)
  rw [graph_grid.2.2] at he
  obtain ⟨hn,hv,hd,hc⟩ := Totals.valid he check_chart
  obtain ⟨a,p,ht⟩ := chart_minimum rfl hn hv hd
  refine ⟨a,p,_,ht,?_,?_⟩
  · exact le_trans (by norm_num)
      (div_le_div_of_nonneg_right hc.1 (by norm_num : (0:ℝ) ≤ 440102))
  exact le_trans (div_le_div_of_nonneg_right hc.2 (by norm_num : (0:ℝ) ≤ 440102)) (by norm_num)

/-- Direct regression on the true continuous minima gives the different
four-place value 0.2021. Both fits are uniquely defined. -/
theorem two_fits :
    (∃ a p c, Optimal 3 sizes a p c ∧ c ∈ Set.Ioo (0.20205:ℝ) 0.20215) ∧
    ∃ a p c, OptimalChart a p c ∧ c ∈ Set.Ioo (0.20195:ℝ) 0.20205 := by
  obtain ⟨a,p,c,h,hc⟩ := Data3.rate
  obtain ⟨u,v,w,hu,hw⟩ := chart_rate
  refine ⟨⟨a,p,c,h,?_,?_⟩,u,v,w,hu,?_,?_⟩
  · exact lt_of_lt_of_le (by norm_num) hc.1
  · exact lt_of_le_of_lt hc.2 (by norm_num)
  · exact lt_of_lt_of_le (by norm_num) hw.1
  exact lt_of_le_of_lt hw.2 (by norm_num)

end Display

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
