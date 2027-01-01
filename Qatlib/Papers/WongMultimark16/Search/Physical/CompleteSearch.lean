/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.SearchGap
public import Qatlib.Papers.WongMultimark16.Search.Physical.CompleteMatrix
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact complete-graph search, including detuning and the common phase

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {n k : ℕ} {F : Finset (Fin n)} {a b c γ β t ω : ℝ} {x y : EuclideanSpace ℂ (Fin n)}


namespace Complete

/-- The physical red and blue span is invariant under the generator. -/
theorem invariant (hk : 0 < F.card) (hc : F.card < n) (γ : ℝ) (hx : x ∈ plane F) :
    op (search F γ) x ∈ plane F := by
  have he : plane F ≤ (plane F).comap (op (search F γ)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change op (search F γ) (basis F j) ∈ plane F
    rw [columns hk hc]
    have hi (i : Fin 2) : basis F i ∈ plane F := Submodule.subset_span (Set.mem_range_self i)
    exact (plane F).add_mem ((plane F).smul_mem _ (hi 0)) ((plane F).smul_mem _ (hi 1))
  exact he hx

/-- Uniform initial state in the physical search plane. -/
theorem input_mem (hk : 0 < F.card) (hc : F.card < n) : start n ∈ plane F := by
  rw [input hk hc]
  have hi (i : Fin 2) : basis F i ∈ plane F := Submodule.subset_span (Set.mem_range_self i)
  exact (plane F).add_mem ((plane F).smul_mem _ (hi 0)) ((plane F).smul_mem _ (hi 1))

/-- Exact two energies and gap, including the loop correction. -/
theorem energies (hk : 0 < k) (hc : k < n) (hf : F.card = k) (hg : 0 < γ) :
    Level (search F γ) (γ-(1+n*γ)/2-gap n k γ/2) ∧
    Level (search F γ) (γ-(1+n*γ)/2+gap n k γ/2) := by
  have hn := hk.trans hc
  obtain ⟨hp,ht⟩ := overlap_range hk hc
  obtain ⟨hl,hu,_⟩ := (model hn hk hf γ).levels (by positivity) hp ht
  rw [gap_frequency hn k hg,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    show γ-(1+n*γ)/2 = (γ-n*γ)+bias (n*γ) by unfold bias; ring]
  exact ⟨hl,hu⟩

/-- Success as a function of the actual number of marked vertices. -/
theorem probability (hn : 0 < n) (hk : 0 < k) (hf : F.card = k) (hg : 0 < γ) (t : ℝ) :
    chance F (walk (search F γ) t (start n)) = curve n k γ t := by
  have hp : 0 < lastCoupling n k := mul_pos (by positivity) (rho_pos hn)
  rw [(model hn hk hf γ).probability (by positivity) hp,curve_eq hn k hg]

/-- Arbitrary placement at a fixed count gives exactly the same measurement. -/
theorem independent {G : Finset (Fin n)} (hn : 0 < n) (hf : 0 < F.card)
    (he : G.card = F.card) (hg : 0 < γ) (t : ℝ) :
    chance F (walk (search F γ) t (start n)) =
      chance G (walk (search G γ) t (start n)) := by
  rw [probability hn hf rfl hg,probability hn hf he hg]

/-- At the critical rate the gap times the physical duration is π,
and the actual final state is the uniform superposition of the marks. -/
theorem critical (hn : 0 < n) (hk : 0 < k) (hf : F.card = k) :
    gap n k (1/n) * lastTime n k = Real.pi ∧
    walk (search F (1/n)) (lastTime n k) (start n) =
      (phase (1/n-1) (lastTime n k)*Complex.I) • uniform F ∧
    chance F (walk (search F (1/n)) (lastTime n k) (start n)) = 1 := by
  have hh := model hn hk hf (1/n)
  rw [mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0)] at hh
  have hp : 0 < lastCoupling n k := mul_pos (by positivity) (rho_pos hn)
  have ht := last_clock hn hk
  refine ⟨?_,hh.transfer hp ht,hh.success hp ht⟩
  rw [gap_critical hn,mul_assoc,ht]
  ring

end Complete

end Qatlib.Papers.WongMultimark16.Search.Physical
