/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.SmoothTail
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Square integrability of the wave and the combined Hamiltonian image
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Escape
open scoped ComplexConjugate
variable {a s : ℝ}


/-- A continuous wave supported on the positive half-line and
having this exact algebraic norm in the tail is in L² whenever
the power exceeds one half. -/
theorem algebraic_mem {f : ℝ → ℂ} (hf : Continuous f) (h₀ : ∀ s ≤ 0, f s = 0)
    (ha : 1/2 < a) (h : ∀ s > 2, ‖f s‖ = C*s^(-a)) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable,← integrableOn_univ]
  have hu : Iic (0:ℝ) ∪ Icc 0 2 ∪ Ioi 2 = univ := by
    ext x
    simp only [mem_union,mem_Iic,mem_Icc,mem_Ioi,mem_univ,iff_true]
    rcases le_total x 0 with hx|hx
    · exact Or.inl (Or.inl hx)
    exact (le_or_gt x 2).imp (fun hx' => Or.inr ⟨hx,hx'⟩) id
  rw [← hu,integrableOn_union,integrableOn_union]
  refine ⟨⟨?_,(hf.norm.pow 2).integrableOn_Icc⟩,?_⟩
  · refine (integrableOn_zero (ε' := ℝ)).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp [h₀ x hx]
  have hi := integrableOn_Ioi_rpow_of_lt (show -a + -a < -1 by linarith) (show (0:ℝ) < 2 by norm_num)
  refine IntegrableOn.congr_fun (hi.const_mul (C^2)) ?_ measurableSet_Ioi
  intro x hx
  have hp : 0 < x := lt_trans (by norm_num : (0:ℝ)<2) hx
  dsimp only
  rw [h x hx,mul_pow,sq (x^(-a)),Real.rpow_add hp]

/-- Square integrability of the outgoing state. -/
theorem outgoing_mem (ha : 1/2 < a) : MemLp (outgoing a) 2 volume := by
  refine algebraic_mem (C := 1) (outgoing_smooth a).continuous
    (fun _ h => (vanishing a 0 (lt_of_le_of_lt h zero_lt_one)).1) ha ?_
  intro s hs
  rw [(outgoing_tail a hs).eq_of_nhds,amplitude _ (by linarith),one_mul]

/-- Exact size of the formal Hamiltonian image at infinity. -/
theorem image_norm (ha : 0 < a) (h : 4*a = (q:ℝ)) (hs : 2 < s) :
    ‖image q (outgoing a) s‖ = ‖(a:ℂ)*(a+1)‖*s^(-(a+2)) := by
  have hp : 0 < s := by linarith
  rw [image_eq (outgoing_tail a hs),carrier_image ha h hp,norm_mul,norm_mul,norm_neg,norm_pow,
    norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,amplitude _ hp,mul_assoc,
    ← Real.rpow_neg_one s,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  push_cast
  ring_nf

/-- Both terms of the differential expression may be large
individually. Their actual combination is square integrable. -/
theorem image_mem (ha : 1/2 < a) (h : 4*a = (q:ℝ)) :
    MemLp (image q (outgoing a)) 2 volume := by
  refine algebraic_mem (a := a+2) (C := ‖(a:ℂ)*(a+1)‖)
    (continuous_image (outgoing_smooth a) q)
    (fun _ hx => (vanishing a q (lt_of_le_of_lt hx zero_lt_one)).2.2) (by linarith) ?_
  exact fun _ hs => image_norm (by linarith) h hs

end Escape

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
