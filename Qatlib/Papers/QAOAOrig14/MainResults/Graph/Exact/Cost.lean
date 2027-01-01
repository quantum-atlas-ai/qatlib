/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact.Mixer
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer cut phases as rational expressions
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact

open Optimization
open Qatlib.Papers.QAOADepthCut22.MainResults Definitions Message Circuit
variable {p : ℕ} {V : Type}

/-- A marked cut indicator is an integer even before quotienting
the marked graphs by isomorphism. -/
theorem score_integral (e : Sym2 V) (x : V → Bool) : ∃ k : ℕ, score e x = k := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [score,cut_indicator]
    split
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩

/-- An arbitrary finite local cut has a nonnegative integral value. -/
theorem cut_integral (E : Finset (Sym2 V)) (x : V → Bool) :
    ∃ k : ℕ, cut E x = k := by
  choose n hn using fun e : Sym2 V => score_integral e x
  refine ⟨∑ e ∈ E, n e,?_⟩
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun e _ => hn e

private theorem gamma (i : Fin p) :
    ComplexExpr (fun a : Angles p => Complex.exp ((a.2 i:ℂ)*Complex.I)) ∧
    ComplexExpr (fun a : Angles p => Complex.exp (((-a.2 i:ℝ):ℂ)*Complex.I)) := by
  have hc : RealExpr (fun a : Angles p => Real.cos (a.2 i)) := RealExpr.cos true i
  have hs : RealExpr (fun a : Angles p => Real.sin (a.2 i)) := RealExpr.sin true i
  simp only [ComplexExpr,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    Real.cos_neg,Real.sin_neg]
  exact ⟨⟨hc,hs⟩,hc,hs.neg⟩

/-- Each phase branch at integer cut values is an integral power
of a unit cost phase or its complex conjugate. -/
theorem cost_entry (i : Fin p) (k l : ℕ) :
    ComplexExpr (fun a : Angles p => Complex.exp
      (Complex.I * (a.2 i:ℂ)*((k:ℝ):ℂ) + -Complex.I * (a.2 i:ℂ)*((l:ℝ):ℂ))) := by
  refine (((gamma i).1.pow k).mul ((gamma i).2.pow l)).congr fun a => ?_
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Full cost phase in the paired path formula for the actual
unscaled cut Hamiltonian. -/
theorem phase_path (E : Finset (Sym2 V)) (z : V → Bits p) :
    ComplexExpr (fun a : Angles p => pathPhase a.2 (cut E) z) := by
  simp only [pathPhase_layers]
  apply ComplexExpr.prod
  intro i _
  obtain ⟨k,hk⟩ := cut_integral E (slice z (left i))
  obtain ⟨l,hl⟩ := cut_integral E (slice z (right i))
  rw [hk,hl]
  exact cost_entry i k l

end Qatlib.Papers.QAOAOrig14.MainResults.Graph.Exact
