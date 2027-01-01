/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.OneStep.Edge
public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Relabel
public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Gates

@[expose] public section

/-!
# Layer order in the local reduction, Equations (23) and (24)

Take a single edge and put the cost pulse at the first layer and the
mixer at the second. The reversed order in (23) gives a different
value from (6), (13) and (24).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace Graph.Order

open Qatlib.Papers.QAOADepthCut22.MainResults

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {p : ℕ}

open OneStep
open Real (pi)

private theorem time_order (c : (V → Bool) → ℝ) (b t : ℝ) :
    circuit 2 ![0,b] ![t,0] c = circuit 1 (single b) (single t) c := by
  simp [circuit,step,OneStep.single,Adiabatic.idle_gate]

private theorem backwards (c : (V → Bool) → ℝ) (b t : ℝ) :
    circuit 2 ![b,0] ![0,t] c = evolve t (driver c) * circuit 1 (single b) (single 0) c := by
  simp [circuit,step,OneStep.single,Adiabatic.idle_gate]

/-- The second ordering leaves a cost pulse immediately before
measurement. Such a pulse cannot change the outcome probabilities. -/
theorem reverse_weight (c : (V → Bool) → ℝ) (b t : ℝ) (w : V → Bool) :
    probability ![b,0] ![0,t] c w = probability (single b) (single 0) c w := by
  rw [probability,state,backwards,evolve_driver,← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal,norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.I_re,Complex.ofReal_im,
    neg_zero,zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul]
  rfl

variable [G.LocallyFinite] [Fintype G.edgeSet] {u v : V}

/-- The chronological two-layer experiment reduces to a single
nontrivial mixer and cost pulse on every graph. -/
theorem forward (h : G.Adj u v) (b t : ℝ) :
    edgeScore G ![0,b] ![t,0] s(u,v) =
      formula t b (G.degree u) (G.degree v) (Cubic.commonCount G s(u,v)) := by
  rw [← arbitrary_edge _ _ h]
  simp only [edgeScore,probability,state,time_order]

/-- Reversing these two angle vectors yields one half on any marked edge. -/
theorem backward (h : G.Adj u v) (b t : ℝ) :
    edgeScore G ![b,0] ![0,t] s(u,v) = 1/2 := by
  have he : edgeScore G ![b,0] ![0,t] s(u,v) =
      edgeScore G (single b) (single 0) s(u,v) := by simp only [edgeScore,reverse_weight]
  rw [he,arbitrary_edge _ _ h]
  simp [formula]

/-- The one-edge graph witnesses the order discrepancy at the same
two pairs of angles. Both vectors satisfy the original angle restrictions. -/
theorem equation23 :
    edgeScore (⊤ : SimpleGraph Bool) ![0,pi/8] ![pi/2,0] s(false,true) = 1 ∧
    edgeScore (⊤ : SimpleGraph Bool) ![pi/8,0] ![0,pi/2] s(false,true) = 1/2 := by
  have h : (⊤ : SimpleGraph Bool).Adj false true := by simp
  refine ⟨?_,backward h _ _⟩
  have ha : (⊤ : SimpleGraph Bool).degree false = 1 := by decide
  have hb : (⊤ : SimpleGraph Bool).degree true = 1 := by decide
  have hc : Cubic.commonCount (⊤ : SimpleGraph Bool) s(false,true) = 0 := by decide
  rw [forward h,ha,hb,hc,formula,show (4:ℝ)*(pi/8) = pi/2 by ring,Real.sin_pi_div_two]
  norm_num

end Graph.Order

end Qatlib.Papers.QAOAOrig14.MainResults
