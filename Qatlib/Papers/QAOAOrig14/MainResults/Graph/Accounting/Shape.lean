/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Graph.Accounting.Loops

@[expose] public section

/-!
# The finite classical computation for a single marked shape

Compute phase and mixer factors on the paired histories of the local
register. One parity read, one angle multiplication and one elementary
complex phase are constant-cost cells. A mixer cell includes the lookup
of the corresponding rotation entry.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace Graph.Accounting

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

open Definitions

variable {p n q : ℕ}

variable (E : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) (β γ : Fin p → ℝ)

/-- Sum the cut indicators on a local cost graph. -/
def edgeSum (x : Fin n → Bool) :=
  scan E fun d => ((score d x : ℂ),1)

/-- One indicator read and one accumulation per local edge. -/
theorem edgeSum_spec (x : Fin n → Bool) :
    edgeSum E x = ((cut E x : ℂ), E.card*2) := by
  rw [edgeSum,scan_spec,cut,Complex.ofReal_sum]
  simp [score]

/-- Evaluate the full product of mixing amplitudes. -/
def mixing (w : Fin n → Bits p) :=
  multiply n fun i => Message.Loops.factor β (w i)

/-- The number of mixer cells is linear in the local width and depth. -/
theorem mixing_spec (w : Fin n → Bits p) :
    mixing β w = (∏ i, f β (w i),n*(2*p+2)) := by
  simp [mixing,multiply_spec,Message.Loops.factor_spec]

/-- Sum both branches of the cost phase and exponentiate once. -/
def phase (w : Fin n → Bits p) :=
  let y := Message.Loops.sum (2*p+1) fun i =>
    let x := edgeSum E (slice w i)
    ((Gamma γ i : ℂ) * x.1,x.2+1)
  (Complex.exp (Complex.I*y.1),y.2+2)

/-- The computed phase is the full paired cost phase on the local graph. -/
theorem phase_spec (w : Fin n → Bits p) :
    phase E γ w =
      (pathPhase γ (cut E) w,(2*p+1)*(E.card*2+2)+2) := by
  simp only [phase,edgeSum_spec,variable_sum,pathPhase,pathAngle,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

/-- Compute one summand, including the final marked edge. -/
def summand (w : Fin n → Bits p) :=
  let b := mixing β w
  let a := phase E γ w
  (b.1 * (a.1 * (score e (slice w (Message.middle p)) : ℂ)),b.2+a.2+3)

/-- A final score read and two multiplications complete the summand. -/
theorem summand_spec (w : Fin n → Bits p) :
    summand E e β γ w =
      ((∏ i, f β (w i)) * (pathPhase γ (cut E) w *
        (score e (slice w (Message.middle p)) : ℂ)),
        n*(2*p+2)+((2*p+1)*(E.card*2+2)+2)+3) := by
  simp only [summand,phase_spec,mixing_spec]

/-- Enumerate the paired histories of the local register alone. -/
def localProgram := scan Finset.univ (summand E e β γ)

/-- Accounting for the exact number of paired histories, all local
terms and the final running sum. -/
def localCost (n u p : ℕ) :=
  (2^(2*p+1))^n * (n*(2*p+2)+((2*p+1)*(u*2+2)+2)+3+1)

/-- This classical program evaluates (24) exactly in the scalar model.
Its work is determined by local width, edge count and depth. -/
theorem localProgram_spec :
    localProgram E e β γ = (value β γ E e,localCost n E.card p) := by
  rw [localProgram,scan_spec,value,path_sum]
  simp only [summand_spec,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,localCost]

end Graph.Accounting

end Qatlib.Papers.QAOAOrig14.MainResults
