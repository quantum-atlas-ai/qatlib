/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.DegreeStep
public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Readout

@[expose] public section

/-!
# A counted finite-degree readout

A row reduction followed by a scalar reduction avoids storing all
pairs of addresses. All three precomputed scalar tables are reused
both during iteration and at the final readout.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Message

open Definitions

variable {p : ℕ}


namespace Loops

variable (β γ : Fin p → ℝ) (D : ℕ)

def addressPair (F : Bits p → ℂ) (U : Bits p → ℂ × ℂ) (v : Bits p → ℂ)
    (a b : Bits p) :=
  zz (a (middle p)) (b (middle p)) * F a * F b * v a * v b * (U (pairIndex a b)).2

def degreeOut (F : Bits p → ℂ) (U : Bits p → ℂ × ℂ) (v : Bits p → ℂ) :=
  let y := reduce fun a => reduce fun b => (addressPair F U v a b,1)
  ((Complex.I * (Real.sqrt D : ℂ) / 2)*y.1,y.2+1)

def outputCost (p : ℕ) := (2*4^p)*(2*4^p*2+1)+1

theorem degreeOut_spec : degreeOut D (f β) (lookup γ D) (HD β γ D p) =
    (nuPF β γ D,outputCost p) := by
  let z := addressPair (f β) (lookup γ D) (HD β γ D p)
  have he (a : Bits p) :
      reduce (fun b => (z a b,1)) = (∑ b, z a b,(2*4^p)*(1+1)) :=
    reduce_spec _ (z a) (fun _ => rfl)
  have he' := reduce_spec (fun a => reduce fun b => (z a b,1)) (fun a => ∑ b, z a b) he
  unfold z at he'
  rw [degreeOut,he']
  simp only [addressPair,lookup,pair_dot,zz,nuPF,outputCost]
  rfl

def degreeProgram :=
  let P := setup β γ D
  let M := degreeRun D P.1.1 P.1.2 p
  let y := degreeOut D P.1.1 P.1.2 M.get.1
  (y.1,P.2+M.work+y.2)

/-- Distinguish the startup, repeated scans and final scan. -/
def degreeCost (p D : ℕ) :=
  (2*4^p*(2*p+2) + 2*4^p*(2*p+3)) + (2*4^p + p*stepCost p D) + outputCost p

theorem degreeProgram_spec : degreeProgram β γ D = (nuPF β γ D,degreeCost p D) := by
  have hw : (degreeRun D (f β) (lookup γ D) p).work = 2*4^p+p*stepCost p D :=
    congrArg Prod.snd (degreeRun_spec β γ D p)
  simp only [degreeProgram,setup_spec,degreeRun_spec,hw,degreeOut_spec,degreeCost]

/-- The table algorithms still converge at fixed depth, without
maximizing over any D-dependent choice of angles. -/
theorem limit_program (hp : 0 < p) :
    Filter.Tendsto (fun D => (degreeProgram β γ D).1) Filter.atTop
      (nhds (program β γ hp).1) := by
  simp only [degreeProgram_spec,program_spec]
  exact degree_limit β γ

end Loops

end Qatlib.Papers.QAOADepthCut22.MainResults.Message
