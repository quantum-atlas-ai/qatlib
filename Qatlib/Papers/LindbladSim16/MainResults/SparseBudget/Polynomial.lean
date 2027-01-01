/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBudget.Envelope
public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Family

@[expose] public section

/-!
# The fixed polynomial evaluated at the joint input size
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBudget

open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank lists device precision factor)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.SparseProgram (steps)
open Qatlib.Papers.LindbladSim16.MainResults.Circuit (segments segments_pos)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance iterations slots)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
  (length scale accuracy budget area letters storage rejection)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m q l b h u r s : ℕ} {S τ t ε : ℝ}

open Polynomial

/-- A single polynomial independent of the system, sparsity,
time and accuracy. Its input is the joint size radius. -/
def polynomial : Polynomial ℕ :=
  let f := 1+(4*X^2*(2*X+1)+X*(4*X^2*(2*X+1))^2)
  let H := X+f
  let b := 11*H
  let l := 2*X+5+(X+1)+b
  let h := 1804*H
  let q := 4*(l+1)*X^2*(2*X+1)
  let u := h+h+1
  let a := (X+1)+(1+q+X*q^2)+4
  let T := 768*(a+2)^3*(128*(a+1)^2)^2
  let R := 768*(u+4)^3*32^2
  let S := 4*(10+6*a)*u^2+13+3*a
  let K := 60+16*a+2*S
  let A := (h+1)*(b+h+1)
  let w := A*(13+4*a+K)
  let p := A*(3*(2*(Polynomial.C Wires.cellPrice*K+a)+(2*R+3*T))+2)
  let k := a*2+4*(2*X+2*l+6)+(21*X+14)
  let g := 6*(Polynomial.C Wires.cellPrice*k)+4*(2+(w+X)+k)+1
  let row := 2*p+p+h*((X+1)*(1+q+X*q^2)*(3*g))
  let width := 2+w+(k+(2+(w+X)+k))+1
  4*f*(width+3*row+100352)

theorem eval (r : ℕ) : polynomial.eval r = price r := by
  simp only [polynomial,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_one,eval_ofNat]
  rfl

end Qatlib.Papers.LindbladSim16.MainResults.SparseBudget
