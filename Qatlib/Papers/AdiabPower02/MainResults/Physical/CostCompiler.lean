/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.CostAccuracy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full word construction from two time-independent classical networks

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

namespace Cost

open Real
variable {w : Fin b → ℝ} {p : Network n m b} {f h : Reg n → ℝ} {c d L : ℕ}

variable {q : Network n m d} {u : Fin d → ℝ}

/-- Fixed cost per slice, allowing different output widths for the two costs. -/
def perStep (p : Network n m b) (q : Network n m d) (r : ℕ) (ε : ℝ) :=
  2*n + price b p.program.length r ε + price d q.program.length r ε

/-- Compile one Lie step with the rightmost problem phase first. -/
theorem segment (hp : Evaluates p w h (tolerance T ε)) (hq : Evaluates q u f (tolerance T ε))
    (ht : 0 < T) (hk : k < r) (he : 0 < ε) :
    Implements m (step h f T r k) (perStep p q r ε) (ε/(2*r)) := by
  obtain ⟨h1,h2⟩ := durations ht hk
  have hr := Nat.zero_lt_of_lt hk
  have hc := (((compile_phase hq ht hr he h2).seq (had n m)).seq
    (compile_phase hp ht hr he h1)).seq (had n m)
  rw [perStep,show 2*n+price b p.program.length r ε+price d q.program.length r ε =
    price d q.program.length r ε+n+price b p.program.length r ε+n by omega,
    show ε/(2*r) = 0+(ε/(4*r)+(0+ε/(4*r))) by ring]
  exact hc

/-- The two circuits and all work bits are reused. -/
theorem sequence (hp : Evaluates p w h (tolerance T ε)) (hq : Evaluates q u f (tolerance T ε))
    (ht : 0 < T) (hk : k ≤ r) (he : 0 < ε) :
    Implements m (adiabaticGateWord h f T r k).prod (k * perStep p q r ε)
      ((k:ℝ)*(ε/(2*r))) := by
  induction k with
  | zero =>
    simp only [adiabaticGateWord,List.prod_nil,Nat.cast_zero,zero_mul]
    exact empty _ _
  | succ k ih =>
    rw [Gates.next,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*_)]
    exact (ih (by omega)).seq (segment hp hq ht hk he)

/-- Full physical result with no assumed quantum oracle. -/
def Compiled (p : Network n m b) (q : Network n m d) (h f : Reg n → ℝ)
    (T ε : ℝ) (r : ℕ) :=
  ∃ (gs : List (Gate n m)) (A : Matrix (Reg n) (Reg n) ℂ),
    gs.length ≤ r * perStep p q r ε ∧
    execute gs ∈ unitaryGroup (Basis n m) ℂ ∧ Clean gs A ∧ A ∈ unitaryGroup (Reg n) ℂ ∧
    ‖execute gs * embed n m - embed n m * target h f T‖ ≤ ε

/-- Composition with the first half of the error budget. -/
theorem compile (hp : Evaluates p w h (tolerance T ε)) (hq : Evaluates q u f (tolerance T ε))
    (ht : 0 < T) (hr : 0 < r) (he : 0 < ε)
    (hi : ‖target h f T - (adiabaticGateWord h f T r r).prod‖ ≤ ε/2) :
    Compiled p q h f T ε r := by
  obtain ⟨gs,A,hl,hc,ha,_,hg⟩ := sequence hp hq ht (le_refl r) he
  refine ⟨gs,A,hl,legal _,hc,ha,?_⟩
  rw [hc.error,norm_sub_rev]
  have hs := dist_triangle (target h f T) (adiabaticGateWord h f T r r).prod A
  simp only [dist_eq_norm] at hs
  rw [norm_sub_rev A,show (r:ℝ)*(ε/(2*r)) = ε/2 by field_simp] at hg
  exact hs.trans (by linarith)

end Cost

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
