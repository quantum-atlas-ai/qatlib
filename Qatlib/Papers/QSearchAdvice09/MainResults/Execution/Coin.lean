/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Oracle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform choice of an iteration count as a complete instrument

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}

namespace Unknown
variable {p : Fin n → ℝ}

variable {m : ℕ}

/-- A classical uniform random choice implemented by a quantum instrument.
It changes the branch weight without disturbing the normalized register. -/
def coefficient (m : ℕ) : ℂ := Real.sqrt (1 / (m:ℝ))

def coin (d m : ℕ) (_ : Fin m) : Operator d := coefficient m • (1 : Operator d)

theorem normalized_coin (d : ℕ) (hm : 0 < m) :
    ∑ i, (coin d m i)ᴴ * coin d m i = 1 := by
  have hs : (m:ℂ) * (coefficient m * star (coefficient m)) = 1 := by
    unfold coefficient
    rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
      ← sq,Real.sq_sqrt (by positivity : 0 ≤ 1/(m:ℝ))]
    push_cast
    rw [← mul_div_assoc,mul_one,div_self (by exact_mod_cast hm.ne')]
  simp only [coin,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,sum_const,card_univ,
    Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,hs,one_smul]

def decode (a : Fin n) (next : Fin m → Plan n d) : Reader n
  | _, [] => a
  | b, (_,i)::w => if h : i<m then (next ⟨i,h⟩).decoder b w else a

theorem decode_record (a : Fin n) (next : Fin m → Plan n d) (i : Fin m) :
    record (decode a next) i = (next i).decoder := by
  funext b w
  simp [record,decode]

def random (a : Fin n) (hm : 0 < m) (next : Fin m → Plan n d) : Plan n d where
  tree := .instrument m (coin d m) fun i => (next i).tree
  legal := ⟨normalized_coin _ hm,fun i => (next i).legal⟩
  decoder := decode a next

/-- Mean over all possible lengths of a trial. -/
def mean (f : Fin m → ℝ) := (∑ i, f i) / m

theorem random_value {O : Operator d} (ho : O ∈ unitaryGroup (Fin d) ℂ)
    (a : Fin n) (hm : 0 < m) (next : Fin m → Plan n d)
    (z : Fin d) (φ : QState (Fin d)) (x : Fin n) (u v : ℝ) :
    play O (random a hm next) z φ x u v = mean (fun i => play O (next i) z φ x u v) := by
  unfold play random mean
  rw [observed,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [decode_record,coin,Matrix.smul_mul,Matrix.one_mul,
    scale_reward ho (next i).legal,coefficient,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (by positivity)]
  ring

end Unknown
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
