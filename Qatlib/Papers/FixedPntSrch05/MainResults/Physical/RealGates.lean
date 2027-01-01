/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.RealEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# No extra complex phases in the measured algorithm

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I J : Type} {q j n k : ℕ} {ε r f d : ℝ}

namespace RealCircuit

/-- Tilted ancilla gates, including Hadamard, have real entries. -/
theorem tilted (r : ℝ) : realGate (tilt r) := by
  intro a b
  cases a <;> cases b <;> simp [tilt,coin]

/-- The membership query with a condition costs no additional complex phases. -/
theorem masked_xor [DecidableEq I] [Fintype I] (C M : I → Bool) :
    realGate (oneCall C M) := by
  have ha : realGate (maskGate C) := by
    apply block
    intro i
    split
    · exact idle
    · rw [← half_tilt]
      exact tilted _
  exact product (product ha (permutation _)) ha

/-- Every computational basis state is real. -/
theorem basis [DecidableEq I] (i : I) : realState (Ket i) := by
  intro j
  by_cases e : j = i <;> simp [Ket,e]

/-- Reflection through any real state has real entries, independently of
whether it uses a basis direction or a prepared state. -/
theorem reflection [DecidableEq I] {v : QState I} (h : realState v) :
    realGate (diffuse v) := by
  intro i j
  have hij := idle (I:=I) i j
  change star ((2:ℂ) * (v i * star (v j)) - (1 : Matrix I I ℂ) i j) =
    (2:ℂ) * (v i * star (v j)) - (1 : Matrix I I ℂ) i j
  simp only [star_sub,star_mul,hij,h _,star_ofNat]
  ring

variable [DecidableEq I] [Fintype I] {U : Matrix I I ℂ}

/-- The actual diffusion word uses just the real data preparation, its
adjoint and a real reflection, with no phase approximation. -/
theorem real_word (h : realGate U) (r : ℝ) (i : I) :
    realGate (word r U i) :=
  product (product (tensor (tilted r) h) (reflection (basis _))) (adjoint (tensor (tilted r) h))

omit [DecidableEq I] [Fintype I] in
/-- Restriction by a Boolean measurement preserves reality. -/
theorem real_keep {v : QState I} (h : realState v) (M : I → Bool) (b : Bool) :
    realState (keep M b v) := by
  intro i
  by_cases e : M i = b
  · simpa only [keep,e,ite_true] using h i
  · simp [keep,e]

/-- At every reached depth of the measured circuit all amplitudes remain
real provided the user-supplied U is real. -/
theorem real_loop (h : realGate U) (M : I → Bool) (r : ℝ) (i : I) (q : ℕ) :
    realState (ready M r U i q) := by
  induction q with
  | zero =>
    exact apply_real (tensor (tensor (tilted _) h) idle) (basis _)
  | succ q ih =>
    exact apply_real (tensor (real_word h _ _) idle)
      (real_keep (apply_real (permutation _) ih) _ _)

end RealCircuit

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
