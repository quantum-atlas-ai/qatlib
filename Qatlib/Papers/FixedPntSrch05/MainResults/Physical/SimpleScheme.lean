/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.BiasThreshold
public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Rotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Section 2 without the additional control ancilla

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
open GeneralAncilla
variable {s L : ℝ}

namespace Bias

variable [Fintype I] [DecidableEq I] {U : Matrix I I ℂ}

/-- The simple circuit uses the data preparation and exactly one answer bit.
A later query is made only after outcome zero and the data reflection. -/
def readyOne (M : I → Bool) (U : Matrix I I ℂ) (s : I) : ℕ → QState (I × Bool)
  | 0 => ApplyGate (LiftGate U) (Ket (s,false))
  | n+1 => ApplyGate (LiftGate (U * diffuse (Ket s) * Uᴴ))
      (keep Prod.snd false (ApplyGate (testGate M) (readyOne M U s n)))

/-- Gate-level identification of the unnormalized continuing branch. -/
theorem loop_one (M : I → Bool) (h : U ∈ unitaryGroup I ℂ) (s : I) (q : ℕ) :
    readyOne M U s q = blank (live M (ApplyGate U (Ket s)) q) := by
  induction q with
  | zero => rw [readyOne,← tensorState_ket_ket,applyGate_liftGate,ready_zero]; rfl
  | succ q ih =>
    rw [readyOne,ih,cleaned,applyGate_liftGate,ready_zero,conjugation h,next_live]
    rfl

/-- Actual failure event of the one-ancilla scheme including every stopping branch. -/
def simpleError (M : I → Bool) (U : Matrix I I ℂ) (s : I) (q : ℕ) :=
  (∑ j ∈ Finset.range q, mass M false
    (fun x => (testGate M *ᵥ readyOne M U s j) (x,true))) +
    mass M false (fun x => readyOne M U s q (x,false))

/-- The signed factor 2ε−1 comes from the one-ancilla dynamics itself. -/
theorem simple_law (M : I → Bool) (h : U ∈ unitaryGroup I ℂ) (s : I) (q : ℕ) :
    let e := mass M false (ApplyGate U (Ket s))
    simpleError M U s q = e * (2*e-1)^(2*q) := by
  have hn := normalized_applyGate h (normalized_ket s)
  unfold simpleError
  simp_rw [loop_one M h,measured]
  change output M M false (ApplyGate U (Ket s)) q = _
  rw [failure (M:=M) (P:=M) (fun _ ht => ht) hn,gain,complement M hn]
  ring

/-- The extra ancilla can be dropped completely at bias one. -/
theorem drop_control (M : I → Bool) (h : U ∈ unitaryGroup I ℂ) (s : I) (q : ℕ) :
    experiment M 1 U s q false = simpleError M U s q := by
  have hp : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  rw [simple_law M h,operational M h hp,
    general_recursion M (normalized_applyGate h (normalized_ket s)) hp,simple]

/-- Pointwise comparison for Figure 1 on the interior, including the crossing. -/
theorem figure_comparison (M : I → Bool) (h : U ∈ unitaryGroup I ℂ) (s : I)
    (hl : 0 < mass M false (ApplyGate U (Ket s))) (hu : mass M false (ApplyGate U (Ket s)) < 1) :
    let e := mass M false (ApplyGate U (Ket s))
    (simpleError M U s 1 < e^3 ↔ 1/3 < e) ∧
      (e^3 < simpleError M U s 1 ↔ e < 1/3) := by
  have hd := improves (r:=1) (by norm_num) hl hu (q:=1) (by decide)
  have hw := worsens (r:=1) (by norm_num) hl hu (q:=1) (by decide)
  have ht : threshold 1 = 1/3 := by norm_num [threshold]
  rw [ht,simple] at hd hw
  dsimp only
  rw [simple_law M h]
  exact ⟨hd,hw⟩

end Bias

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
