/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.DiffusionGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The full measured loop with a reusable outcome qubit

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath
variable {I : Type} [Fintype I] [DecidableEq I] {M : I → Bool} {ψ : QState I}
variable {ε r f : ℝ} {q n j : ℕ}


namespace Directed

/-- Physical state before the next query on the all-zero history. The query
acts on the flag in place. Diffusion acts only after a zero outcome. -/
def ready (M : I → Bool) (r : ℝ) (U : Matrix I I ℂ) (i : I) :
    ℕ → QState ((Bool × I) × Bool)
  | 0 => ApplyGate (preparation r U) (Ket ((false,i),false))
  | q+1 => ApplyGate (LiftGate (word r U i))
      (keep Prod.snd false (ApplyGate (testGate (select M)) (ready M r U i q)))

/-- Each continuing measurement branch leaves the same wire in state zero. -/
theorem cleaned (M : I → Bool) (v : QState I) :
    keep Prod.snd false (ApplyGate (testGate M) (blank v)) =
      TensorState (keep M false v) (Ket false) := by
  funext x
  rcases x with ⟨i,b⟩
  cases b <;> simp [keep, TensorState, Ket, ApplyGate,measured]

omit [Fintype I] [DecidableEq I] in
/-- Reattach a zero outcome bit without changing the branch amplitudes. -/
theorem ready_zero (v : QState I) : TensorState v (Ket false) = blank v := by
  funext x
  rcases x with ⟨i,b⟩
  cases b <;> simp [TensorState,Ket,blank]

/-- The unique continuing slice is exactly the reduced live vector with a zero
answer bit, including all amplitude factors from previous queries. -/
theorem ready_eq (M : I → Bool) {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (i : I) (q : ℕ) :
    ready M r U i q =
      blank (live (select M) (joint (coin r) (ApplyGate U (Ket i))) q) := by
  induction q with
  | zero => rw [ready,prepare]; rfl
  | succ q ih =>
    rw [ready,ih,cleaned,applyGate_liftGate,ready_zero,word_action hu hr,next_live]
    rfl

/-- The first positive outcome at query j+1 is read from the actual XOR query. -/
theorem first_answer (M : I → Bool) {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (i : I) (j : ℕ) (x : Bool × I) :
    (testGate (select M) *ᵥ ready M r U i j) (x,true) =
      halt (select M) (joint (coin r) (ApplyGate U (Ket i))) j x := by
  rw [ready_eq M hu hr,measured]
  rfl

/-- Complete outcome law in the original register coordinates.
The final non-verified readout comes after the last conditional reflection. -/
def experiment (M : I → Bool) (r : ℝ) (U : Matrix I I ℂ) (i : I) (q : ℕ) (b : Bool) :=
  (∑ j ∈ Finset.range q, mass (readData M) b
    (fun x => (testGate (select M) *ᵥ ready M r U i j) (x,true))) +
    mass (readData M) b (fun x => ready M r U i q (x,false))

/-- The operational law agrees with the disjoint-history law for either answer. -/
theorem operational (M : I → Bool) {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (i : I) (q : ℕ) (b : Bool) :
    experiment M r U i q b = result M b (coin r) (ApplyGate U (Ket i)) q := by
  unfold experiment
  simp_rw [first_answer M hu hr]
  rw [ready_eq M hu hr]
  rfl

/-- Gate-to-outcome theorem for every query budget on an arbitrary marked subset. -/
theorem figure_two (M : I → Bool) {U : Matrix I I ℂ} (hu : U ∈ unitaryGroup I ℂ)
    (i : I) (q : ℕ) :
    let e := mass M false (ApplyGate U (Ket i))
    experiment M (1/2) U i q false = e ^ (2*q+1) ∧
    experiment M (1/2) U i q true = 1 - e ^ (2*q+1) := by
  have he : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hn := normalized_applyGate hu (normalized_ket i)
  dsimp only
  rw [operational M hu he,operational M hu he]
  have ha := result_total M half_coin.1 hn q
  exact ⟨odd_error M hn q,by linarith only [ha,odd_error M hn q]⟩

end Directed

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
