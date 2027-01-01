/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Events.Checks
public import Qatlib.Papers.LindbladSim16.MainResults.Events.Binary

@[expose] public section

/-!
# A linear scan checks every collision and the active cutoff
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Events

open Qatlib.Papers.LindbladSim16.MainResults

variable {I X Y : Type} {n r h k b d g : ℕ}

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (bits Net Signals)
open Qatlib.Papers.LindbladSim16.MainResults.Native (digit pair space)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (timeCode)
open Qatlib.Papers.LindbladSim16.MainResults.Bitonic (fields ports Compares)
variable {a : ℕ} {A : Signals I}

open scoped Classical

variable {e : X ↪ Reg a}

theorem apart_bit (hc : Constants A) {x y : I → Event (2^b) X}
    (hx : bits (fun i => code e b (x i)) ⊆ A)
    (hy : bits (fun i => code e b (y i)) ⊆ A) :
    Has A (fun i => decide (Apart (x i) (y i))) (space 1 b*2+2) := by
  have he := Boolean.equal_bits hc _ _ (time hx) (time hy)
  have h₁ := he.binary (Boolean.available (flag hx)) Bool.and
  have h₂ := h₁.binary (Boolean.available (flag hy)) (fun u v => !(u && v))
  refine h₂.iff fun i => ?_
  by_cases h : (x i).2.1 = (y i).2.1 <;>
    cases hx' : (x i).1 <;> cases hy' : (y i).1 <;>
    simp [Apart,hx',hy',h,(timeCode b).injective.eq_iff]

def scanCost (b n : ℕ) := n*(space 1 b*2+3)

theorem scan (hc : Constants A) {x : I → Fin n → Event (2^b) X}
    (hv : fields (code e b) x ⊆ A) (hs : ∀ i, Monotone (fun j => key (x i j))) :
    Has A (fun i => decide (Unique (x i))) (scanCost b n) := by
  cases n with
  | zero =>
    rw [scanCost,zero_mul]
    exact (Boolean.available (hc true)).iff (by simp [Unique])
  | succ n =>
    have hf (j : Fin (n+1)) := (Bitonic.read (code e b) x j).trans hv
    have ht := Boolean.every hc
      (fun i (j : Fin n) => decide (Apart (x i j.castSucc) (x i j.succ)))
      (fun j => apart_bit hc (x:=fun i => x i j.castSucc) (y:=fun i => x i j.succ)
        (hf _) (hf _))
    rw [Fintype.card_fin] at ht
    refine (ht.mono (by unfold scanCost; exact Nat.mul_le_mul_right _ (Nat.le_succ n))).iff fun i => ?_
    simp only [decide_eq_true_eq,adjacent (hs i),Local]

theorem cutoff (hc : Constants A) {x : I → Fin n → Event (2^b) X}
    (hv : fields (code e b) x ⊆ A) (hs : ∀ i, Monotone (fun j => key (x i j))) (h : ℕ) :
    Has A (fun i => decide (live (x i) ≤ h)) 1 := by
  by_cases hh : h < n
  · let j : Fin n := ⟨h,hh⟩
    have hj := flag ((Bitonic.read _ x j).trans hv)
    exact ((Boolean.available hj).unary Bool.not).iff fun i => by
      rw [Bool.not_eq_true',decide_eq_true_eq,←Bool.not_eq_true,active_iff (hs i)]
      exact not_lt
  · have hl (i : I) : live (x i) ≤ h :=
      (List.length_filter_le _ _).trans (by simp; omega)
    exact ((Boolean.available (hc true)).mono (by decide)).iff (by simp [hl])

end Qatlib.Papers.LindbladSim16.MainResults.Events
