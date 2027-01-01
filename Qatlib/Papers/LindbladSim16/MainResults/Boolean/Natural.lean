/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.Read

@[expose] public section

/-!
# Reading the binary count and dyadic position registers
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Boolean

open scoped Classical
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Wires (bits source Net Signals)

variable {I J X : Type} {n k b a c d : ℕ}
variable {A B : Signals I} {p q : I → Bool}

open Qatlib.Papers.LindbladSim16.MainResults.Native (pair many space)
open Qatlib.Papers.LindbladSim16.MainResults.Proposal (Reads)

open Qatlib.Papers.LindbladSim16.MainResults.Proposal (countCode)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (timeCode)

theorem time_digits {x : I → Fin (2^b)}
    (hx : bits (fun i => timeCode b (x i)) ⊆ A) :
    Digits A b (fun i => (x i).val) := by
  refine ⟨fun i => (x i).isLt,?_⟩
  intro j hj
  exact hx ⟨Native.offset 0 b ⟨j,hj⟩,funext fun i => Rejection.time_read _ _⟩

theorem count_digits {x : I → Fin (n+1)}
    (hx : bits (fun i => countCode n (x i)) ⊆ A) :
    Digits A (Nat.clog 2 (n+1)) (fun i => (x i).val) := by
  refine ⟨fun i => (x i).isLt.trans_le (Nat.le_pow_clog one_lt_two _),?_⟩
  intro j hj
  let v : Fin (Nat.clog 2 (n+1)) := ⟨j,hj⟩
  exact hx ⟨Fin.natAdd 2 v,funext fun i =>
    Native.suffix_read ![false,false] (Addressed.binary (n+1) (x i)) v⟩

theorem count_lt (hc : Constants A) {x : I → Fin (n+1)}
    (hx : bits (fun i => countCode n (x i)) ⊆ A) (j : Fin n) :
    Has A (fun i => decide (j.val < (x i).val)) (4*Nat.clog 2 (n+1)+1) := by
  have hj : Digits A (Nat.clog 2 (n+1)) (fun _ : I => j.val) :=
    ⟨fun _ => (j.isLt.trans (Nat.lt_succ_self _)).trans_le
      (Nat.le_pow_clog one_lt_two _),fun _ _ => hc _⟩
  have he := le hc (count_digits hx) hj
  exact (he.unary Bool.not).iff (by simp)

theorem le_from (hp : p ∈ A) {x y : I → ℕ}
    (hx : Digits A b x) (hy : Digits A b y) :
    Has A (fun i => decide (x i ≤ y i)) (2+4*b) := by
  refine (constants_from hp).chain ?_
  exact le (fun _ => .inr ⟨_,rfl⟩) ⟨hx.1,fun j hj => .inl (hx.2 j hj)⟩
    ⟨hy.1,fun j hj => .inl (hy.2 j hj)⟩

end Qatlib.Papers.LindbladSim16.MainResults.Boolean
