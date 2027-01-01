/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Bitonic.Fields

@[expose] public section

/-!
# An explicit bound for the Boolean sorting network
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Bitonic

variable {I X : Type} {n d k b : ℕ}

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (bits Net Signals)

variable (code : X → Reg b) (key : X → ℕ) {A : Signals I}

variable (hc : Compares code key I k)

include hc

theorem merge_price (d : ℕ) (x : I → Fin (ports d) → X) :
    Net (fields code x) (fields code (fun a => merge key d (x a))) (ports d*d*k) := by
  induction d with
  | zero =>
    rw [mul_zero,zero_mul]
    exact Net.subset (by simp [merge])
  | succ d ih =>
    let f : I → Fin (ports d) → X := fun a => lower key (x a)
    let g : I → Fin (ports d) → X := fun a => upper key (x a)
    let S := fields code f ∪ fields code g
    have h₁ : Net (fields code x) S (ports d*k) := compare_layer code key hc x
    have h₂ := (ih f).left (D:=S) Set.subset_union_left
    have h₃ := (ih g).left (D:=S) Set.subset_union_right
    have h₄ := (h₂.both h₃).right (combine code)
    change Net _ (fields code (fun a => Fin.append (merge key d (f a)) (merge key d (g a)))) _
    refine (h₁.trans h₄).increase ?_
    rw [ports]
    nlinarith [Nat.zero_le (ports d*k)]

/-- On a power-of-two number of ports the network uses at most
one comparator price times the width times the squared binary depth. -/
theorem sort_price (d : ℕ) (x : I → Fin (ports d) → X) :
    Net (fields code x) (fields code (fun a => sort key d (x a))) (ports d*d^2*k) := by
  induction d with
  | zero =>
    simp only [Nat.zero_pow (by decide : 0 < 2),mul_zero,zero_mul]
    exact Net.subset (by simp [sort])
  | succ d ih =>
    let f := fun a => first (n:=ports d) (x a)
    let g := fun a => second (n:=ports d) (x a)
    let u := fun a => sort key d (f a)
    let v := fun a => sort key d (g a)
    let z : I → Fin (ports (d+1)) → X := fun a => Fin.append (u a) (reverse (v a))
    have h₁ := (ih f).left (subvector code (n:=ports d+ports d) x (Fin.castAdd (ports d)))
    have h₂ := (ih g).left (subvector code (n:=ports d+ports d) x (Fin.natAdd (ports d)))
    have h₃ := h₂.right (subvector code v Fin.rev)
    have h₄ := (h₁.both h₃).right (combine code (x:=u) (y:=fun a => reverse (v a)))
    have hz := merge_price code key hc (d+1) z
    change Net _ (fields code (fun a => merge key (d+1) (z a))) _
    refine (h₄.trans hz).increase ?_
    rw [ports]
    nlinarith [Nat.zero_le (ports d*d*k)]

end Qatlib.Papers.LindbladSim16.MainResults.Bitonic
