/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Bitonic.Price

@[expose] public section

/-!
# Charging Boolean formulas against an existing set of signals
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

/-- A derivation for a single specified output bit. -/
def Has (A : Signals I) (p : I → Bool) (k : ℕ) := Net A {p} k

/-- Constants are physically present in the input code. -/
def Constants (A : Signals I) := ∀ b, (fun _ => b) ∈ A

theorem constants (e : I ↪ Reg n) : Constants (source e) :=
  fun b => .inr ⟨b,rfl⟩

theorem Constants.mono (h : Constants A) (hs : A ⊆ B) : Constants B :=
  fun b => hs (h b)

theorem available (hp : p ∈ A) : Has A p 0 :=
  Net.subset (Set.singleton_subset_iff.mpr hp)

theorem Has.mono (hp : Has A p a) (h : a ≤ b) : Has A p b :=
  Net.increase hp h

theorem Has.from_subset (hp : Has A p a) (h : A ⊆ B) : Has B p a :=
  Net.left hp h

theorem Has.eq (hp : Has A p a) (he : ∀ i, p i = q i) : Has A q a :=
  (funext he : p = q) ▸ hp

theorem Has.iff (hp : Has A p a) (he : ∀ i, p i = true ↔ q i = true) : Has A q a :=
  hp.eq fun i => Bool.eq_iff_iff.mpr (he i)

theorem Has.unary (hp : Has A p a) (f : Bool → Bool) :
    Has A (fun i => f (p i)) (a+1) :=
  Net.trans hp (Net.cell (A:={p}) (p:=p) (q:=p) rfl rfl (fun x _ => f x))

theorem Has.binary (hp : Has A p a) (hq : Has A q b) (f : Bool → Bool → Bool) :
    Has A (fun i => f (p i) (q i)) (a+b+1) :=
  (Net.both hp hq).trans (Net.cell (A:={p} ∪ {q}) (p:=p) (q:=q) (.inl rfl) (.inr rfl) f)

theorem Has.choose {r : I → Bool} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) :
    Has A (fun i => if p i then q i else r i) 3 := by
  have ht := (available hp).binary (available hq) (fun x y => x && y)
  have hf := (available hp).binary (available hr) (fun x y => !x && y)
  exact (ht.binary hf Bool.or).eq (fun i => by cases p i <;> simp)

theorem Has.and_iff {F G : I → Prop} [DecidablePred F] [DecidablePred G] (hp : Has A (fun i => decide (F i)) a)
    (hq : Has A (fun i => decide (G i)) b) :
    Has A (fun i => decide (F i ∧ G i)) (a+b+1) :=
  (hp.binary hq Bool.and).iff (by simp)

end Qatlib.Papers.LindbladSim16.MainResults.Boolean
