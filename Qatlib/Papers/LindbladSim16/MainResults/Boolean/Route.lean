/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.All

@[expose] public section

/-!
# Conditional routing of arbitrary binary payloads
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

open Qatlib.Papers.LindbladSim16.MainResults.Bitonic (Compares low high)

theorem choose {x y : I → Reg b} (hp : p ∈ A)
    (hx : bits x ⊆ A) (hy : bits y ⊆ A) :
    Net A (bits (fun i => if p i then x i else y i)) (b*3) := by
  refine bitwise fun j => ?_
  exact (Has.choose (q:=fun i => x i j) (r:=fun i => y i j) hp
    (hx ⟨j,rfl⟩) (hy ⟨j,rfl⟩)).eq (fun i => by cases p i <;> simp)

theorem mux {e : X → Reg b} {x y : I → X} (hp : p ∈ A)
    (hx : bits (fun i => e (x i)) ⊆ A) (hy : bits (fun i => e (y i)) ⊆ A) :
    Net A (bits (fun i => e (if p i then x i else y i))) (b*3) := by
  simp only [apply_ite e]
  exact choose hp hx hy

/-- One comparison bit is computed once and controls every digit
in both outgoing records. -/
theorem compare_route (e : X → Reg b) (key : X → ℕ)
    (hc : ∀ (A : Signals I) (x y : I → X),
      bits (fun a => e (x a)) ⊆ A → bits (fun a => e (y a)) ⊆ A →
      Has A (fun i => decide (key (x i) ≤ key (y i))) k) :
    Compares e key I (k+(b*3+b*3)) := by
  intro A x y hx hy
  let p := fun i => decide (key (x i) ≤ key (y i))
  have hp : p ∈ A ∪ {p} := .inr rfl
  have hx' := hx.trans (Set.subset_union_left (t:={p}))
  have hy' := hy.trans (Set.subset_union_left (t:={p}))
  have he := (mux hp hx' hy').both (mux hp hy' hx')
  simp only [p,decide_eq_true_eq] at he
  exact Net.chain (hc A x y hx hy) he

end Qatlib.Papers.LindbladSim16.MainResults.Boolean
