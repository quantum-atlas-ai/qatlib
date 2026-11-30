/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MoscaThesis99.GeneratorKernel

set_option warningAsError true

open Qatlib.Papers.MoscaThesis99

example {G : Type} [AddCommGroup G] {k q : ℕ} [NeZero q] (g : Fin k → G)
    (hs : AddSubgroup.closure (Set.range g) = ⊤) (ho : ∀ i, addOrderOf (g i) ∣ q) :
    Nat.card G = q ^ k / Nat.card (generatorEvaluation g
      (annihilates_of_generator_orders g hs ho)).ker :=
  group_order_from_generator_kernel g hs ho

example {k q : ℕ} (g : Fin k → ZMod 2) (h : ∀ x : ZMod 2, q • x = 0) (i : Fin k) :
    generatorEvaluation g h (fun j => if j = i then 1 else 0) = g i :=
  generator_evaluation_basis g h i
