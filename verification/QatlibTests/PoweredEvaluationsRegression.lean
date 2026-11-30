/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PowerInterp15.PoweredEvaluations

set_option warningAsError true

open Polynomial Qatlib.Papers.PowerInterp15

example (d : ℕ) : Fintype.card (Fin d → Fin 2) = 2 ^ d :=
  card_root_labels 2 d

example (d m : ℕ) : Fintype.card (Fin d ⊕ Fin m) = d + m :=
  card_classical_query_slots d m

example {F : Type} [Field F] [Fintype F] [DecidableEq F] (f g : F[X]) (e m : ℕ)
    (candidates : Finset F[X]) (hg : g ∈ candidates) (xs : Fin m → F)
    (hgood : xs ∉ badSamples e m f candidates)
    (hagree : ∀ i, poweredEval e f (xs i) = poweredEval e g (xs i)) (x : F) :
    poweredEval e f x = poweredEval e g x :=
  oracleEquivalent_of_agrees_on_good_sample e m f g candidates hg xs hgood hagree x

example {F : Type} [Field F] {d : ℕ} {nodes : Fin d → F} (hn : Function.Injective nodes)
    (f : F[X]) (hf : f.Monic) (hd : f.degree = d) :
    monicInterpolant nodes (fun i => f.eval (nodes i)) = f :=
  monicInterpolant_of_eval hn f hf hd
