/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinRelabel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A rigidity criterion independent of the ordering of coordinates

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A : Type} {L : Board A} {i j k : Fin 3} {a b : A}

variable {σ : Equiv.Perm (Fin 3)} {π : Fin 3 → Equiv.Perm A}
variable {f : graph L ≃g graph L}

/-- The cell score is invariant under the coordinate action. -/
theorem score_preserved (hf : Acts f σ π) (x : Cell L) :
    score L x.val = score L (f x).val := by
  rw [← cell_label hf x]
  exact Nat.card_congr (Equiv.subtypeEquiv (relabel σ π) (alt_iff hf x.val))

/-- The score histogram follows the image of an entire line. -/
theorem hist_preserved (hf : Acts f σ π) (i : Fin 3) (a : A) :
    hist L i a = hist L (σ i) (π i a) := by
  let e : Line L i a ≃ Line L (σ i) (π i a) :=
    Equiv.subtypeEquiv f.toEquiv (fun x => by
      change x.val i = a ↔ (f x).val (σ i) = π i a
      rw [hf x i,(π i).injective.eq_iff])
  funext d
  exact Nat.card_congr (Equiv.subtypeEquiv e (fun x => by
    change score L x.val.val = d ↔ score L (f x.val).val = d
    rw [score_preserved hf]))

/-- Distinct histograms for all three families of lines guarantee a
trivial automorphism group for the underlying graph. -/
theorem rigid_of_separates [Fintype A] (hn : 6 < Fintype.card A) (hs : Separates L) :
    Rigid L := by
  intro f x
  obtain ⟨σ,π,hf⟩ := acts hn f
  apply Subtype.ext
  funext i
  obtain ⟨hi,hπ⟩ := hs _ _ _ _ (hist_preserved hf i (x.val i))
  have hx := hf x i
  rw [← hi,← hπ] at hx
  exact hx

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
