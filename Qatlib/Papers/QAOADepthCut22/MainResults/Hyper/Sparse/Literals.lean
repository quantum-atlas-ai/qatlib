/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Slices
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.LevelFlip
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Literal signs in Eq. (8.1) of reference 31

The sparse Hamiltonian there carries an independent Rademacher at
each tuple position and an initial minus sign. It is exactly equivalent
to one uniform sign per clause. The transformation is applied once to
the shared list, so the two instances share its signs.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open scoped BigOperators Classical

/-- Uncompressed clause with one sign for every literal. -/
abbrev Literal (V : Type) (k : ℕ) := (Fin (k+1) → V) × (Fin (k+1) → Bool)

variable {V E : Type} {k : ℕ}

/-- For fixed trailing signs the first literal encodes the signed
interaction bijectively. -/
def flipFirst (s : Fin k → Bool) (b : Bool) :=
  if (∏ i, spin (s i)) = 1 then !b else b

/-- Recovering the first literal uses the same rule. -/
theorem flip_twice (s : Fin k → Bool) (b : Bool) : flipFirst s (flipFirst s b) = b := by
  unfold flipFirst
  split <;> simp

/-- The sign in the compressed tuple absorbs the overall minus sign. -/
theorem compressed_spin (s : Fin (k+1) → Bool) :
    spin (flipFirst (fun i => s i.succ) (s 0)) = -(∏ i, spin (s i)) := by
  have h : (∏ i : Fin k, spin (s i.succ))^2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => by cases hs : s i.succ <;> norm_num [spin]
  rw [Fin.prod_univ_succ]
  rcases sq_eq_one_iff.mp h with h|h
  · simp [flipFirst,h,spin_not]
  · norm_num [flipFirst,h]

/-- Keep the k trailing signs as unused independent coordinates. -/
def compress (V : Type) (k : ℕ) : Literal V k ≃ Signed V k × (Fin k → Bool) where
  toFun z := ((z.1,flipFirst (fun i => z.2 i.succ) (z.2 0)),fun i => z.2 i.succ)
  invFun z := (z.1.1,Fin.cons (flipFirst z.2 z.1.2) z.2)
  left_inv z := by
    apply Prod.ext
    · rfl
    · funext i
      cases i using Fin.cases <;> simp [flip_twice]
  right_inv z := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · simp [flip_twice]
    · funext i
      simp

variable [Fintype E]

/-- Unnormalized signed energy in reference 31, with every literal
position counted even when sites repeat. -/
def literalEnergy (z : E → Literal V k) (x : V → Bool) :=
  -(∑ e, ∏ i, spin ((z e).2 i) * spin (x ((z e).1 i)))

/-- Identity of the energy functions before any probabilistic reasoning. -/
theorem compress_energy (z : E → Literal V k) :
    literalEnergy z = evaluate (fun e => (compress V k (z e)).1) := by
  funext x
  rw [literalEnergy,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  change -(∏ i, spin ((z e).2 i) * spin (x ((z e).1 i))) =
    spin (flipFirst (fun i => (z e).2 i.succ) ((z e).2 0)) * ∏ i, spin (x ((z e).1 i))
  rw [compressed_spin,Finset.prod_mul_distrib,neg_mul]

/-- Exact equality of all energy statistics for the uniform literal
and uniform clause-sign laws. -/
theorem literal_average [DecidableEq E] [Fintype V] (f : ((V → Bool) → ℝ) → ℝ) :
    (𝔼 z : E → Literal V k, f (literalEnergy z)) =
      𝔼 z : E → Signed V k, f (evaluate z) := by
  let e := (Equiv.arrowCongr (Equiv.refl E) (compress V k)).trans
    (Equiv.arrowProdEquivProdArrow E (fun _ => Signed V k) (fun _ => Fin k → Bool))
  rw [Fintype.expect_equiv e (fun z => f (literalEnergy z))
    (fun z => f (evaluate z.1)) (fun z => congrArg f (compress_energy z))]
  rw [average_product]
  simp only [Fintype.expect_const]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
