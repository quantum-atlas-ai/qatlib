/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.CycleLaw
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.JointScore
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The low-girth alternative in a regular sampling example

On the same number of vertices as the ring, choose disjoint
triangles instead. With all signs negative no computational
basis string can satisfy more than two thirds of these clauses.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling

open Definitions

variable {m : ℕ}

/-- Cyclic successor within each of m disjoint triples. -/
def triangles (m : ℕ) : Equiv.Perm (Fin (m*3)) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin m)) (turn 1)).trans finProdFinEquiv)

private theorem step (i : Fin m) (j : Fin 3) :
    triangles m (finProdFinEquiv (i,j)) = finProdFinEquiv (i,j+1) := by
  simp only [triangles, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Every generated pair in the triple decomposition is nondegenerate. -/
theorem triangles_ne (i : Fin (m*3)) : i ≠ triangles m i := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [step]
  exact fun h => turn_ne (n := 1) b (congrArg Prod.snd (finProdFinEquiv.injective h))

/-- The three clauses of each triangle are different, including
when regarded as unordered pairs. -/
theorem triangles_distinct (m : ℕ) : Function.Injective (pairs (triangles m)) := by
  apply pair_injective
  intro i
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [step,step]
  have hn : ∀ j : Fin 3, j ≠ j + 1 + 1 := by decide
  exact fun h => hn b (congrArg Prod.snd (finProdFinEquiv.injective h))

private theorem three (a b c : Bool) :
    (1 + spin true * (spin a * spin b)) / 2 +
    (1 + spin true * (spin b * spin c)) / 2 +
    (1 + spin true * (spin c * spin a)) / 2 ≤ 2 := by
  cases a <;> cases b <;> cases c <;> norm_num [spin]

/-- At most two negative clauses per triangle can be satisfied by
any assignment on the full set of sites. -/
theorem triangle_score (x : Fin (m*3) → Bool) :
    score (pairs (triangles m)) (fun _ => true) x ≤ (m:ℝ) * 2 := by
  have h (e : Fin (m*3)) :
      parity (pairs (triangles m) e) x = spin (x e) * spin (x (triangles m e)) := by
    simp [parity, pairs, triangles_ne e]
  simp only [score,signedSpin,h]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine le_trans (b := ∑ _ : Fin m, (2:ℝ)) ?_ (by simp)
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Fin.sum_univ_three, step]
  exact three (x (finProdFinEquiv (i,0))) (x (finProdFinEquiv (i,1)))
    (x (finProdFinEquiv (i,2)))

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling
