/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic.Perron
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Evolution

@[expose] public section

/-!
# Perron hypotheses for the original bit mixer

The positive transitions are the edges of the full Boolean cube.
Connectivity is proved even for the register with no sites.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic

open scoped InnerProductSpace Topology
open Filter Set Metric

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}


open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

variable (V : Type) [DecidableEq V] [Fintype V]

/-- The graph of single-spin flips, using the same update as the gates. -/
def cube : SimpleGraph (V → Bool) where
  Adj x y := ∃ i, toggle i x = y
  symm := ⟨by rintro x y ⟨i,rfl⟩;exact ⟨i,toggle_twice _ _⟩⟩
  loopless := ⟨by
    rintro x ⟨i,h⟩
    have hi := congrFun h i
    simp [toggle] at hi⟩

omit [Fintype V] in
private theorem reachable (s : Finset V) (x y : V → Bool) (h : ∀ i ∉ s, x i = y i) :
    (cube V).Reachable x y := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he : x = y := funext fun i => h i (by simp)
    rw [he]
  | @insert i s hi ih =>
    by_cases he : x i = y i
    · apply ih x
      intro j hj
      by_cases hji : j = i
      · exact hji ▸ he
      · exact h j (by simp [hji,hj])
    · have hx : (cube V).Adj x (toggle i x) := ⟨i,rfl⟩
      refine hx.reachable.trans (ih _ ?_)
      intro j hj
      by_cases hji : j = i
      · subst j
        simp only [toggle,Function.update_self]
        cases hx : x i <;> cases hy : y i <;> simp_all
      · rw [toggle,Function.update_of_ne hji]
        exact h j (by simp [hji,hj])

/-- Every pair of configurations can be connected by spin flips. -/
theorem cube_connected : (cube V).Connected := by
  exact ⟨fun x y => reachable V Finset.univ x y (by simp)⟩

/-- All mixer entries are nonnegative and each cube edge has positive weight. -/
theorem mixer_weight (x y : V → Bool) :
    ∃ w : ℝ, 0 ≤ w ∧ mixer V x y = (w:ℂ) ∧ ((cube V).Adj x y → 0 < w) := by
  let f := fun i => if toggle i x = y then (1:ℝ) else 0
  have hn (i) : 0 ≤ f i := by unfold f;split <;> simp
  refine ⟨∑ i, f i,Finset.sum_nonneg fun i _ => hn i,?_,?_⟩
  · simp [mixer,Matrix.sum_apply,f,bitX]
  · rintro ⟨i,hi⟩
    exact Finset.sum_pos' (fun j _ => hn j) ⟨i,Finset.mem_univ _,by simp [f,hi]⟩

end Qatlib.Papers.QAOAOrig14.MainResults.Adiabatic
