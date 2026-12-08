/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AltQAOAHad19.IndepMoves
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

/-!
# Controlled independent-set mixing

The controlled `X` rotation in [HadfieldEtAl2019], Eq. (24), acts on the
vertex bit when all adjacent bits are zero. Its matrix preserves the
subspace spanned by independent-set configurations.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Classical
open Qatlib.Foundations.GraphMoves.IndepInsert
open Qatlib.Papers.AltQAOAHad19.IndepMoves

namespace Qatlib.Papers.AltQAOAHad19.IndepMixer

variable {V : Type} [DecidableEq V]

/-- Toggle the bit at vertex `v` in a finite-set configuration. -/
def toggleVertex (v : V) (s : Finset V) : Finset V :=
  if v ∈ s then s.erase v else insert v s

/-- A toggle never leaves the target bit unchanged. -/
theorem toggle_vertex_ne (v : V) (s : Finset V) : toggleVertex v s ≠ s := by
  intro h
  by_cases hv : v ∈ s
  · have he : v ∈ toggleVertex v s := by rw [h]; exact hv
    have hz : v ∈ s.erase v := by simpa only [toggleVertex, hv, ite_true] using he
    exact Finset.notMem_erase _ _ hz
  · have he : v ∈ toggleVertex v s := by simp [toggleVertex, hv]
    exact hv (h ▸ he)

/-- Flipping the same vertex twice restores the original configuration. -/
theorem toggle_vertex_involutive (v : V) : Function.Involutive (toggleVertex v) := by
  intro s
  by_cases h : v ∈ s
  · simp [toggleVertex, h, Finset.insert_erase h]
  · simp [toggleVertex, h]

/-- Toggling a vertex leaves the membership of each other vertex unchanged. -/
theorem mem_toggle_vertex_of_ne {v w : V} (h : w ≠ v) (s : Finset V) :
    w ∈ toggleVertex v s ↔ w ∈ s := by
  by_cases hv : v ∈ s <;> simp [toggleVertex, hv, h]

/-- A loopless graph's neighbor control has the same value on both sides of a toggle. -/
theorem no_neighbor_toggle_iff (G : SimpleGraph V) (v : V) (s : Finset V) :
    NoSelectedNeighbor G v (toggleVertex v s : Set V) ↔ NoSelectedNeighbor G v (s : Set V) := by
  have forward (z : Finset V) (hn : NoSelectedNeighbor G v (z : Set V)) :
      NoSelectedNeighbor G v (toggleVertex v z : Set V) := by
    intro w hw
    by_cases hev : w = v
    · subst w
      exact G.irrefl
    · exact hn w ((mem_toggle_vertex_of_ne hev z).mp hw)
  exact ⟨fun h => toggle_vertex_involutive v s ▸ forward _ h, forward s⟩

/-- The graph condition preserves feasibility under a controlled toggle. -/
theorem independent_toggle {G : SimpleGraph V} {v : V} {s : Finset V}
    (hs : G.IsIndepSet (s : Set V)) (hn : NoSelectedNeighbor G v (s : Set V)) :
    G.IsIndepSet (toggleVertex v s : Set V) := by
  by_cases h : v ∈ s
  · simpa [toggleVertex, h, Finset.coe_erase] using removal_feasibility G (s : Set V) v hs
  · simpa [toggleVertex, h, Finset.coe_insert] using
      (insertion_feasibility G (s : Set V) v).2 ⟨hs, hn⟩

/-- The controlled `exp(-i β X)` block in the subset-indexed data basis. -/
noncomputable def independentMixer (G : SimpleGraph V) (v : V) (β : ℝ) :
    Matrix (Finset V) (Finset V) ℂ := fun x y =>
  if NoSelectedNeighbor G v (y : Set V) then
    if x = y then Real.cos β
    else if x = toggleVertex v y then -Complex.I * (Real.sin β : ℂ) else 0
  else if x = y then 1 else 0

/-- A controlled rotation has no entries from a feasible input into an
infeasible configuration. -/
theorem independent_mixer_zero_outside (G : SimpleGraph V) (v : V) (β : ℝ)
    (x y : Finset V) (hy : G.IsIndepSet (y : Set V))
    (hx : ¬ G.IsIndepSet (x : Set V)) :
    independentMixer G v β x y = 0 := by
  have hxy : x ≠ y := fun h => hx (h.symm ▸ hy)
  by_cases hn : NoSelectedNeighbor G v (y : Set V)
  · have hxt : x ≠ toggleVertex v y := fun h => hx (h.symm ▸ independent_toggle hy hn)
    simp [independentMixer, hn, hxy, hxt]
  · simp [independentMixer, hn, hxy]

/-- The partial mixer preserves support on feasible data basis states. -/
theorem independent_mixer_preserves_support [Fintype V] (G : SimpleGraph V) (v : V)
    (β : ℝ) (ψ : Finset V → ℂ)
    (hψ : ∀ y : Finset V, ¬ G.IsIndepSet (y : Set V) → ψ y = 0) :
    ∀ x : Finset V, ¬ G.IsIndepSet (x : Set V) → (independentMixer G v β).mulVec ψ x = 0 := by
  intro x hx
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_eq_zero
  intro y _
  change independentMixer G v β x y * ψ y = 0
  by_cases hy : G.IsIndepSet (y : Set V)
  · rw [independent_mixer_zero_outside G v β x y hy hx, zero_mul]
  · rw [hψ y hy, mul_zero]

/-- An enabled flip has the exact off-diagonal amplitude of the one-qubit
rotation and is nonzero whenever the sine is nonzero. -/
theorem independent_mixer_flip_amplitude (G : SimpleGraph V) (v : V)
    (β : ℝ) (s : Finset V) (h : NoSelectedNeighbor G v (s : Set V)) :
    independentMixer G v β (toggleVertex v s) s = -Complex.I * (Real.sin β : ℂ) := by
  simp [independentMixer, h, toggle_vertex_ne v s]


/-- An enabled transition toggles one vertex whose adjacent bits are all zero. -/
def EnabledStep (G : SimpleGraph V) (s t : Finset V) : Prop :=
  ∃ v, NoSelectedNeighbor G v (s : Set V) ∧ t = toggleVertex v s

/-- Each enabled transition can be reversed using the same vertex control. -/
theorem enabled_step_symmetric (G : SimpleGraph V) :
    ∀ ⦃s t : Finset V⦄, EnabledStep G s t → EnabledStep G t s := by
  rintro s t ⟨v, hv, rfl⟩
  exact ⟨v, (no_neighbor_toggle_iff G v s).2 hv, (toggle_vertex_involutive v s).symm⟩

/-- Starting from the feasible empty configuration, one can reach any
independent set by successively inserting its vertices. -/
theorem independent_path_from_empty (G : SimpleGraph V) (s : Finset V)
    (hs : G.IsIndepSet (s : Set V)) :
    Relation.ReflTransGen (EnabledStep G) ∅ s := by
  induction s using Finset.induction_on with
  | empty => exact .refl
  | @insert v s hn ih =>
    have hh : G.IsIndepSet (insert v (s : Set V)) := by
      simpa only [Finset.coe_insert] using hs
    obtain ⟨hi, hv⟩ := (insertion_feasibility G (s : Set V) v).mp hh
    exact (ih hi).tail ⟨v, hv, by simp [toggleVertex, hn]⟩

/-- The enabled transition graph connects every pair of independent sets. -/
theorem independent_path_between (G : SimpleGraph V) (s t : Finset V)
    (hs : G.IsIndepSet (s : Set V)) (ht : G.IsIndepSet (t : Set V)) :
    Relation.ReflTransGen (EnabledStep G) s t := by
  have rev {a b : Finset V} (h : Relation.ReflTransGen (EnabledStep G) a b) :
      Relation.ReflTransGen (EnabledStep G) b a := by
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      exact (Relation.ReflTransGen.single (enabled_step_symmetric G hstep)).trans ih
  exact (rev (independent_path_from_empty G s hs)).trans (independent_path_from_empty G t ht)



/-- The controlled mixing row is the unaltered amplitude when disabled, and
the sum of the original and flipped amplitudes with rotation weights when enabled. -/
theorem independent_mixer_mul_vec [Fintype V] (G : SimpleGraph V) (v : V) (β : ℝ)
    (ψ : Finset V → ℂ) (x : Finset V) :
    (independentMixer G v β).mulVec ψ x =
      if NoSelectedNeighbor G v (x : Set V) then
        (Real.cos β : ℂ) * ψ x + (-Complex.I * (Real.sin β : ℂ)) * ψ (toggleVertex v x)
      else ψ x := by
  classical
  change (∑ y, independentMixer G v β x y * ψ y) = _
  by_cases hx : NoSelectedNeighbor G v (x : Set V)
  · have hsum (z : Finset V) (f : Finset V → ℂ) :
        (∑ y, if z = y then f y else 0) = f z := by simp
    rw [ite_eq_left hx, ← hsum x (fun y => (Real.cos β : ℂ) * ψ y),
      ← hsum (toggleVertex v x) (fun y => (-Complex.I * (Real.sin β : ℂ)) * ψ y),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hxy : x = y
    · subst y
      simp [independentMixer, hx, toggle_vertex_ne v x]
    · by_cases ht : toggleVertex v x = y
      · subst y
        have htx := toggle_vertex_involutive v x
        have hy := (no_neighbor_toggle_iff G v x).2 hx
        simp [independentMixer, hy, hxy, htx]
      · have he : x ≠ toggleVertex v y := by
          intro he
          apply ht
          rw [he, toggle_vertex_involutive]
        simp [independentMixer, hxy, ht, he]
  · have hsum : (∑ y, if x = y then ψ y else 0) = ψ x := by simp
    rw [ite_eq_right hx, ← hsum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hxy : x = y
    · subst y
      simp [independentMixer, hx]
    · by_cases hy : NoSelectedNeighbor G v (y : Set V)
      · have he : x ≠ toggleVertex v y := by
          intro he
          apply hx
          rw [he]
          exact (no_neighbor_toggle_iff G v y).2 hy
        simp [independentMixer, hy, hxy, he]
      · simp [independentMixer, hy, hxy]

end Qatlib.Papers.AltQAOAHad19.IndepMixer
