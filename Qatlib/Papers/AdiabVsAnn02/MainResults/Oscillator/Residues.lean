/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Sample
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact partition by residues inside a translated interpolation window
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

private theorem batches (m p l : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (p*m), f (l+j)) =
      ∑ i ∈ range m, ∑ k ∈ range p, f (l+(p*i+k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

/-- Group the supported summands by their phase in a coarse interval. -/
theorem by_residue (p m l : ℕ) (hl : l+p*m ≤ n) (f : ℕ → ℝ)
    (hf : ∀ i, i < l ∨ l+p*m ≤ i → f i = 0) :
    (∑ i ∈ range n, f i) = ∑ k ∈ range p, ∑ i ∈ range m, f (l+(p*i+k)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hl
  have ht : (∑ i ∈ range r, f (l+p*m+i)) = 0 :=
    sum_eq_zero fun _ _ => hf _ (Or.inr (Nat.le_add_right _ _))
  have hu : (∑ i ∈ range l, f i) = 0 :=
    sum_eq_zero fun _ hi => hf _ (Or.inl (mem_range.mp hi))
  rw [sum_range_add,ht,add_zero,sum_range_add,hu,zero_add,batches,sum_comm]

/-- Endpoint cancellation on each residue. -/
theorem Dirichlet.shifted (hf : Dirichlet m f) (c : ℕ → ℝ) :
    (∑ i ∈ range m, c (i+1)*f (i+1)^2) = weighted m c f ∧
    (∑ i ∈ range m, c i*f i^2) = weighted m c f := by
  constructor
  · rw [weighted,sum_range_succ',hf.1];simp
  rw [weighted,sum_range_succ,hf.2];simp

/-- A convex combination of adjacent weighted nodal squares preserves
the total mass when the weight moves with the endpoint. -/
theorem Dirichlet.chords (hf : Dirichlet m f) (t : ℝ) (c : ℕ → ℝ) :
    (∑ i ∈ range m, chord t (c i*f i^2) (c (i+1)*f (i+1)^2)) = weighted m c f := by
  obtain ⟨hl,hr⟩ := hf.shifted c
  simp only [chord,sum_add_distrib,← mul_sum,hl,hr]
  ring

/-- The squared differences of the interpolant have a precise scaling law. -/
theorem Dirichlet.sample_jumps (hf : Dirichlet m f) (hp : 0 < p) (hl : l+p*m ≤ n) :
    jumps n (sample m l p f) = jumps m f/p := by
  unfold jumps
  rw [by_residue p m l hl]
  · refine Eq.trans (sum_congr rfl (g := fun _ =>
      (∑ i ∈ range m, (f (i+1)-f i)^2)/(p:ℝ)^2) fun j hj => ?_) ?_
    · rw [sum_div]
      refine sum_congr rfl fun i hi => ?_
      rw [sample_step hp (mem_range.mp hi) (mem_range.mp hj),div_pow]
    rw [sum_const,card_range,nsmul_eq_mul]
    field_simp
  intro i hi
  rw [hf.outer hp (show i+1 ≤ l ∨ l+p*m ≤ i+1 by omega),
    hf.outer hp (show i ≤ l ∨ l+p*m ≤ i by omega),sub_self]
  norm_num

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
