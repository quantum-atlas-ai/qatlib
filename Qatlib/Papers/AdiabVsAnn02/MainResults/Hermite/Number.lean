/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Dual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact harmonic ladder in the finite occupation basis
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

open Matrix
open StrongField (clip)
variable {f₁ g₁ f₂ g₂ : ℕ → ℝ}

/-- The nearest-neighbor expectation becomes the diagonal spin expectation. -/
theorem Dual.spin (h : Dual n f g) :
    2*(∑ j ∈ range n, Coherent.edge n j*g j*g (j+1)) =
      ∑ j ∈ range (n+1), ((n:ℝ)-2*j)*f j^2 := by
  rw [← StrongField.clip_hop,← StrongField.clip_polar,h,
    StrongField.turn_X ⟨le_rfl,zero_le_one⟩ zero_le_one (by norm_num),
    one_smul,zero_smul,add_zero,StrongField.turn_dot ⟨le_rfl,zero_le_one⟩]

/-- Unscaled spatial coupling from the two adjacent sites. -/
def pairCost (n : ℕ) (g : ℕ → ℝ) := ∑ i ∈ range n, Coherent.edge n i*g i*g (i+1)

/-- The full nearest-neighbor sum as a weighted discrete gradient. -/
theorem by_parts (n : ℕ) (σ : ℝ) (g : ℕ → ℝ) :
    kinetic n σ g =
      slope σ*(weighted n (fun i => prevEdge n i+Coherent.edge n i) g-2*pairCost n g) := by
  rw [weighted,links,pairCost,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

/-- Harmonic energy at occupation number j. -/
def number (σ : ℝ) (j : ℕ) := slope σ*(2*j+1)

/-- The oscillator potential after extracting the harmonic ladder. -/
def residual (σ a x : ℝ) := quartic a x-slope σ/2*(x/σ)^2

/-- Decompose the auxiliary Hamiltonian in the position basis. -/
theorem separate (hs : 0 < σ) (n : ℕ) (a : ℝ) (g : ℕ → ℝ) :
    cost n σ a g =
      slope σ*(N n*mass₁ n g-2*pairCost n g)+
        weighted n (fun i => residual σ a (location n σ i)) g := by
  have hv : weighted n (field n σ a) g = weighted n (fun i => residual σ a (location n σ i)) g+
      slope σ*(N n*mass₁ n g-weighted n (fun i => prevEdge n i+Coherent.edge n i) g) := by
    rw [weighted,weighted,mass₁,weighted,mul_sum,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [field,error_eq (Nat.le_of_lt_succ (mem_range.mp hi)),residual,location,
      mul_div_cancel_left₀ _ hs.ne']
    ring
  rw [cost,hv,by_parts]
  ring

/-- The dual form has an exact diagonal harmonic term independent of size. -/
theorem Dual.number_cost (h : Dual n f g) (hs : 0 < σ) (a : ℝ) :
    cost n σ a g =
      weighted n (number σ) f+weighted n (fun i => residual σ a (location n σ i)) g := by
  rw [separate hs,h.mass,pairCost,h.spin]
  congr 1
  rw [weighted,mass₁,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [N,number]
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
