/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeScale
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpinEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transforming the neighboring spin entries

Multiplication by the square roots of binomial masses transforms
the spin matrix into a weighted nearest-neighbor operator.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Coherent Finset Real Set
variable {n w : ℕ} {d s p : ℝ}

/-- Positive comparison amplitude for an interior bias. -/
def root (n : ℕ) (p : ℝ) (w : ℕ) := √(mass n p w)

/-- Comparison coordinates of a vector in the physical sector. -/
def dress (n : ℕ) (p : ℝ) (f : ℕ → ℝ) : Fin (n+1) → ℝ :=
  fun i => root n p i.val * f i.val

/-- On the physical layers the comparison amplitude never vanishes. -/
theorem root_pos (hp : p ∈ Ioo (0:ℝ) 1) (hw : w ≤ n) : 0 < root n p w :=
  sqrt_pos.mpr (mass_pos hp hw)

/-- The amplitude has precisely the binomial squared magnitude. -/
theorem root_sq (hp : p ∈ Ioo (0:ℝ) 1) (hw : w ≤ n) :
    root n p w^2 = mass n p w := sq_sqrt (mass_pos hp hw).le

/-- Every physical vector admits comparison coordinates. -/
theorem represent (hp : p ∈ Ioo (0:ℝ) 1) (v : Fin (n+1) → ℝ) :
    ∃ f, v = dress n p f := by
  let f (w : ℕ) := if h : w < n+1 then v ⟨w,h⟩/root n p w else 0
  refine ⟨f,?_⟩
  funext i
  simp only [dress,f,dite_eq_left i.isLt,Fin.eta]
  exact (mul_div_cancel₀ _ (root_pos hp (by omega : i.val ≤ n)).ne').symm

/-- The Euclidean inner product becomes a binomial expectation. -/
theorem inner (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) (f g : ℕ → ℝ) :
    dress n p f ⬝ᵥ dress n p g = average n p (fun w => f w*g w) := by
  simp only [dotProduct,dress,average]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← root_sq hp (by omega : i.val ≤ n)]
  ring

/-- The squared norm becomes the second moment. -/
theorem norm (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    ∑ i, (dress n p f i)^2 = average n p (fun w => f w^2) := by
  simpa only [sq,dotProduct] using inner hp n f f

private theorem balance (hw : w < n) (p : ℝ) :
    mass n p (w+1)*((w:ℝ)+1)*(1-p) = mass n p w*((n:ℝ)-w)*p := by
  cases n with
  | zero => omega
  | succ n =>
    rw [occupied,Nat.cast_succ,vacant (by omega : w ≤ n)]
    ring

private theorem edge_sq (hw : w < n) :
    edge n w^2 = ((w:ℝ)+1)*((n:ℝ)-w) := by
  have h : (w:ℝ) < n := by exact_mod_cast hw
  exact sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr h.le))

/-- Physical hopping to the next layer after conjugation. -/
theorem upward (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1) (hw : w < n) :
    (1-s)*d/2 * edge n w * root n (bias d s) (w+1) =
      root n (bias d s) w * scale d s * ((n:ℝ)-w) * bias d s := by
  have hp := interior hd hs
  have h₀ := root_pos hp (by omega : w+1 ≤ n)
  have h₁ := root_pos hp hw.le
  have h₂ := scale_pos hd hs
  have h₃ := hp.1
  have h₄ := sub_pos.mpr hs.2
  have h₅ : 0 < (n:ℝ)-w := sub_pos.mpr (by exact_mod_cast hw)
  apply (sq_eq_sq₀ (by unfold edge; positivity) (by positivity)).mp
  simp only [mul_pow,edge_sq hw,root_sq hp hw.le,root_sq hp (by omega : w+1 ≤ n)]
  rw [hopping hd hs]
  linarith only [congrArg (fun z => scale d s^2*bias d s*((n:ℝ)-w)*z)
    (balance hw (bias d s))]

/-- Physical hopping to the previous layer after conjugation. -/
theorem downward (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1) (hw : w < n) :
    (1-s)*d/2 * edge n w * root n (bias d s) w =
      root n (bias d s) (w+1) * scale d s * ((w:ℝ)+1) * (1-bias d s) := by
  have hp := interior hd hs
  have h₀ := root_pos hp (by omega : w+1 ≤ n)
  have h₁ := root_pos hp hw.le
  have h₂ := scale_pos hd hs
  have h₃ := sub_pos.mpr hp.2
  have h₄ := sub_pos.mpr hs.2
  apply (sq_eq_sq₀ (by unfold edge; positivity) (by positivity)).mp
  simp only [mul_pow,edge_sq hw,root_sq hp hw.le,root_sq hp (by omega : w+1 ≤ n)]
  rw [hopping hd hs]
  linarith only [congrArg (fun z => scale d s^2*(1-bias d s)*((w:ℝ)+1)*z)
    (balance hw (bias d s))]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
