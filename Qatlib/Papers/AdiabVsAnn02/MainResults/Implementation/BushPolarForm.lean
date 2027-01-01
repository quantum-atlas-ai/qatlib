/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushPolarize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact weighted identity on the two physical chains

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X T₁ W : ℕ → ℝ} {C M : ℝ} {v w : ℝ × ℝ} {u₁ u₂ : ℕ → ℝ × ℝ}
open Matrix

/-- The term produced by differences of the real weight. -/
def charge (n : ℕ) (s : ℝ) (W : ℕ → ℝ) (u : ℕ → ℝ × ℝ) :=
  ∑ i ∈ range n, conduct n s i*(W (i+1)-W i)^2*pair₂ (u i) (u (i+1))

/-- Site and edge polarization at all indices, including unpaired endpoints. -/
theorem polar_form (n : ℕ) (s β : ℝ) (W : ℕ → ℝ) (u : ℕ → ℝ × ℝ) :
    form n s β (repeated W u+u)-form n s β (repeated W u)-form n s β u =
      2*(form n s β (amplify W u)-charge n s W u) := by
  have hh := sum_congr (rfl : range (n+1) = range (n+1)) fun i _ =>
    layer_identity n i s β (W i) (u i)
  have ht := sum_congr (rfl : range n = range n) fun i _ =>
    bond_identity n i s (W i) (W (i+1)) (u i) (u (i+1))
  simp only [sum_sub_distrib,← mul_sum] at hh ht
  simp only [form,charge,repeated,amplify,Pi.add_apply]
  linarith only [hh,ht]

/-- Dot product with the twice-weighted vector equals the new mass. -/
theorem weighted_dot (n : ℕ) (W : ℕ → ℝ) (u : ℕ → ℝ × ℝ) :
    vector n (repeated W u) ⬝ᵥ vector n u = total n (amplify W u) := by
  rw [← vector_total,dotProduct]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z.1 = 0 <;> simp [vector,hz,repeated,amplify] <;> ring

/-- Addition in the layer representation is literal addition in the basis. -/
theorem vector_add (n : ℕ) (u v : ℕ → ℝ × ℝ) : vector n (u+v) = vector n u+vector n v := by
  simpa only [one_smul] using vector_linear n u v 1 1

/-- The polarization of the physical norm tested on a twice-weighted vector. -/
theorem polar_mass (n : ℕ) (W : ℕ → ℝ) (u : ℕ → ℝ × ℝ) :
    total n (repeated W u+u)-total n (repeated W u)-total n u =
      2*total n (amplify W u) := by
  simp only [total,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [repeated,amplify,mass₂,Pi.add_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
