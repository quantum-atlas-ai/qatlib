/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Density
public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Bias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The root marginal of the true nonstationary chain

Root activation and rejection are estimated directly under the true
joint law. A leaf proposal changes neither the root nor its marginal,
regardless of previous correlations.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- Marginal mass of root one. -/
def active (p : State n → ℝ) := ∑ z : Bits n, p (true,z)

/-- Marginal mass of root zero. -/
theorem inactive_mass {p : State n → ℝ} (hp : ∑ z, p z = 1) :
    (∑ z : Bits n, p (false,z)) = 1-active p := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at hp
  unfold active
  linarith

/-- The two root values are initially equally likely. -/
theorem active_start (n : ℕ) : active (start n) = 1/2 := by
  have he : active (start n) = 1-active (start n) := inactive_mass (start_total n)
  linarith

private theorem as_value (p : State n → ℝ) :
    active p = value p (fun z => if z.1 then 1 else 0) := by
  rw [value,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [active]

/-- The chosen leaf can change without affecting the root marginal. -/
theorem active_leaf (p : State n → ℝ) (i : Fin n) (d : Bath) :
    active (push ⟨some i,d⟩ p) = active p := by
  rw [as_value,as_value,← adjoint]
  congr 1
  funext z
  rcases z with ⟨q,z⟩
  cases q <;> simp [step,proposal,propose]

/-- A root proposal updates the marginal by accepted moves from
root zero and rejections from root one. -/
theorem active_root (p : State n → ℝ) (d : Bath) :
    active (push ⟨none,d⟩ p) =
      (∑ z : Bits n, p (false,z)*d.accept (energy (true,z)-energy (false,z))) +
      ∑ z : Bits n, p (true,z)*(1-d.accept (energy (false,z)-energy (true,z))) := by
  simp only [active,push,proposal,Bool.not_true,sum_add_distrib]

/-- Bounds on the updated root marginal with the error from both
branches of the central-band estimate. -/
theorem root_bounds {s : ℕ} {a b : ℝ} (hn : (2*s+2)^2 ≤ n) (ha : 1 < a)
    {p : State n → ℝ} (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1)
    (hd : ∀ z, p z ≤ density b n) (d : Bath) :
    active (push ⟨none,d⟩ p) ∈ Set.Icc
      ((d.rate^block s n)^(s+2) * (1-active p) - 2*loss s n a b)
      ((d.rate^block s n)^s * (1-active p) + 2*loss s n a b) := by
  have h₀ := tail_cost (s := s) (p := fun z => p (false,z)) ha (fun z => hd (false,z))
  have h₁ := tail_cost (s := s) (p := fun z => p (true,z)) ha (fun z => hd (true,z))
  have hl := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (activate hn ha d z).1 (hp (false,z))
  have hu := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (activate hn ha d z).2 (hp (false,z))
  have hs := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (stay hn ha d z) (hp (true,z))
  have hh : 0 ≤ ∑ z : Bits n, p (true,z)*(1-d.accept (energy (false,z)-energy (true,z))) :=
    sum_nonneg fun z _ => mul_nonneg (hp _) (sub_nonneg.mpr (d.bounds _).2)
  have he : 0 ≤ ∑ z : Bits n, p (false,z)*tails s a z :=
    sum_nonneg fun z _ => mul_nonneg (hp _) (tails_nonneg _ ha _)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,inactive_mass ht] at hl
  simp only [mul_add,sum_add_distrib,← sum_mul,inactive_mass ht] at hu
  rw [active_root]
  constructor <;> linarith only [h₀,h₁,hl,hu,hs,hh,he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
