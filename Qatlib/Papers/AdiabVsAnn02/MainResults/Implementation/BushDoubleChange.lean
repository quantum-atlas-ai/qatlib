/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushDualForm
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An exact double commutator for polynomial occupation weights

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

/-- Multiplication by the kth power of one plus the occupation. -/
def raised (k : ℕ) (f : ℕ → ℝ) (i : ℕ) := mark i^k*f i

/-- Squared difference of the two weight values applied to the input. -/
def twice (k i : ℕ) (f : ℕ → ℝ) (j : ℕ) := (mark i^k-mark j^k)^2*f j

/-- The occupation Hamiltonian is linear in both the diagonal and off-diagonal terms. -/
theorem act_combo (n : ℕ) (a x y : ℝ) (f g : ℕ → ℝ) :
    act n a (x • f+y • g) = x • act n a f+y • act n a g := by
  funext i
  simp only [act,remainder_combo,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Exact operator evaluation on one weighted difference, with i held fixed. -/
theorem twice_row (n k i : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    act n a (twice k i f) i = (mark i^k)^2*act n a f i -
      2*mark i^k*act n a (raised k f) i+act n a (raised k (raised k f)) i := by
  have he : twice k i f =
      ((mark i^k)^2 • f+(-2*mark i^k) • raised k f)+raised k (raised k f) := by
    funext j
    simp only [twice,raised,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,act_add,act_combo]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- A second difference cancels the unbounded diagonal exactly. -/
theorem twice_off (n k i : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    act n a (twice k i f) i = remainder n a (twice k i f) i := by
  simp [act,twice]

/-- Discrete weighted energy identity, with a double commutator and no
unspecified endpoint terms. -/
theorem double_change (n k : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    (∑ i ∈ range (n+1), f i*remainder n a (twice k i f) i) =
      2*(dot n (raised k (raised k f)) (act n a f)-dot n (raised k f) (act n a (raised k f))) := by
  have he : (∑ i ∈ range (n+1), f i*remainder n a (twice k i f) i) =
      dot n (raised k (raised k f)) (act n a f)-2*dot n (raised k f) (act n a (raised k f))+
        dot n f (act n a (raised k (raised k f))) := by
    simp only [dot,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← twice_off,twice_row]
    simp only [raised]
    ring
  rw [he,act_symm n a f]
  ring

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
