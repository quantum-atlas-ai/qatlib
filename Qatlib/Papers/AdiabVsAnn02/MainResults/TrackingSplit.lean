/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.TrackingTrials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Low-energy states supported on opposite sides of the cut

A balanced eigenvector has half its probability on each side.
After normalization the two restrictions have total energy equal
to the combined energy of the original and signed vectors. The
exponentially small cut estimate therefore applies to both states.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking

open Real Matrix Finset Coherent Tunneling
variable {n : ℕ} {s : ℝ} {v : Fin (n+1) → ℝ}

/-- Left restriction normalized when the original vector is balanced. -/
def left (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  if i.val ≤ cut n then √2*v i else 0

/-- Right restriction normalized when the original vector is balanced. -/
def right (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  if i.val ≤ cut n then 0 else √2*v i

/-- Scale of the short interval used in the tracking argument. -/
def width (n : ℕ) := rate^(n/100)

/-- Both restricted vectors are normalized. -/
theorem split_norm (hv : ∑ i, (v i)^2 = 1) (hb : imbalance v = 0) :
    (∑ i, (left v i)^2) = 1 ∧ (∑ i, (right v i)^2) = 1 := by
  have hl (i : Fin (n+1)) : (left v i)^2 = (v i)^2 + v i * flip v i := by
    unfold left Tunneling.flip
    split
    · rw [mul_pow,sq_sqrt (by norm_num)]
      ring
    · ring
  have hr (i : Fin (n+1)) : (right v i)^2 = (v i)^2 - v i * flip v i := by
    unfold right Tunneling.flip
    split
    · ring
    · rw [mul_pow,sq_sqrt (by norm_num)]
      ring
  have ho : ∑ i, v i * flip v i = 0 := (flip_dot v).trans hb
  simp only [hl,hr,sum_add_distrib,sum_sub_distrib,hv,ho,add_zero,sub_zero,and_self]

/-- The sum of restricted energies includes the signed vector's energy
with the same physical normalization. -/
theorem split_energy (v : Fin (n+1) → ℝ) (s : ℝ) :
    energy (left v) s + energy (right v) s = energy v s + energy (flip v) s := by
  let A := symH 3 n s
  have hh (i j : Fin (n+1)) :
      left v i*(A i j*left v j) + right v i*(A i j*right v j) =
        v i*(A i j*v j) + flip v i*(A i j*flip v j) := by
    have he : √2^2*(v i*A i j*v j) = 2*(v i*A i j*v j) := by rw [sq_sqrt (by norm_num)]
    by_cases hi : i.val ≤ cut n <;> by_cases hj : j.val ≤ cut n <;>
      simp only [left,right,Tunneling.flip,hi,hj,ite_true,ite_false] <;> linarith only [he]
  unfold energy
  rw [← mul_add,← mul_add]
  congr 1
  simp only [mean,mulVec,dotProduct,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => hh i j))

/-- At the finite crossing each restriction lies within 32 times
the square of the interval scale of the true ground energy. -/
theorem split_low (hn : 1000000 ≤ n) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hv : Ground (symH 3 n s) v) (he : symH 3 n s *ᵥ v = mean v (symH 3 n s) • v)
    (hb : imbalance v = 0) :
    energy (left v) s ≤ energy v s+32*width n^2 ∧
      energy (right v) s ≤ energy v s+32*width n^2 := by
  obtain ⟨hl,hr⟩ := split_norm hv.1 hb
  have hu := shift_bound le_rfl (by omega : 10000 ≤ n) hs hv he
  have hn' : 0 < n := by omega
  have hh : energy (flip v) s - energy v s ≤ 32*width n^2 := by
    rw [energy,energy,← mul_sub]
    apply (mul_le_mul_of_nonneg_left hu (by unfold scale; positivity : 0 ≤ scale n)).trans_eq
    rw [scale,width,mul_comm 2 (n/100),pow_mul]
    field_simp
    ring
  constructor <;> linarith only [hh,split_energy v s,energy_min hv hl,energy_min hv hr]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking
