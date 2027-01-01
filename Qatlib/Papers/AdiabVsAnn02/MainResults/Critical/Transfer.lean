/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial amplitude transfer across a controlled interval
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open StrongField (clip)

variable {X Y : Shape} {E : ℝ} {c : Fin 2}

variable {m : ℕ} {M : ℝ}

/-- Either the interval has bounded integer length or every interior row
satisfies the two bounds for the polynomial comparison test. -/
def Passage (n : ℕ) (s : ℝ) (X : Shape) (i j : ℕ) (M : ℝ) :=
  (j:ℝ)-i ≤ M ∨ ∀ c p, i < p → p < j → Controlled n s X c p ((j:ℝ)-i) M

/-- Simultaneous choice of degree for the two cases. -/
theorem passage_degree (M : ℝ) : ∃ m : ℕ, 0 < m ∧ M ≤ m ∧ M+M*m < chooseTwo m := by
  obtain ⟨m,hm,he⟩ := power_degree M
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  refine ⟨m,hm,?_,he⟩
  by_contra! h
  unfold chooseTwo at he
  linarith only [he,h,hp,mul_lt_mul_of_pos_right h hp,sq_nonneg (m:ℝ)]

/-- On branch one the reference is exactly one. -/
theorem off_amplitude (n i : ℕ) (s : ℝ) (X : Shape) :
    amplitude n s X 1 i = X 1 i := by simp [amplitude,axis]

/-- If all interior rows are controlled, the maximum of the test ratio
occurs at the left endpoint, giving transfer to every cut inside. -/
theorem Band.transfer (g : Band n s X) (hik : i ≤ k) (hkj : k < j) (hj : j ≤ n)
    (hm : 0 < m) (hM : M+M*m < chooseTwo m)
    (h : ∀ b p, i < p → p < j → Controlled n s X b p ((j:ℝ)-i) M) (c : Fin 2) :
    amplitude n s X c i ≤ N n^(4+m)*X 1 k := by
  obtain ⟨b,p,hp,he⟩ := g.max_ratio (testPower k m) (show i ≤ k+1 by omega)
  have ht := he 1 k ⟨hik,Nat.le_succ _⟩
  have hf : testPower k m k = 1 := by rw [testPower,add_sub_cancel_left,one_pow]
  rw [hf,one_mul,off_amplitude] at ht
  have hpk : p ≤ k := by
    by_contra! hu
    have hh : p = k+1 := hp.2.antisymm hu
    have hz : testPower k m p = 0 := by
      rw [hh,testPower,Nat.cast_succ,sub_self,zero_pow hm.ne']
    rw [hz,zero_mul] at ht
    exact (g.positive b p).not_ge ht
  have hpi : i = p := hp.1.eq_of_not_lt (fun hip =>
    g.no_contact hip hpk hkj hj hM (h b p hip (by omega))
      (contact_of_max (show p ∈ Set.Ioo i (k+1) from ⟨hip,by omega⟩) he))
  subst p
  have hl : (i:ℝ) ≤ k := by exact_mod_cast hik
  have hr : (k:ℝ) ≤ n := by exact_mod_cast hkj.le.trans hj
  have hh : testPower k m i ≤ N n^m := pow_le_pow_left₀ (by linarith only [hl])
    (by unfold N;linarith only [hr,Nat.cast_nonneg (α := ℝ) i]) _
  exact power_comp (g.switch (by omega : i ≤ n) c b)
    (ht.trans (mul_le_mul_of_nonneg_right hh (g.pos 1 k).le))

/-- A single polynomial estimate applicable to bounded and growing intervals. -/
theorem Band.pass (g : Band n s X) (hik : i ≤ k) (hkj : k < j) (hj : j ≤ n)
    (hm : 0 < m) (hd : M ≤ m) (hM : M+M*m < chooseTwo m) (h : Passage n s X i j M)
    (c : Fin 2) : amplitude n s X c i ≤ N n^(4+3*m)*X 1 k := by
  rcases h with h|h
  · have hi : i ≤ n := by omega
    have ht : k-i ≤ m := by
      have he : (k:ℝ) ≤ j := by exact_mod_cast hkj.le
      have hf : (↑(k-i:ℕ):ℝ) ≤ m := by rw [Nat.cast_sub hik];linarith only [he,h,hd]
      exact_mod_cast hf
    have hv : amplitude n s X c i ≤ N n^1*X c i := by simpa using (g.compare hi c).2
    exact power_weaken (power_comp hv (power_comp (g.root_step hi c 1)
      (g.walk hik (by omega) 1))) (g.pos _ _).le (by omega)
  exact power_weaken (g.transfer hik hkj hj hm hM h c) (g.pos _ _).le (by omega)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
