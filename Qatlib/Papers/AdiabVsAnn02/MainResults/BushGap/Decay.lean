/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Strip
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential decay in both components of the weight strip

For a low-energy eigenstate, the diagonal surplus can absorb the root
edge and both leaf edges with a fixed margin. The argument applies one
layer at a time, with no assumption on signs or vanishing entries.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

variable {ε : ℝ} {m : ℕ}

private theorem previous (x : Fin (n+1) → ℝ) (i : Fin (n+1)) (hi : 0 < i.val) :
    ((upper n)ᵀ *ᵥ x) i =
      (1/2:ℝ)*edge n (i.val-1) * x ⟨i.val-1,by omega⟩ := by
  unfold mulVec dotProduct
  rw [sum_eq_single_of_mem (⟨i.val-1,by omega⟩ : Fin (n+1)) (mem_univ _)]
  · simp [upper,Nat.sub_add_cancel hi]
  · intro j _ hj
    have hh : j.val+1 ≠ i.val := fun h => hj (Fin.ext (by dsimp; omega))
    simp [upper,hh]

/-- At a nonendpoint weight the transverse spin couples exactly the
two adjacent layers. -/
theorem spin_row (x : Fin (n+1) → ℝ) (i : Fin (n+1)) (hl : 0 < i.val) (hr : i.val < n) :
    2 * (spinSx n *ᵥ x) i =
      edge n (i.val-1) * x ⟨i.val-1,by omega⟩ + edge n i.val * x ⟨i.val+1,by omega⟩ := by
  rw [spin_split,add_mulVec,Pi.add_apply,previous _ _ hl,upper_apply,dite_eq_left hr]
  ring

private theorem contract {A B C D X Y Z R t v N : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (ht : 0 < t) (hn : 0 < N)
    (hr : 0 ≤ R) (hm : t*N ≤ D)
    (he : D*v = t*(A*X+(B*Y+C*Z)))
    (hu : A+(B+C) ≤ (1-2*ε)*N)
    (hx : |X| ≤ R) (hy : |Y| ≤ R) (hz : |Z| ≤ R) : |v| ≤ R * (1-2*ε) := by
  apply le_of_mul_le_mul_left _ (mul_pos ht hn)
  have hd := (mul_pos ht hn).le.trans hm
  calc
    _ ≤ D * |v| := mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    _ = t*|A*X+(B*Y+C*Z)| := by
      rw [← abs_of_nonneg hd,← abs_mul,he,abs_mul,abs_of_pos ht]
    _ ≤ t*(A*R+(B*R+C*R)) := by
      apply mul_le_mul_of_nonneg_left _ ht.le
      refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans ?_))
      · rw [abs_mul,abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left hx ha
      · rw [abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg hc]
        exact add_le_add (mul_le_mul_of_nonneg_left hy hb) (mul_le_mul_of_nonneg_left hz hc)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hr) ht.le]

/-- Both root components are exponentially small deep in a strip
when the root strength has a fixed margin below n. -/
theorem damp (hd : 0 < d) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hn : 8*m ≤ n) (hε : ε ∈ Set.Ioc (0:ℝ) (1/4))
    (hw : 5*(m:ℝ) ≤ n*ε^2) (hu : strength n d ≤ (1-4*ε)*n)
    {v : Site n → ℝ} (he : bushHLam n d s *ᵥ v = E • v)
    (hv : ∑ z, (v z)^2 = 1) (hE : E ≤ drive s * strength n d + s)
    (j : ℕ) (a : Fin 2) (i : Fin (n+1)) (hi : Strip n m i.val j) :
    |v (a,i)| ≤ (1-2*ε)^j := by
  induction j generalizing a i with
  | zero => simpa only [pow_zero] using component_bound hv (a,i)
  | succ j ih =>
    obtain ⟨hl,hr,h₁,h₂,h₃⟩ := hi.around hn
    have hc := row he a i
    rw [spin_row _ i hl hr] at hc
    have ha : 0 ≤ strength n d := by unfold strength; positivity
    have ht : 0 < drive s := half_pos (sub_pos.mpr hs.2)
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hq : 0 ≤ 1-2*ε := by linarith [hε.2]
    have hb := edge_small hε.1.le hw (show i.val-1 < n by omega)
      (by unfold Strip at hi; omega)
    have hh := edge_small hε.1.le hw hr (by unfold Strip at hi; omega)
    rw [pow_succ]
    exact contract ha (show 0 ≤ edge n (i.val-1) from Real.sqrt_nonneg _)
      (show 0 ≤ edge n i.val from Real.sqrt_nonneg _) ht hp (pow_nonneg hq _)
      (surplus_lower hs.1 hE (a,i) hr) hc (by linarith only [hu,hb,hh])
      (ih a.rev i h₂) (ih a ⟨i.val-1,by omega⟩ h₁) (ih a ⟨i.val+1,by omega⟩ h₃)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
