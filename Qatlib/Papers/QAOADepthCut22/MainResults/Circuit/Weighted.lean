/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Exchange

@[expose] public section

/-!
# Independent branch sums with complex path weights

Apply `Hyper.resample` to a single vertex and to disjoint vertex
blocks. This factors the contributions of the children of a vertex
as used in Eqs. (4.6)–(4.12) of arXiv:2110.14206v3. No positivity
of `f` is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message

variable {V : Type} [DecidableEq V] [Fintype V] {p : ℕ}

open Hyper (integral)

/-- Dependence only on the paths of the specified sites. -/
def depends (S : Finset V) (F : (V → Bits p) → ℂ) : Prop :=
  ∀ z w, (∀ x ∈ S, z x = w x) → F z = F w

theorem integral_factor (β : Fin p → ℝ) (a : ℂ) (F : (V → Bits p) → ℂ) :
    integral β (fun z => a * F z) = a * integral β F := by
  rw [integral,integral,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _

/-- Integrate the variable at one site first, leaving the ambient
path type unchanged. -/
theorem integral_site (β : Fin p → ℝ) (v : V) (F : (V → Bits p) → ℂ) :
    integral β F = ∑ a, f β a * integral β (fun z => F (Function.update z v a)) := by
  let e := Hyper.enumerate (Finset.card_singleton v)
  have he (z : V → Bits p) (b : Hyper.Paths p 1) :
      Hyper.put e z b = Function.update z v (b 0) := by
    funext x
    by_cases h : x = v
    · subst x
      rw [Function.update_self]
      have hv : (e 0).val = v := Finset.mem_singleton.mp (e 0).property
      exact (congrArg (Hyper.put e z b) hv.symm).trans (Hyper.put_at e z b 0)
    · rw [Hyper.put_out e (by simpa using h),Function.update_of_ne h]
  rw [← Hyper.resample e β F,
    ← (Equiv.funUnique (Fin 1) (Bits p)).sum_comp
      (fun a => f β a * integral β (fun z => F (Function.update z v a)))]
  simp only [integral, Fin.prod_univ_one, he, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z _ => ?_
  exact mul_left_comm _ _ _

private theorem sample_local (β : Fin p → ℝ) {S : Finset V} {F : (V → Bits p) → ℂ}
    (h : depends S F) (e : Fin S.card ≃ S) (z : V → Bits p) :
    ∑ b, (∏ i, f β (b i)) * F (Hyper.put e z b) = integral β F := by
  let g (w : V → Bits p) := ∑ b, (∏ i, f β (b i)) * F (Hyper.put e w b)
  have hg : g = fun _ => g z := by
    funext w
    refine Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (h _ _ ?_)
    intro x hx
    simp [Hyper.put,hx]
  change g z = _
  rw [← Hyper.resample e β]
  change g z = integral β g
  conv_rhs => rw [hg,Hyper.integral_const]

/-- The weights factor exactly for observables of disjoint sites. -/
theorem integral_split (β : Fin p → ℝ) {S : Finset V} {F H : (V → Bits p) → ℂ}
    (h : depends S F) (ho : ∀ z w, (∀ v, v ∉ S → z v = w v) → H z = H w) :
    integral β (fun z => F z * H z) = integral β F * integral β H := by
  let e : Fin S.card ≃ S := Hyper.enumerate rfl
  rw [← Hyper.resample e β (fun z => F z * H z), ← integral_factor]
  congr 1
  funext z
  rw [← sample_local β h e z, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ho _ z (fun _ hv => Hyper.put_out e hv z b),mul_assoc]

/-- A finite family of disjoint branch contributions can be summed
independently. -/
theorem integral_product {I : Type} (β : Fin p → ℝ) {s : Finset I} {S : I → Finset V}
    {F : I → (V → Bits p) → ℂ} (h : (↑s : Set I).PairwiseDisjoint S)
    (hd : ∀ i ∈ s, depends (S i) (F i)) :
    integral β (fun z => ∏ i ∈ s, F i z) = ∏ i ∈ s, integral β (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Hyper.integral_const]
  | @insert i s hi ih =>
    have h₀ := Finset.mem_insert_self i s
    have hs (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    simp only [Finset.prod_insert hi]
    have ho (z w) (he : ∀ v, v ∉ S i → z v = w v) :
        ∏ j ∈ s, F j z = ∏ j ∈ s, F j w := by
      refine Finset.prod_congr rfl fun j hj => hd _ (hs j hj) z w ?_
      intro v hv
      have hn : j ≠ i := fun e => hi (e ▸ hj)
      exact he v (Finset.disjoint_left.mp (h (hs j hj) h₀ hn) hv)
    rw [integral_split β (hd _ h₀) ho]
    exact congrArg (_ * ·) (ih (fun _ hj _ hk => h (hs _ hj) (hs _ hk))
      (fun _ hj => hd _ (hs _ hj)))

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
