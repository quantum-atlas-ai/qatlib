/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.Geometry.Window
public import Qatlib.Papers.QAOABddOcc14.MainResults.Cube.Covariance

@[expose] public section

/-!
# Factorization and uniform size of the clause responses in Equation (57)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.Signs

variable {n : ℕ}

open Readout Incidence
open Real (pi)
open scoped BigOperators

variable {T : Finset (Triple n)} {p q : Triple n}

/-- A random-sign expectation contribution before multiplication by one half. -/
def response (p : Triple n) (γ : ℝ) (ε : T → Bool) :=
  signal (ofAssign T ε) γ p

/-- Each individual contribution has absolute value at most one. -/
theorem response_le (hp : p ∈ T) (γ : ℝ) (ε : T → Bool) :
    |response p γ ε| ≤ 1 := by
  rw [response,signal_local hp]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  unfold partialSignal
  have he : |entry ε p x| = 1 := by
    rcases entry_cases hp ε x with h|h <;> simp [h]
  rw [abs_mul,he,one_mul]
  exact Real.abs_sin_le_one _

/-- The sign of a single equation is the only assignment coordinate read
by its entry, for any fixed input string. -/
theorem entry_agree {ε ε' : T → Bool} (hp : p ∈ T) (h : ε ⟨p,hp⟩ = ε' ⟨p,hp⟩)
    (x : Basis n) : entry ε p x = entry ε' p x := by
  simp [entry,term,ofAssign,hp,h]

/-- The marked response reads only the center and its one-site neighbours. -/
theorem response_agree (hp : p ∈ T) (γ : ℝ) {ε ε' : T → Bool}
    (h : ∀ i : T, i.val ∈ group T p → ε i = ε' i) :
    response p γ ε = response p γ ε' := by
  rw [response,response,signal_local hp,signal_local hp]
  refine Finset.expect_congr rfl fun x _ => ?_
  have hu : (∑ a ∈ near T p, entry ε a x) = ∑ a ∈ near T p, entry ε' a x := by
    refine Finset.sum_congr rfl fun a ha => ?_
    exact entry_agree ((mem_near _ _ _).mp ha).1 (h _ (Finset.mem_insert_of_mem ha)) _
  rw [partialSignal,partialSignal,hu,entry_agree hp (h _ (Finset.mem_insert_self _ _))]

/-- Equation (57). Independence follows from disjoint sets of signs. -/
theorem equation57 (hp : p ∈ T) (hq : q ∈ T) (γ : ℝ)
    (hs : Disjoint (group T p) (group T q)) :
    (𝔼 ε : T → Bool, response p γ ε * response q γ ε) =
      (𝔼 ε : T → Bool, response p γ ε) * (𝔼 ε : T → Bool, response q γ ε) := by
  apply Cube.independent (fun i : T => i.val ∈ group T p)
  · exact fun _ _ h => response_agree hp γ h
  · intro a b he
    exact response_agree hq γ fun i hi =>
      he i (fun h => Finset.disjoint_left.mp hs h hi)

/-- Each row of the covariance matrix has zeros outside its window. -/
theorem cov_zero (hp : p ∈ T) (hq : q ∈ T) (γ : ℝ) (h : q ∉ window T p) :
    Cube.cov (α := T → Bool) (response p γ) (response q γ) = 0 := by
  rw [Cube.cov,equation57 hp hq γ (separated hq h),sub_self]

end Qatlib.Papers.QAOABddOcc14.MainResults.Signs
