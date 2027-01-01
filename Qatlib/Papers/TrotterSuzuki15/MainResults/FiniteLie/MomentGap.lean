/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Evaluation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform obstruction to approximating a derivative by finitely many bounded signed samples
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

/-- The moments of differentiation at zero. -/
def wanted (k : ℕ) : ℝ := if k = 1 then 1 else 0

/-- A uniform estimate for the result of the test if all
moments in its range approximate differentiation at the origin. -/
theorem probe_near {δ η : ℝ} (hd : 0 < δ) (l : Nodes) (m : ℕ → ℝ)
    (k : ℕ) (hk : 0 < k)
    (hm : ∀ j, k ≤ j → j ≤ k+l.length → |m j - wanted j| ≤ η) :
    |probe δ l m k - wanted k| ≤ (1+δ⁻¹)^l.length*η := by
  induction l generalizing k with
  | nil => simpa only [List.length_nil,probe,pow_zero,one_mul] using hm k le_rfl (by simp)
  | cons a l ih =>
    have h₁ := ih k hk (fun j hj hj' => hm j hj (by simp;omega))
    have h₂ := ih (k+1) (by omega) (fun j hj hj' => hm j (by omega) (by simp;omega))
    rw [show wanted (k+1) = 0 by simp [wanted,hk.ne'],sub_zero] at h₂
    rw [probe,sub_right_comm,List.length_cons,pow_succ',mul_assoc,add_mul,one_mul]
    refine (abs_sub _ _).trans (add_le_add h₁ ?_)
    rw [abs_mul]
    exact mul_le_mul (weight_bound hd _) h₂ (abs_nonneg _) (by positivity)

/-- For n sites of weight at most one, the first n+1 moments
cannot approximate differentiation simultaneously to arbitrary
precision. No boundedness of the locations is assumed. -/
theorem moment_gap (n : ℕ) : ∃ η : ℝ, 0 < η ∧
    ∀ l : Nodes, Light l → l.length ≤ n →
      ¬ ∀ k, 1 ≤ k → k ≤ n+1 → |moment l k - wanted k| ≤ η := by
  let δ := 1/(4*((n:ℝ)+1)*2^n)
  have hd : 0 < δ := by unfold δ; positivity
  let η := 1/(4*(1+δ⁻¹)^n)
  have he : 0 < η := by unfold η; positivity
  refine ⟨η,he,fun l hl hn hm => ?_⟩
  have ha : |probe δ l (moment l) 1| ≤ 1/4 := by
    refine (probe_bound hd hl).trans ?_
    calc
      _ ≤ ((n:ℝ)+1)*(δ*2^n) := by
        have ht : (l.length:ℝ) ≤ n+1 := (Nat.cast_le.mpr hn).trans (by linarith)
        gcongr
        norm_num
      _ = _ := by unfold δ;field_simp
  have hb : |probe δ l (moment l) 1 - 1| ≤ 1/4 := by
    have hh := probe_near hd l (moment l) 1 (by decide)
      (fun j hj h => hm j hj (by omega))
    rw [show wanted 1 = 1 by simp [wanted]] at hh
    refine hh.trans ?_
    calc
      _ ≤ (1+δ⁻¹)^n*η :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp;positivity) hn) he.le
      _ = _ := by unfold η;field_simp
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1]

/-- Even a sequence of choices of the sites and weights cannot
supply the required limits at one fixed size. -/
theorem no_sequence (n : ℕ) (l : ℕ → Nodes)
    (hl : ∀ j, Light (l j)) (hn : ∀ j, (l j).length ≤ n)
    (hm : ∀ k, 1 ≤ k → k ≤ n+1 →
      Tendsto (fun j => moment (l j) k) atTop (𝓝 (wanted k))) : False := by
  obtain ⟨η,he,hb⟩ := moment_gap n
  have hh : ∀ᶠ j : ℕ in atTop,
      ∀ k ∈ Finset.Icc 1 (n+1), |moment (l j) k - wanted k| ≤ η := by
    apply (Finset.eventually_all _).mpr
    intro k hk
    have ht := Metric.tendsto_nhds.mp
      (hm k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2) η he
    exact ht.mono fun j hj => by rw [← Real.dist_eq]; exact hj.le
  obtain ⟨j,hj⟩ := hh.exists
  exact hb _ (hl j) (hn j) (fun k hk hk' => hj k (Finset.mem_Icc.mpr ⟨hk,hk'⟩))

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
