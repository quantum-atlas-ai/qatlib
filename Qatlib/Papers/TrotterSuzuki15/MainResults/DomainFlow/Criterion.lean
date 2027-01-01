/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Defect
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Maxima
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The source trajectory criterion for regular unbounded Lie families
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- Output conditions of (2)–(4) on the invariant domain, for the
actual block list at a specified count. Every pulse is a real-time
action of one of the original input groups. -/
def Simulates (hs : List (Flow D)) (X : Flow D) (v : D) (k r : ℕ) (t ε : ℝ) : Prop :=
  let w := repeatBlock (block hs k) r
  w.length = r*(2*hs.length*5^k) ∧
  (∀ g ∈ w, ∃ f ∈ hs, ∃ a : ℝ, |a| < 1 ∧ ∀ u, g.act u = f.act (a*u)) ∧
  ‖X.act t v - run w (t/r) v‖ ≤ ε

/-- Every repeated instruction has the claimed real duration. -/
theorem pulse_times (hs : List (Flow D)) (k r : ℕ) :
    ∀ g ∈ repeatBlock (block hs k) r, ∃ f ∈ hs,
      ∃ a : ℝ, |a| < 1 ∧ ∀ u, g.act u = f.act (a*u) := by
  intro g hg
  obtain ⟨w,hw,hg⟩ := List.mem_flatten.mp hg
  obtain rfl := (List.mem_replicate.mp hw).2
  obtain ⟨f,hf,a,ha,rfl⟩ := block_fraction hs k g hg
  exact ⟨f,hf,a,ha,fun _ => rfl⟩

/-- The summability condition on the exact series in (4). It is
kept explicit because the infinite sum alone does not imply it. -/
def Converges (q N r : ℕ) (t : ℝ) (b : ℕ → ℝ) : Prop :=
  Summable fun i : ℕ => (factor N (q+i)*N/r)^(q+i) * t^(q+i+1) * b (q+i)

/-- The local majorant and the global series differ by a duration
factor. At zero duration all positive-order terms vanish. -/
theorem converges_iff {q : ℕ} (hq : 0 < q) (N r : ℕ) (t : ℝ) (b : ℕ → ℝ) :
    Converges q N r t b ↔ Summable (fun i : ℕ => rate N (t/r) b (q+i)) := by
  have he (i : ℕ) : (factor N (q+i)*N/r)^(q+i) * t^(q+i+1) * b (q+i) =
      rate N (t/r) b (q+i) * t := by
    rw [rate,pow_succ t,show factor N (q+i)*N*(t/r) = factor N (q+i)*N/r*t by ring,mul_pow]
    ring
  simp only [Converges,he]
  refine ⟨fun h => ?_,fun h => h.mul_right t⟩
  by_cases ht : t = 0
  · subst t
    have hz (i : ℕ) : (0:ℝ)^(q+i) = 0 := zero_pow (by omega)
    simp [rate,hz]
  simpa only [mul_assoc,mul_inv_cancel₀ ht,mul_one] using h.mul_right t⁻¹

/-- The state-dependent criterion for a possibly infinite-dimensional
Lie family on a common regular domain. In addition to the source
hypotheses, convergence of the displaced Taylor remainders is explicit.
Only exact-orbit maxima enter the error budget. -/
theorem Exact.criterion {hs : List (Flow D)} {V : Submodule ℝ (Operator D)}
    {X : Flow D} (h : Exact hs V X) (hl : 0 < hs.length) (v : D)
    (k : ℕ) {r : ℕ} {t ε : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (hc : Controlled hs (2*hs.length*5^k) (t/r))
    (hf : Converges (2*(k+1)) (2*hs.length*5^k) r t (maximum hs X v t))
    (hb : budget (2*(k+1)) (2*hs.length*5^k) r t (maximum hs X v t) ≤ ε) :
    Simulates hs X v k r t ε := by
  refine ⟨by rw [repeat_length,block_length],pulse_times hs k r,?_⟩
  exact (h.state_error h.sum k hl ht hr hc (fun _ ha => h.measured v ha)
    (h.nonnegative hl v ht) ((converges_iff (by positivity) _ _ _ _).mp hf)).trans hb

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
