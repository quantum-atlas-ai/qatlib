/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Automatic
public import Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite Lie theorem from an invariant domain and algebraic structure alone
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {J : Type} [Fintype J] {H : J → Operator D} {g : Flow D}


/-- A finite family of skew generators on an inner product domain
invariant under the summand groups and the group of their sum.
The domain can be incomplete and the generators can be unbounded.
No orbit regularity of other observables is imposed. -/
structure Invariant (hs : List (Flow D)) (X : Flow D) (H : J → Operator D)
    (γ : J → J → J → ℝ) : Prop where
  /-- Every active summand is a member of the stated family. -/
  active : ∀ f ∈ hs, ∃ i, f.gen = H i
  /-- The pairing is skew on the common domain. -/
  skew : ∀ i, Skew (H i)
  /-- The real structure constants from (1). -/
  rows : ∀ i j, ad (H i) (H j) = ∑ a, γ i j a • H a
  /-- Agreement of the exact generator with the sum on the domain. -/
  sum : X.gen = (hs.map Flow.gen).sum

variable {hs : List (Flow D)} {X : Flow D} {γ : J → J → J → ℝ}

/-- Single active generators preserve the real span by brackets. -/
theorem Invariant.single (h : Invariant hs X H γ) (hg : g ∈ hs) : Stable g H where
  skew := h.skew
  closed := by
    intro j
    obtain ⟨i,hi⟩ := h.active g hg
    rw [hi,h.rows]
    exact (hull H).sum_mem fun _ _ => (hull H).smul_mem _ (hull_mem H _)

/-- Brackets with a sum of active generators also close on the
same finite Lie family. -/
theorem Invariant.total (h : Invariant hs X H γ) : Stable X H where
  skew := h.skew
  closed := by
    intro i
    rw [h.sum]
    suffices ∀ w : List (Flow D), (∀ f ∈ w, f ∈ hs) →
        ad (w.map Flow.gen).sum (H i) ∈ hull H from this hs (by simp)
    intro w hw
    induction w with
    | nil => simp [ad]
    | cons f xs ih =>
      have he (A B Y : Operator D) : ad (A+B) Y = ad A Y + ad B Y := by
        simp only [ad,LinearMap.coe_mk,AddHom.coe_mk,add_mul,mul_add]
        abel
      rw [List.map_cons,List.sum_cons,he]
      exact (hull H).add_mem ((h.single (hw f List.mem_cons_self)).closed i)
        (ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)))

/-- The analytic conditions required in the finite-family theorem
follow from common domain invariance and the Lie relations. -/
theorem Invariant.represents (h : Invariant hs X H γ) : Represents hs X H γ where
  active := h.active
  relation := h.rows
  sum := h.sum
  derivative := fun _ hg i => (h.single hg).compatible i
  continuous := h.total.continuous

open SourceTermCount
variable [Nonempty J]

/-- The actual maximum and series in (4) suffice in a finite Lie
family of unbounded generators on an invariant domain. -/
theorem Invariant.criterion (h : Invariant hs X H γ) (hl : 0 < hs.length)
    (v : D) (k : ℕ) {r : ℕ} {t ε : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (hb : budget (2*(k+1)) (2*hs.length*5^k) r t (maximum hs X v t) ≤ ε) :
    Simulates hs X v k r t ε :=
  h.represents.criterion hl v k ht hr hb

/-- The precise ceiling (14) supplies the physical state error and
length for the same list, with both maxima computed and the rounding
cost separated. No analytic regularity beyond invariance and the
strong generator identities on the common domain is assumed. -/
theorem Invariant.source_segments (h : Invariant hs X H γ)
    (hB : 0 < rowMax γ) (v : D) {t ε : ℝ} (ht : 0 ≤ t) (hl : 0 < hs.length) (k : ℕ)
    (hε : 0 < ε) (hyt : ε ≤ height H (fun s => X.act s v) t * t) :
    let y := height H (fun s => X.act s v) t
    Accounted hs X v k (rowMax γ) y t ε ∧
    sourceNumTerms (k+1) hs.length (rowMax γ) y t ε ≤
      10*eq5Bound (k+1) hs.length (rowMax γ) y t ε + sourceMacroCount hs.length (k+1) :=
  h.represents.source_segments hB v ht hl k hε hyt

end Qatlib.Papers.TrotterSuzuki15.MainResults.DomainFlow
