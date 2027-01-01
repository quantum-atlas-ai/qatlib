/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Dual

@[expose] public section

/-!
# All coordinates of a column from one real ternary scan

The same recursive call supplies an unmarked functional for arbitrary
boundaries and every marked entry for the particular boundary used by
its parent.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

open Message Definitions

namespace Input

variable (P : Input)

/-- Real coefficients corresponding to the given physical parameters. -/
def drive : Drive ℝ :=
  ⟨fun i => Real.cos (2*P.beta i),fun i => Real.sin (2*P.beta i),fun a => a/2,P.influence⟩

/-- Correctness of both parts of a computed frame. -/
def Represents (i : ℕ) (u : ℕ → Field ℝ) (v : Four ℝ) (a : Frame ℝ) : Prop :=
  (∀ y, (P.tilt u).sum i y.source = a.dual.apply y) ∧
  (∀ j < i, ((P.tilt u).mark j).sum i v.source = unpack (a.entry j))

private theorem combine (i : ℕ) (u : ℕ → Field ℝ) (v : Four ℝ)
    (x y z : Frame ℝ)
    (hx : P.Represents i u ((P.twist i v).aligned (u i)) x)
    (hy : P.Represents i (P.adjust u i false) ((P.twist i v).pos ((u i).l/2)) y)
    (hz : P.Represents i (P.adjust u i true) ((P.twist i v).neg ((u i).r/2)) z) :
    P.Represents (i+1) u v (Drive.gather i (P.twist i v) (P.drive.c i) (P.drive.s i)
      (u i) ((u i).l/2) ((u i).r/2) x y z) := by
  constructor
  · intro w
    rw [transport,hx.1,hy.1,hz.1]
    simp only [Drive.gather,Drive.back_eq]
    rfl
  intro j hj
  by_cases h : j = i
  · subst j
    rw [transport_here,hx.1,hy.1,hz.1]
    simp only [Drive.gather,ite_true,Drive.here_eq]
  · have lt : j < i := by omega
    rw [transport_before P u i v lt,hx.2 j lt,hy.2 j lt,hz.2 j lt]
    simp only [Drive.gather,ite_eq_right h,Drive.earlier_eq]

/-- The real-mode scan computes every marked sum exactly. -/
theorem scan_exact (i : ℕ) (u : ℕ → Field ℝ) (v : Four ℝ) :
    P.Represents i u v (P.drive.scan i u v) := by
  induction i generalizing u v with
  | zero =>
    rw [Drive.scan]
    exact ⟨fun y => (Chain.sum_zero _ _).trans y.apply_empty,
      fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ i ih =>
    rw [Drive.scan]
    exact P.combine i u v _ _ _ (ih _ _) (ih _ _) (ih _ _)

/-- Odd diagonal terminal vector with unit difference. -/
def boundary : Four ℝ := ⟨0,1,0,0⟩

theorem boundary_eq : boundary.source = terminal spin := by
  funext x
  rcases x with ⟨(_|_),(_|_)⟩ <;> apply Complex.ext <;>
    norm_num [boundary,Four.source,terminal,spin]

/-- Complete column of complex moments read as pairs of real coordinates. -/
def read (t r : ℕ) : ℂ := unpack ((P.drive.scan t P.initial boundary).entry r)

theorem read_eq {t r : ℕ} (hr : r < t) :
    P.read t r = (P.chain.mark r).sum t (terminal spin) := by
  have h := (P.scan_exact t P.initial boundary).2 r hr
  rw [tilt_initial,boundary_eq] at h
  exact h.symm

variable {p : ℕ} {β γ : Fin p → ℝ} (h : P.agreesWith β γ (upper (G β γ p)))

include h in
/-- An upper triangular entry of the physical recurrence. -/
theorem read_column {r s : Fin p} (hrs : r < s) :
    P.read s r = G β γ p (left r) (left s) :=
  (P.read_eq hrs).trans (P.column h hrs)

include h in
/-- A center-row entry in Eq. (3.10) for the specified angles. -/
theorem read_center (r : Fin p) :
    P.read p r = G β γ p (middle p) (left r) :=
  (P.read_eq r.isLt).trans (central_sum h r)

end Input

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
