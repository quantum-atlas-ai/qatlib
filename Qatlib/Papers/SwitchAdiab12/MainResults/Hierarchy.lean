/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.Coefficients
public import Qatlib.Papers.SwitchAdiab12.MainResults.ExpansionModel

@[expose] public section

/-!
# The exact differential and projection hierarchy

Both relations in [ElgartHagedorn2012SwitchAdiab, (II.2a)–(II.2b)] are
consequences of the constructed coefficients. They hold at every order
for the full isolated eigenspace, even when the initial state selects only
one vector in that space.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

open Hierarchy Finset

private theorem derivative_product (n : ℕ) (s : ℝ)
    (hn : ∀ t, A.B n t = ∑ i ∈ range (n + 1), A.B i t * A.B (n - i) t) :
    (∑ i ∈ range (n + 1),
      ((Complex.I • deriv (A.B i) s) * A.B (n - i) s +
        A.B i s * (Complex.I • deriv (A.B (n - i)) s))) =
      Complex.I • deriv (A.B n) s := by
  have hd (i : ℕ) : HasDerivAt (A.B i) (deriv (A.B i) s) s :=
    (((A.smooth_B i).differentiable (by simp)) s).hasDerivAt
  have h := HasDerivAt.fun_sum (u := range (n + 1))
    (A := fun i t => A.B i t * A.B (n - i) t)
    (A' := fun i => deriv (A.B i) s * A.B (n - i) s + A.B i s * deriv (A.B (n - i)) s)
    (x := s) (fun i _ => (hd i).fun_mul (hd (n - i)))
  rw [← funext hn] at h
  rw [h.deriv, Finset.smul_sum]
  exact sum_congr rfl fun i _ => by rw [smul_add, smul_mul_assoc, mul_smul_comm]

private theorem prefix_equations (n : ℕ) :
    (∀ k ≤ n, ∀ s, A.B k s = ∑ i ∈ range (k + 1), A.B i s * A.B (k - i) s) ∧
    (∀ k < n, ∀ s, A.H s * A.B (k + 1) s - A.B (k + 1) s * A.H s =
      Complex.I • deriv (A.B k) s) := by
  induction n with
  | zero =>
    refine ⟨?_, fun k hk => False.elim (by omega)⟩
    intro k hk s
    have hs : A.P s * A.P s = A.P s := (A.isolated s).idempotent
    simp [show k = 0 by omega, hs]
  | succ n ih =>
    have step (s : ℝ) :
        A.B (n + 1) s = ∑ i ∈ range (n + 1 + 1), A.B i s * A.B (n + 1 - i) s ∧
        A.H s * A.B (n + 1) s - A.B (n + 1) s * A.H s = Complex.I • deriv (A.B n) s := by
      let b (i : ℕ) := A.B i s
      let v (i : ℕ) := Complex.I • deriv (A.B i) s
      have h0 : b 0 = A.P s := by simp [b]
      have hs := commutes b n (fun k hk => ih.1 k hk s)
      rw [h0] at hs
      have hc := interior_commutator (A.H s) b v n (fun k hk => ih.2 k hk s)
      have hv : (∑ i ∈ range (n + 1), (v i * b (n - i) + b i * v (n - i))) = v n :=
        A.derivative_product n s (ih.1 n le_rfl)
      rw [hv, h0] at hc
      have ht : A.B (n + 1) s - A.P s * A.B (n + 1) s - A.B (n + 1) s * A.P s =
          interiorSum b n ∧
          A.H s * A.B (n + 1) s - A.B (n + 1) s * A.H s = v n := by
        rw [A.B_succ]
        exact (A.isolated s).solve (interiorSum b n) (v n) hs hc
      refine ⟨?_, ht.2⟩
      change A.B (n + 1) s = ∑ i ∈ range (n + 1 + 1), b i * b (n + 1 - i)
      rw [Hierarchy.split b n, h0, ← ht.1, show b (n + 1) = A.B (n + 1) s from rfl]
      abel
    constructor
    · intro k hk s
      rcases hk.eq_or_lt with h | h
      · subst k
        exact (step s).1
      exact ih.1 k (by omega) s
    · intro k hk s
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with h | h
      · subst k
        exact (step s).2
      exact ih.2 k h s

/-- Idempotence holds coefficient by coefficient at every time as required by (II.2b). -/
theorem projection_equation (n : ℕ) (s : ℝ) :
    A.B n s = ∑ i ∈ range (n + 1), A.B i s * A.B (n - i) s :=
  (A.prefix_equations n).1 n le_rfl s

/-- The Hamiltonian commutator of the next coefficient equals i times the current
derivative, with the sign in (II.2a). -/
theorem commutator (n : ℕ) (s : ℝ) :
    A.H s * A.B (n + 1) s - A.B (n + 1) s * A.H s = Complex.I • deriv (A.B n) s :=
  (A.prefix_equations (n + 1)).2 n (Nat.lt_succ_self _) s

/-- The zeroth projection commutes with the instantaneous Hamiltonian. -/
theorem commutator_zero (s : ℝ) : A.H s * A.B 0 s - A.B 0 s * A.H s = 0 := by
  rw [B_zero, P, (A.isolated s).mul_proj, (A.isolated s).proj_mul, sub_self]

/-- The exact spectral data and constructed coefficients as an expansion in
the library's original interface. -/
def expansion : ExpansionModel.ExpansionData (E →L[ℂ] E) :=
  ⟨A.H, A.P, A.energy, A.gap, A.B⟩

/-- The spectral construction fulfills the complete legacy hierarchy contract.
Both differential and algebraic relations are proved for every coefficient. -/
theorem solves : A.expansion.SolvesHierarchy := by
  refine ⟨A.B_zero, ?_, A.projection_equation⟩
  intro n s
  change HasDerivAt (A.B n) ((-Complex.I) •
    (A.H s * A.B (n + 1) s - A.B (n + 1) s * A.H s)) s
  rw [A.commutator, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  exact (((A.smooth_B n).differentiable (by simp)) s).hasDerivAt

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
