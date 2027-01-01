/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.HermitianMoments
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
import Qatlib.Papers.ImagDBrak24.MainResults.DBIPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Why the number of local terms matters

For Eq. (44) of [GluzaEtAl2024ImagDBrak], each term being bounded
and acting on at most two sites permits a quadratic number of terms.
Here every ordered pair of sites, including repeated sites, contributes
a product of one-bit projections. The spectrum is the square of the
Hamming weight. A superposition of the all-zero and all-one addresses
has quadratic energy and quartic variance at time zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.PairTerms

open Filter Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Matrix.Norms.L2Operator Asymptotics

variable {n : ℕ}

/-- The projection onto one at a specified site of a Boolean register. -/
def site (i : Fin n) : Matrix (Reg n) (Reg n) ℂ :=
  wireGate n i (Matrix.single true true 1)

/-- Each ordered pair acts on at most two bits of the register. -/
def term (p : Fin n × Fin n) : Matrix (Reg n) (Reg n) ℂ :=
  site p.1 * site p.2

/-- A sum of `n²` terms of norm one. The pairs include the diagonal. -/
def hamiltonian (n : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  ∑ p : Fin n × Fin n, term p

/-- The eigenvalue in each computational basis state. -/
def level (x : Reg n) : ℝ := (∑ i, if x i then (1:ℝ) else 0)^2

private theorem site_diagonal (i : Fin n) :
    site i = diagonal (fun x => if x i then (1:ℂ) else 0) := by
  ext x y
  rw [site, wireGate_apply]
  by_cases he : x = y
  · subst y
    cases hi : x i <;> simp [Matrix.single, hi]
  rw [Matrix.diagonal_apply_ne _ he]
  split
  next h =>
    have hne : x i ≠ y i := by
      intro hxy
      apply he
      funext j
      by_cases hj : j = i
      · exact hj.symm ▸ hxy
      exact h j hj
    cases hx : x i <;> cases hy : y i <;> simp_all [Matrix.single]
  next => rfl

/-- The diagonal entries depend only on the two selected bits, explicitly
certifying the support restriction even when the pair repeats a site. -/
theorem term_diagonal (p : Fin n × Fin n) :
    term p = diagonal (fun x => if x p.1 && x p.2 then (1:ℂ) else 0) := by
  rw [term, site_diagonal, site_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  cases x p.1 <;> cases x p.2 <;> simp

/-- The norm bound is independent of register size, including for
terms with coinciding sites. -/
theorem term_spec (p : Fin n × Fin n) :
    (term p).IsHermitian ∧ term p * term p = term p ∧ ‖term p‖ = 1 := by
  rw [term_diagonal]
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.isHermitian_diagonal_iff.mpr
    intro x
    split <;> simp [IsSelfAdjoint]
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split <;> simp
  · rw [Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro x
      split <;> simp
    · simpa using norm_le_pi_norm
        (fun x : Reg n => if x p.1 && x p.2 then (1:ℂ) else 0) (fun _ => true)

/-- The full Hamiltonian is diagonal, with eigenvalues given by `level`. -/
theorem hamiltonian_diagonal (n : ℕ) : hamiltonian n = diagHam level := by
  ext x y
  rw [hamiltonian, Matrix.sum_apply, diagHam]
  simp_rw [term_diagonal]
  by_cases he : x = y
  · subst y
    simp only [Matrix.diagonal_apply_eq, Fintype.sum_prod_type, level, pow_two,
      Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    cases x i <;> cases x j <;> simp
  simp [Matrix.diagonal_apply_ne _ he]

/-- A unique zero-energy configuration and a gap exactly equal to one
for every positive number of qubits. -/
theorem gap (hn : 0 < n) :
    level (ZeroStr n) = 0 ∧ (∀ x : Reg n, x ≠ ZeroStr n → 1 ≤ level x) ∧
      ∃ x : Reg n, level x = 1 := by
  refine ⟨by simp [level, ZeroStr], ?_, ?_⟩
  · intro x hx
    have he : ∃ i, x i = true := by
      by_contra! h
      exact hx (by funext i; simpa [ZeroStr] using h i)
    obtain ⟨i, hi⟩ := he
    apply one_le_pow₀
    have hm := Finset.single_le_sum (f := fun j => if x j then (1:ℝ) else 0)
      (fun j _ => by split <;> norm_num) (Finset.mem_univ i)
    simpa [hi] using hm
  · refine ⟨fun i => decide (i = (⟨0,hn⟩ : Fin n)), ?_⟩
    simp [level]

/-- The all-one address attains the sum of the local norm bounds. -/
theorem hamiltonian_norm (n : ℕ) : ‖hamiltonian n‖ = (n:ℝ)^2 := by
  apply le_antisymm
  · unfold hamiltonian
    refine (norm_sum_le _ _).trans ?_
    simp [fun p : Fin n × Fin n => (term_spec p).2.2, pow_two]
  · rw [hamiltonian_diagonal, diagHam, Matrix.l2_opNorm_diagonal]
    simpa [level] using norm_le_pi_norm (fun x : Reg n => (level x : ℂ)) (fun _ => true)

/-- Equal superposition of the all-zero and all-one addresses, used at
positive register sizes. -/
def cat (n : ℕ) (x : Reg n) : ℂ :=
  if x = ZeroStr n ∨ x = (fun _ => true) then (Real.sqrt 2 : ℂ)⁻¹ else 0

private theorem cat_weight (hn : 0 < n) (x : Reg n) :
    weight (cat n) x = (if x = ZeroStr n then 1/2 else 0) +
      (if x = (fun _ => true) then 1/2 else 0) := by
  have hd : ZeroStr n ≠ (fun _ => true) := by
    intro h
    have hh := congrFun h ⟨0, hn⟩
    simp [ZeroStr] at hh
  have hm : Complex.normSq (Real.sqrt 2 : ℂ)⁻¹ = 1/2 := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num), one_div]
  by_cases h : x = ZeroStr n
  · subst x
    simp [weight, cat, hd, hm]
  by_cases h' : x = fun _ => true
  · simp [weight, cat, h', hd.symm, hm]
  simp [weight, cat, h, h']

private theorem cat_mean (hn : 0 < n) (f : Reg n → ℝ) :
    ∑ x, f x * weight (cat n) x = (f (ZeroStr n) + f (fun _ => true))/2 := by
  simp only [cat_weight hn, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem cat_exp (hn : 0 < n) (f : Reg n → ℝ) :
    expVal (diagHam f) (cat n) = (((f (ZeroStr n) + f (fun _ => true))/2 : ℝ) : ℂ) := by
  have hm : diagHam f *ᵥ cat n = fun x => (f x : ℂ) * cat n x := by
    funext x
    rw [diagHam, Matrix.mulVec_diagonal]
  rw [expVal, hm, DBIPlane.vdot_diagonal, cat_mean hn]

/-- Initial moments of the cat state on the actual sum of bounded local
terms. The energy grows quadratically and the variance grows quartically. -/
theorem cat_moments (hn : 0 < n) :
    IsState (cat n) ∧ (expVal (hamiltonian n) (cat n)).re = (n:ℝ)^2/2 ∧
      matrixVariance (hamiltonian n) (cat n) = (n:ℝ)^4/4 := by
  have hs : IsState (cat n) := by
    change ∑ x, weight (cat n) x = 1
    simpa using cat_mean hn (fun _ => 1)
  have h₀ : level (ZeroStr n) = 0 := (gap hn).1
  have h₁ : level (fun _ : Fin n => true) = (n:ℝ)^2 := by simp [level]
  have h₂ : diagHam (level (n := n)) * diagHam level =
      diagHam (fun x => (level x)^2) := by
    rw [diagHam, Matrix.diagonal_mul_diagonal, diagHam]
    simp [pow_two]
  refine ⟨hs, ?_⟩
  rw [hamiltonian_diagonal, matrixVariance, h₂, cat_exp hn, cat_exp hn, Complex.ofReal_re,
    Complex.ofReal_re, h₀, h₁]
  constructor <;> ring

/-- The pair Hamiltonian is Hermitian for every register size. -/
theorem hamiltonian_hermitian (n : ℕ) : (hamiltonian n).IsHermitian := by
  rw [hamiltonian_diagonal, diagHam, Matrix.isHermitian_diagonal_iff]
  intro x
  simp [IsSelfAdjoint, RCLike.star_def]

private theorem not_order {f : ℕ → ℝ} (d : ℕ)
    (hl : ∀ n : ℕ, 0 < n → (n:ℝ) * (n:ℝ)^d ≤ 4 * f n) :
    ¬ (f =O[atTop] fun n => (n:ℝ)^d) := by
  intro h
  obtain ⟨C, hc⟩ := h.bound
  have hN : ∀ᶠ n : ℕ in atTop, 4*C < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4*C))
  obtain ⟨n, h₁, hn, h₂⟩ := (hN.and ((eventually_gt_atTop 0).and hc)).exists
  have hp : 0 < (n:ℝ)^d := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at h₂
  linarith only [mul_lt_mul_of_pos_right h₁ hp, hl n hn, le_abs_self (f n), h₂]

/-- Bounded two-site support and bounded norm of each term alone cannot
imply either order in Eq. (44). Both estimates fail already at time zero.
The example has unbounded incidence per site. -/
theorem fails_size_orders :
    (¬ ((fun n => (expVal (hamiltonian n) (cat n)).re) =O[atTop] fun n => (n:ℝ))) ∧
    (¬ ((fun n => matrixVariance (hamiltonian n) (cat n)) =O[atTop] fun n => (n:ℝ)^2)) := by
  constructor
  · have h := not_order (f := fun n => (expVal (hamiltonian n) (cat n)).re) 1
    simp only [pow_one] at h
    apply h
    intro n hn
    rw [(cat_moments hn).2.1]
    nlinarith [sq_nonneg (n:ℝ)]
  · apply not_order 2
    intro n hn
    rw [(cat_moments hn).2.2]
    have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [pow_le_pow_right₀ hp (show 3 ≤ 4 by decide)]

end Qatlib.Papers.ImagDBrak24.MainResults.PairTerms
