/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
public import Qatlib.Papers.AdiabLimit07.MainResults.SearchDriver

@[expose] public section

/-!
# Spectral growth and exponential runtime for uniform-start search

In [IoannouMosca2008], Eq. (21) controls the dimension of an entire complement.
The number of energy levels only enters when looking for one large eigenspace
inside that complement. Here all inputs, including the schedule and partitions,
can depend on the number of qubits. The success threshold may be the reciprocal of
any subexponential function, including a polynomial as on p. 4. Each exponential
lower bound holds for any fixed base between one and `√2`.

The energy, solution-count and level-count assumptions are explicit. Eqs. (9)–(12)
do not by themselves bound their growth.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabLimit07.MainResults

open Matrix Filter
open scoped Asymptotics
open Qatlib.Foundations.PureStateMath

/-- Growth slower in magnitude than `bⁿ` for every fixed `b > 1`. -/
def Subexponential (f : ℕ → ℝ) : Prop :=
  ∀ b : ℝ, 1 < b → f =o[atTop] (fun n : ℕ => b ^ n)

/-- Polynomial upper bounds on an energy, multiplicity or time meet the growth
hypothesis. The bound only needs to hold for all sufficiently large sizes. -/
theorem subexponential_of_polynomial {f : ℕ → ℝ} {k : ℕ}
    (h : f =O[atTop] (fun n : ℕ => (n : ℝ) ^ k)) : Subexponential f :=
  fun _ hb => h.trans_isLittleO (isLittleO_pow_const_const_pow_of_one_lt k hb)

private theorem sqrt_two_gt_one : 1 < Real.sqrt 2 := by
  simpa using Real.sqrt_lt_sqrt zero_le_one
    (by norm_num : (1 : ℝ) < 2)

private theorem sqrt_configurations (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
  rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt 2 ^ n by positivity), ← pow_mul, mul_comm n,
    pow_mul, Real.sq_sqrt (by norm_num)]

private theorem Subexponential.product {f g : ℕ → ℝ} (hf : Subexponential f)
    (hg : Subexponential g) : Subexponential (fun n => f n * g n) := by
  intro r hr
  have hs : 1 < Real.sqrt r := by simpa using Real.sqrt_lt_sqrt zero_le_one hr
  refine ((hf _ hs).mul (hg _ hs)).congr (fun _ => rfl) (fun n => ?_)
  rw [← mul_pow, ← pow_two, Real.sq_sqrt (by linarith)]

-- The varying quantity y can be a runtime, a whole complement or its average
-- size per spectral label. This implication also handles a vanishing coefficient.
private theorem eventual_lower {A B : ℕ → ℝ} (ha : Subexponential A) (hb : Subexponential B)
    {c r : ℝ} (hc : 0 < c) (hr : 1 < r) (hr₂ : r < Real.sqrt 2) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, 0 ≤ y →
      c * Real.sqrt ((2 : ℝ) ^ n) ≤ A n + 2 * B n * y → r ^ n ≤ y := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hratio : 1 < Real.sqrt 2 / r := (one_lt_div hr₀).mpr hr₂
  filter_upwards [(ha _ sqrt_two_gt_one).def (show 0 < c / 2 by positivity),
    (hb _ hratio).def (show 0 < c / 4 by positivity)] with n hA hB
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hA hB
  intro y hy bound
  rw [sqrt_configurations] at bound
  by_contra! hlt
  have hprod : B n * y < c / 4 * Real.sqrt 2 ^ n := by
    calc
      _ ≤ (c / 4 * (Real.sqrt 2 / r) ^ n) * y :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hB) hy
      _ < (c / 4 * (Real.sqrt 2 / r) ^ n) * r ^ n :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      _ = _ := by rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hr₀.ne']
  linarith only [hprod, bound, (le_abs_self _).trans hA]

variable {n q : ℕ}

private theorem complement_nonneg (idx : Reg n → Fin (q + 1)) (j : Fin (q + 1)) :
    0 ≤ eigenspaceComplementDim idx j := by
  have h := Finset.card_le_univ (qBlock idx j)
  rw [card_reg] at h
  exact sub_nonneg.mpr (by exact_mod_cast h)

private theorem initial_bound (a : Interpolation n) {c : ℝ} (hc : c ≤ a.success)
    (K : Fin (a.q + 1)) :
    c * Real.sqrt ((2 : ℝ) ^ n) ≤
      a.solutions + 2 * a.solutions * a.maxF * eigenspaceComplementDim a.Q K * a.T := by
  have h : 1 ≤ Real.sqrt ((2 : ℝ) ^ n) := by
    rw [sqrt_configurations]
    exact one_le_pow₀ sqrt_two_gt_one.le
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans ((a.initial_tradeoff K).trans
    (add_le_add_left (div_le_self (by unfold Interpolation.solutions; positivity) h) _))

private theorem final_bound (a : Interpolation n) {c : ℝ} (hc : c ≤ a.success)
    (J : Fin (a.p + 1)) :
    c * Real.sqrt ((2 : ℝ) ^ n) ≤
      a.solutions + 2 * a.solutions * a.maxE * eigenspaceComplementDim a.P J * a.T :=
  (mul_le_mul_of_nonneg_right hc (by positivity)).trans (a.final_tradeoff J)

private theorem weighted_lower {A B g : ℕ → ℝ} (ha : Subexponential A)
    (hb : Subexponential B) (hg : Subexponential g)
    {r : ℝ} (hr : 1 < r) (hr₂ : r < Real.sqrt 2) :
    ∀ᶠ n : ℕ in atTop, 0 < g n → ∀ y : ℝ, 0 ≤ y →
      1 / g n * Real.sqrt ((2 : ℝ) ^ n) ≤ A n + 2 * B n * y → r ^ n ≤ y := by
  filter_upwards [eventual_lower (ha.product hg) (hb.product hg) one_pos hr hr₂] with n lim
  intro hn y hy h
  have h' := mul_le_mul_of_nonneg_right h hn.le
  rw [mul_right_comm (1 / g n), div_mul_cancel₀ _ hn.ne'] at h'
  apply lim _ hy
  linarith only [h']

private theorem constant_growth (v : ℝ) : Subexponential (fun _ => v) := by
  intro r hr
  simpa using (isLittleO_pow_pow_of_lt_left (show (0 : ℝ) ≤ 1 from zero_le_one) hr).const_mul_left v

variable (a : ∀ n, Interpolation n) {c r : ℝ} {g : ℕ → ℝ}

private theorem constant_success (hc : 0 < c) (hs : ∀ᶠ n in atTop, c ≤ (a n).success) :
    ∀ᶠ n in atTop, 0 < 1 / c ∧ 1 / (1 / c) ≤ (a n).success := by
  filter_upwards [hs] with n hn
  exact ⟨by positivity, by simpa using hn⟩

/-- For success at least 1/g(n), a small initial complement still forces
exponential runtime if g, the solution count and the energy scale are subexponential. -/
theorem initial_complement_runtime_at_threshold
    (K : ∀ n, Fin ((a n).q + 1))
    (hg : Subexponential g) (hs : ∀ᶠ n in atTop, 0 < g n ∧ 1 / g n ≤ (a n).success)
    (hP : Subexponential (fun n => (a n).solutions))
    (hF : Subexponential (fun n => (a n).maxF))
    (hd : Subexponential (fun n => eigenspaceComplementDim (a n).Q (K n)))
    (hr : 1 < r) (hr₂ : r < Real.sqrt 2) :
    ∀ᶠ n in atTop, r ^ n ≤ (a n).T := by
  filter_upwards [hs, weighted_lower hP ((hP.product hF).product hd) hg hr hr₂] with n hn lim
  apply lim hn.1 _ (a n).time
  linarith only [initial_bound (a n) hn.2 (K n)]

/-- A small initial spectral complement forces exponential time at constant
success. One can take a largest block for `K n`. The estimate does not assume
positive complement, positive energy, or a bound on the number of levels. -/
theorem exponential_time_of_initial_complement
    (K : ∀ n, Fin ((a n).q + 1))
    (hc : 0 < c) (hs : ∀ᶠ n in atTop, c ≤ (a n).success)
    (hP : Subexponential (fun n => (a n).solutions))
    (hF : Subexponential (fun n => (a n).maxF))
    (hd : Subexponential (fun n => eigenspaceComplementDim (a n).Q (K n)))
    (hr : 1 < r) (hr₂ : r < Real.sqrt 2) :
    ∀ᶠ n in atTop, r ^ n ≤ (a n).T :=
  initial_complement_runtime_at_threshold a K (constant_growth (1 / c))
    (constant_success a hc hs) hP hF hd hr hr₂

/-- A small final complement forces exponential runtime even with an
inverse-polynomial success threshold, or any subexponential denominator g. -/
theorem final_complement_runtime_at_threshold
    (J : ∀ n, Fin ((a n).p + 1))
    (hg : Subexponential g) (hs : ∀ᶠ n in atTop, 0 < g n ∧ 1 / g n ≤ (a n).success)
    (hP : Subexponential (fun n => (a n).solutions))
    (hE : Subexponential (fun n => (a n).maxE))
    (hd : Subexponential (fun n => eigenspaceComplementDim (a n).P (J n)))
    (hr : 1 < r) (hr₂ : r < Real.sqrt 2) :
    ∀ᶠ n in atTop, r ^ n ≤ (a n).T := by
  filter_upwards [hs, weighted_lower hP ((hP.product hE).product hd) hg hr hr₂] with n hn lim
  apply lim hn.1 _ (a n).time
  linarith only [final_bound (a n) hn.2 (J n)]

/-- The analogous runtime bound for any small final spectral complement,
including the complement of the excited space of a binary search oracle. -/
theorem exponential_time_of_final_complement
    (J : ∀ n, Fin ((a n).p + 1))
    (hc : 0 < c) (hs : ∀ᶠ n in atTop, c ≤ (a n).success)
    (hP : Subexponential (fun n => (a n).solutions))
    (hE : Subexponential (fun n => (a n).maxE))
    (hd : Subexponential (fun n => eigenspaceComplementDim (a n).P (J n)))
    (hr : 1 < r) (hr₂ : r < Real.sqrt 2) :
    ∀ᶠ n in atTop, r ^ n ≤ (a n).T :=
  final_complement_runtime_at_threshold a J (constant_growth (1 / c))
    (constant_success a hc hs) hP hE hd hr hr₂

/-- At inverse-subexponential success, every endpoint block still leaves an
exponential complement if time, solution count and energy scales are subexponential. -/
theorem complement_growth_at_threshold
    (hg : Subexponential g) (hs : ∀ᶠ n in atTop, 0 < g n ∧ 1 / g n ≤ (a n).success)
    (hP : Subexponential (fun n => (a n).solutions))
    (hF : Subexponential (fun n => (a n).maxF))
    (hE : Subexponential (fun n => (a n).maxE))
    (ht : Subexponential (fun n => (a n).T))
    (hr : 1 < r) (hr₂ : r < Real.sqrt 2) :
    ∀ᶠ n in atTop,
      (∀ K, r ^ n ≤ eigenspaceComplementDim (a n).Q K) ∧
      (∀ J, r ^ n ≤ eigenspaceComplementDim (a n).P J) := by
  filter_upwards [hs, weighted_lower hP ((hP.product hF).product ht) hg hr hr₂,
    weighted_lower hP ((hP.product hE).product ht) hg hr hr₂] with n hn limF limE
  constructor
  · intro K
    apply limF hn.1 _ (complement_nonneg _ _)
    linarith only [initial_bound (a n) hn.2 K]
  · intro J
    apply limE hn.1 _ (complement_nonneg _ _)
    linarith only [final_bound (a n) hn.2 J]

/-- With subexponential time, solution count and energy scales, *every* spectral
block leaves an exponentially large complement at each endpoint. There is no
restriction on the number of levels. -/
theorem exponential_complements_of_subexponential_time
    (hc : 0 < c) (hs : ∀ᶠ n in atTop, c ≤ (a n).success)
    (hP : Subexponential (fun n => (a n).solutions))
    (hF : Subexponential (fun n => (a n).maxF))
    (hE : Subexponential (fun n => (a n).maxE))
    (ht : Subexponential (fun n => (a n).T))
    (hr : 1 < r) (hr₂ : r < Real.sqrt 2) :
    ∀ᶠ n in atTop,
      (∀ K, r ^ n ≤ eigenspaceComplementDim (a n).Q K) ∧
      (∀ J, r ^ n ≤ eigenspaceComplementDim (a n).P J) :=
  complement_growth_at_threshold a (constant_growth (1 / c))
    (constant_success a hc hs) hP hF hE ht hr hr₂

/-- Two distinct eigenvalues have orthogonal families of eigenvectors of size
at least `d` each. A common orthonormal basis witnesses all inner products, so
the sizes count independent vectors rather than repeated eigenvalue labels. -/
def TwoLargeEigenspaces (H : Matrix (Reg n) (Reg n) ℂ) (d : ℝ) : Prop :=
  ∃ (v : Reg n → QState (Reg n)) (A B : Finset (Reg n)) (α β : ℝ),
    (∀ x y, QInner (v x) (v y) = if x = y then 1 else 0) ∧
    Disjoint A B ∧ α ≠ β ∧ d ≤ A.card ∧ d ≤ B.card ∧
    (∀ x ∈ A, H *ᵥ v x = (α : ℂ) • v x) ∧
    (∀ y ∈ B, H *ᵥ v y = (β : ℂ) • v y)

private theorem spectral_pair {H : Matrix (Reg n) (Reg n) ℂ} {d : ℝ}
    (idx : Reg n → Fin (q + 1)) (f : Fin (q + 1) → ℝ) (hf : StrictMono f)
    (v : Reg n → QState (Reg n)) (hv : ∀ x y, QInner (v x) (v y) = if x = y then 1 else 0)
    (heig : ∀ x, H *ᵥ v x = (f (idx x) : ℂ) • v x)
    (hpos : ∀ j, 0 < eigenspaceComplementDim idx j)
    (hcard : ∀ j, (q : ℝ) * d ≤ eigenspaceComplementDim idx j) :
    TwoLargeEigenspaces H d := by
  have hq : 0 < q := by
    by_contra! h
    have z := Nat.eq_zero_of_le_zero h
    subst q
    have hz : qBlock idx 0 = Finset.univ := by
      ext x
      simp [qBlock, Fin.eq_zero]
    have h := hpos 0
    simp [eigenspaceComplementDim, hz] at h
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image
    (fun j => (qBlock idx j).card) Finset.univ_nonempty
  obtain ⟨k, hkj, h₁, h₂⟩ := two_spectral_blocks_bound_complement idx j hq
    (fun i => hj i (Finset.mem_univ i))
  have hq' : 0 < (q : ℝ) := by positivity
  refine ⟨v, qBlock idx j, qBlock idx k, f j, f k, hv, ?_, hf.injective.ne hkj.symm,
    le_of_mul_le_mul_left ((hcard j).trans h₁) hq',
    le_of_mul_le_mul_left ((hcard j).trans h₂) hq', ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hkj ((Finset.mem_filter.mp hy).2.symm.trans (Finset.mem_filter.mp hx).2)
  · intro x hx
    rw [heig, (Finset.mem_filter.mp hx).2]
  · intro y hy
    rw [heig, (Finset.mem_filter.mp hy).2]

private theorem level_count_bound {m : ℕ → ℕ} (h : Subexponential (fun n => (m n : ℝ)))
    {R : ℝ} (hr : 1 < r) (hR : r < R) :
    ∀ᶠ n in atTop, (m n : ℝ) * r ^ n ≤ R ^ n := by
  have hr₀ : 0 < r := by linarith
  have hratio : 1 < R / r := (one_lt_div hr₀).mpr hR
  have hR₀ : 0 < R := hr₀.trans hR
  filter_upwards [(h _ hratio).def one_pos] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hn
  simpa only [← mul_pow, div_mul_cancel₀ _ hr₀.ne'] using
    mul_le_mul_of_nonneg_right hn (pow_nonneg hr₀.le n)

/-- The two-eigenspace bound for the inverse-polynomial target on p. 4 of
[IoannouMosca2008]. More generally, the reciprocal g of the success target may be
any eventually positive subexponential function. -/
theorem two_large_eigenspaces_at_threshold
    (hg : Subexponential g) (hs : ∀ᶠ n in atTop, 0 < g n ∧ 1 / g n ≤ (a n).success)
    (hP : Subexponential (fun n => (a n).solutions))
    (hF : Subexponential (fun n => (a n).maxF))
    (hE : Subexponential (fun n => (a n).maxE))
    (ht : Subexponential (fun n => (a n).T))
    (hq : Subexponential (fun n => ((a n).q : ℝ)))
    (hp : Subexponential (fun n => ((a n).p : ℝ)))
    (hr : 1 < r) (hr₂ : r < Real.sqrt 2) :
    ∀ᶠ n in atTop,
      TwoLargeEigenspaces (hadamardHamiltonian (a n).F (a n).Q) (r ^ n) ∧
      TwoLargeEigenspaces (computationalHamiltonian (a n).E (a n).P) (r ^ n) := by
  obtain ⟨R, hrR, hR⟩ := exists_between hr₂
  have hR₀ : 0 < R := zero_lt_one.trans (hr.trans hrR)
  filter_upwards [complement_growth_at_threshold a hg hs hP hF hE ht
    (hr.trans hrR) hR, level_count_bound hq hr hrR, level_count_bound hp hr hrR]
    with n hcpl hq' hp'
  constructor
  · refine spectral_pair (a n).Q (a n).F (a n).strictF
      (fun x => ApplyGate (HadamardN n) (Ket x)) ?_
      (fun x => hadamardDiagonal_eigenvector (fun z => (a n).F ((a n).Q z)) x)
      (fun j => (pow_pos hR₀ n).trans_le (hcpl.1 j)) (fun j => hq'.trans (hcpl.1 j))
    intro x y
    exact (inner_applyGate (hadamardN_unitary n) (Ket x) (Ket y)).trans (inner_ket_ket x y)
  · exact spectral_pair (a n).P (a n).E (a n).strictE Ket inner_ket_ket
      (fun y => computational_eigenvector (fun z => (a n).E ((a n).P z)) y)
      (fun j => (pow_pos hR₀ n).trans_le (hcpl.2 j)) (fun j => hp'.trans (hcpl.2 j))

/-- At constant success, subexponential runtime, energy scales and number of
solutions force two exponentially large orthogonal eigenspaces at *each* end
if the counts of spectral levels are also subexponential. The counts are
needed to pass from the complementary dimensions to individual eigenspaces. -/
theorem two_large_eigenspaces_of_subexponential_time
    (hc : 0 < c) (hs : ∀ᶠ n in atTop, c ≤ (a n).success)
    (hP : Subexponential (fun n => (a n).solutions))
    (hF : Subexponential (fun n => (a n).maxF))
    (hE : Subexponential (fun n => (a n).maxE))
    (ht : Subexponential (fun n => (a n).T))
    (hq : Subexponential (fun n => ((a n).q : ℝ)))
    (hp : Subexponential (fun n => ((a n).p : ℝ)))
    (hr : 1 < r) (hr₂ : r < Real.sqrt 2) :
    ∀ᶠ n in atTop,
      TwoLargeEigenspaces (hadamardHamiltonian (a n).F (a n).Q) (r ^ n) ∧
      TwoLargeEigenspaces (computationalHamiltonian (a n).E (a n).P) (r ^ n) :=
  two_large_eigenspaces_at_threshold a (constant_growth (1 / c))
    (constant_success a hc hs) hP hF hE ht hq hp hr hr₂

/-- Equation (30) also forces exponential runtime at success at least `1/g(n)`,
provided both g and the oracle energy are subexponential. Positivity of the
denominator and nonnegativity of the energy are only required at the size used. -/
theorem interpolated_search_time_at_threshold {E : ℕ → ℝ}
    (hE : Subexponential E) (hg : Subexponential g) (hr : 1 < r) (hr₂ : r < Real.sqrt 2) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ E n → 0 < g n →
      ∀ (F : Reg n → ℝ) (w : Reg n) (s : ℝ → ℝ) (ψ : ℝ → QState (Reg n)) (T : ℝ),
        0 ≤ T → Set.MapsTo s (Set.Icc 0 T) (Set.Icc 0 1) → InitialUniform ψ →
        SchrodingerIVP (fun t => genHamiltonian (s t) (hadamardDiagonal F)
          (finalProjector (E n) w)) ψ T →
        1 / g n ≤ BornProb (ψ T) w → r ^ n ≤ T := by
  filter_upwards [weighted_lower (constant_growth 1) hE hg hr hr₂] with n lim
  intro he hgn F w s ψ T hT hs h₀ h hsucc
  have low := hsucc.trans (interpolated_search_success F (E n) w s ψ hT he hs h₀ h)
  rw [le_div_iff₀ (by positivity)] at low
  apply lim hgn T hT
  linarith only [low]

end Qatlib.Papers.AdiabLimit07.MainResults
