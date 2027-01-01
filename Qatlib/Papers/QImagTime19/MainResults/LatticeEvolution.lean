/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.CorrelationStep

@[expose] public section

/-!
# QITE on the original lattice, from the first update to the last

The unitaries are chosen on the ideal Trotter trajectory and run on
their own actual inputs. We track every prefix error and the physical
support of every operation. The width in arXiv:1901.07653v3, Equation
(34), gives the error in Equation (26). The size of a Manhattan
neighborhood is bounded separately, with both sides of each coordinate
and the central site included.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep

variable {N d m : ℕ} [NeZero m]

/-- Label of the current local term, including wraparound between rounds. -/
def index (m : ℕ) [NeZero m] (s : ℕ) : Fin m :=
  ⟨s % m, Nat.mod_lt _ (Nat.pos_of_neZero m)⟩

/-- A one-step approximation on the ideal input gives the following
recurrence when the same unitary is run on an approximate input. -/
theorem propagate {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : Matrix ι ι ℂ} (hu : U ∈ Matrix.unitaryGroup ι ℂ)
    {x y : State ι} (z : State ι) {δ : ℝ} (he : ‖y - act U x‖ ≤ δ) :
    ‖y - act U z‖ ≤ ‖x - z‖ + δ := by
  refine (norm_sub_le_norm_sub_add_norm_sub y (act U x) (act U z)).trans ?_
  rw [← act_sub, norm_act_unitary hu, add_comm]
  exact add_le_add_right he _

variable {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C τ v : ℝ}

/-- Finite trajectory theorem with an arbitrary nonnegative radius.
The correlation hypothesis is needed only on the actual ideal states
that occur before the final step. -/
theorem trajectory (L : ℕ) (hs : ∀ i, Supported (S i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1)
    (hψ : ‖ψ‖ = 1) (ht : |τ| ≤ 1 / 2) (hv : 0 ≤ v)
    (hc : ∀ s < L, Clustering p C (trotterSeq H τ ψ s)) :
    let δ := 2 * Real.sqrt 2 * Real.exp (-v / (2 * C))
    ∃ U : ℕ → Matrix (Bits N) (Bits N) ℂ,
      (∀ s < L, LocalUnitary (splitSites (neighborhood p (S (index m s)) v)) (U s) ∧
        U s ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
        ‖trotterSeq H τ ψ (s+1) - act (U s) (trotterSeq H τ ψ s)‖ ≤ δ) ∧
      ∀ s ≤ L, ‖trotterSeq H τ ψ s - qiteSeq U ψ s‖ ≤ s * δ := by
  intro δ
  have ha (s : ℕ) : ∃ V : Matrix (Bits N) (Bits N) ℂ, s < L →
      LocalUnitary (splitSites (neighborhood p (S (index m s)) v)) V ∧
      V ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      ‖trotterSeq H τ ψ (s+1) - act V (trotterSeq H τ ψ s)‖ ≤ δ := by
    by_cases h : s < L
    · obtain ⟨W,hw⟩ := step (trotterSeq_norm_eq_one H τ hψ s) (hc s h)
        (hs (index m s)) (hH _) ht hv
      exact ⟨W, fun _ => hw⟩
    · exact ⟨1, fun hs' => (h hs').elim⟩
  choose U hu using ha
  refine ⟨U,hu,?_⟩
  intro s hsl
  refine accumulated_error_le s δ _ (Ψ := qiteSeq U ψ) (Φ := trotterSeq H τ ψ) rfl ?_ le_rfl
  intro k hk
  obtain ⟨_,hv,he⟩ := hu k (hk.trans_le hsl)
  rw [qiteSeq]
  exact propagate hv _ he

/-- Clip the radius at zero when a loose tolerance gives a negative logarithm. -/
def radius (C : ℝ) (n m : ℕ) (ε : ℝ) : ℝ := max 0 (qiteDomainWidth C n m ε)

/-- The radius choice maintains the error budget even after clipping. -/
theorem budget {n : ℕ} {ε : ℝ} (hC : 0 < C) (hn : 0 < n) (hε : 0 < ε) :
    ((n * m : ℕ) : ℝ) * (2 * Real.sqrt 2 * Real.exp (-radius C n m ε / (2 * C))) ≤ ε := by
  refine le_trans ?_ (qite_error_budget C hC.ne' hn (Nat.pos_of_neZero m) hε)
  unfold qiteStepError
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (le_max_right _ _)) (by positivity))) (by positivity)) (by positivity)

/-- Equations (26)–(34) for normalized Trotter factors on specified sites.
The qubit bound uses the actual integer lattice. The result concerns
existence and support of the unitaries, without an oracle for finding them. -/
theorem global_error {k n : ℕ} {β ε : ℝ}
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hn : 0 < n) (hβ : 0 ≤ β) (ht : 2 * β ≤ n) (hε : 0 < ε)
    (hc : ∀ s < n * m, Clustering p C (trotterSeq H (β / n) ψ s)) :
    let v := radius C n m ε
    ∃ U : ℕ → Matrix (Bits N) (Bits N) ℂ,
      (∀ s < n * m,
        let T := neighborhood p (S (index m s)) v
        LocalUnitary (splitSites T) (U s) ∧ U s ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
        T.card ≤ min N (k * (2 * ⌊v⌋₊ + 1) ^ d) ∧
        ActsOnAtMost (min N (k * (2 * ⌊v⌋₊ + 1) ^ d)) (U s)) ∧
      ‖trotterSeq H (β / n) ψ (n*m) - qiteSeq U ψ (n*m)‖ ≤ ε := by
  intro v
  have ht' : |β / (n : ℝ)| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    linarith
  obtain ⟨U,hU,hf⟩ := trajectory (n*m) hs hH hψ ht' (show 0 ≤ v from le_max_left _ _) hc
  refine ⟨U,?_,(hf _ le_rfl).trans (budget hC hn hε)⟩
  intro s hsl T
  obtain ⟨hl,hu,_⟩ := hU s hsl
  have he : T.card ≤ min N (k * (2 * ⌊v⌋₊ + 1)^d) := by
    refine le_min ?_ ((neighborhood_card _ _ _).trans (Nat.mul_le_mul_right _ (hk _)))
    simpa using Finset.card_le_univ T
  exact ⟨hl,hu,he,sites_budget T hl he⟩

end Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution
