/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ArthurMerlin05.StaticGames.Qam.CoinSampling

@[expose] public section


/-!
Strict Proposition 4.3 regressions: independently inhabited yes/no games,
inclusive threshold endpoints, an actual failing coin, and identity/zero
quantum effects over the complete normalized-witness domain.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QatlibTests.ArthurCoins

open Qatlib.Papers.ArthurMerlin05.StaticGames.CoinSampling
open Qatlib.Papers.ArthurMerlin05.StaticGames
open Qatlib.Foundations.PureStateMath
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

/-- Simultaneous same-profile error assumptions cannot describe a QAM input. -/
example {s : ℕ} (μ : Fin (Qdim s) → ℝ) :
    ¬ (coinAverage (fun y => 1 - μ y) ≤ (1 / 9 : ℝ) ∧ coinAverage μ ≤ 1 / 9) := by
  rintro ⟨hyes, hno⟩
  rw [avg_complement] at hyes
  linarith

/-- A one-witness game records an explicit finite acceptance profile. -/
private def flatGame {s : ℕ} (p : Fin (Qdim s) → ℝ)
    (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1) : Game s Unit where
  payoff y _ := p y
  valid y _ := hp y

/-- The actual supremum of a constant witness profile is its specified probability. -/
private theorem flat_max {s : ℕ} (p : Fin (Qdim s) → ℝ)
    (hp : ∀ y, 0 ≤ p y ∧ p y ≤ 1) (y : Fin (Qdim s)) :
    coinMax (flatGame p hp) y = p y := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨w, rfl⟩
    exact le_rfl
  · exact payoff_le_max (flatGame p hp) y ()

/-- A single exceptional coin contributes its actual value rather than the background value. -/
private theorem sum_spike {Y : Type*} [Fintype Y] [DecidableEq Y]
    (b : Y) (a c : ℝ) :
    (∑ y : Y, if y = b then a else c) = a + ((Fintype.card Y : ℝ) - 1) * c := by
  classical
  calc
    (∑ y : Y, if y = b then a else c) =
        ∑ y : Y, ((if y = b then a - c else 0) + c) := by
      apply Finset.sum_congr rfl
      intro y _
      split_ifs <;> ring
    _ = (a - c) + (Fintype.card Y : ℝ) * c := by
      simp [Finset.sum_add_distrib]
    _ = a + ((Fintype.card Y : ℝ) - 1) * c := by ring

/-- A coin exactly on the completeness threshold is counted as good. -/
private def boundaryYes : Game 2 Unit :=
  flatGame (fun y => if y = 0 then 2 / 3 else 1) (by intro y; split_ifs <;> norm_num)

/-- A coin exactly on the soundness threshold is counted as good. -/
private def boundaryNo : Game 2 Unit :=
  flatGame (fun y => if y = 0 then 1 / 3 else 0) (by intro y; split_ifs <;> norm_num)

/-- The completeness threshold is inclusive rather than a strict inequality. -/
example : coinMax boundaryYes 0 = (2 / 3 : ℝ) := by
  simpa [boundaryYes] using flat_max
    (fun y : Fin (Qdim 2) => if y = 0 then 2 / 3 else 1)
    (by intro y; split_ifs <;> norm_num) 0

/-- The soundness threshold is inclusive rather than a strict inequality. -/
example : coinMax boundaryNo 0 = (1 / 3 : ℝ) := by
  simpa [boundaryNo] using flat_max
    (fun y : Fin (Qdim 2) => if y = 0 then 1 / 3 else 0)
    (by intro y; split_ifs <;> norm_num) 0

/-- A genuine yes-instance strategy satisfies the source completeness premise. -/
example : (2 / 3 : ℝ) ≤ coinFrac (fun y => 2 / 3 ≤ coinMax boundaryYes y) := by
  apply sourceYes boundaryYes
  refine ⟨fun _ => (), ?_⟩
  norm_num [boundaryYes, flatGame, coinAverage, sum_spike, Qdim]

/-- A distinct no-instance satisfies universal soundness over all strategies. -/
example : (2 / 3 : ℝ) ≤ coinFrac (fun y => coinMax boundaryNo y ≤ 1 / 3) := by
  apply sourceNo boundaryNo
  intro strategy
  norm_num [boundaryNo, flatGame, coinAverage, Qdim, Fin.sum_univ_succ]

/-- A high-completeness game may still contain one genuinely bad public coin. -/
private def mixedYes : Game 4 Unit :=
  flatGame (fun y => if y = 0 then 0 else 1) (by intro y; split_ifs <;> norm_num)

/-- The yes-case proof handles a nonempty failing set without asserting all coins are good. -/
example : (2 / 3 : ℝ) ≤ coinFrac (fun y => 2 / 3 ≤ coinMax mixedYes y) := by
  apply sourceYes mixedYes
  refine ⟨fun _ => (), ?_⟩
  norm_num [mixedYes, flatGame, coinAverage, sum_spike, Qdim]

/-- The mixed game's first coin really fails the desired acceptance threshold. -/
example : ¬ (2 / 3 : ℝ) ≤ coinMax mixedYes 0 := by
  have hm : coinMax mixedYes 0 = 0 := by
    simpa [mixedYes] using flat_max
      (fun y : Fin (Qdim 4) => if y = 0 then 0 else 1)
      (by intro y; split_ifs <;> norm_num) 0
  rw [hm]
  norm_num

/-- The identity effect accepts every normalized witness with probability one. -/
private theorem accept_one {m : ℕ} (ψ : QState (Fin (Qdim m))) (hψ : Normalized ψ) :
    acceptProb (1 : Operator (Qdim m)) ψ = 1 := by
  unfold acceptProb
  rw [Matrix.one_mulVec, (normalized_iff_inner_self ψ).mp hψ]
  rfl

/-- A fully physical yes-instance inhabits the Born-game completeness branch. -/
example : (2 / 3 : ℝ) ≤ coinFrac (fun y =>
    2 / 3 ≤ coinMax
      (bornGame (m := 1) (s := 1) (fun _ => 1)
        (fun _ => Matrix.PosSemidef.one)
        (by intro _; simp only [sub_self]; exact Matrix.PosSemidef.zero)) y) := by
  have h := sourceBorn43 (m := 1) (s := 1) (fun _ => 1)
    (fun _ => Matrix.PosSemidef.one)
    (by intro _; simp only [sub_self]; exact Matrix.PosSemidef.zero) True ?_ ?_
  · exact h.1 trivial
  · intro _
    refine ⟨fun _ => (Classical.choice (bornNonempty 1)).val,
      fun _ => (Classical.choice (bornNonempty 1)).property, ?_⟩
    simp only [accept_one _ (Classical.choice (bornNonempty 1)).property]
    norm_num [coinAverage, Qdim, Fin.sum_univ_succ]
  · intro hfalse _ _
    exact (hfalse trivial).elim

/-- A fully physical no-instance inhabits universal soundness without completeness assumptions. -/
example : (2 / 3 : ℝ) ≤ coinFrac (fun y =>
    coinMax
      (bornGame (m := 1) (s := 1) (fun _ => 0)
        (fun _ => Matrix.PosSemidef.zero)
        (by intro _; simp only [sub_zero]; exact Matrix.PosSemidef.one)) y ≤ 1 / 3) := by
  have h := sourceBorn43 (m := 1) (s := 1) (fun _ => 0)
    (fun _ => Matrix.PosSemidef.zero)
    (by intro _; simp only [sub_zero]; exact Matrix.PosSemidef.one) False ?_ ?_
  · exact h.2 (by simp)
  · intro hfalse
    exact hfalse.elim
  · intro _ strategy _
    norm_num [acceptProb, Qatlib.Foundations.PureStateMath.Inner,
      Matrix.mulVec, dotProduct, coinAverage,
      Qdim, Fin.sum_univ_succ]

end QatlibTests.ArthurCoins
