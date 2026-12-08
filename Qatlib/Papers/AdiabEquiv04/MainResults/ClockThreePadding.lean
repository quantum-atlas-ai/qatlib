/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeAdiabatic
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeReadout

@[expose] public section

/-!
# Three-local simulation of a circuit already padded by the compiler

The valid width bound applies to the constructed clock length. This
allows the native endpoint controller to renumber the padded wires
before the input circuit's output is restored.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The ideal histories agree when all the addressed gates agree. -/
private theorem history_prefix_eq {n M : ℕ} (gates other : GateSeq n)
    (h : ∀ t : Fin M, gates t = other t) :
    historyState (L := M) gates = historyState other := by
  have hp (t : ℕ) (ht : t ≤ M) : prefixU gates t = prefixU other t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [prefix_succ, prefix_succ, ih (by omega), h ⟨t, by omega⟩]
  unfold historyState
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  funext x
  simp only [gamma, alpha, hp t (by omega)]

/-- The coordinate Euclidean error is symmetric. -/
private theorem vec_dist_comm {ι : Type} [Fintype ι] (a b : Vector ι) :
    l2Dist a b = l2Dist b a := by
  unfold l2Dist normSq
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro i _
  change Complex.normSq (a i - b i) = Complex.normSq (b i - a i)
  rw [← neg_sub, Complex.normSq_neg]

/-- At the native reciprocal budget, the already-padded physical path
has end-to-end output and the polynomial time-energy budget of Def. 2.2. -/
theorem source_three_compiled_sweep {n L M : ℕ} (hL : 2 ≤ L) (hM : 2 ≤ M)
    (gates : GateSeq n) (q : ℕ) (hq : 96 ≤ q) (hlen : M = 2 * L * q)
    (hwidth : n ≤ 2 * M) (hpad : ∀ t : Fin M, padGates gates L t = gates t) :
    let e : ℝ := 1 / (q : ℝ)
    let p := e / 4
    let J := (p ^ 2)⁻¹ * (M : ℝ) ^ 6
    let T := 3760128 * (M : ℝ) ^ 8 / p
    let ψ := sourceThreeEvolution n M hM gates J T
    0 < T ∧
    StateClose (partialTrace (ketDensity ψ)) (alpha gates L) e ∧
    T * sSup ((fun s : ℝ => ‖(sourcePathThree n M hM gates J s).mat‖) '' Set.Icc 0 1) ≤
      (18800640 * 64 * (2 : ℝ) ^ 15) * (L : ℝ) ^ 15 * (q : ℝ) ^ 18 := by
  intro e p J T ψ
  have hqReal : (96 : ℝ) ≤ q := by exact_mod_cast hq
  have hqPos : 0 < (q : ℝ) := by linarith
  have he : 0 < e := one_div_pos.mpr hqPos
  have heMax : e ≤ 1 / 96 := one_div_le_one_div_of_le (by norm_num) hqReal
  have hp : 0 < p := by dsimp [p]; positivity
  have hpMax : p ≤ 1 / 4 := by dsimp only [p]; linarith
  have hLargeNat : 384 ≤ M := by
    rw [hlen]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) hq
  have hLarge : 384 ≤ (M : ℝ) := by exact_mod_cast hLargeNat
  have hSquare := (sq_le_sq₀ hp.le (by norm_num : 0 ≤ (1 / 4 : ℝ))).2 hpMax
  have hEndSize : 16 * p ^ 2 ≤ (M : ℝ) := by nlinarith only [hSquare, hLarge]
  have hDynSize : 200 * p ^ 2 ≤ (M : ℝ) := by nlinarith only [hSquare, hLarge]
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hT : 0 < T := by dsimp only [T]; positivity
  obtain ⟨χ, z, hχ, hz, hχd⟩ := source_three_final_error hM gates p hp hwidth hEndSize hLarge
  have hPrep : PhaseClose ψ χ p :=
    source_three_adiabatic_error hM gates p p T hp hp hwidth hDynSize le_rfl χ hχ
  have hEnd : PhaseClose χ (historyState (L := M) gates) p := by
    refine ⟨z, hz, ?_⟩
    rw [vec_dist_comm]
    exact hχd
  have hRound : ⌈2 * (L : ℝ) / e⌉₊ = M := by
    have h₂ : 2 * (L : ℝ) / e = (M : ℝ) := by
      rw [hlen]
      push_cast
      change 2 * (L : ℝ) / (1 / q) = 2 * (L : ℝ) * q
      field_simp [hqPos.ne']
    rw [h₂, Nat.ceil_natCast]
  have hP : p + p = e / 2 := by dsimp only [p]; ring
  have hClose := phase_close_add ψ χ (historyState (L := M) gates) p p hPrep hEnd
  rw [hP, ← history_prefix_eq (padGates gates L) gates hpad] at hClose
  let readout (N : ℕ) := ∀ v : Vector (TotalBasis n N), IsNormalized v →
    PhaseClose v (historyState (L := N) (padGates gates L)) (e / 2) →
    StateClose (partialTrace (ketDensity v)) (alpha gates L) e
  have hread : readout M := by
    rw [← hRound]
    exact phase_close_padded_readout gates e he
  refine ⟨hT, hread ψ (source_three_evolution_normalized hM gates J T) hClose, ?_⟩
  calc
    _ ≤ 5 * T * (p ^ 2)⁻¹ * (M : ℝ) ^ 7 :=
      source_three_printed_time_energy hM gates p T hp (hpMax.trans (by norm_num)) hT.le hwidth
    _ = _ := by
      dsimp only [T, p, e]
      rw [hlen]
      push_cast
      field_simp [hqPos.ne']
      ring

end Qatlib.Papers.AdiabEquiv04.MainResults
