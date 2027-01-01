/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Agreement
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Output
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Extending a fixed-angle witness to greater depths

At depth eleven the discussion after Fig. 3 asks for a coefficient
above 2/π. The angle lists below are the printed four-place decimals
of Table 4. No optimality of those entries is required. The last
theorem takes a numerical lower bound as a hypothesis and derives
a uniform guarantee for the executed cut circuit at large degree.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Padding

open Definitions Message SK

variable {p : ℕ}

/-- Prefix one zero angle. -/
def pad (a : Fin p → ℝ) : Fin (p+1) → ℝ := Fin.cons 0 a

/-- Each edge word gains one sign per half. -/
def join (s : Bool × Bool) (u : Edges p) : Edges (p+1) :=
  (Fin.cons s.1 u.1, Fin.cons s.2 u.2)

private def split (p : ℕ) : ((Bool × Bool) × Edges p) ≃ Edges (p+1) where
  toFun e := join e.1 e.2
  invFun v := ((v.1 0, v.2 0), (fun i => v.1 i.succ, fun i => v.2 i.succ))
  left_inv e := by simp [join]
  right_inv e := by
    apply Prod.ext <;> funext i <;> cases i using Fin.cases <;> simp [join]

private theorem suffix_shift (b : Bool) (u : Fin p → Bool) (i : ℕ) :
    suffix (Fin.cons b u) (i+1) = suffix u i := by
  rw [suffix.eq_def, suffix.eq_def u]
  by_cases h : i < p
  · rw [dite_eq_left (by omega), dite_eq_left h]
    change (u ⟨i,h⟩ ^^ _) = _
    rw [suffix_shift _ _ (i+1)]
  · rw [dite_eq_right (by omega), dite_eq_right h]
termination_by p - i

private theorem phase_padded (γ : Fin p → ℝ) (s t : Bool × Bool) (u v : Edges p) :
    SK.phase (pad γ) (join s u) (join t v) = SK.phase γ u v := by
  rw [SK.phase_eq, SK.phase_eq, dot_layers, dot_layers, Fin.sum_univ_succ]
  simp [layer, pad, path_left, path_right, join, suffix_shift]

private theorem q_padded (β : Fin p → ℝ) (s : Bool × Bool) (u : Edges p) :
    Q (pad β) (join s u) = if s = (false,false) then Q β u else 0 := by
  rw [Q, Fin.prod_univ_succ]
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> simp [Q, mixer, join, pad]

private theorem scaled (g : Edges (p+1) → ℂ) (w : Edges (p+1) → ℂ)
    (v : Edges p → ℂ)
    (h : ∀ s u, w (join s u) = if s = (false,false) then v u else 0) :
    ∑ u, w u * g u = ∑ u, v u * g (join (false,false) u) := by
  rw [← (split p).sum_comp (fun u => w u * g u), Fintype.sum_prod_type]
  simp [split, h, Fintype.sum_prod_type]

/-- At every iteration only the two unchanged outer spins have nonzero weight. -/
theorem padded_weight (β γ : Fin p → ℝ) (m : ℕ) (s : Bool × Bool) (u : Edges p) :
    R (pad β) (pad γ) m (join s u) =
      if s = (false,false) then R β γ m u else 0 := by
  induction m generalizing s u with
  | zero => rw [initial, initial, q_padded]
  | succ m ih =>
    rw [iterate, iterate, q_padded, scaled _ _ _ ih]
    simp only [phase_padded]
    split_ifs <;> simp

private theorem as_sum (γ : Fin p → ℝ) (w : Edges p → ℂ) :
    observable γ w =
      (Complex.I / 2) * ∑ u, w u * ∑ v, w v * (SK.phase γ u v : ℂ) := by
  simp only [observable, Finset.mul_sum, mul_comm, mul_left_comm]

/-- A zero cost and mixing layer preserves the stabilized coefficient exactly. -/
theorem pad_value (β γ : Fin p → ℝ) :
    nuPInf (pad β) (pad γ) = nuPInf β γ := by
  have hv : R β γ (p+1) = R β γ p := by
    funext u
    rw [iterate, ← fixed]
  have hs := padded_weight β γ (p+1)
  rw [hv] at hs
  rw [edge_readout, edge_readout, as_sum, as_sum, scaled _ _ _ hs]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [scaled _ _ _ hs]
  simp only [phase_padded]

/-- Every value at a given depth is attained at all larger depths. -/
theorem embed_value {n : ℕ} (hn : p ≤ n) (β γ : Fin p → ℝ) :
    ∃ β' γ' : Fin n → ℝ, nuPInf β' γ' = nuPInf β γ := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨β, γ, rfl⟩
  | succ n _ ih =>
    obtain ⟨b,g,h⟩ := ih
    exact ⟨pad b,pad g,(pad_value b g).trans h⟩

/-- Propagate a strict threshold at fixed angles to the entire tail of depths. -/
theorem above_threshold {n : ℕ} (hn : p ≤ n) (β γ : Fin p → ℝ) {r : ℝ}
    (h : r < (nuPInf β γ).re) :
    ∃ β' γ' : Fin n → ℝ, r < (nuPInf β' γ').re := by
  obtain ⟨b,g,hv⟩ := embed_value hn β γ
  exact ⟨b,g,hv.symm ▸ h⟩

open Circuit Filter Topology SimpleGraph
open Qatlib.Foundations.QueryWordCore.Circuit

/-- One fixed finite-depth witness gives compatible deeper angles. For each
chosen depth one degree threshold works for all eligible regular graphs. -/
theorem run_above_threshold {n : ℕ} (hn : p ≤ n) (β γ : Fin p → ℝ) {r : ℝ}
    (h : r < (nuPInf β γ).re) :
    ∃ b g : Fin n → ℝ, nuPInf b g = nuPInf β γ ∧
      ∀ᶠ D : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet] {u v : V}
      (_ : LargeGirth G n) (_ : G.IsRegularOfDegree (D+1)) (_ : G.Adj u v),
      let ψ := Run 1 (fullWord D G.edgeFinset n b g) (plus V)
      1/2 + r / Real.sqrt D <
        (∑ x, ‖ψ x‖^2 * cut G.edgeFinset x) / G.edgeFinset.card := by
  obtain ⟨b,g,hv⟩ := embed_value hn β γ
  refine ⟨b,g,hv,?_⟩
  have hl : Tendsto (fun D => (nuPF b g D).re) atTop (𝓝 (nuPInf b g).re) :=
    (Complex.continuous_re.tendsto _).comp (Message.degree_limit b g)
  have hr : r < (nuPInf b g).re := by rwa [hv]
  filter_upwards [eventually_gt_atTop (0:ℕ),hl.eventually (Ioi_mem_nhds hr)] with D hD ha
  intro V _ _ G _ _ u v hg hd hadj
  dsimp only
  rw [run_cut_fraction b g hD hg hd hadj]
  exact add_lt_add_right (div_lt_div_of_pos_right ha (by positivity)) _

/-- The eleven printed β entries of Table 4, interpreted as exact rationals. -/
def tableBeta (i : Fin 11) : ℝ :=
  (![6268, 5070, 4502, 4195, 3822, 3451, 3036, 2571, 2051, 1459, 788] i : ℕ) / (10000 : ℝ)

/-- The eleven printed γ entries of Table 4, interpreted as exact rationals. -/
def tableGamma (i : Fin 11) : ℝ :=
  (![2019, 3799, 3963, 4196, 4291, 4431, 4611, 4895, 5299, 5821, 6406] i : ℕ) / (10000 : ℝ)

/-- Conditional transfer of a numerical certificate for the printed decimals.
The hypothesis concerns a single point at depth eleven. The conclusion
concerns actual expected cut fractions, with a separate degree threshold
for each prescribed depth. -/
theorem table_transfer {n : ℕ} (hn : 11 ≤ n)
    (h : 64079/100000 ≤ (nuPInf tableBeta tableGamma).re) :
    ∃ b g : Fin n → ℝ, nuPInf b g = nuPInf tableBeta tableGamma ∧
      ∀ᶠ D : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V]
      {G : SimpleGraph V} [G.LocallyFinite] [Fintype G.edgeSet] {u v : V}
      (_ : LargeGirth G n) (_ : G.IsRegularOfDegree (D+1)) (_ : G.Adj u v),
      let ψ := Run 1 (fullWord D G.edgeFinset n b g) (plus V)
      1/2 + (2 / Real.pi) / Real.sqrt D <
        (∑ x, ‖ψ x‖^2 * cut G.edgeFinset x) / G.edgeFinset.card := by
  apply run_above_threshold hn tableBeta tableGamma
  apply lt_of_lt_of_le _ h
  rw [div_lt_iff₀ Real.pi_pos]
  linarith only [Real.pi_gt_d2]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Padding
