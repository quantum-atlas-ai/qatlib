/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Variation
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Compressed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sequences representing the physical matrix and its positive modes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}

open StrongField (clip)

/-- Two sequences representing the two distinguished-bit branches. -/
abbrev Shape := Fin 2 → ℕ → ℝ

/-- Restriction to the physical layers. -/
def restrict (n : ℕ) (X : Shape) (z : Site n) := X z.1 z.2

/-- Mean energy of the finite vector with the original field. -/
def energy (n : ℕ) (s : ℝ) (X : Shape) := mean (restrict n X) (bushHLam n 1 s)

/-- Extension by the last physical component of each branch. -/
def extend (v : Site n → ℝ) (b : Fin 2) (i : ℕ) :=
  v (b,⟨min i n,by omega⟩)

/-- Restriction recovers the original physical vector. -/
theorem restrict_extend (v : Site n → ℝ) : restrict n (extend v) = v := by
  funext ⟨b,i⟩
  simp [restrict,extend,min_eq_left (Nat.le_of_lt_succ i.isLt)]

/-- Parameters for rows outside the terminal layer of interpolation times. -/
structure Regular (n : ℕ) (s : ℝ) : Prop where
  /-- At least one ordinary spin. -/
  size : 1 ≤ n
  /-- Positive transverse parameter. -/
  time : s ∈ Set.Ico (0:ℝ) 1
  /-- Lower cutoff for the total transverse parameter. -/
  field : 2 ≤ N n*(1-s)

/-- Positive, normalized physical ground state in sequence notation. -/
structure Band (n : ℕ) (s : ℝ) (X : Shape) : Prop where
  /-- Only the preterminal region requires this analysis. -/
  path : Regular n s
  /-- Positivity extended beyond the last physical component. -/
  pos : ∀ b i, 0 < X b i
  /-- Variational minimality for the actual matrix. -/
  ground : Ground (bushHLam n 1 s) (restrict n X)
  /-- Eigenvalue equation with the corresponding expectation. -/
  eigen : bushHLam n 1 s *ᵥ restrict n X = energy n s X • restrict n X

/-- Any positive normalized ground eigenvector yields a band. -/
theorem band_of_vector (h : Regular n s) {v : Site n → ℝ} (hp : ∀ z, 0 < v z)
    (hg : Ground (bushHLam n 1 s) v) (he : bushHLam n 1 s *ᵥ v = mean v (bushHLam n 1 s) • v) :
    Band n s (extend v) := by
  refine ⟨h,fun _ _ => hp _,?_,?_⟩
  · rw [restrict_extend];exact hg
  rw [energy,restrict_extend];exact he

/-- Previous and next layer contributions of the transverse spin, including both endpoints. -/
theorem spin_row (hi : i ≤ n) (f : ℕ → ℝ) :
    2*(spinSx n *ᵥ clip n f) ⟨i,by omega⟩ =
      prevEdge n i*f (i-1)+edge n i*f (i+1) := by
  have hl : ((upper n)ᵀ *ᵥ clip n f) ⟨i,by omega⟩ = 1/2*prevEdge n i*f (i-1) := by
    unfold mulVec dotProduct
    cases i with
    | zero => simp [upper,prevEdge]
    | succ i =>
      rw [sum_eq_single_of_mem (⟨i,by omega⟩ : Fin (n+1)) (mem_univ _)]
      · simp [upper,prev_next,clip]
      · intro j _ hj
        have he : j.val ≠ i := fun e => hj (Fin.ext e)
        simp [upper,he]
  have hr : (upper n *ᵥ clip n f) ⟨i,by omega⟩ = 1/2*edge n i*f (i+1) := by
    rcases hi.eq_or_lt with rfl|hh
    · simp [upper_apply,edge]
    rw [upper_apply,dite_eq_left hh]
    rfl
  rw [spin_split,add_mulVec,Pi.add_apply,hl,hr]
  ring

/-- Two physical row equations before the moving reference vector is removed. -/
theorem Band.row {X : Shape} (h : Band n s X) (hi : i ≤ n) (b : Fin 2) :
    (toll n i s b-energy n s X)*X b i =
      rootHop n s*X b.rev i+drive s*(prevEdge n i*X b (i-1)+edge n i*X b (i+1)) := by
  have he := BushGap.row h.eigen b ⟨i,by omega⟩
  rw [show branch (restrict n X) b = clip n (X b) from rfl,spin_row hi] at he
  simp only [surplus,price,strength,one_mul,restrict,bushCost,decide_eq_true_eq] at he
  unfold toll localBase rootHop N
  linarith only [he]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
