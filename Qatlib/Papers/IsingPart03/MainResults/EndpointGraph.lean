/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.IsingPart03.MainResults.SpinGlass

@[expose] public section

/-!
# Ising partition functions on finite graphs with loops

The incidence matrix records the number of endpoint occurrences modulo two. A loop contributes
twice to the degree at its vertex and contributes a spin-independent factor to the Boltzmann
weight. This convention extends the double Fourier sum and Theorem 2 of [Lidar2004] to finite
endpoint graphs with loops and parallel edges.
-/

open scoped BigOperators
open Qatlib.Papers.IsingPart03.MainResults

namespace Qatlib.Papers.IsingPart03.MainResults

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Binary incidence counts endpoint occurrences with multiplicity. -/
def endpointIncidence (ends : E → V × V) : Matrix V E (ZMod 2) :=
  fun v e => (if v = (ends e).1 then 1 else 0) + (if v = (ends e).2 then 1 else 0)

omit [Fintype V] [Fintype E] in
/-- A loop has a zero column under incidence with endpoint multiplicity. -/
theorem endpoint_incidence_loop (ends : E → V × V) (e : E)
    (h : (ends e).1 = (ends e).2) (v : V) :
    endpointIncidence ends v e = 0 := by
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases hv : v = (ends e).1 <;> simp [endpointIncidence, ← h, hv, htwo]

omit [Fintype V] [Fintype E] in
/-- On loop-free graphs, incidence with endpoint multiplicity agrees with the source encoding. -/
theorem endpoint_incidence_loop_free (ends : E → V × V)
    (h : ∀ e, (ends e).1 ≠ (ends e).2) :
    endpointIncidence ends = incidence ends := by
  ext v e
  change (if v = (ends e).1 then 1 else 0) + (if v = (ends e).2 then 1 else 0) =
    (if (ends e).1 = v ∨ (ends e).2 = v then 1 else 0)
  by_cases h₁ : v = (ends e).1
  · have h₂ : v ≠ (ends e).2 := fun he => h e (h₁.symm.trans he)
    rw [ite_eq_left h₁, ite_eq_right h₂, ite_eq_left (Or.inl h₁.symm), add_zero]
  · by_cases h₂ : v = (ends e).2
    · rw [ite_eq_right h₁, ite_eq_left h₂, ite_eq_left (Or.inr h₂.symm), zero_add]
    · have hn : ¬ ((ends e).1 = v ∨ (ends e).2 = v) :=
        not_or.mpr ⟨Ne.symm h₁, Ne.symm h₂⟩
      rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right hn, zero_add]

/-- The vertex pairing obtained from the endpoint-counting incidence matrix. -/
def endpointPairing (ends : E → V × V) (b : E → ZMod 2) (s : V → ZMod 2) : ZMod 2 :=
  ∑ v, (endpointIncidence ends).mulVec b v * s v

/-- The transpose incidence applied to spin bits gives the two-endpoint spin sum for each
edge, including when the endpoints coincide. -/
theorem endpoint_spin_pairing (ends : E → V × V) (b : E → ZMod 2) (s : V → ZMod 2) :
    edgeSpinDot ends b s = endpointPairing ends b s := by
  classical
  have h (e : E) : (∑ v, endpointIncidence ends v e * s v) =
      s (ends e).1 + s (ends e).2 := by
    simp only [endpointIncidence, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc
    _ = ∑ e, b e * (∑ v, endpointIncidence ends v e * s v) :=
      Finset.sum_congr rfl (fun e _ => by rw [h])
    _ = ∑ v, ∑ e, b e * (endpointIncidence ends v e * s v) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      simp only [endpointPairing, Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring

/-- The partition function is the double Fourier sum with endpoint multiplicity, as in
[Lidar2004], Proposition 1. -/
theorem endpoint_double_fourier [DecidableEq E] (ends : E → V × V) (w : E → ZMod 2) (Θ lam : ℂ) :
    partition ends w Θ lam =
      Θ * ∑ s : V → ZMod 2, ∑ b : E → ZMod 2,
        lam ^ suppCard b * sgn (endpointPairing ends b s + bDotW b w) := by
  classical
  simp only [partition, boltzmann_expand, endpoint_spin_pairing, Finset.mul_sum]

/-- A binary spin character sums to zero off the zero frequency and to the number of spin
assignments at the zero frequency. -/
private theorem spin_character_sum (a : V → ZMod 2) :
    (∑ s : V → ZMod 2, sgn (∑ v, a v * s v)) =
      if a = 0 then (2 : ℂ) ^ Fintype.card V else 0 := by
  classical
  simp only [sgn_sum]
  have hp : (∑ s : V → ZMod 2, ∏ v, sgn (a v * s v)) =
      ∏ v, ∑ x : ZMod 2, sgn (a v * x) := by
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ]
  rw [hp]
  simp only [sum_zmod2, mul_zero, mul_one, sgn_zero]
  split_ifs with ha
  · subst a
    simp
    norm_num
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp ha
    have hv' : a v = 1 := (eq_zero_or_one (a v)).resolve_left hv
    rw [Finset.prod_eq_zero (Finset.mem_univ v)]
    simp [hv']

/-- After the spin sum, the remaining terms are the weight enumerator of subgraphs with
even degree at every vertex. Each loop can be selected independently of the degree test. -/
theorem endpoint_qwgt_partition [DecidableEq E]
    (ends : E → V × V) (w : E → ZMod 2) (Θ lam : ℂ) :
    partition ends w Θ lam =
      (2 : ℂ) ^ Fintype.card V * Θ * qwgt (endpointIncidence ends) (dg w) lam 1 := by
  classical
  rw [endpoint_double_fourier, Finset.sum_comm]
  unfold qwgt
  have hsign (b : E → ZMod 2) : (∑ e, b e * ((dg w).mulVec b) e) = bDotW b w := by
    apply Finset.sum_congr rfl
    intro e _
    rw [dg, Matrix.mulVec_diagonal]
    calc
      _ = (b e * b e) * w e := by ring
      _ = _ := by rw [Qatlib.Papers.IsingPart03.MainResults.mul_self]
  have hterm (b : E → ZMod 2) :
      (∑ s : V → ZMod 2, lam ^ suppCard b * sgn (endpointPairing ends b s + bDotW b w)) =
        (2 : ℂ) ^ Fintype.card V *
          (if (endpointIncidence ends).mulVec b = 0 then
            sgn (∑ e, b e * ((dg w).mulVec b) e) * lam ^ suppCard b *
              1 ^ (Fintype.card E - suppCard b) else 0) := by
    rw [Finset.sum_congr rfl (fun s _ => show _ =
      (sgn (bDotW b w) * lam ^ suppCard b) * sgn (endpointPairing ends b s) by
        rw [sgn_add]; ring), ← Finset.mul_sum]
    simp only [endpointPairing]
    rw [spin_character_sum, hsign, one_pow, mul_one]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun b _ => hterm b), ← Finset.mul_sum]
  ring

/-- The normalized partition function equals the quadratic weight enumerator on the entire
finite endpoint domain of [Lidar2004], Theorem 2, under the stated normalization. -/
theorem endpoint_normalized_qwgt [DecidableEq E]
    (ends : E → V × V) (w : E → ZMod 2) (Θ lam μ : ℂ)
    (hΘ : Θ * μ ^ Fintype.card E = 1) :
    μ ^ Fintype.card E / (2 : ℂ) ^ Fintype.card V * partition ends w Θ lam =
      qwgt (endpointIncidence ends) (dg w) lam 1 := by
  rw [endpoint_qwgt_partition, div_mul_eq_mul_div]
  have h₂ : (2 : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    _ = (Θ * μ ^ Fintype.card E) * qwgt (endpointIncidence ends) (dg w) lam 1 :=
      (div_eq_iff h₂).mpr (by ring)
    _ = _ := by rw [hΘ, one_mul]

end Qatlib.Papers.IsingPart03.MainResults
