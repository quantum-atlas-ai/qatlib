/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Program
public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Readout

@[expose] public section

/-!
# Arbitrary Boolean clauses and the original QAOA objective

Equations (1)–(8) of arXiv:1411.4028v1. Keep the original cost
normalization and count each clause once, including repetitions.
The finite indexing types name qubits and clauses separately.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

/-- Each clause reads only its chosen wires. The predicate itself may
depend on any number of them, and different clauses may share wires. -/
structure Clauses (V I : Type) where
  /-- Register support of a clause. -/
  wires : I → Finset V
  /-- The Boolean satisfaction predicate. -/
  sat : I → (V → Bool) → Bool
  /-- Agreement on all input wires suffices for agreement on the predicate. -/
  local_read : ∀ i x y, (∀ v ∈ wires i, x v = y v) → sat i x = sat i y

namespace Clauses

variable (C : Clauses V I)

/-- Equation (1), the zero-one contribution of a single clause. -/
def score (i : I) (x : V → Bool) : ℝ := if C.sat i x then 1 else 0

/-- The objective counts satisfied clauses. -/
def cost (x : V → Bool) : ℝ := ∑ i, C.score i x

omit [DecidableEq V] [Fintype V] [Fintype I] in
/-- The spectrum of each clause is contained in the unit interval. -/
theorem score_range (i : I) (x : V → Bool) : C.score i x ∈ Set.Icc (0:ℝ) 1 := by
  unfold score
  split <;> simp

omit [DecidableEq V] [Fintype V] in
/-- Every measurement outcome has a score between zero and the number
of clauses, regardless of the number of bits. -/
theorem cost_range (x : V → Bool) : C.cost x ∈ Set.Icc (0:ℝ) (Fintype.card I) := by
  refine ⟨Finset.sum_nonneg (fun i _ => (C.score_range i x).1),?_⟩
  simpa [cost] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (C.score_range i x).2)

omit [DecidableEq V] in
/-- The diagonal cost Hamiltonian is the sum of the individual terms. -/
theorem driver_sum :
    driver C.cost = ∑ i, driver (C.score i) := by
  ext x y
  rw [Matrix.sum_apply]
  by_cases he : x = y <;> simp [driver,he,cost]

omit [Fintype I] in
/-- Each clause Hamiltonian acts only on the specified wires, even for
nonuniform predicates and repeated clauses. -/
theorem driver_local (i : I) : ActsOn (C.wires i) (driver (C.score i)) := by
  intro v hv
  refine ⟨?_,diagonal_comm _ _⟩
  have hs (x : V → Bool) : C.score i (toggle v x) = C.score i x := by
    have ht := C.local_read i (toggle v x) x (fun w hw =>
      Function.update_of_ne (show w ≠ v from fun e => hv (e ▸ hw)) _ _)
    simp only [score,ht]
  change bitX v * driver (C.score i) = driver (C.score i) * bitX v
  ext x y
  rw [driver,Matrix.mul_diagonal,Matrix.diagonal_mul,bitX,Matrix.of_apply]
  split
  · next he => subst y; simp [hs]
  · simp

/-- Equation (7) in the computational basis, in chronological order. -/
def mean (β γ : Fin p → ℝ) : ℝ :=
  ∑ x, probability β γ C.cost x * C.cost x

/-- The Born average is the full quantum expectation in Eq. (7). -/
theorem mean_eq (β γ : Fin p → ℝ) :
    (C.mean β γ : ℂ) =
      star (plus V) ⬝ᵥ (((circuit p β γ C.cost)ᴴ * driver C.cost *
        circuit p β γ C.cost) *ᵥ plus V) := by
  unfold driver
  rw [← heisenberg,expectation_born]
  simp only [mean,Complex.ofReal_sum,Complex.ofReal_mul]

/-- The quantum objective obeys the same bounds as the sample score. -/
theorem mean_range (β γ : Fin p → ℝ) :
    C.mean β γ ∈ Set.Icc (0:ℝ) (Fintype.card I) := by
  refine ⟨Finset.sum_nonneg (fun x _ =>
    mul_nonneg (probability_nonneg _ _ _ _) (C.cost_range x).1),?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (C.cost_range x).2 (probability_nonneg β γ C.cost x)
  rwa [← Finset.sum_mul,probability_total,one_mul] at h

end Clauses

end Qatlib.Papers.QAOAOrig14.MainResults
