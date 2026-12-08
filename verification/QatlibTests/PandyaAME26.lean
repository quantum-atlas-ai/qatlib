module

import Qatlib.Papers.PandyaAME26.Officers
import Lean.Util.CollectAxioms

/-!
# Strict consumer for the four-party, six-level reconstruction

This module only uses the public statements of the three mathematical layers.
Its contracts spell out all six reduced matrices, the three independent
flattenings, and the four cross-marginal identities.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix
open Qatlib.Papers.PandyaAME26

namespace QatlibTests.PandyaAME26

/-- Check each kind of stored numerator and one vanishing coefficient. -/
theorem pinned_entries :
    numerator ((0, 0), (1, 2)) = (⟨-1, 0⟩ : Zsqrtd 2) ∧
    numerator ((0, 0), (2, 1)) = (⟨1, 0⟩ : Zsqrtd 2) ∧
    numerator ((0, 3), (4, 4)) = (⟨0, 1⟩ : Zsqrtd 2) ∧
    numerator ((0, 0), (0, 0)) = 0 := by
  decide +kernel

/-- The six retained pairs use increasing order on both sides of the cut. -/
theorem six_index_orders (a b c d : Fin 6) :
    assemble .ab (a, b) (c, d) = ((a, b), (c, d)) ∧
    assemble .ac (a, c) (b, d) = ((a, b), (c, d)) ∧
    assemble .ad (a, d) (b, c) = ((a, b), (c, d)) ∧
    assemble .bc (b, c) (a, d) = ((a, b), (c, d)) ∧
    assemble .bd (b, d) (a, c) = ((a, b), (c, d)) ∧
    assemble .cd (c, d) (a, b) = ((a, b), (c, d)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The single four-party amplitude table defines a normalized vector. -/
theorem state_norm_sq :
    (∑ x : (Fin 6 × Fin 6) × (Fin 6 × Fin 6), Complex.normSq (amplitude x)) = 1 :=
  normalized

/-- Contract the pinned ring-valued amplitudes over the discarded coordinates. -/
theorem exact_contraction (p : Retained) (x y : Fin 6 × Fin 6) :
    (∑ z : Fin 6 × Fin 6, numerator (assemble p x z) * numerator (assemble p y z)) =
      if x = y then (2 : Zsqrtd 2) else 0 :=
  exactGram_eq p x y

/-- The partial trace of the pure-state outer product is maximally mixed for each cut. -/
theorem pure_state_partial_trace (p : Retained) (x y : Fin 6 × Fin 6) :
    (∑ z : Fin 6 × Fin 6, amplitude (assemble p x z) * star (amplitude (assemble p y z))) =
      if x = y then (1 : ℂ) / 36 else 0 :=
  partialTrace_apply p x y

/-- List all six reductions of the same amplitude table in integer normalization. -/
theorem six_scaled_reductions :
    (72 : ℂ) • partialTrace .ab = (2 : ℂ) • (1 : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) ∧
    (72 : ℂ) • partialTrace .ac = (2 : ℂ) • (1 : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) ∧
    (72 : ℂ) • partialTrace .ad = (2 : ℂ) • (1 : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) ∧
    (72 : ℂ) • partialTrace .bc = (2 : ℂ) • (1 : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) ∧
    (72 : ℂ) • partialTrace .bd = (2 : ℂ) • (1 : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) ∧
    (72 : ℂ) • partialTrace .cd = (2 : ℂ) • (1 : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :=
  ⟨scaled_partialTrace .ab, scaled_partialTrace .ac, scaled_partialTrace .ad,
    scaled_partialTrace .bc, scaled_partialTrace .bd, scaled_partialTrace .cd⟩

/-- The flattening and officer entries read the same state in their respective basis orders. -/
theorem readout_entries (p : Retained) (a b c d : Fin 6) (x y : Fin 6 × Fin 6) :
    flatten p x y = 6 * amplitude (assemble p x y) ∧
    officer a b (c, d) = 6 * amplitude ((a, b), (c, d)) :=
  ⟨rfl, rfl⟩

/-- The three unordered bipartitions give unitary matrices of size 36. -/
theorem three_unitaries :
    flatten .ab ∈ unitary (Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) ∧
    flatten .ac ∈ unitary (Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) ∧
    flatten .ad ∈ unitary (Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :=
  ⟨flatten_unitary .ab, flatten_unitary .ac, flatten_unitary .ad⟩

/-- The 36 officers are orthonormal and satisfy both cross-marginal conditions on rows and columns. -/
theorem officer_contract (i i' j j' : Fin 6) :
    (∑ z : Fin 6 × Fin 6, star (officer i j z) * officer i' j' z) =
      (if (i, j) = (i', j') then 1 else 0) ∧
    (∑ b : Fin 6, traceD (officer i b) (officer i' b)) =
      (if i = i' then (1 : Matrix (Fin 6) (Fin 6) ℂ) else 0) ∧
    (∑ a : Fin 6, traceD (officer a j) (officer a j')) =
      (if j = j' then (1 : Matrix (Fin 6) (Fin 6) ℂ) else 0) ∧
    (∑ b : Fin 6, traceC (officer i b) (officer i' b)) =
      (if i = i' then (1 : Matrix (Fin 6) (Fin 6) ℂ) else 0) ∧
    (∑ a : Fin 6, traceC (officer a j) (officer a j')) =
      (if j = j' then (1 : Matrix (Fin 6) (Fin 6) ℂ) else 0) :=
  ⟨officer_orthonormal (i, j) (i', j'), officer_rows_traceD i i', officer_cols_traceD j j',
    officer_rows_traceC i i', officer_cols_traceC j j'⟩

end QatlibTests.PandyaAME26

#print axioms Qatlib.Papers.PandyaAME26.realEval_apply
#print axioms Qatlib.Papers.PandyaAME26.exactGram_eq
#print axioms Qatlib.Papers.PandyaAME26.normalized
#print axioms Qatlib.Papers.PandyaAME26.partialTrace_eq
#print axioms Qatlib.Papers.PandyaAME26.scaled_partialTrace
#print axioms Qatlib.Papers.PandyaAME26.flatten_mul_adjoint
#print axioms Qatlib.Papers.PandyaAME26.flatten_adjoint_mul
#print axioms Qatlib.Papers.PandyaAME26.flatten_unitary
#print axioms Qatlib.Papers.PandyaAME26.officer_orthonormal
#print axioms Qatlib.Papers.PandyaAME26.officer_rows_traceD
#print axioms Qatlib.Papers.PandyaAME26.officer_cols_traceD
#print axioms Qatlib.Papers.PandyaAME26.officer_rows_traceC
#print axioms Qatlib.Papers.PandyaAME26.officer_cols_traceC
#print axioms QatlibTests.PandyaAME26.pinned_entries
#print axioms QatlibTests.PandyaAME26.six_index_orders
#print axioms QatlibTests.PandyaAME26.state_norm_sq
#print axioms QatlibTests.PandyaAME26.exact_contraction
#print axioms QatlibTests.PandyaAME26.pure_state_partial_trace
#print axioms QatlibTests.PandyaAME26.six_scaled_reductions
#print axioms QatlibTests.PandyaAME26.readout_entries
#print axioms QatlibTests.PandyaAME26.three_unitaries
#print axioms QatlibTests.PandyaAME26.officer_contract

open Lean Elab Command in
run_cmd liftCoreM do
  -- Use the same axiom allowlist as OQ's project-wide checker.
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let proofRoot := `Qatlib.Papers.PandyaAME26
  let consumerRoot := `QatlibTests.PandyaAME26
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let source := (env.getModuleIdxFor? name).map fun i => env.header.modules[i.toNat]!.module
    let isProof := source.any (proofRoot.isPrefixOf ·)
    unless isProof || consumerRoot.isPrefixOf name do continue
    checked := checked + 1
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "Disallowed axiom {dependency} in {name}"
  if checked == 0 then throwError "No declarations audited"
  logInfo m!"AXIOM_AUDIT_OK declarations={checked}"
