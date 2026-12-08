module

public import Qatlib.Papers.WernerCurve26.Endpoints
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

public section

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.WernerCurve26

example {α F T Q : ℝ} (hα : 0 ≤ α) (hhalf : α ≤ 1 / 2)
    (h₁ : T ≤ 3 * F) (h₂ : T ≤ 2 * F + (1 / 2) * Q) :
    (1 - 2 * α) * (1 - α) * F ≤ F - α * T + α ^ 2 * Q :=
  two_body_lower_bound_of_endpoints hα hhalf h₁ h₂

example {α F S₁ S₂ Q : ℝ} (hα : 0 ≤ α) (hhalf : α ≤ 1 / 2)
    (h₁ : S₁ ≤ 4 * F) (h₂ : 4 * S₁ ≤ 11 * F + S₂)
    (h₃ : 4 * S₁ ≤ 8 * F + 2 * S₂ - Q) :
    (1 - 2 * α) * (1 - α) ^ 2 * F ≤ F - α * S₁ + α ^ 2 * S₂ - α ^ 3 * Q :=
  three_body_lower_bound_of_endpoints hα hhalf h₁ h₂ h₃

example (α F S₁ S₂ Q : ℝ) :
    F - α * S₁ + α ^ 2 * S₂ - α ^ 3 * Q
      = (1 - 2 * α) * (1 - α) ^ 2 * F
        + (4 * α * (1 + α) / 3) * (F - S₁ / 2 + S₂ / 4 - Q / 8)
        + α * (1 - 2 * α) * (2 / 3 - α) * (F - Q / 2)
        + 2 * α * (1 - 2 * α) * (F - (S₁ + S₂) / 6 + Q / 4) :=
  three_body_continuation_identity α F S₁ S₂ Q

run_cmd do
  for target in #[``two_body_lower_bound_of_endpoints, ``three_body_lower_bound_of_endpoints,
      ``three_body_continuation_identity] do
    for axiomName in ← Lean.collectAxioms target do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on {axiomName}"
