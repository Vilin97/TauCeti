/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors.
-/
module

public import TauCeti.MeasureTheory.Function.Lp.BochnerDual

/-!
# The interior-exponent Bochner dual pairing

The integral pairing of `Lᵖ(μ; X⋆)` with `Lᵖ(μ; X)` is isometric once the
conjugate exponent is finite.  This is the explicit `1 < p` form of
the general `q < ∞` result in `TauCeti.MeasureTheory.Function.Lp.BochnerDual`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {𝕜 S X : Type*} [RCLike 𝕜] [MeasurableSpace S] {μ : Measure S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [p.HolderConjugate q]

/-- **Interior-exponent isometry.** For `1 < p`, the Bochner integral pairing
`L^q(μ; X⋆) → (L^p(μ; X))⋆` is an isometry on an arbitrary measure space. -/
@[simp]
theorem norm_bochnerDualMap_of_one_lt (hp : 1 < p)
    (g : Lp (StrongDual 𝕜 X) q μ) :
    ‖bochnerDualMap (X := X) 𝕜 μ p q g‖ = ‖g‖ := by
  exact norm_bochnerDualMap_of_ne_top
    ((ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 (ne_of_gt hp)) g

end TauCeti
