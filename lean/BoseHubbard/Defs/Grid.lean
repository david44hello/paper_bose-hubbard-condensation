-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Hubbard

/-!
# The rounded grid of cells

For a filling `ρ > 0` and a constant `K > 0`, the grid of Section 4.2 has `n = ⌊L √ρ / K⌋` cells
per coordinate, of side `s = L / n`, with consecutive boundaries `⌊i s⌋` (`0 ≤ i ≤ n`) in each
coordinate. A cell is indexed by `c : Fin 3 → Fin n`; it is the set of sites `x` whose coordinates
satisfy `⌊c_k s⌋ ≤ x_k < ⌊(c_k + 1) s⌋`, for the representatives `0 ≤ x_k < L`.
-/

@[expose] public section

namespace BoseHubbard

/-- The number `n = ⌊L √ρ / K⌋` of cells per coordinate. -/
noncomputable def gridCount (L : ℕ) (ρ K : ℝ) : ℕ := ⌊(L : ℝ) * Real.sqrt ρ / K⌋₊

/-- The boundary `⌊i s⌋` with `s = L / n`. -/
noncomputable def gridBoundary (L n i : ℕ) : ℕ := ⌊(i : ℝ) * ((L : ℝ) / n)⌋₊

/-- The cell with index `c`: sites `x` with `⌊c_k s⌋ ≤ x_k < ⌊(c_k + 1) s⌋` in each coordinate. -/
noncomputable def gridCell (L : ℕ) [NeZero L] (n : ℕ) (c : Fin 3 → Fin n) : Finset (Site L) :=
  Finset.univ.filter fun x =>
    ∀ k : Fin 3, gridBoundary L n (c k) ≤ (x k).val ∧ (x k).val < gridBoundary L n ((c k : ℕ) + 1)

end BoseHubbard
