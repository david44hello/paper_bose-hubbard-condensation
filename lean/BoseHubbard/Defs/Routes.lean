-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.ZMod.Basic

/-!
# Routes in the plane and on the square discrete torus

A route is a finite list of vertices. Its steps are the pairs of consecutive entries. The
planar remark concerns a probability law `μ` on routes from `a` to `b`, two independent routes
`γ, γ'` with law `μ`, and the number `J = |γ ∩ γ'|` of common vertices.

* `supDist` is the sup-distance on `ℤ × ℤ`; nearest-neighbour steps and diagonal steps both have
  sup-distance one.
* `torusSupDist` is the sup-distance on the square discrete torus `(ℤ/mℤ)²`, built from the cyclic
  distance `min(z, m - z)` in each coordinate.
* `IsRouteFor d a b γ` says that `γ` starts at `a`, ends at `b`, and every step has `d`-distance at
  most one. Routes with nearest-neighbour steps, or with steps of sup-norm one, are such routes.
* `encounters γ γ'` is the number of common vertices of two routes.
* `encounterMoment μ κ` is the expectation of `exp (κ J)` for two independent routes with law `μ`,
  as an extended nonnegative real number.
* `harmonicR R` is `H_R = ∑_{r=1}^{R} 1/r`.
-/

@[expose] public section

namespace BoseHubbard

open scoped ENNReal

/-- The sup-distance `‖u - v‖_∞` on `ℤ × ℤ`. -/
def supDist (u v : ℤ × ℤ) : ℕ := max (u.1 - v.1).natAbs (u.2 - v.2).natAbs

/-- The cyclic distance from a residue `z` mod `m` to `0`, namely `min(z, m - z)` for the
representative `0 ≤ z < m` (used for `m ≥ 1`). -/
def cycAbs {m : ℕ} (z : ZMod m) : ℕ := min z.val (m - z.val)

/-- The sup-distance on the square discrete torus `(ℤ/mℤ)²` (used for `m ≥ 1`). -/
def torusSupDist {m : ℕ} (u v : ZMod m × ZMod m) : ℕ :=
  max (cycAbs (u.1 - v.1)) (cycAbs (u.2 - v.2))

/-- `γ` is a route from `a` to `b` whose steps have `d`-distance at most one. -/
def IsRouteFor {V : Type*} (d : V → V → ℕ) (a b : V) (γ : List V) : Prop :=
  γ.head? = some a ∧ γ.getLast? = some b ∧
    ∀ (i : ℕ) (hi : i + 1 < γ.length), d γ[i] γ[i + 1] ≤ 1

/-- The number `J = |γ ∩ γ'|` of common vertices of two routes. -/
def encounters {V : Type*} [DecidableEq V] (γ γ' : List V) : ℕ :=
  (γ.toFinset ∩ γ'.toFinset).card

/-- `𝔼 exp (κ J)` for two independent routes `γ, γ'` with law `μ`. -/
noncomputable def encounterMoment {V : Type*} [DecidableEq V] (μ : PMF (List V)) (κ : ℝ) : ℝ≥0∞ :=
  ∑' γ : List V, ∑' γ' : List V, μ γ * μ γ' * ENNReal.ofReal (Real.exp (κ * encounters γ γ'))

/-- The harmonic number `H_R = ∑_{r=1}^{R} 1/r`. -/
noncomputable def harmonicR (R : ℕ) : ℝ := ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / r

end BoseHubbard
