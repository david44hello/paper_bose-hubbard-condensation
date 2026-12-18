-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Hubbard
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Full and hard-core occupation spaces

The configurations at finite repulsion all have the same underlying multisets.
The hard-core configurations are exactly those with zero on-site pair count.
-/

namespace BoseHubbard

open Matrix
open scoped ENNReal

/-- Include hard-core configurations in the unrestricted occupation basis. -/
@[expose] public def hardInc (L N : ℕ) : Config ⊤ L N ↪ Config 0 L N where
  toFun i := ⟨i.1, fun h => (ENNReal.zero_ne_top h).elim⟩
  inj' _ _ h := Subtype.ext (congrArg (fun j : Config 0 L N => j.1) h)

/-- The number of unordered pairs of particles occupying the same site. -/
@[expose] public noncomputable def collision (L N : ℕ) [NeZero L] (i : Config 0 L N) : ℝ :=
  (∑ x : Site L, (occ i x : ℝ) * (occ i x - 1 : ℝ)) / 2

namespace HardCoreModel

private theorem pair_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * (n - 1 : ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.cast_succ, add_sub_cancel_right]
    exact mul_nonneg (by positivity) (Nat.cast_nonneg _)

private theorem pair_zero (n : ℕ) : (n : ℝ) * (n - 1 : ℝ) = 0 ↔ n ≤ 1 := by
  rw [mul_eq_zero, sub_eq_zero, Nat.cast_eq_zero, Nat.cast_eq_one,
    Nat.le_one_iff_eq_zero_or_eq_one]

end HardCoreModel

open HardCoreModel

public theorem collision_nonneg (L N : ℕ) [NeZero L] (i : Config 0 L N) :
    0 ≤ collision L N i :=
  div_nonneg (Finset.sum_nonneg fun x _ => pair_nonneg (occ i x)) (by positivity)

public theorem collision_zero (L N : ℕ) [NeZero L] (i : Config 0 L N) :
    collision L N i = 0 ↔ i ∈ Set.range (hardInc L N) := by
  have hzero : collision L N i = 0 ↔ (i.1 : Multiset (Site L)).Nodup := by
    rw [collision, div_eq_zero_iff, or_iff_left (two_ne_zero : (2 : ℝ) ≠ 0),
      Finset.sum_eq_zero_iff_of_nonneg (fun x _ => pair_nonneg (occ i x)),
      Multiset.nodup_iff_count_le_one]
    simp only [Finset.mem_univ, forall_true_left, pair_zero, occ]
  rw [hzero]
  constructor
  · exact fun h => ⟨⟨i.1, fun _ => h⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact j.2 rfl

namespace HardCoreModel

/-- Hopping entries depend only on the underlying multisets. -/
private theorem hop_submatrix {U V : ℝ≥0∞} {L N : ℕ} [NeZero L]
    (f : Config U L N → Config V L N) (hf : ∀ i, (f i).1 = i.1) (x y : Site L) :
    (hop V L N x y).submatrix f f = hop U L N x y := by
  ext i j : 1
  simp only [submatrix_apply, hop, occ, Subtype.ext_iff, hf]

end HardCoreModel

public theorem hard_hop (L N : ℕ) [NeZero L] (x y : Site L) :
    (hop 0 L N x y).submatrix (hardInc L N) (hardInc L N) = hop ⊤ L N x y :=
  hop_submatrix (hardInc L N) (fun _ => rfl) x y

public theorem hard_ham (L N : ℕ) [NeZero L] :
    (hamiltonian 0 L N).submatrix (hardInc L N) (hardInc L N) = hamiltonian ⊤ L N := by
  simp only [hamiltonian, ENNReal.toReal_zero, ENNReal.toReal_top, zero_div,
    Complex.ofReal_zero, zero_smul, add_zero]
  ext i j : 1
  simp only [submatrix_apply, Matrix.sum_apply, Matrix.sub_apply, ← hard_hop L N]

namespace HardCoreModel

/-- On the full occupation space the interaction is diagonal in the pair count. -/
private theorem interaction (L N : ℕ) [NeZero L] (u : ℝ) :
    ((u / 2 : ℝ) : ℂ) • (∑ x : Site L, hop 0 L N x x * (hop 0 L N x x - 1)) =
      (u : ℂ) • diagonal (fun i => (collision L N i : ℂ)) := by
  have hdiag (x : Site L) : hop 0 L N x x = diagonal (fun i => (occ i x : ℂ)) := by
    ext i j : 1
    by_cases hij : i = j <;> simp [hop, hij]
  ext i j : 1
  by_cases hij : i = j
  · subst j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, hdiag, diagonal_mul,
      Matrix.sub_apply, diagonal_apply_eq, Matrix.one_apply_eq, collision, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_one, div_mul_eq_mul_div, mul_div_assoc]
  · simp [Matrix.sum_apply, hdiag, diagonal_mul, hij]

/-- Relabelling the basis preserves both traces in the Gibbs expectation. -/
private theorem gibbs_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (H A : Matrix ι ι ℂ) (T : ℝ) :
    gibbsExpect H A T =
      gibbsExpect (reindexAlgEquiv ℂ ℂ e H) (reindexAlgEquiv ℂ ℂ e A) T := by
  let φ := reindexAlgEquiv ℂ ℂ e
  have htrace (B : Matrix ι ι ℂ) : trace (φ B) = trace B :=
    e.symm.sum_comp (fun i => B i i)
  have hexp (B : Matrix ι ι ℂ) : φ (NormedSpace.exp B) = NormedSpace.exp (φ B) :=
    open scoped Matrix.Norms.Operator in
      NormedSpace.map_exp φ (continuous_id.matrix_reindex e e) B
  unfold gibbsExpect
  rw [← htrace (_ * _), ← htrace (NormedSpace.exp _), map_mul, hexp, map_smul]

end HardCoreModel

public theorem soft_expect (L N : ℕ) [NeZero L] (x y : Site L) (T u : ℝ) (hu : 0 ≤ u) :
    oneBody (ENNReal.ofReal u) L N T x y =
    gibbsExpect (hamiltonian 0 L N + (u : ℂ) • diagonal (fun i => (collision L N i : ℂ)))
      (hop 0 L N y x) T := by
  let e : Config (ENNReal.ofReal u) L N ≃ Config 0 L N :=
    Equiv.subtypeEquivRight fun _ => by simp
  have hhop (a b : Site L) :
      reindexAlgEquiv ℂ ℂ e (hop (ENNReal.ofReal u) L N a b) = hop 0 L N a b :=
    hop_submatrix e.symm (fun _ => rfl) a b
  rw [oneBody, gibbs_reindex e, hhop]
  simp only [hamiltonian, map_add, map_sum, map_sub, hhop, map_smul, map_mul, map_one,
    ENNReal.toReal_ofReal hu, ENNReal.toReal_zero, zero_div, Complex.ofReal_zero, zero_smul,
    add_zero, interaction]

public theorem hard_config_nonempty (L N : ℕ) [NeZero L] (hN : N < L ^ 3) :
    Nonempty (Config ⊤ L N) := by
  have hcard : (Finset.univ : Finset (Site L)).card = L ^ 3 := by
    rw [Finset.card_univ, Fintype.card_pi_const, ZMod.card]
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (hN.le.trans_eq hcard.symm)
  exact ⟨⟨Sym.mk s.val hs, fun _ => s.nodup⟩⟩

end BoseHubbard
