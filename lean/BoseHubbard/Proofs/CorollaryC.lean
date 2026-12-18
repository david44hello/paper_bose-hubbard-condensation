-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Spin
public import BoseHubbard.Defs.Claims
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Corollary C, deduced from Theorem A

Suppose the sector of the spin-½ XY model with `N` up spins is identified with the hard-core
`N`-particle basis of the Bose–Hubbard model, so that `S_x^+ S_y^-` becomes `a_x^† a_y` and the
XY block becomes `H^∞_{N,L} - 6N`. Then Theorem A, applied with `U₀ = 1`, `U = ∞` and density
`ρ = N/L³`, gives `L^{-6} ∑_{x,y} ⟨S_x^+ S_y^-⟩ ≥ c_* N/L³`, both in the Gibbs state at
every temperature `0 < T ≤ T_*(N/L³)` and in every ground vector of the sector.

The two general facts used are:
* Gibbs expectations and ground vectors do not change when a real multiple of the identity is
  added to the Hamiltonian;
* Gibbs expectations, ground vectors and vector-state expectations are carried along a
  relabelling of the basis (the matrix exponential and the trace commute with relabelling).
-/

@[expose] public section

namespace BoseHubbard

open Matrix
open scoped ENNReal

section Relabel

variable {m n : Type*}

/-- Relabelling the basis along `e`, as a continuous `ℚ`-linear equivalence of matrix spaces. -/
noncomputable def h2_relabel (e : m ≃ n) : Matrix n n ℂ ≃L[ℚ] Matrix m m ℂ where
  toLinearEquiv := Matrix.reindexLinearEquiv ℚ ℂ e.symm e.symm
  continuous_toFun := by
    change Continuous fun A : Matrix n n ℂ => A.submatrix e e
    exact continuous_id.matrix_submatrix _ _
  continuous_invFun := by
    change Continuous fun A : Matrix m m ℂ => A.submatrix e.symm e.symm
    exact continuous_id.matrix_submatrix _ _

theorem h2_relabel_apply (e : m ≃ n) (A : Matrix n n ℂ) : h2_relabel e A = A.submatrix e e :=
  rfl

theorem h2_submatrix_pow [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (A : Matrix n n ℂ) (k : ℕ) :
    (A.submatrix e e) ^ k = (A ^ k).submatrix e e := by
  induction k with
  | zero => simp [submatrix_one_equiv]
  | succ k ih => rw [pow_succ, pow_succ, ih, submatrix_mul_equiv]

/-- The matrix exponential commutes with relabelling the basis. -/
theorem h2_exp_submatrix [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n)
    (A : Matrix n n ℂ) :
    NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e := by
  simp only [NormedSpace.exp_eq_tsum_rat]
  have h : h2_relabel e (∑' k : ℕ, ((Nat.factorial k : ℚ)⁻¹) • A ^ k) =
      ∑' k : ℕ, h2_relabel e (((Nat.factorial k : ℚ)⁻¹) • A ^ k) :=
    ContinuousLinearEquiv.map_tsum _
  rw [h2_relabel_apply] at h
  rw [h]
  refine tsum_congr fun k => ?_
  rw [h2_relabel_apply, h2_submatrix_pow]
  rfl

/-- The trace is unchanged by relabelling the basis. -/
theorem h2_trace_submatrix [Fintype m] [Fintype n] (e : m ≃ n) (A : Matrix n n ℂ) :
    trace (A.submatrix e e) = trace A := by
  simp only [trace, diag, submatrix_apply]
  exact e.sum_comp fun j => A j j

/-- Gibbs expectations are carried along a relabelling of the basis. -/
theorem h2_gibbsExpect_submatrix [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (H A : Matrix n n ℂ) (T : ℝ) :
    gibbsExpect (H.submatrix e e) (A.submatrix e e) T = gibbsExpect H A T := by
  unfold gibbsExpect
  have hs : ((-T⁻¹ : ℝ) : ℂ) • H.submatrix e e = (((-T⁻¹ : ℝ) : ℂ) • H).submatrix e e :=
    rfl
  rw [hs, h2_exp_submatrix, submatrix_mul_equiv, h2_trace_submatrix, h2_trace_submatrix]

/-- The quadratic form of `M` at `χ ∘ e.symm` is that of the relabelled matrix at `χ`. -/
theorem h2_quad_relabel [Fintype m] [Fintype n] (e : m ≃ n) (M : Matrix n n ℂ)
    (χ : m → ℂ) :
    star (χ ∘ e.symm) ⬝ᵥ (M *ᵥ (χ ∘ e.symm)) =
      star χ ⬝ᵥ (M.submatrix e e *ᵥ χ) := by
  rw [submatrix_mulVec_equiv, ← comp_equiv_symm_dotProduct]
  rfl

/-- The squared norm is unchanged by relabelling. -/
theorem h2_norm_relabel [Fintype m] [Fintype n] (e : m ≃ n) (χ : m → ℂ) :
    star (χ ∘ e.symm) ⬝ᵥ (χ ∘ e.symm) = star χ ⬝ᵥ χ := by
  have h := comp_equiv_symm_dotProduct (star χ) (χ ∘ e.symm) e
  have hc : (χ ∘ e.symm) ∘ e = χ := by
    funext i
    simp
  rw [hc] at h
  exact h

/-- Vector-state expectations are carried along a relabelling of the basis. -/
theorem h2_groundExpect_relabel [Fintype m] [Fintype n] (e : m ≃ n) (B : Matrix n n ℂ)
    (ψ : m → ℂ) :
    groundExpect (B.submatrix e e) ψ = groundExpect B (ψ ∘ e.symm) := by
  unfold groundExpect
  rw [h2_quad_relabel, h2_norm_relabel]

/-- Ground vectors are carried along a relabelling of the basis. -/
theorem h2_isGroundVector_relabel [Fintype m] [Fintype n] (e : m ≃ n) (M : Matrix n n ℂ)
    (ψ : m → ℂ)
    (h : IsGroundVector (M.submatrix e e) ψ) : IsGroundVector M (ψ ∘ e.symm) := by
  refine ⟨?_, fun φ => ?_⟩
  · intro h0
    apply h.1
    funext i
    simpa using congrFun h0 (e i)
  · have hφ : (φ ∘ e) ∘ e.symm = φ := by
      funext j
      simp
    have h2 := h.2 (φ ∘ e)
    rw [← h2_quad_relabel e M (φ ∘ e), ← h2_norm_relabel e (φ ∘ e), hφ] at h2
    rw [h2_quad_relabel, h2_norm_relabel]
    exact h2

end Relabel

section Shift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem h2_exp_add_smul_one (X : Matrix ι ι ℂ) (z : ℂ) :
    NormedSpace.exp (X + z • (1 : Matrix ι ι ℂ)) = NormedSpace.exp z • NormedSpace.exp X := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right X).smul_right z), smul_one_eq_diagonal,
    Matrix.exp_diagonal]
  have hc : NormedSpace.exp (fun _ : ι => z) = fun _ => NormedSpace.exp z :=
    funext fun i => Pi.coe_exp _ i
  rw [hc, ← smul_one_eq_diagonal, mul_smul_comm, mul_one]

/-- Gibbs expectations do not change when a multiple of the identity is added to `H`. -/
theorem h2_gibbsExpect_add_smul_one (H A : Matrix ι ι ℂ) (c : ℂ) (T : ℝ) :
    gibbsExpect (H + c • (1 : Matrix ι ι ℂ)) A T = gibbsExpect H A T := by
  unfold gibbsExpect
  rw [smul_add, smul_smul, h2_exp_add_smul_one, smul_mul_assoc, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul]
  exact mul_div_mul_left _ _ (NormedSpace.isUnit_exp _).ne_zero

theorem h2_quad_add_smul_one (H : Matrix ι ι ℂ) (c : ℝ) (φ : ι → ℂ) :
    (star φ ⬝ᵥ ((H + (c : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ φ)).re =
      (star φ ⬝ᵥ (H *ᵥ φ)).re + c * (star φ ⬝ᵥ φ).re := by
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]

/-- Ground vectors do not change when a real multiple of the identity is added to `H`. -/
theorem h2_isGroundVector_add_smul_one (H : Matrix ι ι ℂ) (c : ℝ) (ψ : ι → ℂ)
    (h : IsGroundVector H ψ) : IsGroundVector (H + (c : ℂ) • (1 : Matrix ι ι ℂ)) ψ := by
  refine ⟨h.1, fun φ => ?_⟩
  rw [h2_quad_add_smul_one, h2_quad_add_smul_one]
  have h2 := h.2 φ
  nlinarith [h2]

end Shift

/-- `c ≤ S / (L³ N)` gives `c · N/L³ ≤ S / L⁶`. -/
theorem h2_scale_bound (cstar S : ℝ) (L N : ℕ) (hL : 0 < L) (hN : 0 < N)
    (h : cstar ≤ S / ((L : ℝ) ^ 3 * N)) :
    cstar * ((N : ℝ) / (L : ℝ) ^ 3) ≤ S / (L : ℝ) ^ 6 := by
  have hL' : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have key : S / (L : ℝ) ^ 6 = S / ((L : ℝ) ^ 3 * N) * ((N : ℝ) / (L : ℝ) ^ 3) := by
    field_simp
  rw [key]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- **Corollary C (XY model at fixed magnetization), deduced from Theorem A**, given the
identification of the XY sector with the hard-core Bose–Hubbard basis. -/
theorem corollary_C_of_theorem_A_proof
    (hId : ∀ (L N : ℕ) [NeZero L], 3 ≤ L → ∃ e : Sector L N ≃ Config ⊤ L N,
      (∀ (σ : Sector L N) (x : Site L), occ (e σ) x = if σ.1 x then 1 else 0) ∧
      (∀ (x y : Site L) (σ' σ : Sector L N),
        compress N (sPlus x * sMinus y) σ' σ = hop ⊤ L N x y (e σ') (e σ)) ∧
      (∀ (x : Site L) (σ' σ : Sector L N),
        compress N (sZ x) σ' σ + (if σ' = σ then (1 / 2 : ℂ) else 0) = hop ⊤ L N x x (e σ') (e σ)) ∧
      (∀ σ' σ : Sector L N,
        compress N (xyHamiltonian L) σ' σ + (if σ' = σ then (6 * N : ℂ) else 0) =
          hamiltonian ⊤ L N (e σ') (e σ)))
    (hA : TheoremAClaim) :
    ∃ ρstar : ℝ, 0 < ρstar ∧ ∃ cstar : ℝ, 0 < cstar ∧ ∃ L₀ : ℝ → ℕ,
      ∀ (L : ℕ) [NeZero L] (N : ℕ), 0 < (N : ℝ) / (L : ℝ) ^ 3 → (N : ℝ) / (L : ℝ) ^ 3 < ρstar →
        L₀ ((N : ℝ) / (L : ℝ) ^ 3) ≤ L →
        (∀ T : ℝ, 0 < T → T ≤ tempCeiling ((N : ℝ) / (L : ℝ) ^ 3) →
          cstar * ((N : ℝ) / (L : ℝ) ^ 3) ≤ xyCorrelation L N T) ∧
        (∀ ψ : Sector L N → ℂ, IsGroundVector (compress N (xyHamiltonian L)) ψ →
          cstar * ((N : ℝ) / (L : ℝ) ^ 3) ≤ xyGroundCorrelation L N ψ) := by
  obtain ⟨ρs, hρs, cs, hcs, hL0⟩ := hA 1 one_pos
  choose! L0f hL0f using hL0
  refine ⟨ρs, hρs, cs, hcs, fun ρ => max 3 (L0f ρ), ?_⟩
  intro L hLinst N hpos hlt hLge
  have hL3 : 3 ≤ L := le_trans (le_max_left _ _) hLge
  have hLA : L0f ((N : ℝ) / (L : ℝ) ^ 3) ≤ L := le_trans (le_max_right _ _) hLge
  obtain ⟨hT, hG⟩ := hL0f ((N : ℝ) / (L : ℝ) ^ 3) hpos hlt ⊤ le_top L hLA N
    (by linarith) (by linarith)
  obtain ⟨e, -, hhop, -, hham⟩ := hId L N hL3
  have hLpos : 0 < L := by omega
  have hNpos : 0 < N := by
    refine Nat.pos_of_ne_zero fun hN0 => ?_
    subst hN0
    simp at hpos
  have hcomp : ∀ x y : Site L,
      compress N (sPlus x * sMinus y) = (hop ⊤ L N x y).submatrix e e := by
    intro x y
    ext σ' σ
    exact hhop x y σ' σ
  have hH : (hamiltonian ⊤ L N).submatrix e e =
      compress N (xyHamiltonian L) +
        ((6 * N : ℝ) : ℂ) • (1 : Matrix (Sector L N) (Sector L N) ℂ) := by
    ext σ' σ
    rw [submatrix_apply, ← hham σ' σ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨fun T hT0 hTle => ?_, fun ψ hψ => ?_⟩
  · have hS : ∑ x : Site L, ∑ y : Site L,
        gibbsExpect (compress N (xyHamiltonian L)) (compress N (sPlus x * sMinus y)) T =
        ∑ x : Site L, ∑ y : Site L, oneBody ⊤ L N T x y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      rw [hcomp, ← h2_gibbsExpect_add_smul_one (compress N (xyHamiltonian L)) _
        ((6 * N : ℝ) : ℂ), ← hH, h2_gibbsExpect_submatrix]
      rfl
    have hc := hT T hT0 hTle
    unfold condensateFraction at hc
    unfold xyCorrelation
    rw [hS]
    exact h2_scale_bound _ _ L N hLpos hNpos hc
  · have hψ' : IsGroundVector ((hamiltonian ⊤ L N).submatrix e e) ψ := by
      rw [hH]
      exact h2_isGroundVector_add_smul_one _ _ _ hψ
    have hc := hG _ (h2_isGroundVector_relabel e _ ψ hψ')
    unfold groundCondensateFraction at hc
    unfold xyGroundCorrelation
    have hS : ∑ x : Site L, ∑ y : Site L, groundExpect (compress N (sPlus x * sMinus y)) ψ =
        ∑ x : Site L, ∑ y : Site L, groundOneBody ⊤ L N (ψ ∘ e.symm) x y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      rw [hcomp, h2_groundExpect_relabel]
      rfl
    rw [hS]
    exact h2_scale_bound _ _ L N hLpos hNpos hc

end BoseHubbard
