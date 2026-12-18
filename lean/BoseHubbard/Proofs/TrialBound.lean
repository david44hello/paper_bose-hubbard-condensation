-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Hubbard
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The trial-state bound on the free energy

This file proves `trial_free_energy_bound_proof`: for the Bose–Hubbard model on the torus
`(ℤ/Lℤ)³` with `L ≥ 3` and `V = L³`, every repulsion `U`, every particle number `j ≤ V` and every
temperature `T > 0`, the canonical free energy satisfies `F_j ≤ 6 j (j - 1) / (V - 1)`.

* Variational step. If `H` is Hermitian, `ψ ≠ 0` and `⟨ψ, H ψ⟩ ≤ E ⟨ψ, ψ⟩`, then some eigenvalue
  of `H` is at most `E` (spectral theorem), so `Re Tr e^{-H/T} ≥ e^{-E/T}` and
  `-T log Re Tr e^{-H/T} ≤ E`.
* The Hamiltonian is Hermitian: `(a_x^† a_y)^† = a_y^† a_x`, and `y` is a neighbour of `x` exactly
  when `x` is a neighbour of `y`.
* Trial vector. `ψ` is the indicator of the configurations in which no site is occupied twice;
  these are the `j`-element subsets of the torus. The interaction term annihilates `ψ`,
  `⟨ψ, n_x ψ⟩` counts the subsets that contain `x`, and for `x ≠ y`, `⟨ψ, a_x^† a_y ψ⟩` counts
  the subsets that contain `x` but not `y`. Each site has at most six neighbours, and the
  binomial identity `V (V - 1) (C(V-1, j-1) - C(V-2, j-1)) = j (j - 1) C(V, j)` gives
  `⟨ψ, H ψ⟩ ≤ 6 j (j - 1) / (V - 1) · ⟨ψ, ψ⟩`. The case `j = 0` gives `0 ≤ 0`.

The hypothesis `0 < U` is not needed.
-/

@[expose] public section

namespace BoseHubbard

open Matrix
open scoped ENNReal

/-- `Re Tr e^{c H} = ∑_i e^{c λ_i}` for a Hermitian matrix `H` with eigenvalues `λ_i`. -/
theorem h4_exp_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (c : ℝ) :
    (trace (NormedSpace.exp ((c : ℂ) • H))).re = ∑ i, Real.exp (c * hH.eigenvalues i) := by
  set W : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hW
  have hspec : H = W * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star W := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hunit : IsUnit W := Unitary.isUnit_coe
  have hinv : W⁻¹ = star W := Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self _)
  have hsmul : (c : ℂ) • H =
      W * diagonal (fun i => (c : ℂ) * (hH.eigenvalues i : ℂ)) * W⁻¹ := by
    conv_lhs => rw [hspec]
    rw [hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    rfl
  rw [hsmul, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mul,
    trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    Complex.ofReal_re]

theorem h4_re_star_mul (r : ℝ) (z : ℂ) :
    (star z * ((RCLike.ofReal r : ℂ) * z)).re = r * Complex.normSq z := by
  rw [show (RCLike.ofReal r : ℂ) = (r : ℂ) from rfl]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im,
    Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem h4_quad_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (ψ : ι → ℂ) :
    (star ψ ⬝ᵥ (H *ᵥ ψ)).re =
        ∑ i, hH.eigenvalues i *
          Complex.normSq ((star (hH.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ ψ) i) ∧
      (star ψ ⬝ᵥ ψ).re =
        ∑ i, Complex.normSq ((star (hH.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ ψ) i) := by
  set W : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hW
  have hspec : H = W * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star W := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set φ := star W *ᵥ ψ with hφ
  have hstar : star φ = star ψ ᵥ* W := by
    rw [hφ, Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, star_star]
  constructor
  · have h1 : star ψ ⬝ᵥ (H *ᵥ ψ) = star φ ⬝ᵥ (diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ φ) := by
      conv_lhs => rw [hspec]
      rw [hstar, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rw [h1, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal]
    exact h4_re_star_mul _ _
  · have h1 : star ψ ⬝ᵥ ψ = star φ ⬝ᵥ φ := by
      rw [hstar, ← Matrix.dotProduct_mulVec, hφ, Matrix.mulVec_mulVec, hW,
        ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mulVec]
    rw [h1, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring

/-- If `⟨ψ, H ψ⟩ ≤ E ⟨ψ, ψ⟩` with `⟨ψ, ψ⟩ > 0`, some eigenvalue of `H` is at most `E`. -/
theorem h4_exists_eigen_le {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (ψ : ι → ℂ) (E : ℝ) (hψ : 0 < (star ψ ⬝ᵥ ψ).re)
    (hE : (star ψ ⬝ᵥ (H *ᵥ ψ)).re ≤ E * (star ψ ⬝ᵥ ψ).re) :
    ∃ i, hH.eigenvalues i ≤ E := by
  obtain ⟨hq, hn⟩ := h4_quad_eigen hH ψ
  rcases isEmpty_or_nonempty ι with hι | hι
  · exfalso
    simp [dotProduct] at hψ
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  refine ⟨i0, ?_⟩
  set w := fun i => Complex.normSq ((star (hH.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ ψ) i)
  have hlow : hH.eigenvalues i0 * ∑ i, w i ≤ ∑ i, hH.eigenvalues i * w i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hi0 i (Finset.mem_univ _)) (Complex.normSq_nonneg _)
  rw [hq, hn] at hE
  rw [hn] at hψ
  exact le_of_mul_le_mul_right (hlow.trans hE) hψ

/-- The variational bound: `-T log Re Tr e^{-H/T} ≤ E` whenever `⟨ψ, H ψ⟩ ≤ E ⟨ψ, ψ⟩`. -/
theorem h4_variational {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (ψ : ι → ℂ) (E T : ℝ) (hT : 0 < T) (hψ : 0 < (star ψ ⬝ᵥ ψ).re)
    (hE : (star ψ ⬝ᵥ (H *ᵥ ψ)).re ≤ E * (star ψ ⬝ᵥ ψ).re) :
    -T * Real.log (trace (NormedSpace.exp (((-T⁻¹ : ℝ) : ℂ) • H))).re ≤ E := by
  obtain ⟨i0, hi0⟩ := h4_exists_eigen_le hH ψ E hψ hE
  rw [h4_exp_trace_re hH]
  have hc : -T⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hT)
  have hexp : Real.exp (-T⁻¹ * E) ≤ ∑ i, Real.exp (-T⁻¹ * hH.eigenvalues i) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => Real.exp (-T⁻¹ * hH.eigenvalues i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i0))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hi0 hc.le)
  have hlog : -T⁻¹ * E ≤ Real.log (∑ i, Real.exp (-T⁻¹ * hH.eigenvalues i)) := by
    rw [← Real.log_exp (-T⁻¹ * E)]
    exact Real.log_le_log (Real.exp_pos _) hexp
  have := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hT.le)
  calc -T * Real.log (∑ i, Real.exp (-T⁻¹ * hH.eigenvalues i)) ≤ -T * (-T⁻¹ * E) := this
    _ = E := by field_simp

section Herm

variable {U : ℝ≥0∞} {L N : ℕ} [NeZero L]

theorem h4_hop_conjTranspose (x y : Site L) :
    (hop U L N x y)ᴴ = hop U L N y x := by
  ext s' s
  simp only [conjTranspose_apply, hop]
  by_cases hxy : x = y
  · subst hxy
    by_cases h : s = s'
    · subst h; simp
    · simp [h, Ne.symm h]
  · have hyx : y ≠ x := Ne.symm hxy
    simp only [hxy, hyx, ite_false]
    by_cases h : (s.1 : Multiset (Site L)) + {y} = (s'.1 : Multiset (Site L)) + {x}
    · rw [ite_eq_left h, ite_eq_left h.symm, Complex.star_def, Complex.conj_ofReal, mul_comm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm), star_zero]

theorem h4_mem_nbrs_symm {x y : Site L} (h : y ∈ nbrs x) : x ∈ nbrs y := by
  simp only [nbrs, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and] at h ⊢
  obtain ⟨hyx, ⟨i, b⟩, hy⟩ := h
  refine ⟨Ne.symm hyx, ⟨i, !b⟩, ?_⟩
  subst hy
  simp only [shift]
  rw [Function.update_idem, Function.update_self]
  cases b <;> simp

theorem h4_sum_nbrs_swap {β : Type*} [AddCommMonoid β] (f : Site L → Site L → β) :
    ∑ x : Site L, ∑ y ∈ nbrs x, f y x = ∑ x : Site L, ∑ y ∈ nbrs x, f x y :=
  Finset.sum_comm' fun _ _ =>
    ⟨fun h => ⟨h4_mem_nbrs_symm h.2, Finset.mem_univ _⟩,
      fun h => ⟨Finset.mem_univ _, h4_mem_nbrs_symm h.1⟩⟩

/-- The Bose–Hubbard Hamiltonian is Hermitian. -/
theorem h4_hamiltonian_isHermitian : (hamiltonian U L N).IsHermitian := by
  unfold Matrix.IsHermitian hamiltonian
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_sum, conjTranspose_sub,
    conjTranspose_mul, conjTranspose_one, h4_hop_conjTranspose, Complex.star_def,
    Complex.conj_ofReal]
  have h1 : ∑ x : Site L, ∑ y ∈ nbrs x, (hop U L N x x - hop U L N y x) =
      ∑ x : Site L, ∑ y ∈ nbrs x, (hop U L N x x - hop U L N x y) := by
    simp only [Finset.sum_sub_distrib]
    rw [h4_sum_nbrs_swap (hop U L N)]
  have h2 : ∑ x : Site L, (hop U L N x x - 1) * hop U L N x x =
      ∑ x : Site L, hop U L N x x * (hop U L N x x - 1) :=
    Finset.sum_congr rfl fun x _ => by rw [sub_mul, mul_sub, one_mul, mul_one]
  rw [h1, h2]

end Herm

section Count

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem h4_card_filter_mem (k : ℕ) (a : α) :
    (Finset.filter (fun t => a ∈ t) (Finset.powersetCard (k + 1) (Finset.univ : Finset α))).card =
      (Fintype.card α - 1).choose k := by
  have hcard : ((Finset.univ : Finset α).erase a).card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  rw [← hcard, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun t => t.erase a) (fun u => insert a u) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard] at ht
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase _ (Finset.subset_univ _), ?_⟩
    rw [Finset.card_erase_of_mem ht.2, ht.1.2]
    rfl
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hu
    have hau : a ∉ u := fun h => by simpa using hu.1 h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hau, hu.2]⟩,
      Finset.mem_insert_self _ _⟩
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
    exact Finset.insert_erase ht.2
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hu
    have hau : a ∉ u := fun h => by simpa using hu.1 h
    exact Finset.erase_insert hau

theorem h4_card_filter_mem_notMem (k : ℕ) (a b : α) (hab : a ≠ b) :
    (Finset.filter (fun t => a ∈ t ∧ b ∉ t)
        (Finset.powersetCard (k + 1) (Finset.univ : Finset α))).card =
      (Fintype.card α - 2).choose k := by
  have hcard : (((Finset.univ : Finset α).erase a).erase b).card = Fintype.card α - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  rw [← hcard, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun t => t.erase a) (fun u => insert a u) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard] at ht
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨fun z hz => ?_, ?_⟩
    · have hz' := Finset.mem_erase.mp hz
      refine Finset.mem_erase.mpr ⟨fun hzb => ht.2.2 (hzb ▸ hz'.2), ?_⟩
      exact Finset.mem_erase.mpr ⟨hz'.1, Finset.mem_univ z⟩
    · rw [Finset.card_erase_of_mem ht.2.1, ht.1.2]
      rfl
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hu
    have hau : a ∉ u := fun h => by simpa using hu.1 h
    have hbu : b ∉ u := fun h => by simpa using hu.1 h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hau, hu.2]⟩,
      Finset.mem_insert_self _ _, ?_⟩
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hab h.symm
    · exact hbu h
  · intro t ht
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
    exact Finset.insert_erase ht.2.1
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hu
    have hau : a ∉ u := fun h => by simpa using hu.1 h
    exact Finset.erase_insert hau

end Count

section Trial

variable {U : ℝ≥0∞} {L j : ℕ} [NeZero L]

/-- The trial vector: the indicator of the hard-core configurations (no site occupied twice). -/
noncomputable def h4_psi (U : ℝ≥0∞) (L j : ℕ) : Config U L j → ℂ :=
  fun s => if (s.1 : Multiset (Site L)).Nodup then 1 else 0

/-- Sums over the hard-core configurations are sums over the `j`-element subsets. -/
theorem h4_sum_nodup (f : Finset (Site L) → ℂ) :
    ∑ s : Config U L j, (if (s.1 : Multiset (Site L)).Nodup then
        f (s.1 : Multiset (Site L)).toFinset else 0) =
      ∑ t ∈ Finset.powersetCard j (Finset.univ : Finset (Site L)), f t := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun s _ => (s.1 : Multiset (Site L)).toFinset)
    (fun t ht => ⟨⟨t.val, (Finset.mem_powersetCard.mp ht).2⟩, fun _ => t.nodup⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Multiset.toFinset_card_of_nodup hs]; exact s.1.2⟩
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact t.nodup
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    apply Subtype.ext
    apply Sym.ext
    show (s.1 : Multiset (Site L)).toFinset.val = (s.1 : Multiset (Site L))
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hs]
  · intro t _
    exact Finset.val_toFinset t
  · intro s _
    rfl

theorem h4_hop_self (x : Site L) :
    hop U L j x x = diagonal (fun s => (occ s x : ℂ)) := by
  ext s' s
  simp only [hop, diagonal_apply, ite_true]
  split_ifs with h
  · rw [h]
  · rfl

theorem h4_interaction_mulVec (x : Site L) :
    (hop U L j x x * (hop U L j x x - 1)) *ᵥ h4_psi U L j = 0 := by
  rw [h4_hop_self, ← diagonal_one, diagonal_sub, diagonal_mul_diagonal]
  funext s
  rw [mulVec_diagonal]
  simp only [h4_psi, Pi.zero_apply]
  split_ifs with hs
  · have hle : occ s x ≤ 1 := Multiset.nodup_iff_count_le_one.mp hs x
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> simp [h]
  · simp

theorem h4_add_singleton {α : Type*} (m : Multiset α) (a : α) : m + {a} = a ::ₘ m := by
  rw [add_comm, Multiset.singleton_add]

/-- For `x ≠ y` and a hard-core configuration `s'`, `(a_x^† a_y ψ)(s') = 1` if `x ∈ s'` and
`y ∉ s'`, and `0` otherwise. -/
theorem h4_hop_mulVec (x y : Site L) (hxy : x ≠ y) (s' : Config U L j)
    (hs' : (s'.1 : Multiset (Site L)).Nodup) :
    (hop U L j x y *ᵥ h4_psi U L j) s' =
      if x ∈ (s'.1 : Multiset (Site L)) ∧ y ∉ (s'.1 : Multiset (Site L)) then 1 else 0 := by
  simp only [mulVec, dotProduct]
  split_ifs with hc
  · obtain ⟨hx, hy⟩ := hc
    set m : Multiset (Site L) := y ::ₘ (s'.1 : Multiset (Site L)).erase x with hm
    have hmcard : Multiset.card m = j := by
      rw [hm, Multiset.card_cons, Multiset.card_erase_add_one hx]
      exact s'.1.2
    have hmnd : m.Nodup :=
      Multiset.nodup_cons.mpr ⟨fun h => hy (Multiset.mem_of_mem_erase h), hs'.erase x⟩
    let s0 : Config U L j := ⟨⟨m, hmcard⟩, fun _ => hmnd⟩
    have hs0 : (s'.1 : Multiset (Site L)) + {y} = (s0.1 : Multiset (Site L)) + {x} := by
      show (s'.1 : Multiset (Site L)) + {y} = m + {x}
      rw [h4_add_singleton, h4_add_singleton, hm, Multiset.cons_swap, Multiset.cons_erase hx]
    rw [Finset.sum_eq_single s0]
    · have hocc_y : occ s0 y = 1 := by
        show Multiset.count y m = 1
        rw [hm, Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem
          (fun h => hy (Multiset.mem_of_mem_erase h))]
      have hocc_x : occ s' x = 1 := Multiset.count_eq_one_of_mem hs' hx
      simp only [hop, hxy, ite_false, h4_psi, hs0, ite_true, hocc_y, hocc_x]
      have hnd : (s0.1 : Multiset (Site L)).Nodup := hmnd
      simp [hnd]
    · intro s _ hne
      simp only [hop, hxy, ite_false]
      split_ifs with hcond
      · exfalso
        apply hne
        apply Subtype.ext
        apply Sym.ext
        exact add_right_cancel (hcond.symm.trans hs0)
      · exact zero_mul _
    · intro h
      exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero
    intro s _
    simp only [hop, hxy, ite_false, h4_psi]
    split_ifs with hcond hsn
    · exfalso
      apply hc
      constructor
      · have hmem : x ∈ (s'.1 : Multiset (Site L)) + {y} := by
          rw [hcond]
          exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self x))
        rcases Multiset.mem_add.mp hmem with h | h
        · exact h
        · exact absurd (Multiset.mem_singleton.mp h) hxy
      · intro hy'
        have h1 : Multiset.count y ((s'.1 : Multiset (Site L)) + {y}) =
            Multiset.count y ((s.1 : Multiset (Site L)) + {x}) := by rw [hcond]
        simp only [Multiset.count_add, Multiset.count_singleton, ite_eq_right (Ne.symm hxy),
          ite_true] at h1
        have h2 := Multiset.count_pos.mpr hy'
        have h3 := Multiset.nodup_iff_count_le_one.mp hsn y
        omega
    all_goals simp

theorem h4_form_hop_self (x : Site L) :
    star (h4_psi U L j) ⬝ᵥ (hop U L j x x *ᵥ h4_psi U L j) =
      ((Finset.filter (fun t => x ∈ t)
        (Finset.powersetCard j (Finset.univ : Finset (Site L)))).card : ℂ) := by
  have hterm : ∀ s : Config U L j,
      star (h4_psi U L j s) * (hop U L j x x *ᵥ h4_psi U L j) s =
        if (s.1 : Multiset (Site L)).Nodup then
          (fun t : Finset (Site L) => if x ∈ t then (1 : ℂ) else 0)
            (s.1 : Multiset (Site L)).toFinset else 0 := by
    intro s
    rw [h4_hop_self, mulVec_diagonal]
    simp only [h4_psi]
    split_ifs with hs hx
    · simp [occ, Multiset.count_eq_one_of_mem hs (Multiset.mem_toFinset.mp hx)]
    · simp [occ, Multiset.count_eq_zero_of_notMem (fun h => hx (Multiset.mem_toFinset.mpr h))]
    · simp
  simp only [dotProduct, Pi.star_apply]
  rw [Finset.sum_congr rfl (fun s _ => hterm s),
    h4_sum_nodup (U := U) (fun t : Finset (Site L) => if x ∈ t then (1 : ℂ) else 0),
    Finset.sum_boole]

theorem h4_form_hop (x y : Site L) (hxy : x ≠ y) :
    star (h4_psi U L j) ⬝ᵥ (hop U L j x y *ᵥ h4_psi U L j) =
      ((Finset.filter (fun t => x ∈ t ∧ y ∉ t)
        (Finset.powersetCard j (Finset.univ : Finset (Site L)))).card : ℂ) := by
  have hterm : ∀ s : Config U L j,
      star (h4_psi U L j s) * (hop U L j x y *ᵥ h4_psi U L j) s =
        if (s.1 : Multiset (Site L)).Nodup then
          (fun t : Finset (Site L) => if x ∈ t ∧ y ∉ t then (1 : ℂ) else 0)
            (s.1 : Multiset (Site L)).toFinset else 0 := by
    intro s
    by_cases hs : (s.1 : Multiset (Site L)).Nodup
    · rw [h4_hop_mulVec x y hxy s hs]
      simp only [h4_psi, hs, ite_true, Multiset.mem_toFinset, star_one, one_mul]
    · simp [h4_psi, hs]
  simp only [dotProduct, Pi.star_apply]
  rw [Finset.sum_congr rfl (fun s _ => hterm s),
    h4_sum_nodup (U := U) (fun t : Finset (Site L) => if x ∈ t ∧ y ∉ t then (1 : ℂ) else 0),
    Finset.sum_boole]

/-- The energy of the trial vector, as a sum of subset counts over directed bonds. -/
theorem h4_form_hamiltonian :
    star (h4_psi U L j) ⬝ᵥ (hamiltonian U L j *ᵥ h4_psi U L j) =
      ∑ x : Site L, ∑ y ∈ nbrs x,
        (((Finset.filter (fun t => x ∈ t)
            (Finset.powersetCard j (Finset.univ : Finset (Site L)))).card : ℂ) -
          ((Finset.filter (fun t => x ∈ t ∧ y ∉ t)
            (Finset.powersetCard j (Finset.univ : Finset (Site L)))).card : ℂ)) := by
  have hW : (∑ x : Site L, hop U L j x x * (hop U L j x x - 1)) *ᵥ h4_psi U L j = 0 := by
    rw [sum_mulVec]
    exact Finset.sum_eq_zero fun x _ => h4_interaction_mulVec x
  rw [hamiltonian, add_mulVec, smul_mulVec, hW, smul_zero, add_zero, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  rw [sub_mulVec, dotProduct_sub, h4_form_hop_self, h4_form_hop x y (Ne.symm hyx)]

end Trial

theorem h4_form_norm {U : ℝ≥0∞} {L j : ℕ} [NeZero L] :
    star (h4_psi U L j) ⬝ᵥ h4_psi U L j = ((Fintype.card (Site L)).choose j : ℂ) := by
  have hterm : ∀ s : Config U L j, star (h4_psi U L j s) * h4_psi U L j s =
      if (s.1 : Multiset (Site L)).Nodup then
        (fun _ : Finset (Site L) => (1 : ℂ)) (s.1 : Multiset (Site L)).toFinset else 0 := by
    intro s
    simp only [h4_psi]
    split_ifs <;> simp
  simp only [dotProduct, Pi.star_apply]
  rw [Finset.sum_congr rfl (fun s _ => hterm s),
    h4_sum_nodup (U := U) (fun _ : Finset (Site L) => (1 : ℂ)), Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_one]

section Main

theorem h4_card_site (L : ℕ) [NeZero L] : Fintype.card (Site L) = L ^ 3 := by
  simp [Site, ZMod.card]

theorem h4_card_nbrs_le {L : ℕ} [NeZero L] (x : Site L) : (nbrs x).card ≤ 6 := by
  unfold nbrs
  refine Finset.card_erase_le.trans (Finset.card_image_le.trans ?_)
  simp

/-- `(n + 2) (n + 1) (C(n+1, k) - C(n, k)) = (k + 1) k C(n+2, k+1)`. -/
theorem h4_choose_identity (n k : ℕ) :
    ((n : ℝ) + 2) * ((n : ℝ) + 1) * (((n + 1).choose k : ℝ) - (n.choose k : ℝ)) =
      ((k : ℝ) + 1) * k * ((n + 2).choose (k + 1) : ℝ) := by
  rcases k with _ | m
  · simp
  · have h2n : (n + 1) * n.choose m = (n + 1).choose (m + 1) * (m + 1) :=
      Nat.add_one_mul_choose_eq n m
    have h3n : (n + 2) * (n + 1).choose (m + 1) = (n + 2).choose (m + 1 + 1) * (m + 2) :=
      Nat.add_one_mul_choose_eq (n + 1) (m + 1)
    have h2 : ((n : ℝ) + 1) * (n.choose m : ℝ) = ((n + 1).choose (m + 1) : ℝ) * ((m : ℝ) + 1) := by
      exact_mod_cast h2n
    have h3 : ((n : ℝ) + 2) * ((n + 1).choose (m + 1) : ℝ) =
        ((n + 2).choose (m + 1 + 1) : ℝ) * ((m : ℝ) + 2) := by
      exact_mod_cast h3n
    rw [Nat.choose_succ_succ' n m]
    push_cast
    linear_combination ((n : ℝ) + 2) * h2 + ((m : ℝ) + 1) * h3

/-- The counting estimate `⟨ψ, H ψ⟩ ≤ 6 j (j - 1) / (V - 1) · C(V, j)`. -/
theorem h4_energy_le (L : ℕ) [NeZero L] (hL : 3 ≤ L) (j : ℕ) :
    (∑ x : Site L, ∑ y ∈ nbrs x,
        (((Finset.filter (fun t => x ∈ t)
            (Finset.powersetCard j (Finset.univ : Finset (Site L)))).card : ℂ) -
          ((Finset.filter (fun t => x ∈ t ∧ y ∉ t)
            (Finset.powersetCard j (Finset.univ : Finset (Site L)))).card : ℂ))).re ≤
      6 * (j : ℝ) * ((j : ℝ) - 1) / ((L : ℝ) ^ 3 - 1) *
        ((Fintype.card (Site L)).choose j : ℝ) := by
  have h27 : 27 ≤ L ^ 3 := by
    have := Nat.pow_le_pow_left hL 3
    simpa using this
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (Site L) = n + 2 :=
    ⟨L ^ 3 - 2, by rw [h4_card_site]; omega⟩
  have hLr : (L : ℝ) ^ 3 = (n : ℝ) + 2 := by
    have := (h4_card_site L).symm.trans hn
    exact_mod_cast this
  rcases j with _ | k
  · rw [Finset.powersetCard_zero]
    simp only [Finset.filter_singleton, Finset.notMem_empty, false_and, ite_false,
      Finset.card_empty, sub_zero, Finset.sum_const_zero, Complex.zero_re,
      CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, le_refl]
  · obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((n + 1).choose k : ℝ) - (n.choose k : ℝ) := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := by
      rw [hD, sub_nonneg]
      exact_mod_cast Nat.choose_le_choose k (Nat.le_succ n)
    have hterm : ∀ x : Site L, ∀ y ∈ nbrs x,
        (((Finset.filter (fun t => x ∈ t)
            (Finset.powersetCard (k + 1) (Finset.univ : Finset (Site L)))).card : ℂ) -
          ((Finset.filter (fun t => x ∈ t ∧ y ∉ t)
            (Finset.powersetCard (k + 1) (Finset.univ : Finset (Site L)))).card : ℂ)) =
          ((D : ℝ) : ℂ) := by
      intro x y hy
      have hxy : x ≠ y := Ne.symm (Finset.mem_erase.mp hy).1
      rw [h4_card_filter_mem, h4_card_filter_mem_notMem k x y hxy, hn, hD]
      simp
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl (hterm x)]
    have hsum : (∑ x : Site L, ∑ _y ∈ nbrs x, ((D : ℝ) : ℂ)) =
        ((∑ x : Site L, ((nbrs x).card : ℝ) * D : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [hsum, Complex.ofReal_re]
    have hle : ∑ x : Site L, ((nbrs x).card : ℝ) * D ≤ ∑ _x : Site L, 6 * D :=
      Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast h4_card_nbrs_le x) hD0
    refine hle.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul, hLr]
    have key := h4_choose_identity n k
    have hne : (n : ℝ) + 2 - 1 ≠ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [div_mul_eq_mul_div, eq_div_iff hne, hD]
    push_cast
    linear_combination 6 * key

end Main

/-- **Trial-state bound.** For `U ∈ (0, ∞]`, `L ≥ 3`, `V = L³`, every `j ≤ V` and every `T > 0`,
the canonical free energy satisfies `F_j ≤ 6 j (j - 1) / (V - 1)`. -/
theorem trial_free_energy_bound_proof (U : ℝ≥0∞) (_hU : 0 < U) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (j : ℕ) (hj : j ≤ L ^ 3) (T : ℝ) (hT : 0 < T) :
    freeEnergy U L j T ≤ 6 * (j : ℝ) * ((j : ℝ) - 1) / ((L : ℝ) ^ 3 - 1) := by
  -- the positivity of `U` is not used
  have hjV : j ≤ Fintype.card (Site L) := (h4_card_site L).symm ▸ hj
  unfold freeEnergy
  refine h4_variational h4_hamiltonian_isHermitian (h4_psi U L j) _ T hT ?_ ?_
  · rw [h4_form_norm, Complex.natCast_re]
    exact_mod_cast Nat.choose_pos hjV
  · rw [h4_form_hamiltonian, h4_form_norm, Complex.natCast_re]
    exact h4_energy_le L hL j

end BoseHubbard
