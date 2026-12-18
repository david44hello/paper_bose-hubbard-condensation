-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Spin
public import Mathlib.Tactic.Module

/-!
# The XY model at fixed magnetization is the hard-core Bose gas

On the sector of spin configurations with `N` up spins, sending a configuration to its set of up
sites is a bijection onto the hard-core `N`-particle basis. Under this bijection the number operator
`n_x` is `S_x^z + 1/2`, the hopping matrix `a_x^† a_y` is `S_x^+ S_y^-`, and, for `L ≥ 3` (where
every site has six distinct neighbours), the hard-core Bose–Hubbard Hamiltonian is the XY
Hamiltonian plus `6N`.
-/

@[expose] public section

namespace BoseHubbard

open Matrix
open scoped ENNReal

section Aux

variable {L : ℕ} [NeZero L]

/-! ### Neighbours -/

theorem h1_ne_of_mem_nbrs {x y : Site L} (hy : y ∈ nbrs x) : x ≠ y :=
  fun h => (Finset.mem_erase.1 hy).1 h.symm

omit [NeZero L] in
theorem h1_shift_shift (x : Site L) (i : Fin 3) (s : ZMod L) : shift (shift x i s) i (-s) = x := by
  unfold shift
  rw [Function.update_idem, Function.update_self, add_neg_cancel_right, Function.update_eq_self]

theorem h1_mem_nbrs_symm {x y : Site L} (h : y ∈ nbrs x) : x ∈ nbrs y := by
  unfold nbrs at h ⊢
  rw [Finset.mem_erase, Finset.mem_image] at h ⊢
  obtain ⟨hyx, ⟨i, b⟩, -, rfl⟩ := h
  refine ⟨fun h => hyx h.symm, ⟨i, !b⟩, Finset.mem_univ _, ?_⟩
  have hb : (if (!b) = true then (1 : ZMod L) else -1) = -(if b = true then 1 else -1) := by
    cases b <;> simp
  show shift (shift x i (if b = true then 1 else -1)) i (if (!b) = true then 1 else -1) = x
  rw [hb]
  exact h1_shift_shift x i _

theorem h1_mem_nbrs_comm (x y : Site L) : y ∈ nbrs x ↔ x ∈ nbrs y :=
  ⟨h1_mem_nbrs_symm, h1_mem_nbrs_symm⟩

/-- Summing over directed bonds is symmetric in the two ends of the bond. -/
theorem h1_sum_nbrs_swap {M : Type*} [AddCommMonoid M] (g : Site L → Site L → M) :
    ∑ x : Site L, ∑ y ∈ nbrs x, g y x = ∑ x : Site L, ∑ y ∈ nbrs x, g x y :=
  Finset.sum_comm' fun x y => by
    rw [and_iff_right (Finset.mem_univ x), and_iff_left (Finset.mem_univ y)]
    exact h1_mem_nbrs_comm x y

theorem h1_sum_sub (A : Site L → ℂ) (B : Site L → Site L → ℂ) :
    ∑ x : Site L, ∑ y ∈ nbrs x, (A x - B x y) =
      ∑ x : Site L, ∑ _y ∈ nbrs x, A x - ∑ x : Site L, ∑ y ∈ nbrs x, B x y := by
  simp only [Finset.sum_sub_distrib]

/-- For `L ≥ 3` every site has exactly six neighbours. -/
theorem h1_card_nbrs (hL : 3 ≤ L) (x : Site L) : (nbrs x).card = 6 := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h1 : (1 : ZMod L) ≠ 0 := one_ne_zero
  have h2 : (-1 : ZMod L) ≠ 0 := neg_ne_zero.2 h1
  have h3 : (1 : ZMod L) ≠ -1 := by
    intro h
    have h4 : ((2 : ℕ) : ZMod L) = 0 := by
      have h5 : ((2 : ℕ) : ZMod L) = 1 - (-1) := by push_cast; ring
      rw [h5, ← h, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at h4
    have := Nat.le_of_dvd (by norm_num) h4
    omega
  have hval : ∀ b : Bool, (if b = true then (1 : ZMod L) else -1) ≠ 0 := by
    intro b
    cases b
    · exact h2
    · exact h1
  have hinj : Function.Injective
      (fun p : Fin 3 × Bool => shift x p.1 (if p.2 = true then 1 else -1)) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hab
    have hi := congrFun hab i
    simp only [shift] at hi
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, Function.update_self, add_right_inj] at hi
      cases a <;> cases b
      · rfl
      · exact absurd hi.symm h3
      · exact absurd hi h3
      · rfl
    · rw [Function.update_self, Function.update_of_ne hij, add_eq_left] at hi
      exact absurd hi (hval a)
  have hnot : x ∉ (Finset.univ : Finset (Fin 3 × Bool)).image
      (fun p => shift x p.1 (if p.2 = true then 1 else -1)) := by
    rw [Finset.mem_image]
    rintro ⟨⟨i, a⟩, -, h⟩
    have hi := congrFun h i
    simp only [shift, Function.update_self, add_eq_left] at hi
    exact hval a hi
  unfold nbrs
  rw [Finset.erase_eq_of_notMem hnot, Finset.card_image_of_injective _ hinj]
  simp

/-! ### Products of spin flips -/

theorem h1_flip_sum (x y : Site L) (a b : Bool) (σ' σ : Spin L) :
    ∑ τ : Spin L, (if τ x = !a ∧ σ' = Function.update τ x a then (1 : ℂ) else 0) *
        (if σ y = !b ∧ τ = Function.update σ y b then (1 : ℂ) else 0) =
      if σ y = !b ∧ Function.update σ y b x = !a ∧
          σ' = Function.update (Function.update σ y b) x a then 1 else 0 := by
  rw [Finset.sum_eq_single (Function.update σ y b)]
  · by_cases hb : σ y = !b
    · simp [hb]
    · simp [hb]
  · intro τ _ hτ
    simp [hτ]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem h1_plus_minus (x y : Site L) (σ' σ : Spin L) :
    (sPlus x * sMinus y) σ' σ = if σ y = true ∧ Function.update σ y false x = false ∧
      σ' = Function.update (Function.update σ y false) x true then 1 else 0 := by
  rw [Matrix.mul_apply]
  exact h1_flip_sum x y true false σ' σ

theorem h1_minus_plus (x y : Site L) (σ' σ : Spin L) :
    (sMinus x * sPlus y) σ' σ = if σ y = false ∧ Function.update σ y true x = true ∧
      σ' = Function.update (Function.update σ y true) x false then 1 else 0 := by
  rw [Matrix.mul_apply]
  exact h1_flip_sum x y false true σ' σ

/-- Spin operators at different sites commute. -/
theorem h1_minus_plus_comm (x y : Site L) (hxy : x ≠ y) :
    sMinus x * sPlus y = sPlus y * sMinus x := by
  ext σ' σ
  rw [h1_minus_plus, h1_plus_minus, Function.update_of_ne hxy, Function.update_of_ne (Ne.symm hxy),
    Function.update_comm (Ne.symm hxy)]
  by_cases h1 : σ y = false <;> by_cases h2 : σ x = true <;> simp [h1, h2]

theorem h1_plus_minus_self (x : Site L) (σ' σ : Spin L) :
    (sPlus x * sMinus x) σ' σ = if σ' = σ then (if σ x = true then 1 else 0) else 0 := by
  rw [h1_plus_minus, Function.update_self, Function.update_idem]
  by_cases hx : σ x = true
  · have hu : Function.update σ x true = σ := by
      funext z
      by_cases hz : z = x
      · subst hz
        rw [Function.update_self, hx]
      · rw [Function.update_of_ne hz]
    rw [hu]
    by_cases h : σ' = σ <;> simp [hx, h]
  · simp [hx]

/-- `S_x^x S_y^x + S_x^y S_y^y = (S_x^+ S_y^- + S_x^- S_y^+)/2`. -/
theorem h1_xy_bond (x y : Site L) :
    sX x * sX y + sY x * sY y = (1 / 2 : ℂ) • (sPlus x * sMinus y + sMinus x * sPlus y) := by
  have hI : (1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) = -(1 / 4 : ℂ) := by
    rw [div_mul_div_comm, one_mul]
    have h : (2 * Complex.I) * (2 * Complex.I) = -4 := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [h]
    norm_num
  simp only [sX, sY, smul_mul_smul_comm, hI, add_mul, mul_add, sub_mul, mul_sub]
  module

/-! ### The up set of a spin configuration -/

/-- The set of up sites of a spin configuration. -/
def h1_upSet (σ : Spin L) : Finset (Site L) := Finset.univ.filter fun x => σ x = true

theorem h1_count_upSet (σ : Spin L) (x : Site L) :
    Multiset.count x (h1_upSet σ).val = if σ x then 1 else 0 := by
  rw [Multiset.count_eq_of_nodup (h1_upSet σ).nodup]
  simp [h1_upSet]

theorem h1_upSet_decide (m : Multiset (Site L)) (hm : m.Nodup) :
    h1_upSet (fun x => decide (x ∈ m)) = ⟨m, hm⟩ := by
  ext x
  simp [h1_upSet]

/-- Moving one particle from `y` to `x ≠ y` in the up set: `s' + {y} = s + {x}` holds exactly when
`y` is up, `x` is down, and `σ'` is `σ` with `y` lowered and `x` raised. -/
theorem h1_add_singleton_iff (σ' σ : Spin L) (x y : Site L) (hxy : x ≠ y) :
    (h1_upSet σ').val + {y} = (h1_upSet σ).val + {x} ↔
      σ y = true ∧ σ x = false ∧ σ' = Function.update (Function.update σ y false) x true := by
  rw [Multiset.ext]
  simp only [Multiset.count_add, Multiset.count_singleton, h1_count_upSet]
  constructor
  · intro h
    have hy := h y
    have hx := h x
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hxy)] at hy
    rw [ite_eq_right hxy, ite_eq_left rfl] at hx
    have hσy : σ y = true ∧ σ' y = false := by
      revert hy
      cases σ y <;> cases σ' y <;> simp
    have hσx : σ x = false ∧ σ' x = true := by
      revert hx
      cases σ x <;> cases σ' x <;> simp
    refine ⟨hσy.1, hσx.1, funext fun z => ?_⟩
    by_cases hzx : z = x
    · subst hzx
      rw [Function.update_self]
      exact hσx.2
    · rw [Function.update_of_ne hzx]
      by_cases hzy : z = y
      · subst hzy
        rw [Function.update_self]
        exact hσy.2
      · rw [Function.update_of_ne hzy]
        have hz := h z
        rw [ite_eq_right hzy, ite_eq_right hzx] at hz
        revert hz
        cases σ z <;> cases σ' z <;> simp
  · rintro ⟨h1, h2, rfl⟩ z
    by_cases hzx : z = x
    · subst hzx
      simp [h2, hxy]
    · by_cases hzy : z = y
      · subst hzy
        simp [h1, hzx]
      · simp [hzx, hzy]

/-! ### The identification -/

/-- The bijection between the sector with `N` up spins and the hard-core `N`-particle basis: a
spin configuration goes to its set of up sites. -/
def h1_equiv (L N : ℕ) [NeZero L] : Sector L N ≃ Config ⊤ L N where
  toFun σ := ⟨Sym.mk (h1_upSet σ.1).val (by rw [Finset.card_val]; exact σ.2),
    fun _ => (h1_upSet σ.1).nodup⟩
  invFun s := ⟨fun x => decide (x ∈ (s.1 : Multiset (Site L))), by
    change (h1_upSet fun x => decide (x ∈ (s.1 : Multiset (Site L)))).card = N
    rw [h1_upSet_decide _ (s.2 rfl)]
    exact s.1.2⟩
  left_inv σ := by
    apply Subtype.ext
    funext x
    change decide (x ∈ (h1_upSet σ.1).val) = σ.1 x
    simp [h1_upSet]
  right_inv s := by
    apply Subtype.ext
    apply Sym.ext
    change (h1_upSet fun x => decide (x ∈ (s.1 : Multiset (Site L)))).val =
      (s.1 : Multiset (Site L))
    rw [h1_upSet_decide _ (s.2 rfl)]

variable {N : ℕ}

theorem h1_compress_apply (A : Matrix (Spin L) (Spin L) ℂ) (σ' σ : Sector L N) :
    compress N A σ' σ = A σ'.1 σ.1 := rfl

theorem h1_equiv_coe (σ : Sector L N) :
    ((h1_equiv L N σ).1 : Multiset (Site L)) = (h1_upSet σ.1).val := rfl

theorem h1_occ (σ : Sector L N) (x : Site L) :
    occ (h1_equiv L N σ) x = if σ.1 x then 1 else 0 := by
  unfold occ
  rw [h1_equiv_coe]
  exact h1_count_upSet σ.1 x

theorem h1_hop (x y : Site L) (σ' σ : Sector L N) :
    compress N (sPlus x * sMinus y) σ' σ = hop ⊤ L N x y (h1_equiv L N σ') (h1_equiv L N σ) := by
  rw [h1_compress_apply]
  simp only [hop]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, h1_plus_minus_self, h1_occ]
    by_cases h : σ' = σ
    · subst h
      simp
    · have h' : h1_equiv L N σ' ≠ h1_equiv L N σ := (h1_equiv L N).injective.ne h
      have h'' : σ'.1 ≠ σ.1 := fun hh => h (Subtype.ext hh)
      simp [h', h'']
  · rw [ite_eq_right hxy, h1_plus_minus, Function.update_of_ne hxy, h1_equiv_coe, h1_equiv_coe]
    by_cases h : σ.1 y = true ∧ σ.1 x = false ∧
        σ'.1 = Function.update (Function.update σ.1 y false) x true
    · rw [ite_eq_left h, ite_eq_left ((h1_add_singleton_iff σ'.1 σ.1 x y hxy).2 h), h1_occ, h1_occ]
      have hx : σ'.1 x = true := by
        rw [h.2.2, Function.update_self]
      simp [h.1, hx]
    · rw [ite_eq_right h, ite_eq_right (mt (h1_add_singleton_iff σ'.1 σ.1 x y hxy).1 h)]

theorem h1_sZ (x : Site L) (σ' σ : Sector L N) :
    compress N (sZ x) σ' σ + (if σ' = σ then (1 / 2 : ℂ) else 0) =
      hop ⊤ L N x x (h1_equiv L N σ') (h1_equiv L N σ) := by
  rw [← h1_hop, h1_compress_apply, h1_compress_apply]
  rw [h1_plus_minus_self]
  unfold sZ
  rw [Matrix.diagonal_apply]
  by_cases h : σ' = σ
  · subst h
    by_cases hx : σ'.1 x = true
    · norm_num [hx]
    · norm_num [hx]
  · have h'' : σ'.1 ≠ σ.1 := fun hh => h (Subtype.ext hh)
    simp [h, h'']

/-- The last step of the Hamiltonian identity, with the matrix entries kept abstract. -/
theorem h1_final_step (S A n : ℂ) (p : Prop) [Decidable p] (hA : A = 6 * (if p then n else 0)) :
    -S + (if p then 6 * n else 0) = A - S := by
  rw [hA]
  split_ifs <;> ring

theorem h1_ham (hL : 3 ≤ L) (σ' σ : Sector L N) :
    compress N (xyHamiltonian L) σ' σ + (if σ' = σ then (6 * N : ℂ) else 0) =
      hamiltonian ⊤ L N (h1_equiv L N σ') (h1_equiv L N σ) := by
  have hH0 : hamiltonian ⊤ L N =
      ∑ x : Site L, ∑ y ∈ nbrs x, (hop ⊤ L N x x - hop ⊤ L N x y) := by
    rw [hamiltonian, ENNReal.toReal_top, zero_div, Complex.ofReal_zero, zero_smul, add_zero]
  have hH : hamiltonian ⊤ L N (h1_equiv L N σ') (h1_equiv L N σ) =
      ∑ x : Site L, ∑ y ∈ nbrs x, (sPlus x * sMinus x) σ'.1 σ.1 -
        ∑ x : Site L, ∑ y ∈ nbrs x, (sPlus x * sMinus y) σ'.1 σ.1 := by
    refine Eq.trans ?_ (h1_sum_sub (fun x => (sPlus x * sMinus x) σ'.1 σ.1)
      (fun x y => (sPlus x * sMinus y) σ'.1 σ.1))
    rw [hH0, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.sub_apply, ← h1_hop, ← h1_hop, h1_compress_apply, h1_compress_apply]
  have hswap : ∑ x : Site L, ∑ y ∈ nbrs x, (sMinus x * sPlus y) σ'.1 σ.1 =
      ∑ x : Site L, ∑ y ∈ nbrs x, (sPlus x * sMinus y) σ'.1 σ.1 := by
    refine Eq.trans ?_ (h1_sum_nbrs_swap (fun a b => (sPlus a * sMinus b) σ'.1 σ.1))
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y hy => ?_
    show (sMinus x * sPlus y) σ'.1 σ.1 = (sPlus y * sMinus x) σ'.1 σ.1
    rw [h1_minus_plus_comm x y (h1_ne_of_mem_nbrs hy)]
  have hXY : compress N (xyHamiltonian L) σ' σ =
      -∑ x : Site L, ∑ y ∈ nbrs x, (sPlus x * sMinus y) σ'.1 σ.1 := by
    rw [h1_compress_apply]
    have hsplit : ∀ a b : ℂ, -((1 / 2 : ℂ) * (a + b)) = -(1 / 2 : ℂ) * a + -(1 / 2 : ℂ) * b := by
      intro a b
      ring
    simp only [xyHamiltonian, Matrix.sum_apply, Matrix.neg_apply, h1_xy_bond, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
    ring
  have hdiag : ∑ x : Site L, (sPlus x * sMinus x) σ'.1 σ.1 = if σ' = σ then (N : ℂ) else 0 := by
    rw [Finset.sum_congr rfl fun x _ => h1_plus_minus_self x σ'.1 σ.1]
    by_cases h : σ' = σ
    · subst h
      simp only [ite_true]
      rw [Finset.sum_boole]
      exact_mod_cast σ'.2
    · have h'' : σ'.1 ≠ σ.1 := fun hh => h (Subtype.ext hh)
      simp [h, h'']
  have hD : ∑ x : Site L, ∑ y ∈ nbrs x, (sPlus x * sMinus x) σ'.1 σ.1 =
      6 * (if σ' = σ then (N : ℂ) else 0) := by
    rw [← hdiag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_const, h1_card_nbrs hL, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hXY, hH]
  exact h1_final_step _ _ _ _ hD

end Aux

/-- **Corollary C, the identification.** Let `U = ∞` and `L ≥ 3`. The map sending a spin
configuration with `N` up spins to its set of up sites identifies the sector `∑_x S_x^z = N - L³/2`
with the hard-core `N`-particle basis, so that `n_x ↔ S_x^z + 1/2`, `a_x^† a_y ↔ S_x^+ S_y^-`, and
`H^∞_{N,L} = -2 ∑_{{x,y} bond} (S_x^x S_y^x + S_x^y S_y^y) + 6N` on the sector. -/
theorem corollary_C_identification_proof (L N : ℕ) [NeZero L] (hL : 3 ≤ L) :
    ∃ e : Sector L N ≃ Config ⊤ L N,
      (∀ (σ : Sector L N) (x : Site L), occ (e σ) x = if σ.1 x then 1 else 0) ∧
      (∀ (x y : Site L) (σ' σ : Sector L N),
        compress N (sPlus x * sMinus y) σ' σ = hop ⊤ L N x y (e σ') (e σ)) ∧
      (∀ (x : Site L) (σ' σ : Sector L N),
        compress N (sZ x) σ' σ + (if σ' = σ then (1 / 2 : ℂ) else 0) = hop ⊤ L N x x (e σ') (e σ)) ∧
      (∀ σ' σ : Sector L N,
        compress N (xyHamiltonian L) σ' σ + (if σ' = σ then (6 * N : ℂ) else 0) =
          hamiltonian ⊤ L N (e σ') (e σ)) :=
  ⟨h1_equiv L N, h1_occ, h1_hop, h1_sZ, h1_ham hL⟩

end BoseHubbard
