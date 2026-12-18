-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseHubbard.Defs.Routes
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A direct recursion on the exponential moment of a pair of path suffixes.
We order the visited sites by their last occurrence, so the argument also
applies to paths with loops. -/

open Finset
open scoped ENNReal

namespace BoseHubbard.Planar
noncomputable section
variable {V ι : Type*} [DecidableEq V]

def sites (g : ℕ → V) (N : ℕ) : Finset V := (Icc 0 N).image g

def lastTime (g : ℕ → V) (N : ℕ) (x : V) : ℕ :=
  Nat.findGreatest (fun n => g n = x) N

def afterSite (g : ℕ → V) (N : ℕ) (x : V) : Finset V :=
  (sites g N).filter (fun y => lastTime g N x < lastTime g N y)

lemma shell_crossing (d : V → V → ℕ) (diag : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (g : ℕ → V) (N : ℕ) (step : ∀ t, t < N → d (g t) (g (t + 1)) ≤ 1)
    (x : V) (hx : x ∈ sites g N) (r : ℕ) (hr : 0 < r) (hr' : r ≤ d x (g N)) :
    ∃ y ∈ afterSite g N x, d x y = r := by
  obtain ⟨t, ht, hxt⟩ := mem_image.mp hx
  have hz : g (lastTime g N x) = x := Nat.findGreatest_spec (P := fun n => g n = x) (mem_Icc.mp ht).2 hxt
  have hl : lastTime g N x ≤ N := Nat.findGreatest_le _
  have aux : ∀ n ≤ N, lastTime g N x ≤ n → r ≤ d x (g n) →
      ∃ y ∈ afterSite g N x, d x y = r := by
    intro n
    induction n with
    | zero =>
      intro _ h h'
      rw [← Nat.eq_zero_of_le_zero h, hz, diag] at h'
      omega
    | succ n ih =>
      intro hn h h'
      have hne : lastTime g N x ≠ n + 1 := by
        intro he
        rw [← he, hz, diag] at h'
        omega
      by_cases hd : r ≤ d x (g n)
      · exact ih (by omega) (by omega) hd
      · have htri := tri x (g n) (g (n + 1))
        have hstep := step n (by omega)
        have hm : n + 1 ≤ lastTime g N (g (n + 1)) := Nat.le_findGreatest hn rfl
        exact ⟨g (n+1), mem_filter.mpr
          ⟨mem_image.mpr ⟨n + 1, mem_Icc.mpr ⟨Nat.zero_le _, hn⟩, rfl⟩, by omega⟩, by omega⟩
  exact aux N le_rfl hl hr'

/-- The contribution of the first selected site is paid by the geometric series
on the common sites, ordered along just one of the two paths. -/
lemma geometric_budget (f : V → ℕ) (c : ℝ) (hc : 1 ≤ c) (F : Finset V) :
    (∑ y ∈ F, (c - 1) * c ^ (F.filter (fun z => f y < f z)).card) ≤ c ^ F.card - 1 := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with hF|hF
    · simp [hF]
    obtain ⟨x, hx, hmin⟩ := F.exists_min_image f hF
    rw [← F.add_sum_erase _ hx]
    have hmore : ∀ y ∈ F, F.filter (fun z => f y < f z) =
        (F.erase x).filter (fun z => f y < f z) := by
      intro y hy
      ext z
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hz, h⟩ => ⟨⟨fun he => (not_lt.mpr (hmin y hy)) (he ▸ h), hz⟩, h⟩,
        fun ⟨⟨_, hz⟩, h⟩ => ⟨hz, h⟩⟩
    have he := ih (F.erase x) (erase_ssubset hx)
    have hcard : F.card = (F.erase x).card + 1 := (card_erase_add_one hx).symm
    rw [sum_congr (s₂ := F.erase x) rfl
      (fun y hy => congrArg (fun t : Finset V => (c-1)*c^t.card)
        (hmore y (mem_of_mem_erase hy))), hmore x hx, hcard, pow_succ]
    have hp := pow_le_pow_right₀ hc (card_le_card (filter_subset (fun z => f x < f z) (F.erase x)))
    nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hc)]

def common (g : ι → ℕ → V) (N : ι → ℕ) (x : V) (i j : ι) : Finset V :=
  afterSite (g i) (N i) x ∩ afterSite (g j) (N j) x

lemma pair_budget (g : ι → ℕ → V) (N : ι → ℕ) (c : ℝ) (hc : 1 ≤ c)
    (x : V) (i j : ι) (U : Finset V) :
    (∑ y ∈ U with y ∈ common g N x i j, (c-1) * c ^ (common g N y i j).card)
        ≤ c ^ (common g N x i j).card := by
  let F := common g N x i j
  let f := lastTime (g i) (N i)
  calc
    _ ≤ ∑ y ∈ F, (c-1) * c ^ (common g N y i j).card :=
      sum_le_sum_of_subset_of_nonneg (fun y hy => (mem_filter.mp hy).2)
        (fun y _ _ => mul_nonneg (sub_nonneg.mpr hc) (pow_nonneg (by linarith) _))
    _ ≤ ∑ y ∈ F, (c-1) * c ^ (F.filter (fun z => f y < f z)).card := by
      apply sum_le_sum
      intro y hy
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hc)
      apply pow_le_pow_right₀ hc
      apply card_le_card
      intro z hz
      simp only [F, common, mem_inter, afterSite, mem_filter, f] at hy hz ⊢
      exact ⟨⟨⟨hz.1.1, hy.1.2.trans hz.1.2⟩, hz.2.1, hy.2.2.trans hz.2.2⟩, hz.1.2⟩
    _ ≤ c ^ F.card - 1 := geometric_budget f c hc F
    _ ≤ _ := sub_le_self _ zero_le_one

def subfamily (g : ι → ℕ → V) (N : ι → ℕ) (s : Finset ι) (x y : V) : Finset ι :=
  s.filter (fun i => y ∈ afterSite (g i) (N i) x)

def energy (g : ι → ℕ → V) (N : ι → ℕ) (p : ι → ℝ) (c : ℝ) (s : Finset ι) (x : V) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, p i * p j * c ^ (common g N x i j).card

lemma family_budget (g : ι → ℕ → V) (N : ι → ℕ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (c : ℝ) (hc : 1 ≤ c) (s : Finset ι) (x : V) (U : Finset V) :
    (∑ y ∈ U, (c - 1) * energy g N p c (subfamily g N s x y) y)
      ≤ energy g N p c s x := by
  have eq (y : V) :
      (c - 1) * energy g N p c (subfamily g N s x y) y =
        ∑ i ∈ s, ∑ j ∈ s, p i * p j *
          (if y ∈ common g N x i j then (c - 1) * c ^ (common g N y i j).card else 0) := by
    simp only [energy, subfamily, sum_filter, mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : y ∈ afterSite (g i) (N i) x
    · simp only [ite_eq_left hi, mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hj : y ∈ afterSite (g j) (N j) x <;> simp [common, hi, hj]
      ring
    · simp [common, hi]
  rw [sum_congr rfl (fun y _ => eq y), sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [← mul_sum, ← sum_filter]
  exact mul_le_mul_of_nonneg_left (pair_budget g N c hc x i j U) (mul_nonneg (hp i) (hp j))

lemma shell_gain (g : ι → ℕ → V) (N : ι → ℕ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (s : Finset ι) (x : V) (S : Finset V) (r : ℕ) (hr : 0 < r)
    (hcap : S.card ≤ 8*r)
    (hit : ∀ i ∈ s, ∃ y ∈ S, y ∈ afterSite (g i) (N i) x) :
    (1 / (8*(r : ℝ))) * (∑ i ∈ s, p i)^2 ≤
      ∑ y ∈ S, (∑ i ∈ subfamily g N s x y, p i)^2 := by
  have hmass : (∑ i ∈ s, p i) ≤ ∑ y ∈ S, ∑ i ∈ subfamily g N s x y, p i := by
    simp only [subfamily, sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro i hi
    obtain ⟨y, hy, hiy⟩ := hit i hi
    simpa only [ite_eq_left hiy] using single_le_sum
      (f := fun z => if z ∈ afterSite (g i) (N i) x then p i else 0)
      (fun z _ => ite_nonneg (hp i) le_rfl) hy
  rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 8*(r : ℝ))]
  refine (pow_le_pow_left₀ (sum_nonneg (fun i _ => hp i)) hmass 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap)
    (sum_nonneg (fun _ _ => sq_nonneg _))

def shellFactor (R : ℕ) (c : ℝ) : ℝ := (c - 1) * ∑ r ∈ Icc 1 R, 1 / (8 * (r : ℝ))

lemma suffix_bound (d : V → V → ℕ) (diag : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (shell : V → ℕ → Finset V)
    (mem : ∀ x r, 0 < r → ∀ y, y ∈ shell x r ↔ d x y = r)
    (cap : ∀ x r, 0 < r → (shell x r).card ≤ 8 * r)
    (g : ι → ℕ → V) (N : ι → ℕ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (b : V) (finish : ∀ i, g i (N i) = b)
    (step : ∀ i t, t < N i → d (g i t) (g i (t+1)) ≤ 1)
    (c : ℝ) (hc : 1 ≤ c) (R k : ℕ) (x : V) (s : Finset ι)
    (hx : ∀ i ∈ s, x ∈ sites (g i) (N i)) (hd : k * R ≤ d x b) :
    shellFactor R c ^ k * (∑ i ∈ s, p i)^2 ≤ energy g N p c s x := by
  have hpos : 0 ≤ c - 1 := sub_nonneg.mpr hc
  have hbase : 0 ≤ shellFactor R c :=
    mul_nonneg hpos (sum_nonneg (fun _ _ => by positivity))
  induction k generalizing s x with
  | zero =>
    rw [pow_zero, one_mul, sq, sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    exact le_mul_of_one_le_right (mul_nonneg (hp i) (hp j)) (one_le_pow₀ hc)
  | succ k ih =>
    rw [Nat.succ_mul] at hd
    have disj : (↑(Icc 1 R) : Set ℕ).PairwiseDisjoint (shell x) := by
      intro r hr t ht hrt
      apply disjoint_left.mpr
      intro y hyr hyt
      exact hrt (((mem x r (mem_Icc.mp hr).1 y).mp hyr).symm.trans
        ((mem x t (mem_Icc.mp ht).1 y).mp hyt))
    refine le_trans ?_ (family_budget g N p hp c hc s x ((Icc 1 R).biUnion (shell x)))
    rw [sum_biUnion disj, pow_succ]
    change shellFactor R c ^ k * ((c-1) * ∑ r ∈ Icc 1 R, 1 / (8*(r:ℝ))) *
        (∑ i ∈ s, p i)^2 ≤ _
    rw [mul_sum, mul_sum, sum_mul]
    apply sum_le_sum
    intro r hr
    obtain ⟨hrp, hrR⟩ := mem_Icc.mp hr
    have hit : ∀ i ∈ s, ∃ y ∈ shell x r, y ∈ afterSite (g i) (N i) x := by
      intro i hi
      obtain ⟨y, hy, he⟩ := shell_crossing d diag tri (g i) (N i) (step i) x
        (hx i hi) r hrp (by rw [finish]; omega)
      exact ⟨y, (mem x r hrp y).mpr he, hy⟩
    have hg := shell_gain g N p hp s x (shell x r) r hrp (cap x r hrp) hit
    calc
      _ = (c-1) * (shellFactor R c ^ k * (1 / (8*(r:ℝ)) * (∑ i ∈ s, p i)^2)) := by ring
      _ ≤ (c-1) * (shellFactor R c ^ k * ∑ y ∈ shell x r,
          (∑ i ∈ subfamily g N s x y, p i)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (pow_nonneg hbase k)) hpos
      _ ≤ _ := by
        rw [mul_sum, mul_sum]
        apply sum_le_sum
        intro y hy
        have hxy := (mem x r hrp y).mp hy
        have htri := tri x y b
        exact mul_le_mul_of_nonneg_left (ih y (subfamily g N s x y)
          (fun i hi => (mem_filter.mp (mem_filter.mp hi).2).1) (by omega)) hpos

lemma finite_bound (d : V → V → ℕ) (diag : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (shell : V → ℕ → Finset V)
    (mem : ∀ x r, 0 < r → ∀ y, y ∈ shell x r ↔ d x y = r)
    (cap : ∀ x r, 0 < r → (shell x r).card ≤ 8 * r)
    (g : ι → ℕ → V) (N : ι → ℕ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (a b : V) (start : ∀ i, g i 0 = a) (finish : ∀ i, g i (N i) = b)
    (step : ∀ i t, t < N i → d (g i t) (g i (t+1)) ≤ 1)
    (κ : ℝ) (hκ : 0 ≤ κ) (R k : ℕ) (hd : k * R ≤ d a b) (s : Finset ι) :
    shellFactor R (Real.exp κ) ^ k * (∑ i ∈ s, p i)^2 ≤
      ∑ i ∈ s, ∑ j ∈ s, p i * p j *
        Real.exp (κ * ((sites (g i) (N i) ∩ sites (g j) (N j)).card : ℝ)) := by
  have hc := Real.one_le_exp_iff.mpr hκ
  have ha : ∀ i ∈ s, a ∈ sites (g i) (N i) :=
    fun i _ => mem_image.mpr ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, start i⟩
  refine (suffix_bound d diag tri shell mem cap g N p hp b finish step
    (Real.exp κ) hc R k a s ha hd).trans ?_
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [mul_comm κ, Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc
    (card_le_card (inter_subset_inter (filter_subset _ _) (filter_subset _ _))))
    (mul_nonneg (hp i) (hp j))

open Filter Topology

/-- Approximate the two independent copies by a square of finite restrictions.
Only the lower bound needs to converge, even if the moment is infinite. -/
lemma extend_bound (p : ι → ℝ) (hsum : HasSum p 1)
    (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (A : ℝ)
    (h : ∀ s : Finset ι, A * (∑ i ∈ s, p i)^2 ≤ ∑ i ∈ s, ∑ j ∈ s, w i j) :
    ENNReal.ofReal A ≤ ∑' i, ∑' j, ENNReal.ofReal (w i j) := by
  have hlim : Tendsto (fun s : Finset ι => ∑ i ∈ s, p i) atTop (𝓝 1) := hsum
  have ht := ENNReal.tendsto_ofReal ((hlim.pow 2).const_mul A)
  rw [one_pow, mul_one] at ht
  apply le_of_tendsto' ht
  intro s
  refine (ENNReal.ofReal_le_ofReal (h s)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg (fun j _ => hw i j))]
  refine le_trans ?_ (ENNReal.sum_le_tsum s)
  apply sum_le_sum
  intro i _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hw i j)]
  exact ENNReal.sum_le_tsum s

lemma law_bound (d : V → V → ℕ) (diag : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (shell : V → ℕ → Finset V)
    (mem : ∀ x r, 0 < r → ∀ y, y ∈ shell x r ↔ d x y = r)
    (cap : ∀ x r, 0 < r → (shell x r).card ≤ 8 * r)
    (g : ι → ℕ → V) (N : ι → ℕ) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : HasSum p 1)
    (a b : V) (start : ∀ i, g i 0 = a) (finish : ∀ i, g i (N i) = b)
    (step : ∀ i t, t < N i → d (g i t) (g i (t+1)) ≤ 1)
    (κ : ℝ) (hκ : 0 ≤ κ) (R k : ℕ) (hd : k * R ≤ d a b) :
    ENNReal.ofReal (shellFactor R (Real.exp κ) ^ k) ≤
      ∑' i, ∑' j, ENNReal.ofReal (p i * p j *
        Real.exp (κ * ((sites (g i) (N i) ∩ sites (g j) (N j)).card : ℝ))) :=
  extend_bound p hsum _ (fun i j => mul_nonneg (mul_nonneg (hp i) (hp j))
    (Real.exp_pos _).le) _ (finite_bound d diag tri shell mem cap g N p hp a b start finish
      step κ hκ R k hd)

lemma factor_eq (R : ℕ) (c : ℝ) :
    shellFactor R c = (c - 1) * (harmonic R : ℝ) / 8 := by
  rw [shellFactor, harmonic_eq_sum_Icc, Rat.cast_sum, mul_div_assoc, sum_div]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [Rat.cast_inv, Rat.cast_natCast, one_div, mul_inv, div_eq_mul_inv, mul_comm]

lemma choose_radius (κ : ℝ) (hκ : 0 < κ) :
    ∃ R : ℕ, 0 < R ∧ 2 ≤ shellFactor R (Real.exp κ) := by
  have hc : 0 < Real.exp κ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hκ)
  let u := 16 / (Real.exp κ - 1)
  have hpos : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr (div_nonneg (by norm_num) hc.le)
  refine ⟨⌊Real.exp u⌋₊, Nat.floor_pos.mpr hpos, ?_⟩
  have h := log_le_harmonic_floor (Real.exp u) (Real.exp_pos _).le
  rw [Real.log_exp] at h
  have ha := (div_le_iff₀ hc).mp h
  rw [factor_eq]
  linarith

omit [DecidableEq V] in
lemma law_support (μ : PMF (List V)) :
    HasSum (fun i : μ.support => (μ i.val).toReal) 1 := by
  have h := ENNReal.hasSum_toReal μ.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe, ENNReal.toReal_one] at h
  have hs : Function.support (fun i => (μ i).toReal) ⊆ μ.support := by
    intro i hi
    apply (μ.mem_support_iff i).mpr
    exact fun he => hi (by simp [he])
  exact (hasSum_subtype_iff_of_support_subset hs).mpr h

lemma pmf_bound (d : V → V → ℕ) (diag : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (shell : V → ℕ → Finset V)
    (mem : ∀ x r, 0 < r → ∀ y, y ∈ shell x r ↔ d x y = r)
    (cap : ∀ x r, 0 < r → (shell x r).card ≤ 8 * r)
    (a b : V) (μ : PMF (List V)) (hμ : ∀ γ ∈ μ.support, IsRouteFor d a b γ)
    (κ : ℝ) (hκ : 0 < κ) (R k : ℕ) (hd : k * R ≤ d a b) :
    ENNReal.ofReal (((Real.exp κ - 1) * harmonicR R / 8) ^ k) ≤ encounterMoment μ κ := by
  let g := fun (i : μ.support) (t : ℕ) => (i.val[t]?).getD a
  let N := fun i : μ.support => i.val.length - 1
  have start (i : μ.support) : g i 0 = a := by
    simp only [g, ← List.head?_eq_getElem?, (hμ i.val i.property).1, Option.getD_some]
  have finish (i : μ.support) : g i (N i) = b := by
    simp only [g, N, ← List.getLast?_eq_getElem?, (hμ i.val i.property).2.1, Option.getD_some]
  have len (i : μ.support) : 0 < i.val.length :=
    (List.getElem?_eq_some_iff.mp (List.head?_eq_getElem?.symm.trans
      (hμ i.val i.property).1)).choose
  have step (i : μ.support) (t : ℕ) (ht : t < N i) : d (g i t) (g i (t+1)) ≤ 1 := by
    dsimp [N] at ht
    have ht' : t + 1 < i.val.length := by omega
    simp only [g, List.getElem?_eq_getElem ht', List.getElem?_eq_getElem
      (show t < i.val.length by omega), Option.getD_some]
    exact (hμ i.val i.property).2.2 t ht'
  have tr (i : μ.support) : sites (g i) (N i) = i.val.toFinset := by
    ext x
    rw [sites, mem_image, List.mem_toFinset, List.mem_iff_getElem]
    have hlen := len i
    simp only [mem_Icc, N, g]
    constructor
    · rintro ⟨t, ⟨_, ht⟩, he⟩
      have ht' : t < i.val.length := by omega
      exact ⟨t, ht', by simpa only [List.getElem?_eq_getElem ht', Option.getD_some] using he⟩
    · rintro ⟨t, ht, he⟩
      exact ⟨t, ⟨Nat.zero_le _, by omega⟩, by rw [List.getElem?_eq_getElem ht, Option.getD_some, he]⟩
  have hh := law_bound d diag tri shell mem cap g N
    (fun i : μ.support => (μ i.val).toReal) (fun _ => ENNReal.toReal_nonneg) (law_support μ)
    a b start finish step κ hκ.le R k hd
  have heq : (harmonic R : ℝ) = harmonicR R := by
    simp [harmonicR, harmonic_eq_sum_Icc]
  rw [factor_eq, heq] at hh
  refine hh.trans ?_
  let w := fun i j : List V => μ i * μ j * ENNReal.ofReal (Real.exp (κ * encounters i j))
  calc
    _ = ∑' i : μ.support, ∑' j : μ.support, w i.val j.val := by
      apply tsum_congr
      intro i
      apply tsum_congr
      intro j
      rw [tr, tr, ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top _),
        ENNReal.ofReal_toReal (μ.apply_ne_top _)]
      rfl
    _ = ∑' i : μ.support, ∑' j, w i.val j := by
      apply tsum_congr
      intro i
      apply tsum_subtype_eq_of_support_subset
      intro j hj
      exact (μ.mem_support_iff j).mpr fun he => hj (by simp [w, he])
    _ ≤ encounterMoment μ κ := by
      refine le_of_eq (tsum_subtype_eq_of_support_subset
        (s := μ.support) (f := fun i => ∑' j, w i j) ?_)
      intro i hi
      exact (μ.mem_support_iff i).mpr fun he => hi (by simp [w, he])

end
end BoseHubbard.Planar

namespace BoseHubbard.Planar

def square (r : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(r : ℤ)) r ×ˢ Icc (-(r : ℤ)) r

lemma mem_square (x : ℤ × ℤ) (r : ℕ) :
    x ∈ square r ↔ max x.1.natAbs x.2.natAbs ≤ r := by
  simp only [square, mem_product, mem_Icc]
  omega

lemma card_square (r : ℕ) : (square r).card = (2 * r + 1)^2 := by
  rw [square, card_product, Int.card_Icc, sq]
  congr 1 <;> omega

def boundary (r : ℕ) : Finset (ℤ × ℤ) := square r \ square (r-1)

lemma mem_boundary (r : ℕ) (hr : 0 < r) (x : ℤ × ℤ) :
    x ∈ boundary r ↔ max x.1.natAbs x.2.natAbs = r := by
  simp only [boundary, mem_sdiff, mem_square]
  omega

lemma card_boundary (r : ℕ) (hr : 0 < r) : (boundary r).card = 8*r := by
  have hsub : square (r-1) ⊆ square r := by
    intro x hx
    exact (mem_square x r).mpr (((mem_square x (r-1)).mp hx).trans (Nat.sub_le _ _))
  rw [boundary, card_sdiff_of_subset hsub, card_square, card_square]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  exact Nat.sub_eq_of_eq_add (by ring)

/-- Translate the boundary of an integer square to a given centre.
On a torus some images are closer than the original radius, so filter them out. -/
def shellOn {V : Type*} [DecidableEq V] (d : V → V → ℕ) (lift : V → ℤ × ℤ → V)
    (x : V) (r : ℕ) : Finset V :=
  ((boundary r).image (lift x)).filter (fun y => d x y = r)

lemma shellOn_cap {V : Type*} [DecidableEq V] (d : V → V → ℕ) (lift : V → ℤ × ℤ → V)
    (x : V) (r : ℕ) (hr : 0 < r) : (shellOn d lift x r).card ≤ 8*r :=
  (card_filter_le _ _).trans (card_image_le.trans (card_boundary r hr).le)

def intShift (x z : ℤ × ℤ) : ℤ × ℤ := (x.1 - z.1, x.2 - z.2)

lemma int_mem (x : ℤ × ℤ) (r : ℕ) (hr : 0 < r) (y : ℤ × ℤ) :
    y ∈ shellOn supDist intShift x r ↔ supDist x y = r := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  exact mem_image.mpr ⟨(x.1-y.1, x.2-y.2), (mem_boundary r hr _).mpr h,
    by simp [intShift]⟩

lemma int_tri (x y z : ℤ × ℤ) : supDist x z ≤ supDist x y + supDist y z := by
  simp only [supDist]
  omega

variable {m : ℕ} [NeZero m]

def torusShift (x : ZMod m × ZMod m) (z : ℤ × ℤ) : ZMod m × ZMod m :=
  (x.1 - z.1, x.2 - z.2)

lemma torus_mem (x : ZMod m × ZMod m) (r : ℕ) (hr : 0 < r) (y : ZMod m × ZMod m) :
    y ∈ shellOn torusSupDist torusShift x r ↔ torusSupDist x y = r := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  refine mem_image.mpr ⟨((x.1-y.1).valMinAbs, (x.2-y.2).valMinAbs),
    (mem_boundary r hr _).mpr ?_, by simp [torusShift]⟩
  simpa only [ZMod.valMinAbs_natAbs_eq_min, torusSupDist, cycAbs] using h

lemma cyc_tri (x y z : ZMod m) : cycAbs (x - z) ≤ cycAbs (x - y) + cycAbs (y - z) := by
  simp only [cycAbs, ← ZMod.valMinAbs_natAbs_eq_min]
  exact (show x - y + (y - z) = x - z by ring) ▸
    ((ZMod.natAbs_valMinAbs_add_le (x - y) (y - z)).trans (Int.natAbs_add_le _ _))

lemma torus_tri (x y z : ZMod m × ZMod m) :
    torusSupDist x z ≤ torusSupDist x y + torusSupDist y z := by
  have h₁ := cyc_tri x.1 y.1 z.1
  have h₂ := cyc_tri x.2 y.2 z.2
  simp only [torusSupDist]
  omega

end BoseHubbard.Planar

namespace BoseHubbard

open Planar

lemma two_pow_bound (R : ℕ) (c : ℝ) (h : 2 ≤ shellFactor R c) (k : ℕ) :
    (2 : ℝ≥0∞) ^ k ≤ ENNReal.ofReal (((c - 1) * harmonicR R / 8) ^ k) := by
  have heq : (harmonic R : ℝ) = harmonicR R := by
    simp [harmonicR, harmonic_eq_sum_Icc]
  rw [factor_eq, heq] at h
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) h k)

public section

theorem remark_2_1_proof (a b : ℤ × ℤ) (μ : PMF (List (ℤ × ℤ)))
    (hμ : ∀ γ ∈ μ.support, IsRouteFor supDist a b γ)
    (κ : ℝ) (hκ : 0 < κ) (R : ℕ) (hR : 1 ≤ R) (k : ℕ) (hk : k ≤ supDist a b / (2 * R)) :
    ENNReal.ofReal (((Real.exp κ - 1) * harmonicR R / 8) ^ k) ≤ encounterMoment μ κ := by
  apply pmf_bound supDist (fun x => by simp [supDist]) int_tri _
    int_mem (shellOn_cap _ _) a b μ hμ κ hκ R k
  exact (Nat.mul_le_mul_left k (show R ≤ 2 * R by omega)).trans
    ((Nat.le_div_iff_mul_le (by omega)).mp hk)

theorem remark_2_1_torus_proof (m : ℕ) [NeZero m] (a b : ZMod m × ZMod m)
    (μ : PMF (List (ZMod m × ZMod m)))
    (hμ : ∀ γ ∈ μ.support, IsRouteFor torusSupDist a b γ)
    (κ : ℝ) (hκ : 0 < κ) (R : ℕ) (hR : 1 ≤ R) (k : ℕ) (hk : k ≤ torusSupDist a b / (2 * R)) :
    ENNReal.ofReal (((Real.exp κ - 1) * harmonicR R / 8) ^ k) ≤ encounterMoment μ κ := by
  apply pmf_bound torusSupDist (fun x => by simp [torusSupDist, cycAbs]) torus_tri _
    torus_mem (shellOn_cap _ _) a b μ hμ κ hκ R k
  exact (Nat.mul_le_mul_left k (show R ≤ 2 * R by omega)).trans
    ((Nat.le_div_iff_mul_le (by omega)).mp hk)

theorem remark_2_1_exponential_proof (κ : ℝ) (hκ : 0 < κ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ (a b : ℤ × ℤ) (μ : PMF (List (ℤ × ℤ))),
      (∀ γ ∈ μ.support, IsRouteFor supDist a b γ) →
        (2 : ℝ≥0∞) ^ (supDist a b / (2 * R)) ≤ encounterMoment μ κ := by
  obtain ⟨R, hR, h⟩ := choose_radius κ hκ
  refine ⟨R, hR, ?_⟩
  intro a b μ hμ
  exact (two_pow_bound R (Real.exp κ) h _).trans
    (remark_2_1_proof a b μ hμ κ hκ R hR _ le_rfl)

theorem remark_2_1_exponential_torus_proof (κ : ℝ) (hκ : 0 < κ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ (m : ℕ) [NeZero m] (a b : ZMod m × ZMod m)
      (μ : PMF (List (ZMod m × ZMod m))),
      (∀ γ ∈ μ.support, IsRouteFor torusSupDist a b γ) →
        (2 : ℝ≥0∞) ^ (torusSupDist a b / (2 * R)) ≤ encounterMoment μ κ := by
  obtain ⟨R, hR, h⟩ := choose_radius κ hκ
  refine ⟨R, hR, ?_⟩
  intro m _ a b μ hμ
  exact (two_pow_bound R (Real.exp κ) h _).trans
    (remark_2_1_torus_proof m a b μ hμ κ hκ R hR _ le_rfl)

end
end BoseHubbard
