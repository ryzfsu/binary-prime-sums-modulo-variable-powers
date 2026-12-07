/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

namespace BinaryPrimeSums.LangTorsor.BombieriAuxiliary

open Polynomial
open scoped BigOperators

/-- A `WithBot ℕ`-valued degree-style valuation on a commutative ring `R`:
`val 0 = ⊥`, `val 1 = 0`, subadditive under `+`, and multiplicative (`val (x * y) = val x + val y`). -/
structure WeightedValuation (R : Type*) [CommRing R] where
  val : R → WithBot ℕ
  val_zero : val 0 = ⊥
  val_eq_bot_iff : ∀ x, val x = ⊥ ↔ x = 0
  val_one : val 1 = 0
  val_add_le : ∀ x y, val (x + y) ≤ max (val x) (val y)
  val_mul : ∀ x y, val (x * y) = val x + val y

namespace WeightedValuation

variable {R : Type*} [CommRing R]

theorem val_neg_one (v : WeightedValuation R) : v.val (-1) = 0 := by
  have h : v.val (-1) + v.val (-1) = 0 := by
    rw [← v.val_mul, neg_one_mul, neg_neg, v.val_one]
  cases hx : v.val (-1) with
  | bot => simp [hx] at h
  | coe a =>
    rw [hx, ← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_inj] at h
    have ha : a = 0 := by omega
    simp [ha]

theorem val_neg (v : WeightedValuation R) (x : R) : v.val (-x) = v.val x := by
  rw [← neg_one_mul, v.val_mul, v.val_neg_one, zero_add]

theorem val_sub_le (v : WeightedValuation R) (x y : R) :
    v.val (x - y) ≤ max (v.val x) (v.val y) := by
  rw [sub_eq_add_neg]
  simpa [v.val_neg] using v.val_add_le x (-y)

theorem val_pow (v : WeightedValuation R) (x : R) (n : ℕ) :
    v.val (x ^ n) = n • v.val x := by
  induction n with
  | zero => simp [v.val_one]
  | succ n ih => rw [pow_succ, v.val_mul, ih, succ_nsmul]

theorem val_pow_coe (v : WeightedValuation R) {x : R} {w : ℕ}
    (hx : v.val x = ↑w) (n : ℕ) :
    v.val (x ^ n) = ↑(n * w) := by
  induction n with
  | zero => simp [v.val_one]
  | succ n ih =>
    simp only [pow_succ, v.val_mul, ih, hx, Nat.succ_mul]
    exact (WithBot.coe_add (n * w) w).symm

theorem val_add_eq_left_of_lt (v : WeightedValuation R) {x y : R}
    (h : v.val y < v.val x) : v.val (x + y) = v.val x := by
  refine le_antisymm ((v.val_add_le x y).trans (max_le le_rfl h.le)) ?_
  by_contra hlt
  push Not at hlt
  have hle : v.val x ≤ max (v.val (x + y)) (v.val (-y)) := by
    calc
      v.val x = v.val ((x + y) + (-y)) := by simp
      _ ≤ max (v.val (x + y)) (v.val (-y)) := v.val_add_le _ _
  rw [v.val_neg] at hle
  exact not_le_of_gt (max_lt hlt h) hle

theorem val_finset_sum_le (v : WeightedValuation R) {ι : Type*}
    (s : Finset ι) (f : ι → R) :
    v.val (∑ i ∈ s, f i) ≤ s.sup (fun i => v.val (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.val_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (v.val_add_le _ _).trans (max_le le_sup_left (ih.trans le_sup_right))

/-- Ultrametric unique-maximum principle: if `i₀ ∈ s` strictly dominates all other terms
in `v.val`, then `v.val (∑ i ∈ s, f i) = v.val (f i₀)`. -/
theorem val_finset_sum_eq_of_unique_max (v : WeightedValuation R) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → R) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hmax : ∀ i ∈ s, i ≠ i₀ → v.val (f i) < v.val (f i₀)) :
    v.val (∑ i ∈ s, f i) = v.val (f i₀) := by
  by_cases h0 : v.val (f i₀) = ⊥
  · have hother : ∀ i ∈ s.erase i₀, f i = 0 := by
      intro i hi
      have hlt : v.val (f i) < ⊥ :=
        by simpa only [h0] using hmax i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
      exact (v.val_eq_bot_iff _).mp (le_bot_iff.mp hlt.le)
    rw [← Finset.add_sum_erase s f hi₀, Finset.sum_eq_zero hother, add_zero]
  · rw [← Finset.add_sum_erase s f hi₀]
    refine v.val_add_eq_left_of_lt ?_
    refine (v.val_finset_sum_le (s.erase i₀) f).trans_lt ?_
    rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr h0)]
    intro i hi
    exact hmax i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)

end WeightedValuation


/-- **Opus Lemmas C2–C3 (Auxiliary Element Existence & Nonvanishing)**:
Given a `K`-algebra `O` (`[Field K]`) with `v : WeightedValuation O`, `A < S`, finite index sets
`I J T : Finset ι` with `T.card < I.card * J.card`, monomials `mu : ι → O` with injective
weights `wt : ι → ℕ` (`wt i ≤ A` on `I`, `wt j ≤ B` on `J`), and a `K`-linear twist
`twist : O →ₗ[K] O` sending `(mu i)^S * twist (mu j)` into `span_K {mu t | t ∈ T}`,
there exists `c : (ι × ι) → K` with `∑ c_p • (mu p.1^S * twist (mu p.2)) = 0`,
`y := ∑ c_p • (mu p.1 * mu p.2^S) ≠ 0`, and `v.val y ≤ ↑(A + S * B)`. -/
theorem bombieri_C2_C3_abstract {K O ι : Type*} [Field K] [CommRing O] [Nontrivial O]
    [Algebra K O] [DecidableEq ι]
    (v : WeightedValuation O) (A B S : ℕ) (hAS : A < S)
    (I J T : Finset ι) (hcard : T.card < I.card * J.card)
    (mu : ι → O) (wt : ι → ℕ)
    (hmu : ∀ i : ι, v.val (mu i) = ↑(wt i))
    (hI : ∀ i ∈ I, wt i ≤ A)
    (hJ : ∀ j ∈ J, wt j ≤ B)
    (hwt_inj : Function.Injective wt)
    (twist : O →ₗ[K] O)
    (hspan : ∀ i ∈ I, ∀ j ∈ J, ∃ coeff : ι → K,
      (mu i) ^ S * twist (mu j) = ∑ t ∈ T, coeff t • mu t) :
    ∃ c : (ι × ι) → K,
      (∑ p ∈ I ×ˢ J, c p • ((mu p.1) ^ S * twist (mu p.2))) = 0 ∧
      (∑ p ∈ I ×ˢ J, c p • (mu p.1 * (mu p.2) ^ S)) ≠ 0 ∧
      v.val (∑ p ∈ I ×ˢ J, c p • (mu p.1 * (mu p.2) ^ S)) ≤ ↑(A + S * B) := by
  classical
  have hval_smul : ∀ (a : K) (x : O), a ≠ 0 → v.val (a • x) = v.val x := by
    intro a x ha
    rw [Algebra.smul_def, v.val_mul]
    have h1 : v.val (algebraMap K O a) + v.val (algebraMap K O a⁻¹) = 0 := by
      rw [← v.val_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, v.val_one]
    have ha0 : v.val (algebraMap K O a) = 0 := by
      cases hx : v.val (algebraMap K O a) with
      | bot => simp [hx] at h1
      | coe n1 =>
        cases hy : v.val (algebraMap K O a⁻¹) with
        | bot => simp [hx, hy] at h1
        | coe n2 =>
          rw [hx, hy, ← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_inj] at h1
          have : n1 = 0 := by omega
          simp [this]
    rw [ha0, zero_add]
  choose coeff hcoeff using fun (p : ↑(I ×ˢ J)) =>
    hspan p.1.1 (Finset.mem_product.mp p.2).1 p.1.2 (Finset.mem_product.mp p.2).2
  let L : (↑(I ×ˢ J) → K) →ₗ[K] (↑T → K) :=
    { toFun := fun c t => ∑ p : ↑(I ×ˢ J), c p * coeff p t.1
      map_add' := fun c₁ c₂ => by ext t; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext t; simp [Finset.mul_sum, mul_assoc] }
  have hfin_lt : Fintype.card (↑T) < Fintype.card (↑(I ×ˢ J)) := by
    simpa [Fintype.card_coe, Finset.card_product] using hcard
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank K (↑(I ×ˢ J) → K) = Fintype.card (↑(I ×ˢ J)) := Module.finrank_pi K
  have hcod : Module.finrank K (↑T → K) = Fintype.card (↑T) := Module.finrank_pi K
  have hrange : Module.finrank K (LinearMap.range L) ≤ Fintype.card (↑T) := by
    rw [← hcod]
    exact Submodule.finrank_le (LinearMap.range L)
  have hker_pos : 0 < Module.finrank K (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let c : (ι × ι) → K := fun p => if hp : p ∈ I ×ˢ J then c₀ ⟨p, hp⟩ else 0
  have hc_ker : (∑ p ∈ I ×ˢ J, c p • ((mu p.1) ^ S * twist (mu p.2))) = 0 := by
    have hL0 : L c₀ = 0 := LinearMap.mem_ker.mp hc₀_mem
    calc
      ∑ p ∈ I ×ˢ J, c p • ((mu p.1) ^ S * twist (mu p.2))
          = ∑ p : ↑(I ×ˢ J), c₀ p • ((mu p.1.1) ^ S * twist (mu p.1.2)) := by
        rw [← Finset.sum_coe_sort (I ×ˢ J)]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [c, dite_eq_left p.2]
      _ = ∑ p : ↑(I ×ˢ J), c₀ p • ∑ t ∈ T, coeff p t • mu t := by
        refine Finset.sum_congr rfl fun p _ => by rw [hcoeff p]
      _ = ∑ t ∈ T, (∑ p : ↑(I ×ˢ J), c₀ p * coeff p t) • mu t := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
      _ = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hLt : (L c₀) ⟨t, ht⟩ = 0 := congrFun hL0 ⟨t, ht⟩
        change (∑ p : ↑(I ×ˢ J), c₀ p * coeff p t) = 0 at hLt
        rw [hLt, zero_smul]
  let supp := (I ×ˢ J).filter (fun p => c p ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    have hex : ∃ p : ↑(I ×ˢ J), c₀ p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc₀_ne (funext hall)
    obtain ⟨⟨p, hp⟩, hcp⟩ := hex
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, by simpa only [c, dite_eq_left hp] using hcp⟩⟩
  have hterm_val : ∀ p ∈ supp,
      v.val (c p • (mu p.1 * (mu p.2) ^ S)) = ↑(wt p.1 + S * wt p.2) := by
    intro p hp
    have hcp : c p ≠ 0 := (Finset.mem_filter.mp hp).2
    rw [hval_smul (c p) _ hcp, v.val_mul, v.val_pow_coe (hmu p.2) S, hmu p.1]
    exact (WithBot.coe_add (wt p.1) (S * wt p.2)).symm
  obtain ⟨p₀, hp₀, hp₀_max⟩ :=
    Finset.exists_mem_eq_sup supp hsupp_ne (fun p => v.val (c p • (mu p.1 * (mu p.2) ^ S)))
  have hunique : ∀ p ∈ supp, p ≠ p₀ →
      v.val (c p • (mu p.1 * (mu p.2) ^ S)) < v.val (c p₀ • (mu p₀.1 * (mu p₀.2) ^ S)) := by
    intro p hp hne
    have hle : v.val (c p • (mu p.1 * (mu p.2) ^ S)) ≤
        v.val (c p₀ • (mu p₀.1 * (mu p₀.2) ^ S)) := by
      rw [← hp₀_max]
      exact Finset.le_sup (f := fun p => v.val (c p • (mu p.1 * (mu p.2) ^ S))) hp
    refine lt_of_le_of_ne hle fun heq => ?_
    rw [hterm_val p hp, hterm_val p₀ hp₀] at heq
    have hweights := WithBot.coe_inj.mp heq
    have hp_mem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hp₀_mem := Finset.mem_product.mp (Finset.mem_filter.mp hp₀).1
    have h1 : wt p.1 < S := (hI p.1 hp_mem.1).trans_lt hAS
    have h2 : wt p₀.1 < S := (hI p₀.1 hp₀_mem.1).trans_lt hAS
    have hmod : wt p.1 = wt p₀.1 := by
      have hc' := congrArg (· % S) hweights
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hc'
    have hw1 : p.1 = p₀.1 := hwt_inj hmod
    have hw2 : wt p.2 = wt p₀.2 := by
      have hS0 : 0 < S := by omega
      rw [hw1] at hweights
      exact Nat.eq_of_mul_eq_mul_left hS0 (Nat.add_left_cancel hweights)
    exact hne (Prod.ext hw1 (hwt_inj hw2))
  have hy_eq : ∑ p ∈ I ×ˢ J, c p • (mu p.1 * (mu p.2) ^ S) =
      ∑ p ∈ supp, c p • (mu p.1 * (mu p.2) ^ S) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (I ×ˢ J) (fun p => c p ≠ 0)
      (fun p => c p • (mu p.1 * (mu p.2) ^ S))).symm
    have h0 : ∑ p ∈ (I ×ˢ J).filter (fun p => ¬ c p ≠ 0), c p • (mu p.1 * (mu p.2) ^ S) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp [not_not.mp (Finset.mem_filter.mp hp).2]
    rw [h0, add_zero] at hsplit
    exact hsplit
  have hval_y : v.val (∑ p ∈ I ×ˢ J, c p • (mu p.1 * (mu p.2) ^ S)) =
      ↑(wt p₀.1 + S * wt p₀.2) := by
    rw [hy_eq]
    rw [v.val_finset_sum_eq_of_unique_max supp _ hp₀ hunique, hterm_val p₀ hp₀]
  have hy_ne : (∑ p ∈ I ×ˢ J, c p • (mu p.1 * (mu p.2) ^ S)) ≠ 0 := by
    intro h0
    rw [h0, v.val_zero] at hval_y
    exact WithBot.bot_ne_coe hval_y
  have hy_deg : v.val (∑ p ∈ I ×ˢ J, c p • (mu p.1 * (mu p.2) ^ S)) ≤ ↑(A + S * B) := by
    rw [hval_y]
    apply WithBot.coe_le_coe.mpr
    have hp₀_mem := Finset.mem_product.mp (Finset.mem_filter.mp hp₀).1
    have h1 := hI p₀.1 hp₀_mem.1
    have h2 := hJ p₀.2 hp₀_mem.2
    nlinarith
  exact ⟨c, hc_ker, hy_ne, hy_deg⟩


#print axioms bombieri_C2_C3_abstract

end BinaryPrimeSums.LangTorsor.BombieriAuxiliary
