/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

/-!
# Weighted degree in an adjoined root algebra

Establishes the multiplicative bound for the weighted degree associated to
the monic polynomial `X ^ e - C c - ∑ b : Fin e, C (r b) * X ^ b.val`.
-/

@[expose] public section

namespace BinaryPrimeSums.LangBombieri

open Polynomial
open scoped BigOperators

private theorem wb_add (a b : ℕ) : (a : WithBot ℕ) + (b : WithBot ℕ) = ↑(a + b) := rfl

/-- Additive `WithBot ℕ`-valued degree-style function with `val_mul : val (x * y) = val x + val y`. -/
structure WeightedDeg (R : Type*) [CommRing R] where
  val : R → WithBot ℕ
  val_zero : val 0 = ⊥
  val_eq_bot_iff : ∀ x, val x = ⊥ ↔ x = 0
  val_one : val 1 = 0
  val_add_le : ∀ x y, val (x + y) ≤ max (val x) (val y)
  val_mul : ∀ x y, val (x * y) = val x + val y

namespace WeightedDeg

variable {R : Type*} [CommRing R]

theorem val_neg_one (v : WeightedDeg R) : v.val (-1) = 0 := by
  have h : v.val (-1) + v.val (-1) = 0 := by
    rw [← v.val_mul, neg_one_mul, neg_neg, v.val_one]
  cases hx : v.val (-1) with
  | bot => simp [hx] at h
  | coe a =>
    rw [hx] at h
    change (a : WithBot ℕ) + (a : WithBot ℕ) = (0 : WithBot ℕ) at h
    have hn : a + a = 0 := WithBot.coe_injective h
    have ha : a = 0 := by omega
    simp [ha]

theorem val_neg (v : WeightedDeg R) (x : R) : v.val (-x) = v.val x := by
  rw [← neg_one_mul, v.val_mul, v.val_neg_one, zero_add]

theorem val_pow (v : WeightedDeg R) (x : R) (n : ℕ) :
    v.val (x ^ n) = n • v.val x := by
  induction n with
  | zero => simp [v.val_one]
  | succ n ih => rw [pow_succ, v.val_mul, ih, succ_nsmul]

theorem val_pow_coe (v : WeightedDeg R) {x : R} {w : ℕ}
    (hx : v.val x = ↑w) (n : ℕ) :
    v.val (x ^ n) = ↑(n * w) := by
  induction n with
  | zero => simp [v.val_one]
  | succ n ih =>
    rw [pow_succ, v.val_mul, ih, hx, wb_add]
    exact congrArg (fun n : ℕ => (n : WithBot ℕ)) (by ring)

theorem isDomain [Nontrivial R] (v : WeightedDeg R) : IsDomain R := by
  have : NoZeroDivisors R := by
    refine ⟨fun {x y} hxy => ?_⟩
    have hv : v.val x + v.val y = ⊥ := by rw [← v.val_mul, hxy, v.val_zero]
    rw [WithBot.add_eq_bot] at hv
    rcases hv with hx | hy
    · exact Or.inl ((v.val_eq_bot_iff x).mp hx)
    · exact Or.inr ((v.val_eq_bot_iff y).mp hy)
  exact NoZeroDivisors.to_isDomain R

end WeightedDeg

section SubadditiveHelpers

private theorem sub_add_eq_left_of_lt {A : Type*} [AddCommGroup A]
    (f : A → WithBot ℕ) (hadd : ∀ x y, f (x + y) ≤ max (f x) (f y))
    (hneg : ∀ x, f (-x) = f x) {x y : A} (h : f y < f x) :
    f (x + y) = f x := by
  refine le_antisymm ((hadd x y).trans (max_le le_rfl h.le)) ?_
  by_contra hlt
  push Not at hlt
  have hle : f x ≤ max (f (x + y)) (f (-y)) := by
    calc
      f x = f ((x + y) + (-y)) := by simp
      _ ≤ max (f (x + y)) (f (-y)) := hadd _ _
  rw [hneg] at hle
  exact not_le_of_gt (max_lt hlt h) hle

private theorem sub_finset_sum_le {A ι : Type*} [AddCommGroup A]
    (f : A → WithBot ℕ) (h0 : f 0 = ⊥) (hadd : ∀ x y, f (x + y) ≤ max (f x) (f y))
    (s : Finset ι) (g : ι → A) :
    f (∑ i ∈ s, g i) ≤ s.sup (fun i => f (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (hadd _ _).trans (max_le le_sup_left (ih.trans le_sup_right))

private theorem sub_finset_sum_eq_of_unique_max {A ι : Type*} [AddCommGroup A] [DecidableEq ι]
    (f : A → WithBot ℕ) (h0 : f 0 = ⊥) (hbot : ∀ x, f x = ⊥ → x = 0)
    (hadd : ∀ x y, f (x + y) ≤ max (f x) (f y)) (hneg : ∀ x, f (-x) = f x)
    (s : Finset ι) (g : ι → A) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hmax : ∀ i ∈ s, i ≠ i₀ → f (g i) < f (g i₀)) :
    f (∑ i ∈ s, g i) = f (g i₀) := by
  by_cases hbot0 : f (g i₀) = ⊥
  · have hother : ∀ i ∈ s.erase i₀, g i = 0 := by
      intro i hi
      have hlt : f (g i) < ⊥ :=
        hbot0 ▸ hmax i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
      exact hbot _ (le_bot_iff.mp hlt.le)
    rw [← Finset.add_sum_erase s g hi₀, Finset.sum_eq_zero hother, add_zero]
  · rw [← Finset.add_sum_erase s g hi₀]
    refine sub_add_eq_left_of_lt f hadd hneg ?_
    refine (sub_finset_sum_le f h0 hadd (s.erase i₀) g).trans_lt ?_
    rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr hbot0)]
    exact fun i hi => hmax i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)

end SubadditiveHelpers

section GeneralWeightedAdjoin

/-- General step polynomial `X ^ e - C c - ∑ b : Fin e, C (r b) * X ^ b.val`. -/
noncomputable def generalStepPoly {R : Type*} [CommRing R] (e : ℕ) (c : R) (r : Fin e → R) :
    R[X] :=
  X ^ e - C c - ∑ b : Fin e, C (r b) * X ^ b.val

private theorem natDegree_finset_sum_lt {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R[X]) {B : ℕ} (hB : 0 < B)
    (h : ∀ i ∈ s, (f i).natDegree < B) :
    (∑ i ∈ s, f i).natDegree < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (natDegree_add_le _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem generalTail_natDegree_lt {R : Type*} [CommRing R] [Nontrivial R]
    {e : ℕ} (he : 1 ≤ e) (c : R) (r : Fin e → R) :
    (C c + ∑ b : Fin e, C (r b) * X ^ b.val).natDegree < e := by
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · rw [natDegree_C]; omega
  · refine natDegree_finset_sum_lt Finset.univ _ (by omega) fun b _ => ?_
    have h1 : (C (r b) * X ^ b.val).natDegree ≤ (C (r b)).natDegree + (X ^ b.val : R[X]).natDegree :=
      natDegree_mul_le
    have h2 : (C (r b)).natDegree = 0 := natDegree_C _
    have h3 : (X ^ b.val : R[X]).natDegree ≤ b.val := natDegree_X_pow_le _
    omega

theorem generalStepPoly_monic {R : Type*} [CommRing R] [Nontrivial R]
    {e : ℕ} (he : 1 ≤ e) (c : R) (r : Fin e → R) :
    (generalStepPoly e c r).Monic := by
  unfold generalStepPoly
  rw [sub_sub]
  have hlt : (C c + ∑ b : Fin e, C (r b) * X ^ b.val).degree < ↑e :=
    Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (generalTail_natDegree_lt he c r))
  exact monic_X_pow_sub hlt

theorem generalStepPoly_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    {e : ℕ} (he : 1 ≤ e) (c : R) (r : Fin e → R) :
    (generalStepPoly e c r).natDegree = e := by
  unfold generalStepPoly
  rw [sub_sub]
  have hlt : (C c + ∑ b : Fin e, C (r b) * X ^ b.val).natDegree < (X ^ e : R[X]).natDegree := by
    rw [natDegree_X_pow]
    exact generalTail_natDegree_lt he c r
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private noncomputable def stepBasis {R : Type*} [CommRing R] [Nontrivial R]
    {e : ℕ} (he : 1 ≤ e) (c : R) (r : Fin e → R) :=
  (AdjoinRoot.powerBasis' (generalStepPoly_monic he c r)).basis.reindex
    (finCongr (generalStepPoly_natDegree he c r))

private theorem stepBasis_apply {R : Type*} [CommRing R] [Nontrivial R]
    {e : ℕ} (he : 1 ≤ e) (c : R) (r : Fin e → R) (i : Fin e) :
    stepBasis he c r i = AdjoinRoot.root (generalStepPoly e c r) ^ i.val := by
  rw [stepBasis, Module.Basis.reindex_apply,
    (AdjoinRoot.powerBasis' (generalStepPoly_monic he c r)).basis_eq_pow]
  rfl

private noncomputable def stepVal {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) {e : ℕ} (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R)
    (x : AdjoinRoot (generalStepPoly e c r)) : WithBot ℕ :=
  Finset.univ.sup (fun i : Fin e => v.val ((stepBasis he c r).repr x i) + ↑(i.val * ω))

private theorem stepVal_le_of_coord {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) {e : ℕ} (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R)
    (x : AdjoinRoot (generalStepPoly e c r)) (i : Fin e) :
    v.val ((stepBasis he c r).repr x i) + ↑(i.val * ω) ≤ stepVal v he ω c r x :=
  Finset.le_sup (f := fun j : Fin e => v.val ((stepBasis he c r).repr x j) + ↑(j.val * ω))
    (Finset.mem_univ i)

private theorem stepVal_zero {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) {e : ℕ} (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R) :
    stepVal v he ω c r 0 = ⊥ :=
  le_bot_iff.mp (Finset.sup_le fun i _ => by simp [v.val_zero])

private theorem stepVal_eq_bot_iff {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) {e : ℕ} (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R)
    (x : AdjoinRoot (generalStepPoly e c r)) :
    stepVal v he ω c r x = ⊥ ↔ x = 0 := by
  constructor
  · intro hx
    apply (stepBasis he c r).repr.injective
    ext i
    have hi : v.val ((stepBasis he c r).repr x i) + ↑(i.val * ω) ≤ ⊥ :=
      hx ▸ stepVal_le_of_coord v he ω c r x i
    have hbot : v.val ((stepBasis he c r).repr x i) + ↑(i.val * ω) = ⊥ := le_bot_iff.mp hi
    rw [WithBot.add_eq_bot] at hbot
    rcases hbot with h1 | h2
    · simpa using (v.val_eq_bot_iff _).mp h1
    · change (↑(i.val * ω) : WithBot ℕ) = ⊥ at h2
      exact (WithBot.coe_ne_bot h2).elim
  · rintro rfl; exact stepVal_zero v he ω c r

private theorem stepVal_add_le {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) {e : ℕ} (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R)
    (x y : AdjoinRoot (generalStepPoly e c r)) :
    stepVal v he ω c r (x + y) ≤ max (stepVal v he ω c r x) (stepVal v he ω c r y) := by
  refine Finset.sup_le fun i _ => ?_
  rw [map_add, Finsupp.coe_add, Pi.add_apply]
  rcases le_max_iff.mp (v.val_add_le ((stepBasis he c r).repr x i) ((stepBasis he c r).repr y i)) with
    hx | hy
  · exact le_max_of_le_left ((add_le_add hx le_rfl).trans (stepVal_le_of_coord v he ω c r x i))
  · exact le_max_of_le_right ((add_le_add hy le_rfl).trans (stepVal_le_of_coord v he ω c r y i))

private theorem stepVal_neg {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) {e : ℕ} (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R)
    (x : AdjoinRoot (generalStepPoly e c r)) :
    stepVal v he ω c r (-x) = stepVal v he ω c r x := by
  simp only [stepVal, map_neg, Finsupp.coe_neg, Pi.neg_apply, v.val_neg]

private theorem stepVal_smul_eq {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) {e : ℕ} (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R)
    (a : R) (i : Fin e) :
    stepVal v he ω c r (a • AdjoinRoot.root (generalStepPoly e c r) ^ i.val) =
      v.val a + ↑(i.val * ω) := by
  classical
  rw [← stepBasis_apply he c r i]
  have hrepr : (stepBasis he c r).repr (a • stepBasis he c r i) = Finsupp.single i a := by
    rw [map_smul, (stepBasis he c r).repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j _ => ?_
    rw [hrepr]
    by_cases hj : i = j
    · subst hj; simp
    · simp [Finsupp.single_apply, hj, v.val_zero]
  · refine le_trans ?_ (stepVal_le_of_coord v he ω c r (a • stepBasis he c r i) i)
    rw [hrepr, Finsupp.single_eq_same]

private theorem stepVal_smul_le {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) {e : ℕ} (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R)
    (a : R) (x : AdjoinRoot (generalStepPoly e c r)) :
    stepVal v he ω c r (a • x) ≤ v.val a + stepVal v he ω c r x := by
  refine Finset.sup_le fun i _ => ?_
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, v.val_mul, add_assoc]
  exact add_le_add le_rfl (stepVal_le_of_coord v he ω c r x i)

private theorem stepVal_one {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) {e : ℕ} (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R) :
    stepVal v he ω c r 1 = 0 := by
  have h1 : (1 : AdjoinRoot (generalStepPoly e c r)) =
      (1 : R) • AdjoinRoot.root (generalStepPoly e c r) ^ (⟨0, he⟩ : Fin e).val := by simp
  rw [h1, stepVal_smul_eq, v.val_one]
  simp

private theorem stepRoot_pow_e {R : Type*} [CommRing R]
    (e : ℕ) (c : R) (r : Fin e → R) :
    AdjoinRoot.root (generalStepPoly e c r) ^ e =
      c • (1 : AdjoinRoot (generalStepPoly e c r)) +
        ∑ i : Fin e, r i • AdjoinRoot.root (generalStepPoly e c r) ^ i.val := by
  have heval : aeval (AdjoinRoot.root (generalStepPoly e c r)) (generalStepPoly e c r) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  conv_lhs at heval => arg 2; unfold generalStepPoly
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul] at heval
  linear_combination heval

private theorem stepVal_root_pow_le {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) {e : ℕ} (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R)
    (hc : v.val c = ↑(e * ω))
    (hr : ∀ b : Fin e, v.val (r b) + ↑(b.val * ω) < ↑(e * ω)) :
    ∀ k : ℕ, stepVal v he ω c r (AdjoinRoot.root (generalStepPoly e c r) ^ k) ≤ ↑(k * ω) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < e
    · have h1 : AdjoinRoot.root (generalStepPoly e c r) ^ k =
          (1 : R) • AdjoinRoot.root (generalStepPoly e c r) ^ (⟨k, hk⟩ : Fin e).val := by simp
      rw [h1, stepVal_smul_eq, v.val_one, zero_add]
    · have hle : e ≤ k := le_of_not_gt hk
      let t : ℕ := k - e
      have hk_eq : k = e + t := (Nat.add_sub_of_le hle).symm
      rw [hk_eq, pow_add, stepRoot_pow_e, add_mul, Finset.sum_mul, Algebra.smul_mul_assoc, one_mul]
      refine (stepVal_add_le v he ω c r _ _).trans (max_le ?_ ?_)
      · have ht_lt : t < k := by omega
        calc
          stepVal v he ω c r (c • AdjoinRoot.root (generalStepPoly e c r) ^ t)
              ≤ v.val c + stepVal v he ω c r (AdjoinRoot.root (generalStepPoly e c r) ^ t) :=
            stepVal_smul_le v he ω c r c _
          _ ≤ ↑(e * ω) + ↑(t * ω) := add_le_add hc.le (ih t ht_lt)
          _ = ↑((e + t) * ω) := by rw [wb_add, add_mul]
      · refine (sub_finset_sum_le (stepVal v he ω c r) (stepVal_zero v he ω c r)
          (stepVal_add_le v he ω c r) Finset.univ _).trans ?_
        refine Finset.sup_le fun i _ => ?_
        have hit_lt : i.val + t < k := by omega
        have hpow :
            (r i • AdjoinRoot.root (generalStepPoly e c r) ^ i.val) *
                AdjoinRoot.root (generalStepPoly e c r) ^ t =
              r i • AdjoinRoot.root (generalStepPoly e c r) ^ (i.val + t) := by
          rw [Algebra.smul_mul_assoc, pow_add]
        rw [hpow]
        calc
          stepVal v he ω c r (r i • AdjoinRoot.root (generalStepPoly e c r) ^ (i.val + t))
              ≤ v.val (r i) + stepVal v he ω c r (AdjoinRoot.root (generalStepPoly e c r) ^ (i.val + t)) :=
            stepVal_smul_le v he ω c r _ _
          _ ≤ v.val (r i) + ↑((i.val + t) * ω) := add_le_add le_rfl (ih (i.val + t) hit_lt)
          _ = (v.val (r i) + ↑(i.val * ω)) + ↑(t * ω) := by
            rw [add_mul, ← wb_add, add_assoc]
          _ ≤ ↑(e * ω) + ↑(t * ω) := add_le_add (hr i).le le_rfl
          _ = ↑((e + t) * ω) := by rw [wb_add, add_mul]

private theorem stepVal_mono_mul {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) {e : ℕ} (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R)
    (hc : v.val c = ↑(e * ω))
    (hr : ∀ b : Fin e, v.val (r b) + ↑(b.val * ω) < ↑(e * ω))
    (r₁ r₂ : R) (i j : Fin e) :
    stepVal v he ω c r
        ((r₁ • AdjoinRoot.root (generalStepPoly e c r) ^ i.val) *
          (r₂ • AdjoinRoot.root (generalStepPoly e c r) ^ j.val)) =
      (v.val r₁ + ↑(i.val * ω)) + (v.val r₂ + ↑(j.val * ω)) := by
  have hprod_eq :
      (r₁ • AdjoinRoot.root (generalStepPoly e c r) ^ i.val) *
          (r₂ • AdjoinRoot.root (generalStepPoly e c r) ^ j.val) =
        (r₁ * r₂) • AdjoinRoot.root (generalStepPoly e c r) ^ (i.val + j.val) := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, pow_add]
  rw [hprod_eq]
  by_cases hlt : i.val + j.val < e
  · have h1 := stepVal_smul_eq v he ω c r (r₁ * r₂) ⟨i.val + j.val, hlt⟩
    simpa [v.val_mul, add_mul, wb_add, add_assoc, add_left_comm, add_comm] using h1
  · have hle : e ≤ i.val + j.val := le_of_not_gt hlt
    let t : ℕ := i.val + j.val - e
    have hij_eq : i.val + j.val = e + t := (Nat.add_sub_of_le hle).symm
    have ht_lt : t < e := by omega
    rw [hij_eq, pow_add, stepRoot_pow_e, add_mul, Finset.sum_mul, smul_add, Finset.smul_sum]
    by_cases hr12 : r₁ * r₂ = 0
    · have hr_zero : r₁ = 0 ∨ r₂ = 0 := by
        have hv := congrArg v.val hr12
        rw [v.val_mul, v.val_zero, WithBot.add_eq_bot] at hv
        rcases hv with h1 | h2
        · exact Or.inl ((v.val_eq_bot_iff _).mp h1)
        · exact Or.inr ((v.val_eq_bot_iff _).mp h2)
      simp only [hr12, zero_smul, Finset.sum_const_zero, add_zero, stepVal_zero]
      rcases hr_zero with rfl | rfl <;> simp [v.val_zero]
    · have hmain_term :
          (r₁ * r₂) • ((c • (1 : AdjoinRoot (generalStepPoly e c r))) *
              AdjoinRoot.root (generalStepPoly e c r) ^ t) =
            (r₁ * r₂ * c) • AdjoinRoot.root (generalStepPoly e c r) ^ (⟨t, ht_lt⟩ : Fin e).val := by
        rw [Algebra.smul_mul_assoc, one_mul, smul_smul]
      have hmain_val :
          stepVal v he ω c r ((r₁ * r₂) • ((c • (1 : AdjoinRoot (generalStepPoly e c r))) *
              AdjoinRoot.root (generalStepPoly e c r) ^ t)) =
            (v.val r₁ + ↑(i.val * ω)) + (v.val r₂ + ↑(j.val * ω)) := by
        rw [hmain_term, stepVal_smul_eq, v.val_mul, v.val_mul, hc]
        have hwt : e * ω + t * ω = i.val * ω + j.val * ω := by
          rw [← add_mul, ← hij_eq, add_mul]
        cases hvr1 : v.val r₁ with
        | bot => exact False.elim (hr12 (by rw [(v.val_eq_bot_iff _).mp hvr1, zero_mul]))
        | coe n1 =>
          cases hvr2 : v.val r₂ with
          | bot => exact False.elim (hr12 (by rw [(v.val_eq_bot_iff _).mp hvr2, mul_zero]))
          | coe n2 =>
            change (↑(n1+n2+e*ω+t*ω) : WithBot ℕ) = ↑(n1+i.val*ω+(n2+j.val*ω))
            exact congrArg (fun n : ℕ => (n : WithBot ℕ)) (by omega)
      have htail_lt :
          stepVal v he ω c r (∑ b₁ : Fin e, (r₁ * r₂) • ((r b₁ •
              AdjoinRoot.root (generalStepPoly e c r) ^ b₁.val) *
              AdjoinRoot.root (generalStepPoly e c r) ^ t)) <
            stepVal v he ω c r ((r₁ * r₂) • ((c • (1 : AdjoinRoot (generalStepPoly e c r))) *
              AdjoinRoot.root (generalStepPoly e c r) ^ t)) := by
        rw [hmain_val]
        cases hvr1 : v.val r₁ with
        | bot => exact False.elim (hr12 (by rw [(v.val_eq_bot_iff _).mp hvr1, zero_mul]))
        | coe n1 =>
          cases hvr2 : v.val r₂ with
          | bot => exact False.elim (hr12 (by rw [(v.val_eq_bot_iff _).mp hvr2, mul_zero]))
          | coe n2 =>
            have hmain_eq : (↑n1 + ↑(i.val * ω) : WithBot ℕ) + (↑n2 + ↑(j.val * ω)) =
                ↑(n1 + i.val * ω + (n2 + j.val * ω)) := rfl
            change _ < (↑(n1 + i.val * ω + (n2 + j.val * ω)) : WithBot ℕ)
            refine (sub_finset_sum_le (stepVal v he ω c r) (stepVal_zero v he ω c r)
              (stepVal_add_le v he ω c r) Finset.univ _).trans_lt ?_
            rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
            intro b₁ _
            have hterm :
                (r₁ * r₂) • ((r b₁ • AdjoinRoot.root (generalStepPoly e c r) ^ b₁.val) *
                    AdjoinRoot.root (generalStepPoly e c r) ^ t) =
                  (r₁ * r₂ * r b₁) • AdjoinRoot.root (generalStepPoly e c r) ^ (b₁.val + t) := by
              rw [Algebra.smul_mul_assoc, smul_smul, pow_add]
            rw [hterm]
            refine (stepVal_smul_le v he ω c r _ _).trans_lt ?_
            have h1 := add_le_add_right (stepVal_root_pow_le v he ω c r hc hr (b₁.val + t))
              (v.val (r₁ * r₂ * r b₁))
            refine h1.trans_lt ?_
            have hrb := hr b₁
            cases hvrb : v.val (r b₁) with
            | bot =>
              rw [v.val_mul, hvrb, WithBot.add_bot, WithBot.bot_add]
              exact WithBot.bot_lt_coe _
            | coe nb =>
              rw [hvrb] at hrb
              have hrb' : nb + b₁.val * ω < e * ω := WithBot.coe_lt_coe.mp hrb
              rw [v.val_mul, v.val_mul, hvr1, hvr2, hvrb]
              change (↑(n1 + n2 + nb + (b₁.val + t) * ω) : WithBot ℕ) < _
              apply WithBot.coe_lt_coe.mpr
              have hwt : e * ω + t * ω = i.val * ω + j.val * ω := by
                rw [← add_mul, ← hij_eq, add_mul]
              nlinarith
      rw [sub_add_eq_left_of_lt (stepVal v he ω c r) (stepVal_add_le v he ω c r)
        (stepVal_neg v he ω c r) htail_lt, hmain_val]

private theorem stepVal_unique_max {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) (lam : ℕ)
    (hdvd : ∀ x : R, x ≠ 0 → ∃ k : ℕ, v.val x = ↑(lam * k))
    {e : ℕ} (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R)
    (hsep : ∀ i j : Fin e, i.val * ω ≡ j.val * ω [MOD lam] → i = j)
    {x : AdjoinRoot (generalStepPoly e c r)} (hx : x ≠ 0) :
    ∃ i₀ : Fin e, stepVal v he ω c r x = v.val ((stepBasis he c r).repr x i₀) + ↑(i₀.val * ω) ∧
      ∀ i : Fin e, i ≠ i₀ →
        v.val ((stepBasis he c r).repr x i) + ↑(i.val * ω) < stepVal v he ω c r x := by
  have hx_ne : stepVal v he ω c r x ≠ ⊥ := fun h => hx ((stepVal_eq_bot_iff v he ω c r x).mp h)
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin e)) ⟨⟨0, he⟩, Finset.mem_univ _⟩
      (fun i => v.val ((stepBasis he c r).repr x i) + ↑(i.val * ω))
  change stepVal v he ω c r x = _ at hi₀
  refine ⟨i₀, hi₀, fun i hi => ?_⟩
  have hle := stepVal_le_of_coord v he ω c r x i
  refine lt_of_le_of_ne hle fun heq => ?_
  have hi₀_ne : v.val ((stepBasis he c r).repr x i₀) + ↑(i₀.val * ω) ≠ ⊥ := hi₀ ▸ hx_ne
  have hxi0 : (stepBasis he c r).repr x i₀ ≠ 0 := fun hz => hi₀_ne (by simp [hz, v.val_zero])
  have hxi : (stepBasis he c r).repr x i ≠ 0 :=
    fun hz => hi₀_ne (by rw [← hi₀, ← heq]; simp [hz, v.val_zero])
  obtain ⟨k₀, hk₀⟩ := hdvd ((stepBasis he c r).repr x i₀) hxi0
  obtain ⟨k, hk⟩ := hdvd ((stepBasis he c r).repr x i) hxi
  have hnat : lam * k + i.val * ω = lam * k₀ + i₀.val * ω := by
    have hcoe := heq.trans (show stepVal v he ω c r x = _ from hi₀)
    rw [hk, hk₀, wb_add, wb_add] at hcoe
    exact WithBot.coe_injective hcoe
  have hmod : i.val * ω ≡ i₀.val * ω [MOD lam] := by
    have hc' := congrArg (· % lam) hnat
    change i.val * ω % lam = i₀.val * ω % lam
    simpa [Nat.mul_add_mod] using hc'
  exact hi (hsep i i₀ hmod)

/-- Opaque multiplicativity helper (prevents `AdjoinRoot` `whnf` timeouts). -/
private theorem abstract_step_mul {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (v : WeightedDeg R) {e : ℕ} (ω : ℕ)
    (valS : S → WithBot ℕ) (repr : S → Fin e → R) (gen : S)
    (hzero : valS 0 = ⊥)
    (hbot : ∀ x, valS x = ⊥ → x = 0)
    (hadd : ∀ x y, valS (x + y) ≤ max (valS x) (valS y))
    (hneg : ∀ x, valS (-x) = valS x)
    (hrep : ∀ x : S, x = ∑ i : Fin e, repr x i • gen ^ i.val)
    (hle : ∀ x (i : Fin e), v.val (repr x i) + ↑(i.val * ω) ≤ valS x)
    (hmono : ∀ (r₁ r₂ : R) (i j : Fin e),
      valS ((r₁ • gen ^ i.val) * (r₂ • gen ^ j.val)) =
        (v.val r₁ + ↑(i.val * ω)) + (v.val r₂ + ↑(j.val * ω)))
    (hunique : ∀ x : S, x ≠ 0 →
      ∃ i₀ : Fin e, valS x = v.val (repr x i₀) + ↑(i₀.val * ω) ∧
        ∀ i : Fin e, i ≠ i₀ → v.val (repr x i) + ↑(i.val * ω) < valS x)
    (x y : S) :
    valS (x * y) = valS x + valS y := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [hzero]
  by_cases hy : y = 0
  · subst hy; simp [hzero]
  obtain ⟨i₀, hi₀_eq, hi₀_max⟩ := hunique x hx
  obtain ⟨j₀, hj₀_eq, hj₀_max⟩ := hunique y hy
  have hxy_sum : x * y = ∑ p : Fin e × Fin e,
      (repr x p.1 • gen ^ p.1.val) * (repr y p.2 • gen ^ p.2.val) := by
    conv_lhs => rw [hrep x, hrep y]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
  rw [hxy_sum]
  have hmax_eq :
      valS (∑ p : Fin e × Fin e, (repr x p.1 • gen ^ p.1.val) * (repr y p.2 • gen ^ p.2.val)) =
        valS ((repr x i₀ • gen ^ i₀.val) * (repr y j₀ • gen ^ j₀.val)) := by
    refine sub_finset_sum_eq_of_unique_max valS hzero hbot hadd hneg
      Finset.univ _ (Finset.mem_univ (i₀, j₀)) fun p _ hp => ?_
    rw [hmono, hmono, ← hi₀_eq, ← hj₀_eq]
    have h1 := hle x p.1
    have h2 := hle y p.2
    cases hvx : valS x with
    | bot => exact False.elim (hx (hbot x hvx))
    | coe nx =>
      cases hvy : valS y with
      | bot => exact False.elim (hy (hbot y hvy))
      | coe ny =>
        by_cases hp1 : p.1 = i₀
        · have hp2 : p.2 ≠ j₀ := fun h => hp (Prod.ext hp1 h)
          have h2lt := hj₀_max p.2 hp2
          rw [hp1, ← hi₀_eq, hvx]
          rw [hvy] at h2lt
          cases hvp2 : v.val (repr y p.2) + ↑(p.2.val * ω) with
          | bot => simp [WithBot.bot_lt_coe]
          | coe np2 =>
            rw [hvp2] at h2lt
            change (↑(nx + np2) : WithBot ℕ) < ↑(nx + ny)
            exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_left (WithBot.coe_lt_coe.mp h2lt) nx)
        · have h1lt := hi₀_max p.1 hp1
          rw [hvx] at h1lt
          rw [hvy] at h2
          cases hvp1 : v.val (repr x p.1) + ↑(p.1.val * ω) with
          | bot => simp [WithBot.bot_lt_coe]
          | coe np1 =>
            cases hvp2 : v.val (repr y p.2) + ↑(p.2.val * ω) with
            | bot => simp [WithBot.bot_lt_coe]
            | coe np2 =>
              rw [hvp1] at h1lt
              rw [hvp2] at h2
              change (↑(np1 + np2) : WithBot ℕ) < ↑(nx + ny)
              exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_of_lt_of_le
                (WithBot.coe_lt_coe.mp h1lt) (WithBot.coe_le_coe.mp h2))
  rw [hmax_eq, hmono, ← hi₀_eq, ← hj₀_eq]

private theorem stepVal_mul {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) (lam : ℕ)
    (hdvd : ∀ x : R, x ≠ 0 → ∃ k : ℕ, v.val x = ↑(lam * k))
    {e : ℕ} (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R)
    (hc : v.val c = ↑(e * ω))
    (hr : ∀ b : Fin e, v.val (r b) + ↑(b.val * ω) < ↑(e * ω))
    (hsep : ∀ i j : Fin e, i.val * ω ≡ j.val * ω [MOD lam] → i = j)
    (x y : AdjoinRoot (generalStepPoly e c r)) :
    stepVal v he ω c r (x * y) = stepVal v he ω c r x + stepVal v he ω c r y :=
  abstract_step_mul v ω (stepVal v he ω c r) (fun z => (stepBasis he c r).repr z)
    (AdjoinRoot.root (generalStepPoly e c r))
    (stepVal_zero v he ω c r) (fun z hz => (stepVal_eq_bot_iff v he ω c r z).mp hz)
    (stepVal_add_le v he ω c r) (stepVal_neg v he ω c r)
    (fun z => by simpa [stepBasis_apply] using ((stepBasis he c r).sum_repr z).symm)
    (stepVal_le_of_coord v he ω c r) (stepVal_mono_mul v he ω c r hc hr)
    (fun _ hz => stepVal_unique_max v lam hdvd he ω c r hsep hz) x y

/-- **One-step weighted adjunction**:
Given `v : WeightedDeg R` with values in `lam * ℕ`, `e ≥ 1`, `ω : ℕ`, `c : R`, `r : Fin e → R`
satisfying `v(c) = e * ω`, `v(r b) + b * ω < e * ω` for all `b : Fin e`, and `{b * ω mod lam}`
pairwise distinct on `Fin e`, the `AdjoinRoot (generalStepPoly e c r)` extension carries a
`WeightedDeg` `vS` equal to `sup_b (v(f_b) + b * ω)` in the `PowerBasis`, with value group
contained in `Nat.gcd lam ω * ℕ`. -/
theorem weightedAdjoin_step {R : Type*} [CommRing R] [Nontrivial R]
    (v : WeightedDeg R) (lam : ℕ) (_hlam : 0 < lam)
    (hdvd : ∀ x : R, x ≠ 0 → ∃ k : ℕ, v.val x = ↑(lam * k))
    (e : ℕ) (he : 1 ≤ e) (ω : ℕ) (c : R) (r : Fin e → R)
    (hc : v.val c = ↑(e * ω))
    (hr : ∀ b : Fin e, v.val (r b) + ↑(b.val * ω) < ↑(e * ω))
    (hsep : ∀ i j : Fin e, i.val * ω ≡ j.val * ω [MOD lam] → i = j) :
    ∃ vS : WeightedDeg (AdjoinRoot (generalStepPoly e c r)),
      (∀ x : R, vS.val (AdjoinRoot.of (generalStepPoly e c r) x) = v.val x) ∧
      vS.val (AdjoinRoot.root (generalStepPoly e c r)) = ↑ω ∧
      (∀ x : AdjoinRoot (generalStepPoly e c r),
        vS.val x = Finset.univ.sup (fun b : Fin e =>
          v.val (((AdjoinRoot.powerBasis' (generalStepPoly_monic he c r)).basis.reindex
            (finCongr (generalStepPoly_natDegree he c r))).repr x b) + ↑(b.val * ω))) ∧
      (∀ x : AdjoinRoot (generalStepPoly e c r), x ≠ 0 →
        ∃ k : ℕ, vS.val x = ↑(Nat.gcd lam ω * k)) := by
  let vS : WeightedDeg (AdjoinRoot (generalStepPoly e c r)) :=
    { val := stepVal v he ω c r
      val_zero := stepVal_zero v he ω c r
      val_eq_bot_iff := stepVal_eq_bot_iff v he ω c r
      val_one := stepVal_one v he ω c r
      val_add_le := stepVal_add_le v he ω c r
      val_mul := stepVal_mul v lam hdvd he ω c r hc hr hsep }
  refine ⟨vS, ?_, ?_, ?_, ?_⟩
  · intro x
    have hof : AdjoinRoot.of (generalStepPoly e c r) x =
        x • AdjoinRoot.root (generalStepPoly e c r) ^ (⟨0, he⟩ : Fin e).val := by
      simp [Algebra.smul_def]
    change stepVal v he ω c r (AdjoinRoot.of (generalStepPoly e c r) x) = v.val x
    rw [hof, stepVal_smul_eq]
    simp
  · change stepVal v he ω c r (AdjoinRoot.root (generalStepPoly e c r)) = ↑ω
    by_cases he1 : e = 1
    · subst he1
      have hr0_lt : v.val (r ⟨0, he⟩) < v.val c := by
        have hr0 := hr ⟨0, he⟩
        simpa [hc] using hr0
      have hroot1 : AdjoinRoot.root (generalStepPoly 1 c r) =
          (c + r ⟨0, he⟩) • AdjoinRoot.root (generalStepPoly 1 c r) ^ (⟨0, he⟩ : Fin 1).val := by
        have hpow1 := stepRoot_pow_e 1 c r
        simp only [pow_one, Fin.sum_univ_one, Fin.val_zero, pow_zero, add_smul] at hpow1 ⊢
        exact hpow1
      rw [hroot1, stepVal_smul_eq]
      have hval_add : v.val (c + r ⟨0, he⟩) = v.val c :=
        sub_add_eq_left_of_lt v.val v.val_add_le v.val_neg hr0_lt
      rw [hval_add, hc]
      simp
    · have he2 : 1 < e := lt_of_le_of_ne he (Ne.symm he1)
      have hroot2 : AdjoinRoot.root (generalStepPoly e c r) =
          (1 : R) • AdjoinRoot.root (generalStepPoly e c r) ^ (⟨1, he2⟩ : Fin e).val := by
        simp
      rw [hroot2, stepVal_smul_eq, v.val_one]
      simp
  · intro x
    rfl
  · intro x hx
    obtain ⟨i₀, hi₀, _⟩ := stepVal_unique_max v lam hdvd he ω c r hsep hx
    have hxi0 : (stepBasis he c r).repr x i₀ ≠ 0 := fun hz => by
      apply hx
      apply (stepVal_eq_bot_iff v he ω c r x).mp
      rw [hi₀, hz, v.val_zero, WithBot.bot_add]
    obtain ⟨k, hk⟩ := hdvd ((stepBasis he c r).repr x i₀) hxi0
    rcases Nat.gcd_dvd_left lam ω with ⟨m1, hm1⟩
    rcases Nat.gcd_dvd_right lam ω with ⟨m2, hm2⟩
    refine ⟨m1 * k + i₀.val * m2, ?_⟩
    change stepVal v he ω c r x = ↑(Nat.gcd lam ω * (m1 * k + i₀.val * m2))
    rw [hi₀, hk, wb_add]
    apply congrArg (fun n : ℕ => (n : WithBot ℕ))
    calc
      lam * k + i₀.val * ω = (Nat.gcd lam ω * m1) * k + i₀.val * (Nat.gcd lam ω * m2) := by
        rw [← hm1, ← hm2]
      _ = Nat.gcd lam ω * (m1 * k + i₀.val * m2) := by ring

end GeneralWeightedAdjoin

#print axioms WeightedDeg.isDomain
#print axioms weightedAdjoin_step

end BinaryPrimeSums.LangBombieri
