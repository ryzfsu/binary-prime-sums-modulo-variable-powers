/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

theorem r356_missing_single (k d : ℕ) :
    (3 : ℝ)^k * ((((k : ℝ) + 3/2) * Real.sqrt 3 ^ d) / ((3/4) * (3 : ℝ)^d))^2 =
      (16/9) * ((k : ℝ) + 3/2)^2 * (3 : ℝ)^k / (3 : ℝ)^d := by
  have hs : (Real.sqrt 3 ^ d)^2 = (3 : ℝ)^d := by
    rw [← pow_mul, Nat.mul_comm d 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hp : (3 : ℝ)^d ≠ 0 := by positivity
  rw [div_pow, mul_pow, hs]
  field_simp
  <;> ring

theorem r356_missing_pair_lt_half (k n : ℕ) (m₁ m₂ : ℝ)
    (hkn : k + 3 ≤ n) (hthreshold : 27 * n^2 ≤ 3^(n-k))
    (hm₁ : m₁ ≤ (3 : ℝ)^k *
      ((((k : ℝ) + 3/2) * Real.sqrt 3 ^ (n-1)) / ((3/4) * (3 : ℝ)^(n-1)))^2)
    (hm₂ : m₂ ≤ (3 : ℝ)^k *
      ((((k : ℝ) + 3/2) * Real.sqrt 3 ^ n) / ((3/4) * (3 : ℝ)^n))^2) :
    m₁ + m₂ < 1/2 := by
  have hk : k ≤ n := by omega
  have hn : 1 ≤ n := by omega
  have hCast : (27 : ℝ) * (n : ℝ)^2 ≤ (3 : ℝ)^(n-k) := by exact_mod_cast hthreshold
  have hFull : (27 : ℝ) * (n : ℝ)^2 * (3 : ℝ)^k ≤ (3 : ℝ)^n := by
    calc
      _ ≤ (3 : ℝ)^(n-k) * (3 : ℝ)^k :=
        mul_le_mul_of_nonneg_right hCast (by positivity)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hNeighbor : (3 : ℝ)^(n-1) * 3 = (3 : ℝ)^n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hBase : (k : ℝ) + 3/2 ≤ (n : ℝ) := by
    have h : (k : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hkn
    linarith
  have hSq : ((k : ℝ) + 3/2)^2 ≤ (n : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hBase 2
  have hScale := mul_le_mul_of_nonneg_right hSq (show 0 ≤ (3 : ℝ)^k by positivity)
  have hTop : (27 : ℝ) * ((k : ℝ) + 3/2)^2 * 3^k ≤ (3 : ℝ)^n := by
    linarith
  rw [r356_missing_single] at hm₁ hm₂
  have hFirst : m₁ ≤ (16/81 : ℝ) := by
    refine hm₁.trans ((div_le_iff₀ (by positivity)).2 ?_)
    rw [← hNeighbor] at hTop
    linarith
  have hSecond : m₂ ≤ (16/243 : ℝ) := by
    refine hm₂.trans ((div_le_iff₀ (by positivity)).2 ?_)
    linarith
  linarith

#print axioms r356_missing_pair_lt_half

theorem r356_principal_three_quarters (j : ℕ) (hj : 6 ≤ j) :
    (3 : ℝ)^j - (3/2) * Real.sqrt 3 ^ j ≥ (3/4) * (3 : ℝ)^j := by
  have hsq : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hroot : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h6 : Real.sqrt 3 ^ 6 = (27 : ℝ) := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hsq]
    norm_num
  have hlarge : (6 : ℝ) ≤ Real.sqrt 3 ^ j := by
    calc
      _ ≤ Real.sqrt 3 ^ 6 := by rw [h6]; norm_num
      _ ≤ _ := pow_le_pow_right₀ hroot hj
  have heq : (Real.sqrt 3 ^ j)^2 = (3 : ℝ)^j := by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul, hsq]
  have hprod := mul_le_mul_of_nonneg_right hlarge
    (show 0 ≤ Real.sqrt 3 ^ j by positivity)
  rw [← heq]
  nlinarith only [hprod]

#print axioms r356_principal_three_quarters
