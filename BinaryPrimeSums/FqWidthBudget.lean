/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

namespace BinaryPrimeSums.ResidueClasses

theorem adjacent_degree_gap {q n k : ℕ} (hq : 3 ≤ q) (hn : 7 ≤ n)
    (hk : k ≤ n) (width : (4 * q + 10) * n^2 ≤ q^(n-k)) :
    k + 2 ≤ n := by
  by_contra! h
  have hexp : n - k ≤ 1 := by omega
  have hpow : q^(n-k) ≤ q := by
    simpa using pow_le_pow_right₀ (show 1 ≤ q by omega) hexp
  have hsq : 1 ≤ n^2 := Nat.one_le_pow _ _ (by omega)
  have hlow : 4 * q + 10 ≤ (4 * q + 10) * n^2 := by
    simpa using Nat.mul_le_mul_left (4 * q + 10) hsq
  omega

theorem residue_class_width_budget {q n k : ℕ} (hq : 3 ≤ q) (hk : 0 < k)
    (hgap : k + 2 ≤ n) (width : (4 * q + 10) * n^2 ≤ q^(n-k)) :
    4 * ((q : ℝ)^(k-1) * ((q : ℝ)-1))^2 * ((k : ℝ)+2)^2 / (q : ℝ)^(n-1) +
    4 * ((q : ℝ)^(k-1) * ((q : ℝ)-1))^2 * ((k : ℝ)+2)^2 / (q : ℝ)^n <
      (q : ℝ)^(k-1) * ((q : ℝ)-2) := by
  let x : ℝ := q
  let t : ℝ := x^(k-1)
  let w : ℝ := x^(n-k)
  change 4 * (t * (x-1))^2 * ((k : ℝ)+2)^2 / x^(n-1) +
    4 * (t * (x-1))^2 * ((k : ℝ)+2)^2 / x^n < t * (x-2)
  have hx : 3 ≤ x := by unfold x; exact_mod_cast hq
  have hx0 : 0 < x := by linarith
  have ht : 0 < t := pow_pos hx0 _
  have hw : 0 < w := pow_pos hx0 _
  have hwidth : (4*x+10) * (n : ℝ)^2 ≤ w := by
    dsimp [x, w]
    exact_mod_cast width
  have hkn : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hgap
  have hsq : ((k : ℝ)+2)^2 ≤ (n : ℝ)^2 := by
    gcongr <;> positivity
  have hcost : 4 * (x-1)^2 * (x+1) < (4*x+10)*x*(x-2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 6*x+2 by linarith)]
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hstrict : 4 * (x-1)^2 * (x+1) * (n : ℝ)^2 <
      (4*x+10)*x*(x-2) * (n : ℝ)^2 :=
    mul_lt_mul_of_pos_right hcost (pow_pos hn0 2)
  have hscaled : 4 * (x-1)^2 * (x+1) * ((k : ℝ)+2)^2 < x*(x-2)*w := by
    calc
      _ ≤ 4 * (x-1)^2 * (x+1) * (n : ℝ)^2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ < (4*x+10)*x*(x-2) * (n : ℝ)^2 := hstrict
      _ = x*(x-2)*((4*x+10) * (n : ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hwidth (by
        exact mul_nonneg hx0.le (by linarith))
  have hshort : x^(n-1) = t*w := by
    dsimp [t, w]
    rw [← pow_add]
    congr 1 <;> omega
  have hlong : x^n = x*(t*w) := by
    rw [← hshort, ← pow_succ']
    congr 1 <;> omega
  rw [hshort, hlong]
  have hd : 0 < x*(t*w) := by positivity
  rw [show 4 * (t * (x-1))^2 * ((k : ℝ)+2)^2 / (t*w) =
      (4 * (t * (x-1))^2 * ((k : ℝ)+2)^2 * x) / (x*(t*w)) by
        field_simp [hx0.ne', ht.ne', hw.ne'] <;> ring, ← add_div]
  apply (div_lt_iff₀ hd).2
  have hscaled' := mul_lt_mul_of_pos_left hscaled (pow_pos ht 2)
  nlinarith only [hscaled']
end BinaryPrimeSums.ResidueClasses
