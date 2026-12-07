/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

namespace BinaryPrimeSums.ResidueClasses

/-- A shorter-degree width suffices uniformly in the larger degree. -/
theorem finite_width_criterion {q H s : ℝ} {d m n : ℕ} (hq : 1 < q)
    (hd : d < m) (hm : m < n) (hs : 0 < s) (hH : 0 ≤ H) (hcard : H ≤ q^d)
    (hw : 32*(m:ℝ)^2 ≤ s*q^(m-d)) :
    4*H*((d:ℝ)+2)^2/q^m + 4*H*((d:ℝ)+2)^2/q^n < s := by
  have hq0 : 0 < q := by linarith
  have hsq : ((d:ℝ)+2)^2 ≤ (2*(m:ℝ))^2 := by
    have hdm : (d:ℝ)+2 ≤ 2*m := by exact_mod_cast (show d+2 ≤ 2*m by omega)
    exact pow_le_pow_left₀ (by positivity) hdm 2
  have hB : 8*H*((d:ℝ)+2)^2 ≤ s*q^m := calc
    _ ≤ 8*q^d*(2*(m:ℝ))^2 := by gcongr
    _ = (32*(m:ℝ)^2)*q^d := by ring
    _ ≤ (s*q^(m-d))*q^d := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hd.le]
  by_cases hz : H = 0
  · simpa [hz] using hs
  have hpos : 0 < 4*H*((d:ℝ)+2)^2 := by positivity
  have hlt : 4*H*((d:ℝ)+2)^2/q^n < 4*H*((d:ℝ)+2)^2/q^m :=
    div_lt_div_of_pos_left hpos (by positivity) (pow_lt_pow_right₀ hq hm)
  have hB' := (div_le_iff₀ (show 0 < q^m by positivity)).mpr hB
  linarith only [hlt,hB', show 8*H*((d:ℝ)+2)^2/q^m = 2*(4*H*((d:ℝ)+2)^2/q^m) by ring]

#print axioms finite_width_criterion
end BinaryPrimeSums.ResidueClasses
