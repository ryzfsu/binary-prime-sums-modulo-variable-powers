/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.Core.Statements

@[expose] public section

namespace BinaryPrimeSums.Ternary
noncomputable section

abbrev K := ZMod 3

/-- The frozen ternary target for both multiplicity and existence. -/
def Target : Prop := WeilDirichletFqT K → WE K ∧ DeepDensity K 27

/-- The density statement alone supplies a represented polynomial in every class. -/
theorem exists_of_density (density : DeepDensity K 27) : WE K := by
  classical
  intro n k hn hk hw A
  have cardK : Fintype.card K = 3 := ZMod.card 3
  have h := density n k hn hk (by simpa [cardK] using hw) A
  dsimp only at h
  have hp : 0 < (((monics K n).filter (fun F =>
      InClass K k A F ∧ (3 / 32 : ℝ) * (Fintype.card K : ℝ)^(n-1) /
      ((n-1 : ℕ) * (n : ℝ)) ≤ (reprCount K n F : ℝ))).card : ℝ) :=
    lt_of_lt_of_le (by rw [cardK]; positivity) h
  obtain ⟨F, hF⟩ := Finset.card_pos.mp (by exact_mod_cast hp)
  obtain ⟨hF, hA, hR⟩ := Finset.mem_filter.mp hF
  refine ⟨F, hF, hA, ?_⟩
  have hm : 0 < n-1 := by omega
  have hn' : 0 < n := by omega
  have hpos : (0 : ℝ) < reprCount K n F :=
    lt_of_lt_of_le (by rw [cardK]; positivity) hR
  exact_mod_cast hpos

theorem assemble (density : WeilDirichletFqT K → DeepDensity K 27) : Target :=
  fun w => ⟨exists_of_density (density w), density w⟩

/-- The paper's weaker Hayes inverse-root count suffices once k+3/2 ≤ n. -/
theorem spare_degrees {n k : ℕ} (hn : 7 ≤ n) (hk : k ≤ n)
    (hw : 27*n^2 ≤ 3^(n-k)) : k+3 ≤ n := by
  by_contra! hc
  have hd : n-k ≤ 2 := by omega
  have hb : (3 : ℕ)^(n-k) ≤ 3^2 := Nat.pow_le_pow_right (by decide) hd
  nlinarith

theorem centered_error {x y : ℝ} (hx : x ≤ 7/17) (hy : y ≤ 4/17)
    (hy0 : 0 ≤ y) : (3/4)*(x+y) + x*y < 2/3 := by
  have hp := mul_le_mul_of_nonneg_right hx hy0
  linarith

theorem mean_constant : (3/16 : ℝ) < (1/3)*(3/4)*(17/18)^2 := by norm_num

end
end BinaryPrimeSums.Ternary
