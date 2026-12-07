/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.Consumers

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.Ternary
noncomputable section

/-- The two character estimates used at adjacent degrees. -/
def CharacterInput : Prop :=
  (∀ k j : ℕ, 0 < j → ∀ χ : DirichletChar K (X ^ k), χ ≠ 1 →
    ‖(j : ℂ) * ∑ P ∈ primes K j, hayesValue K (toHayes K χ) P‖ ≤
      ((k : ℝ) + 3 / 2) * (Real.sqrt 3)^j) ∧
  (∀ j : ℕ, 0 < j → (3 : ℝ)^j - (3/2)*(Real.sqrt 3)^j ≤
    (j : ℝ) * ((primes K j).card : ℝ))

end
end BinaryPrimeSums.Ternary
