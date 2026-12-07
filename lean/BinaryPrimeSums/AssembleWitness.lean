/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.Witness
public import BinaryPrimeSums.MeanInput

@[expose] public section

namespace BinaryPrimeSums.Ternary
noncomputable section

/-- All ternary residue classes are included, including the unrestricted modulus. -/
def TernaryClassExistence : Prop :=
  ∀ n k : ℕ, 7 ≤ n → k ≤ n → 27 * n^2 ≤ 3^(n-k) →
    ∀ A : Poly K, ClassWitness n k A

theorem ternary_class_exists_of_we (h : WE K) : TernaryClassExistence := by
  intro n k hn hk hw A
  obtain ⟨F, hF, hA, hR⟩ := h n k hn hk hw A
  exact exists_of_positive_repr (by omega) hF hA hR

theorem ternary_class_exists_of_leaves
    (coefficients : WeilDirichletFqT K → CharacterInput)
    (classes : CharacterInput → WE K) :
    WeilDirichletFqT K → TernaryClassExistence :=
  fun w => ternary_class_exists_of_we (classes (coefficients w))

end
end BinaryPrimeSums.Ternary

#print axioms BinaryPrimeSums.Ternary.ternary_class_exists_of_leaves
