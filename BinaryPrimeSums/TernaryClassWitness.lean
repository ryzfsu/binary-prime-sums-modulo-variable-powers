/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.AssembleWitness
public import BinaryPrimeSums.ClassExistence
public import BinaryPrimeSums.JoinedMean

@[expose] public section

namespace BinaryPrimeSums.Ternary

/-- Every ternary class at the stated width contains a sum of adjacent-degree monic primes. -/
theorem ternary_class_exists : WeilDirichletFqT K → TernaryClassExistence :=
  ternary_class_exists_of_leaves characterInput_of_weil we_of_character_input

end BinaryPrimeSums.Ternary

#print BinaryPrimeSums.Ternary.TernaryClassExistence
#print BinaryPrimeSums.Ternary.ClassWitness
#print axioms BinaryPrimeSums.Ternary.ternary_class_exists
