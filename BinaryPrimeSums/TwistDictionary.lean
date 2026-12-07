/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

/-- Inverting the scalar component is an involutive multiplicative map
on the tame/principal-unit decomposition. -/
def invertTame (C V : Type*) [CommGroup C] [Group V] : C × V ≃* C × V where
  toFun h := (h.1⁻¹, h.2)
  invFun h := (h.1⁻¹, h.2)
  left_inv h := by simp
  right_inv h := by simp
  map_mul' h g := by simp [mul_comm]

/-- A character sum can be grouped by the Frobenius labels of its points. -/
theorem sum_twisted_fiber_counts {E H R : Type*}
    [Fintype E] [Fintype H] [DecidableEq H] [Semiring R] (label : E → H) (weight : H → R) :
    (∑ u : E, weight (label u)) =
      ∑ h : H, ((Finset.univ.filter (fun u : E => label u = h)).card : R) * weight h := by
  classical
  symm
  calc
    _ = ∑ h : H, ∑ _u ∈ Finset.univ.filter (fun u : E => label u = h), weight h := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ h : H, ∑ u ∈ Finset.univ.filter (fun u : E => label u = h), weight (label u) := by
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro u hu
      rw [(Finset.mem_filter.mp hu).2]
    _ = _ := Finset.sum_fiberwise Finset.univ label (fun u => weight (label u))

/-- Substituting twisted coordinates commutes with evaluation followed by
Frobenius, under equality on the tame coordinate and each wild coordinate. -/
theorem frobenius_eval_monomial {A F I : Type*} [CommRing A] [CommRing F] [Fintype I]
    (P : A →+* F) (phi : F →+* F) (u eta : A) (W twistW : I → A)
    (twistEta : A) (n a : ℕ) (b : I → ℕ)
    (hu : phi (P u) = P u) (heta : phi (P eta) = P twistEta)
    (hW : ∀ j, phi (P (W j)) = P (twistW j)) :
    phi (P (u ^ n * eta ^ a * ∏ j : I, W j ^ b j)) =
      P (u ^ n * twistEta ^ a * ∏ j : I, twistW j ^ b j) := by
  simp only [map_mul, map_pow, map_prod, hu, heta, hW]

#print axioms invertTame
#print axioms sum_twisted_fiber_counts
#print axioms frobenius_eval_monomial

end BinaryPrimeSums.LangTorsor
