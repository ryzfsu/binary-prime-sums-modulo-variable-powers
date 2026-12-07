/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.Core.NormFiber
public import Mathlib.FieldTheory.Minpoly.ConjRootClass

@[expose] public section

open scoped BigOperators
open Polynomial

namespace BinaryPrimeSums.ArithmeticEuler

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

private theorem fixes_adjoin_iff (x : L) (σ : L ≃ₐ[K] L) :
    σ ∈ (IntermediateField.adjoin K {x}).fixingSubgroup ↔ σ x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · exact fun h => h x (IntermediateField.subset_adjoin K _ (Set.mem_singleton x))
  · intro h y hy
    obtain ⟨f, g, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K y).mp hy
    rw [map_div₀]
    change σ.toAlgHom (aeval x f) / σ.toAlgHom (aeval x g) = _
    rw [← aeval_algHom_apply, ← aeval_algHom_apply]
    change aeval (σ x) f / aeval (σ x) g = _
    rw [h]

private theorem orbit_fiber_card (x y : L) (τ : L ≃ₐ[K] L) (hτ : τ x = y) :
    Nat.card {σ : L ≃ₐ[K] L // σ x = y} =
      Module.finrank (IntermediateField.adjoin K {x}) L := by
  classical
  let E := IntermediateField.adjoin K ({x} : Set L)
  let e : {σ : L ≃ₐ[K] L // σ x = y} ≃ E.fixingSubgroup :=
    { toFun := fun σ => ⟨τ.symm * σ.1, (fixes_adjoin_iff x _).mpr (by
        change τ.symm (σ.1 x) = x
        rw [σ.2, ← hτ, τ.symm_apply_apply])⟩
      invFun := fun σ => ⟨τ * σ.1, by
        change τ (σ.1 x) = y
        rw [(fixes_adjoin_iff x _).mp σ.2, hτ]⟩
      left_inv := fun σ => Subtype.ext (by
        ext z
        change τ (τ.symm (σ.1 z)) = σ.1 z
        exact τ.apply_symm_apply _)
      right_inv := fun σ => Subtype.ext (by
        ext z
        change τ.symm (τ (σ.1 z)) = σ.1 z
        exact τ.symm_apply_apply _) }
  rw [Nat.card_congr e, IsGalois.card_fixingSubgroup_eq_finrank]

/-- Mapping the descended norm polynomial to the extension gives the product over the
full sequence of Frobenius conjugates, with repetitions. -/
theorem map_normLinear_eq_frobenius_prod (x : L) :
    (normLinear (K := K) x).map (algebraMap K L) =
      ∏ i : Fin (Module.finrank K L), (X - C (x ^ (Fintype.card K ^ (i : ℕ)))) := by
  classical
  let c := ConjRootClass.mk K x
  let s := c.carrier.toFinset
  let E := IntermediateField.adjoin K ({x} : Set L)
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hd : (minpoly K x).natDegree = Module.finrank K E :=
    (IntermediateField.adjoin.finrank hx).symm
  have he : Module.finrank K L / (minpoly K x).natDegree = Module.finrank E L := by
    rw [hd, ← Module.finrank_mul_finrank K E L, Nat.mul_div_cancel_left _ Module.finrank_pos]
  have hprod :
      (minpoly K x).map (algebraMap K L) = ∏ y ∈ s, (X - C y) := by
    simpa [s, c] using ConjRootClass.minpoly.map_eq_prod c
  have hσ (σ : L ≃ₐ[K] L) : σ x ∈ s := by
    simp only [s, Set.mem_toFinset, ConjRootClass.mem_carrier, c, ConjRootClass.mk_eq_mk]
    exact (isConjRoot_iff_exists_algEquiv).mpr ⟨σ, rfl⟩
  have hcard (y : L) (hy : y ∈ s) :
      (Finset.univ.filter (fun σ : L ≃ₐ[K] L => σ x = y)).card = Module.finrank E L := by
    simp only [s, Set.mem_toFinset, ConjRootClass.mem_carrier, c,
      ConjRootClass.mk_eq_mk, isConjRoot_iff_exists_algEquiv] at hy
    obtain ⟨τ, hτ⟩ := hy
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
    exact orbit_fiber_card x y τ hτ
  have hF := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L
  calc
    _ = ∏ y ∈ s, (X - C y) ^ Module.finrank E L := by
      rw [normLinear, Polynomial.map_pow, he, hprod, Finset.prod_pow]
    _ = ∏ σ : L ≃ₐ[K] L, (X - C (σ x)) := by
      rw [← Finset.prod_fiberwise_of_maps_to' (t := s) (s := Finset.univ)
        (fun σ _ => hσ σ) (fun y => X - C y)]
      apply Finset.prod_congr rfl
      intro y hy
      rw [Finset.prod_const, hcard y hy]
    _ = _ := by
      rw [← hF.prod_comp (fun σ => X - C (σ x))]
      simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

end BinaryPrimeSums.ArithmeticEuler

#print axioms BinaryPrimeSums.ArithmeticEuler.map_normLinear_eq_frobenius_prod
