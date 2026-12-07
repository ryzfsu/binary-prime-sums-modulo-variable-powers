/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.FieldJacobi
public import BinaryPrimeSums.Core.ArithmeticEuler

@[expose] public section

open Polynomial

namespace BinaryPrimeSums
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- Euclidean division identifies the monics of degree at least that of the
modulus with a residue and a monic quotient of the complementary degree. -/
theorem monics_sum_by_residue (M : Poly K) (hM : M.Monic) (hM1 : M ≠ 1)
    [Fintype (AdjoinRoot M)] (n : ℕ) (hn : M.natDegree ≤ n) (f : AdjoinRoot M → ℂ) :
    (∑ A ∈ monics K n, f (AdjoinRoot.mk M A)) =
      (∑ x : AdjoinRoot M, f x) * ((monics K (n-M.natDegree)).card : ℂ) := by
  classical
  let pre : AdjoinRoot M → Poly K := fun a => Classical.choose (AdjoinRoot.mk_surjective a)
  have hpre (a : AdjoinRoot M) : AdjoinRoot.mk M (pre a) = a :=
    Classical.choose_spec (AdjoinRoot.mk_surjective a)
  let rep : AdjoinRoot M → Poly K := fun a => pre a %ₘ M
  have hrep (a : AdjoinRoot M) : AdjoinRoot.mk M (rep a) = a := by
    have hh := congrArg (AdjoinRoot.mk M) (modByMonic_add_div (pre a) M)
    simpa [rep, hpre] using hh
  have hdeg (a : AdjoinRoot M) : (rep a).natDegree < M.natDegree :=
    natDegree_modByMonic_lt _ hM hM1
  have hsum :
      (∑ x ∈ (Finset.univ : Finset (AdjoinRoot M)) ×ˢ monics K (n-M.natDegree),
          f x.1) = (∑ x : AdjoinRoot M, f x) * ((monics K (n-M.natDegree)).card : ℂ) := by
    rw [Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    simp [mul_comm]
  rw [← hsum]
  symm
  apply Finset.sum_bij (fun x _ => M * x.2 + rep x.1)
  · rintro ⟨a,B⟩ h
    have hb := (mem_monics_iff K _ _).mp (Finset.mem_product.mp h).2
    have hmb := hM.mul hb.1
    have hmbd : (M*B).natDegree = n := by rw [hM.natDegree_mul hb.1, hb.2]; omega
    have hlt : (rep a).natDegree < (M*B).natDegree := by rw [hmbd]; exact lt_of_lt_of_le (hdeg a) hn
    apply (mem_monics_iff K _ _).mpr
    exact ⟨hmb.add_of_left ((degree_eq_natDegree hmb.ne_zero).symm ▸
      (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hlt))),
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans hmbd⟩
  · rintro ⟨a,B⟩ _ ⟨b,C⟩ _ he
    have hab : a = b := by
      have hh := congrArg (AdjoinRoot.mk M) he
      simpa [hrep] using hh
    subst b
    exact Prod.ext rfl (mul_left_cancel₀ hM.ne_zero (add_right_cancel he))
  · intro A hA
    obtain ⟨ham, had⟩ := (mem_monics_iff K _ _).mp hA
    let a := AdjoinRoot.mk M A
    let B := A /ₘ M
    have hr : rep a = A %ₘ M := by
      have h2 := natDegree_modByMonic_lt A hM hM1
      have hh := congrArg (AdjoinRoot.mk M) (modByMonic_add_div A M)
      apply adjoinRoot_injective_degree K (M := M) (n := M.natDegree-1) (by have := hdeg a; omega)
      · have := hdeg a; omega
      · omega
      · rw [hrep]
        simpa [a] using hh.symm
    have he : M*B + rep a = A := by
      rw [hr, add_comm]
      exact modByMonic_add_div A M
    have hsub : M*B = A - rep a := eq_sub_of_add_eq he
    have hlt : (rep a).natDegree < A.natDegree := by rw [had]; exact lt_of_lt_of_le (hdeg a) hn
    have hlt' : (rep a).degree < A.degree := by
      rw [degree_eq_natDegree ham.ne_zero]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hlt)
    have hmb : (M*B).Monic := by
      rw [hsub]
      exact (leadingCoeff_sub_of_degree_lt hlt').trans ham
    have hb := hM.of_mul_monic_left hmb
    have hbd : B.natDegree = n - M.natDegree := by
      have hd : (M*B).natDegree = n := by
        rw [hsub, natDegree_sub_eq_left_of_natDegree_lt hlt, had]
      rw [hM.natDegree_mul hb] at hd
      omega
    exact ⟨(a,B), Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_monics_iff K _ _).mpr ⟨hb,hbd⟩⟩, he⟩
  · rintro ⟨a,B⟩ _
    simp [hrep]


set_option backward.isDefEq.respectTransparency false in
private theorem lc_zero_nonprincipal {M : Poly K} (hM : M.Monic) [Fact (Irreducible M)]
    [Fintype (AdjoinRoot M)] (χ : DirichletChar K M) (hχ : χ ≠ 1)
    (n : ℕ) (hn : M.natDegree ≤ n) :
    dirichletLCoeff K (toHayes K χ) n = 0 := by
  classical
  let f : AdjoinRoot M → ℂ := fun a => atResidue K χ a
  have h0 : f 0 = 0 := by
    unfold f atResidue
    exact dite_eq_right (not_isUnit_zero : ¬ IsUnit (0 : AdjoinRoot M))
  have hunit (u : Additive (AdjoinRoot M)ˣ) : f (u.toMul : AdjoinRoot M) = χ u := by
    have hu : IsUnit (u.toMul : AdjoinRoot M) := ⟨u.toMul, rfl⟩
    have he : hu.unit = u.toMul := by
      apply Units.ext
      simp
    unfold f atResidue
    rw [dite_eq_left hu, he]
    rfl
  let : Fintype (Additive (AdjoinRoot M)ˣ) := Fintype.ofFinite _
  have hsum :
      (∑ u : Additive (AdjoinRoot M)ˣ, χ u) =
        ∑ a ∈ (Finset.univ : Finset (AdjoinRoot M)).filter (· ≠ 0), f a := by
    apply Finset.sum_bij (fun u _ => (u.toMul : AdjoinRoot M))
    · intro u _
      simp
    · intro u _ v _ he
      exact congrArg Additive.ofMul (Units.ext he)
    · intro a ha
      obtain ⟨_, hz⟩ := Finset.mem_filter.mp ha
      exact ⟨Additive.ofMul (Units.mk0 a hz), Finset.mem_univ _, rfl⟩
    · intro u _
      exact (hunit u).symm
  have hf : ∑ a : AdjoinRoot M, f a = 0 := by
    calc
      _ = ∑ a ∈ (Finset.univ : Finset (AdjoinRoot M)).filter (· ≠ 0), f a := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases hz : a = 0 <;> simp [hz, h0]
      _ = _ := hsum.symm.trans (AddChar.sum_eq_zero_of_ne_one hχ)
  have hM1 : M ≠ 1 := fun h => (Fact.out : Irreducible M).not_isUnit (h ▸ isUnit_one)
  change (∑ A ∈ monics K n, f (AdjoinRoot.mk M A)) = 0
  rw [monics_sum_by_residue M hM hM1 n hn f, hf, zero_mul]

private theorem poly_inverse_roots (p : Polynomial ℂ) (h0 : p.coeff 0 = 1) :
    ∃ xs : List ℂ, p = inverseRootPolynomial xs := by
  classical
  have hp : p ≠ 0 := fun h => by simp [h] at h0
  have hsplit : p.Splits := IsAlgClosed.splits p
  let rs := p.roots.toList
  have he : p = C p.leadingCoeff * (rs.map (fun x => X - C x)).prod := by
    conv_lhs => rw [hsplit.eq_prod_roots]
    have hcoerce : ((rs.map (fun x => X - C x) : List (Polynomial ℂ)) :
        Multiset (Polynomial ℂ)) = p.roots.map (fun x => X - C x) := by
      conv_rhs => rw [← Multiset.coe_toList p.roots]
      rfl
    rw [← hcoerce, Multiset.prod_coe]
  have hnz : ∀ r ∈ rs, r ≠ 0 := by
    intro r hr hz
    subst r
    have hh := (mem_roots hp).mp (by simpa [rs] using hr)
    simp [IsRoot, ← coeff_zero_eq_eval_zero, h0] at hh
  have hfac : ∀ r ∈ rs, X - C r = C (-r) * (1 - C (r⁻¹) * X) := by
    intro r hr
    have hh : (-r) * r⁻¹ = (-1 : ℂ) := by simp [hnz r hr]
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, hh]
    simp only [map_neg, map_one]
    ring
  refine ⟨rs.map Inv.inv, ?_⟩
  let c := p.leadingCoeff * (rs.map (fun r => -r)).prod
  have hscaled : p = C c * inverseRootPolynomial (rs.map Inv.inv) := by
    rw [he]
    unfold c inverseRootPolynomial
    rw [List.map_map]
    have hmap := List.map_congr_left (l := rs) hfac
    rw [hmap, List.prod_map_mul, ← mul_assoc]
    congr 1
    rw [map_mul, map_list_prod, List.map_map]
    rfl
  have heval' (xs : List ℂ) : (inverseRootPolynomial xs).eval 0 = 1 := by
    induction xs with
    | nil => simp [inverseRootPolynomial]
    | cons a xs ih =>
      change eval 0 ((1 - C a * X) * inverseRootPolynomial xs) = 1
      simp [ih]
  have heval := heval' (rs.map Inv.inv)
  have hc := congrArg (eval 0) hscaled
  simp only [eval_mul, eval_C, heval, mul_one, ← coeff_zero_eq_eval_zero, h0] at hc
  simpa [← hc] using hscaled

/-- The inverse roots exist for the untwisted characters of an irreducible
modulus. Orthogonality removes every coefficient from the modulus degree on. -/
theorem rootsKnown_exists (M : Poly K) (hM : M.Monic) [Fact (Irreducible M)]
    [Fintype (AdjoinRoot M)] : ∃ roots : DirichletChar K M → List ℂ, RootsKnown K roots := by
  classical
  have hroots (χ : DirichletChar K M) (hχ : χ ≠ 1) :
      ∃ rs : List ℂ, ∀ j, (inverseRootPolynomial rs).coeff j =
        dirichletLCoeff K (toHayes K χ) j := by
    let a := dirichletLCoeff K (toHayes K χ)
    let p : Polynomial ℂ := ∑ i ∈ Finset.range M.natDegree, monomial i (a i)
    have hp (j : ℕ) : p.coeff j = a j := by
      rw [show p = ∑ i ∈ Finset.range M.natDegree, monomial i (a i) from rfl,
        finsetSum_coeff]
      by_cases hj : j < M.natDegree
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          simp [coeff_monomial, hi]
        · exact fun h => (h (Finset.mem_range.mpr hj)).elim
      · rw [show a j = 0 from lc_zero_nonprincipal hM χ hχ j (Nat.le_of_not_lt hj)]
        apply Finset.sum_eq_zero
        intro i hi
        have hne : i ≠ j := fun he => hj (he ▸ Finset.mem_range.mp hi)
        simp [coeff_monomial, hne]
    have h0 : p.coeff 0 = 1 := by
      rw [hp]
      change ArithmeticEuler.monicCoeff (hayesValue K (toHayes K χ)) 0 = 1
      have h := ArithmeticEuler.monicSeries_const (hayesValue K (toHayes K χ))
      change ArithmeticEuler.monicCoeff (hayesValue K (toHayes K χ)) 0 = _ at h
      rw [h]
      simp [hayesValue, toHayes]
    obtain ⟨rs, he⟩ := poly_inverse_roots p h0
    exact ⟨rs, fun j => he ▸ hp j⟩
  refine ⟨fun χ => if h : χ ≠ 1 then Classical.choose (hroots χ h) else [], ?_⟩
  intro χ hχ j
  simpa only [dite_eq_left hχ] using Classical.choose_spec (hroots χ hχ) j

end
end BinaryPrimeSums

#print axioms BinaryPrimeSums.rootsKnown_exists
