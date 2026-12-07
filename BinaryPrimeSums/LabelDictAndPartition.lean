/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.OrbitFrobeniusMap
public import BinaryPrimeSums.GeometricFiberPoint
public import BinaryPrimeSums.FiberFrobenius
public import BinaryPrimeSums.PointWildRelation
public import BinaryPrimeSums.WildFiber

@[expose] public section

open Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor
noncomputable section
open Classical

theorem geomFibre_twist_eval (K : Type*) [Field K] [Fintype K]
    (p f m r : ℕ) [Fact p.Prime] [CharP K p]
    (hf : 1 ≤ f) (hq : 2 ≤ p ^ f) (hqK : p ^ f = Fintype.card K) (hr : 0 < r)
    (h : (Residue K ((X : K[X]) ^ (m + 1)))ˣ)
    (uE : AlgebraicClosure K) (huE : uE ∈ geomFibre K m r hr h)
    (P : LangTower (AlgebraicClosure K) (p ^ f) hq m →+* AlgebraicClosure K)
    (hP : P.comp (langTowerBaseMap (AlgebraicClosure K) (p ^ f) hq m) =
      Polynomial.evalRingHom uE) :
    let g := P.comp (towerBaseChange (algebraMap K (AlgebraicClosure K)) (p ^ f) hq m).val
    ∀ y : LangTower K (p ^ f) hq m,
      g y ^ ((Fintype.card K ^ r) ^ 2) =
        g (langTowerTwistLinearMap K (p ^ f) hq p f rfl
          (labelC0 K m h) (labelC0_pow K (p ^ f) m hqK h)
          (labelA K m h) (labelA_zero K m h) (labelA_fix K (p ^ f) m hqK h) m y) := by
  let E := AlgebraicClosure K
  letI := fixedSubfieldFintype K (2 * r) (by omega)
  let L := fixedSubfield K (2 * r) (by omega)
  let g := P.comp (towerBaseChange (algebraMap K E) (p ^ f) hq m).val
  have hg_base : g.comp (langTowerBaseMap K (p ^ f) hq m) = eval₂RingHom (algebraMap K E) uE :=
    restrict_geometric_fiber (p ^ f) hq m uE P hP
  have hg_scalar : ∀ t : K, g (algebraMap K (LangTower K (p ^ f) hq m) t) = algebraMap K E t := by
    intro t
    change g ((algebraMap K[X] (LangTower K (p ^ f) hq m)) (C t)) = _
    rw [langTower_algebraMap]
    have he := DFunLike.congr_fun hg_base (C t)
    change g (langTowerBaseMap K (p ^ f) hq m (C t)) = eval₂ (algebraMap K E) uE (C t) at he
    simpa only [eval₂_C] using he
  obtain ⟨u, hu_filt, hu_eq⟩ := Finset.mem_image.mp huE
  have hu_label : frobeniusLabel (Additive.ofMul : (Residue K ((X : K[X]) ^ (m + 1)))ˣ ≃
      Additive (Residue K ((X : K[X]) ^ (m + 1)))ˣ) u = h := (Finset.mem_filter.mp hu_filt).2
  have huE_ne : uE ≠ 0 := geomFibre_ne_zero K m r hr h uE huE
  have huE_fix : uE ^ (Fintype.card K ^ (2 * r)) = uE := by
    rw [← hu_eq, ← iterFrob_apply K E (2 * r)]
    exact u.val.property
  have hQ_eq : (Fintype.card K ^ r) ^ 2 = Fintype.card K ^ (2 * r) := by
    rw [← pow_mul, Nat.mul_comm r 2]
  have hQ_ne : (Fintype.card K ^ r) ^ 2 ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ Fintype.card_ne_zero)
  have hQ_add : ∀ x y : E,
      (x + y) ^ ((Fintype.card K ^ r) ^ 2) =
        x ^ ((Fintype.card K ^ r) ^ 2) + y ^ ((Fintype.card K ^ r) ^ 2) := by
    intro x y
    rw [hQ_eq, ← iterFrob_apply K E (2 * r), ← iterFrob_apply K E (2 * r),
      ← iterFrob_apply K E (2 * r), map_add]
  -- Extract the exact orbit polynomial A_poly = normLinear (u⁻¹).val and its congruence to h
  let A_poly : K[X] := ArithmeticEuler.normLinear (K := K) (u⁻¹).val
  have hmk_A : Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ (m + 1)}) A_poly = h.val := by
    have h1 : orbitResidueUnit (m + 1) u⁻¹ = h := by
      simpa only [frobeniusLabel, Equiv.symm_apply_apply] using hu_label
    rw [← h1]
    exact (IsUnit.unit_spec _).symm
  have hfin : Module.finrank K L = 2 * r := fixedSubfield_finrank K (2 * r) (by omega)
  have hA_map : A_poly.map (algebraMap K E) =
      ∏ i ∈ Finset.range (2 * r), (X - C (uE⁻¹ ^ (Fintype.card K ^ i))) := by
    have hL := ArithmeticEuler.map_normLinear_eq_frobenius_prod (K := K) (u⁻¹).val
    have hcomp : L.val.toRingHom.comp (algebraMap K L) = algebraMap K E := by
      ext t; rfl
    have hE := congrArg (Polynomial.map L.val.toRingHom) hL
    rw [Polynomial.map_map, hcomp, Polynomial.map_prod] at hE
    have hinvE : L.val.toRingHom (u⁻¹).val = uE⁻¹ := by
      have hm : L.val.toRingHom (u⁻¹).val * uE = 1 := by
        rw [← hu_eq]
        change ((u⁻¹).val * u.val : E) = 1
        exact congrArg Subtype.val u.inv_val
      exact eq_inv_of_mul_eq_one_left hm
    rw [hE, Fin.prod_univ_eq_prod_range (fun i =>
      ((X - C ((u⁻¹).val ^ (Fintype.card K ^ i))) : L[X]).map L.val.toRingHom), hfin]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_pow, Polynomial.map_C, map_pow, hinvE]
  have horbit := orbit_polynomial_of_tame_inverse (Fintype.card K) (2 * r) uE huE_ne
  have hA_split : A_poly.map (algebraMap K E) =
      C (∏ i ∈ Finset.range (2 * r), -(uE ^ (Fintype.card K ^ i)))⁻¹ *
        ∏ i ∈ Finset.range (2 * r), (1 - C (uE ^ (Fintype.card K ^ i)) * X) :=
    hA_map.trans horbit
  -- Identify tame scalar: ∏ -(uE^(q^i)) = algebraMap K E (labelC0 K m h)
  have hA_eval0 : A_poly.eval 0 = ((residueUnitEquiv K m).symm h).1.val := by
    have hrep := mk_unitRepPoly_symm K m h
    have hev := congrArg (evalZeroResidue K m) (hmk_A.trans hrep.symm)
    change A_poly.eval 0 = (unitRepPoly m ((residueUnitEquiv K m).symm h)).eval 0 at hev
    rw [hev, ← coeff_zero_eq_eval_zero, unitRepPoly_coeff_zero]
  have htame_scalar :
      (∏ i ∈ Finset.range (2 * r), -(uE ^ (Fintype.card K ^ i))) =
        algebraMap K E (labelC0 K m h) := by
    have hev := congrArg (fun p : E[X] => p.eval 0) hA_split
    rw [Polynomial.eval_zero_map, hA_eval0, eval_mul, eval_C, eval_prod] at hev
    have hprod1 : (∏ i ∈ Finset.range (2 * r), (1 - C (uE ^ (Fintype.card K ^ i)) * X).eval 0) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      simp
    rw [hprod1, mul_one] at hev
    have hinv := congrArg Inv.inv hev.symm
    rw [inv_inv, ← map_inv₀] at hinv
    exact hinv
  -- Identify principal factor modulo X^(m + 1)
  have hprinc_eq :
      ∏ i ∈ Finset.range (2 * r), (1 - C (uE ^ (Fintype.card K ^ i)) * X) =
        (C (labelC0 K m h) * A_poly).map (algebraMap K E) := by
    have hmul := congrArg (fun p : E[X] => C (algebraMap K E (labelC0 K m h)) * p) hA_split
    have hc_ne : algebraMap K E (labelC0 K m h) ≠ 0 := by
      rw [map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective]
      exact inv_ne_zero ((residueUnitEquiv K m).symm h).1.ne_zero
    rw [htame_scalar, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne, map_one, one_mul] at hmul
    rw [Polynomial.map_mul, Polynomial.map_C]
    exact hmul.symm
  have hprinc_mk :
      AdjoinRoot.mk ((X : E[X]) ^ (m + 1))
        (∏ i ∈ Finset.range (2 * r), (1 - C (uE ^ (Fintype.card K ^ i)) * X)) =
      AdjoinRoot.mk ((X : E[X]) ^ (m + 1)) ((labelAPoly K m h).map (algebraMap K E)) := by
    rw [hprinc_eq]
    apply sub_eq_zero.mp
    rw [← map_sub, AdjoinRoot.mk_eq_zero]
    have hdvdK : (X : K[X]) ^ (m + 1) ∣ A_poly - unitRepPoly m ((residueUnitEquiv K m).symm h) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (by rw [map_sub, hmk_A, mk_unitRepPoly_symm, sub_self]))
    have hdvdK' : (X : K[X]) ^ (m + 1) ∣ C (labelC0 K m h) * A_poly - labelAPoly K m h := by
      unfold labelAPoly
      rw [← mul_sub]
      exact hdvdK.mul_left _
    obtain ⟨Q_poly, hQ_poly⟩ := hdvdK'
    refine ⟨Q_poly.map (algebraMap K E), ?_⟩
    rw [← Polynomial.map_sub, hQ_poly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  -- Apply checked `LangTowerTwist.langStageTwist_eval_frobenius`
  have hbase : ∀ poly : K[X],
      g (langTowerBaseMap K (p ^ f) hq m poly) ^ ((Fintype.card K ^ r) ^ 2) =
        g (langTowerBaseMap K (p ^ f) hq m poly) := by
    intro poly
    rw [hQ_eq]
    exact point_base_frobenius (p ^ f) hq m (2 * r) uE g hg_base huE_fix poly
  have heta :
      g (langStage K (p ^ f) hq m).eta ^ ((Fintype.card K ^ r) ^ 2) =
        g (algebraMap K (LangTower K (p ^ f) hq m) (labelC0 K m h) *
          (langStage K (p ^ f) hq m).eta) := by
    rw [hQ_eq, point_tame_frobenius (p ^ f) hq m (2 * r) uE hqK g hg_base,
      htame_scalar, map_mul, hg_scalar]
  have hW : ∀ t ≤ m,
      g (langStageW K (p ^ f) hq m t) ^ ((Fintype.card K ^ r) ^ 2) =
        g (∑ j ∈ Finset.range (t + 1),
          algebraMap K (LangTower K (p ^ f) hq m) (labelA K m h j) *
            langStageW K (p ^ f) hq m (t - j)) := by
    let w : ℕ → E := fun t => g (langStageW K (p ^ f) hq m t)
    have hrec := point_wild_recurrence (p ^ f) hq m uE hqK g hg_base
    have hlang := pointWildPolynomial_lang m uE w hrec.1 hrec.2
    have hprod := principal_frobenius_product K E (m + 1) (2 * r) uE
      (AdjoinRoot.mk (X ^ (m + 1)) (pointWildPolynomial m w)) hlang
    rw [frobeniusOrbit_truncated_eq_map K E (m + 1) (2 * r) (pointWildPolynomial m w),
      hprinc_mk, ← map_mul] at hprod
    intro t ht
    have hcoord := principal_coords_of_mk_product (m + 1) ((Fintype.card K ^ r) ^ 2)
      (labelAPoly K m h) (pointWildPolynomial m w) w
      (fun j hj => pointWildPolynomial_coeff m w (by omega))
      (iterFrob K E (2 * r)) (fun x => by rw [iterFrob_apply, ← hQ_eq])
      hprod t (by omega)
    rw [map_sum]
    refine hcoord.trans ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, hg_scalar]
    rfl
  exact langStageTwist_eval_frobenius (F := K) (q := p ^ f) (hq := hq)
    p f rfl (labelC0 K m h) (labelC0_pow K (p ^ f) m hqK h)
    (labelA K m h) (labelA_zero K m h) (labelA_fix K (p ^ f) m hqK h)
    ((Fintype.card K ^ r) ^ 2) hQ_ne hQ_add m g hbase heta hW

end
end BinaryPrimeSums.LangTorsor

#print axioms BinaryPrimeSums.LangTorsor.fixedSubfield_finrank
#print axioms BinaryPrimeSums.LangTorsor.residueUnits_card_eq_langRank
#print axioms BinaryPrimeSums.LangTorsor.geomFibre_sum_card
#print axioms BinaryPrimeSums.LangTorsor.geomFibre_dictionary
#print axioms BinaryPrimeSums.LangTorsor.geomFibre_twist_eval
