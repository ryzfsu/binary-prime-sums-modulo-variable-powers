/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangTowerDegree

/-!
# Twisting the Lang tower

Constructs the twist at each stage, controls its effect on the monomial
basis, and identifies its evaluation with the appropriate Frobenius power.
-/

@[expose] public section

open Module Polynomial
open scoped BigOperators

namespace BinaryPrimeSums.LangTorsor

section StageGenerators

variable (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q)

/-- Canonical inclusion of stage `s` into stage `s + 1` of the `q`-Lang tower. -/
noncomputable def langStageStepMap (s : ℕ) :
    LangTower F q hq s →+* LangTower F q hq (s + 1) :=
  let prev := langStage F q hq s
  AdjoinRoot.of (stepPoly q 1 (-prev.u * prev.prev))

theorem langStageStepMap_baseMap (s : ℕ) (g : F[X]) :
    langStageStepMap F q hq s (langTowerBaseMap F q hq s g) =
      langTowerBaseMap F q hq (s + 1) g := rfl

theorem langStageStepMap_algebraMap (s : ℕ) (c : F) :
    langStageStepMap F q hq s (algebraMap F (LangTower F q hq s) c) =
      algebraMap F (LangTower F q hq (s + 1)) c := by
  change langStageStepMap F q hq s (algebraMap F[X] (LangTower F q hq s) (C c)) =
    algebraMap F[X] (LangTower F q hq (s + 1)) (C c)
  rw [langTower_algebraMap F q hq s, langTower_algebraMap F q hq (s + 1)]
  rfl

/-- The `t`-th wild generator `w_t` (`w_0 = 1`, `w_s = prev`) realized inside stage `s`. -/
noncomputable def langStageW : (s : ℕ) → ℕ → LangTower F q hq s
  | 0, _ => 1
  | s + 1, t =>
    if t = s + 1 then (langStage F q hq (s + 1)).prev
    else langStageStepMap F q hq s (langStageW s t)

theorem langStageW_zero (s : ℕ) : langStageW F q hq s 0 = 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp [langStageW, ih]

theorem langStageW_self (s : ℕ) :
    langStageW F q hq s s = (langStage F q hq s).prev := by
  cases s with
  | zero => rfl
  | succ s => simp [langStageW]

theorem langStageW_of_le {s t : ℕ} (ht : t ≤ s) :
    langStageW F q hq (s + 1) t = langStageStepMap F q hq s (langStageW F q hq s t) := by
  have hne : t ≠ s + 1 := by omega
  simp [langStageW, hne]

theorem langStageW_rel {s t : ℕ} (ht : t < s) :
    langStageW F q hq s (t + 1) ^ q - langStageW F q hq s (t + 1) =
      -(langStage F q hq s).u * langStageW F q hq s t := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hts : t = s
    · subst t
      rw [langStageW_self F q hq (s + 1), langStageW_of_le F q hq le_rfl,
        langStageW_self F q hq s]
      exact langStage_prev_eq F q hq s
    · have ht' : t < s := by omega
      rw [langStageW_of_le F q hq (by omega : t + 1 ≤ s),
        langStageW_of_le F q hq (by omega : t ≤ s)]
      change langStageStepMap F q hq s (langStageW F q hq s (t + 1)) ^ q -
          langStageStepMap F q hq s (langStageW F q hq s (t + 1)) =
        -(langStageStepMap F q hq s (langStage F q hq s).u) *
          langStageStepMap F q hq s (langStageW F q hq s t)
      rw [← map_pow, ← map_sub, ih ht', map_mul, map_neg]

set_option backward.isDefEq.respectTransparency false in
/-- Explicit product formula for `langPiBasis F q hq m d` in terms of `eta` and `langStageW`. -/
theorem langPiBasis_eq_prod (m : ℕ) (d : TowerDigit q m) :
    langPiBasis F q hq m d =
      (langStage F q hq m).eta ^ d.1.val *
        ∏ j : Fin m, (langStageW F q hq m (m - j.val)) ^ (d.2 j).val := by
  induction m with
  | zero =>
    rw [langPiBasis_zero_apply]
    simp
  | succ m ih =>
    let p := (towerDigitSucc q m).symm d
    have hd : d = towerDigitSucc q m p := ((towerDigitSucc q m).apply_symm_apply d).symm
    rw [hd, langPiBasis_succ_apply]
    change langStageStepMap F q hq m (langPiBasis F q hq m p.1) *
        (langStage F q hq (m + 1)).prev ^ (p.2 : ℕ) = _
    rw [ih p.1, map_mul, map_pow, map_prod]
    have hprod_step :
        (∏ j : Fin m, langStageStepMap F q hq m (langStageW F q hq m (m - j.val) ^ (p.1.2 j).val)) =
          ∏ j : Fin m, (langStageW F q hq (m + 1) (m - j.val)) ^ (p.1.2 j).val := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, langStageW_of_le F q hq (Nat.sub_le m j.val)]
    rw [hprod_step, ← langStageW_self F q hq (m + 1)]
    have heta_step : langStageStepMap F q hq m (langStage F q hq m).eta =
        (langStage F q hq (m + 1)).eta := rfl
    rw [heta_step]
    have hrhs_prod :
        (∏ k : Fin (m + 1),
            (langStageW F q hq (m + 1) (m + 1 - k.val)) ^ ((towerDigitSucc q m p).2 k).val) =
          (langStageW F q hq (m + 1) (m + 1)) ^ (p.2 : ℕ) *
            ∏ j : Fin m, (langStageW F q hq (m + 1) (m - j.val)) ^ (p.1.2 j).val := by
      rw [Fin.prod_univ_succ]
      simp only [towerDigitSucc, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
        Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [hrhs_prod]
    change (langStage F q hq (m + 1)).eta ^ p.1.1.val *
        (∏ j : Fin m, (langStageW F q hq (m + 1) (m - j.val)) ^ (p.1.2 j).val) *
        (langStageW F q hq (m + 1) (m + 1)) ^ (p.2 : ℕ) =
      (langStage F q hq (m + 1)).eta ^ p.1.1.val *
        ((langStageW F q hq (m + 1) (m + 1)) ^ (p.2 : ℕ) *
          ∏ j : Fin m, (langStageW F q hq (m + 1) (m - j.val)) ^ (p.1.2 j).val)
    ring

end StageGenerators

section BoundedTriangularHelpers

private theorem finset_sum_pow_of_add_pow {S ι : Type*} [CommSemiring S]
    (q : ℕ) (hq : q ≠ 0) (hq_add : ∀ x y : S, (x + y) ^ q = x ^ q + y ^ q)
    (s : Finset ι) (f : ι → S) :
    (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, (f i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hq_add, ih]

private theorem add_pow_prime_pow_aux {A : Type*} [CommRing A]
    (p : ℕ) [Fact p.Prime] [CharP A p] :
    ∀ (f : ℕ) (x y : A), (x + y) ^ (p ^ f) = x ^ (p ^ f) + y ^ (p ^ f)
  | 0, x, y => by simp
  | f + 1, x, y => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_prime_pow_aux p f x y, add_pow_char]

private theorem langTower_add_pow_q (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q)
    {p f : ℕ} [Fact p.Prime] [CharP F p] (hq_eq : q = p ^ f)
    (s : ℕ) (x y : LangTower F q hq s) :
    (x + y) ^ q = x ^ q + y ^ q := by
  haveI : CharP (LangTower F q hq s) p :=
    charP_of_injective_algebraMap (algebraMap F (LangTower F q hq s)).injective p
  calc
    (x + y) ^ q = (x + y) ^ (p ^ f) := congrArg (fun n : ℕ => (x + y) ^ n) hq_eq
    _ = x ^ (p ^ f) + y ^ (p ^ f) := add_pow_prime_pow_aux p f x y
    _ = x ^ q + y ^ q := by
      rw [congrArg (fun n : ℕ => x ^ n) hq_eq, congrArg (fun n : ℕ => y ^ n) hq_eq]

private theorem triangular_twist_relation_le {S : Type*} [CommRing S]
    (q : ℕ) (hq : q ≠ 0) (hq_add : ∀ x y : S, (x + y) ^ q = x ^ q + y ^ q)
    (u : S) (w : ℕ → S) (hw0 : w 0 = 1) (j : ℕ)
    (hw : ∀ t : ℕ, t ≤ j → w (t + 1) ^ q - w (t + 1) = -u * w t)
    (a : ℕ → S) (ha_fix : ∀ t : ℕ, a t ^ q = a t) :
    (∑ t ∈ Finset.range (j + 2), a t * w (j + 1 - t)) ^ q -
        (∑ t ∈ Finset.range (j + 2), a t * w (j + 1 - t)) =
      -u * (∑ t ∈ Finset.range (j + 1), a t * w (j - t)) := by
  rw [finset_sum_pow_of_add_pow q hq hq_add, ← Finset.sum_sub_distrib]
  have hterm : ∀ t ∈ Finset.range (j + 2),
      (a t * w (j + 1 - t)) ^ q - a t * w (j + 1 - t) =
        a t * (w (j + 1 - t) ^ q - w (j + 1 - t)) := by
    intro t _
    rw [mul_pow, ha_fix t, ← mul_sub]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ]
  have hlast : a (j + 1) * (w (j + 1 - (j + 1)) ^ q - w (j + 1 - (j + 1))) = 0 := by
    rw [Nat.sub_self, hw0, one_pow, sub_self, mul_zero]
  rw [hlast, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht_le : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hsub : j + 1 - t = (j - t) + 1 := by omega
  rw [hsub, hw (j - t) (Nat.sub_le j t)]
  ring

private theorem triangular_twist_stepPoly_eval₂_le {R S : Type*} [CommRing R] [CommRing S]
    (q : ℕ) (hq : q ≠ 0) (hq_add : ∀ x y : S, (x + y) ^ q = x ^ q + y ^ q)
    (ofR : R →+* S) (twistR : R →+* R)
    (uR wPrev prevSum : R) (htwist_u : twistR uR = uR) (htwist_prev : twistR wPrev = prevSum)
    (w : ℕ → S) (hw0 : w 0 = 1) (j : ℕ)
    (hw : ∀ t : ℕ, t ≤ j → w (t + 1) ^ q - w (t + 1) = -(ofR uR) * w t)
    (a : ℕ → S) (ha_fix : ∀ t : ℕ, a t ^ q = a t)
    (hprev : ∑ t ∈ Finset.range (j + 1), a t * w (j - t) = ofR prevSum) :
    Polynomial.eval₂ (ofR.comp twistR)
        (∑ t ∈ Finset.range (j + 2), a t * w (j + 1 - t))
        (stepPoly q 1 (-uR * wPrev)) = 0 := by
  unfold stepPoly
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_C]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, RingHom.comp_apply, map_one, one_mul,
    map_mul, map_neg, htwist_u, htwist_prev]
  rw [triangular_twist_relation_le q hq hq_add (ofR uR) w hw0 j hw a ha_fix, hprev]
  ring

end BoundedTriangularHelpers

section ConcreteTwist

variable (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q)

/-- Stage-`s` concrete twist ring endomorphism together with its action on `F[X]`, `u`, `eta`,
and every wild generator `langStageW F q hq s t` (`t ≤ s`). -/
structure LangStageTwistData (c0 : F) (a : ℕ → F) (s : ℕ) where
  toRingHom : LangTower F q hq s →+* LangTower F q hq s
  map_baseMap : ∀ g : F[X], toRingHom (langTowerBaseMap F q hq s g) = langTowerBaseMap F q hq s g
  map_u : toRingHom (langStage F q hq s).u = (langStage F q hq s).u
  map_eta : toRingHom (langStage F q hq s).eta =
    algebraMap F (LangTower F q hq s) c0 * (langStage F q hq s).eta
  map_W : ∀ t ≤ s, toRingHom (langStageW F q hq s t) =
    ∑ k ∈ Finset.range (t + 1),
      algebraMap F (LangTower F q hq s) (a k) * langStageW F q hq s (t - k)

set_option backward.isDefEq.respectTransparency false in
theorem langStageTwistStep_eval₂ (p f : ℕ) [Fact p.Prime] [CharP F p] (hq_eq : q = p ^ f)
    (c0 : F) (a : ℕ → F) (ha_fix : ∀ t : ℕ, a t ^ q = a t)
    (s : ℕ) (ih : LangStageTwistData F q hq c0 a s) :
    Polynomial.eval₂ ((langStageStepMap F q hq s).comp ih.toRingHom)
      (∑ k ∈ Finset.range (s + 2),
        algebraMap F (LangTower F q hq (s + 1)) (a k) *
          langStageW F q hq (s + 1) (s + 1 - k))
      (stepPoly q 1 (-(langStage F q hq s).u * (langStage F q hq s).prev)) = 0 := by
  let prev := langStage F q hq s
  let ofP : prev.Ring →+* LangTower F q hq (s + 1) := langStageStepMap F q hq s
  let prevSum : LangTower F q hq s :=
    ∑ k ∈ Finset.range (s + 1),
      algebraMap F (LangTower F q hq s) (a k) * langStageW F q hq s (s - k)
  have htwist_prev : ih.toRingHom prev.prev = prevSum := by
    rw [← langStageW_self F q hq s]
    exact ih.map_W s le_rfl
  have hprev_eq :
      (∑ k ∈ Finset.range (s + 1),
          algebraMap F (LangTower F q hq (s + 1)) (a k) *
            langStageW F q hq (s + 1) (s - k)) = ofP prevSum := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, langStageStepMap_algebraMap F q hq s,
      langStageW_of_le F q hq (Nat.sub_le s k)]
  exact triangular_twist_stepPoly_eval₂_le q (by omega)
    (langTower_add_pow_q F q hq hq_eq (s + 1))
    ofP ih.toRingHom prev.u prev.prev prevSum ih.map_u htwist_prev
    (langStageW F q hq (s + 1)) (langStageW_zero F q hq (s + 1)) s
    (fun t ht => langStageW_rel F q hq (by omega))
    (fun k => algebraMap F (LangTower F q hq (s + 1)) (a k))
    (fun k => by rw [← map_pow, ha_fix k])
    hprev_eq

set_option backward.isDefEq.respectTransparency false in
/-- **Concrete Stage-by-Stage Twist Construction (Opus Lemma B4)**:
Constructs the triangular `q`-Lang tower endomorphism at every stage `s` for any tame factor
`c0 ^ (q - 1) = 1` and `q`-fixed principal-unit coefficients `a 0 = 1`, `a t ^ q = a t`. -/
noncomputable def langStageTwistData (p f : ℕ) [Fact p.Prime] [CharP F p] (hq_eq : q = p ^ f)
    (c0 : F) (hc0 : c0 ^ (q - 1) = 1)
    (a : ℕ → F) (ha0 : a 0 = 1) (ha_fix : ∀ t : ℕ, a t ^ q = a t) :
    (s : ℕ) → LangStageTwistData F q hq c0 a s
  | 0 =>
    let P0 : F[X][X] := stepPoly (q - 1) 0 (-Polynomial.X)
    let θ0 : LangTower F q hq 0 := algebraMap F (LangTower F q hq 0) c0 * (langStage F q hq 0).eta
    have hθ0_eq : Polynomial.eval₂ (AdjoinRoot.of P0) θ0 P0 = 0 := by
      unfold P0 stepPoly
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_C]
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X, map_zero, zero_mul, sub_zero, map_neg]
      change (algebraMap F (LangTower F q hq 0) c0 * (langStage F q hq 0).eta) ^ (q - 1) -
          -(langStage F q hq 0).u = 0
      rw [mul_pow, ← map_pow, hc0, map_one, one_mul, langStage_eta_pow F q hq 0, sub_self]
    let φ0 : LangTower F q hq 0 →+* LangTower F q hq 0 :=
      AdjoinRoot.lift (AdjoinRoot.of P0) θ0 hθ0_eq
    { toRingHom := φ0
      map_baseMap := fun g => AdjoinRoot.lift_of hθ0_eq
      map_u := AdjoinRoot.lift_of hθ0_eq
      map_eta := AdjoinRoot.lift_root hθ0_eq
      map_W := fun t ht => by
        have ht0 : t = 0 := by omega
        subst ht0
        change φ0 1 = _
        rw [map_one, Finset.sum_range_one, ha0, map_one, one_mul]
        rfl }
  | s + 1 =>
    let ih := langStageTwistData p f hq_eq c0 hc0 a ha0 ha_fix s
    let prev := langStage F q hq s
    let θ' : LangTower F q hq (s + 1) :=
      ∑ k ∈ Finset.range (s + 2),
        algebraMap F (LangTower F q hq (s + 1)) (a k) *
          langStageW F q hq (s + 1) (s + 1 - k)
    let hθ'_eq := langStageTwistStep_eval₂ F q hq p f hq_eq c0 a ha_fix s ih
    let φ : LangTower F q hq (s + 1) →+* LangTower F q hq (s + 1) :=
      AdjoinRoot.lift ((langStageStepMap F q hq s).comp ih.toRingHom) θ' hθ'_eq
    have hφ_of : ∀ z : LangTower F q hq s,
        φ (langStageStepMap F q hq s z) = langStageStepMap F q hq s (ih.toRingHom z) :=
      fun z => AdjoinRoot.lift_of hθ'_eq
    have hφ_root : φ (langStage F q hq (s + 1)).prev = θ' :=
      AdjoinRoot.lift_root hθ'_eq
    { toRingHom := φ
      map_baseMap := fun g => by
        change φ (langStageStepMap F q hq s (langTowerBaseMap F q hq s g)) =
          langStageStepMap F q hq s (langTowerBaseMap F q hq s g)
        rw [hφ_of, ih.map_baseMap g]
      map_u := by
        change φ (langStageStepMap F q hq s prev.u) = langStageStepMap F q hq s prev.u
        rw [hφ_of, ih.map_u]
      map_eta := by
        change φ (langStageStepMap F q hq s prev.eta) =
          algebraMap F (LangTower F q hq (s + 1)) c0 * langStageStepMap F q hq s prev.eta
        rw [hφ_of, ih.map_eta, map_mul, langStageStepMap_algebraMap F q hq s]
      map_W := fun t ht => by
        by_cases hteq : t = s + 1
        · subst hteq
          rw [langStageW_self F q hq (s + 1)]
          exact hφ_root
        · have htle : t ≤ s := by omega
          rw [langStageW_of_le F q hq htle, hφ_of, ih.map_W t htle, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, langStageStepMap_algebraMap F q hq s,
            langStageW_of_le F q hq (by omega)] }

set_option backward.isDefEq.respectTransparency false in
theorem langStageTwist_stepMap (p f : ℕ) [Fact p.Prime] [CharP F p] (hq_eq : q = p ^ f)
    (c0 : F) (hc0 : c0 ^ (q - 1) = 1)
    (a : ℕ → F) (ha0 : a 0 = 1) (ha_fix : ∀ t : ℕ, a t ^ q = a t)
    (s : ℕ) (x : LangTower F q hq s) :
    (langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix (s + 1)).toRingHom
        (langStageStepMap F q hq s x) =
      langStageStepMap F q hq s
        ((langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix s).toRingHom x) :=
  AdjoinRoot.lift_of
    (langStageTwistStep_eval₂ F q hq p f hq_eq c0 a ha_fix s
      (langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix s))

/-- The stage-`m` concrete twist promoted to an `F`-algebra endomorphism. -/
noncomputable def langTowerTwistAlgHom (p f : ℕ) [Fact p.Prime] [CharP F p] (hq_eq : q = p ^ f)
    (c0 : F) (hc0 : c0 ^ (q - 1) = 1)
    (a : ℕ → F) (ha0 : a 0 = 1) (ha_fix : ∀ t : ℕ, a t ^ q = a t) (m : ℕ) :
    LangTower F q hq m →ₐ[F] LangTower F q hq m :=
  let d := langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix m
  { d.toRingHom with
    commutes' := fun c => by
      change d.toRingHom (algebraMap F[X] (LangTower F q hq m) (C c)) =
        algebraMap F[X] (LangTower F q hq m) (C c)
      rw [langTower_algebraMap F q hq m]
      exact d.map_baseMap (C c) }

/-- The stage-`m` concrete twist as an `F`-linear map (exact type for `TowerAuxiliary`). -/
noncomputable def langTowerTwistLinearMap (p f : ℕ) [Fact p.Prime] [CharP F p] (hq_eq : q = p ^ f)
    (c0 : F) (hc0 : c0 ^ (q - 1) = 1)
    (a : ℕ → F) (ha0 : a 0 = 1) (ha_fix : ∀ t : ℕ, a t ^ q = a t) (m : ℕ) :
    LangTower F q hq m →ₗ[F] LangTower F q hq m :=
  (langTowerTwistAlgHom F q hq p f hq_eq c0 hc0 a ha0 ha_fix m).toLinearMap

end ConcreteTwist

section WeightCertificate

variable (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q)

private theorem towerWeightedDegree_smul_le (m : ℕ) (c : F) (x : LangTower F q hq m) :
    towerWeightedDegree F q m hq (c • x) ≤ towerWeightedDegree F q m hq x := by
  classical
  unfold towerWeightedDegree
  let b := langMonomialBasis F q hq m
  refine Finset.sup_le fun i hi => ?_
  rw [map_smul] at hi
  exact Finset.le_sup (f := fun i => (Bombieri.weight q m i : WithBot ℕ))
    (Finsupp.support_smul hi)

private theorem towerWeightedDegree_finset_sum_le {ι : Type*} (m : ℕ)
    (s : Finset ι) (g : ι → LangTower F q hq m) :
    towerWeightedDegree F q m hq (∑ i ∈ s, g i) ≤
      s.sup (fun i => towerWeightedDegree F q m hq (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sup_empty]
    exact ((towerWeightedDegree_eq_bot_iff F q m hq 0).mpr rfl).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (towerWeightedDegree_add_le F q m hq _ _).trans (max_le le_sup_left (ih.trans le_sup_right))

private theorem towerWeightedDegree_pow_le (m : ℕ)
    (hmul : ∀ x y : LangTower F q hq m,
      towerWeightedDegree F q m hq (x * y) =
        towerWeightedDegree F q m hq x + towerWeightedDegree F q m hq y)
    (hone : towerWeightedDegree F q m hq 1 = 0)
    {x : LangTower F q hq m} {w : ℕ} (hx : towerWeightedDegree F q m hq x ≤ ↑w) :
    ∀ k : ℕ, towerWeightedDegree F q m hq (x ^ k) ≤ ↑(k * w)
  | 0 => by
    rw [pow_zero, hone, Nat.zero_mul]
    rfl
  | k + 1 => by
    rw [pow_succ, hmul]
    have ih := towerWeightedDegree_pow_le m hmul hone hx k
    have hadd : towerWeightedDegree F q m hq (x ^ k) + towerWeightedDegree F q m hq x ≤
        (↑(k * w) : WithBot ℕ) + ↑w := add_le_add ih hx
    refine hadd.trans ?_
    change WithBot.some (k * w + w) ≤ WithBot.some ((k + 1) * w)
    exact WithBot.coe_le_coe.mpr (by ring_nf; exact le_rfl)

private theorem towerWeightedDegree_prod_le {ι : Type*} (m : ℕ)
    (hmul : ∀ x y : LangTower F q hq m,
      towerWeightedDegree F q m hq (x * y) =
        towerWeightedDegree F q m hq x + towerWeightedDegree F q m hq y)
    (hone : towerWeightedDegree F q m hq 1 = 0)
    (s : Finset ι) (f : ι → LangTower F q hq m) (w : ι → ℕ)
    (hf : ∀ i ∈ s, towerWeightedDegree F q m hq (f i) ≤ ↑(w i)) :
    towerWeightedDegree F q m hq (∏ i ∈ s, f i) ≤ ↑(∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, hone]
    rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hmul]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd : towerWeightedDegree F q m hq (f a) +
        towerWeightedDegree F q m hq (∏ i ∈ s, f i) ≤
        (↑(w a) : WithBot ℕ) + ↑(∑ i ∈ s, w i) := add_le_add h1 h2
    exact hadd

set_option backward.isDefEq.respectTransparency false in
private theorem langMonomialBasis_apply_eq (m : ℕ) (n : ℕ) (d : TowerDigit q m) :
    langMonomialBasis F q hq m (n, d) =
      langTowerBaseMap F q hq m (X ^ n) * langPiBasis F q hq m d := by
  letI : IsScalarTower F F[X] (LangTower F q hq m) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change ((Polynomial.basisMonomials F).smulTower (langPiBasis F q hq m)) (n, d) = _
  rw [Basis.smulTower_apply, Algebra.smul_def, langTower_algebraMap]
  have hmono : (Polynomial.basisMonomials F) n = X ^ n := by
    rw [show (Polynomial.basisMonomials F) n = monomial n (1 : F) from
      congrFun (Polynomial.coe_basisMonomials F) n, ← X_pow_eq_monomial]
  rw [hmono]

set_option backward.isDefEq.respectTransparency false in
/-- Exact weighted degree of each concrete wild generator `langStageW F q hq m t` (`t ≤ m`). -/
theorem towerWeightedDegree_langStageW (m : ℕ)
    (hone : towerWeightedDegree F q m hq 1 = 0) {t : ℕ} (ht : t ≤ m) :
    towerWeightedDegree F q m hq (langStageW F q hq m t) = ↑(q ^ m - q ^ (m - t)) := by
  classical
  by_cases ht0 : t = 0
  · subst ht0
    rw [langStageW_zero, hone, Nat.sub_zero, Nat.sub_self]
    rfl
  · have ht_pos : 1 ≤ t := by omega
    let j₀ : Fin m := ⟨m - t, by omega⟩
    let d_t : TowerDigit q m :=
      (⟨0, by omega⟩, fun j => if j = j₀ then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    have hmono : langMonomialBasis F q hq m (0, d_t) = langStageW F q hq m t := by
      rw [langMonomialBasis_apply_eq, pow_zero, map_one, one_mul, langPiBasis_eq_prod]
      simp only [d_t, Fin.val_mk, pow_zero, one_mul]
      rw [Finset.prod_eq_single j₀]
      · have hsub : m - j₀.val = t := by dsimp [j₀]; omega
        simp [hsub]
      · intro j _ hj
        simp [hj]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
    rw [← hmono, towerWeightedDegree_monomial]
    have hwt : Bombieri.weight q m (0, d_t) = q ^ m - q ^ (m - t) := by
      dsimp only [Bombieri.weight, langBasisWeight, d_t]
      rw [Nat.mul_zero, zero_add, Nat.zero_mul, zero_add]
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hj
        simp [hj]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
    rw [hwt]

set_option backward.isDefEq.respectTransparency false in
/-- Exact weight certificate on every wild generator image `twist (langStageW m t)` (`t ≤ m`). -/
theorem langTowerTwist_W_weight_le (p f : ℕ) [Fact p.Prime] [CharP F p] (hq_eq : q = p ^ f)
    (c0 : F) (hc0 : c0 ^ (q - 1) = 1)
    (a : ℕ → F) (ha0 : a 0 = 1) (ha_fix : ∀ t : ℕ, a t ^ q = a t)
    (m : ℕ)
    (hone : towerWeightedDegree F q m hq 1 = 0)
    {t : ℕ} (ht : t ≤ m) :
    towerWeightedDegree F q m hq
        ((langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix m).toRingHom
          (langStageW F q hq m t)) ≤
      ↑(q ^ m - q ^ (m - t)) := by
  rw [(langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix m).map_W t ht]
  refine (towerWeightedDegree_finset_sum_le F q hq m (Finset.range (t + 1)) _).trans ?_
  refine Finset.sup_le fun k _ => ?_
  have hsmul :
      algebraMap F (LangTower F q hq m) (a k) * langStageW F q hq m (t - k) =
        (a k) • langStageW F q hq m (t - k) := (Algebra.smul_def _ _).symm
  rw [hsmul]
  refine (towerWeightedDegree_smul_le F q hq m (a k) _).trans ?_
  rw [towerWeightedDegree_langStageW F q hq m hone (by omega : t - k ≤ m)]
  change WithBot.some (q ^ m - q ^ (m - (t - k))) ≤ WithBot.some (q ^ m - q ^ (m - t))
  refine WithBot.coe_le_coe.mpr ?_
  have hpow : q ^ (m - t) ≤ q ^ (m - (t - k)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.sub_le_sub_left hpow (q ^ m)

set_option backward.isDefEq.respectTransparency false in
/-- **Concrete B4 Monomial Weight Certificate (for `TowerAuxiliary.tower_bombieri_auxiliary`)**:
For every basis monomial `b i = langMonomialBasis F q hq m i`,
`towerWeightedDegree (langTowerTwistLinearMap ... m (b i)) ≤ (Bombieri.weight q m i : WithBot ℕ)`. -/
theorem langTowerTwist_monomial_weight_le (p f : ℕ) [Fact p.Prime] [CharP F p] (hq_eq : q = p ^ f)
    (c0 : F) (hc0 : c0 ^ (q - 1) = 1)
    (a : ℕ → F) (ha0 : a 0 = 1) (ha_fix : ∀ t : ℕ, a t ^ q = a t)
    (m : ℕ)
    (hmul : ∀ x y : LangTower F q hq m,
      towerWeightedDegree F q m hq (x * y) =
        towerWeightedDegree F q m hq x + towerWeightedDegree F q m hq y)
    (hone : towerWeightedDegree F q m hq 1 = 0)
    (i : ℕ × TowerDigit q m) :
    towerWeightedDegree F q m hq
        (langTowerTwistLinearMap F q hq p f hq_eq c0 hc0 a ha0 ha_fix m
          (langMonomialBasis F q hq m i)) ≤
      (Bombieri.weight q m i : WithBot ℕ) := by
  let tw := langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix m
  change towerWeightedDegree F q m hq (tw.toRingHom (langMonomialBasis F q hq m i)) ≤ _
  rcases i with ⟨n, d⟩
  let d0 : TowerDigit q m := (d.1, fun _ => ⟨0, by omega⟩)
  have hd0_eq : langMonomialBasis F q hq m (n, d0) =
      langTowerBaseMap F q hq m (X ^ n) * (langStage F q hq m).eta ^ d.1.val := by
    rw [langMonomialBasis_apply_eq, langPiBasis_eq_prod]
    simp [d0]
  have htw_eq :
      tw.toRingHom (langMonomialBasis F q hq m (n, d)) =
        (c0 ^ d.1.val) •
          (langMonomialBasis F q hq m (n, d0) *
            ∏ j : Fin m, (tw.toRingHom (langStageW F q hq m (m - j.val))) ^ (d.2 j).val) := by
    rw [langMonomialBasis_apply_eq, langPiBasis_eq_prod, map_mul, tw.map_baseMap, map_mul,
      show tw.toRingHom ((langStage F q hq m).eta ^ d.1.val) =
        (tw.toRingHom (langStage F q hq m).eta) ^ d.1.val from map_pow _ _ _,
      tw.map_eta, map_prod, mul_pow,
      show (algebraMap F (LangTower F q hq m) c0) ^ d.1.val =
        algebraMap F (LangTower F q hq m) (c0 ^ d.1.val) from (map_pow _ _ _).symm,
      Algebra.smul_def, hd0_eq]
    have hprod :
        (∏ j : Fin m, tw.toRingHom (langStageW F q hq m (m - j.val) ^ (d.2 j).val)) =
          ∏ j : Fin m, (tw.toRingHom (langStageW F q hq m (m - j.val))) ^ (d.2 j).val :=
      Finset.prod_congr rfl fun j _ => map_pow _ _ _
    rw [hprod]
    ring
  rw [htw_eq]
  refine (towerWeightedDegree_smul_le F q hq m (c0 ^ d.1.val) _).trans ?_
  rw [hmul, towerWeightedDegree_monomial]
  have hprod_le :
      towerWeightedDegree F q m hq
          (∏ j : Fin m, (tw.toRingHom (langStageW F q hq m (m - j.val))) ^ (d.2 j).val) ≤
        ↑(∑ j : Fin m, (d.2 j).val * (q ^ m - q ^ j.val)) := by
    refine towerWeightedDegree_prod_le F q hq m hmul hone Finset.univ _ _ fun j _ => ?_
    have hj_sub : m - (m - j.val) = j.val := by omega
    have hW := langTowerTwist_W_weight_le F q hq p f hq_eq c0 hc0 a ha0 ha_fix m hone
      (Nat.sub_le m j.val)
    rw [hj_sub] at hW
    exact towerWeightedDegree_pow_le F q hq m hmul hone hW (d.2 j).val
  have htot := add_le_add (le_refl (Bombieri.weight q m (n, d0) : WithBot ℕ)) hprod_le
  refine htot.trans ?_
  change WithBot.some (Bombieri.weight q m (n, d0) +
      ∑ j : Fin m, (d.2 j).val * (q ^ m - q ^ j.val)) ≤
    WithBot.some (Bombieri.weight q m (n, d))
  refine WithBot.coe_le_coe.mpr ?_
  simp only [Bombieri.weight, langBasisWeight, d0, Fin.val_mk, Nat.zero_mul,
    Finset.sum_const_zero, add_zero, Nat.add_assoc]
  exact le_rfl

end WeightCertificate

section ConcreteFrobeniusTransfer

variable (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q)

set_option backward.isDefEq.respectTransparency false in
/-- **Concrete B4 Frobenius-Equals-Twist Identity**:
If `P : LangTower F q hq m →+* E` agrees with `Q`-Frobenius on `F[X]`, `eta`, and every
`langStageW m t` (`t ≤ m`), then `P y ^ Q = P (twist y)` for all `y : LangTower F q hq m`. -/
theorem langStageTwist_eval_frobenius {E : Type*} [CommRing E]
    (p f : ℕ) [Fact p.Prime] [CharP F p] (hq_eq : q = p ^ f)
    (c0 : F) (hc0 : c0 ^ (q - 1) = 1)
    (a : ℕ → F) (ha0 : a 0 = 1) (ha_fix : ∀ t : ℕ, a t ^ q = a t)
    (Q : ℕ) (hQ : Q ≠ 0) (hQ_add : ∀ x y : E, (x + y) ^ Q = x ^ Q + y ^ Q) :
    ∀ (m : ℕ) (P : LangTower F q hq m →+* E),
      (∀ g : F[X], P (langTowerBaseMap F q hq m g) ^ Q = P (langTowerBaseMap F q hq m g)) →
      P (langStage F q hq m).eta ^ Q =
        P (algebraMap F (LangTower F q hq m) c0 * (langStage F q hq m).eta) →
      (∀ t ≤ m, P (langStageW F q hq m t) ^ Q =
        P (∑ k ∈ Finset.range (t + 1),
          algebraMap F (LangTower F q hq m) (a k) * langStageW F q hq m (t - k))) →
      ∀ y : LangTower F q hq m,
        P y ^ Q = P ((langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix m).toRingHom y)
  | 0, P, hbase, heta, _ => by
    let P0 : F[X][X] := stepPoly (q - 1) 0 (-Polynomial.X)
    let tw0 := (langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix 0).toRingHom
    let frobHom : LangTower F q hq 0 →+* E :=
      { toFun := fun y => P y ^ Q
        map_one' := by simp
        map_mul' := fun x y => by simp [mul_pow]
        map_zero' := by simp [zero_pow hQ]
        map_add' := fun x y => by simp [hQ_add] }
    have heq : frobHom = P.comp tw0 := by
      apply AdjoinRoot.ringHom_ext (p := P0)
      · apply RingHom.ext
        intro g
        change P (langTowerBaseMap F q hq 0 g) ^ Q = P (tw0 (langTowerBaseMap F q hq 0 g))
        rw [(langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix 0).map_baseMap g]
        exact hbase g
      · change P (langStage F q hq 0).eta ^ Q = P (tw0 (langStage F q hq 0).eta)
        rw [(langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix 0).map_eta]
        exact heta
    intro y
    exact congrArg (fun φ : LangTower F q hq 0 →+* E => φ y) heq
  | m + 1, P, hbase, heta, hW => by
    let prev := langStage F q hq m
    let Pm : prev.Ring[X] := stepPoly q 1 (-prev.u * prev.prev)
    let ofP : LangTower F q hq m →+* LangTower F q hq (m + 1) := langStageStepMap F q hq m
    let tw := (langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix (m + 1)).toRingHom
    let twPrev := (langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix m).toRingHom
    have ih := langStageTwist_eval_frobenius p f hq_eq c0 hc0 a ha0 ha_fix Q hQ hQ_add m
      (P.comp ofP)
      (fun g => hbase g)
      (by
        change P (langStage F q hq (m + 1)).eta ^ Q =
          P (ofP (algebraMap F (LangTower F q hq m) c0 * prev.eta))
        rw [map_mul, langStageStepMap_algebraMap F q hq m]
        exact heta)
      (fun t ht => by
        have hWt := hW t (Nat.le_succ_of_le ht)
        rw [langStageW_of_le F q hq ht] at hWt
        refine hWt.trans ?_
        change P _ = P (langStageStepMap F q hq m _)
        congr 1
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, langStageStepMap_algebraMap F q hq m,
          langStageW_of_le F q hq (by omega)])
    let frobHom : LangTower F q hq (m + 1) →+* E :=
      { toFun := fun y => P y ^ Q
        map_one' := by simp
        map_mul' := fun x y => by simp [mul_pow]
        map_zero' := by simp [zero_pow hQ]
        map_add' := fun x y => by simp [hQ_add] }
    have heq : frobHom = P.comp tw := by
      apply AdjoinRoot.ringHom_ext (p := Pm)
      · apply RingHom.ext
        intro x
        change (P.comp ofP) x ^ Q = P (tw (langStageStepMap F q hq m x))
        rw [langStageTwist_stepMap F q hq p f hq_eq c0 hc0 a ha0 ha_fix m x]
        exact ih x
      · change P (langStage F q hq (m + 1)).prev ^ Q = P (tw (langStage F q hq (m + 1)).prev)
        rw [← langStageW_self F q hq (m + 1),
          (langStageTwistData F q hq p f hq_eq c0 hc0 a ha0 ha_fix (m + 1)).map_W (m + 1) le_rfl]
        exact hW (m + 1) le_rfl
    intro y
    exact congrArg (fun φ : LangTower F q hq (m + 1) →+* E => φ y) heq

end ConcreteFrobeniusTransfer

#print axioms langPiBasis_eq_prod
#print axioms langStageTwistData
#print axioms langTowerTwistLinearMap
#print axioms towerWeightedDegree_langStageW
#print axioms langTowerTwist_W_weight_le
#print axioms langTowerTwist_monomial_weight_le
#print axioms langStageTwist_eval_frobenius

end BinaryPrimeSums.LangTorsor
