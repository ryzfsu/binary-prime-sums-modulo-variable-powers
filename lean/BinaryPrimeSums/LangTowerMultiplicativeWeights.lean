/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.LangTowerDegree
public import BinaryPrimeSums.WeightedAdjoin

@[expose] public section

open Module Polynomial
namespace BinaryPrimeSums.LangTorsor
open LangBombieri
open scoped BigOperators

private theorem scaledPolyVal (F : Type*) [Field F] (N : ℕ) (_hN : 0 < N) :
    ∃ v : WeightedDeg F[X],
      v.val X = ↑N ∧ ∀ f : F[X], f ≠ 0 → v.val f = ↑(N * f.natDegree) := by
  classical
  let d : F[X] → WithBot ℕ := fun f => if f = 0 then ⊥ else ↑(N * f.natDegree)
  have hz (f : F[X]) : d f = ⊥ ↔ f = 0 := by
    by_cases hf : f = 0
    · simp [d, hf]
    · rw [show d f = ((N * f.natDegree : ℕ) : WithBot ℕ) by simp only [d, hf, ite_false]]
      exact ⟨fun hb => (WithBot.coe_ne_bot hb).elim, fun hz => (hf hz).elim⟩
  refine ⟨⟨d, by simp [d], hz, by simp [d], ?_, ?_⟩, by simp [d], ?_⟩
  · intro f g
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    by_cases hfg : f + g = 0
    · simp [d, hfg]
    simp only [d, hf, hg, hfg, ite_false]
    rcases le_total f.natDegree g.natDegree with h | h
    · apply le_max_of_le_right
      exact WithBot.coe_le_coe.mpr (Nat.mul_le_mul_left N ((natDegree_add_le f g).trans (max_eq_right h).le))
    · apply le_max_of_le_left
      exact WithBot.coe_le_coe.mpr (Nat.mul_le_mul_left N ((natDegree_add_le f g).trans (max_eq_left h).le))
  · intro f g
    by_cases hf : f = 0
    · simp [d, hf]
    by_cases hg : g = 0
    · simp [d, hg]
    simp only [d, hf, hg, mul_ne_zero hf hg, ite_false, natDegree_mul hf hg, Nat.mul_add]
    rfl
  · intro f hf
    simp [d, hf]

private theorem gcd_scale_dvd {a b d : ℕ} (ha : d ∣ a) (hb : d ∣ b) :
    ∀ k : ℕ, ∃ l : ℕ, Nat.gcd a b * k = d * l := by
  intro k
  obtain ⟨v, hv⟩ := Nat.dvd_gcd ha hb
  exact ⟨v*k, by rw [hv, Nat.mul_assoc]⟩

private theorem sep_tame (q D : ℕ) (hD : 0 < D) (i j : Fin (q-1))
    (h : i.val * D ≡ j.val * D [MOD (q-1)*D]) : i = j := by
  exact Fin.ext (by simpa only [Nat.ModEq, Nat.mul_mod_mul_right, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, Nat.mul_right_cancel_iff hD] using h)

private theorem sep_wild (q L d : ℕ) (hd : 0 < d) (hle : d ≤ L) (hL : q*d ∣ L)
    (i j : Fin q) (h : i.val * (L-d) ≡ j.val * (L-d) [MOD q*d]) : i = j := by
  have hId : i.val * L = i.val * (L-d) + i.val*d := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have hJd : j.val * L = j.val * (L-d) + j.val*d := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have zeroMod (k : ℕ) : k*L ≡ 0 [MOD q*d] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact hL.elim fun a ha => ⟨k*a, by rw [ha]; ring⟩
  have h'' := (zeroMod i.val).trans (zeroMod j.val).symm
  rw [hId,hJd] at h''
  have h''' := Nat.ModEq.add_left_cancel h h''
  exact Fin.ext (by simpa only [Nat.ModEq, Nat.mul_mod_mul_right, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, Nat.mul_right_cancel_iff hd] using h''')

private def wildTail {R : Type*} [CommRing R] {q : ℕ} (hq : 2 ≤ q) (b : Fin q) : R :=
  if b = ⟨1, hq⟩ then 1 else 0

private theorem wildPoly {R : Type*} [CommRing R] {q : ℕ} (hq : 2 ≤ q) (c : R) :
    generalStepPoly q c (wildTail hq) = stepPoly q 1 c := by
  classical
  have ht (b : Fin q) :
      C (wildTail hq b : R) * X ^ b.val =
        if b = ⟨1, hq⟩ then X else 0 := by
    split
    · rename_i hb
      subst b
      simp [wildTail]
    · rename_i hb
      simp [wildTail, hb]
  simp_rw [generalStepPoly, ht]
  simp [stepPoly, sub_right_comm]

private theorem tamePoly {R : Type*} [CommRing R] (e : ℕ) (c : R) :
    generalStepPoly e c (fun _ => 0) = stepPoly e 0 c := by
  simp [generalStepPoly, stepPoly]

private theorem wild_arithmetic {q D d : ℕ} (hq : 2 ≤ q) (hle : q*d ≤ D) :
    (q-1)*D + (D-q*d) = q*(D-d) := by
  have hqd : d ≤ q*d := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul, one_mul, Nat.mul_sub_left_distrib]
  have hD : D ≤ q*D := Nat.le_mul_of_pos_left _ (by omega)
  omega


private def scaledBasisWeight (q D d s : ℕ) (i : TowerDigit q s) : ℕ :=
  i.1.val * D + ∑ j : Fin s, (i.2 j).val * (D - q^j.val*d)

private theorem scaledBasisWeight_succ (q D d s : ℕ) (i : TowerDigit q s) (j : Fin q) :
    scaledBasisWeight q D d (s+1) (towerDigitSucc q s (i,j)) =
      scaledBasisWeight q D (q*d) s i + j.val * (D-d) := by
  unfold scaledBasisWeight
  rw [Fin.sum_univ_succ]
  simp only [towerDigitSucc, Fin.val_zero, pow_zero, one_mul,
    Fin.val_succ, pow_succ, Nat.mul_assoc]
  ac_rfl

variable (F : Type*) [Field F] (q : ℕ) (hq : 2 ≤ q)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem towerWeightedExists (D : ℕ) (hD : 0 < D) (s : ℕ) :
    ∀ d : ℕ, 0 < d → D = q^s*d →
    ∃ v : WeightedDeg (LangTower F q hq s),
      v.val (langStage F q hq s).u = ↑((q-1)*D) ∧
      v.val (langStage F q hq s).prev = ↑(D-d) ∧
      (∀ x : LangTower F q hq s, x ≠ 0 → ∃ k : ℕ, v.val x = ↑(d*k)) ∧
      (∀ f : F[X], f ≠ 0 → v.val (langTowerBaseMap F q hq s f) = ↑((q-1)*D*f.natDegree)) ∧
      (∀ i : TowerDigit q s, v.val (langPiBasis F q hq s i) = ↑(scaledBasisWeight q D d s i)) := by
  classical
  induction s with
  | zero =>
    intro d hd h
    have hdD : D = d := by simpa using h
    subst d
    let N := (q-1)*D
    have hN : 0 < N := Nat.mul_pos (by omega) hD
    obtain ⟨v, hu, hval⟩ := scaledPolyVal F N hN
    obtain ⟨w, wof, wroot, wrepr, wdvd⟩ :=
      weightedAdjoin_step v N hN
        (fun f hf => ⟨f.natDegree, hval f hf⟩)
        (q-1) (by omega) D (-Polynomial.X) (fun _ => 0)
        (by rw [v.val_neg, hu])
        (by intro b; rw [v.val_zero, WithBot.bot_add]; exact WithBot.bot_lt_coe _)
        (sep_tame q D hD)
    clear wrepr
    revert w wof wroot wdvd
    rw [tamePoly]
    intro w wof wroot wdvd
    refine ⟨w, (wof X).trans hu, ?_, ?_, ?_, ?_⟩
    · change w.val 1 = _
      rw [w.val_one, Nat.sub_self]
      rfl
    · intro x hx
      obtain ⟨k, hk⟩ := wdvd x hx
      obtain ⟨l, hl⟩ := gcd_scale_dvd (show D ∣ N from dvd_mul_left _ _) (dvd_refl D) k
      exact ⟨l, hk.trans (congrArg (fun n : ℕ => (n : WithBot ℕ)) hl)⟩
    · intro f hf
      change w.val (AdjoinRoot.of _ f) = _
      rw [wof, hval f hf]
    · intro i
      rw [langPiBasis_zero_apply]
      change w.val (AdjoinRoot.root _ ^ i.1.val) = _
      rw [w.val_pow_coe wroot]
      simp [scaledBasisWeight, Nat.mul_comm]
  | succ s ih =>
    intro d hd hD_eq
    have hD' : D = q^s*(q*d) := by rw [hD_eq, pow_succ, Nat.mul_assoc]
    have hqd : 0 < q*d := Nat.mul_pos (by omega) hd
    have hdiv : q*d ∣ D := ⟨q^s, by rw [hD', Nat.mul_comm]⟩
    have hle : q*d ≤ D := Nat.le_of_dvd hD hdiv
    have hdle : d ≤ D := (Nat.le_mul_of_pos_left _ (by omega)).trans hle
    have hwpos : 0 < D-d := by
      have : d < q*d := by nlinarith
      omega
    obtain ⟨v, hu, hp, hdvd, hpoly, hbasis⟩ := ih (q*d) hqd hD'
    let t := langStage F q hq s
    have hc : v.val (-t.u * t.prev) = ↑(q*(D-d)) := by
      rw [v.val_mul, v.val_neg, hu, hp]
      exact congrArg (fun n : ℕ => (n : WithBot ℕ)) (wild_arithmetic hq hle)
    have hr (b : Fin q) :
        v.val (wildTail hq b) + ↑(b.val * (D-d)) < ↑(q*(D-d)) := by
      by_cases hb : b = ⟨1,hq⟩
      · subst b
        rw [show wildTail hq ⟨1,hq⟩ = (1 : t.Ring) by simp [wildTail], v.val_one]
        change ((0 : WithBot ℕ) + ↑(1 * (D-d))) < ↑(q*(D-d))
        rw [one_mul, zero_add]
        exact WithBot.coe_lt_coe.mpr (by nlinarith)
      · rw [show wildTail hq b = (0 : t.Ring) by simp [wildTail, hb], v.val_zero, WithBot.bot_add]
        exact WithBot.bot_lt_coe _
    obtain ⟨w, wof, wroot, wrepr, wdvd⟩ :=
      weightedAdjoin_step v (q*d) hqd hdvd q (by omega) (D-d) (-t.u*t.prev) (wildTail hq)
        hc hr (sep_wild q D d hd hdle hdiv)
    clear wrepr
    revert w wof wroot wdvd
    rw [wildPoly]
    intro w wof wroot wdvd
    refine ⟨w, (wof t.u).trans hu, wroot, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨k, hk⟩ := wdvd x hx
      obtain ⟨l, hl⟩ := gcd_scale_dvd (dvd_mul_left d q)
        (Nat.dvd_sub (dvd_trans (dvd_mul_left d q) hdiv) (dvd_refl d)) k
      exact ⟨l, hk.trans (congrArg (fun n : ℕ => (n : WithBot ℕ)) hl)⟩
    · intro f hf
      change w.val (AdjoinRoot.of _ (langTowerBaseMap F q hq s f)) = _
      rw [wof, hpoly f hf]
    · intro i
      obtain ⟨⟨i,j⟩, rfl⟩ := (towerDigitSucc q s).surjective i
      rw [langPiBasis_succ_apply, w.val_mul, wof, hbasis, w.val_pow_coe wroot,
        scaledBasisWeight_succ]
      rfl

theorem langTower_isDomain (m : ℕ) : IsDomain (LangTower F q hq m) := by
  obtain ⟨v, _⟩ := towerWeightedExists F q hq (q^m) (by positivity) m 1 (by omega) (by simp)
  exact v.isDomain

#print axioms langTower_isDomain

private theorem tower_exists_monomial (m : ℕ) :
    ∃ v : WeightedDeg (LangTower F q hq m),
      (∀ c : F, c ≠ 0 → v.val (algebraMap F (LangTower F q hq m) c) = 0) ∧
      ∀ i, v.val (langMonomialBasis F q hq m i) = ↑(Bombieri.weight q m i) := by
  obtain ⟨v, _, _, _, hpoly, hbasis⟩ :=
    towerWeightedExists F q hq (q^m) (by positivity) m 1 (by omega) (by simp)
  refine ⟨v, ?_, ?_⟩
  · intro c hc
    change v.val (algebraMap F[X] (LangTower F q hq m) (C c)) = 0
    rw [langTower_algebraMap, hpoly _ (by simpa using hc), natDegree_C, Nat.mul_zero]
    rfl
  · intro i
    let : IsScalarTower F F[X] (LangTower F q hq m) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    change v.val ((Polynomial.basisMonomials F).smulTower (langPiBasis F q hq m) i) = _
    rw [Basis.smulTower_apply, Algebra.smul_def, langTower_algebraMap,
      v.val_mul, hpoly _ ((Polynomial.basisMonomials F).ne_zero i.1), hbasis]
    have hmono : (Polynomial.basisMonomials F) i.1 = X ^ i.1 := by
      rw [show (Polynomial.basisMonomials F) i.1 = monomial i.1 (1 : F) from congrFun (Polynomial.coe_basisMonomials F) i.1, ← X_pow_eq_monomial]
    simp only [hmono, natDegree_X_pow, scaledBasisWeight,
      Bombieri.weight, langRank, langBasisWeight, Nat.mul_one]
    rfl

private theorem val_sum_le {R ι : Type*} [CommRing R]
    (v : WeightedDeg R) (s : Finset ι) (g : ι → R) :
    v.val (∑ i ∈ s, g i) ≤ s.sup (fun i => v.val (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.val_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact (v.val_add_le _ _).trans (max_le le_sup_left (ih.trans le_sup_right))

private theorem val_add_eq_left {R : Type*} [CommRing R]
    (v : WeightedDeg R) {x y : R} (h : v.val y < v.val x) :
    v.val (x + y) = v.val x := by
  refine le_antisymm ((v.val_add_le x y).trans (max_le le_rfl h.le)) ?_
  by_contra hlt
  push Not at hlt
  have hle := v.val_add_le (x+y) (-y)
  rw [add_neg_cancel_right, v.val_neg] at hle
  exact not_le_of_gt (max_lt hlt h) hle

private theorem val_eq_sup_of_basis {R F ι : Type*} [Field F] [CommRing R] [Algebra F R]
    (v : WeightedDeg R) (b : Basis ι F R) (w : ι → ℕ) (hw : Function.Injective w)
    (hscalar : ∀ c : F, c ≠ 0 → v.val (algebraMap F R c) = 0)
    (hb : ∀ i, v.val (b i) = ↑(w i)) (x : R) :
    v.val x = (b.repr x).support.sup (fun i => (w i : WithBot ℕ)) := by
  classical
  let s := (b.repr x).support
  let g := fun i => (b.repr x i) • b i
  change v.val x = s.sup _
  have hx : (∑ i ∈ s, g i) = x := by exact b.linearCombination_repr x
  have hterm (i : ι) (hi : i ∈ s) : v.val (g i) = ↑(w i) := by
    have hne := Finsupp.mem_support_iff.mp hi
    simp only [g, Algebra.smul_def, v.val_mul, hscalar _ hne, hb, zero_add]
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup s hs (fun i => (w i : WithBot ℕ))
    rw [hmax, ← hx, ← Finset.add_sum_erase s g hi]
    refine (val_add_eq_left v ?_).trans (hterm i hi)
    refine (val_sum_le v _ _).trans_lt ?_
    have hb0 : ⊥ < v.val (g i) := by rw [hterm i hi]; exact WithBot.bot_lt_coe _
    rw [Finset.sup_lt_iff hb0]
    intro j hj
    have hjs := Finset.mem_of_mem_erase hj
    rw [hterm j hjs, hterm i hi]
    refine lt_of_le_of_ne ?_ ?_
    · rw [← hmax]
      exact Finset.le_sup (f := fun i => (w i : WithBot ℕ)) hjs
    · intro he
      exact (Finset.ne_of_mem_erase hj) (hw (WithBot.coe_injective he))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hx ⊢
    simpa [v.val_zero] using congrArg v.val hx.symm

theorem towerWeightedDegree_mul (m : ℕ) (x y : LangTower F q hq m) :
    towerWeightedDegree F q m hq (x*y) =
      towerWeightedDegree F q m hq x + towerWeightedDegree F q m hq y := by
  obtain ⟨v, hscalar, hb⟩ := tower_exists_monomial F q hq m
  have h (z : LangTower F q hq m) : v.val z = towerWeightedDegree F q m hq z :=
    val_eq_sup_of_basis v _ _ (Bombieri.weight_injective q m hq) hscalar hb z
  rw [← h, ← h, ← h, v.val_mul]

theorem towerWeightedDegree_pow (m : ℕ) (x : LangTower F q hq m) (n : ℕ) :
    towerWeightedDegree F q m hq (x^n) = n • towerWeightedDegree F q m hq x := by
  obtain ⟨v, hscalar, hb⟩ := tower_exists_monomial F q hq m
  have h (z : LangTower F q hq m) : v.val z = towerWeightedDegree F q m hq z :=
    val_eq_sup_of_basis v _ _ (Bombieri.weight_injective q m hq) hscalar hb z
  rw [← h, ← h, v.val_pow]

#print axioms towerWeightedDegree_mul
#print axioms towerWeightedDegree_pow
end BinaryPrimeSums.LangTorsor
