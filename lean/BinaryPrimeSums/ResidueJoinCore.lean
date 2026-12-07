/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module

public import BinaryPrimeSums.Core.PairSupport
public import BinaryPrimeSums.Core.ArithmeticEuler

@[expose] public section

open Polynomial
namespace BinaryPrimeSums.ResidueClasses
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

abbrev UnitClass (M : Poly K) := Additive (Residue K M)ˣ

abbrev residueMap (M : Poly K) : Poly K →+* Residue K M :=
  Ideal.Quotient.mk (Ideal.span {M})

def admissible (M : Poly K) [Fintype (UnitClass M)] (A : Poly K) :
    Finset (UnitClass M) := by
  classical
  exact Finset.univ.filter (fun u => IsUnit (residueMap M A - (u.toMul : Residue K M)))

private theorem add_primes_mem_monics {m n : ℕ} (hmn : m < n)
    {P Q : Poly K} (hP : P ∈ primes K m) (hQ : Q ∈ primes K n) :
    P + Q ∈ monics K n := by
  obtain ⟨_, hp, _⟩ := ArithmeticEuler.mem_primes_iff.mp hP
  obtain ⟨hqmon, hq, _⟩ := ArithmeticEuler.mem_primes_iff.mp hQ
  have hpcoeff : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (hp ▸ hmn)
  have hqcoeff : Q.coeff n = 1 := hq ▸ hqmon.coeff_natDegree
  have hc : (P + Q).coeff n = 1 := by simp [coeff_add, hpcoeff, hqcoeff]
  have hdeg : (P + Q).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact (natDegree_add_le (p := P) (q := Q)).trans (max_le (hp ▸ hmn.le) hq.le)
    · simp [hc]
  exact ArithmeticEuler.mem_monics_iff.mpr ⟨by simpa [Monic, leadingCoeff, hdeg] using hc, hdeg⟩

/-- A hole budget for two prime projections gives a polynomial witness. -/
theorem exists_box_of_holes (M : Poly K) [Fintype (UnitClass M)]
    (A : Poly K) {m n : ℕ} (hmn : m < n)
    {I : Type*} [DecidableEq I] (key : Poly K → I)
    (S : Finset (UnitClass M)) (T : Finset (UnitClass M × I))
    (short : ∀ u ∉ S, ∃ P ∈ primes K m, residueMap M P = u.toMul.val)
    (long : ∀ v ∉ T, ∃ Q ∈ primes K n, residueMap M Q = v.1.toMul.val ∧ key Q = v.2)
    {Good : Poly K → Prop}
    (request : Poly K → I)
    (acceptable : ∀ P ∈ primes K m, ∀ Q ∈ primes K n, key Q = request P → Good (P + Q))
    (budget : S.card + T.card < (admissible M A).card) :
    ∃ P ∈ primes K m, ∃ Q ∈ primes K n,
      P + Q ∈ monics K n ∧ residueMap M (P + Q) = residueMap M A ∧ Good (P + Q) := by
  classical
  let choiceP (u : UnitClass M) : Poly K := if hu : u ∉ S then (short u hu).choose else 0
  let assignment (u : UnitClass M) : UnitClass M × I :=
    if hu : IsUnit (residueMap M A - u.toMul.val) then
      (Additive.ofMul hu.unit, request (choiceP u)) else (0, request (choiceP u))
  have hadm (u) (hu : u ∈ admissible M A) : IsUnit (residueMap M A - u.toMul.val) :=
    (Finset.mem_filter.mp hu).2
  have hfirst (u) (hu : u ∈ admissible M A) :
      (assignment u).1.toMul.val = residueMap M A - u.toMul.val := by
    simp [assignment, hadm u hu]
  have hinj : Set.InjOn assignment (↑(admissible M A) : Set (UnitClass M)) := by
    intro u hu v hv h
    change u.toMul = v.toMul
    apply Units.ext
    have h' := congrArg (fun w : UnitClass M × I => w.1.toMul.val) h
    rw [hfirst u hu, hfirst v hv] at h'
    exact sub_right_inj.mp h'
  obtain ⟨u, hu, hs, ht⟩ := pair_of_few_holes (admissible M A) S T assignment hinj budget
  have hp : choiceP u ∈ primes K m ∧ residueMap M (choiceP u) = u.toMul.val := by
    simpa [choiceP, hs] using (short u hs).choose_spec
  obtain ⟨Q, hQ, hr, hk⟩ := long (assignment u) ht
  have hreq : key Q = request (choiceP u) := by
    simpa [assignment, hadm u hu] using hk
  refine ⟨choiceP u, hp.1, Q, hQ, add_primes_mem_monics hmn hp.1 hQ, ?_,
    acceptable _ hp.1 Q hQ hreq⟩
  rw [map_add, hp.2, hr, hfirst u hu]
  abel

/-- The prime mass bound in the range where the error costs at most one half. -/
theorem half_mass {q : ℝ} (hq : 2 ≤ q) {j : ℕ} (hj : 4 ≤ j) :
    q ^ j / 2 ≤ q ^ j - 2 * Real.sqrt q ^ j := by
  have hq0 : 0 ≤ q := by linarith
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  have hs0 := Real.sqrt_nonneg q
  have hs1 : 1 ≤ Real.sqrt q := by
    by_contra! hn
    nlinarith
  have hpow : 4 ≤ Real.sqrt q ^ j := by
    calc
      4 ≤ q ^ 2 := by nlinarith
      _ = (Real.sqrt q ^ 2) ^ 2 := congrArg (fun x : ℝ => x ^ 2) hs.symm
      _ = Real.sqrt q ^ 4 := by ring
      _ ≤ Real.sqrt q ^ j := pow_le_pow_right₀ hs1 hj
  have hsq : (Real.sqrt q ^ j) ^ 2 = q ^ j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hs]
  nlinarith

/-- Numerical square loss from a positive half-mass and a root bound. -/
theorem holes_le_square_loss {q H c holes : ℝ} {j : ℕ} (hq : 0 < q)
    (_hH : 0 < H)
    (h : holes * (q ^ j / 2) ^ 2 ≤ H ^ 2 * (c * Real.sqrt q ^ j) ^ 2) :
    holes ≤ 4 * H ^ 2 * c ^ 2 / q ^ j := by
  have hsq : (Real.sqrt q ^ j) ^ 2 = q ^ j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hq.le]
  have hp : 0 < q ^ j := pow_pos hq _
  have hlo : holes * (q ^ j * q ^ j) ≤ 4 * H ^ 2 * c ^ 2 * q ^ j := by
    calc
      _ = 4 * (holes * (q ^ j / 2) ^ 2) := by ring
      _ ≤ 4 * (H ^ 2 * (c * Real.sqrt q ^ j) ^ 2) := by gcongr
      _ = _ := by rw [mul_pow, hsq]; ring
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_right _ hp
  simpa [mul_assoc] using hlo

#print axioms exists_box_of_holes
#print axioms half_mass
#print axioms holes_le_square_loss

end
end BinaryPrimeSums.ResidueClasses
