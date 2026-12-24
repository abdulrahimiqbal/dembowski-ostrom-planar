module

public import Mathlib
public import DembowskiOstromPlanar.ConjectureN3
public import DembowskiOstromPlanar.ClassificationN6N12

/-!
# Self-Contained Global Cyclotomic Proof of Stickelberger's Monomial Degree Bound
# and Unconditional Classifications of Planar Monomials over `F_{p^n}` (`n ∈ {1,2,3,2^k,6,12}`)

This module proves Beierle–Beyne's Stickelberger Monomial Degree Bound (Corollary 1.3 of
*Combinatorial Theory* 2025) **100% from first principles inside the single global cyclotomic
ring `O = 𝓞 (CyclotomicField (p * (p^n - 1)) ℚ)`** — with:
- ZERO `ℚ_p`, ZERO Hensel lifting, ZERO Witt vectors, ZERO `q × q` matrices, ZERO Galois theory,
- ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms!

Combining `planar_monomial_stickelberger_bound` with our arithmetic theorems from
`ReductionAndN2.lean`, `ConjectureN3.lean`, `CaseAEven.lean`, `BasePFamilies.lean`, and
`ClassificationN6N12.lean`, we obtain **unconditional end-to-end classifications** of planar
monomials `x ↦ x^d` directly from `IsPlanar`:
- `planar_monomial_p1` (`F_p`, `p ≥ 5`),
- `planar_monomial_p2` (`F_{p^2}`, `p ≥ 5`),
- `planar_monomial_p3` (`F_{p^3}`, `p > 5` — self-contained reproof of Bergman–Coulter–Villa 2022),
- `planar_monomial_pow2` (`F_{p^{2^k}}`, `p > 5` — self-contained formalization of Beierle–Beyne 2025),
- `planar_monomial_p6` (**NEW:** `F_{p^6}`, ALL primes `p > 5`),
- `planar_monomial_p12` (**NEW:** `F_{p^{12}}`, ALL primes `p > 5`).
-/

@[expose] public section

namespace DembowskiOstromPlanar

open Polynomial

/-! ## Section 1: Elementary Finite-Field Helpers (Absolute Trace, Power Sums, Binomial mod `p`) -/

/-- Elementary binomial coefficient modulo prime `p`:
`C(B, p^i) ≡ (B / p^i) % p (mod p)` (8-line proof in `(ZMod p)[X]`). -/
lemma choose_pow_mod_prime {p : ℕ} [Fact p.Prime] (i B : ℕ) :
    ((Nat.choose B (p ^ i) : ℕ) : ZMod p) = (((B / p ^ i) % p : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hpi_pos : 0 < p ^ i := pow_pos hp.pos i
  set Blo := B % p ^ i
  set Bi := (B / p ^ i) % p
  set Bhi := B / p ^ (i + 1)
  have hBlo_lt : Blo < p ^ i := Nat.mod_lt B hpi_pos
  have hB_eq : B = Blo + Bi * p ^ i + Bhi * p ^ (i + 1) := by
    have h1 : B = Blo + p ^ i * (B / p ^ i) := (Nat.mod_add_div B (p ^ i)).symm
    have h2 : B / p ^ i = Bi + p * (B / p ^ i / p) := (Nat.mod_add_div (B / p ^ i) p).symm
    have h3 : B / p ^ i / p = Bhi := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [h1, h2, h3, pow_succ]; ring
  -- Compare coeff (p^i) of (1 + X)^B in (ZMod p)[X]!
  have hlhs : ((1 + X : (ZMod p)[X]) ^ B).coeff (p ^ i) = ((Nat.choose B (p ^ i) : ℕ) : ZMod p) := by
    rw [add_comm, add_pow]
    have hsum : (∑ m ∈ Finset.range (B + 1), X ^ m * 1 ^ (B - m) * (B.choose m : (ZMod p)[X])).coeff (p ^ i) =
        ∑ m ∈ Finset.range (B + 1), (X ^ m * 1 ^ (B - m) * (B.choose m : (ZMod p)[X])).coeff (p ^ i) :=
      map_sum (Polynomial.lcoeff (ZMod p) (p ^ i)) _ _
    rw [hsum, Finset.sum_eq_single (p ^ i)]
    · rw [one_pow, mul_one, ← C_eq_natCast, mul_comm, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
    · intro k _ hk
      rw [one_pow, mul_one, ← C_eq_natCast, mul_comm, coeff_C_mul, coeff_X_pow, if_neg hk.symm, mul_zero]
    · intro hnot
      rw [Finset.mem_range] at hnot
      have hlt : B < p ^ i := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [← hlhs, hB_eq, pow_add, pow_add, mul_comm Bi (p ^ i), mul_comm Bhi (p ^ (i + 1)),
      pow_mul, pow_mul, add_pow_char_pow, add_pow_char_pow, one_pow, one_pow]
  -- Write (1 + X^(p^(i+1)))^Bhi = 1 + X^(p^(i+1)) * Q
  have hhi_decomp : ∃ Q : (ZMod p)[X], (1 + X ^ (p ^ (i + 1)) : (ZMod p)[X]) ^ Bhi =
      1 + X ^ (p ^ (i + 1)) * Q := by
    induction Bhi with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
        rcases ih with ⟨Q, hQ⟩
        refine ⟨1 + Q + X ^ (p ^ (i + 1)) * Q, ?_⟩
        rw [pow_succ, hQ]; ring
  -- Write (1 + X^(p^i))^Bi = 1 + Bi * X^(p^i) + X^(2 * p^i) * R
  have hmid_decomp : ∃ R : (ZMod p)[X], (1 + X ^ (p ^ i) : (ZMod p)[X]) ^ Bi =
      1 + (Bi : (ZMod p)[X]) * X ^ (p ^ i) + X ^ (2 * p ^ i) * R := by
    induction Bi with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
        rcases ih with ⟨R, hR⟩
        refine ⟨(k : (ZMod p)[X]) + R + X ^ (p ^ i) * R, ?_⟩
        rw [pow_succ, hR, Nat.cast_succ, two_mul, pow_add]; ring
  rcases hhi_decomp with ⟨Q, hQ⟩
  rcases hmid_decomp with ⟨R, hR⟩
  rw [hQ, hR]
  set P1 : (ZMod p)[X] := (1 + X) ^ Blo
  have hP1_deg : P1.natDegree < p ^ i := by
    calc P1.natDegree ≤ Blo * (1 + X : (ZMod p)[X]).natDegree := natDegree_pow_le
      _ ≤ Blo * 1 := by
          have : (1 + X : (ZMod p)[X]).natDegree ≤ 1 := by
            calc (1 + X : (ZMod p)[X]).natDegree
                ≤ max (1 : (ZMod p)[X]).natDegree X.natDegree := natDegree_add_le _ _
              _ ≤ max 0 1 := max_le_max (by simp) natDegree_X_le
              _ = 1 := by simp
          exact Nat.mul_le_mul_left Blo this
      _ < p ^ i := by omega
  have hP1_c0 : P1.coeff 0 = 1 := by
    simp only [P1, coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_one, eval_X, add_zero, one_pow]
  have hP1_cpi : P1.coeff (p ^ i) = 0 := coeff_eq_zero_of_natDegree_lt hP1_deg
  have hmul_zero : ∀ (m : ℕ) (S : (ZMod p)[X]), p ^ i < m → (X ^ m * S).coeff (p ^ i) = 0 := by
    intro m S hm
    rw [coeff_X_pow_mul']
    simp [show ¬ m ≤ p ^ i by omega]
  have hpi_lt1 : p ^ i < p ^ (i + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hpi_lt2 : p ^ i < 2 * p ^ i := by omega
  have hexpand : P1 * (1 + (Bi : (ZMod p)[X]) * X ^ (p ^ i) + X ^ (2 * p ^ i) * R) *
      (1 + X ^ (p ^ (i + 1)) * Q) =
      P1 + (Bi : (ZMod p)[X]) * (X ^ (p ^ i) * P1) +
      X ^ (2 * p ^ i) * (P1 * R) +
      X ^ (p ^ (i + 1)) * (P1 * (1 + (Bi : (ZMod p)[X]) * X ^ (p ^ i) + X ^ (2 * p ^ i) * R) * Q) := by
    ring
  rw [hexpand, coeff_add, coeff_add, coeff_add, hP1_cpi,
      hmul_zero (2 * p ^ i) _ hpi_lt2, hmul_zero (p ^ (i + 1)) _ hpi_lt1,
      zero_add, add_zero, add_zero]
  rw [show (Bi : (ZMod p)[X]) = C (Bi : ZMod p) by simp, coeff_C_mul]
  have hpi_coeff : (X ^ p ^ i * P1).coeff (p ^ i) = 1 := by
    have h0 : (X ^ p ^ i * P1).coeff (0 + p ^ i) = 1 := by rw [coeff_X_pow_mul, hP1_c0]
    simpa using h0
  rw [hpi_coeff, mul_one]

/-- Self-contained absolute trace map `F →+ ZMod p` defined via `x ↦ ∑_{i < n} x^(p^i)`
(ZERO Galois theory or `Algebra.trace` needed!). -/
lemma exists_absTrace {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} [Fact p.Prime] [CharP F p] (hn : 1 ≤ n) (hcard : Fintype.card F = p ^ n) :
    ∃ tr : F →+ ZMod p,
      (∀ x : F, ((tr x).val : F) = ∑ i ∈ Finset.range n, x ^ (p ^ i)) ∧
      (∀ x : F, tr (x ^ p) = tr x) ∧
      (∃ z : F, tr z ≠ 0) := by
  classical
  have hp : p.Prime := Fact.out
  have hq : ∀ x : F, x ^ (p ^ n) = x := by
    intro x
    by_cases hx : x = 0
    · subst hx; exact zero_pow (pow_ne_zero n hp.ne_zero)
    · have hu : (Units.mk0 x hx) ^ (p ^ n - 1) = 1 := by
        have hc : Fintype.card Fˣ = p ^ n - 1 := by rw [Fintype.card_units, hcard]
        rw [← hc, pow_card_eq_one]
      have hv : x ^ (p ^ n - 1) = 1 := congrArg Units.val hu
      have hp1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
      calc x ^ (p ^ n) = x ^ ((p ^ n - 1) + 1) := by rw [Nat.sub_add_cancel hp1]
        _ = x ^ (p ^ n - 1) * x := by rw [pow_succ]
        _ = x := by rw [hv, one_mul]
  let f : F → F := fun x => ∑ i ∈ Finset.range n, x ^ (p ^ i)
  have hf_add : ∀ x y : F, f (x + y) = f x + f y := fun x y => by
    simp only [f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => add_pow_char_pow x y p i
  have hf_frob : ∀ x : F, (f x) ^ p = f x := fun x => by
    simp only [f]
    have h1 : (∑ i ∈ Finset.range n, x ^ (p ^ i)) ^ p =
        ∑ i ∈ Finset.range n, (x ^ (p ^ i)) ^ p := by
      have haux : ∀ s : Finset ℕ, (∑ i ∈ s, x ^ (p ^ i)) ^ p = ∑ i ∈ s, (x ^ (p ^ i)) ^ p := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [zero_pow hp.ne_zero]
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
      exact haux _
    rw [h1]
    have h2 : ∑ i ∈ Finset.range n, (x ^ (p ^ i)) ^ p = ∑ i ∈ Finset.range n, x ^ (p ^ (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_succ]
    rw [h2]
    have hA := Finset.sum_range_succ (fun i => x ^ (p ^ i)) n
    have hB := Finset.sum_range_succ' (fun i => x ^ (p ^ i)) n
    rw [hA, hq x] at hB
    simp only [pow_zero, pow_one] at hB
    exact add_right_cancel hB.symm
  -- Every root of X^p - X in F lies in the image of ZMod.castHom (ZMod p →+* F)!
  let castF : ZMod p →+* F := ZMod.castHom dvd_rfl F
  have hcast_inj : Function.Injective castF := castF.injective
  have hmem_range : ∀ x : F, ∃ c : ZMod p, castF c = f x := by
    intro x
    let S : Finset F := Finset.univ.image castF
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injective _ hcast_inj, Finset.card_univ, ZMod.card]
    let g : F[X] := X ^ p - X
    have hg_ne : g ≠ 0 := by
      intro h0
      have hdeg : g.coeff p = 1 := by
        simp only [g, coeff_sub, coeff_X_pow_self, coeff_X]
        rw [if_neg hp.ne_one.symm, sub_zero]
      rw [h0, coeff_zero] at hdeg
      exact zero_ne_one hdeg
    have hg_deg : g.natDegree ≤ p := by
      calc (X ^ p - X : F[X]).natDegree ≤ max (X ^ p : F[X]).natDegree (X : F[X]).natDegree := natDegree_sub_le _ _
        _ ≤ max p 1 := max_le_max (natDegree_X_pow_le p) natDegree_X_le
        _ = p := max_eq_left hp.one_le
    have hS_sub : ∀ y ∈ S, y ∈ g.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def]
      rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
      simp only [g, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
    have hfx_root : f x ∈ g.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def]
      simp only [g, eval_sub, eval_pow, eval_X, hf_frob x, sub_self]
    have hcard_le : g.roots.toFinset.card ≤ p :=
      le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' g) hg_deg)
    have hS_eq : S = g.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    rw [← hS_eq] at hfx_root
    rcases Finset.mem_image.mp hfx_root with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  classical
  let trFun : F → ZMod p := fun x => Classical.choose (hmem_range x)
  have htr_spec : ∀ x : F, castF (trFun x) = f x := fun x => Classical.choose_spec (hmem_range x)
  let tr : F →+ ZMod p :=
    { toFun := trFun
      map_zero' := hcast_inj (by rw [htr_spec, map_zero]; simp [f, zero_pow (pow_ne_zero _ hp.ne_zero)])
      map_add' := fun x y => hcast_inj (by rw [htr_spec, map_add, htr_spec, htr_spec, hf_add]) }
  refine ⟨tr, fun x => ?_, fun x => hcast_inj ?_, ?_⟩
  · have h1 : castF ((tr x).val : ZMod p) = ((tr x).val : F) := map_natCast castF (tr x).val
    rw [← h1, ZMod.natCast_zmod_val]
    exact htr_spec x
  · have hfxp : f (x ^ p) = f x := by
      have h1 : f (x ^ p) = (f x) ^ p := by
        simp only [f]
        have haux : ∀ s : Finset ℕ, (∑ i ∈ s, x ^ (p ^ i)) ^ p = ∑ i ∈ s, (x ^ p) ^ (p ^ i) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [zero_pow hp.ne_zero]
          | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih, ← pow_mul, ← pow_mul, mul_comm p]
        exact (haux _).symm
      rw [h1, hf_frob]
    simpa [tr] using (htr_spec (x ^ p)).trans (hfxp.trans (htr_spec x).symm)
  · -- Polynomial ∑_{i < n} X^(p^i) has degree p^(n-1) < p^n = |F|, so it cannot vanish everywhere!
    let P : F[X] := ∑ i ∈ Finset.range n, X ^ (p ^ i)
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc : P.coeff (p ^ (n - 1)) = 1 := by
        have hsum : P.coeff (p ^ (n - 1)) = ∑ i ∈ Finset.range n, (X ^ (p ^ i) : F[X]).coeff (p ^ (n - 1)) :=
          map_sum (Polynomial.lcoeff F (p ^ (n - 1))) _ _
        rw [hsum, Finset.sum_eq_single (n - 1)]
        · simp [coeff_X_pow]
        · intro i _ hi
          have hne : p ^ (n - 1) ≠ p ^ i := fun heq => hi (Nat.pow_right_injective hp.two_le heq.symm)
          rw [coeff_X_pow, if_neg hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [h0, coeff_zero] at hc; exact zero_ne_one hc
    have hP_deg : P.natDegree ≤ p ^ (n - 1) := by
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact le_trans (natDegree_X_pow_le _) (Nat.pow_le_pow_right hp.pos (by omega))
    have hroots_lt : P.roots.toFinset.card < Fintype.card F := by
      have h1 : P.roots.toFinset.card ≤ p ^ (n - 1) :=
        le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' P) hP_deg)
      have h2 : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    have hex : ∃ z : F, z ∉ P.roots.toFinset := by
      by_contra hall
      have hsub : Finset.univ ⊆ P.roots.toFinset := fun z _ => by
        by_contra hz; exact hall ⟨z, hz⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this; omega
    rcases hex with ⟨z, hz⟩
    refine ⟨z, fun h0 => hz ?_⟩
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
    have hval : P.eval z = f z := by
      change (Polynomial.evalRingHom z) P = f z
      simp [P, f, map_sum]
    rw [hval, ← htr_spec z]
    simpa [tr, h0]

/-- Distinct linear factors over a field are coprime. -/
lemma isCoprime_X_sub_C_of_ne {L : Type*} [Field L] {a b : L} (hab : a ≠ b) :
    IsCoprime (X - C a : L[X]) (X - C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
      = C (b - a)⁻¹ * (C b - C a) := by ring
    _ = C ((b - a)⁻¹ * (b - a)) := by rw [← map_sub, ← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]

/-- Splitting of `X^n - 1` over any field containing a primitive `n`-th root of unity. -/
lemma X_pow_sub_one_eq_prod {L : Type*} [Field L] {n : ℕ} (hn : 1 ≤ n)
    {z : L} (hz : IsPrimitiveRoot z n) :
    (X ^ n - 1 : L[X]) = ∏ i ∈ Finset.range n, (X - C (z ^ i)) := by
  let R : L[X] := ∏ i ∈ Finset.range n, (X - C (z ^ i))
  have hR_monic : R.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hL_monic : (X ^ n - 1 : L[X]).Monic := monic_X_pow_sub_C 1 (by omega)
  have hR_deg : R.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hL_deg : (X ^ n - 1 : L[X]).natDegree = n := by
    simpa using natDegree_X_pow_sub_C (n := n) (a := (1 : L))
  have hdvd : R ∣ (X ^ n - 1 : L[X]) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      exact isCoprime_X_sub_C_of_ne (fun h => hij (hz.injOn_pow (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) h))
    · intro i _
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
          ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self]
  rcases hdvd with ⟨Q, hQ⟩
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact hL_monic.ne_zero hQ
  have hQ_deg : Q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hQ
    rw [hL_deg, natDegree_mul hR_monic.ne_zero hQ_ne, hR_deg] at hdeg
    omega
  have hQ_monic : Q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [hL_monic.leadingCoeff, leadingCoeff_mul, hR_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  rw [hQ, eq_one_of_monic_natDegree_zero hQ_monic hQ_deg, mul_one]

/-- Evaluation at `1` of the cyclotomic factorization: `(n : L) = ∏_{1 ≤ a < n} (1 - z^a)`. -/
lemma nat_eq_prod_one_sub_primRoot {L : Type*} [Field L] {n : ℕ} (hn : 1 ≤ n)
    {z : L} (hz : IsPrimitiveRoot z n) :
    (n : L) = ∏ a ∈ Finset.Ico 1 n, (1 - z ^ a) := by
  have hprod := X_pow_sub_one_eq_prod hn hz
  have hsplit : (X - 1 : L[X]) * (∑ i ∈ Finset.range n, X ^ i) =
      (X - 1 : L[X]) * ∏ a ∈ Finset.Ico 1 n, (X - C (z ^ a)) := by
    have hL : (X - 1 : L[X]) * (∑ i ∈ Finset.range n, X ^ i) = X ^ n - 1 := by
      rw [mul_comm]; exact geom_sum_mul X n
    have hR : (X - 1 : L[X]) * ∏ a ∈ Finset.Ico 1 n, (X - C (z ^ a)) =
        ∏ i ∈ Finset.range n, (X - C (z ^ i)) := by
      have hrg : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrg, Finset.prod_insert (by simp)]; simp
    rw [hL, hR, hprod]
  have hcancel : (∑ i ∈ Finset.range n, X ^ i : L[X]) =
      ∏ a ∈ Finset.Ico 1 n, (X - C (z ^ a)) :=
    mul_left_cancel₀ (by simpa using X_sub_C_ne_zero (1 : L)) hsplit
  have heval := congrArg (Polynomial.evalRingHom (1 : L)) hcancel
  simp only [map_sum, map_prod, map_sub, map_pow] at heval
  simpa using heval

/-- Standard character orthogonality in any commutative ring: if `u ∈ R` satisfies `u ≠ 1` and
`g : G →* Rˣ` has `g a = u`, then `∑ x : G, (g x : R) = 0` (when `R` is a domain). -/
lemma sum_hom_eq_zero_of_ne_one {G R : Type*} [Group G] [Fintype G] [CommRing R] [IsDomain R]
    (χ : G →* R) {a : G} (ha : χ a ≠ 1) :
    ∑ x : G, χ x = 0 := by
  have hshift : χ a * ∑ x : G, χ x = ∑ x : G, χ x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun x => ?_
    simp [map_mul]
  have h0 : (χ a - 1) * ∑ x : G, χ x = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha)

/-- Additive version: if `χ : AddGroup → R` satisfies `χ (x + y) = χ x * χ y` and `χ a ≠ 1`,
then `∑ x, χ x = 0`. -/
lemma sum_addChar_eq_zero_of_ne_one {G R : Type*} [AddGroup G] [Fintype G] [CommRing R] [IsDomain R]
    (χ : G → R) (hadd : ∀ x y, χ (x + y) = χ x * χ y) {a : G} (ha : χ a ≠ 1) :
    ∑ x : G, χ x = 0 := by
  have hshift : χ a * ∑ x : G, χ x = ∑ x : G, χ x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun x => ?_
    simp [hadd]
  have h0 : (χ a - 1) * ∑ x : G, χ x = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha)

/-! ## Section 2: Global Cyclotomic Valuation Proof of Stickelberger's Monomial Degree Bound -/

/-- Left multiplication monotonicity in `WithZero (Multiplicative ℤ)`. -/
private lemma wz_mul_le_left {a b c : WithZero (Multiplicative ℤ)} (hbc : b ≤ c) :
    a * b ≤ a * c := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hc : c = 0
  · exfalso; rw [hc] at hbc; exact hb (le_antisymm hbc bot_le)
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  obtain ⟨c', rfl⟩ := WithZero.ne_zero_iff_exists.mp hc
  rw [← WithZero.coe_mul, ← WithZero.coe_mul, WithZero.coe_le_coe,
      ← Multiplicative.toAdd_le, toAdd_mul, toAdd_mul]
  have hbc' : Multiplicative.toAdd b' ≤ Multiplicative.toAdd c' :=
    Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hbc)
  omega

/-- Left cancellation of multiplication inequality in `WithZero (Multiplicative ℤ)`. -/
private lemma wz_le_of_mul_le_mul_left {a b c : WithZero (Multiplicative ℤ)}
    (ha : a ≠ 0) (hle : a * b ≤ a * c) : b ≤ c := by
  have := wz_mul_le_left (a := a⁻¹) hle
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at this

/-- Square injectivity in `WithZero (Multiplicative ℤ)`. -/
private lemma wz_eq_of_sq_eq {x y : WithZero (Multiplicative ℤ)} (h : x ^ 2 = y ^ 2) :
    x = y := by
  by_cases hx : x = 0
  · subst hx; simp only [sq, zero_mul] at h
    rcases mul_eq_zero.mp h.symm with hy | hy <;> exact hy.symm
  by_cases hy : y = 0
  · subst hy; simp only [sq, zero_mul] at h
    rcases mul_eq_zero.mp h with hx | hx <;> exact hx
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at h
  have h1 := congrArg Multiplicative.toAdd h
  simp only [toAdd_pow, nsmul_eq_mul] at h1
  exact congrArg WithZero.coe (Multiplicative.toAdd.injective (by omega))

/-- Strict ultrametric triangle equality for any `WithZero (Multiplicative ℤ)`-valued valuation. -/
private lemma val_add_of_lt {R : Type*} [CommRing R]
    (v : Valuation R (WithZero (Multiplicative ℤ))) {x y : R} (hlt : v y < v x) :
    v (x + y) = v x := by
  apply le_antisymm
  · exact le_trans (v.map_add x y) (max_le le_rfl (le_of_lt hlt))
  · by_contra hlt2
    have hlt' : v (x + y) < v x := lt_of_not_ge hlt2
    have h1 : x = (x + y) + (-y) := by ring
    have hle : v x ≤ max (v (x + y)) (v (-y)) := by
      conv_lhs => rw [h1]
      exact v.map_add _ _
    rw [Valuation.map_neg] at hle
    exact not_lt_of_ge hle (max_lt hlt' hlt)

/-- Ultrametric finite-sum bound for any `WithZero (Multiplicative ℤ)`-valued valuation. -/
private lemma val_sum_le {ι R : Type*} [CommRing R]
    (v : Valuation R (WithZero (Multiplicative ℤ))) (s : Finset ι) (f : ι → R)
    (c : WithZero (Multiplicative ℤ)) (h : ∀ i ∈ s, v (f i) ≤ c) :
    v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, map_zero]; exact bot_le
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (v.map_add _ _) (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Modular Helper 2A (Steps 3–4): Uniformizer valuation `v(p) = ρ^(p-1)`, strict decay
`ρ^a ≤ ρ^b ↔ b ≤ a`, and the 15-line elementary polynomial conjugation valuation lemma
`v(g(ζp)) = v(g(ζp^(p-1)))` inside `O = 𝓞 K`. -/
private lemma cyclotomic_poly_conj_val
    {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (hP_max : w.asIdeal.IsMaximal)
    (hp_mem_P : (p : NumberField.RingOfIntegers K) ∈ w.asIdeal)
    {ζp : NumberField.RingOfIntegers K} (hζp : IsPrimitiveRoot ζp p) :
    let O := NumberField.RingOfIntegers K
    let v := w.intValuation
    let ρ := v (ζp - 1)
    v (p : O) = ρ ^ (p - 1) ∧
    ρ ≠ 0 ∧ ρ < 1 ∧
    (∀ a b : ℕ, ρ ^ a ≤ ρ ^ b ↔ b ≤ a) ∧
    (∀ g : ℤ[X], g.eval₂ (Int.castRingHom O) ζp ≠ 0 →
      v (g.eval₂ (Int.castRingHom O) ζp) = v (g.eval₂ (Int.castRingHom O) (ζp ^ (p - 1)))) := by
  let O := NumberField.RingOfIntegers K
  let P := w.asIdeal
  let v := w.intValuation
  let π : O := ζp - 1
  let ρ := v π
  have hv_le_one : ∀ x : O, v x ≤ 1 := w.intValuation_le_one
  have hv_one_iff : ∀ x : O, v x = 1 ↔ x ∉ P := fun x => w.intValuation_eq_one_iff
  have hv_lt_one_iff : ∀ x : O, v x < 1 ↔ x ∈ P := fun x => by
    constructor
    · intro hlt; by_contra hnot; exact (ne_of_lt hlt) ((hv_one_iff x).mpr hnot)
    · intro hmem
      exact lt_of_le_of_ne (hv_le_one x) (fun h1 => ((hv_one_iff x).mp h1) hmem)
  have hv_ne_zero : ∀ x : O, x ≠ 0 → v x ≠ 0 := by
    intro x hx0 h0
    have hxK : algebraMap O K x ≠ 0 := fun h => hx0 (by simpa using h)
    have h1 : w.valuation K (algebraMap O K x) * w.valuation K (algebraMap O K x)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hxK, map_one]
    rw [w.valuation_of_algebraMap x] at h1
    change v x * w.valuation K (algebraMap O K x)⁻¹ = 1 at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hv_dvd : ∀ x y : O, x ∣ y → v y ≤ v x := by
    rintro x y ⟨z, rfl⟩
    rw [map_mul]
    simpa using wz_mul_le_left (a := v x) (hv_le_one z)
  have hnot_mem_of_coprime : ∀ a : ℕ, ¬ p ∣ a → (a : O) ∉ P := by
    intro a hndvd haP
    have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hbez := Nat.gcd_eq_gcd_ab a p
    rw [hcop.gcd_eq_one] at hbez
    have h1P : (1 : O) ∈ P := by
      have hcast : (1 : O) = (a : O) * (Nat.gcdA a p : O) + (p : O) * (Nat.gcdB a p : O) := by
        exact_mod_cast hbez
      rw [hcast]
      exact P.add_mem (P.mul_mem_right _ haP) (P.mul_mem_right _ hp_mem_P)
    exact hP_max.ne_top ((Ideal.eq_top_iff_one P).mpr h1P)
  have hπ_ne0 : π ≠ 0 := sub_ne_zero.mpr (hζp.ne_one hp.one_lt)
  have hρ_ne : ρ ≠ 0 := hv_ne_zero π hπ_ne0
  -- Prove p = ∏ a ∈ Ico 1 p, (1 - ζp^a) in O!
  have hp_prod : (p : O) = ∏ a ∈ Finset.Ico 1 p, (1 - ζp ^ a) := by
    let ζpK : K := algebraMap O K ζp
    have hζpK : IsPrimitiveRoot ζpK p := by
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨by have h := congrArg (algebraMap O K) hζp.pow_eq_one; simpa [ζpK] using h, fun l hl => ?_⟩
      apply hζp.dvd_of_pow_eq_one l
      apply Subtype.ext
      change (algebraMap O K) (ζp ^ l) = (algebraMap O K) 1
      rw [map_pow, map_one]; exact hl
    have heval_K := nat_eq_prod_one_sub_primRoot hp.one_le hζpK
    apply Subtype.ext
    change (algebraMap O K) (p : O) = (algebraMap O K) (∏ a ∈ Finset.Ico 1 p, (1 - ζp ^ a))
    simp only [map_natCast, map_prod, map_sub, map_one, map_pow]
    exact heval_K
  -- For every 1 ≤ a < p, v (1 - ζp^a) = ρ!
  have hv_unit_pow : ∀ a : ℕ, 1 ≤ a → a < p → v (1 - ζp ^ a) = ρ := by
    intro a ha1 hap
    have hd1 : π ∣ (1 - ζp ^ a) := by
      refine ⟨-(∑ j ∈ Finset.range a, ζp ^ j), ?_⟩
      have hgeom := geom_sum_mul ζp a
      simp only [π]; linear_combination hgeom
    have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha1 hap)).symm
    let b : ℕ := (Nat.gcdA a p % (p : ℤ)).toNat
    have hb_mod : a * b ≡ 1 [MOD p] := by
      have hbez := Nat.gcd_eq_gcd_ab a p
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      have hb_nn : 0 ≤ Nat.gcdA a p % (p : ℤ) := Int.emod_nonneg _ (by omega)
      have hbz : (b : ℤ) = Nat.gcdA a p % (p : ℤ) := Int.toNat_of_nonneg hb_nn
      rw [← Int.natCast_modEq_iff]
      push_cast; rw [hbz]
      have h1 : (a : ℤ) * (Nat.gcdA a p % (p : ℤ)) ≡ (a : ℤ) * Nat.gcdA a p [ZMOD (p : ℤ)] :=
        (Int.mod_modEq (Nat.gcdA a p) (p : ℤ)).mul_left (a : ℤ)
      refine h1.trans ?_
      rw [Int.modEq_iff_dvd]
      exact ⟨Nat.gcdB a p, by linarith⟩
    have hpow_ab : (ζp ^ a) ^ b = ζp := by
      rw [← pow_mul]
      have hdiv := (Nat.mod_add_div (a * b) p).symm
      rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hb_mod
      rw [hb_mod] at hdiv
      conv_lhs => rw [hdiv, pow_add, pow_mul, hζp.pow_eq_one, one_pow, mul_one, pow_one]
    have hd2 : (1 - ζp ^ a) ∣ π := by
      refine ⟨-(∑ j ∈ Finset.range b, (ζp ^ a) ^ j), ?_⟩
      have hgeom := geom_sum_mul (ζp ^ a) b
      rw [hpow_ab] at hgeom
      simp only [π]; linear_combination -hgeom
    exact le_antisymm (hv_dvd _ _ hd1) (hv_dvd _ _ hd2)
  have hv_p : v (p : O) = ρ ^ (p - 1) := by
    rw [hp_prod, map_prod]
    calc ∏ a ∈ Finset.Ico 1 p, v (1 - ζp ^ a)
        = ∏ _a ∈ Finset.Ico 1 p, ρ := Finset.prod_congr rfl fun a ha => by
            rw [Finset.mem_Ico] at ha; exact hv_unit_pow a ha.1 ha.2
      _ = ρ ^ (p - 1) := by simp
  have hρ_lt1 : ρ < 1 := by
    by_contra hge
    have hρ1 : ρ = 1 := le_antisymm (hv_le_one π) (le_of_not_gt hge)
    have hvp1 : v (p : O) = 1 := by rw [hv_p, hρ1, one_pow]
    exact ((hv_one_iff (p : O)).mp hvp1) hp_mem_P
  have hπ_mem_P : π ∈ P := (hv_lt_one_iff π).mp hρ_lt1
  obtain ⟨aρ, haρ⟩ := WithZero.ne_zero_iff_exists.mp hρ_ne
  have hρ_neg : Multiplicative.toAdd aρ < 0 := by
    have h1 : (aρ : WithZero (Multiplicative ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
      rw [haρ]; exact hρ_lt1
    exact Multiplicative.toAdd_lt.mp (WithZero.coe_lt_coe.mp h1)
  have hρ_pow_le_iff : ∀ a b : ℕ, ρ ^ a ≤ ρ ^ b ↔ b ≤ a := fun a b => by
    rw [← haρ, ← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_le_coe,
        ← Multiplicative.toAdd_le, toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul]
    constructor
    · intro hle; zify; nlinarith
    · intro hba; zify at hba; nlinarith
  -- Step 4: 15-line polynomial conjugation valuation lemma `v(g(ζp)) = v(g(ζp^(p-1)))`!
  have hζp_inv_eq : ζp ^ (p - 1) * ζp = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp.pos, hζp.pow_eq_one]
  have hΦ_eval : ∀ z : O, z ^ p = 1 → z ≠ 1 →
      (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i).eval₂ (Int.castRingHom O) z = 0 := by
    intro z hzp hz1
    have hmul : (z - 1) * (∑ i ∈ Finset.range p, z ^ i) = 0 := by
      rw [mul_comm, geom_sum_mul, hzp, sub_self]
    have hsum0 : ∑ i ∈ Finset.range p, z ^ i = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hz1)
    change (Polynomial.eval₂RingHom (Int.castRingHom O) z) (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i) = 0
    simpa [map_sum] using hsum0
  have hζp_conj_ne1 : ζp ^ (p - 1) ≠ 1 := by
    intro h1
    have := hζp.dvd_of_pow_eq_one (p - 1) h1
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) this
  have hconj_val_aux : ∀ N : ℕ, ∀ g : ℤ[X],
      ρ ^ N ≤ v (g.eval₂ (Int.castRingHom O) ζp) →
      v (g.eval₂ (Int.castRingHom O) ζp) = v (g.eval₂ (Int.castRingHom O) (ζp ^ (p - 1))) := by
    intro N
    induction N with
    | zero =>
        intro g hge
        have hv1 : v (g.eval₂ (Int.castRingHom O) ζp) = 1 := le_antisymm (hv_le_one _) (by simpa using hge)
        have hnotP : g.eval₂ (Int.castRingHom O) ζp ∉ P := (hv_one_iff _).mp hv1
        have hdvd1 : (X - 1 : ℤ[X]) ∣ (g - C (g.eval 1)) := by
          rw [show (X - 1 : ℤ[X]) = X - C 1 by simp, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
        rcases hdvd1 with ⟨q, hq⟩
        have hg_z : ∀ z : O, g.eval₂ (Int.castRingHom O) z =
            ((g.eval 1 : ℤ) : O) + (z - 1) * q.eval₂ (Int.castRingHom O) z := fun z => by
          have h := congrArg (Polynomial.eval₂ (Int.castRingHom O) z) hq
          simp only [eval₂_sub, eval₂_C, eval₂_mul, eval₂_X, eval₂_one] at h
          change g.eval₂ (Int.castRingHom O) z - ((g.eval 1 : ℤ) : O) =
            (z - 1) * q.eval₂ (Int.castRingHom O) z at h
          linear_combination h
        have hg1_notP : ((g.eval 1 : ℤ) : O) ∉ P := by
          intro hmem; apply hnotP; rw [hg_z ζp]
          exact P.add_mem hmem (P.mul_mem_right _ hπ_mem_P)
        have hπ_conj_P : ζp ^ (p - 1) - 1 ∈ P := by
          have heq : ζp ^ (p - 1) - 1 = -(ζp ^ (p - 1)) * π := by
            simp only [π]; linear_combination hζp_inv_eq
          rw [heq]; exact P.mul_mem_left _ hπ_mem_P
        have hconj_notP : g.eval₂ (Int.castRingHom O) (ζp ^ (p - 1)) ∉ P := by
          intro hmem; apply hg1_notP
          have h1 : ((g.eval 1 : ℤ) : O) = g.eval₂ (Int.castRingHom O) (ζp ^ (p - 1)) -
              (ζp ^ (p - 1) - 1) * q.eval₂ (Int.castRingHom O) (ζp ^ (p - 1)) := by
            linear_combination -(hg_z (ζp ^ (p - 1)))
          rw [h1]; exact P.sub_mem hmem (P.mul_mem_right _ hπ_conj_P)
        rw [hv1, (hv_one_iff _).mpr hconj_notP]
    | succ N ih =>
        intro g hge
        by_cases hnotP : g.eval₂ (Int.castRingHom O) ζp ∉ P
        · exact ih g (le_trans (by simpa [pow_zero] using (hρ_pow_le_iff N 0).mpr (Nat.zero_le N))
            (by rw [(hv_one_iff _).mpr hnotP]))
        · rw [not_not] at hnotP
          have hdvd1 : (X - 1 : ℤ[X]) ∣ (g - C (g.eval 1)) := by
            rw [show (X - 1 : ℤ[X]) = X - C 1 by simp, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
          rcases hdvd1 with ⟨q0, hq0⟩
          have hg1_P : ((g.eval 1 : ℤ) : O) ∈ P := by
            have h := congrArg (Polynomial.eval₂ (Int.castRingHom O) ζp) hq0
            simp only [eval₂_sub, eval₂_C, eval₂_mul, eval₂_X, eval₂_one] at h
            change g.eval₂ (Int.castRingHom O) ζp - ((g.eval 1 : ℤ) : O) =
              (ζp - 1) * q0.eval₂ (Int.castRingHom O) ζp at h
            have h1 : ((g.eval 1 : ℤ) : O) = g.eval₂ (Int.castRingHom O) ζp -
                π * q0.eval₂ (Int.castRingHom O) ζp := by simp only [π]; linear_combination -h
            rw [h1]; exact P.sub_mem hnotP (P.mul_mem_right _ hπ_mem_P)
          have hp_dvd_g1 : (p : ℤ) ∣ g.eval 1 := by
            by_contra hndvd
            set a : ℕ := (g.eval 1).natAbs
            have handvd : ¬ p ∣ a := fun h => hndvd (Int.natCast_dvd.mpr h)
            have haP : (a : O) ∈ P := by
              rcases Int.natAbs_eq (g.eval 1) with h | h
              · have ha_z : (a : ℤ) = g.eval 1 := h.symm
                have : (a : O) = ((g.eval 1 : ℤ) : O) := by
                  rw [← ha_z, Int.cast_natCast]
                rwa [this]
              · have ha_z : (a : ℤ) = -(g.eval 1) := by simp only [a]; linarith
                have : (a : O) = -((g.eval 1 : ℤ) : O) := by
                  rw [← Int.cast_neg, ← ha_z, Int.cast_natCast]
                rw [this]; exact P.neg_mem hg1_P
            exact hnot_mem_of_coprime a handvd haP
          rcases hp_dvd_g1 with ⟨c, hc⟩
          let Φp : ℤ[X] := ∑ i ∈ Finset.range p, X ^ i
          let g1 : ℤ[X] := g - C c * Φp
          have hg1_root : g1.eval 1 = 0 := by
            have hΦ1 : Φp.eval 1 = (p : ℤ) := by
              change (Polynomial.evalRingHom (1 : ℤ)) Φp = (p : ℤ)
              simp [Φp, map_sum]
            simp only [g1, eval_sub, eval_mul, eval_C, hΦ1]
            linarith
          have hdvd_g1 : (X - 1 : ℤ[X]) ∣ g1 := by
            rwa [show (X - 1 : ℤ[X]) = X - C 1 by simp, dvd_iff_isRoot, IsRoot.def]
          rcases hdvd_g1 with ⟨q, hq⟩
          have hg_eq1 : g.eval₂ (Int.castRingHom O) ζp = π * q.eval₂ (Int.castRingHom O) ζp := by
            have h1 := congrArg (Polynomial.eval₂ (Int.castRingHom O) ζp) hq
            have hΦ0 := hΦ_eval ζp hζp.pow_eq_one (hζp.ne_one hp.one_lt)
            simp only [g1, Φp, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_one, hΦ0, mul_zero, sub_zero] at h1
            exact h1
          have hg_eq2 : g.eval₂ (Int.castRingHom O) (ζp ^ (p - 1)) =
              (-(ζp ^ (p - 1))) * π * q.eval₂ (Int.castRingHom O) (ζp ^ (p - 1)) := by
            have h1 := congrArg (Polynomial.eval₂ (Int.castRingHom O) (ζp ^ (p - 1))) hq
            have hpow : (ζp ^ (p - 1)) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζp.pow_eq_one, one_pow]
            have hΦ0 := hΦ_eval (ζp ^ (p - 1)) hpow hζp_conj_ne1
            simp only [g1, Φp, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_one, hΦ0, mul_zero, sub_zero] at h1
            have hfac : ζp ^ (p - 1) - 1 = -(ζp ^ (p - 1)) * π := by simp only [π]; linear_combination hζp_inv_eq
            rw [h1, hfac]
          have hv_unit_conj : v (-(ζp ^ (p - 1))) = 1 := by
            rw [Valuation.map_neg]
            have h1 : v (ζp ^ (p - 1)) * v ζp = 1 := by rw [← map_mul, hζp_inv_eq, map_one]
            have hge1 : 1 ≤ v (ζp ^ (p - 1)) := by
              calc 1 = v (ζp ^ (p - 1)) * v ζp := h1.symm
                _ ≤ v (ζp ^ (p - 1)) * 1 := wz_mul_le_left (hv_le_one ζp)
                _ = v (ζp ^ (p - 1)) := mul_one _
            exact le_antisymm (hv_le_one _) hge1
          have hq_ge : ρ ^ N ≤ v (q.eval₂ (Int.castRingHom O) ζp) := by
            rw [hg_eq1, map_mul, pow_succ'] at hge
            exact wz_le_of_mul_le_mul_left hρ_ne hge
          have hih := ih q hq_ge
          rw [hg_eq1, hg_eq2, map_mul, map_mul, map_mul, hv_unit_conj, one_mul, hih]
  have hv_ge_rho_pow : ∀ x : O, x ≠ 0 → ∃ N : ℕ, ρ ^ N ≤ v x := by
    intro x hx0
    obtain ⟨ax, hax⟩ := WithZero.ne_zero_iff_exists.mp (hv_ne_zero x hx0)
    set N : ℕ := (Multiplicative.toAdd ax).natAbs
    refine ⟨N, ?_⟩
    rw [← haρ, ← hax, ← WithZero.coe_pow, WithZero.coe_le_coe]
    rw [← Multiplicative.toAdd_le, toAdd_pow, nsmul_eq_mul]
    have h1 : (Multiplicative.toAdd aρ : ℤ) ≤ -1 := by omega
    have h2 : -(N : ℤ) ≤ Multiplicative.toAdd ax := by simp only [N]; omega
    nlinarith
  refine ⟨hv_p, hρ_ne, hρ_lt1, hρ_pow_le_iff, fun g hne => ?_⟩
  obtain ⟨N, hN⟩ := hv_ge_rho_pow _ hne
  exact hconj_val_aux N g hN

/-- Modular Helper 2B (Step 8): Elementary 10-line Jacobi-sum/binomial proof of
Stickelberger's Valuation Theorem `v(G_+(j)) = ρ^{s_p(j)}` for all `1 ≤ j ≤ p^n - 2`. -/
private lemma stickelberger_gaussSum_val
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {O : Type*} [CommRing O] [IsDomain O] [IsDedekindDomain O]
    {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 1 ≤ n) [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (w : IsDedekindDomain.HeightOneSpectrum O) (hP_max : w.asIdeal.IsMaximal)
    (ζp : O) (hζp : IsPrimitiveRoot ζp p)
    (ω : Fˣ →* O) (gen : Fˣ) (hgen : ∀ u : Fˣ, u ∈ Subgroup.zpowers gen)
    (ι : F →+* O ⧸ w.asIdeal)
    (hω_mkP : ∀ u : Fˣ, Ideal.Quotient.mk w.asIdeal (ω u) = ι (u : F))
    (hω_sum_zero : ∀ j : ℕ, 1 ≤ j → j ≤ p ^ n - 2 → ∑ u : Fˣ, (ω u⁻¹) ^ j = 0)
    (tr : F →+ ZMod p)
    (htr_eq : ∀ x : F, ((tr x).val : F) = ∑ i ∈ Finset.range n, x ^ (p ^ i))
    (htr_frob : ∀ x : F, tr (x ^ p) = tr x)
    (hψ_add : ∀ x y : F, ζp ^ (tr (x + y)).val = ζp ^ (tr x).val * ζp ^ (tr y).val)
    (hρ_ne : w.intValuation (ζp - 1) ≠ 0) (hρ_lt1 : w.intValuation (ζp - 1) < 1) :
    ∀ j : ℕ, 1 ≤ j → j ≤ p ^ n - 2 →
      w.intValuation (-(∑ u : Fˣ, ζp ^ (tr (u : F)).val * (ω u⁻¹) ^ j)) =
      (w.intValuation (ζp - 1)) ^ (digitSum p j) := by
  haveI : w.asIdeal.IsMaximal := hP_max
  let P := w.asIdeal
  let v := w.intValuation
  let π : O := ζp - 1
  let ρ := v π
  let k := O ⧸ P
  letI : Field k := Ideal.Quotient.field P
  let mkP : O →+* k := Ideal.Quotient.mk P
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  set q := p ^ n
  have hq3 : 3 ≤ q := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hn)
  have hord_gen : orderOf gen = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hv_le_one : ∀ x : O, v x ≤ 1 := w.intValuation_le_one
  have hv_one_iff : ∀ x : O, v x = 1 ↔ x ∉ P := fun x => w.intValuation_eq_one_iff
  let ψ : F → O := fun x => ζp ^ (tr x).val
  let Gp : ℕ → O := fun j => -(∑ u : Fˣ, ψ (u : F) * (ω u⁻¹) ^ j)
  -- Base case j = 1: v (Gp 1) = ρ!
  have hv_Gp_one : v (Gp 1) = ρ := by
    have hbin : ∀ t : ℕ, ∃ rem : O, (1 + π) ^ t = 1 + (t : O) * π + π ^ 2 * rem := by
      intro t
      induction t with
      | zero => exact ⟨0, by simp⟩
      | succ t ih =>
          rcases ih with ⟨rem, hrem⟩
          refine ⟨(t : O) + rem + π * rem, ?_⟩
          rw [pow_succ, hrem, Nat.cast_succ]; ring
    have h1π : 1 + π = ζp := by simp only [π]; ring
    choose rem hrem using hbin
    have hGp1 : Gp 1 = π * (-(∑ u : Fˣ, ((tr (u : F)).val : O) * ω u⁻¹)) +
        π ^ 2 * (-(∑ u : Fˣ, rem (tr (u : F)).val * ω u⁻¹)) := by
      simp only [Gp, pow_one, ψ]
      have hterm : ∀ u : Fˣ, ζp ^ (tr (u : F)).val * ω u⁻¹ =
          ω u⁻¹ + π * (((tr (u : F)).val : O) * ω u⁻¹) + π ^ 2 * (rem (tr (u : F)).val * ω u⁻¹) := fun u => by
        rw [← h1π, hrem]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h0 := hω_sum_zero 1 le_rfl (by omega)
      simp only [pow_one] at h0
      rw [h0, zero_add]; ring
    set C1 : O := -(∑ u : Fˣ, ((tr (u : F)).val : O) * ω u⁻¹)
    set R1 : O := -(∑ u : Fˣ, rem (tr (u : F)).val * ω u⁻¹)
    have hC1_mkP : mkP C1 = 1 := by
      simp only [C1, mkP, P, map_neg, map_sum, map_mul, map_natCast, hω_mkP]
      have hcast : ∀ u : Fˣ, ((tr (u : F)).val : k) = ι (((tr (u : F)).val : F)) := fun u =>
        (map_natCast ι _).symm
      simp_rw [hcast, htr_eq, map_sum, Finset.sum_mul, ← map_mul]
      rw [Finset.sum_comm]
      have hsum_i : ∀ i ∈ Finset.range n,
          ∑ u : Fˣ, (u : F) ^ (p ^ i) * ((u⁻¹ : Fˣ) : F) = if i = 0 then -1 else 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hsimp : ∀ u : Fˣ, (u : F) ^ (p ^ i) * ((u⁻¹ : Fˣ) : F) = (u : F) ^ (p ^ i - 1) := fun u => by
          have h1 : 1 ≤ p ^ i := Nat.one_le_pow i p hp.pos
          calc (u : F) ^ (p ^ i) * ((u⁻¹ : Fˣ) : F)
              = (u : F) ^ (p ^ i - 1) * (u : F) * ((u⁻¹ : Fˣ) : F) := by rw [← pow_succ, Nat.sub_add_cancel h1]
            _ = (u : F) ^ (p ^ i - 1) * ((u : F) * ((u⁻¹ : Fˣ) : F)) := by ring
            _ = (u : F) ^ (p ^ i - 1) := by rw [Units.mul_inv, mul_one]
        simp_rw [hsimp]
        by_cases hi0 : i = 0
        · subst hi0; simp only [pow_zero, Nat.sub_self, pow_zero, ↓reduceIte, Finset.sum_const,
            Finset.card_univ, Fintype.card_units, hcard, nsmul_eq_mul, mul_one]
          have hq0 : ((p ^ n : ℕ) : F) = 0 := by rw [Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow (by omega)]
          have h1 : ((p ^ n - 1 : ℕ) : F) + ((1 : ℕ) : F) = ((p ^ n : ℕ) : F) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.one_le_pow n p hp.pos)]
          simp only [Nat.cast_one] at h1
          linear_combination h1 + hq0
        · simp only [hi0, ↓reduceIte]
          let χi : Fˣ →* F :=
            { toFun := fun u => (u : F) ^ (p ^ i - 1)
              map_one' := by simp
              map_mul' := fun x y => by simp [mul_pow] }
          apply sum_hom_eq_zero_of_ne_one χi (a := gen)
          simp only [χi, MonoidHom.coe_mk, OneHom.coe_mk]
          intro h1
          have hgu : gen ^ (p ^ i - 1) = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1)
          have hdvd := orderOf_dvd_of_pow_eq_one hgu
          rw [hord_gen] at hdvd
          have hpos : 0 < p ^ i - 1 := by
            have : p ≤ p ^ i := by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ i)
            omega
          have hlt : p ^ i - 1 < q - 1 := by
            have : p ^ i < p ^ n := Nat.pow_lt_pow_right hp.one_lt hi
            omega
          exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd
      have htot : ∑ i ∈ Finset.range n, ∑ u : Fˣ, (u : F) ^ (p ^ i) * ((u⁻¹ : Fˣ) : F) = -1 := by
        rw [Finset.sum_congr rfl hsum_i, Finset.sum_ite_eq']
        simp [Finset.mem_range, show 0 < n by omega]
      simp_rw [← map_sum]
      rw [htot, map_neg, map_one, neg_neg]
    have hv_C1 : v C1 = 1 := (hv_one_iff C1).mpr fun hmem =>
      one_ne_zero (hC1_mkP.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem))
    have hv_term1 : v (π * C1) = ρ := by rw [map_mul, hv_C1, mul_one]
    have hv_term2 : v (π ^ 2 * R1) < v (π * C1) := by
      rw [hv_term1, map_mul, map_pow]
      obtain ⟨aρ, haρ⟩ := WithZero.ne_zero_iff_exists.mp hρ_ne
      have hρ_neg : Multiplicative.toAdd aρ < 0 := by
        have h1 : (aρ : WithZero (Multiplicative ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
          rw [haρ]; exact hρ_lt1
        exact Multiplicative.toAdd_lt.mp (WithZero.coe_lt_coe.mp h1)
      have hρ2_lt : ρ ^ 2 < ρ := by
        change w.intValuation (ζp - 1) ^ 2 < w.intValuation (ζp - 1)
        rw [← haρ, ← WithZero.coe_pow, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_pow, nsmul_eq_mul]
        omega
      calc ρ ^ 2 * v R1 ≤ ρ ^ 2 * 1 := wz_mul_le_left (hv_le_one R1)
        _ = ρ ^ 2 := mul_one _
        _ < ρ := hρ2_lt
    rw [hGp1, val_add_of_lt v hv_term2, hv_term1]
  -- Frobenius invariance: Gp (p * j) = Gp j!
  have hGp_frob : ∀ j : ℕ, Gp (p * j) = Gp j := fun j => by
    simp only [Gp]
    congr 1
    let frobU : Fˣ ≃ Fˣ :=
      { toFun := fun u => u ^ p
        invFun := fun u => u ^ (p ^ (n - 1))
        left_inv := fun u => by
          dsimp only
          rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hn]
          have hu' : u ^ (p ^ n - 1) = 1 := by
            have hc : Fintype.card Fˣ = p ^ n - 1 := by rw [Fintype.card_units, hcard]
            rw [← hc, pow_card_eq_one]
          have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
          have : u ^ (p ^ n) = u ^ (p ^ n - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel h1]
          rw [this, hu', one_mul]
        right_inv := fun u => by
          dsimp only
          rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hn]
          have hu' : u ^ (p ^ n - 1) = 1 := by
            have hc : Fintype.card Fˣ = p ^ n - 1 := by rw [Fintype.card_units, hcard]
            rw [← hc, pow_card_eq_one]
          have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
          have : u ^ (p ^ n) = u ^ (p ^ n - 1) * u := by rw [← pow_succ, Nat.sub_add_cancel h1]
          rw [this, hu', one_mul] }
    refine Fintype.sum_equiv frobU _ _ fun u => ?_
    change ψ (u : F) * (ω u⁻¹) ^ (p * j) = ψ (((u ^ p : Fˣ) : F)) * (ω (u ^ p)⁻¹) ^ j
    rw [Units.val_pow_eq_pow_val, ← inv_pow, map_pow, ← pow_mul]
    congr 1
    simp only [ψ, htr_frob]
  have hGp_pow : ∀ i : ℕ, Gp (p ^ i) = Gp 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', hGp_frob, ih]
  -- Strong induction on s = digitSum p j!
  have haux : ∀ s j : ℕ, digitSum p j = s → 1 ≤ j → j ≤ q - 2 → v (Gp j) = ρ ^ s := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro j hjs hj1 hj2
      have hj_lt : j < p ^ n := by omega
      have hex_dig : ∃ i < n, 1 ≤ (j / p ^ i) % p := by
        by_contra hall
        have hhall : ∀ i < n, (j / p ^ i) % p = 0 := fun i hi => by
          by_contra hne; exact hall ⟨i, hi, by omega⟩
        have hall0 : ∀ k ≤ n, j % p ^ k = 0 := by
          intro k hk
          induction k with
          | zero => exact Nat.mod_one j
          | succ k ihk =>
              have h1' : j % p ^ (k + 1) = j % p ^ k + p ^ k * ((j / p ^ k) % p) := by
                have hdiv := (Nat.mod_add_div (j % p ^ (k + 1)) (p ^ k)).symm
                have hm : (j % p ^ (k + 1)) % p ^ k = j % p ^ k := Nat.mod_mod_of_dvd j (pow_dvd_pow p (by omega))
                have hd : (j % p ^ (k + 1)) / p ^ k = (j / p ^ k) % p := by rw [pow_succ, Nat.mod_mul_right_div_self]
                rw [hm, hd] at hdiv; exact hdiv
              rw [h1', ihk (by omega), hhall k (by omega)]; simp
        have hmodn := hall0 n le_rfl
        rw [Nat.mod_eq_of_lt hj_lt] at hmodn
        omega
      rcases hex_dig with ⟨i, hi_lt, hji_pos⟩
      set a := p ^ i
      have ha_le : a ≤ j := by
        have h1 : 1 ≤ j / p ^ i := le_trans hji_pos (Nat.mod_le (j / p ^ i) p)
        have h2 : p ^ i * 1 ≤ p ^ i * (j / p ^ i) := Nat.mul_le_mul_left (p ^ i) h1
        have h3 := Nat.mul_div_le j (p ^ i)
        omega
      by_cases hjeq : j = a
      · rw [hjeq, hGp_pow, hv_Gp_one]
        have hs1 : s = 1 := by rw [← hjs, hjeq, digitSum_pow hp.two_le i]
        rw [hs1, pow_one]
      · set b := j - a
        have hb1 : 1 ≤ b := by omega
        have hb2 : b ≤ q - 2 := by omega
        have hab_eq : a + b = j := by omega
        -- Decompose j and b around base-p digit i once (shared by hdig_b and hBi_eq)!
        set jlo := j % p ^ i
        set ji := (j / p ^ i) % p
        set jhi := j / p ^ (i + 1)
        have hjlo_lt : jlo < p ^ i := Nat.mod_lt j (pow_pos hp.pos i)
        have hji_lt : ji < p := Nat.mod_lt _ hp.pos
        have hj_eq : j = jlo + p ^ i * (ji + p * jhi) := by
          have h1 : j = jlo + p ^ i * (j / p ^ i) := (Nat.mod_add_div j (p ^ i)).symm
          have h2 : j / p ^ i = ji + p * (j / p ^ i / p) := (Nat.mod_add_div (j / p ^ i) p).symm
          have h3 : j / p ^ i / p = jhi := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
          rw [h1, h2, h3]
        have hb_eq : b = jlo + p ^ i * ((ji - 1) + p * jhi) := by
          simp only [b, a]
          zify [show p ^ i ≤ j from ha_le, hji_pos]
          rw [hj_eq]; push_cast; ring
        have hdig_b : digitSum p b = s - 1 := by
          have h1 : digitSum p j = digitSum p jlo + ji + digitSum p jhi := by
            rw [hj_eq, digitSum_add_mul_pow hp.two_le i jlo _ hjlo_lt, digitSum_add_mul hp.two_le hji_lt]; ring
          have h2 : digitSum p b = digitSum p jlo + (ji - 1) + digitSum p jhi := by
            rw [hb_eq, digitSum_add_mul_pow hp.two_le i jlo _ hjlo_lt, digitSum_add_mul hp.two_le (by omega)]; ring
          omega
        -- Gauss-Jacobi convolution identity: Gp a * Gp b = -Jab * Gp j!
        let ω0 : F → O := fun x => if hx : x = 0 then 0 else ω (Units.mk0 x hx)⁻¹
        have hω0_mul : ∀ x y : F, ω0 (x * y) = ω0 x * ω0 y := fun x y => by
          by_cases hx : x = 0
          · subst hx; simp [ω0]
          · by_cases hy : y = 0
            · subst hy; simp [ω0]
            · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
              simp only [ω0, hx, hy, hxy, ↓reduceDIte]
              have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
              rw [hu, mul_inv_rev, map_mul, mul_comm]
        have hω0_u : ∀ u : Fˣ, ω0 (u : F) = ω u⁻¹ := fun u => by
          simp only [ω0, u.ne_zero, ↓reduceDIte]
          rw [show Units.mk0 (u : F) u.ne_zero = u from Units.ext rfl]
        have hω0_mkP : ∀ x : F, x ≠ 0 → mkP (ω0 x) = (ι x)⁻¹ := fun x hx => by
          simp only [ω0, hx, ↓reduceDIte, mkP, P, hω_mkP]
          have : (Units.mk0 x hx)⁻¹.1 = x⁻¹ := rfl
          rw [this, map_inv₀]
        let Jab : O := ∑ t : F, (ω0 t) ^ a * (ω0 (1 - t)) ^ b
        have hGJ : Gp a * Gp b = -Jab * Gp j := by
          have hGp_eq : ∀ k : ℕ, 1 ≤ k → Gp k = -(∑ x : F, ψ x * (ω0 x) ^ k) := fun k hk => by
            simp only [Gp]
            congr 1
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun u : Fˣ => (u : F))))]
            · rw [Finset.sum_image (fun u _ v _ h => Units.ext h)]
              exact Finset.sum_congr rfl fun u _ => by rw [hω0_u]
            · intro x _ hnot
              have hx0 : x = 0 := by
                by_contra hne
                exact hnot (Finset.mem_image.mpr ⟨Units.mk0 x hne, Finset.mem_univ _, rfl⟩)
              subst hx0; simp [ω0, zero_pow (by omega : k ≠ 0)]
          rw [hGp_eq a (pow_pos hp.pos i), hGp_eq b hb1, hGp_eq j hj1, neg_mul_neg, neg_mul_neg,
              Finset.sum_mul_sum]
          have hreidx : ∑ x : F, ∑ y : F, ψ x * (ω0 x) ^ a * (ψ y * (ω0 y) ^ b) =
              ∑ z : F, ψ z * ∑ x : F, (ω0 x) ^ a * (ω0 (z - x)) ^ b := by
            calc ∑ x : F, ∑ y : F, ψ x * (ω0 x) ^ a * (ψ y * (ω0 y) ^ b)
                = ∑ x : F, ∑ z : F, ψ z * ((ω0 x) ^ a * (ω0 (z - x)) ^ b) := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
                    change ψ x * (ω0 x) ^ a * (ψ y * (ω0 y) ^ b) =
                      ψ (x + y) * ((ω0 x) ^ a * (ω0 (x + y - x)) ^ b)
                    rw [add_sub_cancel_left, show ψ (x + y) = ψ x * ψ y from hψ_add x y]; ring
              _ = ∑ z : F, ∑ x : F, ψ z * ((ω0 x) ^ a * (ω0 (z - x)) ^ b) := Finset.sum_comm
              _ = ∑ z : F, ψ z * ∑ x : F, (ω0 x) ^ a * (ω0 (z - x)) ^ b :=
                    Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
          rw [hreidx]
          have hterm_z : ∀ z : F, ψ z * ∑ x : F, (ω0 x) ^ a * (ω0 (z - x)) ^ b =
              ψ z * (ω0 z) ^ j * Jab := fun z => by
            by_cases hz0 : z = 0
            · subst hz0
              have hω0_zero : ω0 0 = 0 := by simp [ω0]
              simp_rw [zero_sub]
              rw [hω0_zero, zero_pow (by omega : j ≠ 0), mul_zero, zero_mul]
              have hinner0 : ∑ x : F, (ω0 x) ^ a * (ω0 (-x)) ^ b = 0 := by
                have h1 : ∀ x : F, (ω0 x) ^ a * (ω0 (-x)) ^ b = (ω0 (-1)) ^ b * (ω0 x) ^ j := fun x => by
                  rw [show -x = -1 * x by ring, hω0_mul, mul_pow, ← hab_eq, pow_add]; ring
                simp_rw [h1, ← Finset.mul_sum]
                have hsum0 : ∑ x : F, (ω0 x) ^ j = 0 := by
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun u : Fˣ => (u : F))))]
                  · rw [Finset.sum_image (fun u _ v _ h => Units.ext h)]
                    simpa [hω0_u] using hω_sum_zero j hj1 hj2
                  · intro x _ hnot
                    have hx0 : x = 0 := by
                      by_contra hne; exact hnot (Finset.mem_image.mpr ⟨Units.mk0 x hne, Finset.mem_univ _, rfl⟩)
                    subst hx0; simp [ω0, zero_pow (by omega : j ≠ 0)]
                rw [hsum0, mul_zero]
              rw [hinner0, mul_zero]
            · have hinner_nz : ∑ x : F, (ω0 x) ^ a * (ω0 (z - x)) ^ b = (ω0 z) ^ j * Jab := by
                simp only [Jab, Finset.mul_sum]
                refine (Fintype.sum_equiv (Equiv.mulRight₀ z hz0) _ _ fun t => ?_).symm
                change (ω0 z) ^ j * ((ω0 t) ^ a * (ω0 (1 - t)) ^ b) =
                  (ω0 (t * z)) ^ a * (ω0 (z - t * z)) ^ b
                rw [show z - t * z = (1 - t) * z by ring, hω0_mul, hω0_mul, mul_pow, mul_pow, ← hab_eq, pow_add]
                ring
              rw [hinner_nz]; ring
          simp_rw [hterm_z, ← Finset.sum_mul]
          rw [mul_comm]
        -- Compute mkP Jab = ι ((-1)^(a + 1) * C(q - 1 - b, a)) ≠ 0!
        have hv_Jab : v Jab = 1 := by
          rw [hv_one_iff]
          intro hmem
          have h0 : mkP Jab = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          set A := q - 1 - a
          set B := q - 1 - b
          have hA_pos : 1 ≤ A := by
            have : p ^ i < p ^ n := Nat.pow_lt_pow_right hp.one_lt hi_lt
            omega
          have hB_pos : 1 ≤ B := by omega
          have hmk_Jab : mkP Jab = ι (∑ t : F, t ^ A * (1 - t) ^ B) := by
            simp only [Jab, map_sum, map_mul, map_pow]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht0 : t = 0
            · subst ht0; simp [ω0, zero_pow (show a ≠ 0 from pow_ne_zero i hp.ne_zero), zero_pow (by omega : A ≠ 0)]
            · by_cases ht1 : t = 1
              · subst ht1; simp [ω0, sub_self, zero_pow (by omega : b ≠ 0), zero_pow (by omega : B ≠ 0)]
              · have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
                rw [hω0_mkP t ht0, hω0_mkP (1 - t) h1t]
                have hpow_inv : ∀ y : F, y ≠ 0 → ∀ r : ℕ, r < q - 1 →
                    (ι y)⁻¹ ^ r = ι (y ^ (q - 1 - r)) := fun y hy r hr => by
                  have hyq : y ^ (q - 1) = 1 := by
                    have hc : Fintype.card Fˣ = q - 1 := by rw [Fintype.card_units, hcard]
                    have hu : (Units.mk0 y hy) ^ (q - 1) = 1 := by rw [← hc, pow_card_eq_one]
                    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu
                  have hmul : (ι y) ^ r * ι (y ^ (q - 1 - r)) = 1 := by
                    rw [← map_pow, ← map_mul, ← pow_add, Nat.add_sub_of_le (le_of_lt hr), hyq, map_one]
                  have hιy : ι y ≠ 0 := fun h => hy (ι.injective (by rwa [map_zero]))
                  apply mul_left_cancel₀ (pow_ne_zero r hιy)
                  rw [← mul_pow, mul_inv_cancel₀ hιy, one_pow, hmul]
                rw [hpow_inv t ht0 a (by omega), hpow_inv (1 - t) h1t b (by omega), map_pow, map_pow]
          have hsum_F : ∑ t : F, t ^ A * (1 - t) ^ B = 0 := ι.injective (by rw [← hmk_Jab, h0, map_zero])
          have hexp : ∑ t : F, t ^ A * (1 - t) ^ B =
              ((-1 : F) ^ (a + 1)) * ((Nat.choose B a : ℕ) : F) := by
            have hbinF : ∀ t : F, t ^ A * (1 - t) ^ B =
                ∑ r ∈ Finset.range (B + 1), ((-1 : F) ^ r * (Nat.choose B r : F)) * t ^ (A + r) := fun t => by
              rw [sub_eq_add_neg, add_comm, add_pow, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]; ring
            simp_rw [hbinF]
            rw [Finset.sum_comm]
            have hpow_sum : ∀ r ∈ Finset.range (B + 1),
                ∑ t : F, ((-1 : F) ^ r * (Nat.choose B r : F)) * t ^ (A + r) =
                if r = a then (-1 : F) ^ (a + 1) * (Nat.choose B a : F) else 0 := by
              intro r hr
              rw [Finset.mem_range] at hr
              rw [← Finset.mul_sum]
              have hAr_pos : 1 ≤ A + r := by omega
              have hAr_hi : A + r < 2 * (q - 1) := by omega
              by_cases hra : r = a
              · subst hra
                have hAq : A + a = q - 1 := by omega
                rw [hAq, if_pos rfl]
                have hsum1 : ∑ t : F, t ^ (q - 1) = -1 := by
                  have h0 : (0 : F) ^ (q - 1) = 0 := zero_pow (by omega)
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun u : Fˣ => (u : F))))]
                  · rw [Finset.sum_image (fun u _ v _ h => Units.ext h)]
                    have hu1 : ∀ u : Fˣ, (u : F) ^ (q - 1) = 1 := fun u => by
                      have hc : Fintype.card Fˣ = q - 1 := by rw [Fintype.card_units, hcard]
                      have hu : u ^ (q - 1) = 1 := by rw [← hc, pow_card_eq_one]
                      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu
                    simp only [hu1, Finset.sum_const, Finset.card_univ, Fintype.card_units, hcard, nsmul_eq_mul, mul_one]
                    have hq0 : ((p ^ n : ℕ) : F) = 0 := by rw [Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow (by omega)]
                    have h1 : ((p ^ n - 1 : ℕ) : F) + ((1 : ℕ) : F) = ((p ^ n : ℕ) : F) := by
                      rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.one_le_pow n p hp.pos)]
                    simp only [Nat.cast_one] at h1
                    linear_combination h1 + hq0
                  · intro x _ hnot
                    have hx0 : x = 0 := by
                      by_contra hne; exact hnot (Finset.mem_image.mpr ⟨Units.mk0 x hne, Finset.mem_univ _, rfl⟩)
                    subst hx0; exact h0
                rw [hsum1, pow_succ]; ring
              · rw [if_neg hra]
                have hndvd_Ar : ¬ (q - 1) ∣ (A + r) := by
                  intro hdvd
                  rcases hdvd with ⟨k, hk⟩
                  have hk1 : k = 1 := by
                    by_cases hk0 : k = 0
                    · subst hk0; simp at hk; omega
                    · by_cases hk2 : 2 ≤ k
                      · have := Nat.mul_le_mul_left (q - 1) hk2; omega
                      · omega
                  rw [hk1, mul_one] at hk; omega
                have hsum0 : ∑ t : F, t ^ (A + r) = 0 := by
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun u : Fˣ => (u : F))))]
                  · rw [Finset.sum_image (fun u _ v _ h => Units.ext h)]
                    let χr : Fˣ →* F :=
                      { toFun := fun u => (u : F) ^ (A + r)
                        map_one' := by simp
                        map_mul' := fun x y => by simp [mul_pow] }
                    apply sum_hom_eq_zero_of_ne_one χr (a := gen)
                    simp only [χr, MonoidHom.coe_mk, OneHom.coe_mk]
                    intro h1
                    have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1) : gen ^ (A + r) = 1)
                    rw [hord_gen] at hdvd; exact hndvd_Ar hdvd
                  · intro x _ hnot
                    have hx0 : x = 0 := by
                      by_contra hne; exact hnot (Finset.mem_image.mpr ⟨Units.mk0 x hne, Finset.mem_univ _, rfl⟩)
                    subst hx0; exact zero_pow (by omega)
                rw [hsum0, mul_zero]
            rw [Finset.sum_congr rfl hpow_sum, Finset.sum_ite_eq']
            simp [Finset.mem_range, show a < B + 1 by omega]
          rw [hexp] at hsum_F
          have hch0 : ((Nat.choose B a : ℕ) : F) = 0 :=
            (mul_eq_zero.mp hsum_F).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
          have hch0_ZMod : ((Nat.choose B a : ℕ) : ZMod p) = 0 := by
            apply (algebraMap (ZMod p) F).injective
            simpa [map_natCast] using hch0
          rw [choose_pow_mod_prime i B] at hch0_ZMod
          have hBi_eq : (B / p ^ i) % p = p - ji := by
            have hjhi_lt : jhi < p ^ (n - 1 - i) := by
              rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos (i + 1))]
              have : p ^ (n - 1 - i) * p ^ (i + 1) = p ^ n := by rw [← pow_add]; congr 1; omega
              omega
            have hpow_n : p ^ n = p ^ i * (p * p ^ (n - 1 - i)) := by
              rw [← pow_succ', ← pow_add]; congr 1; omega
            have hp1 : 1 ≤ p ^ i := Nat.one_le_pow i p hp.pos
            have hB_eq : B = (p ^ i - 1 - jlo) + p ^ i * ((p - ji) + p * (p ^ (n - 1 - i) - 1 - jhi)) := by
              have hp2 : 1 ≤ p ^ (n - 1 - i) := Nat.one_le_pow (n - 1 - i) p hp.pos
              have hbz : (b : ℤ) = (jlo : ℤ) + (p : ℤ) ^ i * (((ji : ℤ) - 1) + (p : ℤ) * (jhi : ℤ)) := by
                have hcast := congrArg (Nat.cast (R := ℤ)) hb_eq
                simpa [Nat.cast_sub hji_pos] using hcast
              have hpnz : (p : ℤ) ^ n = (p : ℤ) ^ i * ((p : ℤ) * (p : ℤ) ^ (n - 1 - i)) := by exact_mod_cast hpow_n
              simp only [B, q]
              zify [hp1, hp2, (by omega : b ≤ p ^ n - 1), (by omega : 1 ≤ p ^ n), (by omega : jlo ≤ p ^ i - 1),
                    (by omega : ji ≤ p), (by omega : jhi ≤ p ^ (n - 1 - i) - 1)]
              rw [hbz, hpnz]; ring
            have hdiv_B : B / p ^ i = (p - ji) + p * (p ^ (n - 1 - i) - 1 - jhi) := by
              have hrem_lt : p ^ i - 1 - jlo < p ^ i :=
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (pow_pos hp.pos i) Nat.zero_lt_one)
              rw [hB_eq, Nat.add_mul_div_left _ _ (pow_pos hp.pos i),
                  Nat.div_eq_of_lt hrem_lt, zero_add]
            rw [hdiv_B, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hBi_eq] at hch0_ZMod
          have hdvd_p : p ∣ p - ji := (ZMod.natCast_eq_zero_iff _ p).mp hch0_ZMod
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd_p
        have hs_pos : 1 ≤ s := by
          have := digitSum_eq_sum_digits hp.two_le n j hj_lt
          have hmem : i ∈ Finset.range n := Finset.mem_range.mpr hi_lt
          have hle : (j / p ^ i) % p ≤ digitSum p j := by
            rw [this]
            exact Finset.single_le_sum (f := fun k => (j / p ^ k) % p) (fun _ _ => Nat.zero_le _) hmem
          omega
        have hih_b : v (Gp b) = ρ ^ (s - 1) := ih (s - 1) (by omega) b hdig_b hb1 hb2
        have hv_Gpa : v (Gp a) = ρ := by rw [show a = p ^ i from rfl, hGp_pow, hv_Gp_one]
        have hv_eq : v (Gp a) * v (Gp b) = v (Gp j) := by
          have h1 := congrArg v hGJ
          rw [map_mul, map_mul, Valuation.map_neg v Jab, hv_Jab, one_mul] at h1
          exact h1
        rw [← hv_eq, hv_Gpa, hih_b, ← pow_succ', Nat.sub_add_cancel hs_pos]
  intro j hj1 hj2
  exact haux (digitSum p j) j rfl hj1 hj2

/-- **Stickelberger's Monomial Degree Bound (Beierle–Beyne Corollary 1.3 — 100% Zero-Axiom Proof):**
If `F` is a finite field of order `p^n` (`p` prime, `n ≥ 1`) and `x ↦ x^d` (`1 ≤ d ≤ p^n - 1`)
is planar on `F`, then for ALL `1 ≤ e ≤ p^n - 1`,
`2 * s_p(e ⋆ d) ≤ 2 * s_p(e) + n * (p - 1)` (i.e., `¬ ViolatesStickelberger p n d`). -/
theorem planar_monomial_stickelberger_bound
    {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ n - 1)
    (hplanar : IsPlanar (fun x : F => x ^ d)) :
    ¬ ViolatesStickelberger p n d := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_prime_pow hp hn hcard
  -- Step 0: Exclude p = 2 immediately!
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    exact isPlanar_not_char_two (fun x : F => x ^ d) hplanar
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd : Odd p := hp.odd_of_ne_two hp_ne2
  have h2div : 2 * (n * (p - 1) / 2) = n * (p - 1) := by
    rcases hodd with ⟨t, ht⟩
    have hp1 : p - 1 = 2 * t := by omega
    have : n * (p - 1) = 2 * (n * t) := by rw [hp1]; ring
    omega
  set q := p ^ n
  have hq3 : 3 ≤ q := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hn)
  have hqm1_ge2 : 2 ≤ q - 1 := by omega
  set m := p * (q - 1)
  have hm_pos : 0 < m := Nat.mul_pos hp.pos (by omega)
  haveI : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  haveI : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)⟩
  -- Step 1: Work in O = 𝓞 (CyclotomicField m ℚ)!
  let K := CyclotomicField m ℚ
  haveI : NumberField K := inferInstanceAs (NumberField (CyclotomicField m ℚ))
  let O := NumberField.RingOfIntegers K
  have hcyc := CyclotomicField.isCyclotomicExtension m ℚ
  obtain ⟨ζK, hζK⟩ : ∃ r : K, IsPrimitiveRoot r m :=
    hcyc.exists_isPrimitiveRoot (Set.mem_singleton m) (Nat.ne_of_gt hm_pos)
  have hζK_int : IsIntegral ℤ ζK := by
    refine ⟨X ^ m - 1, monic_X_pow_sub_C 1 (Nat.ne_of_gt hm_pos), ?_⟩
    simp [hζK.pow_eq_one]
  let ζ : O := ⟨ζK, hζK_int⟩
  have hζ : IsPrimitiveRoot ζ m := by
    rw [IsPrimitiveRoot.iff_def]
    constructor
    · apply Subtype.ext
      change (algebraMap O K) (ζ ^ m) = (algebraMap O K) 1
      rw [map_pow, map_one]
      exact hζK.pow_eq_one
    · intro l hl
      apply hζK.dvd_of_pow_eq_one l
      have h1 := congrArg (algebraMap O K) hl
      rw [map_pow, map_one] at h1
      exact h1
  let ζp : O := ζ ^ (q - 1)
  let ζq : O := ζ ^ p
  have hζp : IsPrimitiveRoot ζp p := by
    have h1 := hζ.pow_of_dvd (by omega : q - 1 ≠ 0) (dvd_mul_left (q - 1) p)
    have hdiv : m / (q - 1) = p := Nat.mul_div_cancel p (by omega)
    rwa [hdiv] at h1
  have hζq : IsPrimitiveRoot ζq (q - 1) := by
    have h1 := hζ.pow_of_dvd hp.ne_zero (dvd_mul_right p (q - 1))
    have hdiv : m / p = q - 1 := Nat.mul_div_cancel_left (q - 1) hp.pos
    rwa [hdiv] at h1
  -- Step 2: Maximal ideal P ⊂ O containing (p : O) and HeightOneSpectrum valuation v!
  have hp_span_ne_top : Ideal.span {(p : O)} ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨y, hy⟩
    have hyK : ((p : ℚ) : K) * (y : K) = 1 := by
      have := congrArg (algebraMap O K) hy
      simpa using this.symm
    have hpinv : (y : K) = algebraMap ℚ K ((p : ℚ)⁻¹) := by
      have hpQ : algebraMap ℚ K (p : ℚ) ≠ 0 := by
        rw [map_natCast]; exact Nat.cast_ne_zero.mpr hp.ne_zero
      have hyK' : algebraMap ℚ K (p : ℚ) * (y : K) = 1 := by
        simpa [map_natCast] using hyK
      apply mul_left_cancel₀ hpQ
      rw [hyK', ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), map_one]
    have hintQ : IsIntegral ℤ ((p : ℚ)⁻¹) := by
      have hyint : IsIntegral ℤ (y : K) := y.2
      rw [hpinv] at hyint
      exact isIntegral_algebraMap_iff.mp hyint
    rcases IsIntegrallyClosed.isIntegral_iff.mp hintQ with ⟨z, hz⟩
    have hzp : (z : ℚ) * (p : ℚ) = 1 := by
      have hz' : (z : ℚ) = (p : ℚ)⁻¹ := by simpa using hz
      rw [hz', inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
    have hzp_int : z * (p : ℤ) = 1 := by exact_mod_cast hzp
    have hdvd : (p : ℤ) ∣ 1 := ⟨z, by linarith⟩
    have := Int.le_of_dvd (by norm_num) hdvd
    omega
  obtain ⟨P, hP_max, hP_le⟩ := Ideal.exists_le_maximal (Ideal.span {(p : O)}) hp_span_ne_top
  have hp_mem_P : (p : O) ∈ P := hP_le (Ideal.subset_span rfl)
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hp_mem_P
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hp_mem_P
  let w : IsDedekindDomain.HeightOneSpectrum O := ⟨P, hP_max.isPrime, hP_ne_bot⟩
  let v := w.intValuation
  let ρ := v (ζp - 1)
  have hv_one_iff : ∀ x : O, v x = 1 ↔ x ∉ P := fun x => w.intValuation_eq_one_iff
  have hnot_mem_of_coprime : ∀ a : ℕ, ¬ p ∣ a → (a : O) ∉ P := by
    intro a hndvd haP
    have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hbez := Nat.gcd_eq_gcd_ab a p
    rw [hcop.gcd_eq_one] at hbez
    have h1P : (1 : O) ∈ P := by
      have hcast : (1 : O) = (a : O) * (Nat.gcdA a p : O) + (p : O) * (Nat.gcdB a p : O) := by
        exact_mod_cast hbez
      rw [hcast]
      exact P.add_mem (P.mul_mem_right _ haP) (P.mul_mem_right _ hp_mem_P)
    exact hP_max.ne_top ((Ideal.eq_top_iff_one P).mpr h1P)
  have hv_nat_of_ndvd : ∀ a : ℕ, ¬ p ∣ a → v (a : O) = 1 := fun a h =>
    (hv_one_iff _).mpr (hnot_mem_of_coprime a h)
  have hndvd_qm1 : ¬ p ∣ (q - 1) := by
    rintro ⟨t, ht⟩
    rcases (dvd_pow_self p (by omega : n ≠ 0) : p ∣ q) with ⟨s, hs⟩
    have hst : t ≤ s := by
      by_contra hlt
      have : p * s < p * t := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
      omega
    have h1 : p * (s - t) = 1 := by rw [Nat.mul_sub]; omega
    exact hp.ne_one (Nat.eq_one_of_mul_eq_one_right h1)
  -- Steps 3–4 from Helper 2A:
  obtain ⟨hv_p, hρ_ne, hρ_lt1, hρ_pow_le_iff, hconj_val⟩ :=
    cyclotomic_poly_conj_val (K := K) hp hp3 w hP_max hp_mem_P hζp
  -- Step 5: Construct field embedding ι : F →+* O ⧸ P and Teichmüller lift ω : Fˣ →* O!
  haveI : P.IsMaximal := hP_max
  let k := O ⧸ P
  letI : Field k := Ideal.Quotient.field P
  let mkP : O →+* k := Ideal.Quotient.mk P
  haveI : CharP k p := by
    have hp0 : (p : k) = 0 := by
      rw [show (p : k) = mkP (p : O) by simp, Ideal.Quotient.eq_zero_iff_mem]; exact hp_mem_P
    have hring : ringChar k = p := by
      have hdvd : ringChar k ∣ p := ringChar.dvd hp0
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
      · exfalso
        have : (1 : k) = 0 := by simpa [h1] using (CharP.cast_eq_zero k (ringChar k))
        exact one_ne_zero this
      · exact heq
    rw [← hring]; exact ringChar.charP k
  have hζq_bar : IsPrimitiveRoot (mkP ζq) (q - 1) := by
    have hbar_pow : (mkP ζq) ^ (q - 1) = 1 := by rw [← map_pow, hζq.pow_eq_one, map_one]
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hbar_pow, fun l hl => ?_⟩
    set r := l % (q - 1)
    have hr_lt : r < q - 1 := Nat.mod_lt l (by omega)
    have hr_pow : (mkP ζq) ^ r = 1 := by
      have hdiv := (Nat.mod_add_div l (q - 1)).symm
      rw [hdiv, pow_add, pow_mul, hbar_pow, one_pow, mul_one] at hl
      exact hl
    have hr0 : r = 0 := by
      by_contra hne
      have hmem : 1 - ζq ^ r ∈ P := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_pow, hr_pow, sub_self]
      have hqm1_prod : ((q - 1 : ℕ) : O) = ∏ a ∈ Finset.Ico 1 (q - 1), (1 - ζq ^ a) := by
        let ζqK : K := algebraMap O K ζq
        have hζqK : IsPrimitiveRoot ζqK (q - 1) := by
          rw [IsPrimitiveRoot.iff_def]
          refine ⟨by have h := congrArg (algebraMap O K) hζq.pow_eq_one; simpa [ζqK] using h, fun t ht => ?_⟩
          apply hζq.dvd_of_pow_eq_one t
          apply Subtype.ext
          change (algebraMap O K) (ζq ^ t) = (algebraMap O K) 1
          rw [map_pow, map_one]; exact ht
        have heval_K := nat_eq_prod_one_sub_primRoot (by omega) hζqK
        apply Subtype.ext
        change (algebraMap O K) ((q - 1 : ℕ) : O) = (algebraMap O K) (∏ a ∈ Finset.Ico 1 (q - 1), (1 - ζq ^ a))
        simp only [map_natCast, map_prod, map_sub, map_one, map_pow]
        exact heval_K
      have hqm1_P : ((q - 1 : ℕ) : O) ∈ P := by
        rw [hqm1_prod]
        rcases Finset.dvd_prod_of_mem (fun a => 1 - ζq ^ a)
          (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hne, hr_lt⟩) with ⟨t, ht⟩
        rw [ht]; exact P.mul_mem_right t hmem
      exact hnot_mem_of_coprime (q - 1) hndvd_qm1 hqm1_P
    exact Nat.dvd_of_mod_eq_zero hr0
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_gen : orderOf gen = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  have hgen_pow_qm1 : (gen : F) ^ (q - 1) = 1 := by
    have : gen ^ (q - 1) = 1 := by rw [← hord_gen, pow_orderOf_eq_one]
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val this
  have hgen_int : IsIntegral (ZMod p) (gen : F) :=
    ⟨X ^ (q - 1) - 1, monic_X_pow_sub_C 1 (by omega), by simp [hgen_pow_qm1]⟩
  have hmin_dvd : minpoly (ZMod p) (gen : F) ∣ (X ^ (q - 1) - 1 : (ZMod p)[X]) := by
    apply minpoly.dvd; simp [hgen_pow_qm1]
  have hmin_root : ∃ c : ℕ, c < q - 1 ∧ aeval ((mkP ζq) ^ c) (minpoly (ZMod p) (gen : F)) = 0 := by
    let mp := minpoly (ZMod p) (gen : F)
    have hmp_deg : 1 ≤ mp.natDegree := minpoly.natDegree_pos hgen_int
    have hprod_k : (X ^ (q - 1) - 1 : k[X]) = ∏ i ∈ Finset.range (q - 1), (X - C ((mkP ζq) ^ i)) :=
      X_pow_sub_one_eq_prod (by omega) hζq_bar
    have hmp_dvd_k : mp.map (algebraMap (ZMod p) k) ∣ ∏ i ∈ Finset.range (q - 1), (X - C ((mkP ζq) ^ i)) := by
      rw [← hprod_k]
      simpa using Polynomial.map_dvd (algebraMap (ZMod p) k) hmin_dvd
    have hmp_nu : ¬ IsUnit (mp.map (algebraMap (ZMod p) k)) := by
      intro hu
      have h0 := natDegree_eq_zero_of_isUnit hu
      rw [natDegree_map_eq_of_injective (algebraMap (ZMod p) k).injective] at h0
      omega
    obtain ⟨f, hf_irr, hf_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hmp_nu
      (by
        intro h0
        have := congrArg Polynomial.natDegree h0
        rw [natDegree_map_eq_of_injective (algebraMap (ZMod p) k).injective, natDegree_zero] at this
        omega)
    have hf_dvd_prod : f ∣ ∏ i ∈ Finset.range (q - 1), (X - C ((mkP ζq) ^ i)) := dvd_trans hf_dvd hmp_dvd_k
    obtain ⟨c, hc_mem, hf_dvd_lin⟩ := hf_irr.prime.exists_mem_finset_dvd hf_dvd_prod
    have hlin_irr : Irreducible (X - C ((mkP ζq) ^ c) : k[X]) := irreducible_X_sub_C _
    have hlin_dvd_f : (X - C ((mkP ζq) ^ c)) ∣ f :=
      (hf_irr.associated_of_dvd hlin_irr hf_dvd_lin).symm.dvd
    have hlin_dvd_mp : (X - C ((mkP ζq) ^ c)) ∣ mp.map (algebraMap (ZMod p) k) := dvd_trans hlin_dvd_f hf_dvd
    refine ⟨c, Finset.mem_range.mp hc_mem, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map]
    exact dvd_iff_isRoot.mp hlin_dvd_mp
  rcases hmin_root with ⟨c, _, hc_root⟩
  have hlog : ∀ u : Fˣ, ∃ r : ℕ, r < q - 1 ∧ gen ^ r = u := fun u => by
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hgen u)
    have hpos : (0 : ℤ) < orderOf gen := by rw [hord_gen]; omega
    set r : ℕ := (t % (orderOf gen : ℤ)).toNat
    have hnn : 0 ≤ t % (orderOf gen : ℤ) := Int.emod_nonneg t (ne_of_gt hpos)
    have hlt : t % (orderOf gen : ℤ) < orderOf gen := Int.emod_lt_of_pos t hpos
    refine ⟨r, by omega, ?_⟩
    have hrz : (r : ℤ) = t % (orderOf gen : ℤ) := Int.toNat_of_nonneg hnn
    rw [← ht, ← zpow_natCast, hrz]
    have hdiv := (Int.emod_add_mul_ediv t (orderOf gen : ℤ)).symm
    conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
  let logG : Fˣ → ℕ := fun u => Classical.choose (hlog u)
  have hlog_pow : ∀ u : Fˣ, gen ^ (logG u) = u := fun u => (Classical.choose_spec (hlog u)).2
  let zc : k := (mkP ζq) ^ c
  have hpoly_eq : ∀ P Q : (ZMod p)[X], aeval (gen : F) P = aeval (gen : F) Q →
      aeval zc P = aeval zc Q := by
    intro P Q hPQ
    have hdvd : minpoly (ZMod p) (gen : F) ∣ (P - Q) :=
      minpoly.dvd (ZMod p) (gen : F) (by rw [map_sub, hPQ, sub_self])
    rcases hdvd with ⟨R, hR⟩
    have h0 : aeval zc (P - Q) = 0 := by rw [hR, map_mul, hc_root, zero_mul]
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  let polyOf : F → (ZMod p)[X] := fun x => if hx : x = 0 then 0 else X ^ (logG (Units.mk0 x hx))
  have hpolyOf : ∀ x : F, aeval (gen : F) (polyOf x) = x := fun x => by
    by_cases hx : x = 0
    · subst hx; simp [polyOf]
    · simp only [polyOf, hx, ↓reduceDIte, map_pow, aeval_X]
      have := congrArg Units.val (hlog_pow (Units.mk0 x hx))
      simpa [Units.val_pow_eq_pow_val] using this
  let ι : F →+* k :=
    { toFun := fun x => aeval zc (polyOf x)
      map_one' := by
        have h1 : aeval (gen : F) (polyOf 1) = aeval (gen : F) (1 : (ZMod p)[X]) := by rw [hpolyOf, map_one]
        rw [hpoly_eq _ _ h1, map_one]
      map_mul' := fun x y => by
        have h1 : aeval (gen : F) (polyOf (x * y)) = aeval (gen : F) (polyOf x * polyOf y) := by
          rw [hpolyOf, map_mul, hpolyOf, hpolyOf]
        rw [hpoly_eq _ _ h1, map_mul]
      map_zero' := by simp [polyOf]
      map_add' := fun x y => by
        have h1 : aeval (gen : F) (polyOf (x + y)) = aeval (gen : F) (polyOf x + polyOf y) := by
          rw [hpolyOf, map_add, hpolyOf, hpolyOf]
        rw [hpoly_eq _ _ h1, map_add] }
  have hι_gen : ι (gen : F) = (mkP ζq) ^ c := by
    change aeval zc (polyOf (gen : F)) = zc
    have h1 : aeval (gen : F) (polyOf (gen : F)) = aeval (gen : F) (X : (ZMod p)[X]) := by rw [hpolyOf, aeval_X]
    rw [hpoly_eq _ _ h1, aeval_X]
  let ζ0 : O := ζq ^ c
  have hζ0_pow : ζ0 ^ (q - 1) = 1 := by
    simp only [ζ0]; rw [← pow_mul, mul_comm, pow_mul, hζq.pow_eq_one, one_pow]
  have hζ0_prim : IsPrimitiveRoot ζ0 (q - 1) := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hζ0_pow, fun l hl => ?_⟩
    have hbar : (ι (gen : F)) ^ l = 1 := by
      rw [hι_gen, ← map_pow, ← map_pow]; simpa [ζ0] using congrArg mkP hl
    have hgen_pow : gen ^ l = 1 := by
      apply Units.ext
      apply ι.injective
      rw [Units.val_one, map_one]; simpa [Units.val_pow_eq_pow_val, map_pow] using hbar
    simpa [hord_gen] using orderOf_dvd_of_pow_eq_one hgen_pow
  have hpow_ζ0_eq : ∀ a b : ℕ, gen ^ a = gen ^ b → ζ0 ^ a = ζ0 ^ b := by
    have haux : ∀ a b : ℕ, gen ^ a = gen ^ b → a ≤ b → ζ0 ^ a = ζ0 ^ b := by
      intro a b hab hle
      have h1 : gen ^ (b - a) = 1 := by
        apply mul_right_cancel (b := gen ^ a)
        rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hab]
      have hdvd : q - 1 ∣ b - a := by simpa [hord_gen] using orderOf_dvd_of_pow_eq_one h1
      rcases hdvd with ⟨t, ht⟩
      calc ζ0 ^ a = ζ0 ^ a * 1 := (mul_one _).symm
        _ = ζ0 ^ a * (ζ0 ^ (q - 1)) ^ t := by rw [hζ0_pow, one_pow]
        _ = ζ0 ^ (a + (q - 1) * t) := by rw [← pow_mul ζ0 (q - 1) t, ← pow_add]
        _ = ζ0 ^ b := by rw [← ht, Nat.add_sub_of_le hle]
    intro a b hab
    rcases le_total a b with hle | hle
    · exact haux a b hab hle
    · exact (haux b a hab.symm hle).symm
  let ω : Fˣ →* O :=
    { toFun := fun u => ζ0 ^ (logG u)
      map_one' := by simpa using hpow_ζ0_eq (logG 1) 0 (by rw [hlog_pow, pow_zero])
      map_mul' := fun x y => by
        rw [← pow_add]
        exact hpow_ζ0_eq (logG (x * y)) (logG x + logG y) (by rw [pow_add, hlog_pow, hlog_pow, hlog_pow]) }
  have hω_gen : ω gen = ζ0 := by simpa [ω] using hpow_ζ0_eq (logG gen) 1 (by rw [hlog_pow, pow_one])
  have hω_pow_qm1 : ∀ u : Fˣ, (ω u) ^ (q - 1) = 1 := fun u => by
    change (ζ0 ^ logG u) ^ (q - 1) = 1
    rw [← pow_mul, mul_comm, pow_mul, hζ0_pow, one_pow]
  have hω_mkP : ∀ u : Fˣ, mkP (ω u) = ι (u : F) := fun u => by
    change mkP (ζ0 ^ logG u) = ι (u : F)
    conv_rhs => rw [← hlog_pow u]
    rw [Units.val_pow_eq_pow_val, map_pow mkP, map_pow ι, hι_gen]
    simp [ζ0, map_pow]
  have hv_ω : ∀ u : Fˣ, v (ω u) = 1 := fun u => by
    rw [hv_one_iff]
    intro hmem
    have h0 : mkP (ω u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hω_mkP] at h0
    exact u.ne_zero (ι.injective (by rwa [map_zero]))
  have hω_inv : ∀ u : Fˣ, ω u * ω u⁻¹ = 1 := fun u => by rw [← map_mul, mul_inv_cancel, map_one]
  have hω_sum_zero : ∀ j : ℕ, 1 ≤ j → j ≤ q - 2 → ∑ u : Fˣ, (ω u⁻¹) ^ j = 0 := by
    intro j hj1 hj2
    let χ : Fˣ →* O :=
      { toFun := fun u => (ω u⁻¹) ^ j
        map_one' := by simp
        map_mul' := fun x y => by rw [mul_inv_rev, map_mul, mul_pow, mul_comm] }
    apply sum_hom_eq_zero_of_ne_one χ (a := gen⁻¹)
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv, hω_gen]
    intro h1
    have hdvd := hζ0_prim.dvd_of_pow_eq_one j h1
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  -- Step 6: Absolute trace and additive character ψ : F → O via x ↦ ζp ^ (tr x).val!
  obtain ⟨tr, htr_eq, htr_frob, z0, hz0⟩ := exists_absTrace (F := F) (p := p) (n := n) hn hcard
  let ψ : F → O := fun x => ζp ^ (tr x).val
  have hpow_mod_p : ∀ a b : ℕ, a ≡ b [MOD p] → ζp ^ a = ζp ^ b := fun a b hab => by
    have ha : ζp ^ a = ζp ^ (a % p) := by
      conv_lhs => rw [← Nat.mod_add_div a p, pow_add, pow_mul, hζp.pow_eq_one, one_pow, mul_one]
    have hb : ζp ^ b = ζp ^ (b % p) := by
      conv_lhs => rw [← Nat.mod_add_div b p, pow_add, pow_mul, hζp.pow_eq_one, one_pow, mul_one]
    rw [ha, hb, hab]
  have hψ_add : ∀ x y : F, ψ (x + y) = ψ x * ψ y := fun x y => by
    simp only [ψ, map_add, ← pow_add]
    exact hpow_mod_p _ _ (by rw [ZMod.val_add]; exact Nat.mod_modEq _ p)
  have hψ_zero : ψ 0 = 1 := by simp [ψ]
  have hψ_neg : ∀ x : F, ψ (-x) = (ζp ^ (p - 1)) ^ (tr x).val := fun x => by
    simp only [ψ, map_neg, ← pow_mul]
    have hmod : ((-tr x).val : ℕ) ≡ (p - 1) * (tr x).val [MOD p] := by
      have h1 : ((-tr x : ZMod p) : ZMod p) = ((p - 1 : ℕ) : ZMod p) * tr x := by
        have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
          have hsum : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
            rw [← Nat.cast_add, Nat.sub_add_cancel hp.pos, ZMod.natCast_self]
          simp only [Nat.cast_one] at hsum
          linear_combination hsum
        rw [hp1]; ring
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : p - 1 < p)] at h2
      rw [h2]; exact Nat.mod_modEq _ p
    exact hpow_mod_p _ _ hmod
  have hψ_sum_zero : ∑ x : F, ψ x = 0 := by
    apply sum_addChar_eq_zero_of_ne_one ψ hψ_add (a := z0)
    intro h1
    have hdvd := hζp.dvd_of_pow_eq_one (tr z0).val h1
    have hlt : (tr z0).val < p := ZMod.val_lt _
    have hpos : 0 < (tr z0).val := Nat.pos_of_ne_zero fun h0 => hz0 ((ZMod.val_eq_zero _).mp h0)
    exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd
  -- Step 7: Planar correlation sum S(a, u) = ∑ x : F, ψ(a * x^d - u * x) has v(S(a, u)) = ρ^(n*(p-1)/2)!
  let S : F → F → O := fun a u => ∑ x : F, ψ (a * x ^ d - u * x)
  have hS_val : ∀ (a : F) (u : F), a ≠ 0 → v (S a u) = ρ ^ (n * (p - 1) / 2) := by
    intro a u ha0
    let Sbar : O := ∑ x : F, ψ (-(a * x ^ d - u * x))
    have hprod : S a u * Sbar = (q : O) := by
      simp only [S, Sbar, Finset.sum_mul_sum]
      have h1 : ∀ x y : F, ψ (a * x ^ d - u * x) * ψ (-(a * y ^ d - u * y)) =
          ψ (-(u * (x - y))) * ψ (a * (x ^ d - y ^ d)) := fun x y => by
        rw [← hψ_add, ← hψ_add]; congr 1; ring
      simp_rw [h1]
      have hreidx : ∑ x : F, ∑ y : F, ψ (-(u * (x - y))) * ψ (a * (x ^ d - y ^ d)) =
          ∑ δ : F, ψ (-(u * δ)) * ∑ y : F, ψ (a * ((y + δ) ^ d - y ^ d)) := by
        rw [Finset.sum_comm]
        calc ∑ y : F, ∑ x : F, ψ (-(u * (x - y))) * ψ (a * (x ^ d - y ^ d))
            = ∑ y : F, ∑ δ : F, ψ (-(u * δ)) * ψ (a * ((y + δ) ^ d - y ^ d)) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
                simp [sub_add_cancel]
          _ = ∑ δ : F, ∑ y : F, ψ (-(u * δ)) * ψ (a * ((y + δ) ^ d - y ^ d)) := Finset.sum_comm
          _ = ∑ δ : F, ψ (-(u * δ)) * ∑ y : F, ψ (a * ((y + δ) ^ d - y ^ d)) := by
                refine Finset.sum_congr rfl fun δ _ => (Finset.mul_sum _ _ _).symm
      rw [hreidx, Finset.sum_eq_single (0 : F)]
      · simp [hψ_zero, hcard, q]
      · intro δ _ hδ0
        have hmul_bij : Function.Bijective (fun y : F => a * y) :=
          ⟨fun _ _ h => mul_left_cancel₀ ha0 h, fun y => ⟨a⁻¹ * y, by simp [mul_inv_cancel_left₀ ha0]⟩⟩
        have hbij : Function.Bijective (fun y : F => a * ((y + δ) ^ d - y ^ d)) :=
          hmul_bij.comp (hplanar δ hδ0)
        have hinner : ∑ y : F, ψ (a * ((y + δ) ^ d - y ^ d)) = 0 := by
          rw [Fintype.sum_bijective _ hbij _ _ fun _ => rfl]
          exact hψ_sum_zero
        rw [hinner, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ 0) hnot
    let g : ℤ[X] := ∑ x : F, X ^ (tr (a * x ^ d - u * x)).val
    have hg1 : g.eval₂ (Int.castRingHom O) ζp = S a u := by
      change (Polynomial.eval₂RingHom (Int.castRingHom O) ζp) g = S a u
      simp [g, S, ψ, map_sum]
    have hg2 : g.eval₂ (Int.castRingHom O) (ζp ^ (p - 1)) = Sbar := by
      change (Polynomial.eval₂RingHom (Int.castRingHom O) (ζp ^ (p - 1))) g = Sbar
      simp only [g, Sbar, map_sum, Polynomial.coe_eval₂RingHom, eval₂_X_pow]
      exact Finset.sum_congr rfl fun x _ => (hψ_neg (a * x ^ d - u * x)).symm
    have hS_ne0 : S a u ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod
      exact (Nat.cast_ne_zero.mpr (by omega : q ≠ 0)) hprod.symm
    have hv_eq : v (S a u) = v Sbar := by
      rw [← hg1, ← hg2]; exact hconj_val g (by rwa [hg1])
    have hv_sq : (v (S a u)) ^ 2 = (ρ ^ (n * (p - 1) / 2)) ^ 2 := by
      calc (v (S a u)) ^ 2 = v (S a u) * v Sbar := by rw [sq, hv_eq]
        _ = v (S a u * Sbar) := (map_mul v _ _).symm
        _ = v (q : O) := by rw [hprod]
        _ = (v (p : O)) ^ n := by simp only [q, Nat.cast_pow, map_pow]
        _ = ρ ^ (n * (p - 1)) := by rw [hv_p, ← pow_mul, mul_comm]
        _ = (ρ ^ (n * (p - 1) / 2)) ^ 2 := by rw [← pow_mul, mul_comm (n * (p - 1) / 2) 2, h2div]
    exact wz_eq_of_sq_eq hv_sq
  -- Step 8: Gauss sums G_+(j), G_-(j) and Stickelberger Valuation Theorem from Helper 2B!
  let Gp : ℕ → O := fun j => -(∑ u : Fˣ, ψ (u : F) * (ω u⁻¹) ^ j)
  let Gm : ℕ → O := fun j => -(∑ u : Fˣ, ψ (-(u : F)) * (ω u⁻¹) ^ j)
  have hv_Gm : ∀ j : ℕ, v (Gm j) = v (Gp j) := fun j => by
    have h1 : Gm j = (ω (-1 : Fˣ)) ^ j * Gp j := by
      simp only [Gm, Gp, mul_neg, Finset.mul_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft (-1 : Fˣ)) _ _ fun u => ?_
      change ψ (-(u : F)) * (ω u⁻¹) ^ j =
        (ω (-1 : Fˣ)) ^ j * (ψ ((((-1 : Fˣ) * u : Fˣ) : F)) * (ω ((-1 : Fˣ) * u)⁻¹) ^ j)
      have hinv_neg1 : (-1 : Fˣ)⁻¹ = -1 := Units.ext (by simp)
      rw [Units.val_mul, Units.val_neg, Units.val_one, neg_mul, one_mul,
          mul_inv_rev, hinv_neg1, map_mul, mul_pow]
      have hneg_sq : (ω (-1 : Fˣ)) ^ j * (ω (-1 : Fˣ)) ^ j = 1 := by
        rw [← mul_pow, ← map_mul, neg_mul_neg, one_mul, map_one, one_pow]
      calc ψ (-(u : F)) * (ω u⁻¹) ^ j
          = ((ω (-1 : Fˣ)) ^ j * (ω (-1 : Fˣ)) ^ j) * (ψ (-(u : F)) * (ω u⁻¹) ^ j) := by rw [hneg_sq, one_mul]
        _ = (ω (-1 : Fˣ)) ^ j * (ψ (-(u : F)) * ((ω u⁻¹) ^ j * (ω (-1 : Fˣ)) ^ j)) := by ring
    rw [h1, map_mul, map_pow, hv_ω, one_pow, one_mul]
  have hv_Gp : ∀ j : ℕ, 1 ≤ j → j ≤ q - 2 → v (Gp j) = ρ ^ (digitSum p j) :=
    stickelberger_gaussSum_val hp hp3 hn hcard w hP_max ζp hζp ω gen hgen ι hω_mkP hω_sum_zero
      tr htr_eq htr_frob hψ_add hρ_ne hρ_lt1
  -- Step 9: 5-Line Double-Sum Monomial Identity -> `¬ ViolatesStickelberger p n d`!
  rintro ⟨e, he1, he2, hgt⟩
  by_cases he_top : e = q - 1
  · have hdig_e : digitSum p e = n * (p - 1) := by rw [he_top]; exact digitSum_pow_pred hp.two_le n
    have hk_le : digitSum p (starOp p n e d) ≤ n * (p - 1) := by
      have hk := starOp_pos_and_le hp.two_le hn he1 hd1
      exact digitSum_le_mul_pred hp.two_le n _ (by omega)
    omega
  have he_le2 : e ≤ q - 2 := by omega
  set k := starOp p n e d
  have hk_bounds := starOp_pos_and_le hp.two_le hn he1 hd1
  have hk_mod : k ≡ e * d [MOD q - 1] := starOp_modEq hp.two_le hn he1 hd1
  have hω_ed_k : ∀ x : Fˣ, (ω x) ^ (e * d) = (ω x) ^ k := fun x => by
    have hpow_mod : ∀ a b : ℕ, a ≡ b [MOD q - 1] → (ω x) ^ a = (ω x) ^ b := fun a b hab => by
      have ha : (ω x) ^ a = (ω x) ^ (a % (q - 1)) := by
        conv_lhs => rw [← Nat.mod_add_div a (q - 1), pow_add, pow_mul, hω_pow_qm1, one_pow, mul_one]
      have hb : (ω x) ^ b = (ω x) ^ (b % (q - 1)) := by
        conv_lhs => rw [← Nat.mod_add_div b (q - 1), pow_add, pow_mul, hω_pow_qm1, one_pow, mul_one]
      rw [ha, hb, hab]
    exact hpow_mod _ _ hk_mod.symm
  have hv_qm1 : v ((q - 1 : ℕ) : O) = 1 := hv_nat_of_ndvd (q - 1) hndvd_qm1
  -- Case 1: k = q - 1 -> single sum D0 = ∑ a : Fˣ, (ω a⁻¹)^e * S(a, 0) = -(q - 1) * Gp e!
  by_cases hk_top : k = q - 1
  · let D0 : O := ∑ a : Fˣ, (ω a⁻¹) ^ e * S (a : F) 0
    have hD0_id : D0 = -(((q - 1 : ℕ) : O) * Gp e) := by
      simp only [D0, S, zero_mul, sub_zero, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hx0 : ∑ a : Fˣ, (ω a⁻¹) ^ e * ψ ((a : F) * (0 : F) ^ d) = 0 := by
        simp only [zero_pow (by omega : d ≠ 0), mul_zero, hψ_zero, mul_one]
        exact hω_sum_zero e he1 he_le2
      have hx_nz : ∀ x : Fˣ, ∑ a : Fˣ, (ω a⁻¹) ^ e * ψ ((a : F) * (x : F) ^ d) = -Gp e := fun x => by
        simp only [Gp, neg_neg]
        refine Fintype.sum_equiv (Equiv.mulRight (x ^ d)) _ _ fun a => ?_
        change (ω a⁻¹) ^ e * ψ ((a : F) * (x : F) ^ d) =
          ψ (((a * x ^ d : Fˣ) : F)) * (ω (a * x ^ d)⁻¹) ^ e
        rw [Units.val_mul, Units.val_pow_eq_pow_val, mul_inv_rev, map_mul, mul_pow]
        have hxd : (ω (x ^ d)⁻¹) ^ e = 1 := by
          rw [← inv_pow, map_pow, ← pow_mul, mul_comm d e, hω_ed_k, hk_top, hω_pow_qm1]
        rw [hxd, one_mul, mul_comm]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun u : Fˣ => (u : F))))]
      · rw [Finset.sum_image (fun u _ v _ h => Units.ext h)]
        simp only [hx_nz, Finset.sum_const, Finset.card_univ, Fintype.card_units, hcard, nsmul_eq_mul, mul_neg]
      · intro x _ hnot
        have hx0' : x = 0 := by
          by_contra hne; exact hnot (Finset.mem_image.mpr ⟨Units.mk0 x hne, Finset.mem_univ _, rfl⟩)
        subst hx0'; exact hx0
    have hv_D0_le : v D0 ≤ ρ ^ (n * (p - 1) / 2) := by
      refine val_sum_le v _ _ _ fun a _ => ?_
      rw [map_mul, map_pow, hv_ω, one_pow, one_mul, hS_val a.1 0 a.ne_zero]
    rw [hD0_id, Valuation.map_neg, map_mul, hv_qm1, one_mul, hv_Gp e he1 he_le2, hρ_pow_le_iff] at hv_D0_le
    have hdig_k : digitSum p k = n * (p - 1) := by rw [hk_top]; exact digitSum_pow_pred hp.two_le n
    omega
  -- Case 2: 1 ≤ k ≤ q - 2 -> double sum D = (q - 1) * Gp e * Gm (q - 1 - k)!
  · have hk_le2 : k ≤ q - 2 := by omega
    let D : O := ∑ a : Fˣ, ∑ u : Fˣ, (ω a⁻¹) ^ e * (ω u) ^ k * S (a : F) (u : F)
    have hD_id : D = ((q - 1 : ℕ) : O) * Gp e * Gm (q - 1 - k) := by
      simp only [D, S]
      have hexp : ∀ a u : Fˣ, (ω a⁻¹) ^ e * (ω u) ^ k * ∑ x : F, ψ ((a : F) * x ^ d - (u : F) * x) =
          ∑ x : F, ((ω a⁻¹) ^ e * ψ ((a : F) * x ^ d)) * ((ω u) ^ k * ψ (-((u : F) * x))) := fun a u => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sub_eq_add_neg, hψ_add]; ring
      simp_rw [hexp]
      calc ∑ a : Fˣ, ∑ u : Fˣ, ∑ x : F, ((ω a⁻¹) ^ e * ψ ((a : F) * x ^ d)) * ((ω u) ^ k * ψ (-((u : F) * x)))
          = ∑ a : Fˣ, ∑ x : F, ∑ u : Fˣ, ((ω a⁻¹) ^ e * ψ ((a : F) * x ^ d)) * ((ω u) ^ k * ψ (-((u : F) * x))) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ x : F, ∑ a : Fˣ, ∑ u : Fˣ, ((ω a⁻¹) ^ e * ψ ((a : F) * x ^ d)) * ((ω u) ^ k * ψ (-((u : F) * x))) :=
              Finset.sum_comm
        _ = ∑ x : F, (∑ a : Fˣ, (ω a⁻¹) ^ e * ψ ((a : F) * x ^ d)) *
                     (∑ u : Fˣ, (ω u) ^ k * ψ (-((u : F) * x))) :=
              Finset.sum_congr rfl fun x _ => by simp only [← Finset.mul_sum, ← Finset.sum_mul]
        _ = ((q - 1 : ℕ) : O) * Gp e * Gm (q - 1 - k) := by
              have hx0 : (∑ a : Fˣ, (ω a⁻¹) ^ e * ψ ((a : F) * (0 : F) ^ d)) *
                  (∑ u : Fˣ, (ω u) ^ k * ψ (-((u : F) * (0 : F)))) = 0 := by
                simp only [zero_pow (by omega : d ≠ 0), mul_zero, neg_zero, hψ_zero, mul_one]
                rw [hω_sum_zero e he1 he_le2, zero_mul]
              have hx_nz : ∀ x : Fˣ, (∑ a : Fˣ, (ω a⁻¹) ^ e * ψ ((a : F) * (x : F) ^ d)) *
                  (∑ u : Fˣ, (ω u) ^ k * ψ (-((u : F) * (x : F)))) = Gp e * Gm (q - 1 - k) := fun x => by
                have hA : ∑ a : Fˣ, (ω a⁻¹) ^ e * ψ ((a : F) * (x : F) ^ d) = (ω x) ^ (e * d) * (-Gp e) := by
                  simp only [Gp, neg_neg, Finset.mul_sum]
                  refine Fintype.sum_equiv (Equiv.mulRight (x ^ d)) _ _ fun a => ?_
                  change (ω a⁻¹) ^ e * ψ ((a : F) * (x : F) ^ d) =
                    (ω x) ^ (e * d) * (ψ (((a * x ^ d : Fˣ) : F)) * (ω (a * x ^ d)⁻¹) ^ e)
                  rw [Units.val_mul, Units.val_pow_eq_pow_val, mul_inv_rev, map_mul, mul_pow,
                      ← inv_pow, map_pow, ← pow_mul]
                  have hcan : (ω x) ^ (e * d) * (ω x⁻¹) ^ (d * e) = 1 := by
                    rw [mul_comm d e, ← mul_pow, hω_inv, one_pow]
                  calc (ω a⁻¹) ^ e * ψ ((a : F) * (x : F) ^ d)
                      = ((ω x) ^ (e * d) * (ω x⁻¹) ^ (d * e)) * ((ω a⁻¹) ^ e * ψ ((a : F) * (x : F) ^ d)) := by
                          rw [hcan, one_mul]
                    _ = (ω x) ^ (e * d) * (ψ ((a : F) * (x : F) ^ d) * ((ω x⁻¹) ^ (d * e) * (ω a⁻¹) ^ e)) := by ring
                have hB : ∑ u : Fˣ, (ω u) ^ k * ψ (-((u : F) * (x : F))) = (ω x⁻¹) ^ k * (-Gm (q - 1 - k)) := by
                  simp only [Gm, neg_neg, Finset.mul_sum]
                  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun u => ?_
                  change (ω u) ^ k * ψ (-((u : F) * (x : F))) =
                    (ω x⁻¹) ^ k * (ψ (-(((u * x : Fˣ) : F))) * (ω (u * x)⁻¹) ^ (q - 1 - k))
                  rw [Units.val_mul]
                  have hpow_comp : ∀ y : Fˣ, (ω y⁻¹) ^ (q - 1 - k) = (ω y) ^ k := fun y => by
                    apply mul_right_cancel₀ (b := (ω y⁻¹) ^ k) (by
                      intro h0; have := congrArg v h0; rw [map_pow, hv_ω, one_pow, map_zero] at this
                      exact one_ne_zero this)
                    rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ q - 1), hω_pow_qm1,
                        ← mul_pow, hω_inv, one_pow]
                  rw [hpow_comp (u * x), map_mul, mul_pow]
                  have hcan : (ω x⁻¹) ^ k * (ω x) ^ k = 1 := by
                    rw [← mul_pow, mul_comm, hω_inv, one_pow]
                  calc (ω u) ^ k * ψ (-((u : F) * (x : F)))
                      = ((ω x⁻¹) ^ k * (ω x) ^ k) * ((ω u) ^ k * ψ (-((u : F) * (x : F)))) := by rw [hcan, one_mul]
                    _ = (ω x⁻¹) ^ k * (ψ (-((u : F) * (x : F))) * ((ω u) ^ k * (ω x) ^ k)) := by ring
                rw [hA, hB, hω_ed_k x]
                have hcan : (ω x) ^ k * (ω x⁻¹) ^ k = 1 := by rw [← mul_pow, hω_inv, one_pow]
                calc (ω x) ^ k * -Gp e * ((ω x⁻¹) ^ k * -Gm (q - 1 - k))
                    = ((ω x) ^ k * (ω x⁻¹) ^ k) * (Gp e * Gm (q - 1 - k)) := by ring
                  _ = Gp e * Gm (q - 1 - k) := by rw [hcan, one_mul]
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun u : Fˣ => (u : F))))]
              · rw [Finset.sum_image (fun u _ v _ h => Units.ext h)]
                simp only [hx_nz, Finset.sum_const, Finset.card_univ, Fintype.card_units, hcard, nsmul_eq_mul, mul_assoc]
              · intro x _ hnot
                have hx0' : x = 0 := by
                  by_contra hne; exact hnot (Finset.mem_image.mpr ⟨Units.mk0 x hne, Finset.mem_univ _, rfl⟩)
                subst hx0'; exact hx0
    have hv_D_le : v D ≤ ρ ^ (n * (p - 1) / 2) := by
      refine val_sum_le v _ _ _ fun a _ => ?_
      refine val_sum_le v _ _ _ fun u _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, hv_ω, hv_ω, one_pow, one_pow, one_mul, one_mul,
          hS_val a.1 u.1 a.ne_zero]
    rw [hD_id, map_mul, map_mul, hv_qm1, one_mul, hv_Gm, hv_Gp e he1 he_le2,
        hv_Gp (q - 1 - k) (by omega) (by omega), ← pow_add, hρ_pow_le_iff] at hv_D_le
    have hcomp : digitSum p k + digitSum p (q - 1 - k) = n * (p - 1) :=
      digitSum_add_sub_pow_pred hp.two_le n k (by omega)
    omega

/-! ## Section 3: Unconditional End-to-End Classifications of Planar Monomials -/

/-- Helper: if `digitSum p d = 2` with `1 ≤ d ≤ p^n - 1`, then `d = p^i + p^j` for some `i ≤ j < n`. -/
lemma eq_pow_add_pow_of_digitSum_eq_two {p n d : ℕ} (hp : 3 ≤ p) (hn : 1 ≤ n)
    (hd2 : d ≤ p ^ n - 1) (hdig : digitSum p d = 2) :
    ∃ i j : ℕ, i ≤ j ∧ j < n ∧ d = p ^ i + p ^ j := by
  have hpos_ds : ∀ y : ℕ, 1 ≤ y → 1 ≤ digitSum p y := by
    intro y
    induction y using Nat.strong_induction_on with
    | ind y ihy =>
        intro hy
        rw [digitSum_eq (by omega) (by omega)]
        by_cases hy0 : y % p = 0
        · have hdy : 1 ≤ y / p := Nat.pos_of_ne_zero fun h0 => by
            have hdiv := (Nat.mod_add_div y p).symm
            rw [hy0, h0] at hdiv; omega
          have := ihy (y / p) (Nat.div_lt_self hy (by omega)) hdy
          omega
        · omega
  have haux : ∀ m x : ℕ, x < p ^ m → digitSum p x = 1 → ∃ i < m, x = p ^ i := by
    intro m
    induction m with
    | zero => intro x hx h1; have : x = 0 := by simpa using hx
              subst this; simp at h1
    | succ m ih =>
        intro x hx h1
        have hlt : x / p < p ^ m := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ, mul_comm] using hx
        have hxeq : x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
        have hd : x % p + digitSum p (x / p) = 1 := by
          rw [← digitSum_add_mul (by omega) (Nat.mod_lt x (by omega)), ← hxeq]; exact h1
        by_cases hm0 : x % p = 0
        · obtain ⟨i, hi, hdiv⟩ := ih (x / p) hlt (by omega)
          exact ⟨i + 1, by omega, by rw [hxeq, hm0, zero_add, hdiv, pow_succ']⟩
        · have hm1 : x % p = 1 := by omega
          have hdig0 : digitSum p (x / p) = 0 := by omega
          have hdiv0 : x / p = 0 := by
            by_contra hne
            have := hpos_ds (x / p) (Nat.pos_of_ne_zero hne)
            omega
          exact ⟨0, by omega, by rw [hxeq, hm1, hdiv0]; simp⟩
  have haux2 : ∀ m x : ℕ, x < p ^ m → digitSum p x = 2 →
      ∃ i j : ℕ, i ≤ j ∧ j < m ∧ x = p ^ i + p ^ j := by
    intro m
    induction m with
    | zero => intro x hx h2; have : x = 0 := by simpa using hx
              subst this; simp at h2
    | succ m ih =>
        intro x hx h2
        have hlt : x / p < p ^ m := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ, mul_comm] using hx
        have hxeq : x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
        have hd : x % p + digitSum p (x / p) = 2 := by
          rw [← digitSum_add_mul (by omega) (Nat.mod_lt x (by omega)), ← hxeq]; exact h2
        have hcases : x % p = 0 ∨ x % p = 1 ∨ x % p = 2 := by omega
        rcases hcases with hm0 | hm1 | hm2
        · obtain ⟨i, j, hij, hjm, hdiv⟩ := ih (x / p) hlt (by omega)
          exact ⟨i + 1, j + 1, by omega, by omega, by rw [hxeq, hm0, zero_add, hdiv, mul_add, pow_succ', pow_succ']⟩
        · obtain ⟨j, hjm, hdiv⟩ := haux m (x / p) hlt (by omega)
          exact ⟨0, j + 1, by omega, by omega, by rw [hxeq, hm1, hdiv, pow_zero, pow_succ']⟩
        · have hdiv0 : x / p = 0 := by
            by_contra hne
            have := hpos_ds (x / p) (Nat.pos_of_ne_zero hne)
            omega
          exact ⟨0, 0, le_rfl, by omega, by rw [hxeq, hm2, hdiv0]; simp⟩
  exact haux2 n d (by have : 1 ≤ p ^ n := Nat.one_le_pow n p (by omega); omega) hdig

/-- **Unconditional Classification over `F_p` (`p ≥ 5`):**
`x ↦ x^d` (`1 ≤ d ≤ p - 1`) is planar over `F_p` iff `d = 2`! -/
theorem planar_monomial_p1 {F : Type*} [Field F] [Fintype F]
    {p d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcard : Fintype.card F = p) (hd1 : 1 ≤ d) (hd2 : d ≤ p - 1) :
    IsPlanar (fun x : F => x ^ d) ↔ d = 2 := by
  constructor
  · intro hpl
    have hnotv := planar_monomial_stickelberger_bound hp le_rfl (by simpa using hcard)
      hd1 (by simpa using hd2) hpl
    by_contra hne2
    have hne1 : d ≠ 1 := fun h => by subst h; exact isPlanar_not_linear hpl
    have hnehalf : d ≠ (p + 1) / 2 := fun h => by
      subst h; exact isPlanar_not_half_prime_field hp hp5 hcard hpl
    have h1 : d % (p - 1) ≠ 1 % (p - 1) := by
      by_cases htop : d = p - 1
      · rw [htop, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hne1
    have h2 : d % (p - 1) ≠ 2 % (p - 1) := by
      by_cases htop : d = p - 1
      · rw [htop, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hne2
    have h3 : d % (p - 1) ≠ ((p + 1) / 2) % (p - 1) := by
      by_cases htop : d = p - 1
      · rw [htop, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hnehalf
    exact hnotv (conjecture51_not_two_mod hp le_rfl hd1 (by simpa using hd2) h1 h2 h3)
  · rintro rfl
    have hdo := (isPlanar_do_monomial_iff hp (by omega) le_rfl (by simpa using hcard) (le_refl 0)).mpr
      (by simp)
    simpa [pow_zero] using hdo

/-- Helper: every planar monomial over `F_{p^n}` (`p ≥ 5`, `n ≥ 1`) satisfies `d ≡ 2 [MOD p - 1]`
(by restriction to the prime subfield `F_p` + `planar_monomial_p1`). -/
lemma planar_monomial_mod_pred {F : Type*} [Field F] [Fintype F]
    {p n d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) (hd1 : 1 ≤ d)
    (hpl : IsPlanar (fun x : F => x ^ d)) :
    d ≡ 2 [MOD p - 1] := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP F p := charP_of_card_eq_prime_pow hp hn hcard
  let S := fixedSubfield F p 1
  have hScard : Fintype.card S = p := by
    simpa using card_fixedSubfield (F := F) (p := p) (m := 1) (n := n) le_rfl (one_dvd n) hcard
  have hSpl : IsPlanar (fun x : S => x ^ d) := isPlanar_fixedSubfield hpl
  set d0 := if d % (p - 1) = 0 then p - 1 else d % (p - 1)
  have hd0_1 : 1 ≤ d0 := by simp only [d0]; split_ifs <;> omega
  have hd0_2 : d0 ≤ p - 1 := by simp only [d0]; split_ifs with h; exact le_rfl; exact le_of_lt (Nat.mod_lt d (by omega))
  have hd0_mod : d ≡ d0 [MOD p - 1] := by
    simp only [d0]; split_ifs with h
    · rw [Nat.ModEq, h, Nat.mod_self]
    · exact (Nat.mod_modEq d (p - 1)).symm
  have hSpl0 : IsPlanar (fun x : S => x ^ d0) := by
    have hfun : (fun x : S => x ^ d) = (fun x : S => x ^ d0) := by
      funext x; exact pow_eq_of_modEq hScard hd1 hd0_1 hd0_mod x
    rwa [← hfun]
  have hd0_eq2 : d0 = 2 := (planar_monomial_p1 hp hp5 hScard hd0_1 hd0_2).mp hSpl0
  rwa [← hd0_eq2]

/-- **Unconditional Classification over `F_{p^2}` (`p ≥ 5`):**
`x ↦ x^d` (`1 ≤ d ≤ p^2 - 1`) is planar over `F_{p^2}` iff `d = 2 ∨ d = 2 * p`! -/
theorem planar_monomial_p2 {F : Type*} [Field F] [Fintype F]
    {p d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcard : Fintype.card F = p ^ 2) (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ 2 - 1) :
    IsPlanar (fun x : F => x ^ d) ↔ d = 2 ∨ d = 2 * p := by
  constructor
  · intro hpl
    have hmod2 : d ≡ 2 [MOD p - 1] := planar_monomial_mod_pred hp hp5 (by omega) hcard hd1 hpl
    have hnotv := planar_monomial_stickelberger_bound hp (by omega) hcard hd1 hd2 hpl
    have hdig2 : digitSum p d = 2 := by
      by_contra hne2
      have h1 : d % (p - 1) ≠ 1 % (p - 1) := by rw [Nat.ModEq] at hmod2; rw [hmod2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have h3 : d % (p - 1) ≠ ((p + 1) / 2) % (p - 1) := by rw [Nat.ModEq] at hmod2; rw [hmod2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      exact hnotv (conjecture51_n2 hp hd1 hd2 h1 h3 hne2)
    obtain ⟨i, j, hij, hj2, rfl⟩ := eq_pow_add_pow_of_digitSum_eq_two (by omega) (by omega) hd2 hdig2
    have hodd := (isPlanar_do_monomial_iff hp (by omega) (by omega) hcard hij).mp hpl
    have hc : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 1) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; ring
    · right; ring
    · exfalso; exact absurd hodd (by decide)
  · rintro (rfl | rfl)
    · simpa [pow_zero] using (isPlanar_do_monomial_iff hp (by omega) (by omega) hcard (le_refl 0)).mpr (by simp)
    · simpa [pow_one, two_mul] using (isPlanar_do_monomial_iff hp (by omega) (by omega) hcard (le_refl 1)).mpr (by simp)

/-- **Unconditional Classification over `F_{p^3}` (`p > 5` — Self-Contained Reproof of Bergman–Coulter–Villa 2022):**
`x ↦ x^d` (`1 ≤ d ≤ p^3 - 1`) is planar over `F_{p^3}` iff `∃ i ≤ j < 3, d = p^i + p^j`! -/
theorem planar_monomial_p3 {F : Type*} [Field F] [Fintype F]
    {p d : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hcard : Fintype.card F = p ^ 3) (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ 3 - 1) :
    IsPlanar (fun x : F => x ^ d) ↔ ∃ i j : ℕ, i ≤ j ∧ j < 3 ∧ d = p ^ i + p ^ j := by
  constructor
  · intro hpl
    have hmod2 : d ≡ 2 [MOD p - 1] := planar_monomial_mod_pred hp (by omega) (by omega) hcard hd1 hpl
    have hnotv := planar_monomial_stickelberger_bound hp (by omega) hcard hd1 hd2 hpl
    have hdig2 : digitSum p d = 2 := by
      by_contra hne2
      have h1 : d % (p - 1) ≠ 1 % (p - 1) := by rw [Nat.ModEq] at hmod2; rw [hmod2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have h3 : d % (p - 1) ≠ ((p + 1) / 2) % (p - 1) := by rw [Nat.ModEq] at hmod2; rw [hmod2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      exact hnotv (conjecture51_n3 hp hp7 hd1 hd2 h1 h3 hne2)
    exact eq_pow_add_pow_of_digitSum_eq_two (by omega) (by omega) hd2 hdig2
  · rintro ⟨i, j, hij, hj3, rfl⟩
    apply (isPlanar_do_monomial_iff hp (by omega) (by omega) hcard hij).mpr
    have hcases : j - i = 0 ∨ j - i = 1 ∨ j - i = 2 := by omega
    rcases hcases with h | h | h <;> rw [h] <;> decide

/-- **Unconditional Classification over `F_{p^{2^k}}` (`p > 5` — Self-Contained Beierle–Beyne Theorem 1.4):**
For ALL `k ≥ 0` and ALL primes `p ≥ 7`, `x ↦ x^d` (`1 ≤ d ≤ p^(2^k) - 1`) is planar over
`F_{p^{2^k}}` iff `∃ i < 2^k, d = 2 * p^i`! -/
theorem planar_monomial_pow2 :
    ∀ k : ℕ, ∀ {F : Type*} [Field F] [Fintype F] {p d : ℕ},
      p.Prime → 7 ≤ p → Fintype.card F = p ^ (2 ^ k) →
      1 ≤ d → d ≤ p ^ (2 ^ k) - 1 →
      (IsPlanar (fun x : F => x ^ d) ↔ ∃ i < 2 ^ k, d = 2 * p ^ i) := by
  intro k
  induction k with
  | zero =>
      intro F _ _ p d hp hp7 hcard hd1 hd2
      rw [pow_zero, pow_one] at hcard hd2
      rw [pow_zero]
      rw [planar_monomial_p1 hp (by omega) hcard hd1 hd2]
      exact ⟨fun h => ⟨0, by omega, by simp [h]⟩, fun ⟨i, hi, h⟩ => by
        have hi0 : i = 0 := by omega
        subst hi0; simpa using h⟩
  | succ k ih =>
      intro F _ _ p d hp hp7 hcard hd1 hd2
      by_cases hk0 : k = 0
      · subst hk0
        rw [show (2 : ℕ) ^ 1 = 2 by norm_num] at hcard hd2 ⊢
        rw [planar_monomial_p2 hp (by omega) hcard hd1 hd2]
        constructor
        · rintro (rfl | rfl); exact ⟨0, by omega, by simp⟩; exact ⟨1, by omega, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl; left; simp; right; simp
      · set m := 2 ^ k
        have hm2 : 2 ≤ m := by
          have hk1 : 1 ≤ k := by omega
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
        have h2m : 2 ^ (k + 1) = 2 * m := by simp only [m, pow_succ']
        constructor
        · intro hpl
          classical
          haveI : Fact p.Prime := ⟨hp⟩
          have h2k1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
          haveI : CharP F p := charP_of_card_eq_prime_pow hp h2k1 hcard
          let S := fixedSubfield F p m
          have hScard : Fintype.card S = p ^ m :=
            card_fixedSubfield (F := F) (p := p) (m := m) (n := 2 ^ (k + 1)) (by omega)
              ⟨2, by rw [h2m, mul_comm]⟩ hcard
          have hSpl : IsPlanar (fun x : S => x ^ d) := isPlanar_fixedSubfield hpl
          set d0 := if d % (p ^ m - 1) = 0 then p ^ m - 1 else d % (p ^ m - 1)
          have hpm : 2 ≤ p ^ m := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ m))
          have hd0_1 : 1 ≤ d0 := by simp only [d0]; split_ifs <;> omega
          have hd0_2 : d0 ≤ p ^ m - 1 := by
            simp only [d0]; split_ifs with h; exact le_rfl; exact le_of_lt (Nat.mod_lt d (by omega))
          have hd0_mod : d ≡ d0 [MOD p ^ m - 1] := by
            simp only [d0]; split_ifs with h
            · rw [Nat.ModEq, h, Nat.mod_self]
            · exact (Nat.mod_modEq d (p ^ m - 1)).symm
          have hSpl0 : IsPlanar (fun x : S => x ^ d0) := by
            have hfun : (fun x : S => x ^ d) = (fun x : S => x ^ d0) := funext fun x =>
              pow_eq_of_modEq hScard hd1 hd0_1 hd0_mod x
            rwa [← hfun]
          obtain ⟨j, _, hj_eq⟩ := (ih hp hp7 hScard hd0_1 hd0_2).mp hSpl0
          have hmod_j : d ≡ 2 * p ^ j [MOD p ^ m - 1] := by rwa [hj_eq] at hd0_mod
          have hnotv := planar_monomial_stickelberger_bound hp h2k1 hcard hd1 hd2 hpl
          rw [h2m] at hcard hd2 hnotv ⊢
          rcases beierle_beyne_caseA_even hp hp7 hm2 hd1 hd2 hmod_j with hgood | ⟨i, hi, rfl⟩ | hviol
          · exact hgood
          · exfalso
            have hodd := (isPlanar_do_monomial_iff hp (by omega) (by omega) hcard (by omega : i ≤ i + m)).mp hpl
            have hgcd : Nat.gcd (i + m - i) (2 * m) = m := by
              rw [show i + m - i = m by omega]; exact Nat.gcd_eq_left (dvd_mul_left m 2)
            rw [hgcd, Nat.mul_div_cancel _ (by omega)] at hodd
            rcases hodd with ⟨t, ht⟩; omega
          · exact absurd hviol hnotv
        · rintro ⟨i, hi, rfl⟩
          have h2k1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by omega)
          have hdo := (isPlanar_do_monomial_iff hp (by omega) h2k1 hcard (le_refl i)).mpr (by simp)
          simpa [two_mul] using hdo

/-- **Theorem 3A (BRAND-NEW Complete Classification of Planar Monomials over `F_{p^6}`, ALL Primes `p > 5`):**
For EVERY prime `p ≥ 7` and EVERY `1 ≤ d ≤ p^6 - 1`, `x ↦ x^d` is planar over `F_{p^6}`
if and only if `∃ i ≤ j < 6, d = p^i + p^j ∧ Odd (6 / gcd(j - i, 6))`
(equivalently `d = 2 * p^i` for `i < 6`, or `d = p^i + p^(i + 2)` / `p^i + p^(i + 4)`). -/
theorem planar_monomial_p6 {F : Type*} [Field F] [Fintype F]
    {p d : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hcard : Fintype.card F = p ^ 6) (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ 6 - 1) :
    IsPlanar (fun x : F => x ^ d) ↔
      ∃ i j : ℕ, i ≤ j ∧ j < 6 ∧ d = p ^ i + p ^ j ∧ Odd (6 / Nat.gcd (j - i) 6) := by
  constructor
  · intro hpl
    classical
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : CharP F p := charP_of_card_eq_prime_pow hp (by omega) hcard
    -- Restrict to F_{p^3} and F_{p^2}!
    have hsub3 : (∃ j, d ≡ 2 * p ^ j [MOD p ^ 3 - 1]) ∨
        (∃ j, d ≡ p ^ j * (1 + p) [MOD p ^ 3 - 1]) := by
      let S3 := fixedSubfield F p 3
      have hS3card : Fintype.card S3 = p ^ 3 :=
        card_fixedSubfield (F := F) (p := p) (m := 3) (n := 6) (by omega) ⟨2, rfl⟩ hcard
      set d3 := if d % (p ^ 3 - 1) = 0 then p ^ 3 - 1 else d % (p ^ 3 - 1)
      have hp3 : 2 ≤ p ^ 3 := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ 3))
      have hd3_1 : 1 ≤ d3 := by simp only [d3]; split_ifs <;> omega
      have hd3_2 : d3 ≤ p ^ 3 - 1 := by simp only [d3]; split_ifs; exact le_rfl; exact le_of_lt (Nat.mod_lt d (by omega))
      have hd3_mod : d ≡ d3 [MOD p ^ 3 - 1] := by
        simp only [d3]; split_ifs with h
        · rw [Nat.ModEq, h, Nat.mod_self]
        · exact (Nat.mod_modEq d (p ^ 3 - 1)).symm
      have hS3pl : IsPlanar (fun x : S3 => x ^ d3) := by
        have hfun : (fun x : S3 => x ^ d) = (fun x : S3 => x ^ d3) := funext fun x =>
          pow_eq_of_modEq hS3card hd1 hd3_1 hd3_mod x
        rw [← hfun]; exact isPlanar_fixedSubfield hpl
      obtain ⟨i, j, hij, hj3, hd3_eq⟩ := (planar_monomial_p3 hp hp7 hS3card hd3_1 hd3_2).mp hS3pl
      rw [hd3_eq] at hd3_mod
      have hc : (i = j) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) := by omega
      rcases hc with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨i, by simpa [two_mul] using hd3_mod⟩
      · right; exact ⟨0, by simpa using hd3_mod⟩
      · right; exact ⟨1, by simpa [mul_add, sq] using hd3_mod⟩
      · right; refine ⟨2, hd3_mod.trans ?_⟩
        -- p^0 + p^2 ≡ p^2 * (1 + p) = p^2 + p^3 [MOD p^3 - 1]!
        have h1 : p ^ 3 ≡ 1 [MOD p ^ 3 - 1] := by
          conv_lhs => rw [show p ^ 3 = 1 + (p ^ 3 - 1) by omega]
          simpa using (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_left 1
        have h2 : p ^ 2 * (1 + p) = p ^ 2 + p ^ 3 := by ring
        rw [h2, pow_zero, add_comm 1 (p ^ 2)]
        exact h1.symm.add_left (p ^ 2)
    have hsub2 : ∃ u, d ≡ 2 * p ^ u [MOD p ^ 2 - 1] := by
      let S2 := fixedSubfield F p 2
      have hS2card : Fintype.card S2 = p ^ 2 :=
        card_fixedSubfield (F := F) (p := p) (m := 2) (n := 6) (by omega) ⟨3, rfl⟩ hcard
      set d2 := if d % (p ^ 2 - 1) = 0 then p ^ 2 - 1 else d % (p ^ 2 - 1)
      have hp2 : 2 ≤ p ^ 2 := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ 2))
      have hd2_1 : 1 ≤ d2 := by simp only [d2]; split_ifs <;> omega
      have hd2_2 : d2 ≤ p ^ 2 - 1 := by simp only [d2]; split_ifs; exact le_rfl; exact le_of_lt (Nat.mod_lt d (by omega))
      have hd2_mod : d ≡ d2 [MOD p ^ 2 - 1] := by
        simp only [d2]; split_ifs with h
        · rw [Nat.ModEq, h, Nat.mod_self]
        · exact (Nat.mod_modEq d (p ^ 2 - 1)).symm
      have hS2pl : IsPlanar (fun x : S2 => x ^ d2) := by
        have hfun : (fun x : S2 => x ^ d) = (fun x : S2 => x ^ d2) := funext fun x =>
          pow_eq_of_modEq hS2card hd1 hd2_1 hd2_mod x
        rw [← hfun]; exact isPlanar_fixedSubfield hpl
      rcases (planar_monomial_p2 hp (by omega) hS2card hd2_1 hd2_2).mp hS2pl with h | h
      · exact ⟨0, by simpa [h] using hd2_mod⟩
      · exact ⟨1, by simpa [h] using hd2_mod⟩
    have hnotv := planar_monomial_stickelberger_bound hp (by omega) hcard hd1 hd2 hpl
    rcases classification_n6_n12_arithmetic (r := 1) hp hp7 (Or.inl rfl) hd1 hd2
      (by simpa using hsub3) (by simpa using hsub2) with
      ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, hmod⟩ | hviol
    · exact ⟨i, i, le_rfl, hi, by ring, by simp⟩
    · exfalso
      have hodd := (isPlanar_do_monomial_iff hp (by omega) (by omega) hcard (by omega : i ≤ i + 3)).mp hpl
      have hgcd : Nat.gcd (i + 3 - i) 6 = 3 := by rw [show i + 3 - i = 3 by omega]; decide
      rw [hgcd] at hodd; rcases hodd with ⟨t, ht⟩; omega
    · -- d ≡ p^i + p^(i + 2) [MOD p^6 - 1] with i < 6! Reduce (i + 2) mod 6!
      set j := (i + 2) % 6
      have hj6 : j < 6 := Nat.mod_lt _ (by omega)
      have hpow_j : p ^ (i + 2) ≡ p ^ j [MOD p ^ 6 - 1] := by
        by_cases hlt : i + 2 < 6
        · rw [show j = i + 2 from Nat.mod_eq_of_lt hlt]
        · have hj_eq : j = i + 2 - 6 := by omega
          have h1 : p ^ 6 ≡ 1 [MOD p ^ 6 - 1] := by
            have hp6 : 1 ≤ p ^ 6 := Nat.one_le_pow 6 p hp.pos
            conv_lhs => rw [show p ^ 6 = 1 + (p ^ 6 - 1) by omega]
            simpa using (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_left 1
          rw [show i + 2 = j + 6 by omega, pow_add]; simpa using h1.mul_left (p ^ j)
      have hmod' : d ≡ p ^ i + p ^ j [MOD p ^ 6 - 1] := hmod.trans (hpow_j.add_left _)
      have hle_sum : p ^ i + p ^ j ≤ p ^ 6 - 1 := by
        have h1 : p ^ i ≤ p ^ 5 := Nat.pow_le_pow_right hp.pos (by omega)
        have h2 : p ^ j ≤ p ^ 5 := Nat.pow_le_pow_right hp.pos (by omega)
        have h3 : p ^ 6 = p * p ^ 5 := by rw [pow_succ']
        have h4 : 7 * p ^ 5 ≤ p ^ 6 := by rw [h3]; exact Nat.mul_le_mul_right _ hp7
        have h5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
        omega
      have hd_eq : d = p ^ i + p ^ j := by
        have h1 := starOp_one_left hp.two_le (by omega) hd1 hd2
        have hpos_sum : 1 ≤ p ^ i + p ^ j := Nat.succ_le_of_lt (add_pos (pow_pos hp.pos i) (pow_pos hp.pos j))
        have h2 := starOp_eq_of_modEq hp.two_le (by omega) le_rfl hd1 hpos_sum hle_sum (by simpa using hmod')
        omega
      by_cases hij : i ≤ j
      · refine ⟨i, j, hij, hj6, hd_eq, ?_⟩
        have hdiff : j - i = 2 := by omega
        rw [hdiff]; decide
      · refine ⟨j, i, by omega, hi, by rw [hd_eq, add_comm], ?_⟩
        have hdiff : i - j = 4 := by omega
        rw [hdiff]; decide
    · exact absurd hviol hnotv
  · rintro ⟨i, j, hij, _, rfl, hodd⟩
    exact (isPlanar_do_monomial_iff hp (by omega) (by omega) hcard hij).mpr hodd

/-- **Theorem 3B (BRAND-NEW Complete Classification of Planar Monomials over `F_{p^{12}}`, ALL Primes `p > 5`):**
For EVERY prime `p ≥ 7` and EVERY `1 ≤ d ≤ p^12 - 1`, `x ↦ x^d` is planar over `F_{p^{12}}`
if and only if `∃ i ≤ j < 12, d = p^i + p^j ∧ Odd (12 / gcd(j - i, 12))`
(equivalently `d = 2 * p^i` for `i < 12`, or `d = p^i + p^(i + 4)` / `p^i + p^(i + 8)`). -/
theorem planar_monomial_p12 {F : Type*} [Field F] [Fintype F]
    {p d : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hcard : Fintype.card F = p ^ 12) (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ 12 - 1) :
    IsPlanar (fun x : F => x ^ d) ↔
      ∃ i j : ℕ, i ≤ j ∧ j < 12 ∧ d = p ^ i + p ^ j ∧ Odd (12 / Nat.gcd (j - i) 12) := by
  constructor
  · intro hpl
    classical
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : CharP F p := charP_of_card_eq_prime_pow hp (by omega) hcard
    -- Restrict to F_{p^6} and F_{p^4}!
    have hsub6 : (∃ j, d ≡ 2 * p ^ j [MOD p ^ 6 - 1]) ∨
        (∃ j, d ≡ p ^ j * (1 + p ^ 2) [MOD p ^ 6 - 1]) := by
      let S6 := fixedSubfield F p 6
      have hS6card : Fintype.card S6 = p ^ 6 :=
        card_fixedSubfield (F := F) (p := p) (m := 6) (n := 12) (by omega) ⟨2, rfl⟩ hcard
      set d6 := if d % (p ^ 6 - 1) = 0 then p ^ 6 - 1 else d % (p ^ 6 - 1)
      have hp6 : 2 ≤ p ^ 6 := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ 6))
      have hd6_1 : 1 ≤ d6 := by simp only [d6]; split_ifs <;> omega
      have hd6_2 : d6 ≤ p ^ 6 - 1 := by simp only [d6]; split_ifs; exact le_rfl; exact le_of_lt (Nat.mod_lt d (by omega))
      have hd6_mod : d ≡ d6 [MOD p ^ 6 - 1] := by
        simp only [d6]; split_ifs with h
        · rw [Nat.ModEq, h, Nat.mod_self]
        · exact (Nat.mod_modEq d (p ^ 6 - 1)).symm
      have hS6pl : IsPlanar (fun x : S6 => x ^ d6) := by
        have hfun : (fun x : S6 => x ^ d) = (fun x : S6 => x ^ d6) := funext fun x =>
          pow_eq_of_modEq hS6card hd1 hd6_1 hd6_mod x
        rw [← hfun]; exact isPlanar_fixedSubfield hpl
      obtain ⟨i, j, hij, hj6, hd6_eq, hodd6⟩ := (planar_monomial_p6 hp hp7 hS6card hd6_1 hd6_2).mp hS6pl
      rw [hd6_eq] at hd6_mod
      have hdiff : j - i = 0 ∨ j - i = 2 ∨ j - i = 4 := by
        have hlt : j - i < 6 := by omega
        interval_cases h : (j - i)
        · exact Or.inl rfl
        · exfalso; exact absurd hodd6 (by decide)
        · exact Or.inr (Or.inl rfl)
        · exfalso; exact absurd hodd6 (by decide)
        · exact Or.inr (Or.inr rfl)
        · exfalso; exact absurd hodd6 (by decide)
      rcases hdiff with h0 | h2 | h4
      · left; exact ⟨i, by rw [show j = i by omega, ← two_mul] at hd6_mod; exact hd6_mod⟩
      · right; refine ⟨i, hd6_mod.trans ?_⟩
        rw [show j = i + 2 by omega, pow_add, ← mul_one_add]
      · right; refine ⟨j, hd6_mod.trans ?_⟩
        have h1 : p ^ 6 ≡ 1 [MOD p ^ 6 - 1] := by
          conv_lhs => rw [show p ^ 6 = 1 + (p ^ 6 - 1) by omega]
          simpa using (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_left 1
        have hmul : p ^ j * (1 + p ^ 2) = p ^ j + p ^ i * p ^ 6 := by
          rw [mul_add, mul_one, ← pow_add, ← pow_add]; congr 2; omega
        rw [hmul, add_comm (p ^ i) (p ^ j)]
        have h1' : p ^ i ≡ p ^ i * p ^ 6 [MOD p ^ 6 - 1] := by simpa using h1.symm.mul_left (p ^ i)
        exact h1'.add_left (p ^ j)
    have hsub4 : ∃ u, d ≡ 2 * p ^ u [MOD p ^ 4 - 1] := by
      let S4 := fixedSubfield F p 4
      have hS4card : Fintype.card S4 = p ^ 4 :=
        card_fixedSubfield (F := F) (p := p) (m := 4) (n := 12) (by omega) ⟨3, rfl⟩ hcard
      set d4 := if d % (p ^ 4 - 1) = 0 then p ^ 4 - 1 else d % (p ^ 4 - 1)
      have hp4 : 2 ≤ p ^ 4 := le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ 4))
      have hd4_1 : 1 ≤ d4 := by simp only [d4]; split_ifs <;> omega
      have hd4_2 : d4 ≤ p ^ 4 - 1 := by simp only [d4]; split_ifs; exact le_rfl; exact le_of_lt (Nat.mod_lt d (by omega))
      have hd4_mod : d ≡ d4 [MOD p ^ 4 - 1] := by
        simp only [d4]; split_ifs with h
        · rw [Nat.ModEq, h, Nat.mod_self]
        · exact (Nat.mod_modEq d (p ^ 4 - 1)).symm
      have hS4pl : IsPlanar (fun x : S4 => x ^ d4) := by
        have hfun : (fun x : S4 => x ^ d) = (fun x : S4 => x ^ d4) := funext fun x =>
          pow_eq_of_modEq hS4card hd1 hd4_1 hd4_mod x
        rw [← hfun]; exact isPlanar_fixedSubfield hpl
      obtain ⟨u, _, hu_eq⟩ := (planar_monomial_pow2 2 hp hp7 (by simpa using hS4card) hd4_1 (by simpa using hd4_2)).mp hS4pl
      exact ⟨u, by rwa [hu_eq] at hd4_mod⟩
    have hnotv := planar_monomial_stickelberger_bound hp (by omega) hcard hd1 hd2 hpl
    rcases classification_n6_n12_arithmetic (r := 2) hp hp7 (Or.inr rfl) hd1 hd2 hsub6 hsub4 with
      ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, hmod⟩ | hviol
    · exact ⟨i, i, le_rfl, hi, by ring, by simp⟩
    · exfalso
      have hodd := (isPlanar_do_monomial_iff hp (by omega) (by omega) hcard (by omega : i ≤ i + 6)).mp hpl
      have hgcd : Nat.gcd (i + 6 - i) 12 = 6 := by rw [show i + 6 - i = 6 by omega]; decide
      rw [hgcd] at hodd; rcases hodd with ⟨t, ht⟩; omega
    · set j := (i + 4) % 12
      have hj12 : j < 12 := Nat.mod_lt _ (by omega)
      have hpow_j : p ^ (i + 4) ≡ p ^ j [MOD p ^ 12 - 1] := by
        by_cases hlt : i + 4 < 12
        · rw [show j = i + 4 from Nat.mod_eq_of_lt hlt]
        · have h1 : p ^ 12 ≡ 1 [MOD p ^ 12 - 1] := by
            have hp12 : 1 ≤ p ^ 12 := Nat.one_le_pow 12 p hp.pos
            conv_lhs => rw [show p ^ 12 = 1 + (p ^ 12 - 1) by omega]
            simpa using (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_left 1
          rw [show i + 4 = j + 12 by omega, pow_add]; simpa using h1.mul_left (p ^ j)
      have hmod' : d ≡ p ^ i + p ^ j [MOD p ^ 12 - 1] := hmod.trans (hpow_j.add_left _)
      have hle_sum : p ^ i + p ^ j ≤ p ^ 12 - 1 := by
        have h1 : p ^ i ≤ p ^ 11 := Nat.pow_le_pow_right hp.pos (by omega)
        have h2 : p ^ j ≤ p ^ 11 := Nat.pow_le_pow_right hp.pos (by omega)
        have h3 : p ^ 12 = p * p ^ 11 := by rw [pow_succ']
        have h4 : 7 * p ^ 11 ≤ p ^ 12 := by rw [h3]; exact Nat.mul_le_mul_right _ hp7
        have h5 : 1 ≤ p ^ 11 := Nat.one_le_pow 11 p hp.pos
        omega
      have hd_eq : d = p ^ i + p ^ j := by
        have h1 := starOp_one_left hp.two_le (by omega) hd1 hd2
        have hpos_sum : 1 ≤ p ^ i + p ^ j := Nat.succ_le_of_lt (add_pos (pow_pos hp.pos i) (pow_pos hp.pos j))
        have h2 := starOp_eq_of_modEq hp.two_le (by omega) le_rfl hd1 hpos_sum hle_sum (by simpa using hmod')
        omega
      by_cases hij : i ≤ j
      · refine ⟨i, j, hij, hj12, hd_eq, ?_⟩
        have hdiff : j - i = 4 := by omega
        rw [hdiff]; decide
      · refine ⟨j, i, by omega, hi, by rw [hd_eq, add_comm], ?_⟩
        have hdiff : i - j = 8 := by omega
        rw [hdiff]; decide
    · exact absurd hviol hnotv
  · rintro ⟨i, j, hij, _, rfl, hodd⟩
    exact (isPlanar_do_monomial_iff hp (by omega) (by omega) hcard hij).mpr hodd

end DembowskiOstromPlanar
