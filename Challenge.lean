module

public import Mathlib

/-!
# Beierle–Beyne's Digit-Sum Conjecture (`n = 2, 3`) and Classification of Planar Monomials over `F_{p^6}` and `F_{p^{12}}` (`p > 5`)

Self-contained Lean 4 + Mathlib specification of the main results of:

> Abdul Rahim Iqbal, *Beierle–Beyne's Digit-Sum Conjecture and Classification of Planar Monomials
> over $\mathbb{F}_{p^6}$ and $\mathbb{F}_{p^{12}}$*, Zenodo preprint,
> DOI `10.5281/zenodo.25582194` ([zenodo.org/records/25582194](https://zenodo.org/records/25582194)).

## Summary of Compared Theorems

- **Theorem 1 — Full Reduction of Beierle–Beyne Conjecture 5.1, Remark 5.2, and Complete `n = 2`:**
  1. `DembowskiOstromPlanar.beierle_beyne_remark52_unique_obstruction`: for odd `m ≥ 5` and
     `3 ≤ r ≤ (m - 1) / 2`, `((m - 1) / r) * (r - 2) > (m - 1) % r` except at the unique
     composite `(m, r) = (9, 3)`.
  2. `DembowskiOstromPlanar.conjecture51_not_two_mod`: for every prime `p`, every `n ≥ 1`, and
     every `1 ≤ d ≤ p^n - 1` with `d ≢ 1, 2, ⌊(p + 1) / 2⌋ (mod p - 1)`, `d` violates
     Stickelberger's bound (`ViolatesStickelberger p n d`).
  3. `DembowskiOstromPlanar.conjecture51_n2`: for every prime `p`, Conjecture 5.1 holds
     unconditionally for `n = 2`.
- **Theorem 2 — Resolution of Open Beierle–Beyne Conjecture 5.1 for `n = 3` (`p > 5`):**
  4. `DembowskiOstromPlanar.conjecture51_n3`: for every prime `p ≥ 7`, Conjecture 5.1 holds
     for `n = 3`.
- **Theorem 4 — Even Case A, Base-`P` CRT Reduction, and Families 1–3 for All `n = 3 · 2^k`:**
  5. `DembowskiOstromPlanar.beierle_beyne_caseA_even`: Beierle–Beyne Case A
     (`d ≡ 2 * p^j [MOD p^m - 1]`) for every prime `p ≥ 7` and every `m ≥ 2`.
  6. `DembowskiOstromPlanar.crt_reduction_3_mul_pow2`: for every `P ≥ 5`, every
     `1 ≤ d ≤ P^6 - 1` with `d ≡ 1 + P [MOD P^3 - 1]` and
     `(d ≡ 2 ∨ d ≡ 2 * P [MOD P^2 - 1])` satisfies `BasePCase P d` up to `P^3`-shift.
  7. `DembowskiOstromPlanar.family1_violates`, `family2_violates`, `family3_violates`:
     complete Stickelberger violations for Families 1–3 for all `r ≥ 1` and `p ≥ 5`
     (`p` prime for Families 2–3).
- **Theorem 3 — Complete Family 4 Closure for `n = 6` and `n = 12`:**
  8. `DembowskiOstromPlanar.family4_n6_violates` (`p ≥ 5`) and `family4_n12_violates`
     (`p ≥ 5` prime). The remaining multi-block boundary regimes of Family 4 at `k ≥ 3`
     (`n = 24, 48, ...`) are open and outside the scope of this submission.
- **Global Cyclotomic Stickelberger Bound & Unconditional Planar Monomial Classifications:**
  9. `DembowskiOstromPlanar.isPlanar_do_monomial_iff`: exact characterization of planar
     Dembowski–Ostrom monomials `x ↦ x^(p^i + p^j)` over any finite field `F` of size `p^n`
     (`p ≥ 3` prime).
  10. `DembowskiOstromPlanar.planar_monomial_stickelberger_bound`: every planar monomial
      `x ↦ x^d` (`1 ≤ d ≤ p^n - 1`) over any finite field of size `p^n` satisfies
      `¬ ViolatesStickelberger p n d`.
  11. Unconditional end-to-end iff classifications directly from `IsPlanar (fun x : F => x ^ d)`:
      `planar_monomial_p1` (`F_p`, `p ≥ 5`), `planar_monomial_p2` (`F_{p^2}`, `p ≥ 5`),
      `planar_monomial_p3` (`F_{p^3}`, `p > 5`), `planar_monomial_pow2` (`F_{p^{2^k}}`, `p > 5`),
      `planar_monomial_p6` (`F_{p^6}`, `p > 5`), and `planar_monomial_p12` (`F_{p^{12}}`, `p > 5`).
      Characteristic `p = 5` (for `n ≥ 3`) and `p = 3` (where Coulter–Matthews non-DO planar
      monomials exist) are outside the scope of these classifications.
-/

@[expose] public section

namespace DembowskiOstromPlanar

/-- Sum of the base-`p` digits of `x : ℕ` (for `p ≥ 2`; returns `0` for `p < 2`). -/
def digitSum (p : ℕ) (x : ℕ) : ℕ :=
  if hp : 2 ≤ p then
    if hx : x = 0 then 0
    else x % p + digitSum p (x / p)
  else 0
termination_by x
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hx) hp

/-- Beierle–Beyne's commutative monoid product `e ⋆ d` on `{0, …, p^n - 1}`. -/
def starOp (p n e d : ℕ) : ℕ :=
  if e = 0 ∨ d = 0 then 0
  else
    let qm1 := p ^ n - 1
    let r := (e * d) % qm1
    if r = 0 then qm1 else r

/-- `d` violates Beierle–Beyne's Stickelberger degree bound over `F_{p^n}` if there exists
`1 ≤ e ≤ p^n - 1` with `s_p(e ⋆ d) - s_p(e) > n (p - 1) / 2`. -/
def ViolatesStickelberger (p n d : ℕ) : Prop :=
  ∃ e : ℕ, 1 ≤ e ∧ e ≤ p ^ n - 1 ∧
    2 * digitSum p (starOp p n e d) > 2 * digitSum p e + n * (p - 1)

/-- A function `f : F → F` on a field is *planar* if for every `a ≠ 0`, the derivative
`x ↦ f (x + a) - f x` is bijective on `F`. -/
def IsPlanar {F : Type*} [Field F] (f : F → F) : Prop :=
  ∀ a : F, a ≠ 0 → Function.Bijective (fun x : F => f (x + a) - f x)

/-- Pack 6 base-`P` blocks `(b0, b1, b2, b3, b4, b5)` into a natural number. -/
def pack6 (P b0 b1 b2 b3 b4 b5 : ℕ) : ℕ :=
  b0 + b1 * P + b2 * P ^ 2 + b3 * P ^ 3 + b4 * P ^ 4 + b5 * P ^ 5

/-- Exact 4-family structural classification of CRT solutions for `n = 6r`, `P = p^r`. -/
inductive BasePCase (P : ℕ) : ℕ → Prop
  | planarDO_14 : BasePCase P (1 + P ^ 4)
  | planarDO_13 : BasePCase P (P + P ^ 3)
  | family1 : BasePCase P (pack6 P 0 0 (P - 1) 0 1 1)
  | family2 (t : ℕ) (ht2 : 2 ≤ t) (htP : t ≤ P - 1) :
      BasePCase P (pack6 P 0 t t 0 (P + 1 - t) (P - 1 - t))
  | family3 (t : ℕ) (ht1 : 1 ≤ t) (htP : t ≤ P - 2) :
      BasePCase P (pack6 P t 0 (P - 1 - t) (P - t) 0 (t + 1))
  | family4 (d0 d1 d2 : ℕ) (hd0_1 : 1 ≤ d0) (hd0_P : d0 < P)
      (hd1_1 : 1 ≤ d1) (hd1_P : d1 < P) (hd2_P : d2 < P)
      (heps : d2 + d0 = d1 ∨ d2 + d0 + 2 = d1) :
      BasePCase P (pack6 P d0 d1 d2 (P - d0) (P - d1) (P - 1 - d2))

/-- Algebraic explanation of Beierle–Beyne Remark 5.2: for odd `m ≥ 5` and
`3 ≤ r ≤ (m - 1) / 2`, letting `a = (m - 1) / r` and `b = (m - 1) % r`,
`a * (r - 2) > b` holds unless `m = 9` and `r = 3` (where `a = 2, b = 2`). -/
theorem beierle_beyne_remark52_unique_obstruction {m r : ℕ}
    (hodd : Odd m) (hm5 : 5 ≤ m) (hr3 : 3 ≤ r) (hr_le : 2 * r ≤ m - 1) :
    ((m - 1) / r) * (r - 2) > (m - 1) % r ∨ (m = 9 ∧ r = 3) := by
  sorry

/-- **Theorem 1 (Full Reduction of Beierle–Beyne Conjecture 5.1):**
For every prime `p`, every `n ≥ 1`, and every `1 ≤ d ≤ p^n - 1` with
`d ≢ 1, 2, ⌊(p + 1) / 2⌋ (mod p - 1)`, `d` violates Stickelberger's degree bound. -/
theorem conjecture51_not_two_mod {p n d : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ n - 1)
    (hnot1 : d % (p - 1) ≠ 1 % (p - 1))
    (hnot2 : d % (p - 1) ≠ 2 % (p - 1))
    (hnothalf : d % (p - 1) ≠ ((p + 1) / 2) % (p - 1)) :
    ViolatesStickelberger p n d := by
  sorry

/-- **Theorem 1 (Complete `n = 2` Case of Beierle–Beyne Conjecture 5.1):**
For every prime `p` and every `1 ≤ d ≤ p^2 - 1` with
`d ≢ 1, ⌊(p + 1) / 2⌋ (mod p - 1)` and `s_p(d) ≠ 2`, `d` violates Stickelberger's bound. -/
theorem conjecture51_n2 {p d : ℕ} (hp : p.Prime)
    (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ 2 - 1)
    (hnot1 : d % (p - 1) ≠ 1 % (p - 1))
    (hnothalf : d % (p - 1) ≠ ((p + 1) / 2) % (p - 1))
    (hs_ne2 : digitSum p d ≠ 2) :
    ViolatesStickelberger p 2 d := by
  sorry

/-- **Theorem 2 (Open Conjecture 5.1 Settled for `n = 3`, All Primes `p > 5`):**
For every prime `p ≥ 7` and every `1 ≤ d ≤ p^3 - 1` with
`d ≢ 1, (p + 1) / 2 (mod p - 1)` and `s_p(d) ≠ 2`, `d` violates Stickelberger's bound. -/
theorem conjecture51_n3 {p d : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ 3 - 1)
    (hnot1 : d % (p - 1) ≠ 1 % (p - 1))
    (hnothalf : d % (p - 1) ≠ ((p + 1) / 2) % (p - 1))
    (hs_ne2 : digitSum p d ≠ 2) :
    ViolatesStickelberger p 3 d := by
  sorry

/-- **Beierle–Beyne Case A for All Even Dimensions `n = 2m` (`m ≥ 2`, `p > 5`):**
For every prime `p ≥ 7`, every `m ≥ 2`, and every `1 ≤ d ≤ p^(2m) - 1` with
`d ≡ 2 * p^j [MOD p^m - 1]`, either `d = 2 * p^i` (`i < 2m`), or `d = p^i + p^(i + m)`
(`i < m`), or `ViolatesStickelberger p (2 * m) d`. -/
theorem beierle_beyne_caseA_even {p m j d : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hm : 2 ≤ m)
    (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ (2 * m) - 1)
    (hmod : d ≡ 2 * p ^ j [MOD p ^ m - 1]) :
    (∃ i < 2 * m, d = 2 * p ^ i) ∨
    (∃ i < m, d = p ^ i + p ^ (i + m)) ∨
    ViolatesStickelberger p (2 * m) d := by
  sorry

/-- **Base-`P` Two-Subfield CRT Reduction (`crt_reduction_3_mul_pow2`):**
For any `P ≥ 5` and `1 ≤ d ≤ P^6 - 1` satisfying `d ≡ 1 + P [MOD P^3 - 1]` and
`(d ≡ 2 [MOD P^2 - 1] ∨ d ≡ 2 * P [MOD P^2 - 1])`, either `BasePCase P d` holds,
or `BasePCase P d'` holds for the `P^3`-shifted exponent `d'` with
`d' ≡ P^3 * d [MOD P^6 - 1]`. -/
theorem crt_reduction_3_mul_pow2 {P d : ℕ} (hP : 5 ≤ P)
    (hd1 : 1 ≤ d) (hd2 : d ≤ P ^ 6 - 1)
    (hmod3 : d ≡ 1 + P [MOD P ^ 3 - 1])
    (hmod2 : d ≡ 2 [MOD P ^ 2 - 1] ∨ d ≡ 2 * P [MOD P ^ 2 - 1]) :
    BasePCase P d ∨
      ∃ d' : ℕ, 1 ≤ d' ∧ d' ≤ P ^ 6 - 1 ∧ d' ≡ P ^ 3 * d [MOD P ^ 6 - 1] ∧ BasePCase P d' := by
  sorry

/-- **Family 1 (`c = (0, 0, 1)`):** `d = (0, 0, P - 1, 0, 1, 1)_P` violates Stickelberger
for all `r ≥ 1` and all `p ≥ 5`. -/
theorem family1_violates {p r : ℕ} (hp : 5 ≤ p) (hr : 1 ≤ r) :
    ViolatesStickelberger p (6 * r) (pack6 (p ^ r) 0 0 (p ^ r - 1) 0 1 1) := by
  sorry

/-- **Family 2 (`c = (0, 1, 1)`):** `d = (0, t, t, 0, P + 1 - t, P - 1 - t)_P` (`2 ≤ t ≤ P - 1`)
violates Stickelberger for all `r ≥ 1` and all primes `p ≥ 5`. -/
theorem family2_violates {p r t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (ht2 : 2 ≤ t) (htP : t ≤ p ^ r - 1) :
    ViolatesStickelberger p (6 * r) (pack6 (p ^ r) 0 t t 0 (p ^ r + 1 - t) (p ^ r - 1 - t)) := by
  sorry

/-- **Family 3 (`c = (1, 0, 1)`):** `d = (t, 0, P - 1 - t, P - t, 0, t + 1)_P` (`1 ≤ t ≤ P - 2`)
violates Stickelberger for all `r ≥ 1` and all primes `p ≥ 5`. -/
theorem family3_violates {p r t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (ht1 : 1 ≤ t) (htP : t ≤ p ^ r - 2) :
    ViolatesStickelberger p (6 * r) (pack6 (p ^ r) t 0 (p ^ r - 1 - t) (p ^ r - t) 0 (t + 1)) := by
  sorry

/-- **Family 4 for `n = 6` (`r = 1`, `P = p`):** every Family 4 exponent violates Stickelberger
for all `p ≥ 5`. -/
theorem family4_n6_violates {p d0 d1 d2 : ℕ} (hp : 5 ≤ p)
    (hd0_1 : 1 ≤ d0) (hd0_p : d0 < p) (hd1_1 : 1 ≤ d1) (hd1_p : d1 < p) (hd2_p : d2 < p) :
    ViolatesStickelberger p 6 (pack6 p d0 d1 d2 (p - d0) (p - d1) (p - 1 - d2)) := by
  sorry

/-- **Family 4 for `n = 12` (`r = 2`, `P = p²`):** every Family 4 exponent with
`d2 = d1 - d0 - ε` (`ε ∈ {0, 2}`) violates Stickelberger for all primes `p ≥ 5`. -/
theorem family4_n12_violates {p d0 d1 d2 : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd0_1 : 1 ≤ d0) (hd0_P : d0 < p ^ 2) (hd1_1 : 1 ≤ d1) (hd1_P : d1 < p ^ 2)
    (hd2_P : d2 < p ^ 2) (heps : d2 + d0 = d1 ∨ d2 + d0 + 2 = d1) :
    ViolatesStickelberger p 12
      (pack6 (p ^ 2) d0 d1 d2 (p ^ 2 - d0) (p ^ 2 - d1) (p ^ 2 - 1 - d2)) := by
  sorry

/-- Complete characterization of planar Dembowski–Ostrom monomials `X^{p^i + p^j}` over `F_{p^n}`
for odd prime `p`: planar if and only if `n / gcd(j - i, n)` is odd (for `i ≤ j`). -/
theorem isPlanar_do_monomial_iff {F : Type*} [Field F] [Fintype F]
    {p n i j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) (hij : i ≤ j) :
    IsPlanar (fun x : F => x ^ (p ^ i + p ^ j)) ↔ Odd (n / Nat.gcd (j - i) n) := by
  sorry

/-- **Global Cyclotomic Stickelberger Monomial Degree Bound (Beierle–Beyne Corollary 1.3):**
If `x ↦ x^d` (`1 ≤ d ≤ p^n - 1`) is planar over a finite field `F` of cardinality `p^n`,
then `d` does not violate Stickelberger's bound. -/
theorem planar_monomial_stickelberger_bound
    {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ n - 1)
    (hplanar : IsPlanar (fun x : F => x ^ d)) :
    ¬ ViolatesStickelberger p n d := by
  sorry

/-- **Unconditional Classification over `F_p` (`p ≥ 5`):**
`x ↦ x^d` (`1 ≤ d ≤ p - 1`) is planar over `F_p` iff `d = 2`. -/
theorem planar_monomial_p1 {F : Type*} [Field F] [Fintype F]
    {p d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcard : Fintype.card F = p) (hd1 : 1 ≤ d) (hd2 : d ≤ p - 1) :
    IsPlanar (fun x : F => x ^ d) ↔ d = 2 := by
  sorry

/-- **Unconditional Classification over `F_{p^2}` (`p ≥ 5`):**
`x ↦ x^d` (`1 ≤ d ≤ p^2 - 1`) is planar over `F_{p^2}` iff `d = 2 ∨ d = 2 * p`. -/
theorem planar_monomial_p2 {F : Type*} [Field F] [Fintype F]
    {p d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hcard : Fintype.card F = p ^ 2) (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ 2 - 1) :
    IsPlanar (fun x : F => x ^ d) ↔ d = 2 ∨ d = 2 * p := by
  sorry

/-- **Unconditional Classification over `F_{p^3}` (`p > 5`):**
`x ↦ x^d` (`1 ≤ d ≤ p^3 - 1`) is planar over `F_{p^3}` iff `∃ i ≤ j < 3, d = p^i + p^j`. -/
theorem planar_monomial_p3 {F : Type*} [Field F] [Fintype F]
    {p d : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hcard : Fintype.card F = p ^ 3) (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ 3 - 1) :
    IsPlanar (fun x : F => x ^ d) ↔ ∃ i j : ℕ, i ≤ j ∧ j < 3 ∧ d = p ^ i + p ^ j := by
  sorry

/-- **Unconditional Classification over `F_{p^{2^k}}` (`p > 5`, Beierle–Beyne Theorem 1.4):**
For all `k ≥ 0` and all primes `p ≥ 7`, `x ↦ x^d` (`1 ≤ d ≤ p^(2^k) - 1`) is planar over
`F_{p^{2^k}}` iff `∃ i < 2^k, d = 2 * p^i`. -/
theorem planar_monomial_pow2 :
    ∀ k : ℕ, ∀ {F : Type*} [Field F] [Fintype F] {p d : ℕ},
      p.Prime → 7 ≤ p → Fintype.card F = p ^ (2 ^ k) →
      1 ≤ d → d ≤ p ^ (2 ^ k) - 1 →
      (IsPlanar (fun x : F => x ^ d) ↔ ∃ i < 2 ^ k, d = 2 * p ^ i) := by
  sorry

/-- **Theorem 3A (Complete Classification of Planar Monomials over `F_{p^6}`, All Primes `p > 5`):**
For every prime `p ≥ 7` and every `1 ≤ d ≤ p^6 - 1`, `x ↦ x^d` is planar over `F_{p^6}`
if and only if `∃ i ≤ j < 6, d = p^i + p^j ∧ Odd (6 / gcd(j - i, 6))`. -/
theorem planar_monomial_p6 {F : Type*} [Field F] [Fintype F]
    {p d : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hcard : Fintype.card F = p ^ 6) (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ 6 - 1) :
    IsPlanar (fun x : F => x ^ d) ↔
      ∃ i j : ℕ, i ≤ j ∧ j < 6 ∧ d = p ^ i + p ^ j ∧ Odd (6 / Nat.gcd (j - i) 6) := by
  sorry

/-- **Theorem 3B (Complete Classification of Planar Monomials over `F_{p^{12}}`, All Primes `p > 5`):**
For every prime `p ≥ 7` and every `1 ≤ d ≤ p^12 - 1`, `x ↦ x^d` is planar over `F_{p^{12}}`
if and only if `∃ i ≤ j < 12, d = p^i + p^j ∧ Odd (12 / gcd(j - i, 12))`. -/
theorem planar_monomial_p12 {F : Type*} [Field F] [Fintype F]
    {p d : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hcard : Fintype.card F = p ^ 12) (hd1 : 1 ≤ d) (hd2 : d ≤ p ^ 12 - 1) :
    IsPlanar (fun x : F => x ^ d) ↔
      ∃ i j : ℕ, i ≤ j ∧ j < 12 ∧ d = p ^ i + p ^ j ∧ Odd (12 / Nat.gcd (j - i) 12) := by
  sorry

end DembowskiOstromPlanar
