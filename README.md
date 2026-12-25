# Beierle–Beyne's Digit-Sum Conjecture and Classification of Planar Monomials over $\mathbb{F}_{p^6}$ and $\mathbb{F}_{p^{12}}$

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-25-000138.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000138)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25582194.svg)](https://doi.org/10.5281/zenodo.25582194)

Machine-checked Lean 4 formalization (`leanprover/lean4:v4.36.0` / Mathlib `v4.36.0`, **zero `sorry`**, **zero `native_decide`**, standard axioms `[propext, Classical.choice, Quot.sound]` only, Apache-2.0) advancing the **1968 Monomial Dembowski–Ostrom Conjecture** and settling open cases of **Beierle–Beyne's Digit-Sum Conjecture** (*Combinatorial Theory* 2025, `arXiv:2407.04570v2`, Conjecture 5.1).

- **Preprint:** Abdul Rahim Iqbal, *Beierle–Beyne's Digit-Sum Conjecture and Classification of Planar Monomials over $\mathbb{F}_{p^6}$ and $\mathbb{F}_{p^{12}}$*, Zenodo (`doi:10.5281/zenodo.25582194`, [zenodo.org/records/25582194](https://zenodo.org/records/25582194)).

## Main Results

1. **Theorem 1 — Full Reduction of Conjecture 5.1, Remark 5.2, and Complete $n = 2$ (`DembowskiOstromPlanar/ReductionAndN2.lean`):**
   - For **every** prime $p$, **every** $n \ge 1$, and **every** $1 \le d \le p^n - 1$ with $d \not\equiv 1, 2, \lfloor(p+1)/2\rfloor \pmod{p-1}$, `conjecture51_not_two_mod` proves that $d$ violates Stickelberger's bound (`ViolatesStickelberger p n d`, i.e., existence of $1 \le e \le p^n - 1$ with $s_p(e \star d) - s_p(e) > \frac{n(p-1)}{2}$); the proof constructs an explicit repunit witness $e = a(p^n - 1)/(p - 1)$.
   - Exact quotient-remainder inequality related to Beierle–Beyne Remark 5.2: for odd $m \ge 5$ and $3 \le r \le (m-1)/2$, writing $m - 1 = a r + b$, we have $a(r - 2) > b$ except at the unique composite $(m, r, a, b) = (9, 3, 2, 2)$ (`beierle_beyne_remark52_unique_obstruction`, explaining why the constructed repunit witness reaches equality at base $9$; the all-witness base-$9$ bound is background from Remark 5.2).
   - For **every** prime $p$, Conjecture 5.1 holds unconditionally for $n = 2$ (`conjecture51_n2`), closing Beierle–Beyne's finite $p \le 800$ verification.

2. **Theorem 2 — Complete Resolution of Open Conjecture 5.1 for $n = 3$, ALL Primes $p > 5$ (`DembowskiOstromPlanar/ConjectureN3.lean`):**
   - Explicit 6-branch closed-form proof for **all** primes $p \ge 11$ (`conjecture51_n3_canonical_ge11`) plus Case 1 and an explicit 7-entry witness table for $p = 7$ (`conjecture51_n3_canonical_p7`), settling an explicitly open case of Beierle–Beyne Conjecture 5.1 (previously verified only for $p \le 400$).
   - Immediately yields a self-contained Stickelberger reproof of Bergman–Coulter–Villa (2022) classifying planar monomials over $\mathbb{F}_{p^3}$ for all $p > 5$ (`planar_monomial_p3`).

3. **Theorem 3 — Complete Classification of Planar Monomials over $\mathbb{F}_{p^6}$ and $\mathbb{F}_{p^{12}}$ for All Primes $p > 5$ (`DembowskiOstromPlanar/ClassificationN6N12.lean`, `DembowskiOstromPlanar/Stickelberger.lean`):**
   - Unconditional classification for the non-power-of-two even extension degrees $n \in \{6, 12\}$ (no systematic literature priority search is claimed beyond the cited works): for $n \in \{6, 12\}$ and **every** prime $p \ge 7$, $x \mapsto x^d$ ($1 \le d \le p^n - 1$) is planar over $\mathbb{F}_{p^n}$ if and only if $d = p^i + p^j$ with $0 \le i \le j < n$ and $n/\gcd(j - i, n)$ odd (`planar_monomial_p6`, `planar_monomial_p12`).
   - Includes the complete zero-gap proof of Family 4 (`c = (1,1,1)`) for $n = 12$ ($r = 2, P = p^2$): `{1, Op1(1)}` collapses the parameter space to Mode 0 and Mode 1, the single uniform witness `1 + P²` eliminates every interior point, and explicit 12-digit closed-form witnesses close all 6 remaining one-parameter lines (`family4_n12_violates`).

4. **Theorem 4 — All-$k$ Base-$P$ CRT Reduction, Case A, Families 1–3, and Family 4 Universal Sub-Theorems for ALL $n = 3 \cdot 2^k$ (`DembowskiOstromPlanar/CaseAEven.lean`, `DembowskiOstromPlanar/BasePFamilies.lean`):**
   - Complete formalization of Beierle–Beyne Case A (`d ≡ 2 p^j (mod p^m - 1)`) for all even $n = 2m$, $m \ge 2$, $p > 5$ (`beierle_beyne_caseA_even`, handling both block-sum branches: $A + B = 2p^{m-1}$ via $D(r_0, t, U)$ and $A + B = (p^m - 1) + 2p^{m-1}$ directly via $e = 1$), simultaneously giving an unconditional formalization of Beierle–Beyne's $n = 2^k$ classification (`planar_monomial_pow2`).
   - Base-$P$ Two-Subfield CRT Reduction for all $r = 2^{k-1} \ge 1, P = p^r, n = 6r$ (`crt_reduction_3_mul_pow2`, taking the two subfield congruences explicitly as hypotheses — supplied in `planar_monomial_p6` via `planar_monomial_p3`/`planar_monomial_p2` and in `planar_monomial_p12` via `planar_monomial_p6`/`planar_monomial_pow2`) into $\{1 + P^4, P + P^3\}$ and four residual families.
   - Complete zero-gap proofs for **all** $r \ge 1$ of Family 1 (`family1_violates`, all $p \ge 5$), Family 2 (`family2_violates`, all **primes** $p \ge 5$), Family 3 (`family3_violates`, all **primes** $p \ge 5$), and Universal Sub-Theorems 1–3 of Family 4 (`family4_v0_v1_zero`, `family4_op1_balanced`, `family4_op1_interior_digit`).
   - *Open frontier:* Beyond our universal sub-theorems, the remaining boundary regimes of Family 4 (`c = (1,1,1)`) for $k \ge 3$ ($n = 24, 48, \dots$) remain open.

5. **Self-Contained Global Cyclotomic Proof of Stickelberger's Monomial Degree Bound (`DembowskiOstromPlanar/Stickelberger.lean`):**
   - Proves Beierle–Beyne Corollary 1.3 (`planar_monomial_stickelberger_bound`) completely from first principles inside the single global cyclotomic ring $\mathcal{O}_{\mathbb{Q}(\zeta_{p(q-1)})}$ — with **zero** $\mathbb{Q}_p$, **zero** Hensel lifting, **zero** Witt vectors, **zero** $q \times q$ matrices, and **zero** external axioms — connecting directly from `IsPlanar (fun x : F => x ^ d)` to unconditional classifications over $\mathbb{F}_{p^n}$ for $n \in \{1, 2, 3, 2^k, 6, 12\}$.

## Repository Layout

| Path | Description |
| :--- | :--- |
| `DembowskiOstromPlanar/Basic.lean` | Base-$p$ digit sum, complement/block identities, `starOp`, `ViolatesStickelberger`, `IsPlanar`, subfields, DO criterion |
| `DembowskiOstromPlanar/ReductionAndN2.lean` | Theorem 1: full reduction (`d ≢ 2 mod p-1`), Remark 5.2 obstruction, complete $n = 2$ |
| `DembowskiOstromPlanar/ConjectureN3.lean` | Theorem 2: open Conjecture 5.1 settled for $n = 3$, all $p \ge 7$ (6-branch closed form + $p = 7$ table) |
| `DembowskiOstromPlanar/CaseAEven.lean` | Complete formalization of Coulter–Lazebnik + Beierle–Beyne Case A (`n = 2m`, $m \ge 2$, $p > 5$) |
| `DembowskiOstromPlanar/BasePFamilies.lean` | Theorem 4: Base-$P$ CRT reduction, all-$r$ Families 1–3, Family 4 Universal Sub-Theorems 1–3 |
| `DembowskiOstromPlanar/ClassificationN6N12.lean` | Theorem 3: complete Family 4 for $n = 6$ and $n = 12$ (including all 6 lines) + arithmetic classification |
| `DembowskiOstromPlanar/Stickelberger.lean` | Self-contained global cyclotomic Stickelberger bound + unconditional `planar_monomial_p1/p2/p3/pow2/p6/p12` |
| `CheckAxioms.lean` | Automated `#print axioms` audit of all 26 headline theorems |
| `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` | Palomar Registry submission & independent kernel verification package (19 compared theorems, 5 public definitions) |
| `scripts/verify_all.py` | Independent Python verification script (run in CI) |
| `paper/dembowski_ostrom_planar.tex` | Publication-grade AMS LaTeX manuscript |

## Independent Verification

```bash
python3 scripts/verify_all.py
lake build DembowskiOstromPlanar Challenge Solution && lake env lean CheckAxioms.lean
```
