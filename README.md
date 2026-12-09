# The least prime factor of 2^(2^k+2) + 3

Lean 4 / Mathlib formalization for OEIS [A248802](https://oeis.org/A248802),
`a(k)` = the least prime factor of `F(k) = 2^(2^k+2) + 3`, settling all seven conjectures of
Chai Wah Wu recorded in the OEIS entry.

| Conjecture (OEIS A248802) | Status | Lean theorem |
|---|---|---|
| 1. `a(10n+2) = 67` | proved (first proved by AlphaProof Nexus, Google DeepMind) | `conjecture1` |
| 2. `a(36n+16) = 271`, `n ≢ 1 (mod 5)` | **proved** | `conjecture2` |
| 3. `a(84n+22) = 523`, `n ≢ 0 (mod 5)` | **proved** | `conjecture3` |
| 4. `a(58n+26) = 1399` off Conjectures 1–3 | proved (first proved by AlphaProof Nexus) | `conjecture4`, `conjecture4_wu` |
| 5. `a(138n+6) = 1669`, `n ≢ 2 (mod 5)` | **false**: `a(7044) = 1399` (n = 51) | `conjecture5_false`, `a_7044` |
| 5′. `a(138n+6) = 1669` iff `n ≢ 2 (mod 5)` and `n ≢ 22 (mod 29)` | **proved** | `conjecture5_corrected` |
| 6. `a(44n+10) = 2383` off Conjectures 1–5 | **false**: `a(3486) = 1759`, `a(5950) = 2203` | `conjecture6_false`, `a_3486`, `a_5950` |
| 6′. `a(44n+10) = 2383` for `n` off six residue classes | **proved** | `conjecture6_corrected` |
| 7. `a(300n+68) = 2251`, `n ≢ 19 (mod 29)` | **proved** | `conjecture7` |

## Method

For every odd modulus `m ≤ 2401` the table in `A248802/Table.lean` records a period `r` of 2
modulo `m`, a period `T` of `2^k` modulo `r` for `k ≥ 12`, and the residues `j < T` with
`m ∣ F(12 + j)`. The kernel checks the whole table once (`tbl_check`), and `row_sound` turns it
into `m ∣ F k ↔ (k - 12) % T ∈ zeros` for all `k ≥ 12`. Each conjecture then reduces to
linear congruences, closed by `omega`. No primality testing is needed: every odd modulus below
the claimed least prime factor is excluded directly.

## The progression law (version 2)

`A248802/Shift.lean` proves the general results behind all seven conjectures, for every modulus,
with `A d = 4^(2^d-1) + 3^(2^d-1)`:

| Statement | Lean theorem |
|---|---|
| `F k ∣ 4^(2^d-1) F(k+d) - 3 A d`, and `m ∣ F k → (m ∣ F (k+d) ↔ m ∣ A d)` | `key`, `shift` |
| `gcd (F k) (F (k+d)) = gcd (F k) (A d)` | `gcd_shift` |
| `m ∣ F (c + d n)` for all `n` iff `m ∣ gcd (F c) (A d)` | `dvd_progression` |
| `{k : m ∣ F k}` is a point, or the progression `k0 + T ℕ` from its least element `k0`, with `T` the least `d ≥ 1` with `m ∣ A d` | `structure_point`, `structure_progression` |
| `13 ∣ F k ↔ k ≥ 3 odd`, `67 ∣ F k ↔ k ≡ 2 (mod 10), k ≥ 2`, `11 ∣ F k ↔ k = 0` | `thirteen_dvd`, `sixtyseven_dvd`, `eleven_dvd` |

## Computations

The folder `computations/` holds the programs and their outputs.

| File | Content |
|---|---|
| `classify.c` | for every prime `5 ≤ p < B`: `ord_p 2`, the discrete log of `-3`, and the class `c mod T` with `p ∣ F k` (`./classify 100000000`, about ten minutes) |
| `primes_below_1e8.txt.gz` | its output for `B = 10^8`: 112,052 primes, columns `p r s t T c e sporadic` |
| `brute.c` | independent check by direct squaring for all primes up to 255127 (667 primes with infinitely many `k`) |
| `values2.c`, `values_below_1e8.txt.gz` | for each of the 112,050 primes with a progression: the first `k ≥ 2` with `a(k) = p` (52,542 primes), or the smaller prime whose progression contains it |
| `post.py`, `post2.py` | summary counts, and exact verification of the 367 coverings by two or three smaller progressions |
| `periods.py`, `short_periods_*.log` | `gcd(A d, F c)` on a window of `d` indices beyond `2^(d+1)`, for `d ≤ 17`: the only primes of period `≤ 17` are 13, 19, 67, 79 |
| `dens.py`, `densities_3000.txt`, `density_10000.txt` | exact densities of `a(k) = q` for `q < 3000`, and of `a(k) > 3000`, `a(k) > 10^4` |
| `check_struct.py` | numerical check of the progression law for all primes below 200000 |

Build the C programs with `gcc -O2 -o classify classify.c -lm` (and similarly for the others); the Python scripts need `sympy` and `gmpy2`.

## Build

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

Every theorem depends only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`
(no `sorry`, no `native_decide`).

## Licence

MIT, see `LICENSE`.
