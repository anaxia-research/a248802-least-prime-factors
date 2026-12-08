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
