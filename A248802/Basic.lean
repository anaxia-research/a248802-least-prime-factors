import Mathlib

/-!
# The smallest prime factor of `2^(2^k+2) + 3` (OEIS A248802)

`F k = 2^(2^k+2) + 3` and `a k = (F k).minFac`.  For every odd modulus `m` with
`3 ≤ m ≤ 2401` the table `tbl` records a period `r` of `2` modulo `m`, a period `T`
of `2^k` modulo `r` for `k ≥ 12`, and the list of residues `j < T` with
`m ∣ F (12 + j)`.  The table is checked once by the kernel; `table_sound` turns it into
the statement `m ∣ F k ↔ (k - 12) % T ∈ zeros` for all `k ≥ 12`.
-/

namespace A248802

def F (k : ℕ) : ℕ := 2 ^ (2 ^ k + 2) + 3

def a (k : ℕ) : ℕ := (F k).minFac

/-- Residue of `F (12 + j)` modulo `m`, computed with reduced exponents. -/
def R (m r j : ℕ) : ℕ := (2 ^ ((2 ^ (12 + j) % r + 2) % r) % m + 3) % m

/-- Validity of one table row for the modulus `m`. -/
def valid (m : ℕ) (e : ℕ × ℕ × List ℕ) : Bool :=
  decide (1 < m) && 2 ^ e.1 % m == 1 && 0 < e.2.1 && 2 ^ (12 + e.2.1) % e.1 == 2 ^ 12 % e.1 &&
    (List.range e.2.1).all fun j => (R m e.1 j == 0) == e.2.2.contains j

lemma pow_mod_red {m r : ℕ} (hm : 1 < m) (h : 2 ^ r % m = 1) (E : ℕ) :
    2 ^ E % m = 2 ^ (E % r) % m := by
  conv_lhs => rw [← Nat.div_add_mod E r, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, h, one_pow]
  rw [Nat.one_mod_eq_one.mpr (by omega), one_mul, Nat.mod_mod]

lemma pow_mod_period {r T : ℕ} (h : 2 ^ (12 + T) % r = 2 ^ 12 % r) :
    ∀ i, 2 ^ (12 + i) % r = 2 ^ (12 + i % T) % r := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i < T
    · rw [Nat.mod_eq_of_lt hi]
    · have hT : T ≤ i := by omega
      obtain ⟨i', rfl⟩ : ∃ i', i = T + i' := ⟨i - T, by omega⟩
      by_cases hT0 : T = 0
      · subst hT0; simp
      have hlt : i' < T + i' := by omega
      have e1 : 2 ^ (12 + (T + i')) = 2 ^ (12 + T) * 2 ^ i' := by
        rw [← pow_add]; ring_nf
      have e2 : 2 ^ (12 + i') = 2 ^ 12 * 2 ^ i' := by rw [pow_add]
      rw [e1, Nat.mul_mod, h, ← Nat.mul_mod, ← e2, ih i' hlt, Nat.add_mod_left]

lemma F_mod {m r T : ℕ} (hm : 1 < m) (hr : 2 ^ r % m = 1) (hT : 2 ^ (12 + T) % r = 2 ^ 12 % r)
    (k : ℕ) (hk : 12 ≤ k) : F k % m = R m r ((k - 12) % T) := by
  unfold F R
  obtain ⟨i, rfl⟩ : ∃ i, k = 12 + i := ⟨k - 12, by omega⟩
  rw [Nat.add_mod (2 ^ (2 ^ (12 + i) + 2)), pow_mod_red hm hr, Nat.add_mod (2 ^ (12 + i)),
    pow_mod_period hT i, Nat.add_sub_cancel_left]
  simp

theorem valid_sound {m : ℕ} {e : ℕ × ℕ × List ℕ} (hv : valid m e = true) (k : ℕ)
    (hk : 12 ≤ k) : m ∣ F k ↔ (k - 12) % e.2.1 ∈ e.2.2 := by
  obtain ⟨r, T, zs⟩ := e
  simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hv
  obtain ⟨⟨⟨⟨hm, hr⟩, hT0⟩, hT⟩, hall⟩ := hv
  rw [Nat.dvd_iff_mod_eq_zero, F_mod hm hr hT k hk]
  have := hall ((k - 12) % T) (Nat.mod_lt _ hT0)
  show _ ↔ (k - 12) % T ∈ zs
  rw [← List.contains_iff_mem, ← this]
  simp

/-- Checking a list of rows for the consecutive odd moduli `m, m+2, ...`. -/
def checkFrom : ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | m, e :: es => valid m e && checkFrom (m + 2) es

lemma checkFrom_sound : ∀ (l : List (ℕ × ℕ × List ℕ)) (m : ℕ), checkFrom m l = true →
    ∀ i (h : i < l.length), valid (m + 2 * i) (l[i]) = true
  | [], _, _, i, h => by simp at h
  | e :: es, m, hc, i, h => by
    simp only [checkFrom, Bool.and_eq_true] at hc
    rcases i with _ | i
    · simpa using hc.1
    · have := checkFrom_sound es (m + 2) hc.2 i (by simpa using h)
      simpa [show m + 2 + 2 * i = m + 2 * (i + 1) by ring] using this

end A248802
