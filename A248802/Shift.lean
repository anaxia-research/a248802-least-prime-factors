import A248802.Basic

/-!
# The shift identity and the structure of the divisibility sets

`A d = 4^(2^d-1) + 3^(2^d-1)`.  For every `k` and every `d ≥ 1`,
`F k ∣ 4^(2^d-1) * F (k+d) - 3 * A d` (in `ℤ`).  Since `F k` is prime to `6`, every divisor
`m` of `F k` divides `F (k+d)` exactly when it divides `A d`.  Consequences:

* `gcd (F k) (F (k+d)) = gcd (F k) (A d)`;
* the integers dividing `F (c + d n)` for every `n` are the divisors of `gcd (F c) (A d)`;
* for every `m`, the set `{k | m ∣ F k}` is empty, a single point, or a full arithmetic
  progression `k0 + T ℕ` starting at its least element `k0`, where `T` is the least `d ≥ 1`
  with `m ∣ A d`.
-/

namespace A248802

/-- `A d = 4^(2^d-1) + 3^(2^d-1)`. -/
def A (d : ℕ) : ℕ := 4 ^ (2 ^ d - 1) + 3 ^ (2 ^ d - 1)

lemma F_eq (k : ℕ) : F k = 4 * 2 ^ (2 ^ k) + 3 := by
  unfold F; rw [pow_add]; ring

lemma F_add (k d : ℕ) : F (k + d) = 4 * (2 ^ (2 ^ k)) ^ (2 ^ d) + 3 := by
  rw [F_eq, ← pow_mul, ← pow_add]

lemma F_odd (k : ℕ) : ¬ 2 ∣ F k := by
  intro h
  have h2 : 2 ∣ 2 ^ (2 ^ k + 2) := dvd_pow_self 2 (by positivity)
  have : 2 ∣ 3 := (Nat.dvd_add_right h2).mp h
  omega

lemma F_not_three (k : ℕ) : ¬ 3 ∣ F k := by
  intro h
  have h3 : 3 ∣ 2 ^ (2 ^ k + 2) := (Nat.dvd_add_left (dvd_refl 3)).mp h
  have : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

lemma F_coprime_six (k : ℕ) : Nat.Coprime (F k) 6 := by
  have c2 : Nat.Coprime (F k) 2 :=
    (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (F_odd k)))
  have c3 : Nat.Coprime (F k) 3 :=
    (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (F_not_three k)))
  simpa using Nat.Coprime.mul_right c2 c3

/-- The key identity, in `ℤ`. -/
lemma key (k d : ℕ) (hd : 1 ≤ d) :
    (F k : ℤ) ∣ (4 : ℤ) ^ (2 ^ d - 1) * (F (k + d) : ℤ) - 3 * (A d : ℤ) := by
  have hN1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hEven : Even (2 ^ d) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have h1 : (F k : ℤ) = 4 * (2 : ℤ) ^ (2 ^ k) - (-3) := by rw [F_eq]; push_cast; ring
  have h2 : (F (k + d) : ℤ) = 4 * ((2 : ℤ) ^ (2 ^ k)) ^ (2 ^ d) + 3 := by
    rw [F_add]; push_cast; ring
  have h3 : (A d : ℤ) = (4 : ℤ) ^ (2 ^ d - 1) + 3 ^ (2 ^ d - 1) := by
    unfold A; push_cast; ring
  have hdvd : (4 * (2 : ℤ) ^ (2 ^ k) - (-3)) ∣ (4 * (2 : ℤ) ^ (2 ^ k)) ^ (2 ^ d) - (-3) ^ (2 ^ d) :=
    sub_dvd_pow_sub_pow _ _ _
  have hneg : ((-3 : ℤ)) ^ (2 ^ d) = 3 ^ (2 ^ d) := hEven.neg_pow 3
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ d = M + 1 := ⟨2 ^ d - 1, by omega⟩
  have hid : (4 : ℤ) ^ (2 ^ d - 1) * (4 * ((2 : ℤ) ^ (2 ^ k)) ^ (2 ^ d) + 3)
      - 3 * ((4 : ℤ) ^ (2 ^ d - 1) + 3 ^ (2 ^ d - 1))
      = (4 * (2 : ℤ) ^ (2 ^ k)) ^ (2 ^ d) - (-3) ^ (2 ^ d) := by
    rw [hneg, hM, Nat.add_sub_cancel]; ring
  rw [h1, h2, h3, hid]; exact hdvd

/-- **Shift lemma.** If `m ∣ F k` and `d ≥ 1`, then `m ∣ F (k+d) ↔ m ∣ A d`. -/
theorem shift (m k d : ℕ) (hd : 1 ≤ d) (hm : m ∣ F k) : m ∣ F (k + d) ↔ m ∣ A d := by
  have hcop : Nat.Coprime m 6 := Nat.Coprime.coprime_dvd_left hm (F_coprime_six k)
  have c2 : Nat.Coprime m 2 := Nat.Coprime.coprime_dvd_right (by norm_num) hcop
  have c3 : Nat.Coprime m 3 := Nat.Coprime.coprime_dvd_right (by norm_num) hcop
  have c4 : Nat.Coprime m (4 ^ (2 ^ d - 1)) := by
    have : Nat.Coprime m 4 := by simpa using Nat.Coprime.pow_right 2 c2
    exact Nat.Coprime.pow_right _ this
  obtain ⟨q, hq⟩ := key k d hd
  have hmz : (m : ℤ) ∣ (F k : ℤ) := Int.natCast_dvd_natCast.mpr hm
  constructor
  · intro h
    have hz : (m : ℤ) ∣ ((3 * A d : ℕ) : ℤ) := by
      have e : ((3 * A d : ℕ) : ℤ) = (4 : ℤ) ^ (2 ^ d - 1) * (F (k + d) : ℤ) - (F k : ℤ) * q := by
        push_cast; linarith [hq]
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h) _)
        (dvd_mul_of_dvd_left hmz _)
    exact c3.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hz)
  · intro h
    have hz : (m : ℤ) ∣ ((4 ^ (2 ^ d - 1) * F (k + d) : ℕ) : ℤ) := by
      have e : ((4 ^ (2 ^ d - 1) * F (k + d) : ℕ) : ℤ) = 3 * (A d : ℤ) + (F k : ℤ) * q := by
        push_cast; linarith [hq]
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h) _)
        (dvd_mul_of_dvd_left hmz _)
    exact c4.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hz)

/-- `gcd (F k) (F (k+d)) = gcd (F k) (A d)` for `d ≥ 1`. -/
theorem gcd_shift (k d : ℕ) (hd : 1 ≤ d) : Nat.gcd (F k) (F (k + d)) = Nat.gcd (F k) (A d) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((shift _ k d hd (Nat.gcd_dvd_left _ _)).1 (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((shift _ k d hd (Nat.gcd_dvd_left _ _)).2 (Nat.gcd_dvd_right _ _))

/-- **Common divisors of a progression.** `m` divides `F (c + d n)` for every `n` exactly when
`m ∣ gcd (F c) (A d)`. -/
theorem dvd_progression (m c d : ℕ) (hd : 1 ≤ d) :
    (∀ n, m ∣ F (c + d * n)) ↔ m ∣ Nat.gcd (F c) (A d) := by
  constructor
  · intro h
    have h0 : m ∣ F c := by simpa using h 0
    have h1 : m ∣ F (c + d) := by simpa using h 1
    exact Nat.dvd_gcd h0 ((shift m c d hd h0).1 h1)
  · intro h n
    have hc : m ∣ F c := h.trans (Nat.gcd_dvd_left _ _)
    have hA : m ∣ A d := h.trans (Nat.gcd_dvd_right _ _)
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      have e : c + d * (n + 1) = (c + d * n) + d := by ring
      rw [e]; exact (shift m _ d hd ih).2 hA

/-- **Structure, first case.** If no `A d` with `d ≥ 1` is divisible by `m`, then `m` divides
`F k` for at most one `k`. -/
theorem structure_point (m k0 : ℕ) (hk0 : m ∣ F k0) (hmin : ∀ k < k0, ¬ m ∣ F k)
    (hA : ∀ d, 1 ≤ d → ¬ m ∣ A d) : ∀ k, m ∣ F k ↔ k = k0 := by
  intro k
  constructor
  · intro hk
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin k hlt hk
    · obtain ⟨d, rfl⟩ : ∃ d, k = k0 + d := ⟨k - k0, by omega⟩
      exact hA d (by omega) ((shift m k0 d (by omega) hk0).1 hk)
  · rintro rfl; exact hk0

/-- **Structure, second case.** If `k0` is the least `k` with `m ∣ F k` and `T ≥ 1` is the least
`d ≥ 1` with `m ∣ A d`, then `m ∣ F k` exactly for `k = k0 + T n`. -/
theorem structure_progression (m k0 T : ℕ) (hk0 : m ∣ F k0) (hmin : ∀ k < k0, ¬ m ∣ F k)
    (hT : 1 ≤ T) (hTA : m ∣ A T) (hTmin : ∀ d, 1 ≤ d → d < T → ¬ m ∣ A d) :
    ∀ k, m ∣ F k ↔ k0 ≤ k ∧ T ∣ k - k0 := by
  have back : ∀ n, m ∣ F (k0 + T * n) := by
    intro n
    induction n with
    | zero => simpa using hk0
    | succ n ih =>
      have e : k0 + T * (n + 1) = (k0 + T * n) + T := by ring
      rw [e]; exact (shift m _ T hT ih).2 hTA
  have fwd : ∀ d, m ∣ F (k0 + d) → T ∣ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · simp [h0]
      have hAd : m ∣ A d := (shift m k0 d hpos hk0).1 hd
      have hTd : T ≤ d := by
        by_contra hlt; exact hTmin d hpos (by omega) hAd
      rcases Nat.eq_or_lt_of_le hTd with heq | hlt
      · rw [heq]
      · have hT1 : m ∣ F (k0 + T) := by simpa using back 1
        have e : k0 + d = (k0 + T) + (d - T) := by omega
        have hA' : m ∣ A (d - T) := (shift m (k0 + T) (d - T) (by omega) hT1).1 (e ▸ hd)
        have hP : m ∣ F (k0 + (d - T)) := (shift m k0 (d - T) (by omega) hk0).2 hA'
        have := ih (d - T) (by omega) hP
        have e2 : d = (d - T) + T := by omega
        rw [e2]; exact dvd_add this (dvd_refl T)
  intro k
  constructor
  · intro hk
    have hle : k0 ≤ k := by
      by_contra hlt; exact hmin k (by omega) hk
    refine ⟨hle, fwd (k - k0) ?_⟩
    rwa [Nat.add_sub_cancel' hle]
  · rintro ⟨hle, n, hn⟩
    have e : k = k0 + T * n := by omega
    rw [e]; exact back n

/-! ## Small cases -/

theorem A_one : A 1 = 7 := by norm_num [A]
theorem A_two : A 2 = 91 := by norm_num [A]

/-- `13 ∣ F k` exactly for odd `k ≥ 3`: the period of `13` is `2`. -/
theorem thirteen_dvd (k : ℕ) : 13 ∣ F k ↔ 3 ≤ k ∧ 2 ∣ k - 3 := by
  apply structure_progression 13 3 2 (by decide) _ (by norm_num) (by norm_num [A])
  · intro d hd hdT
    interval_cases d; norm_num [A]
  · intro k hk; interval_cases k <;> decide

set_option exponentiation.threshold 2048 in
/-- `67 ∣ F k` exactly for `k ≡ 2 (mod 10)`: the period of `67` is `10`. -/
theorem sixtyseven_dvd (k : ℕ) : 67 ∣ F k ↔ 2 ≤ k ∧ 10 ∣ k - 2 := by
  apply structure_progression 67 2 10 (by decide) _ (by norm_num) (by norm_num [A])
  · intro d hd hdT
    interval_cases d <;> norm_num [A]
  · intro k hk; interval_cases k <;> decide

/-- `11` divides `F 0 = 11` and no other `F k`. -/
theorem eleven_dvd (k : ℕ) : 11 ∣ F k ↔ k = 0 := by
  apply structure_point 11 0 (by decide) (by intro k hk; omega)
  intro d hd h
  -- 11 ∣ A d forces 11 ∣ F d, but F d ≡ 7 or 9 (mod 11) ... use the shift lemma backwards
  have h' : 11 ∣ F (0 + d) := (shift 11 0 d hd (by decide)).2 h
  simp only [zero_add] at h'
  -- F d mod 11 depends on 2^d mod 10, which is never 3 for d ≥ 1 (2^d+2 is even)
  have hmod : F d % 11 ≠ 0 := by
    unfold F
    have h10 : 2 ^ (2 ^ d + 2) % 11 = 2 ^ ((2 ^ d + 2) % 10) % 11 := by
      conv_lhs => rw [← Nat.div_add_mod (2 ^ d + 2) 10, pow_add, pow_mul]
      rw [Nat.mul_mod, Nat.pow_mod]; norm_num
    have hev : (2 ^ d + 2) % 2 = 0 := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [pow_succ]; omega
    rw [Nat.add_mod, h10]
    have : (2 ^ d + 2) % 10 ∈ ({0, 2, 4, 6, 8} : Finset ℕ) := by
      have := Nat.mod_lt (2 ^ d + 2) (show 10 > 0 by norm_num)
      have : (2 ^ d + 2) % 10 % 2 = 0 := by omega
      interval_cases h : (2 ^ d + 2) % 10 <;> simp_all
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h | h <;> rw [h] <;> norm_num
  exact hmod (Nat.mod_eq_zero_of_dvd h')

end A248802
