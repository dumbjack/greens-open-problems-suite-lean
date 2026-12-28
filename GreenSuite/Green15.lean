/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import GreenSuite.Common

@[expose] public section

open Set
open scoped NNReal

namespace Green15

/-!
## Construction of a 13-Lipschitz 4-AP-free integer graph

We define the 3-uniform substitution `h : Fin 3 → (Fin 3 → Fin 3)` given by
- `h(0) = (0, 1, 2)`
- `h(1) = (1, 0, 1)`
- `h(2) = (2, 2, 0)`

with weights `w(0) = 0, w(1) = 1, w(2) = -1` satisfying `∑_{x=0}^2 w(h(a)(x)) = 2 * w(a)` for all
`a : Fin 3`. Let `u : ℕ → Fin 3` be its fixed point starting with `u(0) = 0`, let
`G(n) = ∑_{m < n} w(u(m))` be the partial-sum sequence, and let
`F(n) = 10 * G(n) + c(u(n))` where `c(0) = 0, c(1) = 1, c(2) = 3`.

Then:
1. `|F(n+1) - F(n)| ≤ 13` for all `n : ℕ`, so `F` is `13`-Lipschitz.
2. Any 4-term arithmetic progression `(i, F i), (j, F j), (k, F k), (l, F l)` satisfies
   `u i = u j = u k = u l` and `G i + G k = 2 G j`, `G j + G l = 2 G k` (modulo 10, since `{0,1,3}`
   is 3-AP-free).
3. Dividing `(i, j, k, l)` by `3` and using `G(3I + x) = 2 G(I) + B(u I, x)` modulo `2` together
   with `i - 2j + k ≡ j - 2k + l ≡ 0 (mod 3)` forces all four remainders mod `3` to be equal;
   since each column `a ↦ h(a)(x)` is injective on `Fin 3`, it also forces `u I = u J = u K = u L`,
   yielding a strictly smaller 4-AP `(I, J, K, L)` whenever `(i, j, k, l)` are not all equal.
   Strong induction on `i + j + k + l` therefore forces `i = j = k = l`.
-/

private def morph : Fin 3 → Fin 3 → Fin 3
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
  | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 0

private def weight : Fin 3 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1

private def shift : Fin 3 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 3

private def blockPrefix (a x : Fin 3) : ℤ :=
  match x with
  | 0 => 0
  | 1 => weight (morph a 0)
  | 2 => weight (morph a 0) + weight (morph a 1)

private def u : ℕ → Fin 3
  | 0 => 0
  | n + 1 => morph (u ((n + 1) / 3)) ⟨(n + 1) % 3, Nat.mod_lt _ (by decide)⟩

private lemma u_mul_add (I : ℕ) (x : Fin 3) :
    u (3 * I + x.val) = morph (u I) x := by
  by_cases h0 : 3 * I + x.val = 0
  · have hI : I = 0 := by omega
    have hx : x = 0 := Fin.ext (by omega)
    subst hI; subst hx
    simp [u, morph]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hm, u]
    have hdiv : (m + 1) / 3 = I := by omega
    have hmod : (m + 1) % 3 = x.val := by omega
    simp [hdiv, hmod]

private def G (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.range n, weight (u m)

private lemma G_succ (n : ℕ) : G (n + 1) = G n + weight (u n) := by
  simp [G, Finset.sum_range_succ]

private lemma weight_morph_sum (a : Fin 3) :
    weight (morph a 0) + weight (morph a 1) + weight (morph a 2) = 2 * weight a := by
  fin_cases a <;> decide

private lemma G_three_mul (I : ℕ) : G (3 * I) = 2 * G I := by
  induction I with
  | zero => simp [G]
  | succ I ih =>
    have h1 : 3 * (I + 1) = 3 * I + 3 := by omega
    rw [h1, G_succ, G_succ, G_succ, ih, G_succ]
    have hu0 : u (3 * I) = morph (u I) 0 := by simpa using u_mul_add I 0
    have hu1 : u (3 * I + 1) = morph (u I) 1 := by simpa using u_mul_add I 1
    have hu2 : u (3 * I + 2) = morph (u I) 2 := by simpa using u_mul_add I 2
    rw [hu0, hu1, hu2]
    have hsum := weight_morph_sum (u I)
    linarith

private lemma G_mul_add (I : ℕ) (x : Fin 3) :
    G (3 * I + x.val) = 2 * G I + blockPrefix (u I) x := by
  fin_cases x
  · simp [blockPrefix, G_three_mul]
  · change G (3 * I + 1) = 2 * G I + weight (morph (u I) 0)
    rw [G_succ, G_three_mul]
    have hu0 : u (3 * I) = morph (u I) 0 := by simpa using u_mul_add I 0
    rw [hu0]
  · change G (3 * I + 2) = 2 * G I + (weight (morph (u I) 0) + weight (morph (u I) 1))
    rw [G_succ, G_succ, G_three_mul]
    have hu0 : u (3 * I) = morph (u I) 0 := by simpa using u_mul_add I 0
    have hu1 : u (3 * I + 1) = morph (u I) 1 := by simpa using u_mul_add I 1
    rw [hu0, hu1]
    ring

private def F (n : ℕ) : ℤ :=
  10 * G n + shift (u n)

private lemma shift_ap3_free (a b c : Fin 3) (h : shift a - 2 * shift b + shift c = 0) :
    a = b ∧ b = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [shift]

private lemma shift_diff_bound (a b c : Fin 3) :
    -9 ≤ shift a - 2 * shift b + shift c ∧ shift a - 2 * shift b + shift c ≤ 9 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma miracle :
    ∀ a b c d x y z t : Fin 3,
      morph a x = morph b y →
      morph b y = morph c z →
      morph c z = morph d t →
      ((x.val : ℤ) - 2 * (y.val : ℤ) + (z.val : ℤ)) % 3 = 0 →
      ((y.val : ℤ) - 2 * (z.val : ℤ) + (t.val : ℤ)) % 3 = 0 →
      (blockPrefix a x - blockPrefix c z) % 2 = 0 →
      (blockPrefix b y - blockPrefix d t) % 2 = 0 →
      x = y ∧ y = z ∧ z = t ∧ a = b ∧ b = c ∧ c = d := by
  decide

private lemma F_step_bound (n : ℕ) : |F (n + 1) - F n| ≤ 13 := by
  have hF : F (n + 1) - F n = 10 * weight (u n) + shift (u (n + 1)) - shift (u n) := by
    simp only [F, G_succ]
    ring
  rw [hF]
  have hw : ∀ a : Fin 3, |weight a| ≤ 1 := by decide
  have hs : ∀ a b : Fin 3, |shift a - shift b| ≤ 3 := by decide
  have h1 := hw (u n)
  have h2 := hs (u (n + 1)) (u n)
  have h3 : |10 * weight (u n) + shift (u (n + 1)) - shift (u n)| ≤
      10 * |weight (u n)| + |shift (u (n + 1)) - shift (u n)| := by
    calc |10 * weight (u n) + shift (u (n + 1)) - shift (u n)|
        = |10 * weight (u n) + (shift (u (n + 1)) - shift (u n))| := by ring_nf
      _ ≤ |10 * weight (u n)| + |shift (u (n + 1)) - shift (u n)| := abs_add_le _ _
      _ = 10 * |weight (u n)| + |shift (u (n + 1)) - shift (u n)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 10)]
  linarith

private lemma F_sub_bound {m n : ℕ} (hmn : m ≤ n) :
    |F n - F m| ≤ 13 * ((n : ℤ) - (m : ℤ)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hstep := F_step_bound k
    have htri : |F (k + 1) - F m| ≤ |F (k + 1) - F k| + |F k - F m| := by
      calc |F (k + 1) - F m| = |(F (k + 1) - F k) + (F k - F m)| := by ring_nf
        _ ≤ |F (k + 1) - F k| + |F k - F m| := abs_add_le _ _
    push_cast
    linarith

private lemma F_lipschitz : LipschitzWith 13 F := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro m n
  rw [Int.dist_eq, Nat.dist_eq]
  rcases le_total m n with hmn | hnm
  · have h := F_sub_bound hmn
    have hR : |(F n : ℝ) - (F m : ℝ)| ≤ 13 * ((n : ℝ) - (m : ℝ)) := by
      exact_mod_cast h
    have habs : |(m : ℝ) - (n : ℝ)| = (n : ℝ) - (m : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg]
      exact sub_nonneg.mpr (Nat.cast_le.mpr hmn)
    rw [abs_sub_comm, habs]
    simpa using hR
  · have h := F_sub_bound hnm
    have hR : |(F m : ℝ) - (F n : ℝ)| ≤ 13 * ((m : ℝ) - (n : ℝ)) := by
      exact_mod_cast h
    have habs : |(m : ℝ) - (n : ℝ)| = (m : ℝ) - (n : ℝ) := by
      rw [abs_of_nonneg]
      exact sub_nonneg.mpr (Nat.cast_le.mpr hnm)
    rw [habs]
    simpa using hR

private lemma F_no_4ap_aux :
    ∀ s : ℕ, ∀ i j k l : ℕ, i + j + k + l = s →
      i + k = 2 * j →
      j + l = 2 * k →
      F i + F k = 2 * F j →
      F j + F l = 2 * F k →
      i = j ∧ j = k ∧ k = l := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i j k l hs h1 h2 hF1 hF2
    by_cases heq : i = j ∧ j = k ∧ k = l
    · exact heq
    · exfalso
      -- Step 1: Mod 10 forces G-progression and u i = u j = u k = u l.
      have hG1_shift : 10 * (G i - 2 * G j + G k) + (shift (u i) - 2 * shift (u j) + shift (u k)) = 0 := by
        simp only [F] at hF1; linarith
      have hG2_shift : 10 * (G j - 2 * G k + G l) + (shift (u j) - 2 * shift (u k) + shift (u l)) = 0 := by
        simp only [F] at hF2; linarith
      have hb1 := shift_diff_bound (u i) (u j) (u k)
      have hb2 := shift_diff_bound (u j) (u k) (u l)
      have hG1 : G i - 2 * G j + G k = 0 := by omega
      have hS1 : shift (u i) - 2 * shift (u j) + shift (u k) = 0 := by omega
      have hG2 : G j - 2 * G k + G l = 0 := by omega
      have hS2 : shift (u j) - 2 * shift (u k) + shift (u l) = 0 := by omega
      obtain ⟨hu1, hu2⟩ := shift_ap3_free (u i) (u j) (u k) hS1
      obtain ⟨_, hu3⟩ := shift_ap3_free (u j) (u k) (u l) hS2
      -- Step 2: Divide by 3 and apply the Miracle Lemma.
      let I := i / 3; let J := j / 3; let K := k / 3; let L := l / 3
      let x : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩
      let y : Fin 3 := ⟨j % 3, Nat.mod_lt _ (by decide)⟩
      let z : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by decide)⟩
      let t : Fin 3 := ⟨l % 3, Nat.mod_lt _ (by decide)⟩
      have hi : i = 3 * I + x.val := (Nat.div_add_mod i 3).symm
      have hj : j = 3 * J + y.val := (Nat.div_add_mod j 3).symm
      have hk : k = 3 * K + z.val := (Nat.div_add_mod k 3).symm
      have hl : l = 3 * L + t.val := (Nat.div_add_mod l 3).symm
      have hui : u i = morph (u I) x := by rw [hi, u_mul_add]
      have huj : u j = morph (u J) y := by rw [hj, u_mul_add]
      have huk : u k = morph (u K) z := by rw [hk, u_mul_add]
      have hul : u l = morph (u L) t := by rw [hl, u_mul_add]
      have hm1 : morph (u I) x = morph (u J) y := by rw [← hui, ← huj, hu1]
      have hm2 : morph (u J) y = morph (u K) z := by rw [← huj, ← huk, hu2]
      have hm3 : morph (u K) z = morph (u L) t := by rw [← huk, ← hul, hu3]
      have hmod3_1 : ((x.val : ℤ) - 2 * (y.val : ℤ) + (z.val : ℤ)) % 3 = 0 := by omega
      have hmod3_2 : ((y.val : ℤ) - 2 * (z.val : ℤ) + (t.val : ℤ)) % 3 = 0 := by omega
      have hGi : G i = 2 * G I + blockPrefix (u I) x := by rw [hi, G_mul_add]
      have hGj : G j = 2 * G J + blockPrefix (u J) y := by rw [hj, G_mul_add]
      have hGk : G k = 2 * G K + blockPrefix (u K) z := by rw [hk, G_mul_add]
      have hGl : G l = 2 * G L + blockPrefix (u L) t := by rw [hl, G_mul_add]
      have hmod2_1 : (blockPrefix (u I) x - blockPrefix (u K) z) % 2 = 0 := by omega
      have hmod2_2 : (blockPrefix (u J) y - blockPrefix (u L) t) % 2 = 0 := by omega
      obtain ⟨hxy, hyz, hzt, hIJ, hJK, hKL⟩ :=
        miracle (u I) (u J) (u K) (u L) x y z t hm1 hm2 hm3 hmod3_1 hmod3_2 hmod2_1 hmod2_2
      -- Step 3: Strict descent to (I, J, K, L).
      have hI1 : I + K = 2 * J := by
        have hxv : x.val = y.val := congrArg Fin.val hxy
        have hyv : y.val = z.val := congrArg Fin.val hyz
        omega
      have hI2 : J + L = 2 * K := by
        have hyv : y.val = z.val := congrArg Fin.val hyz
        have hzv : z.val = t.val := congrArg Fin.val hzt
        omega
      have hBP1 : blockPrefix (u I) x = blockPrefix (u J) y := by rw [hIJ, hxy]
      have hBP2 : blockPrefix (u J) y = blockPrefix (u K) z := by rw [hJK, hyz]
      have hBP3 : blockPrefix (u K) z = blockPrefix (u L) t := by rw [hKL, hzt]
      have hGI1 : G I + G K = 2 * G J := by linarith
      have hGI2 : G J + G L = 2 * G K := by linarith
      have hFI1 : F I + F K = 2 * F J := by
        simp only [F, hIJ, hJK]; linarith
      have hFI2 : F J + F L = 2 * F K := by
        simp only [F, hJK, hKL]; linarith
      have hxv : x.val = y.val := congrArg Fin.val hxy
      have hyv : y.val = z.val := congrArg Fin.val hyz
      have hzv : z.val = t.val := congrArg Fin.val hzt
      have hlt : I + J + K + L < s := by
        have hsum_eq : s = 3 * (I + J + K + L) + 4 * x.val := by linarith
        by_cases hzero : I + J + K + L = 0
        · have hI0 : I = 0 := by linarith
          have hJ0 : J = 0 := by linarith
          have hK0 : K = 0 := by linarith
          have hL0 : L = 0 := by linarith
          exfalso
          exact heq ⟨by linarith, by linarith, by linarith⟩
        · have hpos : 1 ≤ I + J + K + L := Nat.pos_of_ne_zero hzero
          linarith
      have heq' := ih (I + J + K + L) hlt I J K L rfl hI1 hI2 hFI1 hFI2
      exact heq ⟨by linarith, by linarith, by linarith⟩

theorem green_15_ap4 :
    ∃ K : ℝ≥0, ∃ f : ℕ → ℤ, LipschitzWith K f ∧
      IsAPOfLengthFree {((n, f n) : ℤ × ℤ) | (n : ℕ)} 4 := by
  refine ⟨13, F, F_lipschitz, ?_⟩
  intro t ht ⟨a, d, hcard, hteq⟩
  exfalso
  have hmem : ∀ r : ℕ, r < 4 → a + r • d ∈ {((n, F n) : ℤ × ℤ) | (n : ℕ)} := by
    intro r hr
    apply ht
    rw [hteq]
    exact ⟨r, by exact_mod_cast hr, rfl⟩
  obtain ⟨i, hi⟩ := hmem 0 (by decide)
  obtain ⟨j, hj⟩ := hmem 1 (by decide)
  obtain ⟨k, hk⟩ := hmem 2 (by decide)
  obtain ⟨l, hl⟩ := hmem 3 (by decide)
  have hi1 : (i : ℤ) = a.1 := by simpa using congrArg Prod.fst hi
  have hi2 : F i = a.2 := by simpa using congrArg Prod.snd hi
  have hj1 : (j : ℤ) = a.1 + d.1 := by simpa using congrArg Prod.fst hj
  have hj2 : F j = a.2 + d.2 := by simpa using congrArg Prod.snd hj
  have hk1 : (k : ℤ) = a.1 + 2 * d.1 := by simpa [two_nsmul, add_assoc] using congrArg Prod.fst hk
  have hk2 : F k = a.2 + 2 * d.2 := by simpa [two_nsmul, add_assoc] using congrArg Prod.snd hk
  have h3d : (3 : ℕ) • d = d + d + d := by
    ext <;> simp [nsmul_eq_mul] <;> ring
  have hl1 : (l : ℤ) = a.1 + 3 * d.1 := by
    have := congrArg Prod.fst hl
    rw [h3d] at this
    simp only [Prod.fst_add] at this
    linarith
  have hl2 : F l = a.2 + 3 * d.2 := by
    have := congrArg Prod.snd hl
    rw [h3d] at this
    simp only [Prod.snd_add] at this
    linarith
  have h1 : i + k = 2 * j := by omega
  have h2 : j + l = 2 * k := by omega
  have hF1 : F i + F k = 2 * F j := by linarith
  have hF2 : F j + F l = 2 * F k := by linarith
  obtain ⟨hij, _, _⟩ := F_no_4ap_aux (i + j + k + l) i j k l rfl h1 h2 hF1 hF2
  have hd1 : d.1 = 0 := by omega
  have hd2 : d.2 = 0 := by
    rw [hij] at hi2
    linarith
  have hd : d = 0 := Prod.ext hd1 hd2
  have hsub : t ⊆ {a} := by
    rw [hteq, hd]
    rintro p ⟨r, -, rfl⟩
    simp
  have hle : ENat.card t ≤ ENat.card ({a} : Set (ℤ × ℤ)) :=
    ENat.card_le_card_of_injective (Set.inclusion_injective hsub)
  have hsing : ENat.card ({a} : Set (ℤ × ℤ)) = 1 := by simp
  rw [hcard, hsing] at hle
  exact (by decide : ¬ ((4 : ℕ∞) ≤ 1)) hle

end Green15
