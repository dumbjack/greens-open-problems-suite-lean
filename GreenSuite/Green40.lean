module

public import Mathlib
public import GreenSuite.Common

@[expose] public section

open Filter Topology Fintype
open scoped ENNReal Pointwise

namespace Green40

/-- The Hamming ball of radius $r$ in $\mathbb{F}_2^n$. -/
def hammingBall (n r : ℕ) : Set (𝔽₂ n) :=
  {x | hammingNorm x ≤ r}

def hammingBallFinset (n r : ℕ) : Finset (𝔽₂ n) :=
  Finset.univ.filter (fun x => hammingNorm x ≤ r)

def IsCoveringFinset (n r : ℕ) (V : Finset (𝔽₂ n)) : Prop :=
  V + hammingBallFinset n r = Finset.univ

noncomputable def minDensityFinset (n r : ℕ) : ℝ≥0∞ :=
  ⨅ (V : Finset (𝔽₂ n)) (_ : IsCoveringFinset n r V),
    (V.card : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞)

noncomputable def f_tilde (r : ℕ) : ℝ≥0∞ :=
  liminf (fun n ↦ minDensityFinset n r) atTop

/-- $V$ is a covering subspace of $\mathbb{F}_2^n$ by $H(r)$ if $V + H(r) = \mathbb{F}_2^n$. -/
def IsCoveringSubspace (n r : ℕ) (V : Submodule (ZMod 2) (𝔽₂ n)) : Prop :=
  (V : Set (𝔽₂ n)) + hammingBall n r = Set.univ

/-- The minimal covering density over all covering subspaces for a given n and r.
    We compute in `ℝ≥0∞` (ENNReal) to gracefully handle any potential divergence. -/
noncomputable def minDensity (n r : ℕ) : ℝ≥0∞ :=
  ⨅ (V : Submodule (ZMod 2) (𝔽₂ n)) (_ : IsCoveringSubspace n r V),
    (Nat.card V : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞)

/--
Let $f(r)$ be the smallest constant such that there exists an infinite sequence of $n$'s together
with subspaces $V_n \leq \mathbb{F}_2^n$ with $V_n + H(r) = \mathbb{F}_2^n$ and
$|V_n| = \left(f(r) + o(1)\right) \frac{2^n}{|H(r)|}$.
-/
noncomputable def f (r : ℕ) : ℝ≥0∞ :=
  liminf (fun n ↦ minDensity n r) atTop

/-!
### Proof of `green_40.variants.arbitrary_subsets_sanity_f_tilde_two`

We prove $\tilde{f}(2) = 1$ in two parts:
1. **Lower bound ($\tilde{f}(2) \ge 1$)**: For every covering finset $V \subseteq \mathbb{F}_2^n$
   with $V + H(2) = \mathbb{F}_2^n$, the sphere-covering (volume) bound gives
   $2^n = |V + H(2)| \le |V| \cdot |H(2)|$, so `minDensityFinset n 2 ≥ 1` for all $n$.
2. **Upper bound ($\tilde{f}(2) \le f(2) \le 1$)**: Every linear covering subspace gives a
   covering finset of the same cardinality, so $\tilde{f}(2) \le f(2)$. Following Kohlmeyer and
   Kruer (2026), we construct a sequence of admissible binary quadratic maps `Q_r : V_r → H_r`
   with doubling exceptional codimension `c_r = 2^(r+1)` via a finite interpolation operator,
   repair their graphs into sum bases `S_r ⊆ V_r × H_r`, and extract binary linear codes of
   covering radius at most 2 with asymptotic covering density `≤ 1 + 10 * 2^(-2^r) → 1`.
-/

namespace UpperBoundFTwo

open scoped Classical NNReal

private instance factPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable local instance galoisFieldFintype (c : ℕ) : Fintype (GaloisField 2 c) :=
  Fintype.ofFinite _

private lemma card_galoisField (c : ℕ) (hc : 0 < c) :
    Fintype.card (GaloisField 2 c) = 2 ^ c := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 c hc.ne'

private lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma zmod2_neg_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    -x = x := by
  rw [← add_right_inj x, add_neg_cancel, zmod2_add_self]

/-- Any additive map between `ZMod 2`-modules is `ZMod 2`-linear. -/
private def linearMapOfAdd {M N : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup N] [Module (ZMod 2) N] (f : M → N) (hf : ∀ x y, f (x + y) = f x + f y) :
    M →ₗ[ZMod 2] N where
  toFun := f
  map_add' := hf
  map_smul' := fun a x => by
    have hf0 : f 0 = 0 := by
      have h := hf 0 0
      simpa using h.symm
    dsimp
    fin_cases a
    · change f ((0 : ZMod 2) • x) = (0 : ZMod 2) • f x
      simp [hf0]
    · change f ((1 : ZMod 2) • x) = (1 : ZMod 2) • f x
      simp

private lemma finrank_galoisField (c : ℕ) (hc : 0 < c) :
    Module.finrank (ZMod 2) (GaloisField 2 c) = c := by
  have hcard : Fintype.card (GaloisField 2 c) = 2 ^ c := card_galoisField c hc
  have hpow : Fintype.card (GaloisField 2 c) =
      (Fintype.card (ZMod 2)) ^ Module.finrank (ZMod 2) (GaloisField 2 c) :=
    Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 c)
  rw [ZMod.card, hcard] at hpow
  exact (Nat.pow_right_injective (by norm_num : 1 < 2) hpow).symm

/-- Existence of a `ZMod 2`-linear functional `λ : F → ZMod 2` with `λ 1 = 1`. -/
private lemma exists_linear_functional_one (c : ℕ) :
    ∃ l : GaloisField 2 c →ₗ[ZMod 2] ZMod 2, l 1 = 1 := by
  let emb : ZMod 2 →ₗ[ZMod 2] GaloisField 2 c := Algebra.linearMap (ZMod 2) (GaloisField 2 c)
  have hinj : Function.Injective emb := RingHom.injective (algebraMap (ZMod 2) (GaloisField 2 c))
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective emb (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨l, ?_⟩
  have h := LinearMap.congr_fun hl 1
  simpa [emb] using h

private lemma functional_algebraMap {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (l : F →ₗ[ZMod 2] ZMod 2) (hl : l 1 = 1) (a : ZMod 2) :
    l (algebraMap (ZMod 2) F a) = a := by
  fin_cases a
  · change l (algebraMap (ZMod 2) F (0 : ZMod 2)) = (0 : ZMod 2)
    simp
  · change l (algebraMap (ZMod 2) F (1 : ZMod 2)) = (1 : ZMod 2)
    simp [hl]

/-! #### Section 1: Finite Interpolation Operator -/

section Interp

variable (c m : ℕ)

private abbrev InterpSpace (c m : ℕ) := (GaloisField 2 c × Fin m) → GaloisField 2 c

private noncomputable def interpIota (h : Fin m → ZMod 2) : InterpSpace c m :=
  fun p => algebraMap (ZMod 2) (GaloisField 2 c) (h p.2)

private noncomputable def interpD (t : InterpSpace c m) : InterpSpace c m :=
  fun p => p.1 * t p + ∑ u : GaloisField 2 c, t (u, p.2)

private noncomputable def interpP (l : GaloisField 2 c →ₗ[ZMod 2] ZMod 2)
    (t : InterpSpace c m) : Fin m → ZMod 2 :=
  fun j => l (∑ s ∈ Finset.univ.erase (0 : GaloisField 2 c), t (s, j))

private lemma interpIota_add (h₁ h₂ : Fin m → ZMod 2) :
    interpIota c m (h₁ + h₂) = interpIota c m h₁ + interpIota c m h₂ := by
  ext ⟨s, j⟩
  simp [interpIota, map_add]

private lemma interpIota_zero : interpIota c m 0 = 0 := by
  ext ⟨s, j⟩
  simp [interpIota]

private lemma interpD_add (t₁ t₂ : InterpSpace c m) :
    interpD c m (t₁ + t₂) = interpD c m t₁ + interpD c m t₂ := by
  ext ⟨s, j⟩
  simp [interpD, mul_add, Finset.sum_add_distrib]
  abel

private lemma interpD_zero : interpD c m 0 = 0 := by
  ext ⟨s, j⟩
  simp [interpD]

private lemma interpP_add (l : GaloisField 2 c →ₗ[ZMod 2] ZMod 2)
    (t₁ t₂ : InterpSpace c m) :
    interpP c m l (t₁ + t₂) = interpP c m l t₁ + interpP c m l t₂ := by
  ext j
  simp [interpP, Finset.sum_add_distrib, map_add]

private lemma interpP_zero (l : GaloisField 2 c →ₗ[ZMod 2] ZMod 2) :
    interpP c m l 0 = 0 := by
  ext j
  simp [interpP]

/-- Lemma 4.1 (Interpolation): solving `(D + ρ • id) t = ι h` uniquely determines `t` and `P t`. -/
private lemma interp_solve (ρ : GaloisField 2 c) (h : Fin m → ZMod 2) (t : InterpSpace c m)
    (heq : interpD c m t + ρ • t = interpIota c m h) :
    ∀ s j, t (s, j) = if s = ρ then algebraMap (ZMod 2) (GaloisField 2 c) (h j) else 0 := by
  intro s j
  have hpoint : ∀ u : GaloisField 2 c,
      (u + ρ) * t (u, j) + ∑ v : GaloisField 2 c, t (v, j) =
        algebraMap (ZMod 2) (GaloisField 2 c) (h j) := by
    intro u
    have hu := congr_fun heq (u, j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, interpD, interpIota] at hu
    rw [add_mul, mul_comm ρ (t (u, j))]
    linear_combination hu
  have hsum : ∑ v : GaloisField 2 c, t (v, j) = algebraMap (ZMod 2) (GaloisField 2 c) (h j) := by
    have hρ := hpoint ρ
    rw [zmod2_add_self, zero_mul, zero_add] at hρ
    exact hρ
  have hzero : ∀ u : GaloisField 2 c, u ≠ ρ → t (u, j) = 0 := by
    intro u hu
    have hpu := hpoint u
    rw [hsum] at hpu
    have hmul : (u + ρ) * t (u, j) = 0 := by
      have h1 := congr_arg (· + algebraMap (ZMod 2) (GaloisField 2 c) (h j)) hpu
      rw [add_assoc, zmod2_add_self, add_zero] at h1
      exact h1
    have hne : u + ρ ≠ 0 := by
      intro h0
      apply hu
      have h1 : u = -ρ := eq_neg_of_add_eq_zero_left h0
      rw [zmod2_neg_eq] at h1
      exact h1
    exact (mul_eq_zero.mp hmul).resolve_left hne
  split_ifs with hs
  · subst hs
    have hsingle : ∑ v : GaloisField 2 c, t (v, j) = t (s, j) := by
      rw [Finset.sum_eq_single s]
      · intro v _ hv; exact hzero v hv
      · intro hs'; exact (hs' (Finset.mem_univ s)).elim
    rw [← hsingle, hsum]
  · exact hzero s hs

private lemma interp_project (l : GaloisField 2 c →ₗ[ZMod 2] ZMod 2) (hl : l 1 = 1)
    (ρ : GaloisField 2 c) (h : Fin m → ZMod 2) (t : InterpSpace c m)
    (heq : interpD c m t + ρ • t = interpIota c m h) :
    interpP c m l t = if ρ = 0 then 0 else h := by
  have ht := interp_solve c m ρ h t heq
  ext j
  simp only [interpP]
  split_ifs with hρ
  · subst hρ
    have hsum0 : ∑ s ∈ Finset.univ.erase (0 : GaloisField 2 c), t (s, j) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      simp [ht s j, (Finset.mem_erase.mp hs).1]
    simp [hsum0]
  · have hsum : ∑ s ∈ Finset.univ.erase (0 : GaloisField 2 c), t (s, j) =
        algebraMap (ZMod 2) (GaloisField 2 c) (h j) := by
      rw [Finset.sum_eq_single ρ]
      · simp [ht ρ j]
      · intro s _ hs; simp [ht s j, hs]
      · intro hmem; exact (hmem (Finset.mem_erase.mpr ⟨hρ, Finset.mem_univ ρ⟩)).elim
    rw [hsum, functional_algebraMap l hl (h j)]

private lemma interp_injective (ρ : GaloisField 2 c) (t : InterpSpace c m)
    (heq : interpD c m t + ρ • t = 0) : t = 0 := by
  have heq' : interpD c m t + ρ • t = interpIota c m 0 := by
    rwa [interpIota_zero]
  have ht := interp_solve c m ρ 0 t heq'
  ext ⟨s, j⟩
  simpa using ht s j

end Interp

/-! #### Section 2: Admissible Quadratic Maps and Doubling -/

private def polar {V H : Type*} [AddCommGroup V] [AddCommGroup H] (Q : V → H) (x y : V) : H :=
  Q (x + y) + Q x + Q y

private structure Model (n c : ℕ) where
  hc : 0 < c
  hcn : c ≤ n
  Q : GaloisField 2 c × 𝔽₂ (n - c) → 𝔽₂ (n - 1)
  Q_zero_fst : ∀ z, Q (0, z) = 0
  polar_add_left : ∀ x₁ x₂ y, polar Q (x₁ + x₂) y = polar Q x₁ y + polar Q x₂ y
  kernel_eq : ∀ (a : GaloisField 2 c) (z : 𝔽₂ (n - c)), a ≠ 0 →
    ∀ u, polar Q (a, z) u = 0 → u = 0 ∨ u = (a, z)

private lemma polar_comm {V H : Type*} [AddCommGroup V] [AddCommGroup H] (Q : V → H) (x y : V) :
    polar Q x y = polar Q y x := by
  simp only [polar, add_comm x y]
  abel

private lemma polar_add_right {n c : ℕ} (M : Model n c)
    (x y₁ y₂ : GaloisField 2 c × 𝔽₂ (n - c)) :
    polar M.Q x (y₁ + y₂) = polar M.Q x y₁ + polar M.Q x y₂ := by
  rw [polar_comm, M.polar_add_left, polar_comm M.Q y₁ x, polar_comm M.Q y₂ x]

private lemma polar_zero_right {n c : ℕ} (M : Model n c)
    (x : GaloisField 2 c × 𝔽₂ (n - c)) : polar M.Q x 0 = 0 := by
  have h : polar M.Q x (0 + 0) = polar M.Q x 0 + polar M.Q x 0 := polar_add_right M x 0 0
  simpa using h.symm

private lemma polar_self {n c : ℕ} (M : Model n c)
    (x : GaloisField 2 c × 𝔽₂ (n - c)) : polar M.Q x x = 0 := by
  simp only [polar, zmod2_add_self, show M.Q 0 = 0 from M.Q_zero_fst 0, zero_add]

private lemma polar_zero_fst {n c : ℕ} (M : Model n c) (z₁ z₂ : 𝔽₂ (n - c)) :
    polar M.Q (0, z₁) (0, z₂) = 0 := by
  simp [polar, M.Q_zero_fst]

/-- Seed admissible quadratic map with parameters `(n, c) = (1, 1)`. -/
private noncomputable def seedModel : Model 1 1 where
  hc := Nat.zero_lt_one
  hcn := le_rfl
  Q := fun _ => 0
  Q_zero_fst := fun _ => rfl
  polar_add_left := fun _ _ _ => by simp [polar]
  kernel_eq := fun a z ha u _ => by
    have hcard : Fintype.card (GaloisField 2 1) = 2 := by
      simpa using card_galoisField 1 Nat.zero_lt_one
    have h2 : ∀ x : GaloisField 2 1, x = 0 ∨ x = a := by
      intro x
      by_contra hne
      push Not at hne
      have hcard3 : 3 ≤ Fintype.card (GaloisField 2 1) := by
        have hsub : ({0, a, x} : Finset (GaloisField 2 1)).card ≤ Fintype.card (GaloisField 2 1) :=
          Finset.card_le_univ _
        have h3 : ({0, a, x} : Finset (GaloisField 2 1)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne.2.symm]
          · simp [ha.symm, hne.1.symm]
        omega
      omega
    have hz : ∀ w : 𝔽₂ (1 - 1), w = 0 := fun w => funext fun i => Fin.elim0 i
    rcases h2 u.1 with hu1 | hu1
    · left; exact Prod.ext hu1 (hz u.2)
    · right; exact Prod.ext hu1 (by rw [hz u.2, hz z])

/-- Next dimension in the Kohlmeyer–Kruer doubling recurrence. -/
private def nextDim (n c : ℕ) : ℕ := n + c + c * 2 ^ c * (n - 1)

private noncomputable def stepQRaw {n c : ℕ} (M : Model n c)
    (l : GaloisField 2 c →ₗ[ZMod 2] ZMod 2)
    (x : (GaloisField 2 c × GaloisField 2 c) × (𝔽₂ (n - c) × InterpSpace c (n - 1))) :
    GaloisField 2 c × 𝔽₂ (n - 1) × InterpSpace c (n - 1) :=
  (x.1.1 * x.1.2,
   M.Q (x.1.1, x.2.1) + M.Q (x.1.2, x.2.1) + interpP c (n - 1) l (x.1.2 • x.2.2),
   x.1.1 • x.2.2 + interpD c (n - 1) (x.1.2 • x.2.2) + interpIota c (n - 1) (M.Q (x.1.2, x.2.1)))

private lemma stepQRaw_zero {n c : ℕ} (M : Model n c) (l : GaloisField 2 c →ₗ[ZMod 2] ZMod 2)
    (p : 𝔽₂ (n - c) × InterpSpace c (n - 1)) :
    stepQRaw M l ((0, 0), p) = 0 := by
  rcases p with ⟨z, t⟩
  simp only [stepQRaw, zero_mul, M.Q_zero_fst, zero_smul, interpP_zero, interpD_zero,
    interpIota_zero, add_zero]
  rfl

private lemma stepQRaw_polar {n c : ℕ} (M : Model n c) (l : GaloisField 2 c →ₗ[ZMod 2] ZMod 2)
    (a b u v : GaloisField 2 c) (z₀ z₁ : 𝔽₂ (n - c)) (t₀ t₁ : InterpSpace c (n - 1)) :
    polar (stepQRaw M l) ((a, b), (z₀, t₀)) ((u, v), (z₁, t₁)) =
      (a * v + b * u,
       polar M.Q (a, z₀) (u, z₁) + polar M.Q (b, z₀) (v, z₁) +
         interpP c (n - 1) l (b • t₁ + v • t₀),
       a • t₁ + u • t₀ + interpD c (n - 1) (b • t₁ + v • t₀) +
         interpIota c (n - 1) (polar M.Q (b, z₀) (v, z₁))) := by
  have h1 : (a + u) * (b + v) + a * b + u * v = a * v + b * u := by
    have hsub : (a + u) * (b + v) + a * b + u * v =
        (a * b + a * b) + (u * v + u * v) + (a * v + b * u) := by ring
    rw [hsub, zmod2_add_self, zmod2_add_self, zero_add, zero_add]
  have hsmul : (b + v) • (t₀ + t₁) = b • t₀ + b • t₁ + v • t₀ + v • t₁ := by
    rw [add_smul, smul_add, smul_add]; abel
  have h2 : M.Q (a + u, z₀ + z₁) + M.Q (b + v, z₀ + z₁) +
        interpP c (n - 1) l ((b + v) • (t₀ + t₁)) +
      (M.Q (a, z₀) + M.Q (b, z₀) + interpP c (n - 1) l (b • t₀)) +
      (M.Q (u, z₁) + M.Q (v, z₁) + interpP c (n - 1) l (v • t₁)) =
      polar M.Q (a, z₀) (u, z₁) + polar M.Q (b, z₀) (v, z₁) +
        interpP c (n - 1) l (b • t₁ + v • t₀) := by
    rw [hsmul]
    simp only [interpP_add, polar, Prod.mk_add_mk]
    have hP1 : interpP c (n - 1) l (b • t₀) + interpP c (n - 1) l (b • t₀) = 0 := zmod2_add_self _
    have hP2 : interpP c (n - 1) l (v • t₁) + interpP c (n - 1) l (v • t₁) = 0 := zmod2_add_self _
    calc
      M.Q (a + u, z₀ + z₁) + M.Q (b + v, z₀ + z₁) +
            (interpP c (n - 1) l (b • t₀) + interpP c (n - 1) l (b • t₁) +
              interpP c (n - 1) l (v • t₀) + interpP c (n - 1) l (v • t₁)) +
          (M.Q (a, z₀) + M.Q (b, z₀) + interpP c (n - 1) l (b • t₀)) +
          (M.Q (u, z₁) + M.Q (v, z₁) + interpP c (n - 1) l (v • t₁))
          = (M.Q (a + u, z₀ + z₁) + M.Q (a, z₀) + M.Q (u, z₁)) +
            (M.Q (b + v, z₀ + z₁) + M.Q (b, z₀) + M.Q (v, z₁)) +
            (interpP c (n - 1) l (b • t₁) + interpP c (n - 1) l (v • t₀)) +
            (interpP c (n - 1) l (b • t₀) + interpP c (n - 1) l (b • t₀)) +
            (interpP c (n - 1) l (v • t₁) + interpP c (n - 1) l (v • t₁)) := by abel
      _ = (M.Q (a + u, z₀ + z₁) + M.Q (a, z₀) + M.Q (u, z₁)) +
            (M.Q (b + v, z₀ + z₁) + M.Q (b, z₀) + M.Q (v, z₁)) +
            (interpP c (n - 1) l (b • t₁) + interpP c (n - 1) l (v • t₀)) := by
          rw [hP1, hP2, add_zero, add_zero]
  have h3 : (a + u) • (t₀ + t₁) + interpD c (n - 1) ((b + v) • (t₀ + t₁)) +
        interpIota c (n - 1) (M.Q (b + v, z₀ + z₁)) +
      (a • t₀ + interpD c (n - 1) (b • t₀) + interpIota c (n - 1) (M.Q (b, z₀))) +
      (u • t₁ + interpD c (n - 1) (v • t₁) + interpIota c (n - 1) (M.Q (v, z₁))) =
      a • t₁ + u • t₀ + interpD c (n - 1) (b • t₁ + v • t₀) +
        interpIota c (n - 1) (polar M.Q (b, z₀) (v, z₁)) := by
    have hsmulA : (a + u) • (t₀ + t₁) = a • t₀ + a • t₁ + u • t₀ + u • t₁ := by
      rw [add_smul, smul_add, smul_add]; abel
    rw [hsmulA, hsmul]
    simp only [interpD_add, interpIota_add, polar, Prod.mk_add_mk]
    have hA1 : a • t₀ + a • t₀ = 0 := zmod2_add_self _
    have hA2 : u • t₁ + u • t₁ = 0 := zmod2_add_self _
    have hD1 : interpD c (n - 1) (b • t₀) + interpD c (n - 1) (b • t₀) = 0 := zmod2_add_self _
    have hD2 : interpD c (n - 1) (v • t₁) + interpD c (n - 1) (v • t₁) = 0 := zmod2_add_self _
    calc
      a • t₀ + a • t₁ + u • t₀ + u • t₁ +
            (interpD c (n - 1) (b • t₀) + interpD c (n - 1) (b • t₁) +
              interpD c (n - 1) (v • t₀) + interpD c (n - 1) (v • t₁)) +
            interpIota c (n - 1) (M.Q (b + v, z₀ + z₁)) +
          (a • t₀ + interpD c (n - 1) (b • t₀) + interpIota c (n - 1) (M.Q (b, z₀))) +
          (u • t₁ + interpD c (n - 1) (v • t₁) + interpIota c (n - 1) (M.Q (v, z₁)))
          = a • t₁ + u • t₀ +
            (interpD c (n - 1) (b • t₁) + interpD c (n - 1) (v • t₀)) +
            (interpIota c (n - 1) (M.Q (b + v, z₀ + z₁)) +
              interpIota c (n - 1) (M.Q (b, z₀)) +
              interpIota c (n - 1) (M.Q (v, z₁))) +
            (a • t₀ + a • t₀) + (u • t₁ + u • t₁) +
            (interpD c (n - 1) (b • t₀) + interpD c (n - 1) (b • t₀)) +
            (interpD c (n - 1) (v • t₁) + interpD c (n - 1) (v • t₁)) := by abel
      _ = a • t₁ + u • t₀ +
            (interpD c (n - 1) (b • t₁) + interpD c (n - 1) (v • t₀)) +
            (interpIota c (n - 1) (M.Q (b + v, z₀ + z₁)) +
              interpIota c (n - 1) (M.Q (b, z₀)) +
              interpIota c (n - 1) (M.Q (v, z₁))) := by
          rw [hA1, hA2, hD1, hD2, add_zero, add_zero, add_zero, add_zero]
  simp only [polar, stepQRaw, Prod.mk_add_mk]
  exact Prod.ext h1 (Prod.ext h2 h3)

private lemma stepQRaw_polar_add {n c : ℕ} (M : Model n c)
    (l : GaloisField 2 c →ₗ[ZMod 2] ZMod 2)
    (x₁ x₂ y : (GaloisField 2 c × GaloisField 2 c) × (𝔽₂ (n - c) × InterpSpace c (n - 1))) :
    polar (stepQRaw M l) (x₁ + x₂) y = polar (stepQRaw M l) x₁ y + polar (stepQRaw M l) x₂ y := by
  rcases x₁ with ⟨⟨a₁, b₁⟩, ⟨z₁, t₁⟩⟩
  rcases x₂ with ⟨⟨a₂, b₂⟩, ⟨z₂, t₂⟩⟩
  rcases y with ⟨⟨u, v⟩, ⟨w, s⟩⟩
  simp only [Prod.mk_add_mk, stepQRaw_polar]
  have hR : (b₁ + b₂) • s + v • (t₁ + t₂) = (b₁ • s + v • t₁) + (b₂ • s + v • t₂) := by
    rw [add_smul, smul_add, add_add_add_comm]
  have hA : (a₁ + a₂) • s + u • (t₁ + t₂) = (a₁ • s + u • t₁) + (a₂ • s + u • t₂) := by
    rw [add_smul, smul_add, add_add_add_comm]
  refine Prod.ext (by ring) (Prod.ext ?_ ?_)
  · have hM1 : polar M.Q (a₁ + a₂, z₁ + z₂) (u, w) =
        polar M.Q (a₁, z₁) (u, w) + polar M.Q (a₂, z₂) (u, w) :=
      M.polar_add_left (a₁, z₁) (a₂, z₂) (u, w)
    have hM2 : polar M.Q (b₁ + b₂, z₁ + z₂) (v, w) =
        polar M.Q (b₁, z₁) (v, w) + polar M.Q (b₂, z₂) (v, w) :=
      M.polar_add_left (b₁, z₁) (b₂, z₂) (v, w)
    rw [hM1, hM2, hR, interpP_add]
    abel_nf
  · have hM2 : polar M.Q (b₁ + b₂, z₁ + z₂) (v, w) =
        polar M.Q (b₁, z₁) (v, w) + polar M.Q (b₂, z₂) (v, w) :=
      M.polar_add_left (b₁, z₁) (b₂, z₂) (v, w)
    rw [hM2, hA, hR, interpD_add, interpIota_add]
    abel_nf

private lemma stepQRaw_ker {n c : ℕ} (M : Model n c)
    (l : GaloisField 2 c →ₗ[ZMod 2] ZMod 2) (hl : l 1 = 1)
    (ab : GaloisField 2 c × GaloisField 2 c) (zt : 𝔽₂ (n - c) × InterpSpace c (n - 1))
    (hab : ab ≠ 0)
    (U : (GaloisField 2 c × GaloisField 2 c) × (𝔽₂ (n - c) × InterpSpace c (n - 1)))
    (h0 : polar (stepQRaw M l) (ab, zt) U = 0) :
    U = 0 ∨ U = (ab, zt) := by
  rcases ab with ⟨a, b⟩
  rcases zt with ⟨z₀, t₀⟩
  rcases U with ⟨⟨u, v⟩, ⟨z₁, t₁⟩⟩
  rw [stepQRaw_polar] at h0
  have h18 : a * v + b * u = 0 := congr_arg Prod.fst h0
  have h19 : polar M.Q (a, z₀) (u, z₁) + polar M.Q (b, z₀) (v, z₁) +
      interpP c (n - 1) l (b • t₁ + v • t₀) = 0 :=
    congr_arg (fun p => p.2.1) h0
  have h20 : a • t₁ + u • t₀ + interpD c (n - 1) (b • t₁ + v • t₀) +
      interpIota c (n - 1) (polar M.Q (b, z₀) (v, z₁)) = 0 :=
    congr_arg (fun p => p.2.2) h0
  set X := polar M.Q (a, z₀) (u, z₁)
  set Y := polar M.Q (b, z₀) (v, z₁)
  set R := b • t₁ + v • t₀
  by_cases ha : a ≠ 0
  · by_cases hb : b ≠ 0
    · let ρ : GaloisField 2 c := a / b
      have hρ : ρ ≠ 0 := div_ne_zero ha hb
      have hu_eq : u = ρ * v := by
        have h1 : b * u = a * v := by
          have := eq_neg_of_add_eq_zero_right h18
          rwa [zmod2_neg_eq] at this
        rw [show ρ * v = b⁻¹ * (a * v) by simp [ρ, div_eq_mul_inv]; ring, ← h1,
          inv_mul_cancel_left₀ hb]
      have ha_eq : a = ρ * b := (div_mul_cancel₀ a hb).symm
      have hρR : a • t₁ + u • t₀ = ρ • R := by
        rw [ha_eq, hu_eq, smul_add, mul_smul, mul_smul]
      have hDR : interpD c (n - 1) R + ρ • R = interpIota c (n - 1) Y := by
        have h20' : interpD c (n - 1) R + ρ • R + interpIota c (n - 1) Y = 0 := by
          rw [← hρR]
          calc
            interpD c (n - 1) R + (a • t₁ + u • t₀) + interpIota c (n - 1) Y
                = a • t₁ + u • t₀ + interpD c (n - 1) R + interpIota c (n - 1) Y := by abel
            _ = 0 := h20
        have := eq_neg_of_add_eq_zero_left h20'
        rwa [zmod2_neg_eq] at this
      have hPR : interpP c (n - 1) l R = Y := by
        have hP := interp_project c (n - 1) l hl ρ Y R hDR
        simpa [hρ] using hP
      have hX0 : X = 0 := by
        rw [hPR] at h19
        simpa [add_assoc, zmod2_add_self] using h19
      rcases M.kernel_eq a z₀ ha (u, z₁) hX0 with huz | huz
      · have hu0 : u = 0 := congr_arg Prod.fst huz
        have hz10 : z₁ = 0 := congr_arg Prod.snd huz
        have hv0 : v = 0 := by
          rw [hu0, mul_zero, add_zero] at h18
          exact (mul_eq_zero.mp h18).resolve_left ha
        have hY0 : Y = 0 := by
          simp only [Y, hv0, hz10]
          exact polar_zero_right M (b, z₀)
        have hR0 : R = 0 := by
          rw [hY0, interpIota_zero] at hDR
          exact interp_injective c (n - 1) ρ R hDR
        have ht10 : t₁ = 0 := by
          have hbt1 : b • t₁ = 0 := by simpa [R, hv0] using hR0
          exact (smul_eq_zero.mp hbt1).resolve_left hb
        left; simp [hu0, hv0, hz10, ht10]
      · have hua : u = a := congr_arg Prod.fst huz
        have hz1 : z₁ = z₀ := congr_arg Prod.snd huz
        have hvb : v = b := by
          rw [hua] at h18
          have h1 : a * (v + b) = 0 := by
            calc a * (v + b) = a * v + b * a := by ring
            _ = 0 := h18
          have h2 := (mul_eq_zero.mp h1).resolve_left ha
          have := eq_neg_of_add_eq_zero_left h2
          rwa [zmod2_neg_eq] at this
        have hY0 : Y = 0 := by
          simp only [Y, hvb, hz1]
          exact polar_self M (b, z₀)
        have hR0 : R = 0 := by
          rw [hY0, interpIota_zero] at hDR
          exact interp_injective c (n - 1) ρ R hDR
        have ht1 : t₁ = t₀ := by
          have hbt : b • (t₁ + t₀) = 0 := by
            rw [smul_add]; simpa [R, hvb] using hR0
          have h2 := (smul_eq_zero.mp hbt).resolve_left hb
          have := eq_neg_of_add_eq_zero_left h2
          rwa [zmod2_neg_eq] at this
        right; simp [hua, hvb, hz1, ht1]
    · push Not at hb
      subst hb
      have hv0 : v = 0 := by
        simp only [zero_mul, add_zero] at h18
        exact (mul_eq_zero.mp h18).resolve_left ha
      have hY0 : Y = 0 := by
        simp only [Y, hv0]
        exact polar_zero_fst M z₀ z₁
      have hR0 : R = 0 := by simp [R, hv0]
      have hP0 : interpP c (n - 1) l R = 0 := by rw [hR0, interpP_zero]
      have hX0 : X = 0 := by simpa [hY0, hP0] using h19
      have hD0 : interpD c (n - 1) R = 0 := by rw [hR0, interpD_zero]
      have hι0 : interpIota c (n - 1) Y = 0 := by rw [hY0, interpIota_zero]
      have hat : a • t₁ + u • t₀ = 0 := by simpa [hD0, hι0] using h20
      rcases M.kernel_eq a z₀ ha (u, z₁) hX0 with huz | huz
      · have hu0 : u = 0 := congr_arg Prod.fst huz
        have hz10 : z₁ = 0 := congr_arg Prod.snd huz
        have ht10 : t₁ = 0 := by
          rw [hu0, zero_smul, add_zero] at hat
          exact (smul_eq_zero.mp hat).resolve_left ha
        left; simp [hu0, hv0, hz10, ht10]
      · have hua : u = a := congr_arg Prod.fst huz
        have hz1 : z₁ = z₀ := congr_arg Prod.snd huz
        have ht1 : t₁ = t₀ := by
          rw [hua, ← smul_add] at hat
          have h2 := (smul_eq_zero.mp hat).resolve_left ha
          have := eq_neg_of_add_eq_zero_left h2
          rwa [zmod2_neg_eq] at this
        right; simp [hua, hv0, hz1, ht1]
  · push Not at ha
    subst ha
    have hb : b ≠ 0 := by
      intro hb0; exact hab (Prod.ext rfl hb0)
    have hu0 : u = 0 := by
      simp only [zero_mul, zero_add] at h18
      exact (mul_eq_zero.mp h18).resolve_left hb
    have hX0 : X = 0 := by
      simp only [X, hu0]
      exact polar_zero_fst M z₀ z₁
    have hDR : interpD c (n - 1) R + (0 : GaloisField 2 c) • R = interpIota c (n - 1) Y := by
      have h20' : interpD c (n - 1) R + interpIota c (n - 1) Y = 0 := by simpa [hu0] using h20
      have := eq_neg_of_add_eq_zero_left h20'
      rw [zmod2_neg_eq] at this
      simpa using this
    have hPR : interpP c (n - 1) l R = 0 := by
      have hP := interp_project c (n - 1) l hl 0 Y R hDR
      simpa using hP
    have hY0 : Y = 0 := by simpa [hX0, hPR] using h19
    have hR0 : R = 0 := by
      rw [hY0, interpIota_zero] at hDR
      exact interp_injective c (n - 1) 0 R hDR
    rcases M.kernel_eq b z₀ hb (v, z₁) hY0 with hvz | hvz
    · have hv0 : v = 0 := congr_arg Prod.fst hvz
      have hz10 : z₁ = 0 := congr_arg Prod.snd hvz
      have ht10 : t₁ = 0 := by
        have hbt1 : b • t₁ = 0 := by simpa [R, hv0] using hR0
        exact (smul_eq_zero.mp hbt1).resolve_left hb
      left; simp [hu0, hv0, hz10, ht10]
    · have hvb : v = b := congr_arg Prod.fst hvz
      have hz1 : z₁ = z₀ := congr_arg Prod.snd hvz
      have ht1 : t₁ = t₀ := by
        have hbt : b • (t₁ + t₀) = 0 := by
          rw [smul_add]; simpa [R, hvb] using hR0
        have h2 := (smul_eq_zero.mp hbt).resolve_left hb
        have := eq_neg_of_add_eq_zero_left h2
        rwa [zmod2_neg_eq] at this
      right; simp [hu0, hvb, hz1, ht1]

/-- Proposition 5.1 (Doubling): an admissible map with `(n, c)` yields one with `(nextDim n c, 2*c)`. -/
private noncomputable def Model.step {n c : ℕ} (M : Model n c) : Model (nextDim n c) (2 * c) := by
  let F := GaloisField 2 c
  let K := 𝔽₂ (n - c)
  let H := 𝔽₂ (n - 1)
  let Z := InterpSpace c (n - 1)
  let l : F →ₗ[ZMod 2] ZMod 2 := (exists_linear_functional_one c).choose
  have hl : l 1 = 1 := (exists_linear_functional_one c).choose_spec
  have hc2 : 0 < 2 * c := by have := M.hc; omega
  have hcn2 : 2 * c ≤ nextDim n c := by
    have := M.hc; have := M.hcn; unfold nextDim; omega
  have hfin_F : Module.finrank (ZMod 2) F = c := finrank_galoisField c M.hc
  have hfin_F2 : Module.finrank (ZMod 2) (GaloisField 2 (2 * c)) = 2 * c :=
    finrank_galoisField (2 * c) hc2
  have hfin_Z : Module.finrank (ZMod 2) Z = c * 2 ^ c * (n - 1) := by
    have h1 : Module.finrank (ZMod 2) Z =
        Fintype.card (F × Fin (n - 1)) * Module.finrank (ZMod 2) F := by
      simpa [Z, InterpSpace, F] using
        (Module.finrank_pi_fintype (R := ZMod 2) (M := fun _ : F × Fin (n - 1) => F))
    rw [h1, Fintype.card_prod, Fintype.card_fin, card_galoisField c M.hc, hfin_F]
    ring
  have heq_FF : Module.finrank (ZMod 2) (GaloisField 2 (2 * c)) =
      Module.finrank (ZMod 2) (F × F) := by
    rw [hfin_F2, Module.finrank_prod, hfin_F]; omega
  have heq_KZ : Module.finrank (ZMod 2) (𝔽₂ (nextDim n c - 2 * c)) =
      Module.finrank (ZMod 2) (K × Z) := by
    rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
      Fintype.card_fin, hfin_Z]
    have := M.hc; have := M.hcn; unfold nextDim; omega
  have heq_FHZ : Module.finrank (ZMod 2) (F × H × Z) =
      Module.finrank (ZMod 2) (𝔽₂ (nextDim n c - 1)) := by
    rw [Module.finrank_prod, Module.finrank_prod, hfin_F, Module.finrank_pi, Fintype.card_fin,
      hfin_Z, Module.finrank_pi, Fintype.card_fin]
    have := M.hc; have := M.hcn; unfold nextDim; omega
  let eF : GaloisField 2 (2 * c) ≃ₗ[ZMod 2] (F × F) := LinearEquiv.ofFinrankEq _ _ heq_FF
  let eK : 𝔽₂ (nextDim n c - 2 * c) ≃ₗ[ZMod 2] (K × Z) := LinearEquiv.ofFinrankEq _ _ heq_KZ
  let eH : (F × H × Z) ≃ₗ[ZMod 2] 𝔽₂ (nextDim n c - 1) := LinearEquiv.ofFinrankEq _ _ heq_FHZ
  let eV : (GaloisField 2 (2 * c) × 𝔽₂ (nextDim n c - 2 * c)) ≃ₗ[ZMod 2] ((F × F) × (K × Z)) :=
    eF.prodCongr eK
  refine
    { hc := hc2
      hcn := hcn2
      Q := fun x => eH (stepQRaw M l (eV x))
      Q_zero_fst := fun z => by
        change eH (stepQRaw M l (eF 0, eK z)) = 0
        rw [map_zero]
        change eH (stepQRaw M l ((0, 0), eK z)) = 0
        rw [stepQRaw_zero, map_zero]
      polar_add_left := fun x₁ x₂ y => by
        have hpe : ∀ u v, polar (fun x => eH (stepQRaw M l (eV x))) u v =
            eH (polar (stepQRaw M l) (eV u) (eV v)) :=
          fun u v => by simp only [polar, map_add]
        rw [hpe, hpe, hpe, map_add, stepQRaw_polar_add, map_add]
      kernel_eq := fun a z ha u hu => by
        have hpe : eH (polar (stepQRaw M l) (eV (a, z)) (eV u)) = 0 := by
          simpa only [polar, map_add] using hu
        have hraw0 : polar (stepQRaw M l) (eV (a, z)) (eV u) = 0 :=
          eH.injective (by simpa using hpe)
        have ha' : eF a ≠ 0 := fun h0 => ha (eF.injective (by simpa using h0))
        rcases stepQRaw_ker M l hl (eF a) (eK z) ha' (eV u) hraw0 with h0 | h1
        · left; exact eV.injective (by simpa using h0)
        · right; exact eV.injective h1 }

/-- Sequence of dimensions `n_r` starting from `(n_0, c_0) = (2, 2)`. -/
private def dimSeq : ℕ → ℕ
  | 0 => nextDim 1 1
  | r + 1 => nextDim (dimSeq r) (2 ^ (r + 1))

private noncomputable def modelSeq : (r : ℕ) → Model (dimSeq r) (2 ^ (r + 1))
  | 0 => seedModel.step
  | r + 1 => by
      have heq : 2 * 2 ^ (r + 1) = 2 ^ (r + 2) := by ring
      exact heq ▸ (modelSeq r).step

private lemma dimSeq_ge (r : ℕ) : 2 ^ (r + 1) ≤ dimSeq r :=
  (modelSeq r).hcn

/-! #### Section 3: Graph Repair into a Sum Basis -/

/-- Helper: for any finite `ZMod 2`-linear map, `|range L| * |ker L| = |V|`. -/
private lemma card_range_mul_card_ker {V H : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [AddCommGroup H] [Module (ZMod 2) H] [Fintype H] (L : V →ₗ[ZMod 2] H) :
    Nat.card (LinearMap.range L) * Nat.card (LinearMap.ker L) = Nat.card V := by
  have h1 : Module.finrank (ZMod 2) (LinearMap.range L) +
      Module.finrank (ZMod 2) (LinearMap.ker L) = Module.finrank (ZMod 2) V :=
    LinearMap.finrank_range_add_finrank_ker L
  have hR : Nat.card (LinearMap.range L) = 2 ^ Module.finrank (ZMod 2) (LinearMap.range L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hK : Nat.card (LinearMap.ker L) = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hV : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rw [hR, hK, hV, ← pow_add, h1]

/-- Lemma 3.2: For `a ≠ 0`, `B_Q (a, z)` is surjective onto `H`. -/
private lemma Model.polar_surjective {n c : ℕ} (M : Model n c)
    (a : GaloisField 2 c) (z : 𝔽₂ (n - c)) (ha : a ≠ 0) :
    Function.Surjective (fun u => polar M.Q (a, z) u) := by
  let V := GaloisField 2 c × 𝔽₂ (n - c)
  let H := 𝔽₂ (n - 1)
  let L : V →ₗ[ZMod 2] H := linearMapOfAdd (fun u => polar M.Q (a, z) u) (polar_add_right M (a, z))
  have hker_card : Nat.card (LinearMap.ker L) = 2 := by
    have hset : (LinearMap.ker L : Set V) = {0, (a, z)} := by
      ext u
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact M.kernel_eq a z ha u
      · rintro (rfl | rfl)
        · exact polar_zero_right M (a, z)
        · exact polar_self M (a, z)
    have hne : (0 : V) ≠ (a, z) := fun h => ha (congr_arg Prod.fst h).symm
    change Nat.card (LinearMap.ker L : Set V) = 2
    rw [hset, Nat.card_eq_fintype_card, ← Set.toFinset_card]
    simp [Finset.card_insert_of_notMem, hne]
  have hV_card : Nat.card V = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, card_galoisField c M.hc,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, ← pow_add]
    have := M.hcn; congr 1; omega
  have hH_card : Nat.card H = 2 ^ (n - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ZMod.card]
  have hprod : Nat.card (LinearMap.range L) * Nat.card (LinearMap.ker L) = Nat.card V :=
    card_range_mul_card_ker L
  have hrange_card : Nat.card (LinearMap.range L) = Nat.card H := by
    rw [hker_card, hV_card] at hprod
    have hn1 : 1 ≤ n := le_trans M.hc M.hcn
    have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hn1]
    rw [hH_card]
    omega
  intro h
  have htop : (LinearMap.range L : Set H) = Set.univ := by
    have hfin : (LinearMap.range L : Set H).toFinset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      apply le_of_eq
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← hrange_card, Set.toFinset_card,
        Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.refl _)
    simpa [Set.toFinset_eq_univ] using hfin
  have hmem : h ∈ LinearMap.range L := by
    rw [← SetLike.mem_coe, htop]; trivial
  exact hmem

/-- Proposition 6.1 (Graph repair): from `Model n (2 * p)` we obtain a sum basis `S` of `G = V × H`. -/
private lemma Model.exists_sum_basis {n p : ℕ} (hp : 1 ≤ p) (M : Model n (2 * p)) :
    ∃ (S : Finset ((GaloisField 2 (2 * p) × 𝔽₂ (n - 2 * p)) × 𝔽₂ (n - 1))),
      (∀ g, ∃ x ∈ S, ∃ y ∈ S, x + y = g) ∧
      2 ^ n ≤ S.card ∧ S.card ≤ 2 ^ n + 2 ^ (n - p + 1) := by
  let F := GaloisField 2 (2 * p)
  let K := 𝔽₂ (n - 2 * p)
  let H := 𝔽₂ (n - 1)
  let V := F × K
  let G := V × H
  let Γ : Finset G := Finset.univ.image (fun x : V => (x, M.Q x))
  have hΓ_card : Γ.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ (fun x y h => congr_arg Prod.fst h), Finset.card_univ,
      Fintype.card_prod, card_galoisField (2 * p) M.hc, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ZMod.card, ← pow_add]
    have := M.hcn; congr 1; omega
  have hdim_KH : Module.finrank (ZMod 2) (K × H) =
      Module.finrank (ZMod 2) (𝔽₂ (n - p) × 𝔽₂ (n - p - 1)) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    have := M.hcn; omega
  let eJ : (𝔽₂ (n - p) × 𝔽₂ (n - p - 1)) ≃ₗ[ZMod 2] (K × H) :=
    LinearEquiv.ofFinrankEq _ _ hdim_KH.symm
  let embJ : (K × H) → G := fun ⟨z, h⟩ => ((0, z), h)
  let A : Finset G := Finset.univ.image (fun a : 𝔽₂ (n - p) => embJ (eJ (a, 0)))
  let B : Finset G := Finset.univ.image (fun b : 𝔽₂ (n - p - 1) => embJ (eJ (0, b)))
  let S : Finset G := Γ ∪ A ∪ B
  refine ⟨S, ?_, ?_, ?_⟩
  · rintro ⟨⟨a, z⟩, h⟩
    by_cases ha : a ≠ 0
    · obtain ⟨x, hx⟩ := M.polar_surjective a z ha (h + M.Q (a, z))
      refine ⟨(x, M.Q x), Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)),
        ((a, z) + x, M.Q ((a, z) + x)), Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(a, z) + x, Finset.mem_univ _, rfl⟩)), ?_⟩
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · change x.1 + (a + x.1) = a
        rw [add_left_comm, zmod2_add_self, add_zero]
      · change x.2 + (z + x.2) = z
        rw [add_left_comm, zmod2_add_self, add_zero]
      · change M.Q x + M.Q ((a, z) + x) = h
        have h1 : M.Q ((a, z) + x) + M.Q (a, z) + M.Q x = h + M.Q (a, z) := hx
        have h2 := congr_arg (· + M.Q (a, z)) h1
        rw [add_assoc h, zmod2_add_self, add_zero] at h2
        calc
          M.Q x + M.Q ((a, z) + x)
              = M.Q ((a, z) + x) + M.Q x + (M.Q (a, z) + M.Q (a, z)) := by
                rw [zmod2_add_self, add_zero, add_comm]
          _ = M.Q ((a, z) + x) + M.Q (a, z) + M.Q x + M.Q (a, z) := by abel
          _ = h := h2
    · push Not at ha
      subst ha
      obtain ⟨ab, hab⟩ := eJ.surjective (z, h)
      refine ⟨embJ (eJ (ab.1, 0)), Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨ab.1, Finset.mem_univ _, rfl⟩)),
        embJ (eJ (0, ab.2)), Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨ab.2, Finset.mem_univ _, rfl⟩), ?_⟩
      have hadd : eJ (ab.1, 0) + eJ (0, ab.2) = (z, h) := by
        rw [← map_add]
        simpa using hab
      have h1 := congr_arg Prod.fst hadd
      have h2 := congr_arg Prod.snd hadd
      exact Prod.ext (Prod.ext (show (0 : F) + 0 = 0 by simp) h1) h2
  · calc
      2 ^ n = Γ.card := hΓ_card.symm
      _ ≤ (Γ ∪ A).card := Finset.card_le_card Finset.subset_union_left
      _ ≤ S.card := Finset.card_le_card Finset.subset_union_left
  · have hA_card : A.card ≤ 2 ^ (n - p) := by
      calc A.card ≤ (Finset.univ : Finset (𝔽₂ (n - p))).card := Finset.card_image_le
      _ = 2 ^ (n - p) := by
          rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ZMod.card]
    have hB_card : B.card ≤ 2 ^ (n - p - 1) := by
      calc B.card ≤ (Finset.univ : Finset (𝔽₂ (n - p - 1))).card := Finset.card_image_le
      _ = 2 ^ (n - p - 1) := by
          rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, ZMod.card]
    have hB_le : 2 ^ (n - p - 1) ≤ 2 ^ (n - p) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hAB : 2 ^ (n - p) + 2 ^ (n - p - 1) ≤ 2 ^ (n - p + 1) := by
      rw [pow_succ]; omega
    calc
      S.card ≤ (Γ ∪ A).card + B.card := Finset.card_union_le _ _
      _ ≤ Γ.card + A.card + B.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ 2 ^ n + 2 ^ (n - p) + 2 ^ (n - p - 1) := by rw [hΓ_card]; omega
      _ ≤ 2 ^ n + 2 ^ (n - p + 1) := by omega

/-! #### Section 4: Parity-Check Code, Ball Volume, and Density Estimate -/

/-- Volume upper bound `2 * |H_2(N)| ≤ N^2 + N + 2`. -/
private lemma two_mul_card_hammingBall_two_le (N : ℕ) :
    2 * Nat.card (hammingBall N 2) ≤ N ^ 2 + N + 2 := by
  let supp : 𝔽₂ N → Finset (Fin N) := fun x => Finset.univ.filter (fun i => x i ≠ 0)
  have hsupp_inj : Function.Injective supp := by
    intro x y hxy
    ext i
    have hi : x i ≠ 0 ↔ y i ≠ 0 := by
      have := Finset.ext_iff.mp hxy i
      simpa [supp] using this
    generalize hx : x i = a at hi ⊢
    generalize hy : y i = b at hi ⊢
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; exact (hi.mpr one_ne_zero) rfl
    · exfalso; exact (hi.mp one_ne_zero) rfl
    · rfl
  let T : Finset (Finset (Fin N)) :=
    Finset.powersetCard 0 Finset.univ ∪ Finset.powersetCard 1 Finset.univ ∪
      Finset.powersetCard 2 Finset.univ
  have hmaps : ∀ x ∈ (hammingBall N 2).toFinset, supp x ∈ T := by
    intro x hx
    have hnorm : hammingNorm x ≤ 2 := Set.mem_toFinset.mp hx
    have hcard : (supp x).card ≤ 2 := by simpa [supp, hammingNorm] using hnorm
    have h012 : (supp x).card = 0 ∨ (supp x).card = 1 ∨ (supp x).card = 2 := by omega
    rcases h012 with h0 | h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h0⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h1⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h2⟩)
  have hcard_le : Nat.card (hammingBall N 2) ≤ T.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    exact Finset.card_le_card_of_injOn supp hmaps (fun a _ b _ h => hsupp_inj h)
  have hT_card : T.card ≤ 1 + N + N.choose 2 := by
    calc
      T.card ≤ (Finset.powersetCard 0 (Finset.univ : Finset (Fin N)) ∪
          Finset.powersetCard 1 Finset.univ).card +
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin N))).card :=
        Finset.card_union_le _ _
      _ ≤ (Finset.powersetCard 0 (Finset.univ : Finset (Fin N))).card +
          (Finset.powersetCard 1 (Finset.univ : Finset (Fin N))).card +
          (Finset.powersetCard 2 (Finset.univ : Finset (Fin N))).card := by
        gcongr; exact Finset.card_union_le _ _
      _ = 1 + N + N.choose 2 := by simp [Finset.card_powersetCard]
  have hchoose_exact : 2 * N.choose 2 + N = N ^ 2 := by
    rw [Nat.choose_two_right, sq]
    cases N with
    | zero => simp
    | succ k =>
      have heven : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m + m + 1) * m, by ring⟩
        · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
      have hdiv : 2 * ((k + 1) * k / 2) = (k + 1) * k := Nat.mul_div_cancel' heven
      simp only [Nat.add_sub_cancel]
      rw [hdiv]; ring
  have hle : Nat.card (hammingBall N 2) ≤ 1 + N + N.choose 2 := le_trans hcard_le hT_card
  omega

/-- Lemma 2.2 (Parity-check construction): a sum basis `S` of `G` yields a covering subspace. -/
private lemma minDensity_le_of_sum_basis {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    [Fintype G] [DecidableEq G] (S : Finset G) (hS : ∀ g, ∃ x ∈ S, ∃ y ∈ S, x + y = g) :
    minDensity S.card 2 ≤ (Nat.card (hammingBall S.card 2) : ℝ≥0∞) / (Nat.card G : ℝ≥0∞) := by
  let N := S.card
  let e : Fin N ≃ S := (Fintype.equivFinOfCardEq (by simp [N])).symm
  let φ : 𝔽₂ N →ₗ[ZMod 2] G :=
    { toFun := fun x => ∑ i : Fin N, x i • (e i : G)
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hrep : ∀ g : G, ∃ w : 𝔽₂ N, hammingNorm w ≤ 2 ∧ φ w = g := by
    intro g
    obtain ⟨x, hx, y, hy, hxy⟩ := hS g
    let i : Fin N := e.symm ⟨x, hx⟩
    let j : Fin N := e.symm ⟨y, hy⟩
    let w : 𝔽₂ N := Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)
    refine ⟨w, ?_, ?_⟩
    · have hsub : (Finset.univ.filter fun k : Fin N => w k ≠ 0) ⊆ {i, j} := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, w, Pi.add_apply] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        push Not at hne
        exact hk (by simp [Pi.single_eq_of_ne hne.1, Pi.single_eq_of_ne hne.2])
      have hcard : (Finset.univ.filter fun k : Fin N => w k ≠ 0).card ≤ 2 :=
        le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      simpa [hammingNorm] using hcard
    · have hsingle : ∀ k : Fin N, φ (Pi.single k (1 : ZMod 2)) = (e k : G) := by
        intro k
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hm; simp [Pi.single_eq_of_ne hm]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [map_add, hsingle i, hsingle j]
      simp [i, j, hxy]
  let C : Submodule (ZMod 2) (𝔽₂ N) := LinearMap.ker φ
  have hcov : IsCoveringSubspace N 2 C := by
    rw [IsCoveringSubspace, Set.eq_univ_iff_forall]
    intro x
    obtain ⟨w, hw, hφw⟩ := hrep (φ x)
    refine ⟨x + w, ?_, w, hw, ?_⟩
    · change φ (x + w) = 0
      rw [map_add, hφw, zmod2_add_self]
    · dsimp only
      rw [add_assoc, zmod2_add_self, add_zero]
  have hsurj : Function.Surjective φ := fun g => let ⟨w, _, hw⟩ := hrep g; ⟨w, hw⟩
  have hcard_mul : Nat.card C * Nat.card G = 2 ^ N := by
    have hrange : Nat.card (LinearMap.range φ) = Nat.card G := by
      rw [LinearMap.range_eq_top.mpr hsurj]
      exact Nat.card_congr (Equiv.Set.univ G)
    have hprod := card_range_mul_card_ker φ
    have hF2 : Nat.card (𝔽₂ N) = 2 ^ N := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ZMod.card]
    rw [hrange, hF2, mul_comm] at hprod
    exact hprod
  have hmin : minDensity N 2 ≤
      (Nat.card C : ℝ≥0∞) * (Nat.card (hammingBall N 2) : ℝ≥0∞) / (2 ^ N : ℝ≥0∞) :=
    iInf₂_le C hcov
  refine le_trans hmin (le_of_eq ?_)
  have h2N : (2 ^ N : ℝ≥0∞) = (Nat.card C : ℝ≥0∞) * (Nat.card G : ℝ≥0∞) := by
    exact_mod_cast hcard_mul.symm
  have hC_pos : 0 < Nat.card C := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨0⟩
  have hC_ne0 : (Nat.card C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
  have hC_top : (Nat.card C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [h2N, ENNReal.mul_div_mul_left _ _ hC_ne0 hC_top]

/-- Lemma 7.1 (Density estimate): `q * (N^2 + N + 2) ≤ (q + 10) * v^2`. -/
private lemma density_nat_ineq {n p N : ℕ} (hp : 1 ≤ p) (hn : 2 * p ≤ n)
    (hlo : 2 ^ n ≤ N) (hhi : N ≤ 2 ^ n + 2 ^ (n - p + 1)) :
    2 ^ p * (N ^ 2 + N + 2) ≤ (2 ^ p + 10) * (2 ^ n) ^ 2 := by
  set v := 2 ^ n
  set q := 2 ^ p
  have hq2 : 2 ≤ q := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have hqv : q ≤ v := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq_diff : q * (N - v) ≤ 2 * v := by
    have h1 : N - v ≤ 2 ^ (n - p + 1) := by omega
    calc
      q * (N - v) ≤ 2 ^ p * 2 ^ (n - p + 1) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (p + (n - p + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ (n + 1) := by congr 1; omega
      _ = 2 * v := by rw [pow_succ, mul_comm]
  have hN2v : N ≤ 2 * v := by
    have h1 : 2 ^ (n - p + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsq : q * (N ^ 2 - v ^ 2) ≤ 6 * v ^ 2 := by
    have hfac : N ^ 2 - v ^ 2 = (N - v) * (N + v) := by
      zify [hlo, Nat.pow_le_pow_left hlo 2]; ring
    rw [hfac, ← mul_assoc]
    calc
      q * (N - v) * (N + v) ≤ (2 * v) * (3 * v) := by
        apply Nat.mul_le_mul hq_diff; omega
      _ = 6 * v ^ 2 := by ring
  have hlin : q * (N + 2) ≤ 4 * v ^ 2 := by
    have hv2 : 2 ≤ v := le_trans hq2 hqv
    calc
      q * (N + 2) ≤ v * (2 * v + 2) := Nat.mul_le_mul hqv (by omega)
      _ ≤ v * (4 * v) := Nat.mul_le_mul_left v (by omega)
      _ = 4 * v ^ 2 := by ring
  have hv_le_N2 : v ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hlo 2
  have hcomb : q * (N ^ 2 - v ^ 2) + q * (N + 2) ≤ 10 * v ^ 2 := by omega
  have hlhs : q * (N ^ 2 + N + 2) = q * v ^ 2 + q * (N ^ 2 - v ^ 2) + q * (N + 2) := by
    zify [hv_le_N2]; ring
  rw [hlhs]
  nlinarith

/-- Quantitative density bound at iteration `r`. -/
private lemma exists_good_length (r : ℕ) :
    ∃ N : ℕ, 2 ^ (2 ^ (r + 1)) ≤ N ∧
      minDensity N 2 ≤ 1 + (10 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (2 ^ r) := by
  let p := 2 ^ r
  have hp : 1 ≤ p := Nat.one_le_pow r 2 (by norm_num)
  have h2p : 2 * p = 2 ^ (r + 1) := by simp only [p]; ring
  let M : Model (dimSeq r) (2 * p) := h2p.symm ▸ modelSeq r
  obtain ⟨S, hS_sum, hS_lo, hS_hi⟩ := M.exists_sum_basis hp
  refine ⟨S.card, ?_, ?_⟩
  · exact le_trans (Nat.pow_le_pow_right (by norm_num) (dimSeq_ge r)) hS_lo
  · let G := (GaloisField 2 (2 * p) × 𝔽₂ (dimSeq r - 2 * p)) × 𝔽₂ (dimSeq r - 1)
    have hG_card : Nat.card G = 2 ^ (2 * dimSeq r - 1) := by
      have h1 : Nat.card (GaloisField 2 (2 * p) × 𝔽₂ (dimSeq r - 2 * p)) = 2 ^ dimSeq r := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, card_galoisField (2 * p) M.hc,
          Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
          ← pow_add]
        have := M.hcn; congr 1; omega
      have h2 : Nat.card (𝔽₂ (dimSeq r - 1)) = 2 ^ (dimSeq r - 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ZMod.card]
      rw [Nat.card_prod, h1, h2, ← pow_add]
      have hn1 : 1 ≤ dimSeq r := le_trans M.hc M.hcn
      congr 1; omega
    have hmin := minDensity_le_of_sum_basis S hS_sum
    rw [hG_card] at hmin
    refine le_trans hmin ?_
    have hvol := two_mul_card_hammingBall_two_le S.card
    have hineq := density_nat_ineq hp M.hcn hS_lo hS_hi
    have h2G : 2 * 2 ^ (2 * dimSeq r - 1) = (2 ^ dimSeq r) ^ 2 := by
      have hn1 : 1 ≤ dimSeq r := le_trans M.hc M.hcn
      rw [← pow_succ', show 2 * dimSeq r - 1 + 1 = 2 * dimSeq r by omega, mul_comm, pow_mul]
    have hnat : 2 ^ p * (2 * Nat.card (hammingBall S.card 2)) ≤
        (2 ^ p + 10) * (2 * 2 ^ (2 * dimSeq r - 1)) := by
      rw [h2G]
      exact le_trans (Nat.mul_le_mul_left _ hvol) hineq
    have hnat' : 2 ^ p * Nat.card (hammingBall S.card 2) ≤
        (2 ^ p + 10) * 2 ^ (2 * dimSeq r - 1) := by
      have : 2 * (2 ^ p * Nat.card (hammingBall S.card 2)) ≤
          2 * ((2 ^ p + 10) * 2 ^ (2 * dimSeq r - 1)) := by linarith
      omega
    have hG_ne0 : ((2 ^ (2 * dimSeq r - 1) : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
    have hG_top : ((2 ^ (2 * dimSeq r - 1) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hq_ne0 : ((2 : ℝ≥0∞) ^ p) ≠ 0 := by positivity
    have hq_top : ((2 : ℝ≥0∞) ^ p) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    rw [ENNReal.div_le_iff hG_ne0 hG_top]
    have h1 : ((2 : ℝ≥0∞) ^ p) * (1 + (10 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ p) =
        (2 : ℝ≥0∞) ^ p + 10 := by
      rw [mul_add, mul_one, mul_comm ((2 : ℝ≥0∞) ^ p), ENNReal.div_mul_cancel hq_ne0 hq_top]
    have hcast : ((2 : ℝ≥0∞) ^ p) * (Nat.card (hammingBall S.card 2) : ℝ≥0∞) ≤
        ((2 : ℝ≥0∞) ^ p + 10) * ((2 ^ (2 * dimSeq r - 1) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hnat'
    rw [← h1, mul_assoc] at hcast
    exact (ENNReal.mul_le_mul_iff_right hq_ne0 hq_top).mp hcast

/-- `f 2 ≤ 1`. -/
private lemma f_two_le_one : f 2 ≤ 1 := by
  rw [f]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  apply Filter.liminf_le_of_frequently_le'
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨k, hk⟩ := exists_nat_gt (10 / (ε : ℝ))
  let r := max M k
  obtain ⟨N, hN_ge, hN_dens⟩ := exists_good_length r
  refine ⟨N, ?_, ?_⟩
  · have h1 : r ≤ 2 ^ (r + 1) := le_trans (Nat.le_succ r) (Nat.lt_two_pow_self.le)
    have h2 : 2 ^ (r + 1) ≤ 2 ^ (2 ^ (r + 1)) := Nat.lt_two_pow_self.le
    exact le_trans (le_max_left M k) (le_trans h1 (le_trans h2 hN_ge))
  · refine le_trans hN_dens ?_
    gcongr
    have h2r_ge : k ≤ 2 ^ r := le_trans (le_max_right M k) Nat.lt_two_pow_self.le
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hreal : (10 : ℝ) / ((2 : ℝ) ^ (2 ^ r)) ≤ (ε : ℝ) := by
      have hpow_ge : (k : ℝ) ≤ (2 : ℝ) ^ (2 ^ r) := by
        have h1 : k ≤ 2 ^ (2 ^ r) := le_trans h2r_ge Nat.lt_two_pow_self.le
        exact_mod_cast h1
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ r) := by positivity
      rw [div_le_iff₀ hpos]
      have h1 : (10 : ℝ) ≤ (ε : ℝ) * (k : ℝ) := by
        rw [div_lt_iff₀ hε_pos] at hk
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left hpow_ge hε_pos.le)
    have h2_ne0 : ((2 : ℝ≥0∞) ^ (2 ^ r)) ≠ 0 := by positivity
    have h2_top : ((2 : ℝ≥0∞) ^ (2 ^ r)) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    rw [ENNReal.div_le_iff h2_ne0 h2_top]
    have hreal' : (10 : ℝ) ≤ (ε : ℝ) * ((2 : ℝ) ^ (2 ^ r)) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ r) := by positivity
      rwa [div_le_iff₀ hpos] at hreal
    have hnn : (10 : NNReal) ≤ ε * (2 : NNReal) ^ (2 ^ r) := by
      exact_mod_cast hreal'
    exact_mod_cast hnn

end UpperBoundFTwo

private theorem one_le_minDensityFinset (n r : ℕ) : 1 ≤ minDensityFinset n r := by
  refine le_iInf₂ fun V hV => ?_
  have hcard_ball : Nat.card (hammingBall n r) = (hammingBallFinset n r).card := by
    have hset : (hammingBallFinset n r : Set (𝔽₂ n)) = hammingBall n r := by
      ext x
      simp [hammingBallFinset, hammingBall]
    rw [← hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have h2n_le : 2 ^ n ≤ V.card * Nat.card (hammingBall n r) := by
    rw [hcard_ball]
    have huniv : (Finset.univ : Finset (𝔽₂ n)).card = 2 ^ n := by
      simp [𝔽₂, 𝔽, ZMod.card]
    calc 2 ^ n = (Finset.univ : Finset (𝔽₂ n)).card := huniv.symm
      _ = (V + hammingBallFinset n r).card := by rw [hV]
      _ ≤ (V ×ˢ hammingBallFinset n r).card := by
        simpa [Finset.add_def] using
          Finset.card_image_le (f := fun p : 𝔽₂ n × 𝔽₂ n => p.1 + p.2)
            (s := V ×ˢ hammingBallFinset n r)
      _ = V.card * (hammingBallFinset n r).card := Finset.card_product _ _
  have h2n_ne0 : (2 ^ n : ℝ≥0∞) ≠ 0 := by positivity
  have h2n_top : (2 ^ n : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [ENNReal.le_div_iff_mul_le (Or.inl h2n_ne0) (Or.inl h2n_top), one_mul]
  exact_mod_cast h2n_le

private theorem one_le_f_tilde (r : ℕ) : 1 ≤ f_tilde r := by
  unfold f_tilde
  exact Filter.le_liminf_of_le (h := Filter.Eventually.of_forall fun n => one_le_minDensityFinset n r)

private theorem f_tilde_le_f (r : ℕ) : f_tilde r ≤ f r := by
  refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => ?_)
  refine le_iInf₂ fun V hV => ?_
  have hfin : (V : Set (𝔽₂ n)).Finite := Set.toFinite _
  have hcov : IsCoveringFinset n r hfin.toFinset := by
    unfold IsCoveringFinset
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hx : x ∈ (V : Set (𝔽₂ n)) + hammingBall n r := hV ▸ Set.mem_univ x
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    exact Finset.mem_add.mpr
      ⟨a, hfin.mem_toFinset.mpr ha, b, by simpa [hammingBallFinset, hammingBall] using hb, hab⟩
  have hcard : (hfin.toFinset.card : ℝ≥0∞) = (Nat.card V : ℝ≥0∞) := by
    have h : Nat.card V = hfin.toFinset.card := by
      rw [show Nat.card V = Nat.card (V : Set (𝔽₂ n)) from rfl, Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ hfin]
    exact_mod_cast congrArg Nat.cast h.symm
  calc minDensityFinset n r
      ≤ (hfin.toFinset.card : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) /
          (2 ^ n : ℝ≥0∞) :=
        iInf₂_le hfin.toFinset hcov
    _ = (Nat.card V : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) /
          (2 ^ n : ℝ≥0∞) := by
        rw [hcard]

/-- It is known that $\tilde{f}(2) = 1$ [St94]. -/
theorem green_40.variants.arbitrary_subsets_sanity_f_tilde_two : f_tilde 2 = 1 :=
  le_antisymm (le_trans (f_tilde_le_f 2) UpperBoundFTwo.f_two_le_one) (one_le_f_tilde 2)


/-- The best-known upper bound for $f(2)$ is $1.4238$ [CHL97]; here proved via $f(2) \le 1$. -/
theorem green_40.upper_bound_f_two : f 2 ≤ (1.4238 : ℝ≥0∞) := by
  refine le_trans UpperBoundFTwo.f_two_le_one ?_
  change ((1 : NNReal) : ℝ≥0∞) ≤ ((1.4238 : NNReal) : ℝ≥0∞)
  exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by norm_num))

end Green40
