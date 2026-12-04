module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace Arxiv261033676

/-- A linear code `C <= F^n` has minimum Hamming distance at least `d` if every nonzero codeword
in `C` has Hamming weight at least `d`. -/
def HasMinDist {F : Type*} [Semiring F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c

/-- Largest dimension `k_q(n, d)` (written `kappa(n, d)` for `F = F_2`) of an `F`-linear code in
`F^n` with minimum Hamming distance at least `d`. -/
noncomputable def maxCodeDim (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ C : Submodule F (Fin n → F), HasMinDist C d ∧ Module.finrank F C = k}

/-- The `s`-fold diagonal embedding `iota_s : F^m -> F^(s * m)` repeating `u` across `s`
consecutive blocks of length `m`. -/
def foldDiagMap (F : Type*) [Semiring F] (s m : ℕ) :
    (Fin m → F) →ₗ[F] (Fin (s * m) → F) where
  toFun u i :=
    u ⟨i.1 % m, Nat.mod_lt i.1 (Nat.pos_of_ne_zero fun hm =>
      Nat.not_lt_zero i.1 ((hm ▸ i.2 : i.1 < s * 0).trans_eq (Nat.mul_zero s)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `s`-fold diagonal subspace `Delta_m^(s) = iota_s(F^m)` inside `F^(s * m)`. -/
def foldDiagSubspace (F : Type*) [Semiring F] (s m : ℕ) : Submodule F (Fin (s * m) → F) :=
  LinearMap.range (foldDiagMap F s m)

/-- The doubling map `iota : F^m -> F^(2 * m)` sending `u` to `(u, u)`. -/
def doublingMap (F : Type*) [Semiring F] (m : ℕ) : (Fin m → F) →ₗ[F] (Fin (2 * m) → F) :=
  foldDiagMap F 2 m

/-- The diagonal subspace `Delta_m = iota(F^m)` inside `F^(2 * m)`. -/
def diagonalSubspace (F : Type*) [Semiring F] (m : ℕ) : Submodule F (Fin (2 * m) → F) :=
  foldDiagSubspace F 2 m

/-- A linear code `C <= F^(2 * m)` is `d`-diagonal-coherent over `F` if it has minimum distance at
least `d` and attains the diagonal intersection bound `|C cap Delta_m| = |F|^k_q(m, ceil(d/2))`. -/
def IsQDiagCoherent (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m d : ℕ)
    (C : Submodule F (Fin (2 * m) → F)) : Prop :=
  HasMinDist C d ∧
    Nat.card ↥(C ⊓ diagonalSubspace F m) = Fintype.card F ^ maxCodeDim F m ((d + 1) / 2)

/-- A binary linear code `C <= F_2^(2 * m)` is `d`-diagonal-coherent if `d(C) >= d` and
`|C cap Delta_m| = 2^k_2(m, ceil(d/2))`. -/
def IsDiagCoherent (m d : ℕ) (C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) : Prop :=
  IsQDiagCoherent (ZMod 2) m d C

/-- Largest dimension of a `d`-diagonal-coherent `F`-linear code of length `2 * m`. -/
noncomputable def maxDiagCoherentDim (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ C : Submodule F (Fin (2 * m) → F),
    IsQDiagCoherent F m d C ∧ Module.finrank F C = k}

/-- A binary linear code `C <= F_2^(s * m)` is `s`-fold `d`-diagonal-coherent if `d(C) >= d` and
`|C cap Delta_m^(s)| = 2^k_2(m, ceil(d/s))`. -/
def IsSFoldDiagCoherent (s m d : ℕ)
    (C : Submodule (ZMod 2) (Fin (s * m) → ZMod 2)) : Prop :=
  HasMinDist C d ∧
    Nat.card ↥(C ⊓ foldDiagSubspace (ZMod 2) s m) =
      2 ^ maxCodeDim (ZMod 2) m ((d + s - 1) / s)

/-- Largest dimension of an `s`-fold `d`-diagonal-coherent binary code of length `s * m`. -/
noncomputable def maxSFoldDiagDim (s m d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ C : Submodule (ZMod 2) (Fin (s * m) → ZMod 2),
    IsSFoldDiagCoherent s m d C ∧ Module.finrank (ZMod 2) C = k}

/-- The zero-sum hyperplane `E_m = {u in F^m : sum_i u_i = 0}` (the even-weight code for `F_2`). -/
def zeroSumHyperplane (F : Type*) [Field F] (m : ℕ) : Submodule F (Fin m → F) :=
  LinearMap.ker
    ({ toFun := fun u => ∑ i : Fin m, u i
       map_add' := fun u v => Finset.sum_add_distrib (f := u) (g := v)
       map_smul' := fun a u => (Finset.mul_sum Finset.univ u a).symm } : (Fin m → F) →ₗ[F] F)

/-- The Euclidean dual code `C^perp = {x in F^n : forall c in C, sum_i x_i c_i = 0}`. -/
def dualCode {F : Type*} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) where
  carrier := {x | ∀ c ∈ C, ∑ i : Fin n, x i * c i = 0}
  add_mem' {x y} hx hy c hc :=
    (Finset.sum_congr rfl fun i _ => add_mul (x i) (y i) (c i)).trans
      (Finset.sum_add_distrib.trans ((congrArg₂ (· + ·) (hx c hc) (hy c hc)).trans (add_zero 0)))
  zero_mem' c _ :=
    (Finset.sum_congr rfl fun i _ => zero_mul (c i)).trans Finset.sum_const_zero
  smul_mem' a {x} hx c hc :=
    (Finset.sum_congr rfl fun i _ => mul_assoc a (x i) (c i)).trans
      ((Finset.mul_sum Finset.univ (fun i => x i * c i) a).symm.trans
        ((congrArg (a * ·) (hx c hc)).trans (mul_zero a)))

/-- Covering radius `rho(C) = max_{x in F^n} min_{c in C} d_H(x, c)` of a linear code `C <= F^n`. -/
noncomputable def coveringRadius {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : ℕ :=
  sSup {t : ℕ | ∃ x : Fin n → F, ∀ c ∈ C, t ≤ hammingDist x c}

/-- Minimal Hamming sphere-packing redundancy `r_{0, q}(n) = min {r >= 2 : n (q - 1) <= q^r - 1}`
for `q`-ary single-error-correcting linear codes of length `n`. -/
noncomputable def hammingRedundancy (q n : ℕ) : ℕ :=
  sInf {r : ℕ | 2 ≤ r ∧ n * (q - 1) ≤ q ^ r - 1}

/-- Optimal redundancy `r_*(q, m)` of an extremal `q`-ary `3`-diagonal-coherent linear code of
length `2 * m`: equals `r_{0, q}(2 * m)` when `q` is even or `2 * m <= q^(r_{0, q}(2 * m) - 1) - 1`,
and `r_{0, q}(2 * m) + 1` otherwise. -/
noncomputable def qaryDiagRedundancy (q m : ℕ) : ℕ :=
  if q % 2 = 0 ∨ 2 * m ≤ q ^ (hammingRedundancy q (2 * m) - 1) - 1 then
    hammingRedundancy q (2 * m)
  else
    hammingRedundancy q (2 * m) + 1

/-- Optimal redundancy `r_*^(s)(m)` of an extremal `s`-fold binary `3`-diagonal-coherent code of
length `s * m` (`s >= 3`, `m >= 2`): equals `r_0(s * m) + 1` when `2^r_0 - 1 - s * m in {1, 2}`,
and `r_0(s * m)` otherwise. -/
noncomputable def sfoldRedundancy (s m : ℕ) : ℕ :=
  if 2 ^ hammingRedundancy 2 (s * m) - 1 - s * m = 1 ∨
      2 ^ hammingRedundancy 2 (s * m) - 1 - s * m = 2 then
    hammingRedundancy 2 (s * m) + 1
  else
    hammingRedundancy 2 (s * m)

/-- Cardinality `|GL_r(F_q)| = prod_{i = 0}^{r - 1} (q^r - q^i)` of the general linear group. -/
def glOrder (q r : ℕ) : ℕ :=
  ∏ i : Fin r, (q ^ r - q ^ i.1)

/-- Number `mu(L, q, m)` of `m`-edge matchings in a disjoint union of `L` copies of `K_q`. -/
def cliqueMatchingCount : ℕ → ℕ → ℕ → ℕ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | L + 1, q, m =>
    ∑ k ∈ Finset.range (min (q / 2) m + 1),
      (Nat.factorial q / (Nat.factorial (q - 2 * k) * 2 ^ k * Nat.factorial k)) *
        cliqueMatchingCount L q (m - k)

/-- Number of ordered `m`-tuples of pairwise disjoint zero-sum `s`-subsets of `F_2^r \ {0}`. -/
noncomputable def orderedZeroSumPackingCount (r s m : ℕ) : ℕ :=
  Nat.card {B : Fin m → Finset (Fin r → ZMod 2) //
    (∀ j : Fin m, (B j).card = s ∧ (0 : Fin r → ZMod 2) ∉ B j ∧ ∑ x ∈ B j, x = 0) ∧
      Pairwise fun i j => Disjoint (B i) (B j)}

/-- **General dual sphere-packing obstruction to `d`-diagonal coherence**: for any binary linear
code `C <= F_2^(2 * m)` whose dual code `C^perp` has minimum distance at least `4 * e + 1`, the
syndrome space of the difference projection `V = {a + b : (a, b) in C}` satisfies the sphere-packing
inequality `sum_{j = 0}^e C(m, j) <= 2^(dim C - dim (C cap Delta_m))`. -/
theorem dual_sphere_packing_obstruction {m e : ℕ}
    (C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2))
    (hdual : HasMinDist (dualCode C) (4 * e + 1)) :
    ∑ j ∈ Finset.range (e + 1), Nat.choose m j ≤
      2 ^ (Module.finrank (ZMod 2) C -
        Module.finrank (ZMod 2) ↥(C ⊓ diagonalSubspace (ZMod 2) m)) := by
  sorry

/-- Exact value `k_2(16, 6) = 7`: the upper bound comes from `k_2(13, 6) <= 4` via the quadratic
character-sum identity, and the lower bound from the extended double-error-correcting BCH code
`[16, 7, 6]_2` over `F_16`. -/
theorem maxCodeDim_sixteen_six : maxCodeDim (ZMod 2) 16 6 = 7 := by
  sorry

/-- **Gold trace-code family and exact value `kappa(32, 12) = 11`**: for every `t >= 1` there exists
a binary linear `[2^(2t+1), 4t + 3, >= 2^(2t) - 2^t]` code, and at `t = 2` one has
`maxCodeDim (ZMod 2) 32 12 = 11`. -/
theorem gold_code_parameters :
    (∀ t : ℕ, 1 ≤ t →
      ∃ G : Submodule (ZMod 2) (Fin (2 ^ (2 * t + 1)) → ZMod 2),
        HasMinDist G (2 ^ (2 * t) - 2 ^ t) ∧ Module.finrank (ZMod 2) G = 4 * t + 3) ∧
      maxCodeDim (ZMod 2) 32 12 = 11 := by
  sorry

/-- Exact value `k_2(28, 12) = 7`, combining the cubic character-sum upper bound with four-fold
shortening of the `[32, 11, 12]_2` Gold code. -/
theorem maxCodeDim_twentyeight_twelve : maxCodeDim (ZMod 2) 28 12 = 7 := by
  sorry

/-- **Sharp diagonal intersection of optimal `[32, 11, >= 12]_2` codes**: every binary
`[32, 11, >= 12]` code `C` has dual distance at least `5` and satisfies `|C cap Delta_16| <= 64`,
and there exists a binary `[32, 11, >= 12]` code realizing equality `|C cap Delta_16| = 64`. -/
theorem optimal_32_12_max_diagonal_intersection :
    (∀ C : Submodule (ZMod 2) (Fin (2 * 16) → ZMod 2),
      HasMinDist C 12 → Module.finrank (ZMod 2) C = 11 →
        HasMinDist (dualCode C) 5 ∧ Nat.card ↥(C ⊓ diagonalSubspace (ZMod 2) 16) ≤ 64) ∧
      ∃ G : Submodule (ZMod 2) (Fin (2 * 16) → ZMod 2),
        HasMinDist G 12 ∧ Module.finrank (ZMod 2) G = 11 ∧
          Nat.card ↥(G ⊓ diagonalSubspace (ZMod 2) 16) = 64 := by
  sorry

/-- **Strict dimension loss at `(m, d) = (16, 12)`**:
`8 <= kappa_diag(32, 12) <= 10 < 11 = kappa(32, 12)`,
and no binary `[32, 11, >= 12]` code is `12`-diagonal-coherent. -/
theorem no_optimal_12_diagCoherent_32 :
    (∀ C : Submodule (ZMod 2) (Fin (2 * 16) → ZMod 2),
      Module.finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * 16) 12 → ¬IsDiagCoherent 16 12 C) ∧
      8 ≤ maxDiagCoherentDim (ZMod 2) 16 12 ∧
      maxDiagCoherentDim (ZMod 2) 16 12 ≤ 10 ∧
      maxCodeDim (ZMod 2) (2 * 16) 12 = 11 := by
  sorry

/-- **Negative resolution of Problem 6.30 (arXiv:2610.33676v1)**: it is not the case that for every
`m >= 2` and every `1 <= d <= 2 * m` there exists a `d`-diagonal-coherent binary linear code of
length `2 * m` and optimal dimension `kappa(2 * m, d)`. -/
theorem problem_6_30_disproof :
    ¬∀ m d : ℕ, 2 ≤ m → 1 ≤ d → d ≤ 2 * m →
      ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsDiagCoherent m d C ∧ Module.finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * m) d := by
  sorry

/-- Strengthened disproof of Problem 6.30 restricted to nontrivial error-correcting distances
`3 <= d <= 2 * m` (indeed `5 <= d <= 2 * m`). -/
theorem problem_6_30_disproof_ge_three :
    ¬∀ m d : ℕ, 2 ≤ m → 3 ≤ d → d ≤ 2 * m →
      ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsDiagCoherent m d C ∧ Module.finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * m) d := by
  sorry

/-- **Exact `d = 4` binary no-loss theorem (Problem 6.30 affirmative for `d = 4`)**: for every
`m >= 2`, putting `r_4 = hammingRedundancy 2 (2 * m - 1) + 1 = 1 + ceil(log_2(2 * m))`, one has
`kappa_diag(2 * m, 4) = kappa(2 * m, 4) = 2 * m - r_4`, every `4`-diagonal-coherent binary code of
length `2 * m` intersects `Delta_m` in `iota(E_m)`, and there exists a `4`-diagonal-coherent code
of dimension `kappa(2 * m, 4)`. -/
theorem diagCoherent_d4_exact_dimension {m : ℕ} (hm : 2 ≤ m) :
    let r₄ := hammingRedundancy 2 (2 * m - 1) + 1
    maxCodeDim (ZMod 2) (2 * m) 4 = 2 * m - r₄ ∧
      maxDiagCoherentDim (ZMod 2) m 4 = 2 * m - r₄ ∧
      (∀ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsDiagCoherent m 4 C →
          C ⊓ diagonalSubspace (ZMod 2) m =
            (zeroSumHyperplane (ZMod 2) m).map (doublingMap (ZMod 2) m)) ∧
      ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsDiagCoherent m 4 C ∧ Module.finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * m) 4 := by
  sorry

/-- **Universal binary no-loss theorem for all `d in {1, 2, 3, 4}` (Problem 6.30 affirmative for
`d <= 4`)**: for every `m >= 2` and every `1 <= d <= 4`, there exists a `d`-diagonal-coherent
binary code of length `2 * m` and optimal dimension `kappa(2 * m, d)`. -/
theorem diagCoherent_no_loss_le_four {m d : ℕ} (hm : 2 ≤ m) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) :
    maxDiagCoherentDim (ZMod 2) m d = maxCodeDim (ZMod 2) (2 * m) d ∧
      ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsDiagCoherent m d C ∧ Module.finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * m) d := by
  sorry

/-- **Unconditional high-distance no-loss theorem (`m < d <= 2 * m`)**: for every `m >= 1` and
every `m < d <= 2 * m`, one has `kappa(2 * m, d) <= k_2(m, ceil(d/2)) + 1` and there exists a
`d`-diagonal-coherent binary linear code of length `2 * m` and dimension `kappa(2 * m, d)`. -/
theorem diagCoherent_no_loss_high_distance {m d : ℕ} (hm : 1 ≤ m) (hdm : m < d)
    (hd2m : d ≤ 2 * m) :
    maxCodeDim (ZMod 2) (2 * m) d ≤ maxCodeDim (ZMod 2) m ((d + 1) / 2) + 1 ∧
      maxDiagCoherentDim (ZMod 2) m d = maxCodeDim (ZMod 2) (2 * m) d ∧
      ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsDiagCoherent m d C ∧ Module.finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * m) d := by
  sorry

/-- **Universal gap-at-most-`1` no-loss theorem (Problem 6.30 affirmative whenever
`kappa(2 * m, d) <= k_2(m, ceil(d/2)) + 1`)**: holds for all `m >= 1` and `1 <= d <= 2 * m`,
via `(0_m, 1_m)` extension for `d <= m` and residual-code extension for `m < d <= 2 * m`. -/
theorem diagCoherent_no_loss_of_gap_le_one {m d : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d)
    (hd2m : d ≤ 2 * m)
    (hgap : maxCodeDim (ZMod 2) (2 * m) d ≤ maxCodeDim (ZMod 2) m ((d + 1) / 2) + 1) :
    maxDiagCoherentDim (ZMod 2) m d = maxCodeDim (ZMod 2) (2 * m) d ∧
      ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsDiagCoherent m d C ∧ Module.finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * m) d := by
  sorry

/-- **General Plotkin lower bound and covering-radius upper bound on `kappa_diag(2 * m, d)`**:
for all `m >= 1` and `1 <= d <= 2 * m`,
`k_2(m, ceil(d/2)) + k_2(m, d) <= kappa_diag(2 * m, d) <= kappa(2 * m, d)`, and whenever every
optimal `[m, k_2(m, ceil(d/2)), >= ceil(d/2)]_2` code has covering radius at most `rho` with
`2 * rho < d`, `kappa_diag(2 * m, d) <= k_2(m, ceil(d/2)) + k_2(m, d - 2 * rho)`. -/
theorem diagCoherent_plotkin_and_covering_bounds {m d : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d)
    (hd2m : d ≤ 2 * m) :
    maxCodeDim (ZMod 2) m ((d + 1) / 2) + maxCodeDim (ZMod 2) m d ≤
        maxDiagCoherentDim (ZMod 2) m d ∧
      maxDiagCoherentDim (ZMod 2) m d ≤ maxCodeDim (ZMod 2) (2 * m) d ∧
      ∀ ρ : ℕ, 2 * ρ < d →
        (∀ T : Submodule (ZMod 2) (Fin m → ZMod 2),
          HasMinDist T ((d + 1) / 2) →
          Module.finrank (ZMod 2) T = maxCodeDim (ZMod 2) m ((d + 1) / 2) →
            coveringRadius T ≤ ρ) →
        maxDiagCoherentDim (ZMod 2) m d ≤
          maxCodeDim (ZMod 2) m ((d + 1) / 2) + maxCodeDim (ZMod 2) m (d - 2 * ρ) := by
  sorry

/-- **General `s`-fold diagonal intersection bound (Problem 6.31)**: for all `s >= 1`, `m >= 1`,
`d >= 1` and any binary linear code `C <= F_2^(s * m)` with `d(C) >= d`,
`|C cap Delta_m^(s)| <= 2^k_2(m, ceil(d/s))`. When `s >= 3` and `d = 3`, this upper bound equals
`2^m` and is attained if and only if `Delta_m^(s) <= C`. -/
theorem sfold_diagonal_intersection_bound {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    (∀ (d : ℕ) (C : Submodule (ZMod 2) (Fin (s * m) → ZMod 2)),
      HasMinDist C d →
        Nat.card ↥(C ⊓ foldDiagSubspace (ZMod 2) s m) ≤
          2 ^ maxCodeDim (ZMod 2) m ((d + s - 1) / s)) ∧
      (3 ≤ s → ∀ C : Submodule (ZMod 2) (Fin (s * m) → ZMod 2),
        HasMinDist C 3 →
          (IsSFoldDiagCoherent s m 3 C ↔ foldDiagSubspace (ZMod 2) s m ≤ C)) := by
  sorry

/-- **Tannenbaum's zero-sum partition and packing theorem for `F_2^r \ {0}`**:
1. For all `r >= 2` and all `sz : Fin t -> N` with each `sz i >= 3` and `sum_i sz i = 2^r - 1`,
   `F_2^r \ {0}` decomposes into pairwise disjoint zero-sum subsets of sizes `sz i`.
2. For all `r >= 2`, `s >= 3`, and `m >= 1`, `F_2^r \ {0}` contains `m` pairwise disjoint zero-sum
   `s`-subsets if and only if `s * m <= 2^r - 1` and `2^r - 1 - s * m` is not in `{1, 2}`. -/
theorem f2_zero_sum_partition {r : ℕ} (hr : 2 ≤ r) :
    (∀ {t : ℕ} (sz : Fin t → ℕ), (∀ i, 3 ≤ sz i) → ∑ i : Fin t, sz i = 2 ^ r - 1 →
      ∃ B : Fin t → Finset (Fin r → ZMod 2),
        (∀ i, (B i).card = sz i ∧ (0 : Fin r → ZMod 2) ∉ B i ∧ ∑ x ∈ B i, x = 0) ∧
        Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        Finset.univ.biUnion B = Finset.univ.erase 0) ∧
    (∀ {s m : ℕ}, 3 ≤ s → 1 ≤ m →
      ((∃ B : Fin m → Finset (Fin r → ZMod 2),
          (∀ j, (B j).card = s ∧ (0 : Fin r → ZMod 2) ∉ B j ∧ ∑ x ∈ B j, x = 0) ∧
          Pairwise (fun i j => Disjoint (B i) (B j))) ↔
        s * m ≤ 2 ^ r - 1 ∧ 2 ^ r - 1 - s * m ≠ 1 ∧ 2 ^ r - 1 - s * m ≠ 2)) := by
  sorry

/-- **Complete resolution of Problem 6.31 (exact `s`-fold `d = 3` dimension dichotomy)**:
for all `s >= 3` and `m >= 2`, with `r_0 = hammingRedundancy 2 (s * m)` and
`r_* = sfoldRedundancy s m`:
1. `kappa(s * m, 3) = s * m - r_0` and `maxSFoldDiagDim s m 3 = s * m - r_*`.
2. Zero loss (`maxSFoldDiagDim s m 3 = kappa(s * m, 3)`) holds if and only if
   `2^r_0 - 1 - s * m` is not in `{1, 2}`; when `2^r_0 - 1 - s * m in {1, 2}`, there is an exact
   one-bit loss `maxSFoldDiagDim s m 3 = kappa(s * m, 3) - 1`. -/
theorem problem_6_31_sfold_d3_dichotomy {s m : ℕ} (hs : 3 ≤ s) (hm : 2 ≤ m) :
    maxCodeDim (ZMod 2) (s * m) 3 = s * m - hammingRedundancy 2 (s * m) ∧
      maxSFoldDiagDim s m 3 = s * m - sfoldRedundancy s m ∧
      (maxSFoldDiagDim s m 3 = maxCodeDim (ZMod 2) (s * m) 3 ↔
        2 ^ hammingRedundancy 2 (s * m) - 1 - s * m ≠ 1 ∧
          2 ^ hammingRedundancy 2 (s * m) - 1 - s * m ≠ 2) ∧
      ((2 ^ hammingRedundancy 2 (s * m) - 1 - s * m = 1 ∨
          2 ^ hammingRedundancy 2 (s * m) - 1 - s * m = 2) →
        maxSFoldDiagDim s m 3 + 1 = maxCodeDim (ZMod 2) (s * m) 3) := by
  sorry

/-- **Closed-form specializations to `s = 3` and `s = 4` (Problem 6.31)**:
- For `s = 3` and every `m >= 2`, a one-bit loss occurs iff `3 * m + 2 = 2^(2 * t + 1)` for some
  `t >= 1` (`m in {2, 10, 42, 170, ...}`); otherwise `maxSFoldDiagDim 3 m 3 = kappa(3 * m, 3)`.
- For `s = 4` and every `m >= 2`, there is universal zero loss:
  `maxSFoldDiagDim 4 m 3 = kappa(4 * m, 3)`. -/
theorem sfold_three_and_four_specializations {m : ℕ} (hm : 2 ≤ m) :
    ((maxSFoldDiagDim 3 m 3 = maxCodeDim (ZMod 2) (3 * m) 3 ↔
        ¬∃ t : ℕ, 1 ≤ t ∧ 3 * m + 2 = 2 ^ (2 * t + 1)) ∧
      ((∃ t : ℕ, 1 ≤ t ∧ 3 * m + 2 = 2 ^ (2 * t + 1)) →
        maxSFoldDiagDim 3 m 3 + 1 = maxCodeDim (ZMod 2) (3 * m) 3)) ∧
      maxSFoldDiagDim 4 m 3 = maxCodeDim (ZMod 2) (4 * m) 3 := by
  sorry

/-- **Exact enumeration of extremal `s`-fold binary `3`-diagonal-coherent codes (Problem 6.31)**:
for all `s >= 3` and `m >= 2`, with `r_* = sfoldRedundancy s m`, the number `N^(s)(m)` of binary
linear codes `C <= F_2^(s * m)` with `IsSFoldDiagCoherent s m 3 C` and optimal dimension
`s * m - r_*` satisfies
`N^(s)(m) * glOrder 2 r_* = (s!)^m * orderedZeroSumPackingCount r_* s m`. -/
theorem problem_6_31_sfold_d3_enumeration {s m : ℕ} (hs : 3 ≤ s) (hm : 2 ≤ m) :
    Nat.card {C : Submodule (ZMod 2) (Fin (s * m) → ZMod 2) //
        IsSFoldDiagCoherent s m 3 C ∧
          Module.finrank (ZMod 2) C = s * m - sfoldRedundancy s m} *
      glOrder 2 (sfoldRedundancy s m) =
    (Nat.factorial s) ^ m * orderedZeroSumPackingCount (sfoldRedundancy s m) s m := by
  sorry

/-- **Classification and enumeration of `q`-ary diagonal cores (Problem 6.32)**:
for every finite field `F` of size `q` and every `m >= 2`:
1. `k_q(m, 2) = m - 1`, and there are exactly `(q - 1)^(m - 1)` `[m, m - 1, >= 2]_q` diagonal
   cores `T <= F^m` (uniquely parameterized by nowhere-zero weights `a in (F^x)^m` with `a_0 = 1`,
   leaving a unique core `E_m` iff `q = 2`).
2. Every `3`-diagonal-coherent `C <= F^(2 * m)` meets `Delta_m` in `iota(T)` for a unique core
   `T`, and diagonal monomial scaling gives a dimension- and minimum-distance-preserving bijection
   between codes containing `iota(E_m)` and codes containing `iota(T)`. -/
theorem qary_d3_diagonal_core_classification (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) :
    maxCodeDim F m 2 = m - 1 ∧
      Nat.card {T : Submodule F (Fin m → F) // HasMinDist T 2 ∧ Module.finrank F T = m - 1} =
        (Fintype.card F - 1) ^ (m - 1) ∧
      (∀ C : Submodule F (Fin (2 * m) → F), IsQDiagCoherent F m 3 C →
        ∃! T : Submodule F (Fin m → F),
          (HasMinDist T 2 ∧ Module.finrank F T = m - 1) ∧
            C ⊓ diagonalSubspace F m = T.map (doublingMap F m)) ∧
      (∀ (T : Submodule F (Fin m → F)), HasMinDist T 2 → Module.finrank F T = m - 1 →
        ∀ d k : ℕ,
          Nat.card {C : Submodule F (Fin (2 * m) → F) //
              IsQDiagCoherent F m 3 C ∧ HasMinDist C d ∧
                C ⊓ diagonalSubspace F m = T.map (doublingMap F m) ∧ Module.finrank F C = k} =
            Nat.card {C : Submodule F (Fin (2 * m) → F) //
              IsQDiagCoherent F m 3 C ∧ HasMinDist C d ∧
                C ⊓ diagonalSubspace F m =
                  (zeroSumHyperplane F m).map (doublingMap F m) ∧
                Module.finrank F C = k}) := by
  sorry

/-- **Complete resolution of Problem 6.32 (no-cost vs one-symbol-loss dichotomy)**:
for every finite field `F` of size `q` and every `m >= 2`, with
`r_0 = hammingRedundancy q (2 * m)` and `r_* = qaryDiagRedundancy q m`:
1. `k_q(2 * m, 3) = 2 * m - r_0` and `maxDiagCoherentDim F m 3 = 2 * m - r_*` (attained for every
   fixed diagonal core `T <= F^m`).
2. **Characteristic `2` (`q` even)**: `maxDiagCoherentDim F m 3 = k_q(2 * m, 3)` universally for
   all `m >= 2` (recovering Kim's Theorem 6.6 at `q = 2` and extending it to all `q = 2^e`).
3. **Odd characteristic (`q` odd)**: `maxDiagCoherentDim F m 3 = k_q(2 * m, 3)` iff
   `2 * m <= q^(r_0 - 1) - 1`; when `q^(r_0 - 1) <= 2 * m` (e.g. `q = 3, m = 2`, `[4, 1, 4]_3`
   versus `k_3(4, 3) = 2`), `maxDiagCoherentDim F m 3 + 1 = k_q(2 * m, 3)`. -/
theorem problem_6_32_qary_nocost_dichotomy (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) :
    maxCodeDim F (2 * m) 3 = 2 * m - hammingRedundancy (Fintype.card F) (2 * m) ∧
      maxDiagCoherentDim F m 3 = 2 * m - qaryDiagRedundancy (Fintype.card F) m ∧
      (Fintype.card F % 2 = 0 → maxDiagCoherentDim F m 3 = maxCodeDim F (2 * m) 3) ∧
      (Fintype.card F % 2 = 1 →
        (maxDiagCoherentDim F m 3 = maxCodeDim F (2 * m) 3 ↔
          2 * m ≤ Fintype.card F ^ (hammingRedundancy (Fintype.card F) (2 * m) - 1) - 1) ∧
        (Fintype.card F ^ (hammingRedundancy (Fintype.card F) (2 * m) - 1) ≤ 2 * m →
          maxDiagCoherentDim F m 3 + 1 = maxCodeDim F (2 * m) 3)) := by
  sorry

/-- **Exact enumeration of extremal `q`-ary `3`-diagonal-coherent codes (Problem 6.32, generalizing
Kim's Theorem 6.7)**: for every finite field `F` of size `q` and every `m >= 2`, with
`r_* = qaryDiagRedundancy q m` and `L = (q^(r_* - 1) - 1) / (q - 1)`:
1. For every `[m, m - 1, >= 2]_q` diagonal core `T <= F^m`, the number `N_q(m; T)` of extremal
   `3`-diagonal-coherent codes `C <= F^(2 * m)` with `C cap Delta_m = iota(T)` and dimension
   `2 * m - r_*` is independent of `T` and satisfies
   `N_q(m; T) * glOrder q r_* = (q^r_* - 1) * (2^m * m! * cliqueMatchingCount L q m)`.
2. Summing over all `(q - 1)^(m - 1)` cores gives the total extremal count `N_q^tot(m)`:
   `N_q^tot(m) * glOrder q r_* =
   (q - 1)^(m - 1) * ((q^r_* - 1) * (2^m * m! * cliqueMatchingCount L q m))`.
3. Specializations: `cliqueMatchingCount L 2 m = C(L, m)` (recovering Kim's Theorem 6.7 at `q = 2`)
   and `cliqueMatchingCount L 3 m = 3^m * C(L, m)` (closed form at `q = 3`). -/
theorem problem_6_32_qary_enumeration (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) :
    let q := Fintype.card F
    let r := qaryDiagRedundancy q m
    let L := (q ^ (r - 1) - 1) / (q - 1)
    (∀ (T : Submodule F (Fin m → F)), HasMinDist T 2 → Module.finrank F T = m - 1 →
      Nat.card {C : Submodule F (Fin (2 * m) → F) //
          IsQDiagCoherent F m 3 C ∧ C ⊓ diagonalSubspace F m = T.map (doublingMap F m) ∧
            Module.finrank F C = 2 * m - r} * glOrder q r =
        (q ^ r - 1) * (2 ^ m * Nat.factorial m * cliqueMatchingCount L q m)) ∧
      Nat.card {C : Submodule F (Fin (2 * m) → F) //
          IsQDiagCoherent F m 3 C ∧ Module.finrank F C = 2 * m - r} * glOrder q r =
        (q - 1) ^ (m - 1) *
          ((q ^ r - 1) * (2 ^ m * Nat.factorial m * cliqueMatchingCount L q m)) ∧
      cliqueMatchingCount L 2 m = Nat.choose L m ∧
      cliqueMatchingCount L 3 m = 3 ^ m * Nat.choose L m := by
  sorry

/-- **Resolution of Problem 6.32, Part 4 (`q`-ary maximum distance classification)**:
For every finite field `F` of order `q` and every `m >= 2`:
1. Every `3`-diagonal-coherent code `C <= F^(2 * m)` has exact minimum distance `3` or `4`
   (`HasMinDist C 3` and `¬HasMinDist C 5`), since the diagonal core always contains weight-`2`
   vectors doubling to weight `4`.
2. An extremal `3`-diagonal-coherent code `C <= F^(2 * m)` of dimension `maxDiagCoherentDim F m 3`
   attains minimum distance `4` if and only if:
   - `q = 2` and `m = 2 ^ k` for some `k >= 1` (extended Hamming `[2^(k+1), 2^(k+1) - k - 2, 4]_2`,
     recovering Kim's Corollary 6.11), or
   - `q >= 4` is even and `m = q / 2 + 1` (regular hyperoval `[q + 2, q - 1, 4]_q` MDS code), or
   - `q >= 3` is odd and `m = (q + 1) / 2` (conic oval `[q + 1, q - 2, 4]_q` MDS code). -/
theorem problem_6_32_qary_max_distance (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) :
    (∀ C : Submodule F (Fin (2 * m) → F),
      IsQDiagCoherent F m 3 C → HasMinDist C 3 ∧ ¬HasMinDist C 5) ∧
      ((∃ C : Submodule F (Fin (2 * m) → F),
          IsQDiagCoherent F m 3 C ∧
            Module.finrank F C = maxDiagCoherentDim F m 3 ∧ HasMinDist C 4) ↔
        (Fintype.card F = 2 ∧ ∃ k : ℕ, 1 ≤ k ∧ m = 2 ^ k) ∨
          (Fintype.card F % 2 = 0 ∧ 4 ≤ Fintype.card F ∧ m = Fintype.card F / 2 + 1) ∨
          (Fintype.card F % 2 = 1 ∧ m = (Fintype.card F + 1) / 2)) := by
  sorry

end Arxiv261033676

end
