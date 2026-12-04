module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

namespace Arxiv261033676

open Equiv (sum_comp)
open Finset (card_bij card_erase_of_mem card_insert_of_notMem card_le_card card_le_univ card_map
  card_pair card_singleton card_univ disjoint_left filter_singleton filter_subset mem_biUnion
  mem_erase mem_filter mem_insert mem_powersetCard mem_product mem_singleton mem_union mem_univ
  mul_sum powersetCard subset_univ sum_add_distrib sum_bij sum_congr sum_const sum_eq_zero
  sum_insert sum_ite_eq' sum_le_sum sum_range_succ sum_singleton univ)
open Fintype (card card_coe card_congr card_le_of_injective card_prod card_sigma equivFin
  equivFinOfCardEq ofFinite one_lt_card)
open Function (Injective Surjective)
open LinearEquiv (finrank_eq)
open LinearMap (finrank_range_add_finrank_ker finrank_range_of_inj mem_ker)
open Module (card_eq_pow_finrank finrank finrank_fin_fun)
open Nat (card_eq_fintype_card)
open Submodule (coe_subtype eq_of_le_of_finrank_eq eq_top_of_finrank_eq
  exists_mem_ne_zero_of_ne_bot finrank_le finrank_quotient_add_finrank mem_comap mem_inf
  mem_span_singleton mkQ span span_singleton_le_iff_mem subset_span topEquiv)

/-!
# Extremal Diagonal-Coherent Linear Codes: Higher Distances, s-Fold Diagonals, and q-Ary Fields

Complete resolution of Problems 6.30, 6.31, and 6.32 of Jon-Lark Kim (arXiv:2610.33676v1) on
extremal linear codes coherent with a diagonal subspace:

1. **Problem 6.30 (Higher minimum distances)**: Negative in general via a dual sphere-packing
   obstruction applied to binary `[32, 11, >= 12]` codes (`(m, d) = (16, 12)`), together with the
   exact maximum diagonal intersection `64 < 128` realized by the length-`32` Gold trace code,
   universal affirmative no-loss theorems for all `d in {1, 2, 3, 4}`, all gap-at-most-`1` pairs,
   and all high distances `m < d <= 2 * m`, and general Plotkin and covering-radius bounds.
2. **Problem 6.31 (s-fold binary diagonal coherence)**: Exact `d = 3` dimension dichotomy for all
   `s >= 3` and `m >= 2` (via a self-contained constructive proof of Tannenbaum's zero-sum
   partition theorem for `F_2^r \ {0}`), specializations to `s = 3` and `s = 4`, and exact
   `GL_r(F_2)`-orbit enumeration in both regimes.
3. **Problem 6.32 (q-ary diagonal coherence)**: Classification and enumeration of all `(q-1)^(m-1)`
   diagonal cores, exact characteristic-`2` versus odd-characteristic no-loss dichotomy for all
   finite fields `F_q` and all `m >= 2`, exact fixed-core and total enumeration generalizing
   Theorem 6.7, and exact classification of extremal codes achieving minimum distance `4`
   generalizing Corollary 6.11.
-/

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

private lemma cz2 : card (ZMod 2) = 2 := ZMod.card 2

private lemma z2_01 (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl
private lemma z2_2 (x : ZMod 2) : x + x = 0 := by
  rcases z2_01 x with rfl | rfl <;> rfl
private lemma zmtwne (x : ZMod 2) : -x = x := by
  rcases z2_01 x with rfl | rfl <;> rfl
private lemma zmtwsu (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, zmtwne]
private lemma zmtwne1 (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases z2_01 x with rfl | rfl <;> simp
private lemma haeqsu {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (c : Fin n → F) :
    hammingNorm c = ∑ i : Fin n, if c i ≠ 0 then 1 else 0 := by
  rw [hammingNorm, Finset.card_filter]
private lemma z2_11 : (1 : ZMod 2) + 1 = 0 := rfl

private lemma nasu {F : Type*} [Field F] [Fintype F] {V : Type*}
    [AddCommGroup V] [Module F V] [Finite V] (C : Submodule F V) :
    Nat.card ↥C = card F ^ finrank F C := by
  classical
  have : Fintype V := ofFinite V
  exact (card_eq_fintype_card (α := ↥C)).trans (card_eq_pow_finrank (K := F) (V := ↥C))
private lemma fr_map {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {f : V →ₗ[F] W} (hf : Injective f) {S : Submodule F V} :
    finrank F ↥(S.map f) = finrank F S := by
  have heq : S.map f = LinearMap.range (f.comp S.subtype) := by ext y; simp
  rw [heq]
  exact finrank_range_of_inj (hf.comp Subtype.val_injective)
private lemma ex_sub {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (C : Submodule F V) {k : ℕ} (hk : k ≤ finrank F C) :
    ∃ D : Submodule F V, D ≤ C ∧ finrank F D = k := by
  let b := Module.finBasis F C
  let emb : Fin k ↪ Fin (finrank F C) :=
    ⟨fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  let v : Fin k → V := fun i => (b (emb i)).1
  have hli : LinearIndependent F v :=
    (b.linearIndependent.comp emb emb.injective).map' C.subtype C.ker_subtype
  refine ⟨span F (Set.range v), Submodule.span_le.2 ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (b (emb i)).2
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
private lemma fr_le {F : Type*} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    finrank F C ≤ n := by
  have h := finrank_le C
  rwa [finrank_fin_fun] at h
private lemma habo {F : Type*} [Semiring F] [DecidableEq F] {n : ℕ} (d : ℕ) :
    HasMinDist (⊥ : Submodule F (Fin n → F)) d := by
  intro c hc hne
  exact absurd hc hne
private lemma hamo {F : Type*} [Semiring F] [DecidableEq F] {n d₁ d₂ : ℕ}
    {C : Submodule F (Fin n → F)} (h : HasMinDist C d₂) (hd : d₁ ≤ d₂) :
    HasMinDist C d₁ :=
  fun c hc hne => le_trans hd (h c hc hne)
private lemma cobd (F : Type*) [Field F] [DecidableEq F] (n d : ℕ) :
    BddAbove {k : ℕ | ∃ C : Submodule F (Fin n → F), HasMinDist C d ∧ finrank F C = k} :=
  ⟨n, fun _ ⟨C, _, hk⟩ => hk ▸ fr_le C⟩
private lemma cono (F : Type*) [Field F] [DecidableEq F] (n d : ℕ) :
    {k : ℕ | ∃ C : Submodule F (Fin n → F), HasMinDist C d ∧ finrank F C = k}.Nonempty :=
  ⟨0, ⊥, habo d, finrank_bot F (Fin n → F)⟩
private lemma le_mCD {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}
    (C : Submodule F (Fin n → F)) (hC : HasMinDist C d) :
    finrank F C ≤ maxCodeDim F n d :=
  le_csSup (cobd F n d) ⟨C, hC, rfl⟩
private lemma ex_maxC (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d : ℕ) :
    ∃ C : Submodule F (Fin n → F), HasMinDist C d ∧ finrank F C = maxCodeDim F n d :=
  Nat.sSup_mem (cono F n d) (cobd F n d)
private lemma maleif (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d k : ℕ) :
    maxCodeDim F n d ≤ k ↔
      ∀ C : Submodule F (Fin n → F), HasMinDist C d → finrank F C ≤ k := by
  constructor
  · intro h C hC
    exact le_trans (le_mCD C hC) h
  · intro h
    rcases ex_maxC F n d with ⟨C, hC, hdim⟩
    exact hdim ▸ h C hC
private lemma malele (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ) :
    maxCodeDim F n d ≤ n :=
  (maleif F n d n).2 fun C _ => fr_le C
private lemma maeqze (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (h : n < d) : maxCodeDim F n d = 0 := by
  refine Nat.eq_zero_of_le_zero ((maleif F n d 0).2 fun C hC => ?_)
  by_contra hpos
  have hpos' : 0 < finrank F C := by omega
  have hne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos'
    exact lt_irrefl 0 hpos'
  rcases exists_mem_ne_zero_of_ne_bot hne with ⟨c, hc, hc0⟩
  have hw : d ≤ hammingNorm c := hC c hc hc0
  have hle : hammingNorm c ≤ n := by
    simpa [hammingNorm] using card_le_univ (univ.filter fun i : Fin n => c i ≠ 0)
  omega
private lemma maandi (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    maxCodeDim F n d₂ ≤ maxCodeDim F n d₁ := by
  rcases ex_maxC F n d₂ with ⟨C, hC, hdim⟩
  exact hdim ▸ le_mCD C (hamo hC hd)
private lemma mamole (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (d : ℕ) :
    maxCodeDim F n₁ d ≤ maxCodeDim F n₂ d := by
  rcases ex_maxC F n₁ d with ⟨C, hC, hdim⟩
  let pad : (Fin n₁ → F) →ₗ[F] (Fin n₂ → F) :=
    { toFun := fun u i => if h : i.1 < n₁ then u ⟨i.1, h⟩ else 0
      map_add' := fun u v => by
        ext i
        by_cases h : i.1 < n₁ <;> simp [h]
      map_smul' := fun a u => by
        ext i
        by_cases h : i.1 < n₁ <;> simp [h] }
  have hinj : Injective pad := by
    intro u v huv
    ext ⟨i, hi⟩
    have := congrFun huv ⟨i, Nat.lt_of_lt_of_le hi hn⟩
    simpa [pad, hi] using this
  have hwt : ∀ u : Fin n₁ → F, hammingNorm (pad u) = hammingNorm u := by
    intro u
    simp only [hammingNorm]
    refine card_bij (fun (i : Fin n₂) hi => ⟨i.1, by
      simp only [mem_filter, mem_univ, true_and, pad, LinearMap.coe_mk, AddHom.coe_mk] at hi
      by_contra hge
      simp [hge] at hi⟩) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and, pad, LinearMap.coe_mk, AddHom.coe_mk] at hi ⊢
      split_ifs at hi with hlt
      · exact hi
      · exact absurd rfl hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      refine ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hn⟩, ?_, Fin.ext rfl⟩
      simp only [mem_filter, mem_univ, true_and, pad, LinearMap.coe_mk,
        AddHom.coe_mk, j.2, ↓reduceDIte] at hj ⊢
      exact hj
  let C' := C.map pad
  have hC' : HasMinDist C' d := by
    rintro _ ⟨u, hu, rfl⟩ hne
    have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
    rw [hwt]
    exact hC u hu hu0
  have hfr : finrank F C' = finrank F C :=
    fr_map hinj
  rw [← hdim, ← hfr]
  exact le_mCD C' hC'
private lemma mapoof (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    1 ≤ maxCodeDim F n d := by
  have hn : 0 < n := lt_of_lt_of_le hd hdn
  let ones : Fin n → F := fun _ => 1
  have hones : ones ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hn⟩)
  let C : Submodule F (Fin n → F) := span F {ones}
  have hC : HasMinDist C d := by
    intro c hc hc0
    rw [mem_span_singleton] at hc
    rcases hc with ⟨a, rfl⟩
    have ha : a ≠ 0 := fun h0 => hc0 (by simp [h0])
    have hw : hammingNorm (a • ones) = n := by
      simp [hammingNorm, ones, Pi.smul_apply, smul_eq_mul, ha]
    omega
  have hfr : finrank F C = 1 := finrank_span_singleton hones
  exact hfr ▸ le_mCD C hC
private lemma hafo {F : Type*} [Semiring F] [DecidableEq F]
    (s m : ℕ) (u : Fin m → F) :
    hammingNorm (foldDiagMap F s m u) = s * hammingNorm u := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hammingNorm]
  simp only [hammingNorm, foldDiagMap, LinearMap.coe_mk, AddHom.coe_mk]
  let S := univ.filter fun j : Fin m => u j ≠ 0
  let T := univ.filter fun i : Fin (s * m) =>
    u ⟨i.1 % m, Nat.mod_lt i.1 hm⟩ ≠ 0
  change T.card = s * S.card
  rw [show s * S.card = (univ : Finset (Fin s)).card * S.card by simp, ← Finset.card_product]
  refine card_bij
    (fun (i : Fin (s * m)) _ =>
      (⟨i.1 / m, (Nat.div_lt_iff_lt_mul hm).2 i.2⟩, ⟨i.1 % m, Nat.mod_lt i.1 hm⟩))
    ?_ ?_ ?_
  · intro i hi
    simp only [T, mem_filter, mem_univ, true_and] at hi
    simp only [mem_product, mem_univ, S, mem_filter, true_and]
    exact hi
  · intro i₁ _ i₂ _ h
    have h1 : i₁.1 / m = i₂.1 / m := congrArg (fun p => p.1.1) h
    have h2 : i₁.1 % m = i₂.1 % m := congrArg (fun p => p.2.1) h
    refine Fin.ext ?_
    rw [← Nat.div_add_mod i₁.1 m, ← Nat.div_add_mod i₂.1 m, h1, h2]
  · rintro ⟨a, j⟩ hj
    simp only [mem_product, mem_univ, S, mem_filter, true_and] at hj
    have hlt : a.1 * m + j.1 < s * m := by
      calc a.1 * m + j.1 < a.1 * m + m := Nat.add_lt_add_left j.2 _
        _ = (a.1 + 1) * m := by ring
        _ ≤ s * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt a.2)
    have hdiv : (a.1 * m + j.1) / m = a.1 := by
      rw [mul_comm a.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.2, add_zero]
    have hmod : (a.1 * m + j.1) % m = j.1 := by
      rw [mul_comm a.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    refine ⟨⟨a.1 * m + j.1, hlt⟩, ?_, ?_⟩
    · simp only [T, mem_filter, mem_univ, true_and]
      convert hj using 2
      exact Fin.ext hmod
    · exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
private lemma foin (F : Type*) [Semiring F] {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    Injective (foldDiagMap F s m) := by
  intro u v huv
  ext j
  have hlt : j.1 < s * m := lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left m hs)
  have h := congrFun huv ⟨j.1, hlt⟩
  simp only [foldDiagMap, LinearMap.coe_mk, AddHom.coe_mk] at h
  convert h using 2 <;> exact Fin.ext (Nat.mod_eq_of_lt j.2).symm
private lemma dbl_inj (F : Type*) [Semiring F] (m : ℕ) :
    Injective (doublingMap F m) :=
  foin F (by omega) m
private lemma wt_dbl {F : Type*} [Semiring F] [DecidableEq F]
    (m : ℕ) (u : Fin m → F) :
    hammingNorm (doublingMap F m u) = 2 * hammingNorm u :=
  hafo 2 m u
private lemma dbl_fst {F : Type*} [Semiring F] {m : ℕ}
    (u : Fin m → F) (j : Fin m) :
    doublingMap F m u ⟨j.1, by omega⟩ = u j := by
  simp only [doublingMap, foldDiagMap, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt j.2)
private lemma dbl_snd {F : Type*} [Semiring F] {m : ℕ}
    (u : Fin m → F) (j : Fin m) :
    doublingMap F m u ⟨m + j.1, by omega⟩ = u j := by
  simp only [doublingMap, foldDiagMap, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  apply Fin.ext
  change (m + j.1) % m = j.1
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
private lemma mediif {F : Type*} [Semiring F] {m : ℕ}
    (c : Fin (2 * m) → F) :
    c ∈ diagonalSubspace F m ↔
      ∀ j : Fin m, c ⟨j.1, by omega⟩ = c ⟨m + j.1, by omega⟩ := by
  constructor
  · rintro ⟨u, rfl⟩ j
    change doublingMap F m u ⟨j.1, _⟩ = doublingMap F m u ⟨m + j.1, _⟩
    rw [dbl_fst, dbl_snd]
  · intro h
    refine ⟨fun j => c ⟨j.1, by omega⟩, ?_⟩
    ext ⟨i, hi⟩
    by_cases hlt : i < m
    · change c ⟨i % m, _⟩ = c ⟨i, hi⟩
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt hlt)
    · have hge : m ≤ i := Nat.le_of_not_lt hlt
      have hsub : i - m < m := by omega
      have hmod : i % m = i - m := by
        have heq : i = m + (i - m) := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
      change c ⟨i % m, _⟩ = c ⟨i, hi⟩
      have hj := h ⟨i - m, hsub⟩
      have h1 : (⟨i % m, Nat.lt_of_lt_of_le (Nat.mod_lt i (by omega)) (by omega)⟩ :
          Fin (2 * m)) = ⟨i - m, by omega⟩ := Fin.ext hmod
      have h2 : (⟨m + (i - m), by omega⟩ : Fin (2 * m)) = ⟨i, hi⟩ := Fin.ext (Nat.add_sub_of_le hge)
      rw [h1, hj, h2]
private lemma sfprha {F : Type*} [Field F] [DecidableEq F]
    {s m d : ℕ} (hs : 1 ≤ s) {C : Submodule F (Fin (s * m) → F)} (hC : HasMinDist C d) :
    HasMinDist (C.comap (foldDiagMap F s m)) ((d + s - 1) / s) := by
  intro u hu hu0
  have hiu0 : foldDiagMap F s m u ≠ 0 := fun h =>
    hu0 (foin F hs m (h.trans (map_zero _).symm))
  have hw := hC _ hu hiu0
  rw [hafo] at hw
  exact (Nat.div_le_iff_le_mul_add_pred hs).2 (by omega)
private lemma cofofi {F : Type*} [Field F]
    {s m : ℕ} (hs : 1 ≤ s) (C : Submodule F (Fin (s * m) → F)) :
    finrank F ↥(C ⊓ foldDiagSubspace F s m) =
      finrank F ↥(C.comap (foldDiagMap F s m)) := by
  have heq : C ⊓ foldDiagSubspace F s m =
      (C.comap (foldDiagMap F s m)).map (foldDiagMap F s m) := by
    ext x
    simp only [mem_inf, foldDiagSubspace, LinearMap.mem_range, Submodule.mem_map, mem_comap]
    constructor
    · rintro ⟨hx, u, rfl⟩
      exact ⟨u, hx, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, u, rfl⟩
  rw [heq, fr_map (foin F hs m)]
private lemma sfdifi {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s m d : ℕ} (hs : 1 ≤ s) {C : Submodule F (Fin (s * m) → F)} (hC : HasMinDist C d) :
    finrank F ↥(C ⊓ foldDiagSubspace F s m) ≤
      maxCodeDim F m ((d + s - 1) / s) := by
  rw [cofofi hs C]
  exact le_mCD _ (sfprha hs hC)
private lemma isiffi {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (m d : ℕ) (C : Submodule F (Fin (2 * m) → F)) :
    IsQDiagCoherent F m d C ↔
      HasMinDist C d ∧
        finrank F ↥(C ⊓ diagonalSubspace F m) = maxCodeDim F m ((d + 1) / 2) := by
  unfold IsQDiagCoherent
  rw [nasu]
  exact and_congr_right fun _ =>
    Nat.pow_right_injective (one_lt_card (α := F)) |>.eq_iff
private lemma qcoh_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} {C : Submodule F (Fin (2 * m) → F)} (hC : HasMinDist C d)
    {T : Submodule F (Fin m → F)} (hT : T.map (doublingMap F m) ≤ C)
    (hdim : finrank F T = maxCodeDim F m ((d + 1) / 2)) :
    IsQDiagCoherent F m d C := by
  rw [isiffi]
  refine ⟨hC, le_antisymm ?_ ?_⟩
  · have hsf := sfdifi (s := 2) (by omega) hC
    have heq : (d + 2 - 1) / 2 = (d + 1) / 2 := by omega
    rwa [heq] at hsf
  · have hsub : T.map (doublingMap F m) ≤ C ⊓ diagonalSubspace F m :=
      le_inf hT (fun _ ⟨u, _, hu⟩ => ⟨u, hu⟩)
    have hfr : finrank F ↥(T.map (doublingMap F m)) = finrank F T :=
      fr_map (dbl_inj F m)
    rw [← hdim, ← hfr]
    exact Submodule.finrank_mono hsub
private lemma dibd (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m d : ℕ) :
    BddAbove {k : ℕ | ∃ C : Submodule F (Fin (2 * m) → F),
      IsQDiagCoherent F m d C ∧ finrank F C = k} :=
  ⟨2 * m, fun _ ⟨C, _, hk⟩ => hk ▸ fr_le C⟩
private lemma dino (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m d : ℕ) :
    {k : ℕ | ∃ C : Submodule F (Fin (2 * m) → F),
      IsQDiagCoherent F m d C ∧ finrank F C = k}.Nonempty := by
  rcases ex_maxC F m ((d + 1) / 2) with ⟨T, hT, hTdim⟩
  let C := T.map (doublingMap F m)
  have hC : HasMinDist C d := by
    rintro _ ⟨u, hu, rfl⟩ hne
    have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
    have hw := hT u hu hu0
    rw [wt_dbl]
    omega
  exact ⟨finrank F C, C, qcoh_le hC le_rfl hTdim, rfl⟩
private lemma lema {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} (C : Submodule F (Fin (2 * m) → F)) (hC : IsQDiagCoherent F m d C) :
    finrank F C ≤ maxDiagCoherentDim F m d :=
  le_csSup (dibd F m d) ⟨C, hC, rfl⟩
private lemma exatma (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (m d : ℕ) :
    ∃ C : Submodule F (Fin (2 * m) → F),
      IsQDiagCoherent F m d C ∧ finrank F C = maxDiagCoherentDim F m d :=
  Nat.sSup_mem (dino F m d) (dibd F m d)
private lemma mDC_le (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (m d : ℕ) :
    maxDiagCoherentDim F m d ≤ maxCodeDim F (2 * m) d := by
  rcases exatma F m d with ⟨C, hC, hdim⟩
  exact hdim ▸ le_mCD C hC.1

private lemma fr_dual {F : Type*} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    finrank F C + finrank F ↥(dualCode C) = n := by
  let evalMap : (Fin n → F) →ₗ[F] Module.Dual F C :=
    { toFun := fun x =>
        { toFun := fun c => ∑ i : Fin n, x i * c.1 i
          map_add' := fun c₁ c₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, sum_add_distrib]
          map_smul' := fun a c => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
            refine sum_congr rfl fun i _ => ?_
            ring }
      map_add' := fun x y => by
        ext c
        simp [add_mul, sum_add_distrib]
      map_smul' := fun a x => by
        ext c
        simp [mul_assoc, mul_sum] }
  have hker : LinearMap.ker evalMap = dualCode C := by
    ext x
    simp only [mem_ker, LinearMap.ext_iff, Module.Dual, LinearMap.zero_apply,
      evalMap, LinearMap.coe_mk, AddHom.coe_mk, Subtype.forall]
    rfl
  have hsurj : Surjective evalMap := by
    intro φ
    rcases C.subtype.exists_leftInverse_of_injective C.ker_subtype with ⟨g, hg⟩
    let ψ : (Fin n → F) →ₗ[F] F := φ.comp g
    refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
    ext ⟨c, hc⟩
    simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk]
    have hrepr : c = ∑ i : Fin n, c i • Pi.single i (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hψ : ψ c = ∑ i : Fin n, ψ (Pi.single i 1) * c i := by
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [← hψ]
    change φ ((g.comp C.subtype) ⟨c, hc⟩) = φ ⟨c, hc⟩
    rw [hg]; rfl
  have hrng : finrank F (LinearMap.range evalMap) = finrank F C := by
    have hdual : finrank F (Module.Dual F C) = finrank F C :=
      finrank_eq (Module.finBasis F C).toDualEquiv.symm
    rw [LinearMap.range_eq_top.2 hsurj, finrank_eq topEquiv, hdual]
  have hrn := finrank_range_add_finrank_ker evalMap
  rw [hrng, hker, finrank_fin_fun] at hrn
  exact hrn
private lemma ledudu {F : Type*} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    C ≤ dualCode (dualCode C) := by
  intro c hc x hx
  have := hx c hc
  rw [← this]
  exact sum_congr rfl fun i _ => mul_comm (c i) (x i)
private lemma dudu {F : Type*} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) :
    dualCode (dualCode C) = C := by
  refine (eq_of_le_of_finrank_eq (ledudu C) ?_).symm
  have h1 := fr_dual C
  have h2 := fr_dual (dualCode C)
  omega

private lemma bin_sp {n e : ℕ}
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : HasMinDist C (2 * e + 1)) :
    ∑ j ∈ Finset.range (e + 1), Nat.choose n j ≤ 2 ^ (n - finrank (ZMod 2) C) := by
  classical
  let ball : Finset (Fin n → ZMod 2) := univ.filter fun v => hammingNorm v ≤ e
  have hcard : ball.card = ∑ j ∈ Finset.range (e + 1), Nat.choose n j := by
    have hpart : ball = (Finset.range (e + 1)).biUnion
        (fun j => univ.filter fun v : Fin n → ZMod 2 => hammingNorm v = j) := by
      ext v
      simp only [ball, mem_filter, mem_univ, true_and, mem_biUnion, Finset.mem_range]
      exact ⟨fun h => ⟨hammingNorm v, by omega, rfl⟩, fun ⟨j, hj, hv⟩ => by omega⟩
    rw [hpart, Finset.card_biUnion]
    · refine sum_congr rfl fun j _ => ?_
      refine (card_bij
        (fun (v : Fin n → ZMod 2) _ => univ.filter fun i => v i ≠ 0)
        ?_ ?_ ?_).trans (Finset.card_powersetCard j univ |>.trans (by simp))
      · intro v hv
        simp only [mem_filter, mem_univ, true_and, hammingNorm] at hv
        simp [mem_powersetCard, hv]
      · intro v₁ _ v₂ _ h
        ext i
        have hi := Finset.ext_iff.1 h i
        simp only [mem_filter, mem_univ, true_and, zmtwne1] at hi
        rcases z2_01 (v₁ i) with h1 | h1 <;>
          rcases z2_01 (v₂ i) with h2 | h2 <;> simp_all
      · intro S hS
        simp only [mem_powersetCard, subset_univ, true_and] at hS
        refine ⟨fun i => if i ∈ S then 1 else 0, ?_, ?_⟩
        · simp [hammingNorm, hS]
        · ext i
          simp
    · intro j₁ _ j₂ _ hne
      refine disjoint_left.2 fun v hv1 hv2 => hne ?_
      simp only [mem_filter, mem_univ, true_and] at hv1 hv2
      exact hv1.symm.trans hv2
  have hinj : Set.InjOn (mkQ C) ↑ball := by
    intro u hu v hv huv
    simp only [Finset.mem_coe, ball, mem_filter, mem_univ, true_and] at hu hv
    have hmem : u - v ∈ C := by
      rw [← Submodule.Quotient.eq]
      exact huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.2 hne
    have hw := hC (u - v) hmem hsub
    have hle : hammingNorm (u - v) ≤ hammingNorm u + hammingNorm v := by
      calc hammingNorm (u - v) = hammingDist u v := by
            rw [hammingDist_comm, hammingDist_eq_hammingNorm]; congr 1; abel
        _ ≤ hammingDist u 0 + hammingDist 0 v := hammingDist_triangle u 0 v
        _ = hammingNorm u + hammingNorm v := by
            simp [hammingDist_zero_right, hammingDist_zero_left]
    omega
  have hle_quot : ball.card ≤ card (Fin n → ZMod 2) / card C := by
    have h1 : ball.card ≤ card ((Fin n → ZMod 2) ⧸ C) := by
      rw [← card_coe]
      exact card_le_of_injective (fun x : ball => mkQ C x.1)
        (fun a b hab => Subtype.ext (hinj a.2 b.2 hab))
    have h2 : card (Fin n → ZMod 2) =
        card C * card ((Fin n → ZMod 2) ⧸ C) := by
      have hnc := Submodule.card_eq_card_quotient_mul_card C
      simp only [card_eq_fintype_card] at hnc
      linarith
    have hcpos : 0 < card C := Fintype.card_pos
    rw [h2, Nat.mul_div_cancel_left _ hcpos]
    exact h1
  have hquot : card (Fin n → ZMod 2) / card C =
      2 ^ (n - finrank (ZMod 2) C) := by
    have hfc : card C = 2 ^ finrank (ZMod 2) C := by
      rw [card_eq_pow_finrank (K := ZMod 2), cz2]
    have hfn : card (Fin n → ZMod 2) = 2 ^ n := by simp
    rw [hfn, hfc, Nat.pow_div (fr_le C) (by omega)]
  rw [← hcard, ← hquot]
  exact hle_quot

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
  let diffMap : (Fin (2 * m) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun c j => c ⟨j.1, by omega⟩ + c ⟨m + j.1, by omega⟩
      map_add' := fun c₁ c₂ => by ext j; simp; ring
      map_smul' := fun a c => by ext j; simp [mul_add] }
  let res : C →ₗ[ZMod 2] (Fin m → ZMod 2) := diffMap.comp C.subtype
  let V : Submodule (ZMod 2) (Fin m → ZMod 2) := LinearMap.range res
  have hker : finrank (ZMod 2) (LinearMap.ker res) =
      finrank (ZMod 2) ↥(C ⊓ diagonalSubspace (ZMod 2) m) := by
    have hmap : (LinearMap.ker res).map C.subtype = C ⊓ diagonalSubspace (ZMod 2) m := by
      ext c
      simp only [Submodule.mem_map, mem_ker, coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right, mem_inf, res, diffMap, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, mediif]
      refine ⟨fun ⟨hc, h0⟩ => ⟨hc, fun j => ?_⟩, fun ⟨hc, heq⟩ => ⟨hc, ?_⟩⟩
      · have hj := congrFun h0 j
        simp only [Pi.zero_apply] at hj
        have := congrArg (· + c ⟨m + j.1, by omega⟩) hj
        rwa [add_assoc, z2_2, add_zero, zero_add] at this
      · ext j
        simp [heq j, z2_2]
    rw [← hmap, fr_map Subtype.val_injective]
  have hdimV : finrank (ZMod 2) V =
      finrank (ZMod 2) C -
        finrank (ZMod 2) ↥(C ⊓ diagonalSubspace (ZMod 2) m) := by
    have hrn := finrank_range_add_finrank_ker res
    change finrank (ZMod 2) V + finrank (ZMod 2) (LinearMap.ker res) =
      finrank (ZMod 2) C at hrn
    rw [hker] at hrn
    omega
  have hVperp : HasMinDist (dualCode V) (2 * e + 1) := by
    intro x hx hx0
    have hmem : doublingMap (ZMod 2) m x ∈ dualCode C := by
      intro c hc
      have hsplit : ∑ i : Fin (2 * m), doublingMap (ZMod 2) m x i * c i =
          ∑ j : Fin m, x j * (c ⟨j.1, by omega⟩ + c ⟨m + j.1, by omega⟩) := by
        have h2m : 2 * m = m + m := Nat.two_mul m
        let eqv : Fin (m + m) ≃ Fin (2 * m) := finCongr h2m.symm
        rw [← sum_comp eqv (fun i => doublingMap (ZMod 2) m x i * c i), Fin.sum_univ_add]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        have h1 : doublingMap (ZMod 2) m x (eqv (Fin.castAdd m j)) = x j :=
          dbl_fst x j
        have h2 : doublingMap (ZMod 2) m x (eqv (Fin.natAdd m j)) = x j :=
          dbl_snd x j
        rw [h1, h2, ← mul_add]
        rfl
      rw [hsplit]
      exact hx (res ⟨c, hc⟩) ⟨⟨c, hc⟩, rfl⟩
    have hne : doublingMap (ZMod 2) m x ≠ 0 := fun h0 =>
      hx0 (dbl_inj (ZMod 2) m (h0.trans (map_zero _).symm))
    have hw := hdual _ hmem hne
    rw [wt_dbl] at hw
    omega
  have hsp := bin_sp (dualCode V) hVperp
  have hred : m - finrank (ZMod 2) ↥(dualCode V) = finrank (ZMod 2) V := by
    have := fr_dual V
    omega
  rwa [hred, hdimV] at hsp

private lemma shon {F : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    (C : Submodule F (Fin (n + 1) → F)) (hC : HasMinDist C d) :
    ∃ C' : Submodule F (Fin n → F), HasMinDist C' d ∧ finrank F C - 1 ≤ finrank F C' := by
  let lastCoord : C →ₗ[F] F :=
    { toFun := fun c => c.1 (Fin.last n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let K := LinearMap.ker lastCoord
  have hKdim : finrank F C - 1 ≤ finrank F K := by
    have hrn := finrank_range_add_finrank_ker lastCoord
    have hrle : finrank F (LinearMap.range lastCoord) ≤ 1 := by
      have := finrank_le (LinearMap.range lastCoord)
      rwa [Module.finrank_self] at this
    change finrank F (LinearMap.range lastCoord) + finrank F K =
      finrank F C at hrn
    omega
  let proj : K →ₗ[F] (Fin n → F) :=
    { toFun := fun c i => c.1.1 i.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Injective proj := by
    intro a b hab
    refine Subtype.ext (Subtype.ext ?_)
    ext i
    refine Fin.lastCases ?_ (fun j => congrFun hab j) i
    have ha : a.1.1 (Fin.last n) = 0 := a.2
    have hb : b.1.1 (Fin.last n) = 0 := b.2
    rw [ha, hb]
  refine ⟨LinearMap.range proj, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ hne
    have ha0 : a.1.1 ≠ 0 := fun h0 => hne (by ext i; exact congrFun h0 i.castSucc)
    have hwt : hammingNorm a.1.1 = hammingNorm (proj a) := by
      have hlast : a.1.1 (Fin.last n) = 0 := a.2
      have : (univ.filter fun i : Fin (n + 1) => a.1.1 i ≠ 0).card =
          (univ.filter fun j : Fin n => a.1.1 j.castSucc ≠ 0).card := by
        refine card_bij
          (fun (i : Fin (n + 1)) hi => i.castPred (by
            rintro rfl
            simp [hlast] at hi))
          (fun i hi => by
            simp only [mem_filter, mem_univ, true_and] at hi ⊢
            exact hi)
          (fun i₁ hi₁ i₂ hi₂ h => by
            have := congrArg Fin.castSucc h
            simpa using this)
          (fun j hj => ⟨j.castSucc, by simpa using hj, by simp⟩)
      simpa [hammingNorm, proj] using this
    rw [← hwt]
    exact hC a.1.1 a.1.2 ha0
  · rwa [finrank_range_of_inj hinj]
private lemma masule (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ) :
    maxCodeDim F (n + 1) d ≤ maxCodeDim F n d + 1 := by
  rcases ex_maxC F (n + 1) d with ⟨C, hC, hdim⟩
  rcases shon C hC with ⟨C', hC', hfr⟩
  have := le_mCD C' hC'
  omega
private lemma maadle (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n t d : ℕ) :
    maxCodeDim F (n + t) d ≤ maxCodeDim F n d + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    exact (masule F (n + t) d).trans (by omega)
private lemma dulowe {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d r : ℕ} (hrn : r ≤ n) (C : Submodule F (Fin n → F)) (hC : HasMinDist C d)
    {z : Fin n → F} (hz : z ∈ dualCode C) (hz0 : z ≠ 0) (hw : hammingNorm z ≤ r) :
    finrank F C + 1 - r ≤ maxCodeDim F (n - r) d := by
  classical
  let S : Finset (Fin n) := univ.filter fun i => z i ≠ 0
  have hSne : S.Nonempty := by
    rcases Function.ne_iff.1 hz0 with ⟨i, hi⟩
    exact ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
  rcases hSne with ⟨i₀, hi₀⟩
  have hzi₀ : z i₀ ≠ 0 := (mem_filter.1 hi₀).2
  let J : Finset (Fin n) := S.erase i₀
  have hScard : S.card = hammingNorm z := rfl
  have hJcard : J.card + 1 = S.card := Finset.card_erase_add_one hi₀
  let resJ : C →ₗ[F] (J → F) :=
    { toFun := fun c j => c.1 j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let K := LinearMap.ker resJ
  have hKdim : finrank F C - J.card ≤ finrank F K := by
    have hrn' := finrank_range_add_finrank_ker resJ
    have hrle : finrank F (LinearMap.range resJ) ≤ J.card := by
      have := finrank_le (LinearMap.range resJ)
      simpa using this
    change finrank F (LinearMap.range resJ) + finrank F K =
      finrank F C at hrn'
    omega
  have hvanish : ∀ c : K, ∀ i ∈ S, c.1.1 i = 0 := by
    intro c i hi
    by_cases hii : i = i₀
    · subst hii
      have horth := hz c.1.1 c.1.2
      have hsum : ∑ k : Fin n, z k * c.1.1 k = z i * c.1.1 i := by
        refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun h => absurd (mem_univ i) h)
        by_cases hzk : z k = 0
        · simp [hzk]
        · have hkJ : k ∈ J := mem_erase.2 ⟨hk, mem_filter.2 ⟨mem_univ k, hzk⟩⟩
          have hck : c.1.1 k = 0 := congrFun c.2 ⟨k, hkJ⟩
          simp [hck]
      rw [hsum] at horth
      exact (mul_eq_zero.1 horth).resolve_left hzi₀
    · exact congrFun c.2 ⟨i, mem_erase.2 ⟨hii, hi⟩⟩
  let Sc : Finset (Fin n) := Sᶜ
  have hSccard : Sc.card = n - S.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  let eqSc : Fin (n - S.card) ≃ Sc :=
    (equivFinOfCardEq (by simp [hSccard])).symm
  let proj : K →ₗ[F] (Fin (n - S.card) → F) :=
    { toFun := fun c t => c.1.1 (eqSc t).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hwt : ∀ c : K, hammingNorm (proj c) = hammingNorm c.1.1 := by
    intro c
    simp only [hammingNorm, proj, LinearMap.coe_mk, AddHom.coe_mk]
    refine card_bij (fun t _ => (eqSc t).1) ?_ ?_ ?_
    · intro t ht
      simpa using ht
    · intro t₁ _ t₂ _ h
      exact eqSc.injective (Subtype.ext h)
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      have hiSc : i ∈ Sc := by
        rw [Finset.mem_compl]
        intro hiS
        exact hi (hvanish c i hiS)
      refine ⟨eqSc.symm ⟨i, hiSc⟩, ?_, by simp⟩
      simp [hi]
  have hinj : Injective proj := by
    intro a b hab
    have h0 : proj (a - b) = 0 := funext fun t => sub_eq_zero.2 (congrFun hab t)
    have hw0 : hammingNorm (a - b).1.1 = 0 := by rw [← hwt (a - b), h0, hammingNorm_zero]
    exact sub_eq_zero.1 (Subtype.ext (Subtype.ext (hammingNorm_eq_zero.1 hw0)))
  have hcode : HasMinDist (LinearMap.range proj) d := by
    rintro _ ⟨c, rfl⟩ hne
    have hc0 : c.1.1 ≠ 0 := fun h0 => hne (by ext t; exact congrFun h0 (eqSc t).1)
    rw [hwt]
    exact hC c.1.1 c.1.2 hc0
  have hle1 : finrank F K ≤ maxCodeDim F (n - S.card) d := by
    rw [← finrank_range_of_inj hinj]
    exact le_mCD (LinearMap.range proj) hcode
  have hle2 : maxCodeDim F (n - S.card) d ≤ maxCodeDim F (n - r) d + (r - S.card) := by
    have heq : n - S.card = (n - r) + (r - S.card) := by omega
    rw [heq]
    exact maadle F (n - r) (r - S.card) d
  omega
private lemma zmtwsu1 {n : ℕ} (c : Fin n → ZMod 2) :
    ∑ i : Fin n, c i = 0 ↔ Even (hammingNorm c) := by
  classical
  have hsum : ∑ i : Fin n, c i = (hammingNorm c : ZMod 2) := by
    simp only [hammingNorm]
    rw [← Finset.sum_filter_ne_zero]
    have : ∀ i ∈ univ.filter (fun i : Fin n => c i ≠ 0), c i = 1 :=
      fun i hi => (zmtwne1 (c i)).1 (mem_filter.1 hi).2
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
private lemma par_ext {n t : ℕ} (ht : 1 ≤ t)
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : HasMinDist C (2 * t - 1)) :
    ∃ E : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2),
      HasMinDist E (2 * t) ∧ finrank (ZMod 2) E = finrank (ZMod 2) C ∧
        ∀ c ∈ E, Even (hammingNorm c) := by
  let extMap : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) :=
    { toFun := fun c => Fin.snoc c (∑ i : Fin n, c i)
      map_add' := fun u v => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last, sum_add_distrib]
        · simp [Fin.snoc_castSucc]
      map_smul' := fun a u => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [Fin.snoc_last, mul_sum]
        · simp [Fin.snoc_castSucc] }
  have hinj : Injective extMap := by
    intro u v huv
    ext j
    have := congrFun huv j.castSucc
    simpa [extMap, Fin.snoc_castSucc] using this
  have hev : ∀ u : Fin n → ZMod 2, Even (hammingNorm (extMap u)) := by
    intro u
    rw [← zmtwsu1]
    simp [extMap, Fin.sum_univ_castSucc, z2_2]
  have hge : ∀ u : Fin n → ZMod 2, hammingNorm u ≤ hammingNorm (extMap u) := by
    intro u
    simp only [hammingNorm]
    refine Finset.card_le_card_of_injOn Fin.castSucc (fun j hj => ?_)
      (fun _ _ _ _ h => Fin.castSucc_injective n h)
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, extMap,
      LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc] at hj ⊢
    exact hj
  refine ⟨C.map extMap, ?_, fr_map hinj, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ hne
    have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
    have hw : 2 * t - 1 ≤ hammingNorm (extMap u) := le_trans (hC u hu hu0) (hge u)
    rcases hev u with ⟨m, hm⟩
    omega
  · rintro _ ⟨u, _, rfl⟩
    exact hev u
private lemma ex_even {n t : ℕ} (ht : 1 ≤ t)
    (C : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2)) (hC : HasMinDist C (2 * t)) :
    ∃ E : Submodule (ZMod 2) (Fin (n + 1) → ZMod 2),
      HasMinDist E (2 * t) ∧ finrank (ZMod 2) E = finrank (ZMod 2) C ∧
        ∀ c ∈ E, Even (hammingNorm c) := by
  let punc : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun c j => c j.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hwt : ∀ c : Fin (n + 1) → ZMod 2, hammingNorm c ≤ hammingNorm (punc c) + 1 := by
    intro c
    have hsplit : hammingNorm c =
        hammingNorm (punc c) + (if c (Fin.last n) = 0 then 0 else 1) := by
      simp only [hammingNorm, punc, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : c (Fin.last n) = 0
      · have h1 : (univ.filter fun i : Fin (n + 1) => c i ≠ 0).card =
            (univ.filter fun j : Fin n => c j.castSucc ≠ 0).card := by
          refine card_bij
            (fun i hi => i.castPred (by rintro rfl; simp [h] at hi))
            (fun i hi => by simpa using hi)
            (fun _ _ _ _ heq => by simpa using congrArg Fin.castSucc heq)
            (fun j hj => ⟨j.castSucc, by simpa using hj, by simp⟩)
        rw [h1]
        simp [h]
      · have h1 : (univ.filter fun i : Fin (n + 1) => c i ≠ 0) =
            insert (Fin.last n)
              ((univ.filter fun j : Fin n => c j.castSucc ≠ 0).map
                ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [h]
          · simp [Fin.castSucc_ne_last]
        rw [h1, card_insert_of_notMem, card_map]
        · simp [h]
        · simp [Fin.castSucc_ne_last]
    split_ifs at hsplit <;> omega
  have hinj : Set.InjOn punc C := by
    intro a ha b hb hab
    by_contra hne
    have hsub : a - b ≠ 0 := sub_ne_zero.2 hne
    have hw := hC (a - b) (C.sub_mem ha hb) hsub
    have hp : punc (a - b) = 0 := by rw [map_sub, sub_eq_zero.2 hab]
    have hle := hwt (a - b)
    rw [hp, hammingNorm_zero] at hle
    omega
  have hpC : HasMinDist (C.map punc) (2 * t - 1) := by
    rintro _ ⟨c, hc, rfl⟩ hne
    have hc0 : c ≠ 0 := fun h0 => hne (by simp [h0])
    have hw := hC c hc hc0
    have hle := hwt c
    omega
  have hfr : finrank (ZMod 2) (C.map punc) = finrank (ZMod 2) C := by
    have hinj' : Injective (punc.comp C.subtype) :=
      fun a b h => Subtype.ext (hinj a.2 b.2 h)
    have hrng : C.map punc = LinearMap.range (punc.comp C.subtype) := by
      ext y; simp
    rw [hrng, finrank_range_of_inj hinj']
  rcases par_ext ht (C.map punc) hpC with ⟨E, hE, hEfr, hEev⟩
  exact ⟨E, hE, hEfr.trans hfr, hEev⟩
private lemma bin_res {n d w : ℕ}
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : HasMinDist C d)
    {c₀ : Fin n → ZMod 2} (hc₀ : c₀ ∈ C) (hc₀0 : c₀ ≠ 0)
    (hw : hammingNorm c₀ = w) (hw2d : w < 2 * d) :
    ∃ R : Submodule (ZMod 2) (Fin (n - w) → ZMod 2),
      HasMinDist R (d - w / 2) ∧ finrank (ZMod 2) R = finrank (ZMod 2) C - 1 := by
  classical
  let Z : Finset (Fin n) := univ.filter fun i => c₀ i = 0
  have hZcard : Z.card = n - w := by
    have htot : Z.card + hammingNorm c₀ = n := by
      simpa [Z, hammingNorm] using
        Finset.card_filter_add_card_filter_not (s := univ)
          (p := fun i : Fin n => c₀ i = 0)
    omega
  let eqZ : Fin (n - w) ≃ Z := (equivFinOfCardEq (by simp [hZcard])).symm
  let res : C →ₗ[ZMod 2] (Fin (n - w) → ZMod 2) :=
    { toFun := fun c t => c.1 (eqZ t).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsum_wt : ∀ c : Fin n → ZMod 2,
      hammingNorm c + hammingNorm (c + c₀) = 2 * hammingNorm (fun t => c (eqZ t).1) + w := by
    intro c
    have hpoint : ∀ i : Fin n, (if c i ≠ 0 then 1 else 0) + (if (c + c₀) i ≠ 0 then 1 else 0) =
          (if c₀ i = 0 then 2 * (if c i ≠ 0 then 1 else 0) else 1) := by
      intro i
      simp only [Pi.add_apply]
      rcases z2_01 (c i) with hc | hc <;>
        rcases z2_01 (c₀ i) with h0 | h0 <;>
        simp [hc, h0, z2_11]
    have hlhs : hammingNorm c + hammingNorm (c + c₀) =
        ∑ i : Fin n, ((if c i ≠ 0 then 1 else 0) + (if (c + c₀) i ≠ 0 then 1 else 0)) := by
      rw [sum_add_distrib]
      simp [haeqsu]
    rw [hlhs, sum_congr rfl fun i _ => hpoint i]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin n => c₀ i = 0)]
    have hpart2 : ∑ i ∈ univ.filter (fun i : Fin n => ¬c₀ i = 0),
        (if c₀ i = 0 then 2 * (if c i ≠ 0 then 1 else 0) else 1) = w := by
      have : ∀ i ∈ univ.filter (fun i : Fin n => ¬c₀ i = 0),
          (if c₀ i = 0 then 2 * (if c i ≠ 0 then 1 else 0) else 1) = 1 := by
        intro i hi
        simp [(mem_filter.1 hi).2]
      rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_one, ← hw]
      rfl
    have hpart1 : ∑ i ∈ Z, (if c₀ i = 0 then 2 * (if c i ≠ 0 then 1 else 0) else 1) =
          2 * hammingNorm (fun t => c (eqZ t).1) := by
      have : ∀ i ∈ Z, (if c₀ i = 0 then 2 * (if c i ≠ 0 then 1 else 0) else 1) =
            2 * (if c i ≠ 0 then 1 else 0) := by
        intro i hi
        simp [(mem_filter.1 hi).2]
      rw [sum_congr rfl this, ← mul_sum]
      congr 1
      have hbij : ∑ t : Fin (n - w), (if c (eqZ t).1 ≠ 0 then 1 else 0) =
          ∑ i ∈ Z, (if c i ≠ 0 then 1 else 0) := by
        rw [← Finset.sum_coe_sort Z]
        exact sum_comp eqZ (fun z : Z => if c z.1 ≠ 0 then 1 else 0)
      rw [← hbij]
      simp [haeqsu]
    change (∑ i ∈ Z, _) + _ = _
    rw [hpart1, hpart2]
  have hker : LinearMap.ker res = span (ZMod 2) {⟨c₀, hc₀⟩} := by
    refine le_antisymm ?_ ?_
    · intro ⟨c, hc⟩ hmem
      have h0 : hammingNorm (fun t => c (eqZ t).1) = 0 := by
        have : (fun t => c (eqZ t).1) = 0 := hmem
        simp [this]
      by_cases hc_zero : c = 0
      · subst hc_zero
        exact Submodule.zero_mem _
      · by_cases hcc : c = c₀
        · subst hcc
          exact subset_span (Set.mem_singleton _)
        · have hadd0 : c + c₀ ≠ 0 := by
            intro h
            apply hcc
            ext i
            have hi := congrFun h i
            simp only [Pi.add_apply, Pi.zero_apply] at hi
            have := congrArg (· + c₀ i) hi
            rwa [add_assoc, z2_2, add_zero, zero_add] at this
          have hw1 := hC c hc hc_zero
          have hw2 := hC (c + c₀) (C.add_mem hc hc₀) hadd0
          have hs := hsum_wt c
          rw [h0] at hs
          omega
    · rw [span_singleton_le_iff_mem, mem_ker]
      ext t
      exact (mem_filter.1 (eqZ t).2).2
  have hker_dim : finrank (ZMod 2) (LinearMap.ker res) = 1 := by
    rw [hker]
    exact finrank_span_singleton (fun h => hc₀0 (congrArg Subtype.val h))
  refine ⟨LinearMap.range res, ?_, ?_⟩
  · rintro _ ⟨⟨c, hc⟩, rfl⟩ hne
    have hc_zero : c ≠ 0 := fun h0 => hne (by subst h0; rfl)
    have hadd0 : c + c₀ ≠ 0 := by
      intro h
      have hcc : c = c₀ := by
        ext i
        have hi := congrFun h i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        have := congrArg (· + c₀ i) hi
        rwa [add_assoc, z2_2, add_zero, zero_add] at this
      apply hne
      subst hcc
      ext t
      exact (mem_filter.1 (eqZ t).2).2
    have hw1 := hC c hc hc_zero
    have hw2 := hC (c + c₀) (C.add_mem hc hc₀) hadd0
    have hs := hsum_wt c
    change hammingNorm c + hammingNorm (c + c₀) = 2 * hammingNorm (res ⟨c, hc⟩) + w at hs
    omega
  · have hrn := finrank_range_add_finrank_ker res
    rw [hker_dim] at hrn
    omega
private def pmSign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

private lemma pmsq (b : ZMod 2) : pmSign b * pmSign b = 1 := by
  rcases z2_01 b with rfl | rfl <;> rfl
private lemma pmad (a b : ZMod 2) : pmSign (a + b) = pmSign a * pmSign b := by
  rcases z2_01 a with rfl | rfl <;>
    rcases z2_01 b with rfl | rfl <;> rfl
private lemma supmeq {n : ℕ} (c : Fin n → ZMod 2) :
    ∑ i : Fin n, pmSign (c i) = (n : ℤ) - 2 * (hammingNorm c : ℤ) := by
  classical
  have hpoint : ∀ i : Fin n, pmSign (c i) = 1 - 2 * (if c i ≠ 0 then (1 : ℤ) else 0) := by
    intro i
    rcases z2_01 (c i) with h | h <;> simp [pmSign, h]
  rw [sum_congr rfl fun i _ => hpoint i, Finset.sum_sub_distrib, ← mul_sum, haeqsu]
  simp [Nat.cast_sum]
private lemma chmono {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ C)] (k : ℕ) :
    0 ≤ ∑ c ∈ (univ.filter fun c : Fin n → ZMod 2 => c ∈ C),
      ∑ A ∈ powersetCard k (univ : Finset (Fin n)), ∏ i ∈ A, pmSign (c i) := by
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun A _ => ?_
  let S := univ.filter fun c : Fin n → ZMod 2 => c ∈ C
  have hprod : ∀ (D : Finset (Fin n)) (c : Fin n → ZMod 2),
      ∏ i ∈ D, pmSign (c i) = pmSign (∑ i ∈ D, c i) := fun D c => by
    induction D using Finset.cons_induction with
    | empty => simp [pmSign]
    | cons a B ha ih => rw [Finset.prod_cons, Finset.sum_cons, pmad, ih]
  rw [sum_congr rfl fun c _ => hprod A c]
  by_cases hall : ∀ c ∈ S, ∑ i ∈ A, c i = 0
  · have : ∀ c ∈ S, pmSign (∑ i ∈ A, c i) = 1 := fun c hc => by simp [pmSign, hall c hc]
    rw [sum_congr rfl this]
    positivity
  · have hex : ∃ c₀ ∈ S, ∑ i ∈ A, c₀ i = 1 := by
      by_contra hno
      apply hall
      intro c hc
      rcases z2_01 (∑ i ∈ A, c i) with h0 | h1
      · exact h0
      · exact absurd ⟨c, hc, h1⟩ hno
    rcases hex with ⟨c₀, hc₀, hc₀1⟩
    have hc₀C : c₀ ∈ C := (mem_filter.1 hc₀).2
    have hcancel : ∑ c ∈ S, pmSign (∑ i ∈ A, c i) =
        ∑ c ∈ S, pmSign (∑ i ∈ A, (c + c₀) i) := by
      refine (sum_bij (fun c _ => c + c₀) ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro c hc
        exact mem_filter.2 ⟨mem_univ _, C.add_mem (mem_filter.1 hc).2 hc₀C⟩
      · intro c₁ _ c₂ _ h
        exact add_right_cancel h
      · intro c hc
        refine ⟨c + c₀, mem_filter.2
          ⟨mem_univ _, C.add_mem (mem_filter.1 hc).2 hc₀C⟩, ?_⟩
        ext i
        simp [add_assoc, z2_2]
    have hneg : ∑ c ∈ S, pmSign (∑ i ∈ A, (c + c₀) i) = -∑ c ∈ S, pmSign (∑ i ∈ A, c i) := by
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun c _ => ?_
      simp only [Pi.add_apply, sum_add_distrib, pmad, hc₀1]
      change pmSign (∑ i ∈ A, c i) * (-1) = -pmSign (∑ i ∈ A, c i)
      ring
    linarith
private lemma pmkron {n : ℕ} (c : Fin n → ZMod 2) :
    ∑ A ∈ powersetCard 1 (univ : Finset (Fin n)), ∏ i ∈ A, pmSign (c i) =
      (n : ℤ) - 2 * (hammingNorm c : ℤ) := by
  rw [← supmeq]
  refine (sum_bij (fun (i : Fin n) _ => ({i} : Finset (Fin n)))
    (fun i _ => by simp)
    (fun i₁ _ i₂ _ h => Finset.singleton_injective h)
    (fun A hA => by
      rcases Finset.card_eq_one.1 (mem_powersetCard.1 hA).2 with ⟨i, rfl⟩
      exact ⟨i, mem_univ i, rfl⟩)
    (fun i _ => by simp)).symm
private lemma pmkrtw {n : ℕ} (c : Fin n → ZMod 2) :
    2 * ∑ A ∈ powersetCard 2 (univ : Finset (Fin n)), ∏ i ∈ A, pmSign (c i) =
      ((n : ℤ) - 2 * (hammingNorm c : ℤ)) ^ 2 - (n : ℤ) := by
  set z : ℤ := ∑ i : Fin n, pmSign (c i)
  rw [← supmeq]
  have hsq : z ^ 2 = ∑ p : Fin n × Fin n, pmSign (c p.1) * pmSign (c p.2) := by
    simp [z, sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun p : Fin n × Fin n => p.1 = p.2)]
    at hsq
  have hdiag : ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 = p.2),
      pmSign (c p.1) * pmSign (c p.2) = (n : ℤ) := by
    have h1 : ∀ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 = p.2),
        pmSign (c p.1) * pmSign (c p.2) = 1 := by
      intro p hp
      rw [(mem_filter.1 hp).2, pmsq]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    have hcard : (univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
      refine (card_bij (fun (i : Fin n) _ => (i, i))
        (fun _ _ => by simp) (fun _ _ _ _ h => (Prod.mk.inj h).1)
        (fun ⟨a, b⟩ h => ⟨a, mem_univ a, by
          simp only [mem_filter, mem_univ, true_and] at h
          rw [h]⟩)).symm.trans (by simp)
    simp [hcard]
  have hoff : ∑ p ∈ univ.filter (fun p : Fin n × Fin n => ¬p.1 = p.2),
      pmSign (c p.1) * pmSign (c p.2) =
        2 * ∑ A ∈ powersetCard 2 (univ : Finset (Fin n)), ∏ i ∈ A, pmSign (c i) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (univ.filter fun p : Fin n × Fin n => ¬p.1 = p.2)
      (fun p : Fin n × Fin n => p.1 < p.2)]
    have hlt_eq : ∑ p ∈ (univ.filter fun p : Fin n × Fin n => ¬p.1 = p.2).filter
        (fun p => p.1 < p.2), pmSign (c p.1) * pmSign (c p.2) =
          ∑ A ∈ powersetCard 2 (univ : Finset (Fin n)), ∏ i ∈ A, pmSign (c i) := by
      refine sum_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        simp [mem_powersetCard, card_pair hp.1]
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        simp only [mem_filter, mem_univ, true_and] at h₁ h₂
        have ha : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := heq ▸ by simp
        have hb : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) := heq ▸ by simp
        have ha' : a₂ ∈ ({a₁, b₁} : Finset (Fin n)) := heq.symm ▸ by simp
        have hb' : b₂ ∈ ({a₁, b₁} : Finset (Fin n)) := heq.symm ▸ by simp
        simp only [mem_insert, mem_singleton] at ha hb ha' hb'
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl h₁.1
        · rfl
        · exact absurd (lt_trans h₂.2 h₁.2) (lt_irrefl _)
        · exact absurd rfl h₁.1
      · intro A hA
        rcases Finset.card_eq_two.1 (mem_powersetCard.1 hA).2 with ⟨a, b, hab, rfl⟩
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, b), by simp [hab, h], rfl⟩
        · exact ⟨(b, a), by simp [hab.symm, h], Finset.pair_comm b a⟩
      · intro ⟨a, b⟩ hp
        simp only [mem_filter, mem_univ, true_and] at hp
        rw [Finset.prod_pair hp.1]
    have hgt_eq : ∑ p ∈ (univ.filter fun p : Fin n × Fin n => ¬p.1 = p.2).filter
        (fun p => ¬p.1 < p.2), pmSign (c p.1) * pmSign (c p.2) =
          ∑ p ∈ (univ.filter fun p : Fin n × Fin n => ¬p.1 = p.2).filter
            (fun p => p.1 < p.2), pmSign (c p.1) * pmSign (c p.2) := by
      refine sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨Ne.symm hp.1, lt_of_le_of_ne (le_of_not_gt hp.2) (Ne.symm hp.1)⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro ⟨a, b⟩ hp
        simp only [mem_filter, mem_univ, true_and] at hp
        exact ⟨(b, a), by simp [Ne.symm hp.1, le_of_lt hp.2], rfl⟩
      · intro ⟨a, b⟩ _
        exact mul_comm _ _
    rw [hgt_eq, hlt_eq, two_mul]
  linarith
private lemma pmkrth {n : ℕ} (c : Fin n → ZMod 2) :
    6 * ∑ A ∈ powersetCard 3 (univ : Finset (Fin n)), ∏ i ∈ A, pmSign (c i) =
      ((n : ℤ) - 2 * (hammingNorm c : ℤ)) ^ 3 -
        (3 * (n : ℤ) - 2) * ((n : ℤ) - 2 * (hammingNorm c : ℤ)) := by
  induction n with
  | zero =>
    have h0 : powersetCard 3 (univ : Finset (Fin 0)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun A hA => by
        have h1 := (mem_powersetCard.1 hA).2
        have h2 := card_le_univ A
        rw [Fintype.card_fin] at h2; omega
    rw [h0]; simp [haeqsu]
  | succ n ih =>
    let c' : Fin n → ZMod 2 := fun j => c j.castSucc
    let s : ℤ := pmSign (c (Fin.last n))
    have hs2 : s * s = 1 := pmsq _
    have hz : ((n + 1 : ℕ) : ℤ) - 2 * (hammingNorm c : ℤ) =
        ((n : ℤ) - 2 * (hammingNorm c' : ℤ)) + s := by
      rw [← supmeq c, ← supmeq c', Fin.sum_univ_castSucc]
    set z' : ℤ := (n : ℤ) - 2 * (hammingNorm c' : ℤ)
    have hsplit : ∑ A ∈ powersetCard 3 (univ : Finset (Fin (n + 1))), ∏ i ∈ A, pmSign (c i) =
          (∑ B ∈ powersetCard 3 (univ : Finset (Fin n)), ∏ j ∈ B, pmSign (c' j)) +
          s * (∑ B ∈ powersetCard 2 (univ : Finset (Fin n)), ∏ j ∈ B, pmSign (c' j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (powersetCard 3 (univ : Finset (Fin (n + 1))))
        (fun A => Fin.last n ∉ A)]
      congr 1
      · refine (sum_bij
          (fun (B : Finset (Fin n)) _ => B.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)
          ?_ ?_ ?_ ?_).symm
        · intro B hB
          simp only [mem_powersetCard, subset_univ, true_and] at hB
          simp [mem_powersetCard, hB, Fin.castSucc_ne_last]
        · intro B₁ _ B₂ _ h
          simpa using h
        · intro A hA
          simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hA
          let B : Finset (Fin n) := univ.filter fun j => j.castSucc ∈ A
          have hmap : B.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ = A := by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [hA.2, Fin.castSucc_ne_last]
            · simp [B]
          refine ⟨B, ?_, hmap⟩
          simp only [mem_powersetCard, subset_univ, true_and]
          rw [← card_map ⟨Fin.castSucc, Fin.castSucc_injective n⟩, hmap, hA.1]
        · intro B _
          simp [c']
      · rw [mul_sum]
        refine (sum_bij
          (fun (B : Finset (Fin n)) _ =>
            insert (Fin.last n) (B.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩))
          ?_ ?_ ?_ ?_).symm
        · intro B hB
          simp only [mem_powersetCard, subset_univ, true_and] at hB
          have hnm : Fin.last n ∉ B.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
            simp [Fin.castSucc_ne_last]
          simp [mem_powersetCard, card_insert_of_notMem hnm, hB]
        · intro B₁ _ B₂ _ h
          have hnm1 : Fin.last n ∉ B₁.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
            simp [Fin.castSucc_ne_last]
          have hnm2 : Fin.last n ∉ B₂.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
            simp [Fin.castSucc_ne_last]
          have he := congrArg (fun S => S.erase (Fin.last n)) h
          rw [Finset.erase_insert hnm1, Finset.erase_insert hnm2] at he
          simpa using he
        · intro A hA
          simp only [mem_filter, mem_powersetCard, subset_univ, true_and, not_not] at hA
          let B : Finset (Fin n) := univ.filter fun j => j.castSucc ∈ A
          have hmap : insert (Fin.last n) (B.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) = A := by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [hA.2]
            · simp [B]
          have hnm : Fin.last n ∉ B.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
            simp [Fin.castSucc_ne_last]
          refine ⟨B, ?_, hmap⟩
          simp only [mem_powersetCard, subset_univ, true_and]
          have hcard := congrArg Finset.card hmap
          rw [card_insert_of_notMem hnm, card_map, hA.1] at hcard
          omega
        · intro B _
          have hnm : Fin.last n ∉ B.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
            simp [Fin.castSucc_ne_last]
          rw [Finset.prod_insert hnm, Finset.prod_map]
          rfl
    have hk2 := pmkrtw c'
    have hk3 := ih c'
    rw [hsplit, hz]
    have hs3 : s ^ 3 = s := by
      calc s ^ 3 = (s * s) * s := by ring
        _ = 1 * s := by rw [hs2]
        _ = s := one_mul s
    have hs2' : s ^ 2 = 1 := by simpa [sq] using hs2
    push_cast
    linear_combination hk3 + 3 * s * hk2 - 3 * z' * hs2' - hs3

private lemma mathsi : maxCodeDim (ZMod 2) 13 6 ≤ 4 := by
  classical
  rw [maleif]
  intro C₀ hC₀
  by_contra hgt
  have h5 : 5 ≤ finrank (ZMod 2) C₀ := by omega
  rcases ex_sub C₀ h5 with ⟨C₁, hC₁le, hC₁dim⟩
  have hC₁ : HasMinDist C₁ 6 := fun c hc => hC₀ c (hC₁le hc)
  rcases ex_even (n := 12) (t := 3) (by omega) C₁ hC₁ with
    ⟨E, hE, hEdim, hEev⟩
  rw [hC₁dim] at hEdim
  have hno10 : ∀ c ∈ E, hammingNorm c ≠ 10 := by
    intro c hc hw10
    have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hw10
    rcases bin_res E hE hc hc0 hw10 (by omega) with ⟨R, _, hRdim⟩
    have hle := fr_le R
    omega
  let S : Finset (Fin 13 → ZMod 2) := univ.filter fun c => c ∈ E
  have hScard : S.card = 32 := by
    have : S.card = card E :=
      card_bij (fun c hc => (⟨c, (mem_filter.1 hc).2⟩ : E))
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, mem_filter.2 ⟨mem_univ _, x.2⟩, rfl⟩)
    rw [this, card_eq_pow_finrank (K := ZMod 2), cz2, hEdim]; rfl
  let P : (Fin 13 → ZMod 2) → ℤ := fun c =>
    let z : ℤ := 13 - 2 * (hammingNorm c : ℤ)
    (z - 1) * (z + 3)
  have hlb : (320 : ℤ) ≤ ∑ c ∈ S, P c := by
    have hpoint : ∀ c : Fin 13 → ZMod 2,
        P c = 10 + 2 * (∑ A ∈ powersetCard 1 (univ : Finset (Fin 13)), ∏ i ∈ A, pmSign (c i)) +
          2 * (∑ A ∈ powersetCard 2 (univ : Finset (Fin 13)), ∏ i ∈ A, pmSign (c i)) := by
      intro c
      have h1 := pmkron c
      have h2 := pmkrtw c
      dsimp only [P]
      push_cast at h1 h2; linear_combination -2 * h1 - h2
    rw [sum_congr rfl fun c _ => hpoint c, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hm1 := chmono E 1
    have hm2 := chmono E 2
    change 0 ≤ ∑ c ∈ S, _ at hm1 hm2
    have hcst : ∑ _c ∈ S, (10 : ℤ) = 320 := by simp [hScard]
    linarith
  let W12 : Finset (Fin 13 → ZMod 2) := S.filter fun c => hammingNorm c = 12
  have hW12 : W12.card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    by_contra hab
    simp only [W12, S, mem_filter, mem_univ, true_and] at ha hb
    have hsub : a - b ≠ 0 := sub_ne_zero.2 hab
    have hw := hE (a - b) (E.sub_mem ha.1 hb.1) hsub
    have hza : (univ.filter fun i : Fin 13 => a i = 0).card = 1 := by
      have := Finset.card_filter_add_card_filter_not (s := univ)
        (p := fun i : Fin 13 => a i = 0)
      change _ + hammingNorm a = 13 at this
      omega
    have hzb : (univ.filter fun i : Fin 13 => b i = 0).card = 1 := by
      have := Finset.card_filter_add_card_filter_not (s := univ)
        (p := fun i : Fin 13 => b i = 0)
      change _ + hammingNorm b = 13 at this
      omega
    have hsub_supp : (univ.filter fun i : Fin 13 => (a - b) i ≠ 0) ⊆
        (univ.filter fun i : Fin 13 => a i = 0) ∪
          (univ.filter fun i : Fin 13 => b i = 0) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, Pi.sub_apply, mem_union]
        at hi ⊢
      rcases z2_01 (a i) with h1 | h1 <;>
        rcases z2_01 (b i) with h2 | h2 <;> simp_all
    have hle : hammingNorm (a - b) ≤ 2 := by
      have h1 := card_le_card hsub_supp
      have h2 := Finset.card_union_le (univ.filter fun i : Fin 13 => a i = 0)
        (univ.filter fun i : Fin 13 => b i = 0)
      change hammingNorm (a - b) ≤ _ at h1
      omega
    omega
  have hub : ∑ c ∈ S, P c ≤ 288 := by
    have h0S : (0 : Fin 13 → ZMod 2) ∈ S := mem_filter.2 ⟨mem_univ _, E.zero_mem⟩
    rw [← Finset.add_sum_erase S P h0S]
    have hP0 : P 0 = 192 := by simp [P, hammingNorm_zero]
    have hpoint : ∀ c ∈ S.erase 0, P c ≤ if c ∈ W12 then 96 else 0 := by
      intro c hc
      rcases mem_erase.1 hc with ⟨hc0, hcS⟩
      have hcE : c ∈ E := (mem_filter.1 hcS).2
      have hge : 6 ≤ hammingNorm c := hE c hcE hc0
      have hle : hammingNorm c ≤ 13 := by
        simpa [hammingNorm] using
          card_le_univ (univ.filter fun i : Fin 13 => c i ≠ 0)
      have hne10 := hno10 c hcE
      rcases hEev c hcE with ⟨k, hk⟩
      have hcases : hammingNorm c = 6 ∨ hammingNorm c = 8 ∨ hammingNorm c = 12 := by omega
      rcases hcases with hw | hw | hw
      · have hnm : c ∉ W12 := by simp [W12, hw]
        simp [hnm, P, hw]
      · have hnm : c ∉ W12 := by simp [W12, hw]
        simp [hnm, P, hw]
      · have hm : c ∈ W12 := mem_filter.2 ⟨hcS, hw⟩
        simp [hm, P, hw]
    have hsum_le : ∑ c ∈ S.erase 0, P c ≤ 96 := by
      calc ∑ c ∈ S.erase 0, P c ≤ ∑ c ∈ S.erase 0, (if c ∈ W12 then (96 : ℤ) else 0) :=
            sum_le_sum hpoint
        _ ≤ ∑ c ∈ S, (if c ∈ W12 then (96 : ℤ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 S)
              (fun _ _ _ => by split_ifs <;> omega)
        _ = 96 * (W12.card : ℤ) := by
            rw [← Finset.sum_filter]
            have : S.filter (fun c => c ∈ W12) = W12 := by
              ext c; simp [W12]
            rw [this, sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ 96 := by linarith [show (W12.card : ℤ) ≤ 1 from Nat.cast_le.2 hW12]
    linarith
  linarith
private lemma masisi : maxCodeDim (ZMod 2) 16 6 ≤ 7 := by
  exact (maadle (ZMod 2) 13 3 6).trans
    (Nat.add_le_add_right mathsi 3)
private lemma mafisi : maxCodeDim (ZMod 2) 15 6 ≤ 6 := by
  exact (maadle (ZMod 2) 13 2 6).trans
    (Nat.add_le_add_right mathsi 2)
private lemma matwtw : maxCodeDim (ZMod 2) 28 12 ≤ 7 := by
  classical
  rw [maleif]
  intro C₀ hC₀
  by_contra hgt
  have h8 : 8 ≤ finrank (ZMod 2) C₀ := by omega
  rcases ex_sub C₀ h8 with ⟨C₁, hC₁le, hC₁dim⟩
  have hC₁ : HasMinDist C₁ 12 := fun c hc => hC₀ c (hC₁le hc)
  obtain ⟨E, hE, hEdim, hEev⟩ : ∃ E : Submodule (ZMod 2) (Fin 28 → ZMod 2),
      HasMinDist E 12 ∧ finrank (ZMod 2) E = 8 ∧ ∀ c ∈ E, Even (hammingNorm c) := by
    rcases ex_even (n := 27) (t := 6) (by omega) C₁ hC₁ with
      ⟨E, hE, hEdim, hEev⟩
    exact ⟨E, hE, hEdim.trans hC₁dim, hEev⟩
  have hno14 : ∀ c ∈ E, hammingNorm c ≠ 14 := by
    intro c hc hw14
    have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hw14
    rcases bin_res E hE hc hc0 hw14 (by omega) with ⟨R, hR, hRdim⟩
    rcases par_ext (n := 14) (t := 3) (by omega) R hR with ⟨R', hR', hR'dim, _⟩
    have hle : finrank (ZMod 2) R' ≤ 6 :=
      (le_mCD R' hR').trans mafisi
    rw [hR'dim, hRdim, hEdim] at hle; omega
  have hno18 : ∀ c ∈ E, hammingNorm c ≠ 18 := by
    intro c hc hw18
    have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hw18
    rcases bin_res E hE hc hc0 hw18 (by omega) with ⟨R, hR, hRdim⟩
    have hsp := bin_sp (e := 1) R hR
    have hdim7 : finrank (ZMod 2) R = 7 := by omega
    rw [hdim7] at hsp
    simp [sum_range_succ] at hsp
  let S : Finset (Fin 28 → ZMod 2) := univ.filter fun c => c ∈ E
  have hScard : S.card = 256 := by
    have h1 : S.card = card E :=
      (card_coe S).symm.trans (card_congr
        (Equiv.subtypeEquivRight fun c => by simp [S]))
    rw [h1, card_eq_pow_finrank (K := ZMod 2), cz2, hEdim]; rfl
  let P : (Fin 28 → ZMod 2) → ℤ := fun c =>
    let z : ℤ := 28 - 2 * (hammingNorm c : ℤ)
    (z - 4) * (z + 4) * (z + 12)
  have hlb : (36864 : ℤ) ≤ ∑ c ∈ S, P c := by
    have hpoint : ∀ c : Fin 28 → ZMod 2, P c = 144 +
          66 * (∑ A ∈ powersetCard 1 (univ : Finset (Fin 28)), ∏ i ∈ A, pmSign (c i)) +
          24 * (∑ A ∈ powersetCard 2 (univ : Finset (Fin 28)), ∏ i ∈ A, pmSign (c i)) +
          6 * (∑ A ∈ powersetCard 3 (univ : Finset (Fin 28)), ∏ i ∈ A, pmSign (c i)) := by
      intro c
      have h1 := pmkron c
      have h2 := pmkrtw c
      have h3 := pmkrth c
      dsimp only [P]
      push_cast at h1 h2 h3; linear_combination -66 * h1 - 12 * h2 - h3
    rw [sum_congr rfl fun c _ => hpoint c, sum_add_distrib, sum_add_distrib,
      sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have hm1 := chmono E 1
    have hm2 := chmono E 2
    have hm3 := chmono E 3
    change 0 ≤ ∑ c ∈ S, _ at hm1 hm2 hm3
    have hcst : ∑ _c ∈ S, (144 : ℤ) = 36864 := by simp [hScard]
    linarith
  have hub : ∑ c ∈ S, P c ≤ 30720 := by
    let eE : Fin 256 ≃ ↥E := (equivFinOfCardEq (by
      rw [card_eq_pow_finrank (K := ZMod 2), cz2, hEdim]; rfl)).symm
    have hmS : ∀ c, c ∈ S ↔ c ∈ E := fun c => by simp [S]
    have hSe : ∀ (S₀ : Finset (Fin 28 → ZMod 2)), (∀ c, c ∈ S₀ ↔ c ∈ E) →
        ∑ c ∈ S₀, P c = ∑ i : Fin 256, P (eE i).1 := fun S₀ hm₀ =>
      (sum_bij (fun (i : Fin 256) _ => (eE i).1) (fun i _ => (hm₀ _).2 (eE i).2)
        (fun _ _ _ _ h => eE.injective (Subtype.ext h))
        (fun c hc => ⟨eE.symm ⟨c, (hm₀ c).1 hc⟩, mem_univ _,
          congrArg Subtype.val (eE.apply_symm_apply _)⟩)
        (fun _ _ => rfl)).symm
    let i0 : Fin 256 := eE.symm 0
    rw [hSe S hmS, ← Finset.add_sum_erase univ (fun i : Fin 256 => P (eE i).1)
      (mem_univ i0)]
    have hP0 : P (eE i0).1 = 30720 := by
      have hz : (eE i0).1 = 0 := congrArg Subtype.val (eE.apply_symm_apply 0)
      rw [hz]; dsimp only [P]
      rw [show hammingNorm (0 : Fin 28 → ZMod 2) = 0 from hammingNorm_zero]; norm_num
    have hnonpos : ∀ i ∈ (univ : Finset (Fin 256)).erase i0, P (eE i).1 ≤ 0 := by
      intro i hi
      have hc0 : (eE i).1 ≠ 0 := fun h => (mem_erase.1 hi).1 (by
        have he0 : eE i = 0 := Subtype.ext h; rw [← eE.symm_apply_apply i, he0])
      set c : Fin 28 → ZMod 2 := (eE i).1
      have hcE : c ∈ E := (eE i).2
      have hge : 12 ≤ hammingNorm c := hE c hcE hc0
      have hle : hammingNorm c ≤ 28 := by
        simpa [hammingNorm] using
          card_le_univ (univ.filter fun i : Fin 28 => c i ≠ 0)
      have h14 := hno14 c hcE
      have h18 := hno18 c hcE
      rcases hEev c hcE with ⟨k, hk⟩
      have hcases : hammingNorm c = 12 ∨ hammingNorm c = 16 ∨ 20 ≤ hammingNorm c := by omega
      rcases hcases with hw | hw | hw
      · simp [P, hw]
      · simp [P, hw]
      · dsimp only [P]
        have hz1 : (28 : ℤ) - 2 * (hammingNorm c : ℤ) - 4 ≤ 0 := by omega
        have hz2 : (28 : ℤ) - 2 * (hammingNorm c : ℤ) + 4 ≤ 0 := by omega
        have hz3 : (28 : ℤ) - 2 * (hammingNorm c : ℤ) + 12 ≤ 0 := by omega
        have h12 : 0 ≤ ((28 : ℤ) - 2 * (hammingNorm c : ℤ) - 4) *
            ((28 : ℤ) - 2 * (hammingNorm c : ℤ) + 4) := mul_nonneg_of_nonpos_of_nonpos hz1 hz2
        exact mul_nonpos_of_nonneg_of_nonpos h12 hz3
    have hsum : ∑ i ∈ (univ : Finset (Fin 256)).erase i0, P (eE i).1 ≤ 0 :=
      Finset.sum_nonpos hnonpos
    linarith
  linarith

private noncomputable instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable instance instFintypeGaloisFieldTwo (k : ℕ) :
    Fintype (GaloisField 2 k) :=
  ofFinite (GaloisField 2 k)
private lemma card_gf (k : ℕ) [NeZero k] :
    card (GaloisField 2 k) = 2 ^ k := by
  rw [← card_eq_fintype_card, GaloisField.card 2 k (NeZero.ne k)]
private lemma figatw (k : ℕ) [NeZero k] :
    finrank (ZMod 2) (GaloisField 2 k) = k := by
  have h1 := card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 k)
  rw [card_gf k, cz2] at h1
  exact Nat.pow_right_injective (by omega) h1.symm
private lemma gf2_2 {k : ℕ} [NeZero k] (x : GaloisField 2 k) : x + x = 0 := by
  have h : (1 + 1 : ZMod 2) • x = 0 := by
    have : (1 + 1 : ZMod 2) = 0 := rfl
    rw [this, zero_smul]
  rwa [add_smul, one_smul] at h
private lemma gatwsq {k : ℕ} [NeZero k] (x y : GaloisField 2 k) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : x * y + x * y = 0 := gf2_2 (x * y)
  calc (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, add_zero]
private lemma gatwsu {k : ℕ} [NeZero k] {ι : Type*} (s : Finset ι)
    (f : ι → GaloisField 2 k) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [sum_insert ha, gatwsq, ih, sum_insert ha]
private lemma gatwsq1 (k : ℕ) [NeZero k] :
    Surjective (fun x : GaloisField 2 k => x ^ 2) := by
  refine Finite.surjective_of_injective fun x y hxy => ?_
  have h0 : (x + y) ^ 2 = 0 := by
    rw [gatwsq, hxy, gf2_2]
  have hxy0 : x + y = 0 := eq_zero_of_pow_eq_zero h0
  have := congrArg (· + y) hxy0
  simpa [add_assoc, gf2_2] using this
private lemma nonofi {L : Type*} [Field L]
    (S : Finset L) (hSne : S.Nonempty) (hsum : ∀ j < S.card, ∑ x ∈ S, x ^ j = 0) : False := by
  classical
  rcases hSne with ⟨x₀, hx₀⟩
  let P : Polynomial L := ∏ y ∈ S.erase x₀, (Polynomial.X - Polynomial.C y)
  have hdeg : P.natDegree ≤ (S.erase x₀).card :=
    (Polynomial.natDegree_prod_le (S.erase x₀) fun y => Polynomial.X - Polynomial.C y).trans
      ((sum_le_sum fun (y : L) (_ : y ∈ S.erase x₀) =>
        Polynomial.natDegree_X_sub_C_le y).trans (by simp))
  have hcard : (S.erase x₀).card + 1 = S.card := Finset.card_erase_add_one hx₀
  have heval_sum : ∑ x ∈ S, P.eval x = 0 := by
    have hexp : ∀ x : L, P.eval x = ∑ j ∈ Finset.range S.card, P.coeff j * x ^ j := by
      intro x
      rw [Polynomial.eval_eq_sum_range' (show P.natDegree < S.card by omega)]
    rw [sum_congr rfl fun x _ => hexp x, Finset.sum_comm]
    refine sum_eq_zero fun j hj => ?_
    rw [← mul_sum, hsum j (Finset.mem_range.1 hj), mul_zero]
  have heval_single : ∑ x ∈ S, P.eval x = P.eval x₀ := by
    refine Finset.sum_eq_single x₀ (fun x hx hne => ?_) (fun h => absurd hx₀ h)
    have hxE : x ∈ S.erase x₀ := mem_erase.2 ⟨hne, hx⟩
    simp only [P, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hxE (by simp)
  have hne0 : P.eval x₀ ≠ 0 := by
    simp only [P, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun y hy => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact (mem_erase.1 hy).1.symm
  exact hne0 (heval_single.symm.trans heval_sum)

/-- Exact value `k_2(16, 6) = 7`: the upper bound comes from `k_2(13, 6) <= 4` via the quadratic
character-sum identity, and the lower bound from the extended double-error-correcting BCH code
`[16, 7, 6]_2` over `F_16`. -/
theorem maxCodeDim_sixteen_six : maxCodeDim (ZMod 2) 16 6 = 7 := by
  classical
  refine le_antisymm masisi ?_
  let L := GaloisField 2 4
  have hcard : card L = 16 := card_gf 4
  let eqL : Fin 16 ≃ L := (equivFinOfCardEq hcard).symm
  let syn : (Fin 16 → ZMod 2) →ₗ[ZMod 2] ZMod 2 × L × L :=
    { toFun := fun f =>
        (∑ i : Fin 16, f i, ∑ i : Fin 16, f i • eqL i, ∑ i : Fin 16, f i • (eqL i) ^ 3)
      map_add' := fun f g => by
        simp [add_smul, sum_add_distrib]
      map_smul' := fun a f => by
        simp [mul_smul, ← Finset.smul_sum, mul_sum] }
  let B : Submodule (ZMod 2) (Fin 16 → ZMod 2) := LinearMap.ker syn
  have hBdim : 7 ≤ finrank (ZMod 2) B := by
    have hrn := finrank_range_add_finrank_ker syn
    have hcod : finrank (ZMod 2) (ZMod 2 × L × L) = 9 := by
      simp [L, figatw 4]
    have hrle : finrank (ZMod 2) (LinearMap.range syn) ≤ 9 :=
      hcod ▸ finrank_le (LinearMap.range syn)
    rw [finrank_fin_fun] at hrn
    change finrank (ZMod 2) (LinearMap.range syn) + finrank (ZMod 2) B = 16 at hrn
    omega
  have hBdist : HasMinDist B 6 := by
    intro f hf hf0
    by_contra hlt
    have hwle : hammingNorm f ≤ 5 := by omega
    let suppIdx : Finset (Fin 16) := univ.filter fun i => f i ≠ 0
    let S : Finset L := suppIdx.map eqL.toEmbedding
    have hScard : S.card = hammingNorm f := card_map _
    have hSne : S.Nonempty := by
      rcases Function.ne_iff.1 hf0 with ⟨i, hi⟩
      exact ⟨eqL i, Finset.mem_map.2 ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩, rfl⟩⟩
    have hpow_eq : ∀ j : ℕ, ∑ x ∈ S, x ^ j = ∑ i : Fin 16, f i • (eqL i) ^ j := by
      intro j
      rw [Finset.sum_map]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin 16 => f i ≠ 0)]
      have h2 : ∑ i ∈ univ.filter (fun i : Fin 16 => ¬f i ≠ 0), f i • (eqL i) ^ j = 0 :=
        sum_eq_zero fun i hi => by
          have : f i = 0 := not_not.1 (mem_filter.1 hi).2
          simp [this]
      rw [h2, add_zero]
      refine sum_congr rfl fun i hi => ?_
      have : f i = 1 := (zmtwne1 (f i)).1 (mem_filter.1 hi).2
      simp [this]
    have hf' : syn f = 0 := hf
    have hs0 : ∑ i : Fin 16, f i = 0 := congrArg Prod.fst hf'
    have hs1 : ∑ i : Fin 16, f i • eqL i = 0 := congrArg (fun p => p.2.1) hf'
    have hs3 : ∑ i : Fin 16, f i • (eqL i) ^ 3 = 0 := congrArg (fun p => p.2.2) hf'
    have hp0 : ∑ x ∈ S, x ^ 0 = 0 := by
      rw [hpow_eq 0]
      simp only [pow_zero]
      rw [← Finset.sum_smul, hs0, zero_smul]
    have hp1 : ∑ x ∈ S, x ^ 1 = 0 := by rw [hpow_eq 1]; simpa using hs1
    have hp2 : ∑ x ∈ S, x ^ 2 = 0 := by
      have hsq : (∑ x ∈ S, x ^ 1) ^ 2 = 0 := by rw [hp1]; ring
      rw [gatwsu] at hsq
      simpa using hsq
    have hp3 : ∑ x ∈ S, x ^ 3 = 0 := by rw [hpow_eq 3]; exact hs3
    have hp4 : ∑ x ∈ S, x ^ 4 = 0 := by
      have := congrArg (· ^ 2) hp2
      rw [gatwsu, zero_pow (by omega : 2 ≠ 0)] at this
      simpa [← pow_mul] using this
    refine nonofi S hSne fun j hj => ?_
    have hj5 : j < 5 := by omega
    interval_cases j
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
  exact le_trans hBdim (le_mCD B hBdist)
private noncomputable def gfTr (r : ℕ) [NeZero r] :
    GaloisField 2 r →ₗ[ZMod 2] ZMod 2 where
  toFun x := @ite _ (∑ i ∈ Finset.range r, x ^ (2 ^ i) = 0) (Classical.propDecidable _) 0 1
  map_add' x y := by
    let T : GaloisField 2 r → GaloisField 2 r := fun z => ∑ i ∈ Finset.range r, z ^ (2 ^ i)
    have hpow2 : ∀ (m : ℕ) (a b : GaloisField 2 r),
        (a + b) ^ (2 ^ m) = a ^ (2 ^ m) + b ^ (2 ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        intro a b
        rw [pow_succ, pow_mul, ihm, gatwsq, ← pow_mul, ← pow_mul]
    have hTadd : T (x + y) = T x + T y := by
      simp only [T, hpow2, sum_add_distrib]
    have hT01 : ∀ z : GaloisField 2 r, T z = 0 ∨ T z = 1 := by
      intro z
      have hsq : (T z) ^ 2 = T z := by
        simp only [T, gatwsu, ← pow_mul]
        have hzr : z ^ (2 ^ r) = z := by
          have := FiniteField.pow_card z
          rwa [card_gf r] at this
        rcases r with _ | r'
        · exact absurd rfl (NeZero.ne 0)
        · have hexp : ∀ i : ℕ, 2 ^ i * 2 = 2 ^ (i + 1) := fun _ => rfl
          simp only [hexp]
          rw [sum_range_succ, hzr]
          conv_rhs => rw [Finset.sum_range_succ']
          simp [pow_zero, pow_one]
      have hfac : T z * (T z - 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.1 h1)
    change @ite _ (T (x + y) = 0) (Classical.propDecidable _) (0 : ZMod 2) 1 =
      @ite _ (T x = 0) (Classical.propDecidable _) 0 1 +
        @ite _ (T y = 0) (Classical.propDecidable _) 0 1
    rw [hTadd]
    rcases hT01 x with hx | hx <;> rcases hT01 y with hy | hy <;>
      simp [hx, hy, gf2_2, z2_11]
  map_smul' a x := by
    rcases z2_01 a with rfl | rfl
    · have h0 : ∑ i ∈ Finset.range r, (0 : GaloisField 2 r) ^ (2 ^ i) = 0 :=
        sum_eq_zero fun i _ => zero_pow (Nat.pos_iff_ne_zero.1 (by positivity))
      have hz : (0 : ZMod 2) • x = 0 := zero_smul (ZMod 2) x
      simp only [map_zero, zero_smul]
      exact if_pos (by simp [hz])
    · have h1 : (1 : ZMod 2) • x = x := one_smul (ZMod 2) x
      simp only [map_one, one_smul]
      congr 1; exact propext (by simp [h1])
private lemma gfsq {r : ℕ} [NeZero r] (x : GaloisField 2 r) :
    gfTr r (x ^ 2) = gfTr r x := by
  have hsum : ∑ i ∈ Finset.range r, (x ^ 2) ^ (2 ^ i) = ∑ i ∈ Finset.range r, x ^ (2 ^ i) := by
    have hzr : x ^ (2 ^ r) = x := by
      have := FiniteField.pow_card x
      rwa [card_gf r] at this
    rcases r with _ | r'
    · exact absurd rfl (NeZero.ne 0)
    · simp only [← pow_mul, show ∀ i, 2 * 2 ^ i = 2 ^ (i + 1) from fun i => by ring]
      rw [sum_range_succ, hzr]
      conv_rhs => rw [Finset.sum_range_succ']
      simp [add_comm]
  unfold gfTr; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : ∑ i ∈ Finset.range r, x ^ 2 ^ i = 0
  · rw [if_pos (hsum.trans h), if_pos h]
  · rw [if_neg (fun h' => h (hsum.symm.trans h')), if_neg h]
private lemma gfonod (t : ℕ) :
    gfTr (2 * t + 1) 1 = 1 := by
  have hne : ∑ _i ∈ Finset.range (2 * t + 1), (1 : GaloisField 2 (2 * t + 1)) ^ (2 ^ _i) = 1 := by
    simp only [one_pow, sum_const, Finset.card_range]
    have hodd : ∀ s : ℕ, (2 * s + 1) • (1 : GaloisField 2 (2 * t + 1)) = 1 := by
      intro s
      induction s with
      | zero => simp
      | succ s ihs =>
        rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega, add_nsmul, ihs, two_nsmul,
          gf2_2, add_zero]
    exact hodd t
  unfold gfTr; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [if_neg (by rw [hne]; exact one_ne_zero)]
private lemma gfno (t : ℕ) {a : GaloisField 2 (2 * t + 1)} (ha : a ≠ 0) :
    ∃ x : GaloisField 2 (2 * t + 1), gfTr (2 * t + 1) (a * x) = 1 :=
  ⟨a⁻¹, by rw [mul_inv_cancel₀ ha, gfonod]⟩
private noncomputable def go10 (t : ℕ)
    (eqL : Fin (2 ^ (2 * t + 1)) ≃ GaloisField 2 (2 * t + 1)) :
    (GaloisField 2 (2 * t + 1) × GaloisField 2 (2 * t + 1) × ZMod 2) →ₗ[ZMod 2]
      (Fin (2 ^ (2 * t + 1)) → ZMod 2) where
  toFun p i := gfTr (2 * t + 1) (p.1 * eqL i + p.2.1 * (eqL i) ^ 3) + p.2.2
  map_add' p q := by
    ext i
    have h1 : (p.1 + q.1) * eqL i + (p.2.1 + q.2.1) * (eqL i) ^ 3 =
        (p.1 * eqL i + p.2.1 * (eqL i) ^ 3) + (q.1 * eqL i + q.2.1 * (eqL i) ^ 3) := by ring
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; rw [h1, map_add]; ring
  map_smul' a p := by
    ext i
    rcases z2_01 a with rfl | rfl <;> simp
private lemma gowege (t : ℕ)
    (eqL : Fin (2 ^ (2 * t + 1)) ≃ GaloisField 2 (2 * t + 1))
    (p : GaloisField 2 (2 * t + 1) × GaloisField 2 (2 * t + 1) × ZMod 2) (hp : p ≠ 0) :
    2 ^ (2 * t) - 2 ^ t ≤ hammingNorm (go10 t eqL p) := by
  classical
  rcases p with ⟨a, b, e⟩
  let r := 2 * t + 1
  let L := GaloisField 2 r
  let f : L → ZMod 2 := fun x => gfTr r (a * x + b * x ^ 3) + e
  have hcardL : card L = 2 ^ r := card_gf r
  set S : ℤ := ∑ x : L, pmSign (f x)
  have hSwt : S = (2 ^ r : ℤ) - 2 * (hammingNorm (go10 t eqL (a, b, e)) : ℤ) := by
    have h1 : S = ∑ i : Fin (2 ^ r), pmSign (go10 t eqL (a, b, e) i) :=
      (sum_comp eqL (fun x => pmSign (f x))).symm
    rw [h1, supmeq]
    simp [r]
  by_cases hb : b = 0
  · subst hb
    by_cases ha : a = 0
    · subst ha
      have he : e = 1 := by
        rcases z2_01 e with rfl | rfl
        · exact absurd rfl hp
        · rfl
      subst he
      have hS : S = -((2 ^ r : ℕ) : ℤ) := by
        have htr0 : gfTr r 0 = 0 := map_zero _
        simp [S, f, htr0, pmSign, hcardL]
      have hpos : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2r : 2 ^ r = 2 * 2 ^ (2 * t) := by
        change 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t); rw [pow_succ]; ring
      have h2rz : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (2 * t) := by exact_mod_cast h2r
      have hposz : (0 : ℤ) ≤ (2 : ℤ) ^ t := by positivity
      have hSwt' : S = (2 : ℤ) ^ r - 2 * (hammingNorm (go10 t eqL (0, 0, 1)) : ℤ) := by
        simpa using hSwt
      have hS' : S = -(2 : ℤ) ^ r := by simpa using hS
      have hle : ((2 ^ (2 * t) - 2 ^ t : ℕ) : ℤ) ≤
          (hammingNorm (go10 t eqL (0, 0, 1)) : ℤ) := by
        rw [Nat.cast_sub hpos]; push_cast; linarith
      exact_mod_cast hle
    · rcases gfno t ha with ⟨x₀, hx₀⟩
      have hS0 : S = 0 := by
        have hshift : S = ∑ x : L, pmSign (f (x + x₀)) :=
          (sum_comp (Equiv.addRight x₀) (fun x => pmSign (f x))).symm
        have hneg : ∑ x : L, pmSign (f (x + x₀)) = -S := by
          rw [← Finset.sum_neg_distrib]
          refine sum_congr rfl fun x _ => ?_
          have hx₀' : gfTr r (a * x₀) = 1 := hx₀
          simp only [f, zero_mul, add_zero, mul_add, map_add, hx₀']
          rw [show gfTr r (a * x) + 1 + e = (gfTr r (a * x) + e) + 1 by ring, pmad]
          change pmSign _ * (-1) = _
          ring
        linarith
      have hpos : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2rz : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (2 * t) := by
        change (2 : ℤ) ^ (2 * t + 1) = _; rw [pow_succ]; ring
      have hposz : (0 : ℤ) ≤ (2 : ℤ) ^ t := by positivity
      have hle : ((2 ^ (2 * t) - 2 ^ t : ℕ) : ℤ) ≤
          (hammingNorm (go10 t eqL (a, 0, e)) : ℤ) := by
        rw [Nat.cast_sub hpos]; push_cast at *; linarith
      exact_mod_cast hle
  · let q0 : L → ZMod 2 := fun x => gfTr r (a * x + b * x ^ 3)
    let B : L → L → ZMod 2 := fun x y => gfTr r (b * (x ^ 2 * y + x * y ^ 2))
    have hqadd : ∀ x y : L, q0 (x + y) = q0 x + q0 y + B x y := by
      intro x y
      have hcube : (x + y) ^ 3 = x ^ 3 + y ^ 3 + (x ^ 2 * y + x * y ^ 2) := by
        have h1 : (2 : L) = 0 := by
          rw [show (2 : L) = 1 + 1 by ring]; exact gf2_2 1
        calc (x + y) ^ 3 = x ^ 3 + y ^ 3 + (x ^ 2 * y + x * y ^ 2) +
              2 * (x ^ 2 * y + x * y ^ 2) := by ring
          _ = x ^ 3 + y ^ 3 + (x ^ 2 * y + x * y ^ 2) := by rw [h1, zero_mul, add_zero]
      simp only [q0, B]
      rw [← map_add, ← map_add]
      congr 1
      rw [hcube]
      ring
    have hS2 : S ^ 2 = ∑ y : L, pmSign (q0 y) * ∑ x : L, pmSign (B x y) := by
      have h1 : S ^ 2 = ∑ x : L, ∑ y : L, pmSign (f x) * pmSign (f y) := by
        simp [S, sq, Finset.sum_mul_sum]
      rw [h1]
      have h2 : ∀ x : L, ∑ y : L, pmSign (f x) * pmSign (f y) =
          ∑ y : L, pmSign (f x) * pmSign (f (x + y)) :=
        fun x => (sum_comp (Equiv.addLeft x) (fun y => pmSign (f x) * pmSign (f y))).symm
      rw [sum_congr rfl fun x _ => h2 x, Finset.sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      have hprod : pmSign (f x) * pmSign (f (x + y)) = pmSign (q0 y) * pmSign (B x y) := by
        rw [← pmad]
        have hfeq : f x + f (x + y) = q0 y + B x y := by
          change (q0 x + e) + (q0 (x + y) + e) = q0 y + B x y
          rw [hqadd]
          have hx2 : q0 x + q0 x = 0 := z2_2 _
          have he2 : e + e = 0 := z2_2 _
          calc q0 x + e + (q0 x + q0 y + B x y + e)
              = (q0 x + q0 x) + (e + e) + (q0 y + B x y) := by ring
            _ = q0 y + B x y := by rw [hx2, he2, zero_add, zero_add]
        rw [hfeq, pmad]
      exact hprod
    have hB_rewrite : ∀ x y : L, B x y = gfTr r (x ^ 2 * (b * y + b ^ 2 * y ^ 4)) := by
      intro x y
      simp only [B, mul_add, map_add]
      congr 1
      · congr 1; ring
      · rw [← gfsq (b * (x * y ^ 2))]
        congr 1
        ring
    let rad : Finset L := univ.filter fun y : L => b * y + b ^ 2 * y ^ 4 = 0
    have hinner : ∀ y : L, ∑ x : L, pmSign (B x y) = if y ∈ rad then (2 ^ r : ℤ) else 0 := by
      intro y
      by_cases hy : y ∈ rad
      · have hy0 : b * y + b ^ 2 * y ^ 4 = 0 := (mem_filter.1 hy).2
        simp only [hy, ↓reduceIte, hB_rewrite, hy0, mul_zero, map_zero, pmSign,
          sum_const, card_univ, hcardL]
        simp
      · simp only [hy, ↓reduceIte]
        have hne : b * y + b ^ 2 * y ^ 4 ≠ 0 := fun h =>
          hy (mem_filter.2 ⟨mem_univ y, h⟩)
        rcases gfno t hne with ⟨u, hu⟩
        rcases gatwsq1 r u with ⟨x₀, hx₀⟩
        have hBx₀ : B x₀ y = 1 := by
          change x₀ ^ 2 = u at hx₀; rw [hB_rewrite, show x₀ ^ 2 * (b * y + b ^ 2 * y ^ 4) =
            (b * y + b ^ 2 * y ^ 4) * u by rw [hx₀, mul_comm]]; exact hu
        have hBlin : ∀ x : L, B (x + x₀) y = B x y + B x₀ y := fun x => by
          rw [hB_rewrite, hB_rewrite, hB_rewrite, gatwsq, add_mul, map_add]
        set T : ℤ := ∑ x : L, pmSign (B x y)
        have hshift : T = ∑ x : L, pmSign (B (x + x₀) y) :=
          (sum_comp (Equiv.addRight x₀) (fun x => pmSign (B x y))).symm
        have hneg : ∑ x : L, pmSign (B (x + x₀) y) = -T := by
          rw [← Finset.sum_neg_distrib]
          refine sum_congr rfl fun x _ => ?_
          rw [hBlin, hBx₀, pmad]
          change pmSign _ * (-1) = _
          ring
        linarith
    have hcube_inj : ∀ y₁ y₂ : L, y₁ ≠ 0 → y₂ ≠ 0 → y₁ ^ 3 = y₂ ^ 3 → y₁ = y₂ := by
      intro y₁ y₂ hy₁ hy₂ h3
      set z : L := y₁ * y₂⁻¹
      have hz0 : z ≠ 0 := mul_ne_zero hy₁ (inv_ne_zero hy₂)
      have hz3 : z ^ 3 = 1 := by
        simp only [z, mul_pow, inv_pow, h3, mul_inv_cancel₀ (pow_ne_zero 3 hy₂)]
      have hzord : z ^ (2 ^ r - 1) = 1 := by
        have h := FiniteField.pow_card_sub_one_eq_one z hz0
        rwa [hcardL] at h
      have hmod : (2 ^ r - 1) % 3 = 1 := by
        have h4 : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2 := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
            omega
        have h4t := h4 t
        have hpos2 : 2 ≤ 2 ^ (2 * t + 1) :=
          le_trans (by omega) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ 2 * t + 1))
        change (2 ^ (2 * t + 1) - 1) % 3 = 1
        omega
      have hdecomp : 2 ^ r - 1 = 3 * ((2 ^ r - 1) / 3) + 1 := by omega
      rw [hdecomp, pow_add, pow_mul, hz3, one_pow, one_mul, pow_one] at hzord
      have hmul := congrArg (· * y₂) hzord
      dsimp only [z] at hmul
      rwa [mul_assoc, inv_mul_cancel₀ hy₂, mul_one, one_mul] at hmul
    have hrad_card : rad.card ≤ 2 := by
      have hsub : (rad.erase 0).card ≤ 1 := by
        refine Finset.card_le_one.2 fun y₁ hy₁ y₂ hy₂ => ?_
        rcases mem_erase.1 hy₁ with ⟨hy₁0, hy₁r⟩
        rcases mem_erase.1 hy₂ with ⟨hy₂0, hy₂r⟩
        have h1 : b * y₁ + b ^ 2 * y₁ ^ 4 = 0 := (mem_filter.1 hy₁r).2
        have h2 : b * y₂ + b ^ 2 * y₂ ^ 4 = 0 := (mem_filter.1 hy₂r).2
        have hc1 : b * y₁ ^ 3 = 1 := by
          have : (b * y₁) * (1 + b * y₁ ^ 3) = 0 := by linear_combination h1
          have h0 := (mul_eq_zero.1 this).resolve_left (mul_ne_zero hb hy₁0)
          have := congrArg (· + 1) h0
          rwa [add_comm (1 : L), add_assoc, gf2_2, add_zero, zero_add] at this
        have hc2 : b * y₂ ^ 3 = 1 := by
          have : (b * y₂) * (1 + b * y₂ ^ 3) = 0 := by linear_combination h2
          have h0 := (mul_eq_zero.1 this).resolve_left (mul_ne_zero hb hy₂0)
          have := congrArg (· + 1) h0
          rwa [add_comm (1 : L), add_assoc, gf2_2, add_zero, zero_add] at this
        exact hcube_inj y₁ y₂ hy₁0 hy₂0 (mul_left_cancel₀ hb (hc1.trans hc2.symm))
      have h0mem : (0 : L) ∈ rad := by simp [rad]
      have := Finset.card_erase_add_one h0mem
      omega
    have hS2_le : S ^ 2 ≤ (2 ^ (t + 1) : ℤ) ^ 2 := by
      have hsum_le : ∑ y ∈ rad, pmSign (q0 y) ≤ (rad.card : ℤ) := by
        calc ∑ y ∈ rad, pmSign (q0 y) ≤ ∑ _y ∈ rad, (1 : ℤ) :=
              sum_le_sum fun y _ => by dsimp [pmSign]; split_ifs <;> omega
          _ = (rad.card : ℤ) := by simp
      have hrad2 : (rad.card : ℤ) ≤ 2 := Nat.cast_le.2 hrad_card
      have hrw : S ^ 2 = (2 ^ r : ℤ) * ∑ y ∈ rad, pmSign (q0 y) := by
        rw [hS2]
        simp only [hinner, mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        rw [mul_sum]
        exact sum_congr rfl fun y _ => mul_comm _ _
      have hpow : (2 ^ r : ℤ) * 2 = (2 ^ (t + 1) : ℤ) ^ 2 := by
        change (2 : ℤ) ^ (2 * t + 1) * 2 = ((2 : ℤ) ^ (t + 1)) ^ 2
        rw [← pow_succ, ← pow_mul]
        congr 1
        omega
      have hpos : (0 : ℤ) ≤ 2 ^ r := by positivity
      calc S ^ 2 = (2 ^ r : ℤ) * ∑ y ∈ rad, pmSign (q0 y) := hrw
        _ ≤ (2 ^ r : ℤ) * 2 := mul_le_mul_of_nonneg_left (le_trans hsum_le hrad2) hpos
        _ = (2 ^ (t + 1) : ℤ) ^ 2 := hpow
    have hSle : S ≤ (2 ^ (t + 1) : ℤ) := by
      have habs : |S| ≤ (2 ^ (t + 1) : ℤ) := by
        have hpos : (0 : ℤ) ≤ 2 ^ (t + 1) := by positivity
        exact abs_le_of_sq_le_sq hS2_le hpos
      exact le_trans (le_abs_self S) habs
    have h2r : (2 ^ r : ℤ) = 2 * (2 ^ (2 * t) : ℤ) := by
      change (2 : ℤ) ^ (2 * t + 1) = 2 * (2 : ℤ) ^ (2 * t)
      rw [pow_succ]; ring
    have h2t : (2 ^ (t + 1) : ℤ) = 2 * (2 ^ t : ℤ) := by rw [pow_succ]; ring
    have hpos : 2 ^ t ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have hle : ((2 ^ (2 * t) - 2 ^ t : ℕ) : ℤ) ≤
        (hammingNorm (go10 t eqL (a, b, e)) : ℤ) := by
      rw [Nat.cast_sub hpos]; push_cast at *; linarith
    exact_mod_cast hle
private lemma goin {t : ℕ} (ht : 1 ≤ t)
    (eqL : Fin (2 ^ (2 * t + 1)) ≃ GaloisField 2 (2 * t + 1)) :
    Injective (go10 t eqL) := by
  intro p q hpq
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.2 hne
  have h0 : go10 t eqL (p - q) = 0 := by rw [map_sub, sub_eq_zero.2 hpq]
  have hw := gowege t eqL (p - q) hsub
  rw [h0, hammingNorm_zero] at hw
  have hpos : 2 ^ t < 2 ^ (2 * t) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- **Gold trace-code family and exact value `kappa(32, 12) = 11`**: for every `t >= 1` there exists
a binary linear `[2^(2t+1), 4t + 3, >= 2^(2t) - 2^t]` code, and at `t = 2` one has
`maxCodeDim (ZMod 2) 32 12 = 11`. -/
theorem gold_code_parameters :
    (∀ t : ℕ, 1 ≤ t →
      ∃ G : Submodule (ZMod 2) (Fin (2 ^ (2 * t + 1)) → ZMod 2),
        HasMinDist G (2 ^ (2 * t) - 2 ^ t) ∧ Module.finrank (ZMod 2) G = 4 * t + 3) ∧
      maxCodeDim (ZMod 2) 32 12 = 11 := by
  have hfam : ∀ t : ℕ, 1 ≤ t →
      ∃ G : Submodule (ZMod 2) (Fin (2 ^ (2 * t + 1)) → ZMod 2),
        HasMinDist G (2 ^ (2 * t) - 2 ^ t) ∧ finrank (ZMod 2) G = 4 * t + 3 := by
    intro t ht
    let eqL : Fin (2 ^ (2 * t + 1)) ≃ GaloisField 2 (2 * t + 1) :=
      (equivFinOfCardEq (card_gf (2 * t + 1))).symm
    refine ⟨LinearMap.range (go10 t eqL), ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩ hne
      have hp0 : p ≠ 0 := fun h0 => hne (by simp [h0])
      exact gowege t eqL p hp0
    · rw [finrank_range_of_inj (goin ht eqL)]
      simp only [Module.finrank_prod, figatw (2 * t + 1), Module.finrank_self]
      omega
  refine ⟨hfam, le_antisymm ?_ ?_⟩
  · exact (maadle (ZMod 2) 28 4 12).trans
      (Nat.add_le_add_right matwtw 4)
  · rcases hfam 2 (by omega) with ⟨G, hG, hGdim⟩
    have hle : finrank (ZMod 2) G ≤ maxCodeDim (ZMod 2) 32 12 := le_mCD G hG
    rw [hGdim] at hle
    exact hle

/-- Exact value `k_2(28, 12) = 7`, combining the cubic character-sum upper bound with four-fold
shortening of the `[32, 11, 12]_2` Gold code. -/
theorem maxCodeDim_twentyeight_twelve : maxCodeDim (ZMod 2) 28 12 = 7 := by
  refine le_antisymm matwtw ?_
  have h1 : maxCodeDim (ZMod 2) 32 12 ≤ maxCodeDim (ZMod 2) 28 12 + 4 :=
    maadle (ZMod 2) 28 4 12
  have h2 := gold_code_parameters.2
  have h3 := matwtw
  omega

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
  classical
  refine ⟨?_, ?_⟩
  · intro C hC hdim
    have hdual : HasMinDist (dualCode C) 5 := by
      intro z hz hz0
      by_contra hlt
      have hw4 : hammingNorm z ≤ 4 := by omega
      have hsh := dulowe (r := 4) (by omega) C hC hz hz0 hw4
      have hub := matwtw
      rw [hdim] at hsh
      exact absurd (le_trans hsh hub) (by omega)
    refine ⟨hdual, ?_⟩
    have hobs := dual_sphere_packing_obstruction (m := 16) (e := 1) C hdual
    rw [hdim] at hobs
    have hsum : ∑ j ∈ Finset.range 2, Nat.choose 16 j = 17 := by
      simp [sum_range_succ]
    rw [hsum] at hobs
    have hfr6 : finrank (ZMod 2) ↥(C ⊓ diagonalSubspace (ZMod 2) 16) ≤ 6 := by
      by_contra hgt
      have hsub : 11 - finrank (ZMod 2) ↥(C ⊓ diagonalSubspace (ZMod 2) 16) ≤ 4 := by omega
      have hpow : 2 ^ (11 - finrank (ZMod 2) ↥(C ⊓ diagonalSubspace (ZMod 2) 16)) ≤ 16 :=
        le_trans (Nat.pow_le_pow_right (by omega) hsub) (by norm_num)
      omega
    rw [nasu, cz2]
    exact le_trans (Nat.pow_le_pow_right (by omega) hfr6) (by norm_num)
  · let L := GaloisField 2 5
    let H : Submodule (ZMod 2) L := LinearMap.ker (gfTr 5)
    have htr1 : gfTr 5 (1 : L) = 1 := gfonod 2
    have hHcard : card H = 16 := by
      have hrn := finrank_range_add_finrank_ker (gfTr 5)
      have hr1 : finrank (ZMod 2) (LinearMap.range (gfTr 5)) = 1 := by
        have hle : finrank (ZMod 2) (LinearMap.range (gfTr 5)) ≤ 1 := by
          simpa using finrank_le (LinearMap.range (gfTr 5))
        have hpos : 0 < finrank (ZMod 2) (LinearMap.range (gfTr 5)) :=
          Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, ⟨1, htr1⟩⟩, fun h =>
            one_ne_zero (congrArg Subtype.val h)⟩
        omega
      rw [figatw 5, hr1] at hrn
      have hHfr : finrank (ZMod 2) H = 4 := by
        change 1 + finrank (ZMod 2) H = 5 at hrn; omega
      rw [card_eq_pow_finrank (K := ZMod 2), cz2, hHfr]; rfl
    let eqH : Fin 16 ≃ H := (equivFinOfCardEq hHcard).symm
    let toL : Fin 32 → L := fun i =>
      if h : i.1 < 16 then (eqH ⟨i.1, h⟩).1 else (eqH ⟨i.1 - 16, by omega⟩).1 + 1
    have htoL_inj : Injective toL := by
      intro i₁ i₂ h
      simp only [toL] at h
      split_ifs at h with h1 h2 h2
      · have := eqH.injective (Subtype.ext h)
        exact Fin.ext (Fin.mk.inj this)
      · have ht := congrArg (gfTr 5) h
        have hl : gfTr 5 (eqH ⟨i₁.1, h1⟩).1 = 0 := (eqH ⟨i₁.1, h1⟩).2
        have hr : gfTr 5 (eqH ⟨i₂.1 - 16, by omega⟩).1 = 0 := (eqH _).2
        rw [map_add, hl, hr, zero_add, htr1] at ht
        exact absurd ht zero_ne_one
      · have ht := congrArg (gfTr 5) h
        have hl : gfTr 5 (eqH ⟨i₁.1 - 16, by omega⟩).1 = 0 := (eqH _).2
        have hr : gfTr 5 (eqH ⟨i₂.1, h2⟩).1 = 0 := (eqH _).2
        rw [map_add, hl, hr, zero_add, htr1] at ht
        exact absurd ht one_ne_zero
      · have h' := add_right_cancel h
        have : i₁.1 - 16 = i₂.1 - 16 := Fin.mk.inj (eqH.injective (Subtype.ext h'))
        exact Fin.ext (by omega)
    let eqL : Fin (2 ^ (2 * 2 + 1)) ≃ L :=
      Equiv.ofBijective toL ⟨htoL_inj, (Fintype.bijective_iff_injective_and_card toL).2
          ⟨htoL_inj, by simp [L, card_gf 5]⟩ |>.2⟩
    let G : Submodule (ZMod 2) (Fin (2 * 16) → ZMod 2) := LinearMap.range (go10 2 eqL)
    have hGdist : HasMinDist G 12 := by
      rintro _ ⟨p, rfl⟩ hne
      have hp0 : p ≠ 0 := fun h0 => hne (by simp [h0])
      exact gowege 2 eqL p hp0
    have hGdim : finrank (ZMod 2) G = 11 := by
      change finrank (ZMod 2) (LinearMap.range (go10 2 eqL)) = 11
      rw [finrank_range_of_inj (goin (by omega) eqL)]
      simp [figatw 5]
    refine ⟨G, hGdist, hGdim, ?_⟩
    let Sparam : Finset (L × L × ZMod 2) :=
      univ.filter fun p => (p.2.1 = 0 ∨ p.2.1 = 1) ∧ gfTr 5 (p.1 + p.2.1) = 0
    have hdiag_iff : ∀ p : L × L × ZMod 2,
        go10 2 eqL p ∈ diagonalSubspace (ZMod 2) 16 ↔ p ∈ Sparam := by
      rintro ⟨a, b, e⟩
      rw [mediif]
      simp only [Sparam, mem_filter, mem_univ, true_and]
      have hdiff : ∀ x : L, (gfTr 5 (a * x + b * x ^ 3) + e =
            gfTr 5 (a * (x + 1) + b * (x + 1) ^ 3) + e) ↔
            gfTr 5 (a + b) + gfTr 5 (x ^ 2 * (b + b ^ 2)) = 0 := by
        intro x
        have hcube : (x + 1) ^ 3 = x ^ 3 + x ^ 2 + x + 1 := by
          have h2 : (2 : L) = 0 := by
            rw [show (2 : L) = 1 + 1 by ring]; exact gf2_2 1
          calc (x + 1) ^ 3 = x ^ 3 + x ^ 2 + x + 1 + 2 * (x ^ 2 + x) := by ring
            _ = x ^ 3 + x ^ 2 + x + 1 := by rw [h2, zero_mul, add_zero]
        have hlin : gfTr 5 (a * (x + 1) + b * (x + 1) ^ 3) =
            gfTr 5 (a * x + b * x ^ 3) +
              (gfTr 5 (a + b) + gfTr 5 (x ^ 2 * (b + b ^ 2))) := by
          have hbx : gfTr 5 (b * x) = gfTr 5 (b ^ 2 * x ^ 2) := by
            rw [← gfsq (b * x)]
            congr 1; ring
          rw [hcube]
          have hsplit : a * (x + 1) + b * (x ^ 3 + x ^ 2 + x + 1) =
              (a * x + b * x ^ 3) + ((a + b) + b * x ^ 2 + b * x) := by ring
          have hsplit' : a * (x + 1) + b * (x ^ 3 + x ^ 2 + x + 1) =
              (a * x + b * x ^ 3) + ((a + b) + (b * x ^ 2 + b * x)) := by ring
          have hbc : gfTr 5 (b * x ^ 2 + b * x) = gfTr 5 (x ^ 2 * (b + b ^ 2)) := by
            rw [map_add, hbx, ← map_add]; congr 1; ring
          rw [hsplit', map_add, map_add (gfTr 5) (a + b), hbc]
        rw [add_left_inj, hlin]
        constructor
        · intro heq
          have := congrArg (fun z => gfTr 5 (a * x + b * x ^ 3) + z) heq
          have h1 : gfTr 5 (a * x + b * x ^ 3) +
              (gfTr 5 (a * x + b * x ^ 3) +
                (gfTr 5 (a + b) + gfTr 5 (x ^ 2 * (b + b ^ 2)))) =
              gfTr 5 (a * x + b * x ^ 3) + gfTr 5 (a * x + b * x ^ 3) := this.symm
          rwa [← add_assoc, z2_2, zero_add] at h1
        · intro h0
          rw [h0, add_zero]
      have hpair : ∀ j : Fin 16,
          eqL ⟨j.1, by omega⟩ = (eqH j).1 ∧ eqL ⟨16 + j.1, by omega⟩ = (eqH j).1 + 1 := by
        intro j
        constructor
        · change toL ⟨j.1, by omega⟩ = (eqH j).1
          simp [toL, j.2]
        · change toL ⟨16 + j.1, by omega⟩ = (eqH j).1 + 1
          have hge : ¬(16 + j.1 < 16) := by omega
          simp [toL, hge]
      constructor
      · intro hall
        have hH : ∀ x : L, gfTr 5 x = 0 →
            gfTr 5 (a + b) + gfTr 5 (x ^ 2 * (b + b ^ 2)) = 0 := by
          intro x hx
          let j := eqH.symm ⟨x, hx⟩
          have hj := hall j
          simp only [go10, LinearMap.coe_mk, AddHom.coe_mk] at hj
          rw [(hpair j).1, (hpair j).2] at hj
          have hxj : (eqH j).1 = x := congrArg Subtype.val (eqH.apply_symm_apply ⟨x, hx⟩)
          rw [hxj] at hj
          exact (hdiff x).1 hj
        have hab0 : gfTr 5 (a + b) = 0 := by
          simpa using hH 0 (map_zero _)
        have hallL : ∀ x : L, gfTr 5 (x ^ 2 * (b + b ^ 2)) = 0 := by
          intro x
          rcases z2_01 (gfTr 5 x) with hx0 | hx1
          · have := hH x hx0
            rwa [hab0, zero_add] at this
          · have hx1' : gfTr 5 (x + 1) = 0 := by
              rw [map_add, hx1, htr1, z2_2]
            have h := hH (x + 1) hx1'
            rw [hab0, zero_add, gatwsq, one_pow, add_mul, one_mul, map_add] at h
            have hb0 : gfTr 5 (b + b ^ 2) = 0 := by
              rw [map_add, gfsq, z2_2]
            rwa [hb0, add_zero] at h
        have hbb0 : b + b ^ 2 = 0 := by
          by_contra hne
          rcases gfno 2 hne with ⟨u, hu⟩
          rcases gatwsq1 5 u with ⟨x, hx⟩
          have := hallL x
          change x ^ 2 = u at hx
          have heq_u : (b + b ^ 2) * u = x ^ 2 * (b + b ^ 2) := by rw [← hx]; ring
          rw [heq_u] at hu
          exact one_ne_zero (hu.symm.trans this)
        have hfac : b * (b + 1) = 0 := by linear_combination hbb0
        rcases mul_eq_zero.1 hfac with rfl | hb1
        · exact ⟨Or.inl rfl, hab0⟩
        · have : b = 1 := by
            have := congrArg (· + 1) hb1
            rwa [add_assoc, gf2_2, add_zero, zero_add] at this
          exact ⟨Or.inr this, hab0⟩
      · rintro ⟨hb01, hab0⟩ j
        simp only [go10, LinearMap.coe_mk, AddHom.coe_mk]
        rw [(hpair j).1, (hpair j).2]
        have h0 : gfTr 5 ((b ^ 2 + b) * (eqH j).1 ^ 2) = 0 := by
          rcases hb01 with rfl | rfl
          · simp
          · rw [one_pow, gf2_2, zero_mul, map_zero]
        exact (hdiff _).2 (by
          rw [hab0, zero_add, show (eqH j).1 ^ 2 * (b + b ^ 2) =
            (b ^ 2 + b) * (eqH j).1 ^ 2 by ring]
          exact h0)
    have hcard_S : Sparam.card = 64 := by
      have hbij : Sparam.card = card (H × Bool × ZMod 2) := by
        rw [← card_coe]
        refine (Fintype.card_of_bijective (f := fun (q : H × Bool × ZMod 2) =>
          (⟨(q.1.1 + (if q.2.1 then 1 else 0), if q.2.1 then 1 else 0, q.2.2), by
            simp only [Sparam, mem_filter, mem_univ, true_and]
            cases q.2.1
            · refine ⟨Or.inl rfl, ?_⟩
              have h0 : (q.1.1 + if false = true then 1 else 0) +
                  (if false = true then 1 else 0) = q.1.1 := by simp
              rw [h0]; exact q.1.2
            · refine ⟨Or.inr rfl, ?_⟩
              have heq : (q.1.1 + if true = true then 1 else 0) +
                  (if true = true then 1 else 0) = q.1.1 := by
                simp only [↓reduceIte, add_assoc]
                rw [gf2_2, add_zero]
              rw [heq]; exact q.1.2⟩ : Sparam)) ⟨?_, ?_⟩).symm
        · rintro ⟨h₁, b₁, e₁⟩ ⟨h₂, b₂, e₂⟩ heq
          have hp := congrArg Subtype.val heq
          have hb : b₁ = b₂ := by
            have := congrArg (fun p : L × L × ZMod 2 => p.2.1) hp
            cases b₁ <;> cases b₂ <;> simp at this ⊢
          subst hb
          have he : e₁ = e₂ := congrArg (fun p : L × L × ZMod 2 => p.2.2) hp
          subst he
          have hh : h₁ = h₂ := Subtype.ext (add_right_cancel (congrArg Prod.fst hp))
          rw [hh]
        · rintro ⟨⟨a, b, e⟩, hp⟩
          simp only [Sparam, mem_filter, mem_univ, true_and] at hp
          rcases hp.1 with rfl | rfl
          · refine ⟨(⟨a, by change gfTr 5 a = 0; simpa using hp.2⟩, false, e), ?_⟩
            exact Subtype.ext (by simp)
          · refine ⟨(⟨a + 1, hp.2⟩, true, e), Subtype.ext ?_⟩
            have ha1 : a + 1 + 1 = a := by rw [add_assoc, gf2_2, add_zero]
            simp [ha1]
      rw [hbij, card_prod, card_prod, hHcard, Fintype.card_bool, cz2]
    rw [card_eq_fintype_card, ← hcard_S]
    have hinj := goin (t := 2) (by omega) eqL
    rw [← card_coe]
    exact (card_congr
      { toFun := fun p : Sparam =>
          (⟨go10 2 eqL p.1, ⟨p.1, rfl⟩, (hdiag_iff p.1).2 p.2⟩ :
            ↥(G ⊓ diagonalSubspace (ZMod 2) 16))
        invFun := fun c =>
          let p := Classical.choose c.2.1
          have hp : go10 2 eqL p = c.1 := Classical.choose_spec c.2.1
          ⟨p, (hdiag_iff p).1 (hp.symm ▸ c.2.2)⟩
        left_inv := fun p => Subtype.ext (hinj (Classical.choose_spec
          (⟨p.1, rfl⟩ : ∃ q, go10 2 eqL q = go10 2 eqL p.1)))
        right_inv := fun c => Subtype.ext (Classical.choose_spec c.2.1) }).symm

/-- **Strict dimension loss at `(m, d) = (16, 12)`**:
`8 <= kappa_diag(32, 12) <= 10 < 11 = kappa(32, 12)`,
and no binary `[32, 11, >= 12]` code is `12`-diagonal-coherent. -/
theorem no_optimal_12_diagCoherent_32 :
    (∀ C : Submodule (ZMod 2) (Fin (2 * 16) → ZMod 2),
      Module.finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * 16) 12 → ¬IsDiagCoherent 16 12 C) ∧
      8 ≤ maxDiagCoherentDim (ZMod 2) 16 12 ∧
      maxDiagCoherentDim (ZMod 2) 16 12 ≤ 10 ∧
      maxCodeDim (ZMod 2) (2 * 16) 12 = 11 := by
  have hk32 : maxCodeDim (ZMod 2) (2 * 16) 12 = 11 := gold_code_parameters.2
  have hk16 : maxCodeDim (ZMod 2) 16 ((12 + 1) / 2) = 7 := maxCodeDim_sixteen_six
  have hno : ∀ C : Submodule (ZMod 2) (Fin (2 * 16) → ZMod 2),
      finrank (ZMod 2) C = 11 → ¬IsDiagCoherent 16 12 C := by
    intro C hdim ⟨hC, hcard⟩
    have hub := (optimal_32_12_max_diagonal_intersection.1 C hC hdim).2
    rw [cz2, hk16] at hcard
    omega
  refine ⟨fun C hdim => hno C (hk32 ▸ hdim), ?_, ?_, hk32⟩
  · rcases ex_maxC (ZMod 2) 16 6 with ⟨T, hT, hTdim⟩
    rw [maxCodeDim_sixteen_six] at hTdim
    let g : Fin (2 * 16) → ZMod 2 := fun i => if i.1 < 16 then 0 else 1
    let D := T.map (doublingMap (ZMod 2) 16)
    have hgD : g ∉ D := by
      rintro ⟨u, _, hu⟩
      have h1 : g ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
        rw [← hu]; exact dbl_fst u ⟨0, by omega⟩
      have h2 : g ⟨16, by omega⟩ = u ⟨0, by omega⟩ := by
        rw [← hu]; exact dbl_snd (m := 16) u ⟨0, by omega⟩
      have : (0 : ZMod 2) = 1 := by simpa [g] using h1.trans h2.symm
      exact zero_ne_one this
    let C := D ⊔ span (ZMod 2) {g}
    have hCdist : HasMinDist C 12 := by
      intro c hc hc0
      rw [Submodule.mem_sup] at hc
      rcases hc with ⟨_, ⟨u, hu, rfl⟩, w, hw, rfl⟩
      rw [mem_span_singleton] at hw
      rcases hw with ⟨a, rfl⟩
      rcases z2_01 a with rfl | rfl
      · simp only [zero_smul, add_zero] at hc0 ⊢
        have hu0 : u ≠ 0 := fun h0 => hc0 (by simp [h0])
        rw [wt_dbl]
        have := hT u hu hu0
        omega
      · simp only [one_smul]
        have hwt16 : hammingNorm (doublingMap (ZMod 2) 16 u + g) = 16 := by
          have hpair : ∀ j : Fin 16,
              (if (doublingMap (ZMod 2) 16 u + g) ⟨j.1, by omega⟩ ≠ 0 then 1 else 0) +
              (if (doublingMap (ZMod 2) 16 u + g) ⟨16 + j.1, by omega⟩ ≠ 0 then 1 else 0) = 1 := by
            intro j
            have h1 : (doublingMap (ZMod 2) 16 u + g) ⟨j.1, by omega⟩ = u j := by
              change doublingMap (ZMod 2) 16 u ⟨j.1, _⟩ + g ⟨j.1, _⟩ = u j
              rw [dbl_fst]; simp [g, j.2]
            have h2 : (doublingMap (ZMod 2) 16 u + g) ⟨16 + j.1, by omega⟩ = u j + 1 := by
              have hge : ¬(16 + j.1 < 16) := by omega
              change doublingMap (ZMod 2) 16 u ⟨16 + j.1, _⟩ + g ⟨16 + j.1, _⟩ = u j + 1
              rw [dbl_snd]; simp [g, hge]
            rw [h1, h2]
            rcases z2_01 (u j) with hj | hj <;> simp [hj, z2_11]
          have hsum : hammingNorm (doublingMap (ZMod 2) 16 u + g) =
              ∑ i : Fin (2 * 16), if (doublingMap (ZMod 2) 16 u + g) i ≠ 0 then 1 else 0 := by
            simp [haeqsu]
          rw [hsum]
          let eqv : Fin (16 + 16) ≃ Fin (2 * 16) := finCongr rfl
          rw [← sum_comp eqv, Fin.sum_univ_add, ← sum_add_distrib]
          exact (sum_congr rfl fun j _ => hpair j).trans (by simp)
        omega
    have hcoh : IsDiagCoherent 16 12 C :=
      qcoh_le hCdist le_sup_left (by rw [hk16, hTdim])
    have hDdim : finrank (ZMod 2) D = 7 := by
      rw [fr_map (dbl_inj (ZMod 2) 16), hTdim]
    have hCdim : finrank (ZMod 2) C = 8 := by
      have hdisj : D ⊓ span (ZMod 2) {g} = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
        rcases mem_inf.1 hx with ⟨hxD, hxs⟩
        rw [mem_span_singleton] at hxs
        rcases hxs with ⟨a, rfl⟩
        rcases z2_01 a with rfl | rfl
        · simp
        · simp only [one_smul] at hxD
          exact absurd hxD hgD
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq D (span (ZMod 2) {g})
      have hg0 : g ≠ 0 := fun h0 => hgD (h0 ▸ D.zero_mem)
      rw [hdisj, finrank_bot, add_zero, hDdim, finrank_span_singleton hg0] at hsup
      exact hsup
    exact hCdim ▸ lema C hcoh
  · rcases exatma (ZMod 2) 16 12 with ⟨C, hC, hdim⟩
    have hle : finrank (ZMod 2) C ≤ 11 := hk32 ▸ le_mCD C hC.1
    have hne : finrank (ZMod 2) C ≠ 11 := fun h11 => hno C h11 hC
    omega

/-- **Negative resolution of Problem 6.30 (arXiv:2610.33676v1)**: it is not the case that for every
`m >= 2` and every `1 <= d <= 2 * m` there exists a `d`-diagonal-coherent binary linear code of
length `2 * m` and optimal dimension `kappa(2 * m, d)`. -/
theorem problem_6_30_disproof :
    ¬∀ m d : ℕ, 2 ≤ m → 1 ≤ d → d ≤ 2 * m →
      ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsDiagCoherent m d C ∧ Module.finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * m) d := by
  intro hall
  rcases hall 16 12 (by omega) (by omega) (by omega) with ⟨C, hC, hdim⟩
  exact no_optimal_12_diagCoherent_32.1 C hdim hC

/-- Strengthened disproof of Problem 6.30 restricted to nontrivial error-correcting distances
`3 <= d <= 2 * m` (indeed `5 <= d <= 2 * m`). -/
theorem problem_6_30_disproof_ge_three :
    ¬∀ m d : ℕ, 2 ≤ m → 3 ≤ d → d ≤ 2 * m →
      ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsDiagCoherent m d C ∧ Module.finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * m) d := by
  intro hall
  rcases hall 16 12 (by omega) (by omega) (by omega) with ⟨C, hC, hdim⟩
  exact no_optimal_12_diagCoherent_32.1 C hdim hC

private lemma hasp {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    2 ≤ hammingRedundancy q n ∧
      n * (q - 1) ≤ q ^ hammingRedundancy q n - 1 ∧
      ∀ r : ℕ, 2 ≤ r → n * (q - 1) ≤ q ^ r - 1 → hammingRedundancy q n ≤ r := by
  let S : Set ℕ := {r : ℕ | 2 ≤ r ∧ n * (q - 1) ≤ q ^ r - 1}
  have hne : S.Nonempty := by
    refine ⟨n + 2, by omega, ?_⟩
    have hgeom : n * (q - 1) + 1 ≤ q ^ (n + 2) := by
      clear S
      induction n with
      | zero => simpa using Nat.one_le_pow 2 q (by omega)
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk
          have hq2 : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
          have hq3 : 2 * (q * q) ≤ q ^ 3 := by
            rw [show q ^ 3 = q * (q * q) by ring]; exact Nat.mul_le_mul_right _ hq
          change 1 * (q - 1) + 1 ≤ q ^ 3
          omega
        · have hk1 : 1 ≤ k := by omega
          have ih' := ih hk1
          have hpow : q ^ (k + 2) * q = q ^ (k + 3) := rfl
          have hge : q ^ (k + 2) * 2 ≤ q ^ (k + 3) := hpow ▸ Nat.mul_le_mul_left _ hq
          have hqpos : q - 1 ≤ q ^ (k + 2) := by
            have : q ≤ q ^ (k + 2) := Nat.le_self_pow (by omega) q
            omega
          calc (k + 1) * (q - 1) + 1 = (k * (q - 1) + 1) + (q - 1) := by ring
            _ ≤ q ^ (k + 2) + q ^ (k + 2) := Nat.add_le_add ih' hqpos
            _ = q ^ (k + 2) * 2 := by ring
            _ ≤ q ^ (k + 3) := hge
    omega
  rcases Nat.sInf_mem hne with ⟨h2, hle⟩
  exact ⟨h2, hle, fun r hr1 hr2 => Nat.sInf_le ⟨hr1, hr2⟩⟩
private lemma habo1 {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    2 ≤ hammingRedundancy q n ∧
      n * (q - 1) ≤ q ^ hammingRedundancy q n - 1 ∧
      (3 ≤ hammingRedundancy q n → q ^ (hammingRedundancy q n - 1) - 1 < n * (q - 1)) := by
  rcases hasp hq hn with ⟨h2, hle, hmin⟩
  refine ⟨h2, hle, fun h3 => ?_⟩
  by_contra hge
  have := hmin (hammingRedundancy q n - 1) (by omega) (by omega)
  omega
private lemma hatwbo {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ hammingRedundancy 2 n ∧
      2 ^ (hammingRedundancy 2 n - 1) ≤ n ∧
      n ≤ 2 ^ hammingRedundancy 2 n - 1 := by
  rcases hasp (q := 2) (n := n) (by omega) (by omega) with ⟨h2, hle, hmin⟩
  refine ⟨h2, ?_, by simpa using hle⟩
  by_cases hr2 : hammingRedundancy 2 n = 2
  · rw [hr2]; omega
  · have hr3 : 2 ≤ hammingRedundancy 2 n - 1 := by omega
    by_contra hlt
    have hprev : n * (2 - 1) ≤ 2 ^ (hammingRedundancy 2 n - 1) - 1 := by omega
    have := hmin (hammingRedundancy 2 n - 1) hr3 hprev
    omega
private lemma fize (F : Type*) [Field F] {m : ℕ} (hm : 1 ≤ m) :
    finrank F ↥(zeroSumHyperplane F m) = m - 1 := by
  let sumMap : (Fin m → F) →ₗ[F] F :=
    { toFun := fun u => ∑ i : Fin m, u i
      map_add' := fun _ _ => sum_add_distrib
      map_smul' := fun a u => (mul_sum univ u a).symm }
  have hrn := finrank_range_add_finrank_ker sumMap
  have hsurj : Surjective sumMap := fun a =>
    ⟨Pi.single ⟨0, hm⟩ a, by simp [sumMap]⟩
  have hr1 : finrank F (LinearMap.range sumMap) = 1 := by
    rw [LinearMap.range_eq_top.2 hsurj, finrank_eq topEquiv, Module.finrank_self]
  rw [hr1, finrank_fin_fun] at hrn
  change 1 + finrank F ↥(zeroSumHyperplane F m) = m at hrn
  omega
private lemma haze (F : Type*) [Field F] [DecidableEq F] (m : ℕ) :
    HasMinDist (zeroSumHyperplane F m) 2 := by
  intro u hu hu0
  by_contra hlt
  have hw1 : hammingNorm u = 1 := by
    have hpos : 0 < hammingNorm u := hammingNorm_pos_iff.2 hu0
    omega
  rcases Finset.card_eq_one.1 hw1 with ⟨i₀, hi₀⟩
  have hsum : ∑ i : Fin m, u i = u i₀ :=
    Finset.sum_eq_single i₀ (fun i _ hne => by
      by_contra hui
      have : i ∈ ({i₀} : Finset (Fin m)) := hi₀ ▸ mem_filter.2 ⟨mem_univ i, hui⟩
      exact hne (mem_singleton.1 this)) (fun h => absurd (mem_univ i₀) h)
  have hui₀ : u i₀ ≠ 0 := by
    have : i₀ ∈ univ.filter (fun i : Fin m => u i ≠ 0) := hi₀ ▸ Finset.mem_singleton_self i₀
    exact (mem_filter.1 this).2
  have h0 : ∑ i : Fin m, u i = 0 := hu
  exact hui₀ (hsum.symm.trans h0)
private lemma madion (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    maxCodeDim F n 1 = n := by
  refine le_antisymm (malele F n 1) ?_
  have htop : HasMinDist (⊤ : Submodule F (Fin n → F)) 1 :=
    fun c _ hc0 => hammingNorm_pos_iff.2 hc0
  have hfr : finrank F (⊤ : Submodule F (Fin n → F)) = n := by
    rw [finrank_eq topEquiv, finrank_fin_fun]
  have hle := le_mCD (⊤ : Submodule F (Fin n → F)) htop
  rwa [hfr] at hle
private lemma maditw (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) :
    maxCodeDim F n 2 = n - 1 := by
  refine le_antisymm ?_ ?_
  · rw [maleif]
    intro C hC
    by_contra hgt
    have hle := fr_le C
    have heq : finrank F C = n := by omega
    have htop : C = ⊤ := eq_top_of_finrank_eq (heq.trans (finrank_fin_fun F).symm)
    let e₀ : Fin n → F := Pi.single ⟨0, hn⟩ 1
    have he₀ : e₀ ≠ 0 := fun h => (one_ne_zero (α := F)) (by simpa [e₀] using congrFun h ⟨0, hn⟩)
    have hw := hC e₀ (htop ▸ Submodule.mem_top) he₀
    have hw1 : hammingNorm e₀ = 1 := by
      have : (univ.filter fun i : Fin n => e₀ i ≠ 0) = {⟨0, hn⟩} := by
        ext i; simp [e₀, Pi.single_apply, one_ne_zero]
      rw [hammingNorm, this, card_singleton]
    omega
  · rw [← fize F hn]
    exact le_mCD (zeroSumHyperplane F n) (haze F n)
private lemma bicoeq {m : ℕ} (hm : 1 ≤ m)
    (T : Submodule (ZMod 2) (Fin m → ZMod 2)) (hT : HasMinDist T 2)
    (hdim : finrank (ZMod 2) T = m - 1) :
    T = zeroSumHyperplane (ZMod 2) m := by
  have hd1 : finrank (ZMod 2) ↥(dualCode T) = 1 := by
    have := fr_dual T
    omega
  rcases exists_mem_ne_zero_of_ne_bot
    (fun h : dualCode T = ⊥ => by rw [h, finrank_bot (ZMod 2) (Fin m → ZMod 2)] at hd1; omega)
    with ⟨a, ha, ha0⟩
  have hall1 : ∀ i : Fin m, a i = 1 := by
    intro i
    rcases z2_01 (a i) with h0 | h1
    · exfalso
      let ei : Fin m → ZMod 2 := Pi.single i 1
      have hmem : ei ∈ dualCode (dualCode T) := by
        intro x hx
        have hspan : span (ZMod 2) {a} = dualCode T :=
          eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem a _).2 ha)
            ((finrank_span_singleton ha0).trans hd1.symm)
        rw [← hspan, mem_span_singleton] at hx
        rcases hx with ⟨c, rfl⟩
        simp [ei, Pi.single_apply, h0]
      rw [dudu] at hmem
      have hei0 : ei ≠ 0 := fun h =>
        (one_ne_zero (α := ZMod 2)) (by simpa [ei] using congrFun h i)
      have hw := hT ei hmem hei0
      have hw1 : hammingNorm ei = 1 := by
        have : (univ.filter fun j => ei j ≠ 0) = {i} := by
          ext j; simp [ei, Pi.single_apply, one_ne_zero]
        rw [hammingNorm, this, card_singleton]
      omega
    · exact h1
  have hle : T ≤ zeroSumHyperplane (ZMod 2) m := by
    intro u hu
    change ∑ i, u i = 0
    simpa [hall1] using ha u hu
  exact eq_of_le_of_finrank_eq hle
    (hdim.trans (fize (ZMod 2) hm).symm)
private def pcC {F : Type*} [Field F] {n r : ℕ}
    (col : Fin n → Fin r → F) : Submodule F (Fin n → F) :=
  LinearMap.ker
    ({ toFun := fun c k => ∑ i : Fin n, c i * col i k
       map_add' := fun u v => by
         ext k; simp [add_mul, sum_add_distrib]
       map_smul' := fun a u => funext fun k => by
        change ∑ i, a * u i * col i k = a * ∑ i, u i * col i k
        rw [mul_sum]; exact sum_congr rfl fun i _ => mul_assoc _ _ _ } :
      (Fin n → F) →ₗ[F] (Fin r → F))
private lemma mem_pc {F : Type*} [Field F] {n r : ℕ}
    {col : Fin n → Fin r → F} {c : Fin n → F} :
    c ∈ pcC col ↔ ∑ i : Fin n, c i • col i = 0 := by
  rw [pcC, mem_ker]
  change (fun k => ∑ i, c i * col i k) = 0 ↔ _
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
private lemma dupa {F : Type*} [Field F] {n r : ℕ}
    (col : Fin n → Fin r → F) :
    dualCode (pcC col) =
      span F (Set.range fun k : Fin r => fun i : Fin n => col i k) := by
  let S : Submodule F (Fin n → F) :=
    span F (Set.range fun k : Fin r => fun i : Fin n => col i k)
  have hdualS : dualCode S = pcC col := by
    ext c
    rw [mem_pc]
    constructor
    · intro hc
      ext k
      have := hc (fun i => col i k) (subset_span ⟨k, rfl⟩)
      simpa [mul_comm, Finset.sum_apply] using this
    · intro hc x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, rfl⟩
        have := congrFun hc k
        simpa [Finset.sum_apply, mul_comm] using this
      · simp
      · intro u v _ _ hu hv
        simp only [Pi.add_apply, mul_add, sum_add_distrib, hu, hv, add_zero]
      · intro a u _ hu
        change ∑ i, c i * (a * u i) = 0
        have : ∑ i, c i * (a * u i) = a * ∑ i, c i * u i := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        rw [this, hu, mul_zero]
  rw [← hdualS, dudu]
private lemma fr_pc {F : Type*} [Field F] {n r : ℕ}
    (col : Fin n → Fin r → F)
    (hspan : span F (Set.range col) = ⊤) :
    finrank F ↥(pcC col) = n - r := by
  let syn : (Fin n → F) →ₗ[F] (Fin r → F) :=
    { toFun := fun c k => ∑ i : Fin n, c i * col i k
      map_add' := fun u v => by ext k; simp [add_mul, sum_add_distrib]
      map_smul' := fun a u => by ext k; simp [mul_assoc, mul_sum] }
  have hrng : LinearMap.range syn = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    ext k
    simp [syn, Pi.single_apply]
  have hrn := finrank_range_add_finrank_ker syn
  rw [hrng, finrank_eq topEquiv, finrank_fin_fun, finrank_fin_fun] at hrn
  have hker : LinearMap.ker syn = pcC col := by
    ext c; simp [syn, pcC, mem_ker]
  rw [hker] at hrn
  omega
private lemma bipami {n r : ℕ}
    (col : Fin n → Fin r → ZMod 2) (hnz : ∀ i, col i ≠ 0) (hinj : Injective col) :
    HasMinDist (pcC col) 3 := by
  classical
  intro c hc hc0
  rw [mem_pc] at hc
  by_contra hlt
  have hpos : 0 < hammingNorm c := hammingNorm_pos_iff.2 hc0
  have h12 : hammingNorm c = 1 ∨ hammingNorm c = 2 := by omega
  let S := univ.filter fun i : Fin n => c i ≠ 0
  have hsum : ∑ i ∈ S, col i = 0 := by
    rw [← hc]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin n => c i ≠ 0)]
    have h2 : ∑ i ∈ univ.filter (fun i : Fin n => ¬c i ≠ 0), c i • col i = 0 :=
      sum_eq_zero fun i hi => by simp [not_not.1 (mem_filter.1 hi).2]
    rw [h2, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [(zmtwne1 (c i)).1 (mem_filter.1 hi).2, one_smul]
  rcases h12 with h1 | h2
  · have hSc : S.card = 1 := h1
    rcases Finset.card_eq_one.1 hSc with ⟨i, hi⟩
    rw [hi, sum_singleton] at hsum
    exact hnz i hsum
  · have hSc : S.card = 2 := h2
    rcases Finset.card_eq_two.1 hSc with ⟨i, j, hij, hi⟩
    rw [hi, Finset.sum_pair hij] at hsum
    have heq : col i = col j := funext fun t => by
      have := congrArg (· + col j t) (congrFun hsum t)
      simp only [Pi.add_apply, Pi.zero_apply] at this
      rwa [add_assoc, z2_2, add_zero, zero_add] at this
    exact hij (hinj heq)
private lemma bipami1 {n r : ℕ}
    (col : Fin n → Fin r → ZMod 2) (hnz : ∀ i, col i ≠ 0) (hinj : Injective col)
    (hodd : ∀ i : Fin n, col i ⟨0, by
      by_contra hr0
      have hr : r = 0 := by omega
      subst hr
      exact hnz i (Subsingleton.elim _ _)⟩ = 1) (hr : 1 ≤ r) :
    HasMinDist (pcC col) 4 := by
  classical
  have h3 := bipami col hnz hinj
  intro c hc hc0
  have hge3 := h3 c hc hc0
  by_contra hlt
  have hw3 : hammingNorm c = 3 := by omega
  rw [mem_pc] at hc
  have h0 := congrFun hc ⟨0, hr⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
  have hodd' : ∀ i : Fin n, col i ⟨0, hr⟩ = 1 := hodd
  simp only [hodd', mul_one] at h0
  have hev := (zmtwsu1 c).1 h0
  rw [hw3] at hev
  rcases hev with ⟨k, hk⟩
  omega
private lemma bipapa {m r : ℕ}
    (base : Fin m → Fin r → ZMod 2) (e : Fin r → ZMod 2) :
    let col : Fin (2 * m) → Fin r → ZMod 2 := fun i =>
      if h : i.1 < m then base ⟨i.1, h⟩ else base ⟨i.1 - m, by omega⟩ + e
    (zeroSumHyperplane (ZMod 2) m).map (doublingMap (ZMod 2) m) ≤ pcC col := by
  rintro col _ ⟨u, hu, rfl⟩
  rw [mem_pc]
  have hu0 : ∑ j : Fin m, u j = 0 := hu
  let eqv : Fin (m + m) ≃ Fin (2 * m) := finCongr (Nat.two_mul m).symm
  rw [← sum_comp eqv (fun i => doublingMap (ZMod 2) m u i • col i), Fin.sum_univ_add,
    ← sum_add_distrib]
  have hcancel : ∀ j : Fin m,
      doublingMap (ZMod 2) m u (eqv (Fin.castAdd m j)) • col (eqv (Fin.castAdd m j)) +
      doublingMap (ZMod 2) m u (eqv (Fin.natAdd m j)) • col (eqv (Fin.natAdd m j)) =
        u j • e := by
    intro j
    have h1 : col (eqv (Fin.castAdd m j)) = base j := by simp [col, eqv, j.2]
    have h2 : col (eqv (Fin.natAdd m j)) = base j + e := by
      have hge : ¬(m + j.1 < m) := by omega
      change (if h : m + j.1 < m then base ⟨m + j.1, h⟩ else base ⟨m + j.1 - m, _⟩ + e) = _
      simp [hge]
    rw [h1, h2]
    have hd1 : doublingMap (ZMod 2) m u (eqv (Fin.castAdd m j)) = u j := dbl_fst u j
    have hd2 : doublingMap (ZMod 2) m u (eqv (Fin.natAdd m j)) = u j := dbl_snd u j
    rw [hd1, hd2, smul_add, ← add_assoc]
    ext k
    simp [z2_2]
  rw [sum_congr rfl fun j _ => hcancel j, ← Finset.sum_smul, hu0, zero_smul]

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
  classical
  set r₀ := hammingRedundancy 2 (2 * m - 1)
  set r₄ := r₀ + 1
  rcases hatwbo (n := 2 * m - 1) (by omega) with ⟨hr₀2, hlo, hhi⟩
  have hpos_r₀ : 1 ≤ 2 ^ r₀ := Nat.one_le_two_pow
  change 2 ^ (r₀ - 1) ≤ 2 * m - 1 at hlo
  change 2 * m - 1 ≤ 2 ^ r₀ - 1 at hhi
  have h2m_le : 2 * m ≤ 2 ^ r₀ := by omega
  have h2m_gt : 2 ^ (r₀ - 1) < 2 * m := by omega
  have hm_le : m ≤ 2 ^ (r₀ - 1) := by
    have : 2 ^ r₀ = 2 * 2 ^ (r₀ - 1) := by
      rcases r₀ with _ | r'
      · omega
      · simp [pow_succ, mul_comm]
    omega
  have hub : maxCodeDim (ZMod 2) (2 * m) 4 ≤ 2 * m - r₄ := by
    rw [maleif]
    intro C hC
    have hlen : 2 * m = (2 * m - 1) + 1 := by omega
    let punc : C →ₗ[ZMod 2] (Fin (2 * m - 1) → ZMod 2) :=
      { toFun := fun c j => c.1 ⟨j.1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hwt : ∀ c : Fin (2 * m) → ZMod 2,
        hammingNorm c ≤ hammingNorm (fun j : Fin (2 * m - 1) => c ⟨j.1, by omega⟩) + 1 := by
      intro c
      let S := univ.filter fun i : Fin (2 * m) => c i ≠ 0
      let S' := (univ.filter fun j : Fin (2 * m - 1) => c ⟨j.1, by omega⟩ ≠ 0).map
        ⟨fun j : Fin (2 * m - 1) => (⟨j.1, by omega⟩ : Fin (2 * m)),
          fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
      have hsub : S ⊆ insert ⟨2 * m - 1, by omega⟩ S' := by
        intro i hi
        by_cases hlast : i.1 = 2 * m - 1
        · exact mem_insert.2 (Or.inl (Fin.ext hlast))
        · refine mem_insert.2 (Or.inr (Finset.mem_map.2 ⟨⟨i.1, by omega⟩, ?_, Fin.ext rfl⟩))
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩
      have h1 := card_le_card hsub
      have h2 := Finset.card_insert_le (⟨2 * m - 1, by omega⟩ : Fin (2 * m)) S'
      have h3 : S'.card = hammingNorm (fun j : Fin (2 * m - 1) => c ⟨j.1, by omega⟩) :=
        card_map _
      change S.card ≤ _
      omega
    have hinj : Injective punc := by
      intro a b hab
      by_contra hne
      have hsub : a.1 - b.1 ≠ 0 := sub_ne_zero.2 (fun h => hne (Subtype.ext h))
      have hw := hC (a.1 - b.1) (C.sub_mem a.2 b.2) hsub
      have hle := hwt (a.1 - b.1)
      have hp0 : (fun j : Fin (2 * m - 1) => (a.1 - b.1) ⟨j.1, by omega⟩) = 0 := by
        ext j; exact sub_eq_zero.2 (congrFun hab j)
      rw [hp0, hammingNorm_zero] at hle
      omega
    have hp3 : HasMinDist (LinearMap.range punc) 3 := by
      rintro _ ⟨a, rfl⟩ hne
      have ha0 : a.1 ≠ 0 := fun h0 => hne (by ext j; exact congrFun h0 ⟨j.1, by omega⟩)
      have hw := hC a.1 a.2 ha0
      have hle := hwt a.1
      change hammingNorm a.1 ≤ hammingNorm (punc a) + 1 at hle
      omega
    have hsp := bin_sp (e := 1) (LinearMap.range punc) hp3
    rw [finrank_range_of_inj hinj] at hsp
    have hsum : ∑ j ∈ Finset.range 2, Nat.choose (2 * m - 1) j = 2 * m := by
      simp only [sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
        Nat.choose_one_right]
      omega
    rw [hsum] at hsp
    by_contra hgt
    have hred : (2 * m - 1) - finrank (ZMod 2) C ≤ r₀ - 1 := by omega
    have hpow : 2 ^ ((2 * m - 1) - finrank (ZMod 2) C) ≤ 2 ^ (r₀ - 1) :=
      Nat.pow_le_pow_right (by omega) hred
    omega
  let e : Fin r₄ → ZMod 2 := Pi.single ⟨1, by omega⟩ 1
  let slice : Finset (Fin r₄ → ZMod 2) :=
    univ.filter fun x => x ⟨0, by omega⟩ = 1 ∧ x ⟨1, by omega⟩ = 0
  have hslice_card : slice.card = 2 ^ (r₀ - 1) := by
    have : slice.card = card (Fin (r₀ - 1) → ZMod 2) := by
      rw [← card_coe]
      refine (Fintype.card_of_bijective
        (f := fun (v : Fin (r₀ - 1) → ZMod 2) =>
          (⟨fun k => if hk0 : k.1 = 0 then 1 else if hk1 : k.1 = 1 then 0
              else v ⟨k.1 - 2, by omega⟩, by
            refine mem_filter.2 ⟨mem_univ _, rfl, ?_⟩
            simp⟩ : slice)) ⟨?_, ?_⟩).symm
      · intro v₁ v₂ h
        ext t
        have := congrFun (congrArg Subtype.val h) ⟨t.1 + 2, by omega⟩
        simpa using this
      · rintro ⟨x, hx⟩
        simp only [slice, mem_filter, mem_univ, true_and] at hx
        refine ⟨fun t => x ⟨t.1 + 2, by omega⟩, Subtype.ext ?_⟩
        ext ⟨k, hk⟩
        by_cases hk0 : k = 0
        · subst hk0; exact hx.1.symm
        · by_cases hk1 : k = 1
          · subst hk1; exact hx.2.symm
          · simp only [hk0, hk1, ↓reduceDIte]
            exact congrArg x (Fin.ext (Nat.sub_add_cancel (by omega)))
    rw [this]; simp
  let embSlice : Fin (2 ^ (r₀ - 1)) ≃ slice :=
    (equivFinOfCardEq (by simp [hslice_card])).symm
  let base : Fin m → Fin r₄ → ZMod 2 := fun j => (embSlice ⟨j.1, lt_of_lt_of_le j.2 hm_le⟩).1
  let col : Fin (2 * m) → Fin r₄ → ZMod 2 := fun i =>
    if h : i.1 < m then base ⟨i.1, h⟩ else base ⟨i.1 - m, by omega⟩ + e
  have hodd : ∀ i : Fin (2 * m), col i ⟨0, by omega⟩ = 1 := by
    intro i
    simp only [col]
    split_ifs with h
    · exact (mem_filter.1 (embSlice _).2).2.1
    · have hb := (mem_filter.1 (embSlice ⟨i.1 - m, by omega⟩).2).2.1
      have he : e ⟨0, by omega⟩ = 0 := by simp [e]
      change (embSlice ⟨i.1 - m, by omega⟩).1 ⟨0, by omega⟩ + e ⟨0, by omega⟩ = 1
      rw [hb, he, add_zero]
  have hnz : ∀ i : Fin (2 * m), col i ≠ 0 := fun i h0 =>
    one_ne_zero ((hodd i).symm.trans (congrFun h0 ⟨0, by omega⟩))
  have hinj : Injective col := by
    have hbit1 : ∀ i : Fin (2 * m), col i ⟨1, by omega⟩ = if i.1 < m then 0 else 1 := by
      intro i
      simp only [col]
      split_ifs with h
      · exact (mem_filter.1 (embSlice ⟨i.1, by omega⟩).2).2.2
      · have hb := (mem_filter.1 (embSlice ⟨i.1 - m, by omega⟩).2).2.2
        change (embSlice ⟨i.1 - m, by omega⟩).1 ⟨1, by omega⟩ + e ⟨1, by omega⟩ = 1
        simp [hb, e]
    have hbase_inj : Injective base := fun a b h => by
      have := congrArg Fin.val (embSlice.injective (Subtype.ext h))
      exact Fin.ext this
    intro i₁ i₂ h
    have hb12 := (hbit1 i₁).symm.trans ((congrFun h ⟨1, by omega⟩).trans (hbit1 i₂))
    by_cases h1 : i₁.1 < m <;> by_cases h2 : i₂.1 < m
    · simp only [col, h1, h2, ↓reduceDIte] at h
      exact Fin.ext (Fin.mk.inj (hbase_inj h))
    · simp [h1, h2] at hb12
    · simp [h1, h2] at hb12
    · simp only [col, h1, h2, ↓reduceDIte] at h
      have : i₁.1 - m = i₂.1 - m := Fin.mk.inj (hbase_inj (add_right_cancel h))
      exact Fin.ext (by omega)
  have hspan : span (ZMod 2) (Set.range col) = ⊤ := by
    by_contra hne
    let W := span (ZMod 2) (Set.range col)
    have hWlt : finrank (ZMod 2) W < r₄ := by
      have hle := fr_le W
      have hne' : finrank (ZMod 2) W ≠ r₄ := fun heq =>
        hne (eq_top_of_finrank_eq (heq.trans (finrank_fin_fun _).symm))
      omega
    let c0 : W := ⟨col ⟨0, by omega⟩, subset_span ⟨⟨0, by omega⟩, rfl⟩⟩
    let phi : W →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w => w.1 ⟨0, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hphi_surj : Surjective phi := fun a =>
      ⟨a • c0, by rw [map_smul]; have hc01 : phi c0 = 1 := hodd ⟨0, by omega⟩; simp [hc01]⟩
    have hker_dim : finrank (ZMod 2) (LinearMap.ker phi) ≤ r₀ - 1 := by
      have hrn := finrank_range_add_finrank_ker phi
      have hr1 : finrank (ZMod 2) (LinearMap.range phi) = 1 := by
        rw [LinearMap.range_eq_top.2 hphi_surj, finrank_eq topEquiv,
          Module.finrank_self]
      omega
    have hmap_inj : Injective (fun i : Fin (2 * m) =>
        (⟨⟨col i, subset_span ⟨i, rfl⟩⟩ - c0, by
          rw [mem_ker, map_sub]
          have h1 : phi ⟨col i, subset_span ⟨i, rfl⟩⟩ = 1 := hodd i
          have h2 : phi c0 = 1 := hodd ⟨0, by omega⟩
          rw [h1, h2, sub_self]⟩ :
          LinearMap.ker phi)) := by
      intro i₁ i₂ h
      have := sub_left_injective (congrArg (fun x : LinearMap.ker phi => x.1.1) h)
      exact hinj this
    have hcard_le := card_le_of_injective _ hmap_inj
    rw [Fintype.card_fin, card_eq_pow_finrank (K := ZMod 2), cz2] at hcard_le
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hker_dim
    omega
  let C₀ := pcC col
  have hC₀dist : HasMinDist C₀ 4 :=
    bipami1 col hnz hinj hodd (by omega)
  have hC₀dim : finrank (ZMod 2) C₀ = 2 * m - r₄ := fr_pc col hspan
  have hEm : finrank (ZMod 2) ↥(zeroSumHyperplane (ZMod 2) m) =
      maxCodeDim (ZMod 2) m ((4 + 1) / 2) := by
    change _ = maxCodeDim (ZMod 2) m 2
    rw [fize (ZMod 2) (by omega), maditw (ZMod 2) (by omega)]
  have hC₀coh : IsDiagCoherent m 4 C₀ :=
    qcoh_le hC₀dist (bipapa base e) hEm
  have hk4 : maxCodeDim (ZMod 2) (2 * m) 4 = 2 * m - r₄ :=
    le_antisymm hub (hC₀dim ▸ le_mCD C₀ hC₀dist)
  have hk4d : maxDiagCoherentDim (ZMod 2) m 4 = 2 * m - r₄ :=
    le_antisymm (hk4 ▸ mDC_le (ZMod 2) m 4)
      (hC₀dim ▸ lema C₀ hC₀coh)
  refine ⟨hk4, hk4d, ?_, C₀, hC₀coh, hC₀dim.trans hk4.symm⟩
  intro C hC
  rw [IsDiagCoherent, isiffi] at hC
  rcases hC with ⟨hCdist, hCfr⟩
  let T := C.comap (doublingMap (ZMod 2) m)
  have hTdist : HasMinDist T 2 := sfprha (s := 2) (by omega) hCdist
  have hTfr : finrank (ZMod 2) T = m - 1 := by
    have h1 : finrank (ZMod 2) ↥(C ⊓ diagonalSubspace (ZMod 2) m) =
        finrank (ZMod 2) T := cofofi (s := 2) (by omega) C
    rw [← h1, hCfr]
    exact maditw (ZMod 2) (by omega)
  have hTeq : T = zeroSumHyperplane (ZMod 2) m :=
    bicoeq (by omega) T hTdist hTfr
  rw [← hTeq]
  ext x
  simp only [mem_inf, diagonalSubspace, foldDiagSubspace, LinearMap.mem_range,
    Submodule.mem_map, mem_comap, T, doublingMap]
  exact ⟨fun ⟨hx, u, hux⟩ => ⟨u, hux.symm ▸ hx, hux⟩, fun ⟨u, hu, hux⟩ => ⟨hux ▸ hu, u, hux⟩⟩

/-- **Universal binary no-loss theorem for all `d in {1, 2, 3, 4}` (Problem 6.30 affirmative for
`d <= 4`)**: for every `m >= 2` and every `1 <= d <= 4`, there exists a `d`-diagonal-coherent
binary code of length `2 * m` and optimal dimension `kappa(2 * m, d)`. -/
theorem diagCoherent_no_loss_le_four {m d : ℕ} (hm : 2 ≤ m) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) :
    maxDiagCoherentDim (ZMod 2) m d = maxCodeDim (ZMod 2) (2 * m) d ∧
      ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsDiagCoherent m d C ∧ Module.finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * m) d := by
  suffices h : ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      IsDiagCoherent m d C ∧ finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * m) d by
    rcases h with ⟨C, hC, hdim⟩
    exact ⟨le_antisymm (mDC_le (ZMod 2) m d)
      (hdim ▸ lema C hC), C, hC, hdim⟩
  interval_cases d
  · refine ⟨⊤, ?_, ?_⟩
    · refine qcoh_le (fun c _ hc0 => hammingNorm_pos_iff.2 hc0)
        (T := ⊤) (fun _ _ => Submodule.mem_top) ?_
      change finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin m → ZMod 2)) =
        maxCodeDim (ZMod 2) m 1
      rw [madion, finrank_eq topEquiv, finrank_fin_fun]
    · rw [madion, finrank_eq topEquiv, finrank_fin_fun]
  · refine ⟨zeroSumHyperplane (ZMod 2) (2 * m), ?_, ?_⟩
    · refine qcoh_le (haze (ZMod 2) (2 * m))
        (T := ⊤) ?_ ?_
      · rintro _ ⟨u, _, rfl⟩
        change ∑ i : Fin (2 * m), doublingMap (ZMod 2) m u i = 0
        rw [zmtwsu1, wt_dbl]
        exact even_two_mul _
      · change finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin m → ZMod 2)) =
          maxCodeDim (ZMod 2) m 1
        rw [madion, finrank_eq topEquiv, finrank_fin_fun]
    · rw [maditw (ZMod 2) (by omega), fize (ZMod 2) (by omega)]
  · classical
    set r := hammingRedundancy 2 (2 * m)
    rcases hatwbo (n := 2 * m) (by omega) with ⟨hr2, hlo, hhi⟩
    have hr3 : 3 ≤ r := by
      by_contra hlt
      change 2 * m ≤ 2 ^ r - 1 at hhi
      have hr_eq : r = 2 := by omega
      rw [hr_eq] at hhi; omega
    have hm_le : m ≤ 2 ^ (r - 1) - 1 := by
      have : 2 ^ r = 2 * 2 ^ (r - 1) := by
        rcases r with _ | r'
        · omega
        · simp [pow_succ, mul_comm]
      change 2 * m ≤ 2 ^ r - 1 at hhi
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      omega
    have hub : maxCodeDim (ZMod 2) (2 * m) 3 ≤ 2 * m - r := by
      rw [maleif]
      intro C hC
      have hsp := bin_sp (e := 1) C hC
      have hsum : ∑ j ∈ Finset.range 2, Nat.choose (2 * m) j = 2 * m + 1 := by
        simp [sum_range_succ, add_comm]
      rw [hsum] at hsp
      by_contra hgt
      have hred : 2 * m - finrank (ZMod 2) C ≤ r - 1 := by omega
      have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hred
      change 2 ^ (r - 1) ≤ 2 * m at hlo; omega
    let e : Fin r → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
    let slice : Finset (Fin r → ZMod 2) :=
      univ.filter fun x => x ⟨0, by omega⟩ = 0 ∧ x ≠ 0
    have hslice_card : slice.card = 2 ^ (r - 1) - 1 := by
      have h1 : (univ.filter fun x : Fin r → ZMod 2 => x ⟨0, by omega⟩ = 0).card =
          2 ^ (r - 1) := by
        have hbij : (univ.filter fun x : Fin r → ZMod 2 => x ⟨0, by omega⟩ = 0).card =
            card (Fin (r - 1) → ZMod 2) := by
          let S₀ := univ.filter fun x : Fin r → ZMod 2 => x ⟨0, by omega⟩ = 0
          change S₀.card = card (Fin (r - 1) → ZMod 2)
          rw [← card_coe]
          refine (Fintype.card_of_bijective
            (f := fun (v : Fin (r - 1) → ZMod 2) =>
              (⟨fun k => if hk : k.1 = 0 then 0 else v ⟨k.1 - 1, by omega⟩, by simp [S₀]⟩ : S₀))
            ⟨fun v₁ v₂ h => funext fun t => by
              have := congrFun (congrArg Subtype.val h) ⟨t.1 + 1, by omega⟩
              simpa using this,
             fun (x : {v : Fin r → ZMod 2 // v ∈ univ.filter fun v : Fin r → ZMod 2 =>
                 v ⟨0, by omega⟩ = 0}) =>
               ⟨fun t : Fin (r - 1) => x.1 ⟨t.1 + 1, by omega⟩,
                Subtype.ext <| funext fun ⟨k, hk⟩ => by
              by_cases hk0 : k = 0
              · subst hk0; simpa using (mem_filter.1 x.2).2.symm
              · simp only [hk0, ↓reduceDIte]
                exact congrArg x.1 (Fin.ext (Nat.sub_add_cancel (by omega)))⟩⟩).symm
        rw [hbij]; simp
      have heq : slice =
          (univ.filter fun x : Fin r → ZMod 2 => x ⟨0, by omega⟩ = 0).erase 0 := by
        ext x; simp [slice, and_comm]
      rw [heq, card_erase_of_mem (by simp), h1]
    let emb : Fin (2 ^ (r - 1) - 1) ≃ slice :=
      (equivFinOfCardEq (by simp [hslice_card])).symm
    let base : Fin m → Fin r → ZMod 2 := fun j => (emb ⟨j.1, lt_of_lt_of_le j.2 hm_le⟩).1
    let col : Fin (2 * m) → Fin r → ZMod 2 := fun i =>
      if h : i.1 < m then base ⟨i.1, h⟩ else base ⟨i.1 - m, by omega⟩ + e
    have hnz : ∀ i : Fin (2 * m), col i ≠ 0 := by
      intro i
      simp only [col]
      split_ifs with h
      · exact (mem_filter.1 (emb _).2).2.2
      · intro h0
        have := congrFun h0 ⟨0, by omega⟩
        have hb := (mem_filter.1 (emb ⟨i.1 - m, by omega⟩).2).2.1
        change (emb ⟨i.1 - m, by omega⟩).1 ⟨0, by omega⟩ + e ⟨0, by omega⟩ = 0 at this
        simp [hb, e] at this
    have hinj : Injective col := by
      have hbit0 : ∀ i : Fin (2 * m), col i ⟨0, by omega⟩ = if i.1 < m then 0 else 1 := by
        intro i
        simp only [col]
        split_ifs with h
        · exact (mem_filter.1 (emb ⟨i.1, by omega⟩).2).2.1
        · have hb := (mem_filter.1 (emb ⟨i.1 - m, by omega⟩).2).2.1
          change (emb ⟨i.1 - m, by omega⟩).1 ⟨0, by omega⟩ + e ⟨0, by omega⟩ = 1
          simp [hb, e]
      have hbinj : Injective base := fun a b h =>
        Fin.ext (Fin.mk.inj (emb.injective (Subtype.ext h)))
      intro i₁ i₂ h
      have hb12 := (hbit0 i₁).symm.trans ((congrFun h ⟨0, by omega⟩).trans (hbit0 i₂))
      by_cases h1 : i₁.1 < m <;> by_cases h2 : i₂.1 < m
      · simp only [col, h1, h2, ↓reduceDIte] at h
        exact Fin.ext (Fin.mk.inj (hbinj h))
      · simp [h1, h2] at hb12
      · simp [h1, h2] at hb12
      · simp only [col, h1, h2, ↓reduceDIte] at h
        have : i₁.1 - m = i₂.1 - m := Fin.mk.inj (hbinj (add_right_cancel h))
        exact Fin.ext (by omega)
    have hspan : span (ZMod 2) (Set.range col) = ⊤ := by
      by_contra hne
      let W := span (ZMod 2) (Set.range col)
      have hWle : finrank (ZMod 2) W ≤ r - 1 := by
        have h1 := fr_le W
        have h2 : finrank (ZMod 2) W ≠ r := fun heq =>
          hne (eq_top_of_finrank_eq (heq.trans (finrank_fin_fun _).symm))
        omega
      let S : Finset W := univ.image fun i : Fin (2 * m) =>
        (⟨col i, subset_span ⟨i, rfl⟩⟩ : W)
      have hScard : S.card = 2 * m := by
        rw [Finset.card_image_of_injective _ (fun a b h => hinj (congrArg Subtype.val h)),
          Finset.card_fin]
      have h0not : (0 : W) ∉ S := by
        simp only [S, Finset.mem_image, mem_univ, true_and]
        rintro ⟨i, hi⟩
        exact hnz i (congrArg Subtype.val hi)
      have hsub : S ⊆ univ.erase 0 := fun x hx =>
        mem_erase.2 ⟨fun h0 => h0not (h0 ▸ hx), mem_univ x⟩
      have hcard := card_le_card hsub
      rw [hScard, card_erase_of_mem (mem_univ 0), card_univ,
        card_eq_pow_finrank (K := ZMod 2), cz2] at hcard
      have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hWle
      change 2 ^ (r - 1) ≤ 2 * m at hlo; omega
    let C := pcC col
    have hCdist : HasMinDist C 3 := bipami col hnz hinj
    have hCdim : finrank (ZMod 2) C = 2 * m - r := fr_pc col hspan
    have hcoh : IsDiagCoherent m 3 C :=
      qcoh_le hCdist (bipapa base e) (by
        change _ = maxCodeDim (ZMod 2) m 2
        rw [fize (ZMod 2) (by omega), maditw (ZMod 2) (by omega)])
    have hk3 : maxCodeDim (ZMod 2) (2 * m) 3 = 2 * m - r :=
      le_antisymm hub (hCdim ▸ le_mCD C hCdist)
    exact ⟨C, hcoh, hCdim.trans hk3.symm⟩
  · exact (diagCoherent_d4_exact_dimension hm).2.2.2

/-- **Unconditional high-distance no-loss theorem (`m < d <= 2 * m`)**: for every `m >= 1` and
every `m < d <= 2 * m`, one has `kappa(2 * m, d) <= k_2(m, ceil(d/2)) + 1` and there exists a
`d`-diagonal-coherent binary linear code of length `2 * m` and dimension `kappa(2 * m, d)`. -/
theorem diagCoherent_no_loss_high_distance {m d : ℕ} (hm : 1 ≤ m) (hdm : m < d)
    (hd2m : d ≤ 2 * m) :
    maxCodeDim (ZMod 2) (2 * m) d ≤ maxCodeDim (ZMod 2) m ((d + 1) / 2) + 1 ∧
      maxDiagCoherentDim (ZMod 2) m d = maxCodeDim (ZMod 2) (2 * m) d ∧
      ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsDiagCoherent m d C ∧ Module.finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * m) d := by
  classical
  have _ := hm
  set K := maxCodeDim (ZMod 2) (2 * m) d
  set k := maxCodeDim (ZMod 2) m ((d + 1) / 2)
  have hKpos : 1 ≤ K := mapoof (ZMod 2) (by omega) hd2m
  have hkpos : 1 ≤ k := mapoof (ZMod 2) (by omega) (by omega)
  by_cases hK1 : K = 1
  · have hkle : k ≤ 1 := by
      rcases ex_maxC (ZMod 2) m ((d + 1) / 2) with ⟨T, hT, hTdim⟩
      have hC : HasMinDist (T.map (doublingMap (ZMod 2) m)) d := by
        rintro _ ⟨u, hu, rfl⟩ hne
        have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
        rw [wt_dbl]
        have := hT u hu hu0
        omega
      have hle : finrank (ZMod 2) ↥(T.map (doublingMap (ZMod 2) m)) ≤ K :=
        le_mCD _ hC
      rw [fr_map (dbl_inj (ZMod 2) m), hTdim] at hle
      exact hK1 ▸ hle
    have hk1 : k = 1 := by omega
    rcases ex_maxC (ZMod 2) m ((d + 1) / 2) with ⟨T, hT, hTdim⟩
    let C := T.map (doublingMap (ZMod 2) m)
    have hC : HasMinDist C d := by
      rintro _ ⟨u, hu, rfl⟩ hne
      have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
      rw [wt_dbl]
      have := hT u hu hu0
      omega
    have hcoh : IsDiagCoherent m d C := qcoh_le hC le_rfl hTdim
    have hCdim : finrank (ZMod 2) C = K := by
      rw [fr_map (dbl_inj (ZMod 2) m), hTdim]; change k = K; omega
    exact ⟨by omega, le_antisymm (mDC_le (ZMod 2) m d)
      (hCdim ▸ lema C hcoh), C, hcoh, hCdim⟩
  · have hK2 : 2 ≤ K := by omega
    rcases ex_maxC (ZMod 2) (2 * m) d with ⟨C₀, hC₀, hC₀dim⟩
    let wts : Set ℕ := {w | ∃ c ∈ C₀, c ≠ 0 ∧ hammingNorm c = w}
    have hwts_ne : wts.Nonempty := by
      rcases exists_mem_ne_zero_of_ne_bot
        (fun h => by
          rw [show C₀ = ⊥ from h, finrank_bot (ZMod 2) (Fin (2 * m) → ZMod 2)] at hC₀dim
          change 0 = K at hC₀dim; omega) with ⟨c, hc, hc0⟩
      exact ⟨hammingNorm c, c, hc, hc0, rfl⟩
    set w₀ := sInf wts
    rcases Nat.sInf_mem hwts_ne with ⟨c₀, hc₀, hc₀0, hcw₀⟩
    have hC₀w₀ : HasMinDist C₀ w₀ := fun c hc hc0 => Nat.sInf_le ⟨c, hc, hc0, rfl⟩
    have hw₀ge : d ≤ w₀ := by
      rw [show w₀ = hammingNorm c₀ from hcw₀.symm]; exact hC₀ c₀ hc₀ hc₀0
    have hw₀le : w₀ ≤ 2 * m := by
      rw [show w₀ = hammingNorm c₀ from hcw₀.symm]
      simpa [hammingNorm] using
        card_le_univ (univ.filter fun i : Fin (2 * m) => c₀ i ≠ 0)
    have hw₀lt : w₀ < 2 * m := by
      by_contra heq
      have h2m : w₀ = 2 * m := by omega
      have hall1 : ∀ i : Fin (2 * m), c₀ i = 1 := by
        intro i
        apply (zmtwne1 (c₀ i)).1
        have hfull : (univ.filter fun i : Fin (2 * m) => c₀ i ≠ 0) = univ :=
          Finset.eq_univ_of_card _ (by
            have : hammingNorm c₀ = 2 * m := hcw₀.trans h2m
            simpa [hammingNorm] using this)
        have himem : i ∈ univ.filter (fun i : Fin (2 * m) => c₀ i ≠ 0) := by
          rw [hfull]; exact mem_univ i
        exact (mem_filter.1 himem).2
      have hsub : C₀ ≤ span (ZMod 2) {c₀} := by
        intro c hc
        by_cases hc_z : c = 0
        · subst hc_z; exact Submodule.zero_mem _
        · by_cases hcc : c = c₀
          · subst hcc; exact subset_span (Set.mem_singleton _)
          · have hadd : c + c₀ ≠ 0 := fun h => hcc (by
              ext i; have := congrArg (· + c₀ i) (congrFun h i)
              simp only [Pi.add_apply, Pi.zero_apply] at this
              rwa [add_assoc, z2_2, add_zero, zero_add] at this)
            have h1 := hC₀ c hc hc_z
            have h2 := hC₀ (c + c₀) (C₀.add_mem hc hc₀) hadd
            have hcomp : hammingNorm c + hammingNorm (c + c₀) = 2 * m := by
              have hp : ∀ i : Fin (2 * m),
                  (if c i ≠ 0 then 1 else 0) + (if (c + c₀) i ≠ 0 then 1 else 0) = 1 := by
                intro i
                simp only [Pi.add_apply, hall1 i]
                rcases z2_01 (c i) with hi | hi <;>
                  simp [hi, z2_11]
              have : hammingNorm c + hammingNorm (c + c₀) =
                  ∑ i : Fin (2 * m),
                    ((if c i ≠ 0 then 1 else 0) + (if (c + c₀) i ≠ 0 then 1 else 0)) := by
                rw [sum_add_distrib, ← haeqsu, ← haeqsu]
              rw [this, sum_congr rfl fun i _ => hp i]; simp
            omega
      have hfr1 : finrank (ZMod 2) C₀ ≤ 1 :=
        le_trans (Submodule.finrank_mono hsub) (by rw [finrank_span_singleton hc₀0])
      omega
    rcases bin_res C₀ hC₀w₀ hc₀ hc₀0 hcw₀ (by omega) with ⟨R, hR, hRdim⟩
    have hRdist : HasMinDist R ((d + 1) / 2) := hamo hR (by omega)
    have hRlen : 2 * m - w₀ ≤ 2 * m - d := by omega
    have hKm1 : K - 1 ≤ k := by
      have h1 : K - 1 ≤ maxCodeDim (ZMod 2) (2 * m - w₀) ((d + 1) / 2) := by
        have hle := le_mCD R hRdist
        rw [hRdim, hC₀dim] at hle; exact hle
      exact le_trans h1 (mamole (ZMod 2) (by omega) ((d + 1) / 2))
    refine ⟨by omega, ?_⟩
    suffices hex : ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsDiagCoherent m d C ∧ finrank (ZMod 2) C = K by
      rcases hex with ⟨C, hC, hdim⟩
      exact ⟨le_antisymm (mDC_le (ZMod 2) m d)
        (hdim ▸ lema C hC), C, hC, hdim⟩
    by_cases hKk : K ≤ k
    · rcases ex_maxC (ZMod 2) m ((d + 1) / 2) with ⟨T, hT, hTdim⟩
      let C := T.map (doublingMap (ZMod 2) m)
      have hC : HasMinDist C d := by
        rintro _ ⟨u, hu, rfl⟩ hne
        have hu0 : u ≠ 0 := fun h0 => hne (by simp [h0])
        rw [wt_dbl]
        have := hT u hu hu0
        omega
      have hCdim : finrank (ZMod 2) C = k := by
        rw [fr_map (dbl_inj (ZMod 2) m), hTdim]
      have hkeq : k = K := le_antisymm (hCdim ▸ le_mCD C hC) hKk
      exact ⟨C, qcoh_le hC le_rfl hTdim, hCdim.trans hkeq⟩
    · have hKeq : K = k + 1 := by omega
      have hs : w₀ - m < m := by omega
      let pad : (Fin (2 * m - w₀) → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
        { toFun := fun v j => if h : j.1 < w₀ - m then 0 else v ⟨j.1 - (w₀ - m), by omega⟩
          map_add' := fun u v => by ext j; by_cases h : j.1 < w₀ - m <;> simp [h]
          map_smul' := fun a u => by ext j; by_cases h : j.1 < w₀ - m <;> simp [h] }
      have hpad_inj : Injective pad := by
        intro u v h
        ext t
        have := congrFun h ⟨(w₀ - m) + t.1, by omega⟩
        have hge : ¬((w₀ - m) + t.1 < w₀ - m) := by omega
        simpa [pad, hge] using this
      have hpad_wt : ∀ v : Fin (2 * m - w₀) → ZMod 2, hammingNorm (pad v) = hammingNorm v := by
        intro v
        simp only [hammingNorm, pad, LinearMap.coe_mk, AddHom.coe_mk]
        refine card_bij (fun (j : Fin m) hj => ⟨j.1 - (w₀ - m), by omega⟩) ?_ ?_ ?_
        · intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          split_ifs at hj with hlt
          · exact absurd rfl hj
          · exact hj
        · intro j₁ hj₁ j₂ hj₂ h
          simp only [mem_filter, mem_univ, true_and] at hj₁ hj₂
          have h1 : ¬j₁.1 < w₀ - m := fun hl => by simp [hl] at hj₁
          have h2 : ¬j₂.1 < w₀ - m := fun hl => by simp [hl] at hj₂
          have hv := congrArg Fin.val h
          exact Fin.ext (by dsimp at hv; omega)
        · intro t ht
          have hge : ¬((w₀ - m) + t.1 < w₀ - m) := by omega
          have htsub : w₀ - m + t.1 - (w₀ - m) = t.1 := Nat.add_sub_cancel_left _ _
          refine ⟨⟨(w₀ - m) + t.1, by omega⟩, ?_, Fin.ext htsub⟩
          simp only [mem_filter, mem_univ, true_and, hge, ↓reduceDIte] at ht ⊢
          convert ht using 2
          exact Fin.ext htsub
      let T : Submodule (ZMod 2) (Fin m → ZMod 2) := R.map pad
      have hTdim : finrank (ZMod 2) T = k := by
        rw [fr_map hpad_inj, hRdim, hC₀dim]; change K - 1 = k; omega
      let D := T.map (doublingMap (ZMod 2) m)
      let g : Fin (2 * m) → ZMod 2 := fun i =>
        if i.1 < m then (if i.1 < w₀ - m then 1 else 0) else 1
      have hgD : g ∉ D := by
        rintro ⟨u, _, hu⟩
        let j₀ : Fin m := ⟨w₀ - m, hs⟩
        have h1 : g ⟨j₀.1, by omega⟩ = u j₀ := by
          rw [← hu]; exact dbl_fst u j₀
        have h2 : g ⟨m + j₀.1, by omega⟩ = u j₀ := by
          rw [← hu]; exact dbl_snd u j₀
        have hge1 : ¬(j₀.1 < w₀ - m) := by simp [j₀]
        have hge2 : ¬(m + j₀.1 < m) := by omega
        have : (0 : ZMod 2) = 1 := by simpa [g, j₀.2, hge1, hge2] using h1.trans h2.symm
        exact zero_ne_one this
      let C := D ⊔ span (ZMod 2) {g}
      have hCdist : HasMinDist C d := by
        intro c hc hc0
        rw [Submodule.mem_sup] at hc
        rcases hc with ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, w, hw, rfl⟩
        rw [mem_span_singleton] at hw
        rcases hw with ⟨a, rfl⟩
        rcases z2_01 a with rfl | rfl
        · simp only [zero_smul, add_zero] at hc0 ⊢
          have hv0 : v ≠ 0 := fun h0 => hc0 (by simp [h0])
          rw [wt_dbl, hpad_wt]
          have := hRdist v hv hv0
          omega
        · simp only [one_smul]
          have hwt_eq : hammingNorm (doublingMap (ZMod 2) m (pad v) + g) = w₀ := by
            have hpair : ∀ j : Fin m,
                (if (doublingMap (ZMod 2) m (pad v) + g) ⟨j.1, by omega⟩ ≠ 0 then 1 else 0) +
                (if (doublingMap (ZMod 2) m (pad v) + g) ⟨m + j.1, by omega⟩ ≠ 0 then 1 else 0) =
                  if j.1 < w₀ - m then 2 else 1 := by
              intro j
              have hge : ¬(m + j.1 < m) := by omega
              by_cases hlt : j.1 < w₀ - m
              · have h1 : (doublingMap (ZMod 2) m (pad v) + g) ⟨j.1, by omega⟩ = 1 := by
                  simp [Pi.add_apply, dbl_fst, pad, g, j.2, hlt]
                have h2 : (doublingMap (ZMod 2) m (pad v) + g) ⟨m + j.1, by omega⟩ = 1 := by
                  simp [Pi.add_apply, dbl_snd, pad, g, hge, hlt]
                simp [h1, h2, hlt]
              · have h1 : (doublingMap (ZMod 2) m (pad v) + g) ⟨j.1, by omega⟩ = pad v j := by
                  simp [Pi.add_apply, dbl_fst, g, j.2, hlt]
                have h2 : (doublingMap (ZMod 2) m (pad v) + g) ⟨m + j.1, by omega⟩ =
                    pad v j + 1 := by
                  simp [Pi.add_apply, dbl_snd, g, hge]
                rw [h1, h2]
                simp only [hlt, ↓reduceIte]
                rcases z2_01 (pad v j) with hj | hj <;>
                  simp [hj, z2_11]
            have hsum : hammingNorm (doublingMap (ZMod 2) m (pad v) + g) =
                ∑ i : Fin (2 * m), if (doublingMap (ZMod 2) m (pad v) + g) i ≠ 0 then 1 else 0 := by
              simp [haeqsu]
            rw [hsum]
            let eqv : Fin (m + m) ≃ Fin (2 * m) := finCongr (Nat.two_mul m).symm
            rw [← sum_comp eqv, Fin.sum_univ_add, ← sum_add_distrib]
            have hsum_eq : ∑ j : Fin m,
                ((if (doublingMap (ZMod 2) m (pad v) + g) (eqv (Fin.castAdd m j))
                    ≠ 0 then 1 else 0) +
                 (if (doublingMap (ZMod 2) m (pad v) + g) (eqv (Fin.natAdd m j))
                    ≠ 0 then 1 else 0)) =
                ∑ j : Fin m, if j.1 < w₀ - m then 2 else 1 :=
              sum_congr rfl fun j _ => hpair j
            rw [hsum_eq]
            have hrew : ∀ j : Fin m, (if j.1 < w₀ - m then 2 else 1) =
                1 + (if j.1 < w₀ - m then 1 else 0) := fun j => by split_ifs <;> rfl
            rw [sum_congr rfl fun j _ => hrew j, sum_add_distrib]
            have hcnt : (univ.filter fun j : Fin m => j.1 < w₀ - m).card = w₀ - m := by
              refine (card_bij (fun (t : Fin (w₀ - m)) _ => (⟨t.1, by omega⟩ : Fin m))
                (fun t _ => by simp [t.2]) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                (fun j hj => ⟨⟨j.1, (mem_filter.1 hj).2⟩, mem_univ _, Fin.ext rfl⟩)
                ).symm.trans (Finset.card_fin _)
            simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
              ← Finset.sum_filter, hcnt]
            omega
          omega
      have hcoh : IsDiagCoherent m d C := qcoh_le hCdist le_sup_left hTdim
      have hdisj : D ⊓ span (ZMod 2) {g} = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
        rcases mem_inf.1 hx with ⟨hxD, hxs⟩
        rw [mem_span_singleton] at hxs
        rcases hxs with ⟨a, rfl⟩
        rcases z2_01 a with rfl | rfl
        · simp
        · simp only [one_smul] at hxD
          exact absurd hxD hgD
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq D (span (ZMod 2) {g})
      have hg0 : g ≠ 0 := fun h0 => hgD (h0 ▸ D.zero_mem)
      rw [hdisj, finrank_bot, add_zero, fr_map (dbl_inj (ZMod 2) m), hTdim,
        finrank_span_singleton hg0] at hsup
      exact ⟨C, hcoh, hsup.trans hKeq.symm⟩
private lemma pldico {m d : ℕ}
    (T V : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hT : HasMinDist T ((d + 1) / 2)) (hV : HasMinDist V d) :
    ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      HasMinDist C d ∧ T.map (doublingMap (ZMod 2) m) ≤ C ∧
        finrank (ZMod 2) C = finrank (ZMod 2) T + finrank (ZMod 2) V := by
  let pm : (T × V) →ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) :=
    { toFun := fun p i =>
        if h : i.1 < m then p.1.1 ⟨i.1, h⟩
        else p.1.1 ⟨i.1 - m, by omega⟩ + p.2.1 ⟨i.1 - m, by omega⟩
      map_add' := fun p q => by
        ext i; by_cases h : i.1 < m <;> simp [h]; ring
      map_smul' := fun a p => by
        ext i; by_cases h : i.1 < m <;> simp [h, mul_add] }
  have hinj : Injective pm := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    have hu : u₁ = u₂ := Subtype.ext <| funext fun j => by
      have := congrFun h ⟨j.1, by omega⟩
      simpa [pm, j.2] using this
    subst hu
    refine Prod.ext rfl (Subtype.ext <| funext fun j => ?_)
    have := congrFun h ⟨m + j.1, by omega⟩
    have hge : ¬(m + j.1 < m) := by omega
    simp only [pm, LinearMap.coe_mk, AddHom.coe_mk, hge, ↓reduceDIte,
      Nat.add_sub_cancel_left] at this
    exact add_left_cancel this
  refine ⟨LinearMap.range pm, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨u, v⟩, rfl⟩ hne
    by_cases hv0 : v.1 = 0
    · have hu0 : u.1 ≠ 0 := fun h0 => hne (by
        ext i; by_cases h : i.1 < m <;> simp [pm, h, h0, hv0])
      have heq : pm (u, v) = doublingMap (ZMod 2) m u.1 := by
        ext ⟨i, hi⟩
        by_cases h : i < m
        · simp only [pm, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte, doublingMap, foldDiagMap]
          exact congrArg u.1 (Fin.ext (Nat.mod_eq_of_lt h).symm)
        · have hmod : i % m = i - m := by
            conv_lhs => rw [show i = m + (i - m) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          simp only [pm, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte, hv0, Pi.zero_apply,
            add_zero, doublingMap, foldDiagMap]
          exact congrArg u.1 (Fin.ext hmod.symm)
      rw [heq, wt_dbl]
      have := hT u.1 u.2 hu0
      omega
    · have htri : hammingNorm v.1 ≤ hammingNorm (pm (u, v)) := by
        have hpoint : ∀ j : Fin m, (if v.1 j ≠ 0 then 1 else 0) ≤
              (if pm (u, v) ⟨j.1, by omega⟩ ≠ 0 then 1 else 0) +
              (if pm (u, v) ⟨m + j.1, by omega⟩ ≠ 0 then 1 else 0) := by
          intro j
          have hge : ¬(m + j.1 < m) := by omega
          simp only [pm, LinearMap.coe_mk, AddHom.coe_mk, j.2, hge, ↓reduceDIte,
            Nat.add_sub_cancel_left]
          rcases z2_01 (u.1 j) with hu | hu <;>
            rcases z2_01 (v.1 j) with hv | hv <;>
              simp [hu, hv, z2_11]
        have hv_sum : hammingNorm v.1 = ∑ j : Fin m, if v.1 j ≠ 0 then 1 else 0 := by
          simp [haeqsu]
        have hp_sum : hammingNorm (pm (u, v)) =
            ∑ j : Fin m, ((if pm (u, v) ⟨j.1, by omega⟩ ≠ 0 then 1 else 0) +
              (if pm (u, v) ⟨m + j.1, by omega⟩ ≠ 0 then 1 else 0)) := by
          simp only [hammingNorm, Finset.card_filter]
          let eqv : Fin (m + m) ≃ Fin (2 * m) := finCongr (Nat.two_mul m).symm
          rw [← sum_comp eqv, Fin.sum_univ_add, ← sum_add_distrib]
          rfl
        rw [hv_sum, hp_sum]
        exact sum_le_sum fun j _ => hpoint j
      exact le_trans (hV v.1 v.2 hv0) htri
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨(⟨u, hu⟩, ⟨0, V.zero_mem⟩), ?_⟩
    ext ⟨i, hi⟩
    by_cases h : i < m
    · simp only [pm, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte, doublingMap, foldDiagMap]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt h).symm
    · have hmod : i % m = i - m := by
        conv_lhs => rw [show i = m + (i - m) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp only [pm, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte, Pi.zero_apply, add_zero,
        doublingMap, foldDiagMap]
      congr 1; exact Fin.ext hmod.symm
  · rw [finrank_range_of_inj hinj, Module.finrank_prod]

/-- **Universal gap-at-most-`1` no-loss theorem (Problem 6.30 affirmative whenever
`kappa(2 * m, d) <= k_2(m, ceil(d/2)) + 1`)**: holds for all `m >= 1` and `1 <= d <= 2 * m`,
via `(0_m, 1_m)` extension for `d <= m` and residual-code extension for `m < d <= 2 * m`. -/
theorem diagCoherent_no_loss_of_gap_le_one {m d : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d)
    (hd2m : d ≤ 2 * m)
    (hgap : maxCodeDim (ZMod 2) (2 * m) d ≤ maxCodeDim (ZMod 2) m ((d + 1) / 2) + 1) :
    maxDiagCoherentDim (ZMod 2) m d = maxCodeDim (ZMod 2) (2 * m) d ∧
      ∃ C : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        IsDiagCoherent m d C ∧ Module.finrank (ZMod 2) C = maxCodeDim (ZMod 2) (2 * m) d := by
  by_cases hdm : d ≤ m
  · rcases ex_maxC (ZMod 2) m ((d + 1) / 2) with ⟨T, hT, hTdim⟩
    rcases ex_maxC (ZMod 2) m d with ⟨V, hV, hVdim⟩
    have hV1 : 1 ≤ finrank (ZMod 2) V := hVdim ▸ mapoof (ZMod 2) hd1 hdm
    rcases ex_sub V (show 1 ≤ finrank (ZMod 2) V from hV1) with
      ⟨V₁, hV₁le, hV₁dim⟩
    rcases pldico T V₁ hT (fun v hv => hV v (hV₁le hv)) with
      ⟨C₁, hC₁, hTC₁, hC₁dim⟩
    have hC₁coh : IsDiagCoherent m d C₁ := qcoh_le hC₁ hTC₁ hTdim
    have hle : finrank (ZMod 2) C₁ ≤ maxCodeDim (ZMod 2) (2 * m) d := le_mCD C₁ hC₁
    have heq : finrank (ZMod 2) C₁ = maxCodeDim (ZMod 2) (2 * m) d := by omega
    exact ⟨le_antisymm (mDC_le (ZMod 2) m d)
      (heq ▸ lema C₁ hC₁coh), C₁, hC₁coh, heq⟩
  · exact (diagCoherent_no_loss_high_distance hm (by omega) hd2m).2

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
  have _ := hm; have _ := hd1; have _ := hd2m
  refine ⟨?_, mDC_le (ZMod 2) m d, ?_⟩
  · rcases ex_maxC (ZMod 2) m ((d + 1) / 2) with ⟨T, hT, hTdim⟩
    rcases ex_maxC (ZMod 2) m d with ⟨V, hV, hVdim⟩
    rcases pldico T V hT hV with ⟨C, hC, hTC, hCdim⟩
    have hcoh : IsDiagCoherent m d C := qcoh_le hC hTC hTdim
    rw [← hTdim, ← hVdim, ← hCdim]
    exact lema C hcoh
  · intro ρ hρ hcov
    rcases exatma (ZMod 2) m d with ⟨C, hC, hCdim⟩
    rw [isiffi] at hC
    rcases hC with ⟨hCdist, hCdiag⟩
    let T := C.comap (doublingMap (ZMod 2) m)
    have hTdist : HasMinDist T ((d + 1) / 2) := sfprha (s := 2) (by omega) hCdist
    have hTdim : finrank (ZMod 2) T = maxCodeDim (ZMod 2) m ((d + 1) / 2) :=
      (cofofi (s := 2) (by omega) C).symm.trans hCdiag
    have hTρ : coveringRadius T ≤ ρ := hcov T hTdist hTdim
    have hcov_bdd : BddAbove
        {t : ℕ | ∃ x : Fin m → ZMod 2, ∀ u ∈ T, t ≤ hammingDist x u} :=
      ⟨m, fun t ⟨x, hx⟩ => le_trans (hx 0 T.zero_mem)
        (by simpa [hammingDist_zero_right, hammingNorm] using
          card_le_univ (univ.filter fun j : Fin m => x j ≠ 0))⟩
    let diffMap : C →ₗ[ZMod 2] (Fin m → ZMod 2) :=
      { toFun := fun c j => c.1 ⟨j.1, by omega⟩ + c.1 ⟨m + j.1, by omega⟩
        map_add' := fun a b => by ext j; simp; ring
        map_smul' := fun a c => by ext j; simp [mul_add] }
    let V := LinearMap.range diffMap
    have hker_dim : finrank (ZMod 2) (LinearMap.ker diffMap) =
        maxCodeDim (ZMod 2) m ((d + 1) / 2) := by
      have hmap : (LinearMap.ker diffMap).map C.subtype = C ⊓ diagonalSubspace (ZMod 2) m := by
        ext c
        simp only [Submodule.mem_map, mem_ker, coe_subtype, Subtype.exists,
          exists_and_right, exists_eq_right, mem_inf, diffMap, LinearMap.coe_mk,
          AddHom.coe_mk, mediif]
        refine ⟨fun ⟨hc, h0⟩ => ⟨hc, fun j => ?_⟩, fun ⟨hc, heq⟩ => ⟨hc, ?_⟩⟩
        · have := congrArg (· + c ⟨m + j.1, by omega⟩) (congrFun h0 j)
          simp only [Pi.zero_apply] at this
          rwa [add_assoc, z2_2, add_zero, zero_add] at this
        · ext j; simp [heq j, z2_2]
      rw [← hCdiag, ← hmap, fr_map Subtype.val_injective]
    have hVdist : HasMinDist V (d - 2 * ρ) := by
      rintro _ ⟨⟨c, hc⟩, rfl⟩ hv0
      let a : Fin m → ZMod 2 := fun j => c ⟨j.1, by omega⟩
      have hex_u : ∃ u ∈ T, hammingDist a u ≤ ρ := by
        by_contra hno
        have hall : ∀ u ∈ T, ρ + 1 ≤ hammingDist a u := fun u hu => by
          have := not_le.1 fun h => hno ⟨u, hu, h⟩
          omega
        have : ρ + 1 ≤ coveringRadius T := le_csSup hcov_bdd ⟨a, hall⟩
        omega
      rcases hex_u with ⟨u, hu, hau⟩
      let c' := c + doublingMap (ZMod 2) m u
      have hc' : c' ∈ C := C.add_mem hc hu
      have hc'0 : c' ≠ 0 := by
        intro h0
        apply hv0
        ext j
        have h1 := congrFun h0 ⟨j.1, by omega⟩
        have h2 := congrFun h0 ⟨m + j.1, by omega⟩
        simp only [c', Pi.add_apply, Pi.zero_apply, dbl_fst, dbl_snd] at h1 h2
        have h12 := congrArg₂ (· + ·) h1 h2
        have h' : (c ⟨j.1, by omega⟩ + c ⟨m + j.1, by omega⟩) + (u j + u j) = 0 := by
          rw [show (0 : ZMod 2) = 0 + 0 from rfl, ← h12]; ring
        rwa [z2_2, add_zero] at h'
      have hwc' : d ≤ hammingNorm c' := hCdist c' hc' hc'0
      have hsplit : hammingNorm c' =
          hammingDist a u + hammingNorm (fun j : Fin m => a j + u j + diffMap ⟨c, hc⟩ j) := by
        have h1 : ∀ j : Fin m, c' ⟨j.1, by omega⟩ = a j + u j := fun j => by
          simp [c', a, dbl_fst]
        have h2 : ∀ j : Fin m, c' ⟨m + j.1, by omega⟩ = a j + u j + diffMap ⟨c, hc⟩ j := by
          intro j
          simp only [c', a, diffMap, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, dbl_snd]
          have ha2 : c ⟨j.1, by omega⟩ + c ⟨j.1, by omega⟩ = 0 := z2_2 _
          calc c ⟨m + j.1, by omega⟩ + u j
              = (c ⟨j.1, by omega⟩ + c ⟨j.1, by omega⟩) + (c ⟨m + j.1, by omega⟩ + u j) := by
                rw [ha2, zero_add]
            _ = c ⟨j.1, by omega⟩ + u j + (c ⟨j.1, by omega⟩ + c ⟨m + j.1, by omega⟩) := by ring
        have hdist : hammingDist a u = hammingNorm (fun j => a j + u j) := by
          rw [hammingDist_eq_hammingNorm]
          congr 1; ext j; simp [add_comm]
        rw [hdist]
        simp only [hammingNorm, Finset.card_filter]
        let eqv : Fin (m + m) ≃ Fin (2 * m) := finCongr (Nat.two_mul m).symm
        rw [← sum_comp eqv, Fin.sum_univ_add]
        congr 1
        · refine sum_congr rfl fun j _ => ?_
          change (if c' ⟨j.1, by omega⟩ ≠ 0 then 1 else 0) = _
          rw [h1 j]
        · refine sum_congr rfl fun j _ => ?_
          change (if c' ⟨m + j.1, by omega⟩ ≠ 0 then 1 else 0) = _
          rw [h2 j]
      have htri : hammingNorm (fun j : Fin m => a j + u j + diffMap ⟨c, hc⟩ j) ≤
          hammingDist a u + hammingNorm (diffMap ⟨c, hc⟩) := by
        have hd1 : hammingNorm (fun j : Fin m => a j + u j + diffMap ⟨c, hc⟩ j) =
            hammingDist (fun j => a j + u j) (diffMap ⟨c, hc⟩) := by
          rw [hammingDist_eq_hammingNorm]
          congr 1; ext j; simp [add_comm]
        have hd2 : hammingDist a u = hammingDist (fun j => a j + u j) 0 := by
          rw [hammingDist_zero_right, hammingDist_eq_hammingNorm]
          congr 1; ext j; simp [add_comm]
        rw [hd1, hd2, ← congrFun hammingDist_zero_left (diffMap ⟨c, hc⟩)]
        exact hammingDist_triangle _ 0 _
      omega
    have hVle : finrank (ZMod 2) V ≤ maxCodeDim (ZMod 2) m (d - 2 * ρ) :=
      le_mCD V hVdist
    have hrn := finrank_range_add_finrank_ker diffMap
    change finrank (ZMod 2) V + finrank (ZMod 2) (LinearMap.ker diffMap) =
      finrank (ZMod 2) C at hrn
    omega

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
  have _ := hm
  refine ⟨?_, ?_⟩
  · intro d C hC
    rw [nasu, cz2]
    exact Nat.pow_le_pow_right (by omega) (sfdifi hs hC)
  · intro hs3 C hC
    have hdiv : (3 + s - 1) / s = 1 := by
      refine le_antisymm ?_ ?_
      · exact (Nat.div_le_iff_le_mul_add_pred hs).2 (by omega)
      · exact (Nat.le_div_iff_mul_le hs).2 (by omega)
    have hdim_diag : finrank (ZMod 2) ↥(foldDiagSubspace (ZMod 2) s m) = m := by
      unfold foldDiagSubspace
      rw [finrank_range_of_inj (foin (ZMod 2) hs m), finrank_fin_fun]
    unfold IsSFoldDiagCoherent
    rw [hdiv, madion, nasu, cz2]
    constructor
    · rintro ⟨_, hpow⟩
      have hfr : finrank (ZMod 2) ↥(C ⊓ foldDiagSubspace (ZMod 2) s m) = m :=
        Nat.pow_right_injective (by omega) hpow
      have heq : C ⊓ foldDiagSubspace (ZMod 2) s m = foldDiagSubspace (ZMod 2) s m :=
        eq_of_le_of_finrank_eq inf_le_right (hfr.trans hdim_diag.symm)
      exact inf_eq_right.1 heq
    · intro hle
      exact ⟨hC, by rw [inf_eq_right.2 hle, hdim_diag]⟩

private def P345 {V : Type*} [AddCommGroup V] [DecidableEq V]
    (U : Finset V) (a b c : ℕ) : Prop :=
  ∃ P : Finset (Finset V), P.biUnion id = U ∧
    (P : Set (Finset V)).PairwiseDisjoint id ∧
    (∀ s ∈ P, ∑ x ∈ s, x = 0) ∧
    (∀ s ∈ P, s.card = 3 ∨ s.card = 4 ∨ s.card = 5) ∧
    (P.filter fun s => s.card = 3).card = a ∧
    (P.filter fun s => s.card = 4).card = b ∧
    (P.filter fun s => s.card = 5).card = c
private lemma isem {V : Type*} [AddCommGroup V] [DecidableEq V] :
    P345 (∅ : Finset V) 0 0 0 :=
  ⟨∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
private lemma p345_3 {V : Type*} [AddCommGroup V] [DecidableEq V]
    {s : Finset V} (hc : s.card = 3) (hs : ∑ x ∈ s, x = 0) :
    P345 s 1 0 0 :=
  ⟨{s}, by simp, by simp, by simpa using hs, by simp [hc], by rw [filter_singleton, if_pos hc]; rfl,
    by rw [filter_singleton, if_neg (by omega)]; rfl,
    by rw [filter_singleton, if_neg (by omega)]; rfl⟩
private lemma p345_4 {V : Type*} [AddCommGroup V] [DecidableEq V]
    {s : Finset V} (hc : s.card = 4) (hs : ∑ x ∈ s, x = 0) :
    P345 s 0 1 0 :=
  ⟨{s}, by simp, by simp, by simpa using hs, by simp [hc],
    by rw [filter_singleton, if_neg (by omega)]; rfl, by rw [filter_singleton, if_pos hc]; rfl,
    by rw [filter_singleton, if_neg (by omega)]; rfl⟩
private lemma p345_5 {V : Type*} [AddCommGroup V] [DecidableEq V]
    {s : Finset V} (hc : s.card = 5) (hs : ∑ x ∈ s, x = 0) :
    P345 s 0 0 1 :=
  ⟨{s}, by simp, by simp, by simpa using hs, by simp [hc],
    by rw [filter_singleton, if_neg (by omega)]; rfl,
    by rw [filter_singleton, if_neg (by omega)]; rfl, by rw [filter_singleton, if_pos hc]; rfl⟩
private lemma bi_un {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s t : Finset α) (f : α → Finset β) :
    (s ∪ t).biUnion f = s.biUnion f ∪ t.biUnion f := by
  ext x; simp [or_and_right, exists_or]
private lemma p345_u {V : Type*} [AddCommGroup V] [DecidableEq V]
    {U₁ U₂ : Finset V} (hd : Disjoint U₁ U₂) {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h₁ : P345 U₁ a₁ b₁ c₁) (h₂ : P345 U₂ a₂ b₂ c₂) :
    P345 (U₁ ∪ U₂) (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  rcases h₁ with ⟨P₁, hu₁, hpd₁, hz₁, hsz₁, ha₁, hb₁, hc₁⟩
  rcases h₂ with ⟨P₂, hu₂, hpd₂, hz₂, hsz₂, ha₂, hb₂, hc₂⟩
  have hdisj_elem : ∀ s₁ ∈ P₁, ∀ s₂ ∈ P₂, Disjoint s₁ s₂ := by
    intro s₁ hs₁ s₂ hs₂
    have hsub₁ : s₁ ⊆ U₁ := hu₁ ▸ Finset.subset_biUnion_of_mem id hs₁
    have hsub₂ : s₂ ⊆ U₂ := hu₂ ▸ Finset.subset_biUnion_of_mem id hs₂
    exact Finset.disjoint_of_subset_left hsub₁ (Finset.disjoint_of_subset_right hsub₂ hd)
  have hPdisj : Disjoint P₁ P₂ := by
    refine disjoint_left.2 fun s hs₁ hs₂ => ?_
    have hne : s.Nonempty := Finset.card_pos.1 (by rcases hsz₁ s hs₁ with h | h | h <;> omega)
    rcases hne with ⟨x, hx⟩
    exact disjoint_left.1 (hdisj_elem s hs₁ s hs₂) hx hx
  refine ⟨P₁ ∪ P₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bi_un, hu₁, hu₂]
  · intro s₁ hs₁ s₂ hs₂ hne
    simp only [Finset.coe_union, Set.mem_union] at hs₁ hs₂
    rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2
    · exact hpd₁ h1 h2 hne
    · exact hdisj_elem s₁ h1 s₂ h2
    · exact (hdisj_elem s₂ h2 s₁ h1).symm
    · exact hpd₂ h1 h2 hne
  · intro s hs
    rcases mem_union.1 hs with h | h
    · exact hz₁ s h
    · exact hz₂ s h
  · intro s hs
    rcases mem_union.1 hs with h | h
    · exact hsz₁ s h
    · exact hsz₂ s h
  · rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hPdisj),
      ha₁, ha₂]
  · rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hPdisj),
      hb₁, hb₂]
  · rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hPdisj),
      hc₁, hc₂]
private lemma p345_e {V : Type*} [AddCommGroup V] [DecidableEq V]
    {U₁ U₂ : Finset V} {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : P345 U₁ a₁ b₁ c₁) (hU : U₁ = U₂) (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    P345 U₂ a₂ b₂ c₂ := by
  subst hU ha hb hc; exact h
private lemma dj_biR {α β : Type*} [DecidableEq α] {s : Finset α} {t : Finset β}
    {f : β → Finset α} (h : ∀ b ∈ t, Disjoint s (f b)) : Disjoint s (t.biUnion f) :=
  disjoint_left.2 fun _ hs ht =>
    let ⟨b, hb, hfb⟩ := mem_biUnion.1 ht; disjoint_left.1 (h b hb) hs hfb
private lemma dj_biL {α β : Type*} [DecidableEq α] {t : Finset β} {s : Finset α}
    {f : β → Finset α} (h : ∀ b ∈ t, Disjoint (f b) s) : Disjoint (t.biUnion f) s :=
  (dj_biR fun b hb => (h b hb).symm).symm
private lemma p345_bi {ι V : Type*} [AddCommGroup V] [DecidableEq V]
    (I : Finset ι) (U : ι → Finset V) (a b c : ι → ℕ)
    (hd : (I : Set ι).PairwiseDisjoint U)
    (h : ∀ i ∈ I, P345 (U i) (a i) (b i) (c i)) :
    P345 (I.biUnion U) (∑ i ∈ I, a i) (∑ i ∈ I, b i) (∑ i ∈ I, c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isem
  | insert i J hi ih =>
    have hdJ : (J : Set ι).PairwiseDisjoint U :=
      hd.subset (Finset.coe_subset.2 (Finset.subset_insert i J))
    have hdisj : Disjoint (U i) (J.biUnion U) :=
      dj_biR fun j hj =>
        hd (Finset.mem_insert_self i J) (Finset.mem_insert_of_mem hj)
          (fun hij => hi (hij ▸ hj))
    rw [Finset.biUnion_insert, sum_insert hi, sum_insert hi, sum_insert hi]
    exact p345_u hdisj (h i (Finset.mem_insert_self i J))
      (ih hdJ fun j hj => h j (Finset.mem_insert_of_mem hj))
private lemma p345_mh {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [DecidableEq V] [DecidableEq W] (f : V →+ W) (hf : Injective f)
    {U : Finset V} {a b c : ℕ} (h : P345 U a b c) :
    P345 (U.map ⟨f, hf⟩) a b c := by
  rcases h with ⟨P, hu, hpd, hz, hsz, ha, hb, hc⟩
  let emb : V ↪ W := ⟨f, hf⟩
  let fe : Finset V ↪ Finset W := ⟨fun s => s.map emb, Finset.map_injective emb⟩
  refine ⟨P.map fe, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext w; simp only [mem_biUnion, id_eq]
    refine ⟨fun ⟨_, h1, hw⟩ => ?_, fun hw => ?_⟩
    · rcases Finset.mem_map.1 h1 with ⟨s, hs, rfl⟩
      rcases Finset.mem_map.1 hw with ⟨v, hv, rfl⟩
      exact Finset.mem_map.2 ⟨v, hu ▸ mem_biUnion.2 ⟨s, hs, hv⟩, rfl⟩
    · rcases Finset.mem_map.1 hw with ⟨v, hv, rfl⟩
      rcases mem_biUnion.1 (hu ▸ hv) with ⟨s, hs, hvs⟩
      exact ⟨fe s, Finset.mem_map.2 ⟨s, hs, rfl⟩, Finset.mem_map.2 ⟨v, hvs, rfl⟩⟩
  · intro _ h1 _ h2 hne; rcases Finset.mem_map.1 h1 with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_map.1 h2 with ⟨s₂, hs₂, rfl⟩
    exact (Finset.disjoint_map emb).2 (hpd hs₁ hs₂ fun e => hne (congrArg fe e))
  · intro _ hw; rcases Finset.mem_map.1 hw with ⟨s, hs, rfl⟩
    simp only [fe, emb, Function.Embedding.coeFn_mk, Finset.sum_map]
    rw [← map_sum f, hz s hs, map_zero]
  · intro _ hw; rcases Finset.mem_map.1 hw with ⟨s, hs, rfl⟩; simpa [fe] using hsz s hs
  · rw [Finset.filter_map, card_map]; simpa [Function.comp_def, fe] using ha
  · rw [Finset.filter_map, card_map]; simpa [Function.comp_def, fe] using hb
  · rw [Finset.filter_map, card_map]; simpa [Function.comp_def, fe] using hc
private lemma p345_m {V W : Type*} [AddCommGroup V] [DecidableEq V]
    [AddCommGroup W] [DecidableEq W] (e : V ≃+ W) {U : Finset V} {a b c : ℕ}
    (h : P345 U a b c) : P345 (U.map e.toEquiv.toEmbedding) a b c :=
  p345_mh e.toAddMonoidHom e.injective h
private lemma isli {V : Type*} [AddCommGroup V] [DecidableEq V]
    (L : List (Finset V)) {U : Finset V} {a b c : ℕ}
    (hdisj : L.Pairwise Disjoint)
    (hunion : L.foldr (· ∪ ·) ∅ = U)
    (hzero : ∀ s ∈ L, ∑ x ∈ s, x = 0)
    (hsz : ∀ s ∈ L, s.card = 3 ∨ s.card = 4 ∨ s.card = 5)
    (ha : (L.filter fun s => s.card = 3).length = a)
    (hb : (L.filter fun s => s.card = 4).length = b)
    (hc : (L.filter fun s => s.card = 5).length = c) :
    P345 U a b c := by
  induction L generalizing U a b c with
  | nil =>
    simp only [List.foldr_nil, List.filter_nil, List.length_nil] at hunion ha hb hc
    subst hunion ha hb hc
    exact isem
  | cons s t ih =>
    rcases List.pairwise_cons.1 hdisj with ⟨hst, ht⟩
    have hd_fold : ∀ (l : List (Finset V)),
        (∀ x ∈ l, Disjoint s x) → Disjoint s (l.foldr (· ∪ ·) ∅) := by
      intro l; induction l with
      | nil => simp
      | cons x xs ihx =>
        exact fun h => Finset.disjoint_union_right.2
          ⟨h x List.mem_cons_self, ihx fun y hy => h y (List.mem_cons_of_mem x hy)⟩
    have hs0 := hzero s List.mem_cons_self
    have hss := hsz s List.mem_cons_self
    have iht := ih ht rfl (fun x hx => hzero x (List.mem_cons_of_mem s hx))
      (fun x hx => hsz x (List.mem_cons_of_mem s hx)) rfl rfl rfl
    rcases hss with h3 | h4 | h5
    · refine p345_e (p345_u (hd_fold t hst) (p345_3 h3 hs0) iht) hunion
        (by simp [h3] at ha; omega) (by simp [h3] at hb; omega) (by simp [h3] at hc; omega)
    · refine p345_e (p345_u (hd_fold t hst) (p345_4 h4 hs0) iht) hunion
        (by simp [h4] at ha; omega) (by simp [h4] at hb; omega) (by simp [h4] at hc; omega)
    · refine p345_e (p345_u (hd_fold t hst) (p345_5 h5 hs0) iht) hunion
        (by simp [h5] at ha; omega) (by simp [h5] at hb; omega) (by simp [h5] at hc; omega)

private def f22F {V : Type*} [DecidableEq V] (s : Finset V) :
    Finset ((ZMod 2 × ZMod 2) × V) :=
  (univ : Finset (ZMod 2 × ZMod 2)) ×ˢ s
private lemma przmad {V : Type*} [AddCommGroup V]
    (hV : ∀ v : V, v + v = 0) (x : (ZMod 2 × ZMod 2) × V) : x + x = 0 :=
  Prod.ext (Prod.ext (z2_2 x.1.1) (z2_2 x.1.2)) (hV x.2)
private lemma f2gaco {V : Type*} [AddCommGroup V] [DecidableEq V]
    (hV : ∀ v : V, v + v = 0) (s : Finset V) :
    P345 (f22F s) 0 s.card 0 := by
  have h1 : ∀ v ∈ s, P345
      ({((0, 0), v), ((1, 0), v), ((0, 1), v), ((1, 1), v)} : Finset ((ZMod 2 × ZMod 2) × V))
      0 1 0 := by
    intro v _
    refine p345_4 ?_ ?_
    · rw [card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_singleton] <;> simp
    · rw [sum_insert, sum_insert, sum_insert, sum_singleton]
      · refine Prod.ext (Prod.ext ?_ ?_) ?_
        · simp [z2_2]
        · simp [z2_2]
        · change v + (v + (v + v)) = 0; rw [hV, add_zero, hV]
      all_goals simp
  have hbi := p345_bi s
    (fun v => ({((0, 0), v), ((1, 0), v), ((0, 1), v), ((1, 1), v)} :
      Finset ((ZMod 2 × ZMod 2) × V)))
    (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun v₁ _ v₂ _ hne => disjoint_left.2 fun x hx₁ hx₂ => hne (by
      have e1 : x.2 = v₁ := by
        simp only [mem_insert, mem_singleton] at hx₁
        rcases hx₁ with rfl | rfl | rfl | rfl <;> rfl
      have e2 : x.2 = v₂ := by
        simp only [mem_insert, mem_singleton] at hx₂
        rcases hx₂ with rfl | rfl | rfl | rfl <;> rfl
      exact e1.symm.trans e2)) h1
  refine p345_e hbi ?_ (by simp) (by simp) (by simp)
  ext ⟨⟨b₁, b₂⟩, v⟩
  simp only [mem_biUnion, mem_insert, mem_singleton, f22F, mem_product, mem_univ, true_and]
  rcases z2_01 b₁ with rfl | rfl <;>
    rcases z2_01 b₂ with rfl | rfl <;> simp
private lemma camk {α : Type*} [DecidableEq α] {x₁ x₂ x₃ : α}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ({x₁, x₂, x₃} : Finset α).card = 3 ∧
      ∀ [AddCommMonoid α], ∑ x ∈ ({x₁, x₂, x₃} : Finset α), x = x₁ + x₂ + x₃ := by
  have hm1 : x₁ ∉ ({x₂, x₃} : Finset α) := by simp [h12, h13]
  have hm2 : x₂ ∉ ({x₃} : Finset α) := by simp [h23]
  refine ⟨by rw [card_insert_of_notMem hm1, card_insert_of_notMem hm2,
    card_singleton], fun [_] => by
      rw [sum_insert hm1, sum_insert hm2, sum_singleton, add_assoc]⟩
private lemma camk1 {α : Type*} [DecidableEq α] {x₁ x₂ x₃ x₄ : α}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) :
    ({x₁, x₂, x₃, x₄} : Finset α).card = 4 ∧
      ∀ [AddCommMonoid α], ∑ x ∈ ({x₁, x₂, x₃, x₄} : Finset α), x = x₁ + x₂ + x₃ + x₄ := by
  have hm1 : x₁ ∉ ({x₂, x₃, x₄} : Finset α) := by simp [h12, h13, h14]
  have hm2 : x₂ ∉ ({x₃, x₄} : Finset α) := by simp [h23, h24]
  have hm3 : x₃ ∉ ({x₄} : Finset α) := by simp [h34]
  refine ⟨by rw [card_insert_of_notMem hm1, card_insert_of_notMem hm2,
    card_insert_of_notMem hm3, card_singleton], fun [_] => by
      rw [sum_insert hm1, sum_insert hm2, sum_insert hm3, sum_singleton]; simp [add_assoc]⟩
private lemma camk2 {α : Type*} [DecidableEq α] {x₁ x₂ x₃ x₄ x₅ : α}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h15 : x₁ ≠ x₅)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h25 : x₂ ≠ x₅)
    (h34 : x₃ ≠ x₄) (h35 : x₃ ≠ x₅) (h45 : x₄ ≠ x₅) :
    ({x₁, x₂, x₃, x₄, x₅} : Finset α).card = 5 ∧
      ∀ [AddCommMonoid α], ∑ x ∈ ({x₁, x₂, x₃, x₄, x₅} : Finset α), x = x₁ + x₂ + x₃ + x₄ + x₅ := by
  have hm1 : x₁ ∉ ({x₂, x₃, x₄, x₅} : Finset α) := by simp [h12, h13, h14, h15]
  have hm2 : x₂ ∉ ({x₃, x₄, x₅} : Finset α) := by simp [h23, h24, h25]
  have hm3 : x₃ ∉ ({x₄, x₅} : Finset α) := by simp [h34, h35]
  have hm4 : x₄ ∉ ({x₅} : Finset α) := by simp [h45]
  refine ⟨by rw [card_insert_of_notMem hm1, card_insert_of_notMem hm2,
    card_insert_of_notMem hm3, card_insert_of_notMem hm4, card_singleton], fun [_] => by
      rw [sum_insert hm1, sum_insert hm2, sum_insert hm3,
        sum_insert hm4, sum_singleton]; simp [add_assoc]⟩

private lemma f2gaS0 {V : Type*} [AddCommGroup V] [DecidableEq V] :
    P345
      ({((1, 0), (0 : V)), ((0, 1), 0), ((1, 1), 0)} : Finset ((ZMod 2 × ZMod 2) × V))
      1 0 0 := by
  have hc := camk (x₁ := (((1 : ZMod 2), (0 : ZMod 2)), (0 : V))) (x₂ := ((0, 1), 0)) (x₃ :=
    ((1, 1), 0))
    (by simp) (by simp) (by simp)
  refine p345_3 hc.1 ?_
  rw [hc.2]
  exact Prod.ext (Prod.ext (by simp [z2_11]) (by simp [z2_11]))
    (by simp)
private lemma lithof {V : Type*} [AddCommGroup V] [DecidableEq V]
    {s : Finset V} (hc : s.card = 3) (hz : ∑ x ∈ s, x = 0) :
    ∃ p₀ p₁ p₂ : V, p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
      s = {p₀, p₁, p₂} ∧ p₀ + p₁ + p₂ = 0 := by
  rcases Finset.card_eq_three.1 hc with ⟨p₀, p₁, p₂, h01, h02, h12, rfl⟩
  have hs := (camk h01 h02 h12).2.symm.trans hz
  exact ⟨p₀, p₁, p₂, h01, h02, h12, rfl, hs⟩
private lemma lifiof {V : Type*} [AddCommGroup V] [DecidableEq V]
    {s : Finset V} (hc : s.card = 5) (hz : ∑ x ∈ s, x = 0) :
    ∃ r₀ r₁ r₂ r₃ r₄ : V, r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₀ ≠ r₃ ∧ r₀ ≠ r₄ ∧
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
      s = {r₀, r₁, r₂, r₃, r₄} ∧ r₀ + r₁ + r₂ + r₃ + r₄ = 0 := by
  obtain ⟨r₀, t₁, h0, rfl, hc₁⟩ : ∃ a t, a ∉ t ∧ insert a t = s ∧ t.card = 4 := by
    rcases Finset.card_pos.1 (by omega : 0 < s.card) with ⟨a, ha⟩
    exact ⟨a, s.erase a, Finset.notMem_erase a s, Finset.insert_erase ha, by
      rw [card_erase_of_mem ha]; omega⟩
  obtain ⟨r₁, t₂, h1, rfl, hc₂⟩ : ∃ a t, a ∉ t ∧ insert a t = t₁ ∧ t.card = 3 := by
    rcases Finset.card_pos.1 (by omega : 0 < t₁.card) with ⟨a, ha⟩
    exact ⟨a, t₁.erase a, Finset.notMem_erase a t₁, Finset.insert_erase ha, by
      rw [card_erase_of_mem ha]; omega⟩
  rcases Finset.card_eq_three.1 hc₂ with ⟨r₂, r₃, r₄, h23, h24, h34, rfl⟩
  simp only [mem_insert, mem_singleton, not_or] at h0 h1
  rcases h0 with ⟨h01, h02, h03, h04⟩
  rcases h1 with ⟨h12, h13, h14⟩
  have hsum := (camk2 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34).2
  exact ⟨r₀, r₁, r₂, r₃, r₄, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, rfl,
    hsum.symm.trans hz⟩
private lemma tag_ext {V : Type*} [AddCommGroup V]
    {t₁ t₂ : ZMod 2} {v : V} (h1 : t₁ = 0) (h2 : t₂ = 0) (hv : v = 0) :
    ((t₁, t₂), v) = (0 : (ZMod 2 × ZMod 2) × V) :=
  Prod.ext (Prod.ext h1 h2) hv
private def f22Tag : Fin 4 → ZMod 2 × ZMod 2
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (1, 1)
private lemma f2in : Injective f22Tag := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp [f22Tag] at h ⊢
private lemma f2su (t : ZMod 2 × ZMod 2) : ∃ i : Fin 4, f22Tag i = t := by
  rcases t with ⟨b₁, b₂⟩
  rcases z2_01 b₁ with rfl | rfl <;>
    rcases z2_01 b₂ with rfl | rfl
  exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]
private def covB {N : ℕ} (l : List (Fin N)) (k : ℕ) : Bool :=
  l.foldr (fun i a => a ||| (1 <<< i.1)) 0 == (1 <<< k) - 1
private def szB {N : ℕ} (LL : List (List (Fin N))) : Bool :=
  LL.all fun L => L.length == 3 || L.length == 4 || L.length == 5
private lemma p345_ls {V : Type*} [AddCommGroup V] [DecidableEq V] {N : ℕ}
    (f : Fin N → V) (hf : Injective f) (LL : List (List (Fin N)))
    (hlen : LL.flatten.length = N) (hcov0 : covB LL.flatten N = true)
    (hsz0 : szB LL = true)
    (hsum : ∀ L ∈ LL, (L.map f).sum = 0) {U : Finset V}
    (hU : univ.map ⟨f, hf⟩ = U) {a b c : ℕ}
    (ha : (LL.filter (·.length = 3)).length = a)
    (hb : (LL.filter (·.length = 4)).length = b)
    (hc : (LL.filter (·.length = 5)).length = c) :
    P345 U a b c := by
  have hcov : ∀ i : Fin N, i ∈ LL.flatten := fun ⟨m, hm⟩ => by
    have haux : ∀ l : List (Fin N),
        Nat.testBit (l.foldr (fun j a => a ||| (1 <<< j.1)) 0) m = true → ⟨m, hm⟩ ∈ l := by
      intro l; induction l with
      | nil => simp
      | cons j l ih =>
        rw [List.foldr_cons, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
          Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => List.mem_cons_of_mem j (ih h1))
          (fun h2 => (show j = ⟨m, hm⟩ from Fin.ext (by simpa using h2)) ▸ List.mem_cons_self ..)
    refine haux LL.flatten ?_
    rw [beq_iff_eq.1 hcov0, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; simpa using hm
  have hsz : ∀ L ∈ LL, L.length = 3 ∨ L.length = 4 ∨ L.length = 5 := fun L hL => by
    simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using List.all_eq_true.1 hsz0 L hL
  have hnd : LL.flatten.Nodup := by
    have hnd_of_card : ∀ (l : List (Fin N)), l.length ≤ l.toFinset.card → l.Nodup := by
      intro l; induction l with
      | nil => simp
      | cons a l ih =>
        intro hl; rw [List.toFinset_cons, List.length_cons] at hl
        by_cases ha : a ∈ l
        · rw [Finset.insert_eq_of_mem (List.mem_toFinset.2 ha)] at hl
          exact absurd (hl.trans l.toFinset_card_le) (by omega)
        · rw [card_insert_of_notMem (by simpa using ha)] at hl
          exact List.nodup_cons.2 ⟨ha, ih (by omega)⟩
    refine hnd_of_card LL.flatten ?_
    have hs : (univ : Finset (Fin N)) ⊆ LL.flatten.toFinset :=
      fun i _ => List.mem_toFinset.2 (hcov i)
    have := card_le_card hs; rw [Finset.card_fin] at this; omega
  have hndL : ∀ L ∈ LL, L.Nodup := fun L hL => by
    rcases List.append_of_mem hL with ⟨p, q, rfl⟩
    simp only [List.flatten_append, List.flatten_cons, List.nodup_append] at hnd; exact hnd.2.1.1
  let emb : Fin N ↪ V := ⟨f, hf⟩
  have hcard : ∀ L ∈ LL, (L.toFinset.map emb).card = L.length := fun L hL => by
    rw [card_map, List.toFinset_card_of_nodup (hndL L hL)]
  refine isli (LL.map fun L => L.toFinset.map emb) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · clear hU hlen hcov0 hsz0 hcov hsz hsum ha hb hc hndL hcard
    induction LL with
    | nil => simp
    | cons L M ih =>
      rw [List.flatten_cons, List.nodup_append] at hnd
      refine List.pairwise_cons.2 ⟨fun S hS => ?_, ih hnd.2.1⟩
      rcases List.mem_map.1 hS with ⟨L', hL', rfl⟩
      exact (Finset.disjoint_map emb).2 (disjoint_left.2 fun i hi₁ hi₂ =>
        hnd.2.2 i (List.mem_toFinset.1 hi₁) i
          (List.mem_flatten.2 ⟨L', hL', List.mem_toFinset.1 hi₂⟩) rfl)
  · rw [← hU]; ext v
    have hfm : ∀ M : List (List (Fin N)),
        v ∈ (M.map fun L => L.toFinset.map emb).foldr (· ∪ ·) ∅ ↔ ∃ i ∈ M.flatten, f i = v := by
      intro M; induction M with
      | nil => simp
      | cons L M ih =>
        simp only [List.map_cons, List.foldr_cons, mem_union, ih, Finset.mem_map,
          List.mem_toFinset, emb, Function.Embedding.coeFn_mk, List.flatten_cons, List.mem_append]
        exact ⟨fun h => h.elim (fun ⟨i, hi, e⟩ => ⟨i, Or.inl hi, e⟩)
            fun ⟨i, hi, e⟩ => ⟨i, Or.inr hi, e⟩,
          fun ⟨i, hi, e⟩ => hi.elim (fun h => Or.inl ⟨i, h, e⟩) fun h => Or.inr ⟨i, h, e⟩⟩
    rw [hfm]; simp only [Finset.mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hcov i, hi⟩⟩
  · intro S hS; rcases List.mem_map.1 hS with ⟨L, hL, rfl⟩
    rw [Finset.sum_map, List.sum_toFinset _ (hndL L hL)]; exact hsum L hL
  · intro S hS; rcases List.mem_map.1 hS with ⟨L, hL, rfl⟩; rw [hcard L hL]; exact hsz L hL
  · rw [List.filter_map, List.length_map, ← ha]; congr 1
    exact List.filter_congr fun L hL => by simp [hcard L hL]
  · rw [List.filter_map, List.length_map, ← hb]; congr 1
    exact List.filter_congr fun L hL => by simp [hcard L hL]
  · rw [List.filter_map, List.length_map, ← hc]; congr 1
    exact List.filter_congr fun L hL => by simp [hcard L hL]
private lemma f2maeq {V : Type*} [DecidableEq V] {k : ℕ}
    (p : Fin k → V) (hp : Injective p) :
    let f : Fin (4 * k) → (ZMod 2 × ZMod 2) × V :=
      fun i => (f22Tag ⟨i.1 % 4, Nat.mod_lt _ (by omega)⟩, p ⟨i.1 / 4, by omega⟩)
    ∃ hf : Injective f, univ.map ⟨f, hf⟩ = f22F (univ.image p) := by
  intro f
  have hf : Injective f := fun i j h => by
    have hm := Fin.mk.inj (f2in (Prod.mk.inj h).1)
    have hd := Fin.mk.inj (hp (Prod.mk.inj h).2)
    exact Fin.ext (by omega)
  refine ⟨hf, ?_⟩; ext ⟨t, v⟩
  simp only [Finset.mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, f22F,
    mem_product, Finset.mem_image, f]
  refine ⟨fun ⟨i, hi⟩ => ⟨_, (Prod.mk.inj hi).2⟩, fun ⟨j, hj⟩ => ?_⟩
  rcases f2su t with ⟨c, hc⟩
  refine ⟨⟨4 * j.1 + c.1, by omega⟩, Prod.ext ?_ ?_⟩
  · rw [← hc]; exact congrArg f22Tag (Fin.ext (by dsimp only; have := c.2; omega))
  · rw [← hj]; exact congrArg p (Fin.ext (by dsimp only; have := c.2; omega))
private lemma f2gaS3 {V : Type*} [AddCommGroup V] [DecidableEq V]
    (hV : ∀ v : V, v + v = 0) {P : Finset V} (hP : P.card = 3) (h0P : (0 : V) ∉ P)
    (hzP : ∑ x ∈ P, x = 0) :
    P345
      (({((1, 0), (0 : V)), ((0, 1), 0), ((1, 1), 0)} : Finset _) ∪ f22F P) 0 0 3 := by
  rcases lithof hP hzP with ⟨p₀, p₁, p₂, h01, h02, h12, rfl, hpz⟩
  simp only [mem_insert, mem_singleton, not_or] at h0P
  let q : Fin 4 → V := ![0, p₀, p₁, p₂]
  have hq : Injective q := fun a b h => by
    rcases h0P with ⟨h0, h1, h2⟩
    fin_cases a <;> fin_cases b <;> dsimp [q] at h <;>
      first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  let f : Fin 15 → (ZMod 2 × ZMod 2) × V := fun i =>
    (f22Tag ⟨(i.1 + 1) % 4, by omega⟩, q ⟨(i.1 + 1) / 4, by omega⟩)
  have hf : Injective f := fun a b h => by
    have := Fin.mk.inj (f2in (Prod.mk.inj h).1)
    have := Fin.mk.inj (hq (Prod.mk.inj h).2); exact Fin.ext (by omega)
  refine p345_ls f hf
    [[0, 1, 3, 10, 11], [2, 4, 6, 7, 8], [5, 9, 12, 13, 14]]
    rfl rfl rfl ?_ ?_
      rfl rfl rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl)
    · exact tag_ext (by simp [f, f22Tag, z2_11])
        (by simp [f, f22Tag, z2_11]) (by simpa [f, q, add_assoc] using hpz)
    · refine tag_ext (by simp [f, f22Tag, z2_11])
        (by simp [f, f22Tag, z2_11]) ?_
      change 0 + (p₀ + (p₀ + (p₁ + (p₁ + 0)))) = 0
      rw [zero_add, add_zero, hV, add_zero, hV]
    · refine tag_ext (by simp [f, f22Tag, z2_11])
        (by simp [f, f22Tag, z2_11]) ?_
      change p₀ + (p₁ + (p₂ + (p₂ + (p₂ + 0)))) = 0
      rw [add_zero, hV, add_zero, ← add_assoc]; exact hpz
  · ext ⟨t, v⟩; rcases f2su t with ⟨c, rfl⟩
    simp only [Finset.mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk,
      mem_union, mem_insert, mem_singleton, f22F, mem_product, f]
    constructor
    · rintro ⟨i, hi⟩
      have hc := f2in (Prod.mk.inj hi).1; subst hc
      have hv := (Prod.mk.inj hi).2; subst hv
      rcases (by omega : (i.1 + 1) / 4 = 0 ∨ (i.1 + 1) / 4 = 1 ∨
        (i.1 + 1) / 4 = 2 ∨ (i.1 + 1) / 4 = 3) with hd | hd | hd | hd
      · left; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [f22Tag, q]
      · exact Or.inr (by simp [q, hd])
      · exact Or.inr (by simp [q, hd])
      · exact Or.inr (by simp [q, hd])
    · rintro ((h | h | h) | rfl | rfl | rfl)
      · rcases Prod.mk.inj h with ⟨h1, rfl⟩; exact ⟨0, Prod.ext h1.symm rfl⟩
      · rcases Prod.mk.inj h with ⟨h1, rfl⟩; exact ⟨1, Prod.ext h1.symm rfl⟩
      · rcases Prod.mk.inj h with ⟨h1, rfl⟩; exact ⟨2, Prod.ext h1.symm rfl⟩
      · have hi : (⟨(3 + c.1 + 1) / 4, by omega⟩ : Fin 4) = 1 :=
          Fin.ext (show (3 + c.1 + 1) / 4 = 1 by omega)
        exact ⟨⟨3 + c.1, by omega⟩, Prod.ext (congrArg f22Tag (Fin.ext (by dsimp only; omega)))
          (congrArg q hi)⟩
      · have hi : (⟨(7 + c.1 + 1) / 4, by omega⟩ : Fin 4) = 2 :=
          Fin.ext (show (7 + c.1 + 1) / 4 = 2 by omega)
        exact ⟨⟨7 + c.1, by omega⟩, Prod.ext (congrArg f22Tag (Fin.ext (by dsimp only; omega)))
          (congrArg q hi)⟩
      · have hi : (⟨(11 + c.1 + 1) / 4, by omega⟩ : Fin 4) = 3 :=
          Fin.ext (show (11 + c.1 + 1) / 4 = 3 by omega)
        exact ⟨⟨11 + c.1, by omega⟩, Prod.ext (congrArg f22Tag (Fin.ext (by dsimp only; omega)))
          (congrArg q hi)⟩
private lemma f2gaG3 {V : Type*} [AddCommGroup V] [DecidableEq V]
    {P : Finset V} (hP : P.card = 3) (hzP : ∑ x ∈ P, x = 0) :
    P345 (f22F P) 4 0 0 := by
  rcases lithof hP hzP with ⟨p₀, p₁, p₂, h01, h02, h12, rfl, hpz⟩
  let p : Fin 3 → V := ![p₀, p₁, p₂]
  have hp : Injective p := fun a b h => by
    fin_cases a <;> fin_cases b <;> dsimp [p] at h <;>
      first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  rcases f2maeq p hp with ⟨hf, hmap⟩
  have himg : univ.image p = {p₀, p₁, p₂} := by
    ext x; simp [p, Fin.exists_fin_succ, eq_comm]
  refine p345_ls _ hf [[0, 4, 8], [1, 6, 11], [2, 7, 9], [3, 5, 10]]
    rfl rfl rfl ?_
      (himg ▸ hmap) rfl rfl rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl) <;>
    exact tag_ext (by simp [f22Tag, z2_11]) (by simp [f22Tag, z2_11])
      (by simpa [p, add_assoc] using hpz)
private lemma f2gaG31 {V : Type*} [AddCommGroup V] [DecidableEq V]
    (hV : ∀ v : V, v + v = 0) {P : Finset V} (hP : P.card = 3) (hzP : ∑ x ∈ P, x = 0) :
    P345 (f22F P) 1 1 1 := by
  rcases lithof hP hzP with ⟨p₀, p₁, p₂, h01, h02, h12, rfl, hpz⟩
  let p : Fin 3 → V := ![p₀, p₁, p₂]
  have hp : Injective p := fun a b h => by
    fin_cases a <;> fin_cases b <;> dsimp [p] at h <;>
      first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  rcases f2maeq p hp with ⟨hf, hmap⟩
  have himg : univ.image p = {p₀, p₁, p₂} := by
    ext x; simp [p, Fin.exists_fin_succ, eq_comm]
  refine p345_ls _ hf [[0, 5, 9], [2, 3, 6, 7], [1, 4, 8, 10, 11]]
    rfl rfl rfl ?_
      (himg ▸ hmap) rfl rfl rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl) <;>
    refine tag_ext (by simp [f22Tag, z2_11]) (by simp [f22Tag, z2_11]) ?_
  · simpa [p, add_assoc] using hpz
  · change p₀ + (p₀ + (p₁ + (p₁ + 0))) = 0; rw [add_zero, hV, add_zero, hV]
  · change p₀ + (p₁ + (p₂ + (p₂ + (p₂ + 0)))) = 0
    rw [add_zero, hV, add_zero, ← add_assoc]; exact hpz
private lemma f2gaG32 {V : Type*} [AddCommGroup V] [DecidableEq V]
    (hV : ∀ v : V, v + v = 0) {Pa Pb : Finset V} (hd : Disjoint Pa Pb)
    (hPa : Pa.card = 3) (hPb : Pb.card = 3) (hza : ∑ x ∈ Pa, x = 0) (hzb : ∑ x ∈ Pb, x = 0) :
    P345 (f22F (Pa ∪ Pb)) 3 0 3 := by
  rcases lithof hPa hza with ⟨a₀, a₁, a₂, ha01, ha02, ha12, rfl, hza'⟩
  rcases lithof hPb hzb with ⟨b₀, b₁, b₂, hb01, hb02, hb12, rfl, hzb'⟩
  have hne : ∀ x ∈ ({a₀, a₁, a₂} : Finset V), ∀ y ∈ ({b₀, b₁, b₂} : Finset V), x ≠ y :=
    fun x hx y hy h => disjoint_left.1 hd hx (h ▸ hy)
  let p : Fin 6 → V := ![a₀, a₁, a₂, b₀, b₁, b₂]
  have hp : Injective p := fun i j h => by
    have hA : ∀ {k : Fin 6}, k.1 < 3 → p k ∈ ({a₀, a₁, a₂} : Finset V) := fun {k} hk => by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp [p]
    have hB : ∀ {k : Fin 6}, ¬k.1 < 3 → p k ∈ ({b₀, b₁, b₂} : Finset V) := fun {k} hk => by
      rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl <;> simp [p]
    by_cases bi : i.1 < 3 <;> by_cases bj : j.1 < 3
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        dsimp [p] at h <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
    · exact (hne _ (hA bi) _ (hB bj) h).elim
    · exact (hne _ (hA bj) _ (hB bi) h.symm).elim
    · rcases (by omega : i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl <;>
        rcases (by omega : j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl <;>
        dsimp [p] at h <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  rcases f2maeq p hp with ⟨hf, hmap⟩
  have himg : univ.image p = {a₀, a₁, a₂} ∪ {b₀, b₁, b₂} := by
    ext x; simp only [p, Finset.mem_image, mem_univ, true_and, mem_union,
      mem_insert, mem_singleton, Fin.exists_fin_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, eq_comm, or_assoc]
  refine p345_ls _ hf
    [[0, 5, 9], [1, 6, 11], [12, 17, 21], [2, 3, 13, 16, 20],
     [4, 7, 14, 18, 23], [8, 10, 15, 19, 22]]
    rfl rfl rfl ?_
      (himg ▸ hmap) rfl rfl rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    refine tag_ext (by simp [f22Tag, z2_11]) (by simp [f22Tag, z2_11]) ?_
  · simpa [p, add_assoc] using hza'
  · simpa [p, add_assoc] using hza'
  · simpa [p, add_assoc] using hzb'
  · change a₀ + (a₀ + (b₀ + (b₁ + (b₂ + 0)))) = 0
    rw [← add_assoc, hV, zero_add]; simpa [add_assoc] using hzb'
  · change a₁ + (a₁ + (b₀ + (b₁ + (b₂ + 0)))) = 0
    rw [← add_assoc, hV, zero_add]; simpa [add_assoc] using hzb'
  · change a₂ + (a₂ + (b₀ + (b₁ + (b₂ + 0)))) = 0
    rw [← add_assoc, hV, zero_add]; simpa [add_assoc] using hzb'
private lemma f2gaG33 {V : Type*} [AddCommGroup V] [DecidableEq V]
    (hV : ∀ v : V, v + v = 0) {Pa Pb : Finset V} (hd : Disjoint Pa Pb)
    (hPa : Pa.card = 3) (hPb : Pb.card = 3) (hza : ∑ x ∈ Pa, x = 0) (hzb : ∑ x ∈ Pb, x = 0) :
    P345 (f22F (Pa ∪ Pb)) 0 1 4 := by
  rcases lithof hPa hza with ⟨a₀, a₁, a₂, ha01, ha02, ha12, rfl, _⟩
  rcases lithof hPb hzb with ⟨b₀, b₁, b₂, hb01, hb02, hb12, rfl, hzb'⟩
  have hne : ∀ x ∈ ({a₀, a₁, a₂} : Finset V), ∀ y ∈ ({b₀, b₁, b₂} : Finset V), x ≠ y :=
    fun x hx y hy h => disjoint_left.1 hd hx (h ▸ hy)
  let p : Fin 6 → V := ![a₀, a₁, a₂, b₀, b₁, b₂]
  have hp : Injective p := fun i j h => by
    have hA : ∀ {k : Fin 6}, k.1 < 3 → p k ∈ ({a₀, a₁, a₂} : Finset V) := fun {k} hk => by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> simp [p]
    have hB : ∀ {k : Fin 6}, ¬k.1 < 3 → p k ∈ ({b₀, b₁, b₂} : Finset V) := fun {k} hk => by
      rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl <;> simp [p]
    by_cases bi : i.1 < 3 <;> by_cases bj : j.1 < 3
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        dsimp [p] at h <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
    · exact (hne _ (hA bi) _ (hB bj) h).elim
    · exact (hne _ (hA bj) _ (hB bi) h.symm).elim
    · rcases (by omega : i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl <;>
        rcases (by omega : j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl <;>
        dsimp [p] at h <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  rcases f2maeq p hp with ⟨hf, hmap⟩
  have himg : univ.image p = {a₀, a₁, a₂} ∪ {b₀, b₁, b₂} := by
    ext x; simp only [p, Finset.mem_image, mem_univ, true_and, mem_union,
      mem_insert, mem_singleton, Fin.exists_fin_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, eq_comm, or_assoc]
  refine p345_ls _ hf
    [[0, 1, 2, 3], [4, 5, 12, 18, 23], [6, 7, 13, 16, 20], [8, 10, 14, 17, 21], [9, 11, 15, 19, 22]]
    rfl rfl rfl ?_
      (himg ▸ hmap) rfl rfl rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl | rfl) <;>
    refine tag_ext (by simp [f22Tag, z2_11]) (by simp [f22Tag, z2_11]) ?_
  · change a₀ + (a₀ + (a₀ + (a₀ + 0))) = 0; rw [add_zero, hV, add_zero, hV]
  · change a₁ + (a₁ + (b₀ + (b₁ + (b₂ + 0)))) = 0
    rw [← add_assoc, hV, zero_add]; simpa [add_assoc] using hzb'
  · change a₁ + (a₁ + (b₀ + (b₁ + (b₂ + 0)))) = 0
    rw [← add_assoc, hV, zero_add]; simpa [add_assoc] using hzb'
  · change a₂ + (a₂ + (b₀ + (b₁ + (b₂ + 0)))) = 0
    rw [← add_assoc, hV, zero_add]; simpa [add_assoc] using hzb'
  · change a₂ + (a₂ + (b₀ + (b₁ + (b₂ + 0)))) = 0
    rw [← add_assoc, hV, zero_add]; simpa [add_assoc] using hzb'
private lemma f2gaG5 {V : Type*} [AddCommGroup V] [DecidableEq V]
    {R : Finset V} (hR : R.card = 5) (hzR : ∑ x ∈ R, x = 0) :
    P345 (f22F R) 0 0 4 := by
  rcases lifiof hR hzR with
    ⟨r₀, r₁, r₂, r₃, r₄, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, rfl, hrz⟩
  let p : Fin 5 → V := ![r₀, r₁, r₂, r₃, r₄]
  have hp : Injective p := fun i j h => by
    fin_cases i <;> fin_cases j <;> dsimp [p] at h <;>
      first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  rcases f2maeq p hp with ⟨hf, hmap⟩
  have himg : univ.image p = {r₀, r₁, r₂, r₃, r₄} := by
    ext x; simp [p, Fin.exists_fin_succ, eq_comm]
  refine p345_ls _ hf
    [[0, 4, 8, 12, 16], [1, 6, 11, 13, 17], [2, 7, 9, 14, 18], [3, 5, 10, 15, 19]]
    rfl rfl rfl ?_
      (himg ▸ hmap) rfl rfl rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl) <;>
    exact tag_ext (by simp [f22Tag, z2_11]) (by simp [f22Tag, z2_11])
      (by simpa [p, add_assoc] using hrz)
private lemma fs_spl {α : Type*} [DecidableEq α] (T : Finset α) {k : ℕ}
    (hk : k ≤ T.card) :
    ∃ T₁ T₂ : Finset α, Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = T ∧ T₁.card = k ∧ T₂.card = T.card - k := by
  rcases Finset.exists_subset_card_eq hk with ⟨T₁, hsub, hcard⟩
  exact ⟨T₁, T \ T₁, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub, hcard, by
    rw [Finset.card_sdiff_of_subset hsub, hcard]⟩
private lemma f2pali {V : Type*} [AddCommGroup V] [DecidableEq V]
    {da db dc : ℕ}
    (hg : ∀ {Pa Pb : Finset V}, Disjoint Pa Pb → Pa.card = 3 → Pb.card = 3 →
      ∑ x ∈ Pa, x = 0 → ∑ x ∈ Pb, x = 0 → P345 (f22F (Pa ∪ Pb)) da db dc)
    (y : ℕ) :
    ∀ (T : Finset (Finset V)), T.card = 2 * y →
      (T : Set (Finset V)).PairwiseDisjoint id →
      (∀ s ∈ T, s.card = 3 ∧ ∑ x ∈ s, x = 0) →
      P345 (T.biUnion f22F) (da * y) (db * y) (dc * y) := by
  induction y with
  | zero =>
    intro T hT _ _
    have hTe : T = ∅ := Finset.card_eq_zero.1 (by simpa using hT)
    rw [hTe]
    simpa using isem
  | succ y ih =>
    intro T hT hpd hmem
    rcases Finset.card_pos.1 (by omega : 0 < T.card) with ⟨Pa, hPa⟩
    have h1 : 0 < (T.erase Pa).card := by rw [card_erase_of_mem hPa]; omega
    rcases Finset.card_pos.1 h1 with ⟨Pb, hPb⟩
    have hne : Pb ≠ Pa := (mem_erase.1 hPb).1
    have hPbT : Pb ∈ T := (mem_erase.1 hPb).2
    let T' := (T.erase Pa).erase Pb
    have hT'card : T'.card = 2 * y := by
      rw [card_erase_of_mem hPb, card_erase_of_mem hPa]; omega
    have hT'sub : T' ⊆ T := fun s hs =>
      (mem_erase.1 (mem_erase.1 hs).2).2
    have hd_ab : Disjoint Pa Pb := hpd hPa hPbT hne.symm
    have hpair := hg hd_ab (hmem Pa hPa).1 (hmem Pb hPbT).1 (hmem Pa hPa).2 (hmem Pb hPbT).2
    have hrec := ih T' hT'card (hpd.subset hT'sub) (fun s hs => hmem s (hT'sub hs))
    have hdisj_fib : Disjoint (f22F (Pa ∪ Pb)) (T'.biUnion f22F) := by
      refine dj_biR fun s hs => ?_
      have hsPa : s ≠ Pa := (mem_erase.1 (mem_erase.1 hs).2).1
      have hsPb : s ≠ Pb := (mem_erase.1 hs).1
      have hds : Disjoint (Pa ∪ Pb) s := Finset.disjoint_union_left.2
        ⟨hpd hPa (hT'sub hs) hsPa.symm, hpd hPbT (hT'sub hs) hsPb.symm⟩
      refine disjoint_left.2 fun x hx₁ hx₂ => ?_
      exact disjoint_left.1 hds (mem_product.1 hx₁).2 (mem_product.1 hx₂).2
    have hunion : f22F (Pa ∪ Pb) ∪ T'.biUnion f22F = T.biUnion f22F := by
      ext ⟨t, v⟩
      simp only [mem_union, mem_biUnion, f22F, mem_product, mem_univ, true_and, T', mem_erase]
      constructor
      · rintro ((hv | hv) | ⟨s, ⟨_, _, hs⟩, hv⟩)
        · exact ⟨Pa, hPa, hv⟩
        · exact ⟨Pb, hPbT, hv⟩
        · exact ⟨s, hs, hv⟩
      · rintro ⟨s, hs, hv⟩
        by_cases hA : s = Pa
        · subst hA; exact Or.inl (Or.inl hv)
        · by_cases hB : s = Pb
          · subst hB; exact Or.inl (Or.inr hv)
          · exact Or.inr ⟨s, ⟨hB, hA, hs⟩, hv⟩
    exact p345_e (p345_u hdisj_fib hpair hrec) hunion
      (by ring) (by ring) (by ring)
private lemma isf2li {k s3 x1 x2 x3 y1 y2 B z1 : ℕ}
    (hs3 : s3 ≤ 1)
    (hbase : P345 (univ.erase (0 : Fin k → ZMod 2))
      (s3 + x1 + x2 + x3 + 2 * y1 + 2 * y2) B z1) :
    P345 (univ.erase (0 : Fin (k + 2) → ZMod 2))
      ((1 - s3) + 4 * x1 + x3 + 3 * y1)
      (3 * x2 + x3 + y2 + 4 * B)
      (3 * s3 + x3 + 3 * y1 + 4 * y2 + 4 * z1) := by
  let V := Fin k → ZMod 2
  have hV : ∀ v : V, v + v = 0 := fun v => funext fun i => z2_2 (v i)
  rcases hbase with ⟨P, hPu, hPpd, hPz, hPsz, hPa, hPb, hPc⟩
  have h0not : ∀ s ∈ P, (0 : V) ∉ s := fun s hs h0 => by
    have : (0 : V) ∈ (univ.erase (0 : V)) := hPu ▸ mem_biUnion.2 ⟨s, hs, h0⟩
    exact (mem_erase.1 this).1 rfl
  let P3 := P.filter fun s => s.card = 3
  let P4 := P.filter fun s => s.card = 4
  let P5 := P.filter fun s => s.card = 5
  have hfib_disj : ∀ T₁ T₂ : Finset (Finset V), T₁ ⊆ P → T₂ ⊆ P → Disjoint T₁ T₂ →
      Disjoint (T₁.biUnion f22F) (T₂.biUnion f22F) := by
    intro T₁ T₂ h1 h2 hd
    refine dj_biL fun s₁ hs₁ =>
      dj_biR fun s₂ hs₂ => ?_
    have hne : s₁ ≠ s₂ := fun h => disjoint_left.1 hd hs₁ (h ▸ hs₂)
    have hds : Disjoint s₁ s₂ := hPpd (h1 hs₁) (h2 hs₂) hne
    exact disjoint_left.2 fun x hx₁ hx₂ =>
      disjoint_left.1 hds (mem_product.1 hx₁).2 (mem_product.1 hx₂).2
  have hfib_pd : ∀ T : Finset (Finset V), T ⊆ P →
      (T : Set (Finset V)).PairwiseDisjoint f22F := by
    intro T hT s₁ hs₁ s₂ hs₂ hne
    exact disjoint_left.2 fun x hx₁ hx₂ =>
      disjoint_left.1 (hPpd (hT hs₁) (hT hs₂) hne)
        (mem_product.1 hx₁).2 (mem_product.1 hx₂).2
  have hP3c : P3.card = s3 + x1 + x2 + x3 + 2 * y1 + 2 * y2 := hPa
  rcases fs_spl P3 (k := s3) (by omega) with ⟨Ts, R0, hd0, hu0, hcs, hcr0⟩
  rcases fs_spl R0 (k := x1) (by omega) with ⟨T1, R1, hd1, hu1, hc1, hcr1⟩
  rcases fs_spl R1 (k := x2) (by omega) with ⟨T2, R2, hd2, hu2, hc2, hcr2⟩
  rcases fs_spl R2 (k := x3) (by omega) with ⟨T3, R3, hd3, hu3, hc3, hcr3⟩
  rcases fs_spl R3 (k := 2 * y1) (by omega) with ⟨Ty1, Ty2, hd4, hu4, hcy1, hcy2⟩
  have hcy2' : Ty2.card = 2 * y2 := by omega
  have hP3sub : P3 ⊆ P := filter_subset _ P
  have hR0sub : R0 ⊆ P3 := fun s hs => hu0 ▸ Finset.mem_union_right _ hs
  have hR1sub : R1 ⊆ R0 := fun s hs => hu1 ▸ Finset.mem_union_right _ hs
  have hR2sub : R2 ⊆ R1 := fun s hs => hu2 ▸ Finset.mem_union_right _ hs
  have hR3sub : R3 ⊆ R2 := fun s hs => hu3 ▸ Finset.mem_union_right _ hs
  have hTs3 : Ts ⊆ P3 := fun s hs => hu0 ▸ Finset.mem_union_left _ hs
  have hT13 : T1 ⊆ P3 := fun s hs => hR0sub (hu1 ▸ Finset.mem_union_left _ hs)
  have hT23 : T2 ⊆ P3 := fun s hs => hR0sub (hR1sub (hu2 ▸ Finset.mem_union_left _ hs))
  have hT33 : T3 ⊆ P3 := fun s hs => hR0sub (hR1sub (hR2sub (hu3 ▸ Finset.mem_union_left _ hs)))
  have hR33 : R3 ⊆ P3 := hR3sub.trans (hR2sub.trans (hR1sub.trans hR0sub))
  have hTy13 : Ty1 ⊆ P3 := fun s hs => hR33 (hu4 ▸ Finset.mem_union_left _ hs)
  have hTy23 : Ty2 ⊆ P3 := fun s hs => hR33 (hu4 ▸ Finset.mem_union_right _ hs)
  have hTsP : Ts ⊆ P := hTs3.trans hP3sub
  have hT1P : T1 ⊆ P := hT13.trans hP3sub
  have hT2P : T2 ⊆ P := hT23.trans hP3sub
  have hT3P : T3 ⊆ P := hT33.trans hP3sub
  have hTy1P : Ty1 ⊆ P := hTy13.trans hP3sub
  have hTy2P : Ty2 ⊆ P := hTy23.trans hP3sub
  have hm3 : ∀ T : Finset (Finset V), T ⊆ P3 → ∀ s ∈ T, s.card = 3 ∧ ∑ x ∈ s, x = 0 :=
    fun T hT s hs => ⟨(mem_filter.1 (hT hs)).2, hPz s (hP3sub (hT hs))⟩
  let W0 : Finset ((ZMod 2 × ZMod 2) × V) := {((1, 0), 0), ((0, 1), 0), ((1, 1), 0)}
  have hpS : P345 (W0 ∪ Ts.biUnion f22F) (1 - s3) 0 (3 * s3) := by
    rcases (by omega : s3 = 0 ∨ s3 = 1) with rfl | rfl
    · rw [Finset.card_eq_zero.1 hcs]; simpa using f2gaS0 (V := V)
    · rcases Finset.card_eq_one.1 hcs with ⟨s₀, rfl⟩
      have hs₀P3 : s₀ ∈ P3 := hu0 ▸ Finset.mem_union_left _ (Finset.mem_singleton_self s₀)
      rw [Finset.singleton_biUnion]
      exact f2gaS3 hV (mem_filter.1 hs₀P3).2
        (h0not s₀ (hP3sub hs₀P3)) (hPz s₀ (hP3sub hs₀P3))
  have hp1 : P345 (T1.biUnion f22F) (4 * x1) 0 0 :=
    p345_e (p345_bi T1 f22F (fun _ => 4) (fun _ => 0) (fun _ => 0)
      (hfib_pd T1 hT1P) fun s hs =>
        have h := hm3 T1 hT13 s hs
        f2gaG3 h.1 h.2) rfl (by simp [hc1, mul_comm]) (by simp) (by simp)
  have hp2 : P345 (T2.biUnion f22F) 0 (3 * x2) 0 :=
    p345_e (p345_bi T2 f22F (fun _ => 0) (fun _ => 3) (fun _ => 0)
      (hfib_pd T2 hT2P) fun s hs =>
        have h := hm3 T2 hT23 s hs
        h.1 ▸ f2gaco hV s) rfl (by simp) (by simp [hc2, mul_comm]) (by simp)
  have hp3 : P345 (T3.biUnion f22F) x3 x3 x3 :=
    p345_e (p345_bi T3 f22F (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (hfib_pd T3 hT3P) fun s hs =>
        have h := hm3 T3 hT33 s hs
        f2gaG31 hV h.1 h.2) rfl (by simp [hc3]) (by simp [hc3]) (by simp [hc3])
  have hpy1 : P345 (Ty1.biUnion f22F) (3 * y1) 0 (3 * y1) :=
    p345_e (f2pali (fun hd ha hb za zb => f2gaG32 hV hd ha hb za zb)
      y1 Ty1 hcy1 (hPpd.subset hTy1P) (hm3 Ty1 hTy13)) rfl rfl (by simp) rfl
  have hpy2 : P345 (Ty2.biUnion f22F) 0 y2 (4 * y2) :=
    p345_e (f2pali (fun hd ha hb za zb => f2gaG33 hV hd ha hb za zb)
      y2 Ty2 hcy2' (hPpd.subset hTy2P)
      (hm3 Ty2 hTy23)) rfl (by simp) (by simp) rfl
  have hp4 : P345 (P4.biUnion f22F) 0 (4 * B) 0 :=
    p345_e (p345_bi P4 f22F (fun _ => 0) (fun _ => 4) (fun _ => 0)
      (hfib_pd P4 (filter_subset _ P)) fun s hs =>
        (mem_filter.1 hs).2 ▸ f2gaco hV s)
      rfl (by simp) (by simp [P4, hPb, mul_comm]) (by simp)
  have hp5 : P345 (P5.biUnion f22F) 0 0 (4 * z1) :=
    p345_e (p345_bi P5 f22F (fun _ => 0) (fun _ => 0) (fun _ => 4)
      (hfib_pd P5 (filter_subset _ P)) fun s hs =>
        f2gaG5 (mem_filter.1 hs).2 (hPz s (filter_subset _ P hs)))
      rfl (by simp) (by simp) (by simp [P5, hPc, mul_comm])
  have hR3p := p345_e (p345_u (hfib_disj Ty1 Ty2 hTy1P hTy2P hd4) hpy1 hpy2)
    (by rw [← bi_un, hu4]) rfl rfl rfl
  have hR2p := p345_e
    (p345_u (hfib_disj T3 R3 hT3P (hR3sub.trans (hR2sub.trans (hR1sub.trans
      (hR0sub.trans hP3sub)))) hd3) hp3 hR3p)
    (by rw [← bi_un, hu3]) rfl rfl rfl
  have hR1p := p345_e
    (p345_u (hfib_disj T2 R2 hT2P (hR2sub.trans (hR1sub.trans (hR0sub.trans hP3sub))) hd2)
      hp2 hR2p) (by rw [← bi_un, hu2]) rfl rfl rfl
  have hR0p := p345_e
    (p345_u (hfib_disj T1 R1 hT1P (hR1sub.trans (hR0sub.trans hP3sub)) hd1) hp1 hR1p)
    (by rw [← bi_un, hu1]) rfl rfl rfl
  have hW0_disj : ∀ T : Finset (Finset V), T ⊆ P → Disjoint W0 (T.biUnion f22F) := by
    intro T hT
    refine dj_biR fun s hs => disjoint_left.2 fun x hx₁ hx₂ => ?_
    have hx0 : x.2 = 0 := by
      simp only [W0, mem_insert, mem_singleton] at hx₁
      rcases hx₁ with rfl | rfl | rfl <;> rfl
    exact h0not s (hT hs) (hx0 ▸ (mem_product.1 hx₂).2)
  have hP3p := p345_e
    (p345_u (Finset.disjoint_union_left.2
      ⟨hW0_disj R0 (hR0sub.trans hP3sub), hfib_disj Ts R0 hTsP (hR0sub.trans hP3sub) hd0⟩)
      hpS hR0p)
    (by rw [Finset.union_assoc, ← bi_un, hu0]) rfl rfl rfl
  have hd34 : Disjoint P3 P4 := disjoint_left.2 fun s h3 h4 => by
    have := (mem_filter.1 h3).2; have := (mem_filter.1 h4).2; omega
  have hd345 : Disjoint (P3 ∪ P4) P5 := disjoint_left.2 fun s h34 h5 => by
    have := (mem_filter.1 h5).2
    rcases mem_union.1 h34 with h | h <;> (have := (mem_filter.1 h).2; omega)
  have hP34p := p345_e
    (p345_u (Finset.disjoint_union_left.2
      ⟨hW0_disj P4 (filter_subset _ P), hfib_disj P3 P4 hP3sub (filter_subset _ P) hd34⟩) hP3p hp4)
    (by rw [Finset.union_assoc, ← bi_un]) rfl rfl rfl
  have hP34sub : P3 ∪ P4 ⊆ P := Finset.union_subset hP3sub (filter_subset _ P)
  have hP345 : P3 ∪ P4 ∪ P5 = P := by
    ext s; simp only [mem_union, P3, P4, P5, mem_filter]
    exact ⟨fun h => by rcases h with ((h | h) | h) <;> exact h.1,
      fun hs => by rcases hPsz s hs with h | h | h <;> simp [hs, h]⟩
  have hall : P345 (W0 ∪ P.biUnion f22F)
      ((1 - s3) + 4 * x1 + x3 + 3 * y1) (3 * x2 + x3 + y2 + 4 * B)
      (3 * s3 + x3 + 3 * y1 + 4 * y2 + 4 * z1) :=
    p345_e (p345_u (Finset.disjoint_union_left.2
      ⟨hW0_disj P5 (filter_subset _ P),
        hfib_disj (P3 ∪ P4) P5 hP34sub (filter_subset _ P) hd345⟩) hP34p hp5)
      (by rw [Finset.union_assoc, ← bi_un, hP345])
      (by omega) (by omega) (by omega)
  let e : (ZMod 2 × ZMod 2) × V ≃+ (Fin (k + 2) → ZMod 2) :=
    { toFun := fun p i =>
        if h : i.1 < k then p.2 ⟨i.1, h⟩
        else if i.1 = k then p.1.1 else p.1.2
      invFun := fun f => ((f ⟨k, by omega⟩, f ⟨k + 1, by omega⟩), fun j => f ⟨j.1, by omega⟩)
      left_inv := fun ⟨⟨b₁, b₂⟩, v⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) (funext fun j => by simp [j.2])
        · simp
        · simp
      right_inv := fun f => funext fun ⟨i, hi⟩ => by
        by_cases h1 : i < k
        · simp [h1]
        · by_cases h2 : i = k
          · subst h2; simp
          · have h3 : i = k + 1 := by omega
            subst h3
            have hk1 : ¬(k + 1 < k) := by omega
            simp [hk1]
      map_add' := fun p q => funext fun i => by
        by_cases h1 : i.1 < k
        · simp only [Pi.add_apply, h1, ↓reduceDIte]; rfl
        · by_cases h2 : i.1 = k <;>
            simp only [Pi.add_apply, h1, h2, lt_irrefl, ↓reduceDIte, ↓reduceIte] <;> rfl }
  refine p345_e (p345_m e hall) ?_ rfl rfl rfl
  ext f
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_union,
    mem_biUnion, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨p, hp, rfl⟩
    intro hf0
    have hp0 : p = 0 := e.injective (hf0.trans (map_zero e).symm)
    subst hp0
    rcases hp with hW | ⟨s, hs, hsf⟩
    · simp only [W0, mem_insert, mem_singleton] at hW
      rcases hW with h | h | h
      · exact zero_ne_one (congrArg (fun q : (ZMod 2 × ZMod 2) × V => q.1.1) h)
      · exact zero_ne_one (congrArg (fun q : (ZMod 2 × ZMod 2) × V => q.1.2) h)
      · exact zero_ne_one (congrArg (fun q : (ZMod 2 × ZMod 2) × V => q.1.1) h)
    · exact h0not s hs (mem_product.1 hsf).2
  · intro hf0
    refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
    by_cases hv0 : (e.symm f).2 = 0
    · left
      rcases p_eq : e.symm f with ⟨⟨b₁, b₂⟩, v⟩
      simp only [p_eq] at hv0
      subst hv0
      have hb : (b₁, b₂) ≠ (0, 0) := fun hb0 => by
        apply hf0
        have : e.symm f = 0 := by rw [p_eq, hb0]; rfl
        exact e.symm.injective (this.trans (map_zero e.symm).symm)
      rcases z2_01 b₁ with rfl | rfl <;>
        rcases z2_01 b₂ with rfl | rfl <;> simp [W0] at hb ⊢
    · right
      have hmem : (e.symm f).2 ∈ P.biUnion id := by
        rw [hPu]; exact mem_erase.2 ⟨hv0, mem_univ _⟩
      rcases mem_biUnion.1 hmem with ⟨s, hs, hvs⟩
      exact ⟨s, hs, mem_product.2 ⟨mem_univ _, hvs⟩⟩

private lemma gfexno {k : ℕ} (hk : 2 ≤ k) :
    have : NeZero k := ⟨by omega⟩
    ∃ α : GaloisField 2 k, α ≠ 0 ∧ α ≠ 1 ∧ 1 + α ≠ 0 ∧ α ^ 2 ≠ α := by
  have : NeZero k := ⟨by omega⟩
  classical
  have hcard : 4 ≤ card (GaloisField 2 k) := by
    rw [card_gf k]
    exact le_trans (show 4 ≤ 2 ^ 2 by omega) (Nat.pow_le_pow_right (by omega) hk)
  let S01 : Finset (GaloisField 2 k) := {0, 1}
  have hlt : S01.card < (univ : Finset (GaloisField 2 k)).card := by
    have hle : S01.card ≤ 2 := Finset.card_le_two
    rw [card_univ]; omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨α, _, hnot⟩
  simp only [S01, mem_insert, mem_singleton, not_or] at hnot
  rcases hnot with ⟨h0, h1⟩
  refine ⟨α, h0, h1, ?_, ?_⟩
  · intro h
    apply h1
    have := congrArg (· + 1) h
    rwa [add_comm (1 : GaloisField 2 k) α, add_assoc, gf2_2, add_zero, zero_add] at this
  · intro h
    have hfac : α * (α + 1) = 0 := by
      calc α * (α + 1) = α ^ 2 + α := by ring
        _ = α + α := by rw [h]
        _ = 0 := gf2_2 α
    rcases mul_eq_zero.1 hfac with h' | h'
    · exact h0 h'
    · apply h1
      have := congrArg (· + 1) h'
      rwa [add_assoc, gf2_2, add_zero, zero_add] at this
private noncomputable def v2gf (k : ℕ) [NeZero k] :
    (Fin k → ZMod 2) ≃+ GaloisField 2 k :=
  ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr (figatw k))).trans
    (Module.finBasis (ZMod 2) (GaloisField 2 k)).equivFun.symm).toAddEquiv
private lemma p345_ez {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (e : V ≃+ W) {a b c : ℕ}
    (h : P345 (univ.erase (0 : V)) a b c) :
    P345 (univ.erase (0 : W)) a b c := by
  refine p345_e (p345_m e h) ?_ rfl rfl rfl
  ext w; simp only [Finset.mem_map, mem_erase, mem_univ, and_true, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ fun h0 => hv (e.injective (h0.trans (map_zero e).symm)),
    fun hw => ⟨e.symm w, fun h0 => hw (by simpa using congrArg e h0), e.apply_symm_apply w⟩⟩
private lemma ispeP1 {m a b c : ℕ} (hm : 3 ≤ m)
    (h : P345 (univ.erase (0 : Fin m → ZMod 2)) a b c) :
    P345 (univ.erase (0 : Fin (m + 1) → ZMod 2)) a (b + 2 ^ (m - 2)) c := by
  let snoc0 : (Fin m → ZMod 2) →+ (Fin (m + 1) → ZMod 2) :=
    { toFun := fun v => Fin.snoc v 0
      map_zero' := funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i
      map_add' := fun u v => funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i }
  have hsnoc_inj : Injective snoc0 := fun u v hv =>
    funext fun j => by simpa [snoc0, Fin.snoc_castSucc] using congrFun hv j.castSucc
  let H0 : Finset (Fin (m + 1) → ZMod 2) := (univ.erase 0).map ⟨snoc0, hsnoc_inj⟩
  have hH0 : P345 H0 a b c := p345_mh snoc0 hsnoc_inj h
  let mk1 : (Fin (m - 2) → ZMod 2) → ZMod 2 → ZMod 2 → (Fin (m + 1) → ZMod 2) :=
    fun u b₁ b₂ i =>
      if h : i.1 < m - 2 then u ⟨i.1, h⟩
      else if i.1 = m - 2 then b₁
      else if i.1 = m - 1 then b₂
      else 1
  let block : (Fin (m - 2) → ZMod 2) → Finset (Fin (m + 1) → ZMod 2) :=
    fun u => {mk1 u 0 0, mk1 u 1 0, mk1 u 0 1, mk1 u 1 1}
  have hmk_inj : ∀ u b₁ b₂ b₁' b₂', mk1 u b₁ b₂ = mk1 u b₁' b₂' → b₁ = b₁' ∧ b₂ = b₂' := by
    intro u b₁ b₂ b₁' b₂' heq
    have h1 := congrFun heq ⟨m - 2, by omega⟩
    have h2 := congrFun heq ⟨m - 1, by omega⟩
    have hn1 : ¬(m - 1 < m - 2) := by omega
    have hn2 : m - 1 ≠ m - 2 := by omega
    exact ⟨by simpa [mk1] using h1, by simpa [mk1, hn1, hn2] using h2⟩
  have hH1 := p345_bi (univ : Finset (Fin (m - 2) → ZMod 2)) block
    (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun u₁ _ u₂ _ hne => disjoint_left.2 fun x hx₁ hx₂ => hne (funext fun j => by
      have e1 : x ⟨j.1, by omega⟩ = u₁ j := by
        simp only [block, mem_insert, mem_singleton] at hx₁
        rcases hx₁ with rfl | rfl | rfl | rfl <;> simp [mk1, j.2]
      have e2 : x ⟨j.1, by omega⟩ = u₂ j := by
        simp only [block, mem_insert, mem_singleton] at hx₂
        rcases hx₂ with rfl | rfl | rfl | rfl <;> simp [mk1, j.2]
      exact e1.symm.trans e2))
    (fun u _ => by
      have hc := camk1 (x₁ := mk1 u 0 0) (x₂ := mk1 u 1 0)
        (x₃ := mk1 u 0 1) (x₄ := mk1 u 1 1)
        (fun h => zero_ne_one (hmk_inj u _ _ _ _ h).1)
        (fun h => zero_ne_one (hmk_inj u _ _ _ _ h).2)
        (fun h => zero_ne_one (hmk_inj u _ _ _ _ h).1)
        (fun h => one_ne_zero (hmk_inj u _ _ _ _ h).1)
        (fun h => zero_ne_one (hmk_inj u _ _ _ _ h).2)
        (fun h => zero_ne_one (hmk_inj u _ _ _ _ h).1)
      refine p345_4 hc.1 (hc.2.trans (funext fun i => ?_))
      simp only [Pi.add_apply, Pi.zero_apply, mk1]
      split_ifs <;> simp [z2_2])
  have hdisj : Disjoint H0 (univ.biUnion block) := by
    refine disjoint_left.2 fun x hx₀ hx₁ => ?_
    rcases Finset.mem_map.1 hx₀ with ⟨v, _, rfl⟩
    rcases mem_biUnion.1 hx₁ with ⟨u, _, hxb⟩
    have hn1 : ¬(m < m - 2) := by omega
    have hn2 : m ≠ m - 2 := by omega
    have hn3 : m ≠ m - 1 := by omega
    simp only [block, mem_insert, mem_singleton] at hxb
    have h0 : snoc0 v (Fin.last m) = 0 := by simp [snoc0]
    rcases hxb with h' | h' | h' | h' <;>
      (have hl := h0.symm.trans (congrFun h' (Fin.last m))
       simp [mk1, Fin.last, hn1, hn2, hn3] at hl)
  refine p345_e (p345_u hdisj hH0 hH1) ?_ (by simp)
    (by simp) (by simp)
  ext x
  simp only [mem_union, H0, Finset.mem_map, mem_erase, mem_univ, and_true,
    Function.Embedding.coeFn_mk, mem_biUnion, true_and]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨u, hx⟩)
    · intro h0; apply hv; ext j
      simpa [snoc0] using congrFun h0 j.castSucc
    · intro h0; subst h0
      have hn1 : ¬(m < m - 2) := by omega
      have hn2 : m ≠ m - 2 := by omega
      have hn3 : m ≠ m - 1 := by omega
      simp only [block, mem_insert, mem_singleton] at hx
      rcases hx with h | h | h | h <;>
        (have := congrFun h (Fin.last m); simp [mk1, Fin.last, hn1, hn2, hn3] at this)
  · intro hx0
    rcases z2_01 (x (Fin.last m)) with hl | hl
    · left
      refine ⟨fun j => x j.castSucc, fun hv => hx0 (funext fun i =>
        Fin.lastCases hl (fun j => congrFun hv j) i), funext fun i =>
          Fin.lastCases (by simp [snoc0, hl]) (fun j => by simp [snoc0]) i⟩
    · right
      refine ⟨fun j => x ⟨j.1, by omega⟩, ?_⟩
      have hxeq : x = mk1 (fun j => x ⟨j.1, by omega⟩)
          (x ⟨m - 2, by omega⟩) (x ⟨m - 1, by omega⟩) := funext fun ⟨i, hi⟩ => by
        simp only [mk1]
        split_ifs with h1 h2 h3
        · rfl
        · subst h2; rfl
        · subst h3; rfl
        · have him : i = m := by omega
          subst him; exact hl
      rcases z2_01 (x ⟨m - 2, by omega⟩) with h1 | h1 <;>
        rcases z2_01 (x ⟨m - 1, by omega⟩) with h2 | h2 <;>
        (rw [h1, h2] at hxeq; simp [block, ← hxeq])
private noncomputable def gfF22 (k : ℕ) [NeZero k] :
    (GaloisField 2 k × ZMod 2 × ZMod 2) ≃+ (Fin (k + 2) → ZMod 2) :=
  { toFun := fun p i =>
      if h : i.1 < k then (v2gf k).symm p.1 ⟨i.1, h⟩
      else if i.1 = k then p.2.1 else p.2.2
    invFun := fun f =>
      (v2gf k (fun j => f ⟨j.1, by omega⟩), (f ⟨k, by omega⟩, f ⟨k + 1, by omega⟩))
    left_inv := fun ⟨x, b₁, b₂⟩ => by
      have hk1 : ¬(k + 1 < k) := by omega
      have hk2 : k + 1 ≠ k := by omega
      refine Prod.ext ?_ (Prod.ext (by simp) (by simp [hk1]))
      simp
    right_inv := fun f => funext fun ⟨i, hi⟩ => by
      by_cases h1 : i < k
      · simp [h1]
      · by_cases h2 : i = k
        · subst h2; simp
        · have h3 : i = k + 1 := by omega
          subst h3
          have hk1 : ¬(k + 1 < k) := by omega
          simp [hk1]
    map_add' := fun p q => funext fun i => by
      by_cases h1 : i.1 < k
      · simp [h1]
      · by_cases h2 : i.1 = k <;> simp [h1, h2] }
private lemma peP2sl {L : Type*} [Field L] [DecidableEq L]
    (hchar : ∀ x : L, x + x = 0) {α : L} (hα0 : α ≠ 0) (hβ0 : 1 + α ≠ 0)
    (wVec : Fin 4 → L) (hw0 : wVec 0 = 0) (hw1 : wVec 1 = α) (hw2 : wVec 2 = α ^ 2)
    (hw3 : wVec 3 = α + α ^ 2) (hw_inj : Injective wVec) (z : L) :
    let pt : Fin 3 → Fin 4 → L × ZMod 2 × ZMod 2
      | 0, i => (z + wVec i, (0, 1))
      | 1, i => (α * (z + wVec i), (1, 1))
      | 2, i => ((1 + α) * (z + wVec i), (1, 0))
    have hpt : Injective (fun p : Fin 3 × Fin 4 => pt p.1 p.2) := by
      rintro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ h
      have hr : r₁ = r₂ := by fin_cases r₁ <;> fin_cases r₂ <;> simp [pt] at h ⊢
      subst hr; refine Prod.ext rfl (hw_inj (add_left_cancel (a := z) ?_))
      fin_cases r₁
      · exact (Prod.mk.inj h).1
      · exact mul_left_cancel₀ hα0 (Prod.mk.inj h).1
      · exact mul_left_cancel₀ hβ0 (Prod.mk.inj h).1
    let S : Finset (L × ZMod 2 × ZMod 2) :=
      (univ : Finset (Fin 3 × Fin 4)).map ⟨fun p => pt p.1 p.2, hpt⟩
    P345 S 4 0 0 ∧ P345 S 0 3 0 ∧ P345 S 1 1 1 := by
  intro pt hpt S
  have h2z : (2 : L) = 0 := by rw [show (2 : L) = 1 + 1 by ring]; exact hchar 1
  let g : Fin 12 → L × ZMod 2 × ZMod 2 := fun t => pt ⟨t.1 / 4, by omega⟩ ⟨t.1 % 4, by omega⟩
  have hg : Injective g := fun x y h => by
    have hp := Prod.mk.inj (@hpt (⟨x.1 / 4, by omega⟩, ⟨x.1 % 4, by omega⟩)
      (⟨y.1 / 4, by omega⟩, ⟨y.1 % 4, by omega⟩) h)
    have := Fin.mk.inj hp.1; have := Fin.mk.inj hp.2; exact Fin.ext (by omega)
  have hS : univ.map ⟨g, hg⟩ = S := by
    ext x; simp only [Finset.mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk,
      S, Prod.exists, g]
    exact ⟨fun ⟨t, ht⟩ => ⟨_, _, ht⟩, fun ⟨r, i, h⟩ => ⟨⟨4 * r.1 + i.1, by omega⟩, by
      convert h using 2 <;> exact Fin.ext (by dsimp only; omega)⟩⟩
  have hfst2 : ∀ a : L, 2 * a = 0 := fun a => by rw [h2z, zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · refine p345_ls g hg [[0, 4, 8], [1, 5, 9], [2, 6, 10], [3, 7, 11]] rfl
      rfl rfl ?_ hS rfl rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    have htri : ∀ i : Fin 4, pt 0 i + (pt 1 i + (pt 2 i + 0)) = 0 := fun i =>
      Prod.ext (by
        change (z + wVec i) + (α * (z + wVec i) + ((1 + α) * (z + wVec i) + 0)) = 0
        rw [show (z + wVec i) + (α * (z + wVec i) + ((1 + α) * (z + wVec i) + 0)) =
          2 * ((1 + α) * (z + wVec i)) by ring]; exact hfst2 _)
        (Prod.ext (by simp [pt, z2_11]) (by simp [pt, z2_11]))
    rintro _ (rfl | rfl | rfl | rfl); exacts [htri 0, htri 1, htri 2, htri 3]
  · refine p345_ls g hg [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11]] rfl
      rfl rfl ?_ hS rfl rfl rfl
    have hw4 : (z + wVec 0) + ((z + wVec 1) + ((z + wVec 2) + ((z + wVec 3) + 0))) = 0 := by
      rw [hw0, hw1, hw2, hw3, show (z + 0) + ((z + α) + ((z + α ^ 2) + ((z + (α + α ^ 2)) + 0))) =
        2 * (2 * z + α + α ^ 2) by ring]; exact hfst2 _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> refine Prod.ext ?_ (Prod.ext
      (by simp [g, pt, z2_11]) (by simp [g, pt, z2_11]))
    · exact hw4
    · change α * (z + wVec 0) + (α * (z + wVec 1) +
        (α * (z + wVec 2) + (α * (z + wVec 3) + 0))) = 0
      simpa only [mul_add, mul_zero] using congrArg (α * ·) hw4
    · change (1 + α) * (z + wVec 0) + ((1 + α) * (z + wVec 1) +
        ((1 + α) * (z + wVec 2) + ((1 + α) * (z + wVec 3) + 0))) = 0
      simpa only [mul_add, mul_zero] using congrArg ((1 + α) * ·) hw4
  · refine p345_ls g hg [[2, 5, 8], [1, 3, 6, 7], [0, 4, 9, 10, 11]] rfl
      rfl rfl ?_ hS rfl rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> refine Prod.ext ?_ (Prod.ext
      (by simp [g, pt, z2_11]) (by simp [g, pt, z2_11]))
    · change (z + wVec 2) + (α * (z + wVec 1) + ((1 + α) * (z + wVec 0) + 0)) = 0
      rw [hw0, hw1, hw2, show (z + α ^ 2) + (α * (z + α) + ((1 + α) * (z + 0) + 0)) =
        2 * (z + α * z + α ^ 2) by ring]; exact hfst2 _
    · change (z + wVec 1) + ((z + wVec 3) + (α * (z + wVec 2) + (α * (z + wVec 3) + 0))) = 0
      rw [hw1, hw2, hw3, show (z + α) + ((z + (α + α ^ 2)) + (α * (z + α ^ 2) +
        (α * (z + (α + α ^ 2)) + 0))) = 2 * (z + α * z + α + α ^ 2 + α ^ 3) by ring]; exact hfst2 _
    · change (z + wVec 0) + (α * (z + wVec 0) + ((1 + α) * (z + wVec 1) +
        ((1 + α) * (z + wVec 2) + ((1 + α) * (z + wVec 3) + 0)))) = 0
      rw [hw0, hw1, hw2, hw3, show (z + 0) + (α * (z + 0) + ((1 + α) * (z + α) +
        ((1 + α) * (z + α ^ 2) + ((1 + α) * (z + (α + α ^ 2)) + 0)))) =
        2 * (2 * (z + α * z) + α + 2 * α ^ 2 + α ^ 3) by ring]; exact hfst2 _
private lemma ispeP2 {k k1 k2 k3 a b c : ℕ} (hk : 3 ≤ k)
    (hk123 : k1 + k2 + k3 = 2 ^ (k - 2))
    (h : P345 (univ.erase (0 : Fin k → ZMod 2)) a b c) :
    P345 (univ.erase (0 : Fin (k + 2) → ZMod 2))
      (a + 4 * k1 + k3) (b + 3 * k2 + k3) (c + k3) := by
  have : NeZero k := ⟨by omega⟩
  classical
  rcases gfexno (by omega : 2 ≤ k) with ⟨α, hα0, hα1, hβ0, hα2⟩
  let L := GaloisField 2 k
  let β : L := 1 + α
  let W : Submodule (ZMod 2) L := span (ZMod 2) {α, α ^ 2}
  let wVec : Fin 4 → L
    | 0 => 0
    | 1 => α
    | 2 => α ^ 2
    | 3 => α + α ^ 2
  have hw_inj : Injective wVec := by
    have hα20 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα0
    have hsum0 : α + α ^ 2 ≠ 0 := fun hs => hα2 (by
      have := congrArg (· + α) hs
      rwa [add_comm α (α ^ 2), add_assoc, gf2_2, add_zero, zero_add] at this)
    have h13 : α ≠ α + α ^ 2 := fun h => hα20 (by
      simpa [← add_assoc, gf2_2] using congrArg (α + ·) h.symm)
    have h23 : α ^ 2 ≠ α + α ^ 2 := fun h => hα0 (by
      have h1 : α ^ 2 + α ^ 2 = (α + α ^ 2) + α ^ 2 := congrArg (· + α ^ 2) h
      rw [add_assoc, gf2_2, add_zero] at h1
      exact h1.symm)
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl |
      (exfalso; dsimp only [wVec] at hij;
       first | exact hα0 hij | exact hα0 hij.symm | exact hα20 hij | exact hα20 hij.symm
             | exact hα2 hij | exact hα2 hij.symm | exact hsum0 hij | exact hsum0 hij.symm
             | exact h13 hij | exact h13 hij.symm | exact h23 hij | exact h23 hij.symm)
  have hw_mem : ∀ x : L, x ∈ W ↔ ∃ i : Fin 4, wVec i = x := by
    intro x
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨c₁, c₂, rfl⟩
      rcases z2_01 c₁ with rfl | rfl <;>
        rcases z2_01 c₂ with rfl | rfl
      · exact ⟨0, by simp [wVec]⟩
      · exact ⟨2, by simp [wVec]⟩
      · exact ⟨1, by simp [wVec]⟩
      · exact ⟨3, by simp [wVec]⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨0, 0, by simp [wVec]⟩
      · exact ⟨1, 0, by simp [wVec]⟩
      · exact ⟨0, 1, by simp [wVec]⟩
      · exact ⟨1, 1, by simp [wVec]⟩
  have hWcard : card W = 4 :=
    (Fintype.card_of_bijective (f := fun i : Fin 4 => (⟨wVec i, (hw_mem _).2 ⟨i, rfl⟩⟩ : W))
      ⟨fun i j h => hw_inj (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => let ⟨i, hi⟩ := (hw_mem x).1 hx; ⟨i, Subtype.ext hi⟩⟩).symm.trans
      (Fintype.card_fin 4)
  have hQcard : card (L ⧸ W) = 2 ^ (k - 2) := by
    have hmul := Submodule.card_eq_card_quotient_mul_card W
    simp only [card_eq_fintype_card, hWcard] at hmul
    rw [show card L = 2 ^ k from card_gf k, show 2 ^ k = 2 ^ (k - 2) * 4 by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, show k - 2 + 2 = k by omega]] at hmul
    omega
  let rep : (L ⧸ W) → L := fun q => Quot.out q
  have hrep : ∀ q : L ⧸ W, mkQ W (rep q) = q := Quot.out_eq
  let pt : L → Fin 3 → Fin 4 → L × ZMod 2 × ZMod 2
    | z, 0, i => (z + wVec i, 0, 1)
    | z, 1, i => (α * (z + wVec i), 1, 1)
    | z, 2, i => (β * (z + wVec i), 1, 0)
  have hpt_inj : ∀ z : L, Injective (fun p : Fin 3 × Fin 4 => pt z p.1 p.2) := by
    rintro z ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ h
    have hr : r₁ = r₂ := by
      fin_cases r₁ <;> fin_cases r₂ <;> simp [pt] at h ⊢
    subst hr
    refine Prod.ext rfl (hw_inj (add_left_cancel (a := z) ?_))
    fin_cases r₁
    · exact (Prod.mk.inj h).1
    · exact mul_left_cancel₀ hα0 (Prod.mk.inj h).1
    · exact mul_left_cancel₀ hβ0 (Prod.mk.inj h).1
  let slice : (L ⧸ W) → Finset (L × ZMod 2 × ZMod 2) := fun q =>
    (univ : Finset (Fin 3 × Fin 4)).map ⟨fun p => pt (rep q) p.1 p.2, hpt_inj (rep q)⟩
  have hslice_card : ∀ q, (slice q).card = 12 := fun q => by simp [slice]
  have hslice_pd : (↑(univ : Finset (L ⧸ W)) : Set (L ⧸ W)).PairwiseDisjoint slice := by
    intro q₁ _ q₂ _ hne
    refine disjoint_left.2 fun x hx₁ hx₂ => hne ?_
    rcases Finset.mem_map.1 hx₁ with ⟨⟨r₁, i₁⟩, _, rfl⟩
    rcases Finset.mem_map.1 hx₂ with ⟨⟨r₂, i₂⟩, _, h⟩
    have hr : r₁ = r₂ := by fin_cases r₁ <;> fin_cases r₂ <;> simp [pt] at h ⊢
    subst hr
    have hzeq : rep q₂ + wVec i₂ = rep q₁ + wVec i₁ := by
      fin_cases r₁
      · exact (Prod.mk.inj h).1
      · exact mul_left_cancel₀ hα0 (Prod.mk.inj h).1
      · exact mul_left_cancel₀ hβ0 (Prod.mk.inj h).1
    have hdiff : rep q₁ - rep q₂ ∈ W := by
      have : rep q₁ - rep q₂ = wVec i₁ + wVec i₂ := by
        rw [sub_eq_add_neg, show -rep q₂ = rep q₂ by
          exact (eq_neg_of_add_eq_zero_left (gf2_2 (rep q₂))).symm]
        have := congrArg (· + (rep q₂ + wVec i₁)) hzeq.symm
        calc rep q₁ + rep q₂ = (rep q₁ + wVec i₁) + (rep q₂ + wVec i₁) := by
              rw [show (rep q₁ + wVec i₁) + (rep q₂ + wVec i₁) =
                (rep q₁ + rep q₂) + (wVec i₁ + wVec i₁) by ring, gf2_2, add_zero]
          _ = (rep q₂ + wVec i₂) + (rep q₂ + wVec i₁) := by rw [hzeq]
          _ = (wVec i₁ + wVec i₂) + (rep q₂ + rep q₂) := by ring
          _ = wVec i₁ + wVec i₂ := by rw [gf2_2, add_zero]
      rw [this]
      exact W.add_mem ((hw_mem _).2 ⟨i₁, rfl⟩) ((hw_mem _).2 ⟨i₂, rfl⟩)
    rw [← hrep q₁, ← hrep q₂]
    exact (Submodule.Quotient.eq W).2 hdiff
  have hpats := fun q : L ⧸ W => peP2sl gf2_2 hα0 hβ0
    wVec rfl rfl rfl rfl hw_inj (rep q)
  have hpat_400 : ∀ q, P345 (slice q) 4 0 0 := fun q => (hpats q).1
  have hpat_030 : ∀ q, P345 (slice q) 0 3 0 := fun q => (hpats q).2.1
  have hpat_111 : ∀ q, P345 (slice q) 1 1 1 := fun q => (hpats q).2.2
  have hQuniv : (univ : Finset (L ⧸ W)).card = k1 + k2 + k3 := by
    rw [card_univ, hQcard, hk123]
  rcases fs_spl (univ : Finset (L ⧸ W)) (k := k1) (by omega) with
    ⟨Q1, R1, hd1, hu1, hc1, hcr1⟩
  rcases fs_spl R1 (k := k2) (by omega) with ⟨Q2, Q3, hd2, hu2, hc2, hc3⟩
  have hc3' : Q3.card = k3 := by omega
  have hp1 : P345 (Q1.biUnion slice) (4 * k1) 0 0 :=
    p345_e (p345_bi Q1 slice (fun _ => 4) (fun _ => 0) (fun _ => 0)
      (hslice_pd.subset (subset_univ _)) fun q _ => hpat_400 q)
      rfl (by rw [sum_const, hc1, smul_eq_mul, mul_comm]) (by simp) (by simp)
  have hp2 : P345 (Q2.biUnion slice) 0 (3 * k2) 0 :=
    p345_e (p345_bi Q2 slice (fun _ => 0) (fun _ => 3) (fun _ => 0)
      (hslice_pd.subset (subset_univ _)) fun q _ => hpat_030 q)
      rfl (by simp) (by rw [sum_const, hc2, smul_eq_mul, mul_comm]) (by simp)
  have hp3 : P345 (Q3.biUnion slice) k3 k3 k3 :=
    p345_e (p345_bi Q3 slice (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (hslice_pd.subset (subset_univ _)) fun q _ => hpat_111 q)
      rfl (by simp [hc3']) (by simp [hc3']) (by simp [hc3'])
  have hd_s : ∀ A B : Finset (L ⧸ W), Disjoint A B →
      Disjoint (A.biUnion slice) (B.biUnion slice) := fun A B hd =>
    dj_biL fun q₁ h1 => dj_biR fun q₂ h2 =>
      hslice_pd (mem_univ _) (mem_univ _)
        (fun h => disjoint_left.1 hd h1 (h ▸ h2))
  have hH1 : P345 (univ.biUnion slice) (4 * k1 + k3) (3 * k2 + k3) k3 :=
    p345_e (p345_u (hd_s Q1 R1 hd1) hp1
      (p345_e (p345_u (hd_s Q2 Q3 hd2) hp2 hp3)
        (by rw [← bi_un, hu2]) rfl rfl rfl))
      (by rw [← bi_un, hu1]) (by omega) (by omega) (by omega)
  let inl0 : L →+ L × ZMod 2 × ZMod 2 := AddMonoidHom.inl L (ZMod 2 × ZMod 2)
  have hinl0 : Injective inl0 := fun _ _ h' => (Prod.mk.inj h').1
  let emb0 : L ↪ L × ZMod 2 × ZMod 2 := ⟨inl0, hinl0⟩
  let H0 : Finset (L × ZMod 2 × ZMod 2) := (univ.erase (0 : L)).map emb0
  have hH0 : P345 H0 a b c :=
    p345_mh inl0 hinl0 (p345_ez (v2gf k) h)
  have hd01 : Disjoint H0 (univ.biUnion slice) := by
    refine disjoint_left.2 fun p hp₀ hp₁ => ?_
    rcases Finset.mem_map.1 hp₀ with ⟨x, _, rfl⟩
    rcases mem_biUnion.1 hp₁ with ⟨q, _, hq⟩
    rcases Finset.mem_map.1 hq with ⟨⟨r, i⟩, _, hr⟩
    fin_cases r <;> simp [pt, emb0, inl0] at hr
  have hdecomp : ∀ y : L, ∃ (q : L ⧸ W) (i : Fin 4), rep q + wVec i = y := fun y => by
    let q := mkQ W y
    have hmem : y - rep q ∈ W := (Submodule.Quotient.eq W).1 (hrep q).symm
    rcases (hw_mem _).1 hmem with ⟨i, hi⟩
    refine ⟨q, i, ?_⟩
    rw [hi, sub_eq_add_neg, show -rep q = rep q from
      (eq_neg_of_add_eq_zero_left (gf2_2 _)).symm]
    calc rep q + (y + rep q) = y + (rep q + rep q) := by ring
      _ = y := by rw [gf2_2, add_zero]
  have hunion : H0 ∪ univ.biUnion slice = univ.erase (0 : L × ZMod 2 × ZMod 2) := by
    ext ⟨x, b₁, b₂⟩
    simp only [mem_union, H0, Finset.mem_map, mem_erase, mem_univ, and_true,
      emb0, Function.Embedding.coeFn_mk, mem_biUnion, true_and, slice, Prod.exists]
    rcases z2_01 b₁ with rfl | rfl <;>
      rcases z2_01 b₂ with rfl | rfl
    · constructor
      · rintro (⟨y, hy, h⟩ | ⟨q, r, i, h⟩)
        · have := (Prod.mk.inj h).1; subst this; simp [hy]
        · fin_cases r <;> simp [pt] at h
      · intro hne; left; exact ⟨x, fun hx => hne (by simp [hx]), rfl⟩
    · refine ⟨fun _ => by simp [Prod.ext_iff], fun _ => ?_⟩
      rcases hdecomp x with ⟨q, i, hi⟩
      exact Or.inr ⟨q, 0, i, by simp [pt, hi]⟩
    · refine ⟨fun _ => by simp [Prod.ext_iff], fun _ => ?_⟩
      rcases hdecomp (β⁻¹ * x) with ⟨q, i, hi⟩
      exact Or.inr ⟨q, 2, i, by simp [pt, β, hi, ← mul_assoc, mul_inv_cancel₀ hβ0]⟩
    · refine ⟨fun _ => by simp [Prod.ext_iff], fun _ => ?_⟩
      rcases hdecomp (α⁻¹ * x) with ⟨q, i, hi⟩
      exact Or.inr ⟨q, 1, i, by simp [pt, hi, ← mul_assoc, mul_inv_cancel₀ hα0]⟩
  have htot : P345 (univ.erase (0 : L × ZMod 2 × ZMod 2))
      (a + 4 * k1 + k3) (b + 3 * k2 + k3) (c + k3) :=
    p345_e (p345_u hd01 hH0 hH1) hunion (by ring) (by ring) rfl
  exact p345_ez (gfF22 k) htot
private lemma ispeP3 {k a b c : ℕ} (hk : 2 ≤ k)
    (h4 : P345 (univ.erase (0 : Fin 4 → ZMod 2)) 0 0 3)
    (h : P345 (univ.erase (0 : Fin k → ZMod 2)) a b c) :
    P345 (univ.erase (0 : Fin (k + 4) → ZMod 2)) a b (c + 3 * 2 ^ k) := by
  have : NeZero k := ⟨by omega⟩
  classical
  rcases gfexno hk with ⟨α, hα0, _, hβ0, _⟩
  let L := GaloisField 2 k
  let W := Fin 4 → ZMod 2
  rcases h4 with ⟨P4, hP4u, hP4pd, hP4z, hP4sz, hP4a, hP4b, hP4c⟩
  have hall5 : ∀ s ∈ P4, s.card = 5 := fun s hs => by
    rcases hP4sz s hs with h3 | h4' | h5
    · exfalso; have : s ∈ P4.filter (fun t => t.card = 3) := mem_filter.2 ⟨hs, h3⟩
      rw [Finset.card_eq_zero.1 hP4a] at this; simp at this
    · exfalso; have : s ∈ P4.filter (fun t => t.card = 4) := mem_filter.2 ⟨hs, h4'⟩
      rw [Finset.card_eq_zero.1 hP4b] at this; simp at this
    · exact h5
  have hP4card : P4.card = 3 := by
    have : P4.filter (fun t => t.card = 5) = P4 :=
      Finset.filter_true_of_mem fun s hs => hall5 s hs
    rwa [← this]
  have h0not4 : ∀ s ∈ P4, (0 : W) ∉ s := fun s hs h0 => by
    have : (0 : W) ∈ univ.erase (0 : W) := hP4u ▸ mem_biUnion.2 ⟨s, hs, h0⟩
    exact (mem_erase.1 this).1 rfl
  have hlift5 : ∀ s ∈ P4, P345 ((univ : Finset L) ×ˢ s) 0 0 (2 ^ k) := by
    intro s hs
    rcases lifiof (hall5 s hs) (hP4z s hs) with
      ⟨t₀, t₁, t₂, t₃, t₄, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, rfl, htz⟩
    let blk : L → Finset (L × W) :=
      fun x => {(x, t₀), (x, t₁), (x, t₂), (α * x, t₃), ((1 + α) * x, t₄)}
    have hpd : (↑(univ : Finset L) : Set L).PairwiseDisjoint blk := by
      intro x₁ _ x₂ _ hne
      refine disjoint_left.2 fun p hp₁ hp₂ => hne ?_
      simp only [blk, mem_insert, mem_singleton] at hp₁ hp₂
      rcases hp₁ with rfl | rfl | rfl | rfl | rfl <;>
        rcases hp₂ with h' | h' | h' | h' | h'
      all_goals
        first
        | exact (Prod.mk.inj h').1
        | exact mul_left_cancel₀ hα0 (Prod.mk.inj h').1
        | exact mul_left_cancel₀ hβ0 (Prod.mk.inj h').1
        | exact absurd (Prod.mk.inj h').2 ‹_›
        | exact absurd (Prod.mk.inj h').2.symm ‹_›
    refine p345_e (p345_bi univ blk
      (fun _ => 0) (fun _ => 0) (fun _ => 1) hpd fun x _ => by
        have hc := camk2 (x₁ := (x, t₀)) (x₂ := (x, t₁)) (x₃ := (x, t₂))
          (x₄ := (α * x, t₃)) (x₅ := ((1 + α) * x, t₄))
          (fun h => h01 (Prod.mk.inj h).2) (fun h => h02 (Prod.mk.inj h).2)
          (fun h => h03 (Prod.mk.inj h).2) (fun h => h04 (Prod.mk.inj h).2)
          (fun h => h12 (Prod.mk.inj h).2) (fun h => h13 (Prod.mk.inj h).2)
          (fun h => h14 (Prod.mk.inj h).2) (fun h => h23 (Prod.mk.inj h).2)
          (fun h => h24 (Prod.mk.inj h).2) (fun h => h34 (Prod.mk.inj h).2)
        refine p345_5 hc.1 (hc.2.trans (Prod.ext ?_ (by simpa [add_assoc] using htz)))
        change x + x + x + α * x + (1 + α) * x = 0
        rw [show x + x + x + α * x + (1 + α) * x = (x + x) + (x + x) + (α * x + α * x) by ring,
          gf2_2 x, gf2_2 (α * x), add_zero, add_zero]) ?_
      (by simp) (by simp) (by have : NeZero k := ⟨by omega⟩; simp [L, card_gf k])
    ext ⟨x, w⟩
    simp only [mem_biUnion, mem_univ, true_and, blk, mem_insert, mem_singleton, mem_product]
    constructor
    · rintro ⟨y, h' | h' | h' | h' | h'⟩ <;> simp [(Prod.mk.inj h').2]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨x, by simp⟩
      · exact ⟨x, by simp⟩
      · exact ⟨x, by simp⟩
      · exact ⟨α⁻¹ * x, Or.inr (Or.inr (Or.inr (Or.inl
          (by simp [← mul_assoc, mul_inv_cancel₀ hα0]))))⟩
      · exact ⟨(1 + α)⁻¹ * x, Or.inr (Or.inr (Or.inr (Or.inr
          (by simp [← mul_assoc, mul_inv_cancel₀ hβ0]))))⟩
  have hH1 : P345 (P4.biUnion fun s => (univ : Finset L) ×ˢ s) 0 0 (3 * 2 ^ k) :=
    p345_e (p345_bi P4 (fun s => (univ : Finset L) ×ˢ s)
      (fun _ => 0) (fun _ => 0) (fun _ => 2 ^ k)
      (fun s₁ h1 s₂ h2 hne => disjoint_left.2 fun p hp₁ hp₂ =>
        disjoint_left.1 (hP4pd h1 h2 hne) (mem_product.1 hp₁).2
          (mem_product.1 hp₂).2) hlift5)
      rfl (by simp) (by simp) (by simp [hP4card])
  let inl0 : L →+ L × W := AddMonoidHom.inl L W
  have hinl0 : Injective inl0 := fun _ _ h' => (Prod.mk.inj h').1
  let emb0 : L ↪ L × W := ⟨inl0, hinl0⟩
  let H0 : Finset (L × W) := (univ.erase (0 : L)).map emb0
  have hH0 : P345 H0 a b c :=
    p345_mh inl0 hinl0 (p345_ez (v2gf k) h)
  have hd : Disjoint H0 (P4.biUnion fun s => (univ : Finset L) ×ˢ s) := by
    refine disjoint_left.2 fun p hp₀ hp₁ => ?_
    rcases Finset.mem_map.1 hp₀ with ⟨x, _, rfl⟩
    rcases mem_biUnion.1 hp₁ with ⟨s, hs, hps⟩
    exact h0not4 s hs (mem_product.1 hps).2
  have hunion : H0 ∪ P4.biUnion (fun s => (univ : Finset L) ×ˢ s) =
      univ.erase (0 : L × W) := by
    ext ⟨x, w⟩
    simp only [mem_union, H0, Finset.mem_map, mem_erase, mem_univ, and_true,
      emb0, Function.Embedding.coeFn_mk, mem_biUnion, mem_product, true_and]
    by_cases hw : w = 0
    · subst hw
      exact ⟨fun h' => h'.elim (fun ⟨y, hy, he⟩ => by simp [(Prod.mk.inj he).1 ▸ hy])
          (fun ⟨s, hs, h0⟩ => (h0not4 s hs h0).elim),
        fun hne => Or.inl ⟨x, fun hx => hne (by simp [hx]), rfl⟩⟩
    · refine ⟨fun _ => fun h0 => hw (Prod.mk.inj h0).2, fun _ => Or.inr ?_⟩
      have : w ∈ P4.biUnion id := by rw [hP4u]; exact mem_erase.2 ⟨hw, mem_univ _⟩
      exact mem_biUnion.1 this
  have htot : P345 (univ.erase (0 : L × W)) a b (c + 3 * 2 ^ k) :=
    p345_e (p345_u hd hH0 hH1) hunion (add_zero a) (add_zero b) rfl
  let e : L × W ≃+ (Fin (k + 4) → ZMod 2) :=
    { toFun := fun p i =>
        if h' : i.1 < k then (v2gf k).symm p.1 ⟨i.1, h'⟩
        else p.2 ⟨i.1 - k, by omega⟩
      invFun := fun f =>
        (v2gf k (fun j => f ⟨j.1, by omega⟩), fun t => f ⟨k + t.1, by omega⟩)
      left_inv := fun ⟨x, w⟩ => Prod.ext (by simp) (funext fun t => by
        have hn : ¬(k + t.1 < k) := by omega
        simp [hn])
      right_inv := fun f => funext fun ⟨i, hi⟩ => by
        by_cases h1 : i < k
        · simp [h1]
        · simp only [h1, ↓reduceDIte]; exact congrArg f (Fin.ext (by dsimp only; omega))
      map_add' := fun p q => funext fun i => by
        by_cases h1 : i.1 < k
        · simp only [Pi.add_apply, h1, ↓reduceDIte]
          exact congrFun (map_add (v2gf k).symm p.1 q.1) _
        · simp only [Pi.add_apply, h1, ↓reduceDIte]; rfl }
  exact p345_ez e htot

private def bitVec5 (m : ℕ) : Fin 5 → ZMod 2 :=
  fun i => if Nat.testBit m i.1 then 1 else 0
private lemma biin {m₁ m₂ : ℕ} (h1 : m₁ < 32) (h2 : m₂ < 32)
    (heq : bitVec5 m₁ = bitVec5 m₂) : m₁ = m₂ := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 5
  · have := congrFun heq ⟨k, hk⟩
    simp only [bitVec5] at this
    cases htb1 : Nat.testBit m₁ k <;> cases htb2 : Nat.testBit m₂ k <;>
      simp [htb1, htb2] at this ⊢
  · have hge : 32 ≤ 2 ^ k :=
      le_trans (show 32 = 2 ^ 5 from rfl).le (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hge),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 hge)]
private lemma biofve (v : Fin 5 → ZMod 2) :
    ∃ m ∈ Finset.Icc 1 31, v ≠ 0 → bitVec5 m = v := by
  let m := (if v 0 = 1 then 1 else 0) + (if v 1 = 1 then 2 else 0) +
    (if v 2 = 1 then 4 else 0) + (if v 3 = 1 then 8 else 0) + (if v 4 = 1 then 16 else 0)
  by_cases hv : v = 0
  · exact ⟨1, by simp, fun h => (h hv).elim⟩
  · refine ⟨m, Finset.mem_Icc.2 ?_, fun _ => funext fun i => ?_⟩
    · refine ⟨Nat.pos_of_ne_zero fun hm0 => hv (funext fun i => ?_), by
        have : (if v 0 = 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have : (if v 1 = 1 then 2 else 0) ≤ 2 := by split_ifs <;> omega
        have : (if v 2 = 1 then 4 else 0) ≤ 4 := by split_ifs <;> omega
        have : (if v 3 = 1 then 8 else 0) ≤ 8 := by split_ifs <;> omega
        have : (if v 4 = 1 then 16 else 0) ≤ 16 := by split_ifs <;> omega
        dsimp only [m]; omega⟩
      by_contra hi; have hi1 := (z2_01 (v i)).resolve_left hi
      fin_cases i <;> (dsimp at hi1; dsimp only [m] at hm0; rw [if_pos hi1] at hm0; omega)
    · have h01 : ∀ x : ZMod 2, ∃ b : ℕ, b ≤ 1 ∧ (if x = 1 then 1 else 0) = b ∧
          (if b = 1 then (1 : ZMod 2) else 0) = x := fun x => by
        rcases z2_01 x with rfl | rfl
        · exact ⟨0, by omega, by simp, by simp⟩
        · exact ⟨1, by omega, by simp, by simp⟩
      rcases h01 (v 0) with ⟨b0, hb0, e0, r0⟩
      rcases h01 (v 1) with ⟨b1, hb1, e1, r1⟩
      rcases h01 (v 2) with ⟨b2, hb2, e2, r2⟩
      rcases h01 (v 3) with ⟨b3, hb3, e3, r3⟩
      rcases h01 (v 4) with ⟨b4, hb4, e4, r4⟩
      have hm : m = b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 := by
        dsimp only [m]
        rw [show (if v 1 = 1 then 2 else 0) = 2 * (if v 1 = 1 then 1 else 0) by split_ifs <;> rfl,
          show (if v 2 = 1 then 4 else 0) = 4 * (if v 2 = 1 then 1 else 0) by split_ifs <;> rfl,
          show (if v 3 = 1 then 8 else 0) = 8 * (if v 3 = 1 then 1 else 0) by split_ifs <;> rfl,
          show (if v 4 = 1 then 16 else 0) = 16 * (if v 4 = 1 then 1 else 0) by split_ifs <;> rfl]
        omega
      have htb : ∀ (n k : ℕ), (if Nat.testBit n k then (1 : ZMod 2) else 0) =
          if (n / 2 ^ k) % 2 = 1 then 1 else 0 := fun n k => by
        induction k generalizing n with
        | zero =>
          rw [Nat.testBit_zero, pow_zero, Nat.div_one]
          by_cases h : n % 2 = 1 <;> simp [h]
        | succ k ihk =>
          rw [Nat.testBit_add_one, ihk (n / 2), Nat.div_div_eq_div_mul, pow_succ']
      dsimp only [bitVec5]; rw [htb]
      fin_cases i
      · dsimp only; rwa [show m / 2 ^ 0 % 2 = b0 by omega]
      · dsimp only; rwa [show m / 2 ^ 1 % 2 = b1 by omega]
      · dsimp only; rwa [show m / 2 ^ 2 % 2 = b2 by omega]
      · dsimp only; rwa [show m / 2 ^ 3 % 2 = b3 by omega]
      · dsimp only; rwa [show m / 2 ^ 4 % 2 = b4 by omega]
private lemma isr5of (LL : List (List (Fin 31))) {a b c : ℕ}
    (hlen : LL.flatten.length = 31) (hcov : covB LL.flatten 31 = true) (hsz : szB LL = true)
    (hxor : LL.all (fun L => L.foldr (fun i acc => (i.1 + 1) ^^^ acc) 0 == 0) = true)
    (ha : (LL.filter (·.length = 3)).length = a)
    (hb : (LL.filter (·.length = 4)).length = b)
    (hc : (LL.filter (·.length = 5)).length = c) :
    P345 (univ.erase (0 : Fin 5 → ZMod 2)) a b c := by
  let f : Fin 31 → Fin 5 → ZMod 2 := fun i => bitVec5 (i.1 + 1)
  have hf : Injective f := fun i j h =>
    Fin.ext (by have := biin (by omega) (by omega) h; omega)
  have hsum_xor : ∀ (L : List (Fin 31)) (k : Fin 5), ((L.map f).sum) k =
        if Nat.testBit (L.foldr (fun i acc => (i.1 + 1) ^^^ acc) 0) k.1 then 1 else 0 := by
    intro L k; induction L with
    | nil => simp
    | cons i M ih =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.foldr_cons, f, bitVec5]
      set acc := M.foldr (fun j a => (j.1 + 1) ^^^ a) 0
      change (if Nat.testBit (i.1 + 1) k.1 then (1 : ZMod 2) else 0) +
          (if Nat.testBit acc k.1 then 1 else 0) =
        if Nat.testBit ((i.1 + 1) ^^^ acc) k.1 then 1 else 0
      rw [Nat.testBit_xor]
      cases Nat.testBit (i.1 + 1) k.1 <;> cases Nat.testBit acc k.1 <;>
        simp [z2_11]
  refine p345_ls f hf LL hlen hcov hsz (fun L hL => funext fun k => by
    rw [hsum_xor, beq_iff_eq.1 (List.all_eq_true.1 hxor L hL)]; simp) ?_ ha hb hc
  ext v; simp only [Finset.mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk,
    mem_erase, and_true, f]
  refine ⟨fun ⟨i, hi⟩ h0 => by
    have := biin (by omega) (by omega : 0 < 32)
      ((hi.trans h0).trans (funext fun k => by simp [bitVec5])); omega, fun hv => ?_⟩
  rcases biofve v with ⟨m, hm, hmv⟩
  rcases Finset.mem_Icc.1 hm with ⟨h1, h2⟩
  exact ⟨⟨m - 1, by omega⟩, by rw [show m - 1 + 1 = m by omega]; exact hmv hv⟩
private lemma isr5sp {a b c : ℕ}
    (h : (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 2 ∧ b = 0 ∧ c = 5) ∨
      (a = 4 ∧ b = 1 ∧ c = 3) ∨ (a = 7 ∧ b = 0 ∧ c = 2)) :
    P345 (univ.erase (0 : Fin 5 → ZMod 2)) a b c := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact isr5of
      [[4, 18, 21], [1, 14, 15, 28], [9, 12, 17, 20], [2, 7, 11, 26, 27],
       [10, 22, 23, 25, 29], [0, 8, 13, 24, 30], [3, 5, 6, 16, 19]] rfl rfl rfl rfl rfl rfl rfl
  · exact isr5of
      [[0, 9, 10], [6, 15, 22], [4, 13, 14, 23, 27], [7, 21, 25, 26, 30],
       [8, 16, 18, 20, 29], [1, 3, 12, 17, 24], [2, 5, 11, 19, 28]] rfl rfl rfl rfl rfl rfl rfl
  · exact isr5of
      [[1, 16, 18], [8, 19, 28], [13, 21, 23], [6, 26, 27], [3, 9, 15, 29],
       [5, 11, 14, 25, 30], [2, 10, 12, 17, 22], [0, 4, 7, 20, 24]] rfl rfl rfl rfl rfl rfl rfl
  · exact isr5of
      [[2, 27, 30], [7, 18, 26], [3, 9, 13], [11, 20, 24], [1, 12, 14],
       [5, 15, 21], [4, 17, 22], [6, 16, 19, 23, 25], [0, 8, 10, 28, 29]]
      rfl rfl rfl rfl rfl rfl rfl
private lemma isbatw :
    P345 (univ.erase (0 : Fin 2 → ZMod 2)) 1 0 0 := by
  have hc := camk (x₁ := (![0, 1] : Fin 2 → ZMod 2)) (x₂ := ![1, 0]) (x₃ := ![1, 1])
    (fun h => zero_ne_one (congrFun h 0)) (fun h => zero_ne_one (congrFun h 0))
    (fun h => zero_ne_one (congrFun h 1))
  refine p345_e (p345_3 hc.1 (hc.2.trans (funext fun i => by
    fin_cases i <;> simp [z2_11]))) ?_ rfl rfl rfl
  ext x
  have hx : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
  rw [hx]
  rcases z2_01 (x 0) with h0 | h0 <;>
    rcases z2_01 (x 1) with h1 | h1 <;> rw [h0, h1]
  · have h00 : (![0, 0] : Fin 2 → ZMod 2) = 0 := funext fun i => by fin_cases i <;> rfl
    refine iff_of_false (fun hm => ?_) (fun h => (mem_erase.1 h).1 h00)
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h | h
    · exact zero_ne_one (congrFun h 1)
    · exact zero_ne_one (congrFun h 0)
    · exact zero_ne_one (congrFun h 0)
  · exact iff_of_true (by simp) (mem_erase.2
      ⟨fun h => one_ne_zero (congrFun h 1), mem_univ _⟩)
  · exact iff_of_true (by simp) (mem_erase.2
      ⟨fun h => one_ne_zero (congrFun h 0), mem_univ _⟩)
  · exact iff_of_true (by simp) (mem_erase.2
      ⟨fun h => one_ne_zero (congrFun h 0), mem_univ _⟩)
private lemma isbath :
    P345 (univ.erase (0 : Fin 3 → ZMod 2)) 1 1 0 := by
  let S3 : Finset (Fin 3 → ZMod 2) := {![0, 0, 1], ![0, 1, 0], ![0, 1, 1]}
  let S4 : Finset (Fin 3 → ZMod 2) := {![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]}
  have hne : ∀ (u v : Fin 3 → ZMod 2) (i : Fin 3), u i ≠ v i → u ≠ v :=
    fun _ _ i h he => h (congrFun he i)
  have hc3 := camk (x₁ := (![0, 0, 1] : Fin 3 → ZMod 2)) (x₂ := ![0, 1, 0]) (x₃ := ![0, 1, 1])
    (hne _ _ 1 (by simp)) (hne _ _ 1 (by simp)) (hne _ _ 2 (by simp))
  have hc4 := camk1 (x₁ := (![1, 0, 0] : Fin 3 → ZMod 2)) (x₂ := ![1, 0, 1])
    (x₃ := ![1, 1, 0]) (x₄ := ![1, 1, 1])
    (hne _ _ 2 (by simp)) (hne _ _ 1 (by simp)) (hne _ _ 1 (by simp))
    (hne _ _ 1 (by simp)) (hne _ _ 1 (by simp)) (hne _ _ 2 (by simp))
  have hd : Disjoint S3 S4 := disjoint_left.2 fun x hx₃ hx₄ => by
    have e0 : x 0 = 0 := by
      simp only [S3, mem_insert, mem_singleton] at hx₃
      rcases hx₃ with rfl | rfl | rfl <;> rfl
    have e1 : x 0 = 1 := by
      simp only [S4, mem_insert, mem_singleton] at hx₄
      rcases hx₄ with rfl | rfl | rfl | rfl <;> rfl
    exact zero_ne_one (e0.symm.trans e1)
  refine p345_e (p345_u hd
    (p345_3 hc3.1 (hc3.2.trans (funext fun i => by
      fin_cases i <;> simp [z2_11])))
    (p345_4 hc4.1 (hc4.2.trans (funext fun i => by
      fin_cases i <;> simp [z2_11])))) ?_ rfl rfl rfl
  ext x
  simp only [mem_union, S3, S4, mem_insert, mem_singleton, mem_erase, mem_univ, and_true]
  rcases z2_01 (x 0) with h0 | h0 <;>
    rcases z2_01 (x 1) with h1 | h1 <;>
    rcases z2_01 (x 2) with h2 | h2
  all_goals
    have hx : x = ![x 0, x 1, x 2] := funext fun i => by fin_cases i <;> rfl
    rw [hx, h0, h1, h2]
    constructor
    · intro h' he
      have hbad : ∀ v : Fin 3 → ZMod 2, 0 = v → v 0 = 1 ∨ v 1 = 1 ∨ v 2 = 1 → False := by
        rintro v hv (h | h | h)
        · exact zero_ne_one ((congrFun hv 0).trans h)
        · exact zero_ne_one ((congrFun hv 1).trans h)
        · exact zero_ne_one ((congrFun hv 2).trans h)
      rcases h' with (h' | h' | h') | (h' | h' | h' | h') <;>
        exact hbad _ (he.symm.trans h') (by simp)
    · intro hne'
      first
      | (simp; done)
      | exact (hne' (funext fun i => by fin_cases i <;> rfl)).elim
private lemma f2wiex {M a b c : ℕ} (hM : M = 4 ∨ 6 ≤ M)
    (hsum : 3 * a + 4 * b + 5 * c = 16 * M - 1)
    (ha : a < 4 * M) (hb : b < 2 * M) (hc : c < 3 * M)
    (hncoset : let k3 := min (min a b) (min c M)
      k3 + (a - k3) / 4 + (b - k3) / 3 < M) :
    ∃ s3 x1 x2 x3 y1 y2 B z1 : ℕ, s3 ≤ 1 ∧
      3 * (s3 + x1 + x2 + x3 + 2 * y1 + 2 * y2) + 4 * B + 5 * z1 = 4 * M - 1 ∧
      a = (1 - s3) + 4 * x1 + x3 + 3 * y1 ∧ b = 3 * x2 + x3 + y2 + 4 * B ∧
      c = 3 * s3 + x3 + 3 * y1 + 4 * y2 + 4 * z1 := by
  dsimp only at hncoset
  have hmk : ∀ s3 x3 y2 : ℕ, s3 ≤ 1 → x3 + y2 = b →
      1 - s3 + x3 ≤ a → 3 * ((3 * (a - (1 - s3) - x3)) % 4) ≤ a - (1 - s3) - x3 →
      3 * s3 + x3 + 3 * ((3 * (a - (1 - s3) - x3)) % 4) + 4 * y2 ≤ c →
      ∃ s3' x1 x2 x3' y1 y2' B z1 : ℕ, s3' ≤ 1 ∧
        3 * (s3' + x1 + x2 + x3' + 2 * y1 + 2 * y2') + 4 * B + 5 * z1 = 4 * M - 1 ∧
        a = (1 - s3') + 4 * x1 + x3' + 3 * y1 ∧ b = 3 * x2 + x3' + y2' + 4 * B ∧
        c = 3 * s3' + x3' + 3 * y1 + 4 * y2' + 4 * z1 := by
    intro s3 x3 y2 hs3 hxy ha1 ha2 hc1
    clear hncoset hM ha hb hc
    set ra := a - (1 - s3) - x3
    set y1 := (3 * ra) % 4
    have hx1 : a = (1 - s3) + 4 * ((ra - 3 * y1) / 4) + x3 + 3 * y1 := by
      have : (ra - 3 * y1) % 4 = 0 := by omega
      clear_value y1; omega
    set x1 := (ra - 3 * y1) / 4
    clear_value x1 y1 ra
    set d0 := 3 * s3 + x3 + 3 * y1 + 4 * y2
    have hz1 : c = d0 + 4 * ((c - d0) / 4) := by omega
    set z1 := (c - d0) / 4; clear_value z1
    exact ⟨s3, x1, 0, x3, y1, y2, 0, z1, hs3, by omega, hx1, by omega, hz1⟩
  by_cases ha0 : a = 0
  · clear hncoset hmk; subst ha0
    set y2 := b % 3; set x2 := b / 3
    have hb' : b = 3 * x2 + y2 ∧ y2 ≤ 2 := by omega
    clear_value x2 y2
    have hz' : c = 3 + 4 * y2 + 4 * ((c - 3 - 4 * y2) / 4) := by omega
    set z1 := (c - 3 - 4 * y2) / 4; clear_value z1
    exact ⟨1, 0, x2, 0, 0, y2, 0, z1, le_rfl, by omega, rfl, by omega, by omega⟩
  by_cases hb3 : 3 ≤ b
  · clear hmk
    have hc_lo : a ≤ 4 * M - 1 - 3 * min a (min b M) := by
      set k3 := min (min a b) (min c M)
      have hnc : k3 + (a - k3) / 4 + (b - k3) / 3 < M := hncoset
      clear hncoset
      by_cases hkc : k3 = c
      · clear_value k3; subst hkc; omega
      · have hk3 : k3 = min a (min b M) := by omega
        clear_value k3; rw [← hk3]; omega
    clear hncoset
    set x3 := (a - 1) % 4; set x1 := (a - 1) / 4
    have hx3 : x3 ≤ 3 ∧ a = 1 + 4 * x1 + x3 := by omega
    clear_value x1 x3
    set B0 := (b - x3) % 3
    have hB0 : B0 ≤ 2 ∧ x3 + B0 ≤ b ∧ (b - x3 - B0) % 3 = 0 := by omega
    clear_value B0
    by_cases hB : x3 + 4 * B0 ≤ b
    · have hb' : b = 3 * ((b - x3 - 4 * B0) / 3) + x3 + 4 * B0 := by omega
      set x2 := (b - x3 - 4 * B0) / 3; clear_value x2
      have hc' : c = x3 + 4 * ((c - x3) / 4) := by omega
      set z1 := (c - x3) / 4; clear_value z1
      exact ⟨0, x1, x2, x3, 0, 0, B0, z1, by omega, by omega, hx3.2, by omega, by omega⟩
    · have hc_ge : x3 + 4 * B0 ≤ c := by
        have hmab : min a (min b M) = min a b := by omega
        rw [hmab] at hc_lo; clear hmab; omega
      have hb' : b = 3 * ((b - x3 - B0) / 3) + x3 + B0 := by omega
      set x2 := (b - x3 - B0) / 3; clear_value x2; clear hc_lo hB
      have hc' : c = x3 + 4 * B0 + 4 * ((c - (x3 + 4 * B0)) / 4) := by omega
      set z1 := (c - (x3 + 4 * B0)) / 4; clear_value z1
      exact ⟨0, x1, x2, x3, 0, B0, 0, z1, by omega, by omega, hx3.2, by omega, by omega⟩
  have hc3 : 3 ≤ c ∧ min (min a b) (min c M) = min a b := by omega
  by_cases hdef : b + 1 ≤ a ∧ a - b ≠ 2 ∧ a - b ≠ 3 ∧ a - b ≠ 6
  · have hbt : b + (a - b) / 4 ≤ M - 1 := by
      have : min (min a b) (min c M) = b := by omega
      rw [this] at hncoset; omega
    clear hncoset hc3
    have hra : 3 * ((3 * (a - 1 - b)) % 4) ≤ a - 1 - b := by
      have : a - 1 - b = 0 ∨ a - 1 - b = 3 ∨ a - 1 - b = 4 ∨ 6 ≤ a - 1 - b := by omega
      omega
    have hcge : b + 3 * ((3 * (a - 1 - b)) % 4) ≤ c := by
      have hsub : a - 1 - b = a - b - 1 := by omega
      set y1 := (3 * (a - 1 - b)) % 4
      set u := (a - b) % 4
      have hu : u = 0 ∧ y1 = 1 ∨ u = 1 ∧ y1 = 0 ∨ u = 2 ∧ y1 = 3 ∨ u = 3 ∧ y1 = 2 := by
        have h1 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
        rcases h1 with h1 | h1 | h1 | h1
        · left; refine ⟨h1, ?_⟩; change (3 * (a - 1 - b)) % 4 = 1; omega
        · right; left; refine ⟨h1, ?_⟩; change (3 * (a - 1 - b)) % 4 = 0; omega
        · right; right; left; refine ⟨h1, ?_⟩; change (3 * (a - 1 - b)) % 4 = 3; omega
        · right; right; right; refine ⟨h1, ?_⟩; change (3 * (a - 1 - b)) % 4 = 2; omega
      have ha_ub : a ≤ 4 * M - 4 - 3 * b + u := by clear_value y1; omega
      have hum : (a - b) % 4 = u := rfl
      clear_value u y1; clear hbt hsub; change b + 3 * y1 ≤ c
      rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (rcases hM with rfl | hM6 <;> omega)
    exact hmk 0 b 0 (by omega) rfl (by omega) (by simpa using hra) (by simpa using hcge)
  · clear hncoset hc3
    have hlow : 8 ≤ 3 * a + 4 * b := by omega
    by_cases h1 : a - b = 0 ∧ b ≤ a ∨ a - b = 3 ∨ a - b = 6
    · exact hmk 1 b 0 le_rfl (by omega) (by omega) (by omega) (by omega)
    · by_cases h2 : b = 2
      · exact hmk 0 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact hmk 1 0 1 le_rfl (by omega) (by omega) (by omega) (by omega)
private lemma isf2ca {r' a b c : ℕ} (hr' : 4 ≤ r')
    (hsum : 3 * a + 4 * b + 5 * c = 2 ^ (r' + 2) - 1)
    (hb : b < 2 * 2 ^ (r' - 2)) (hc : c < 3 * 2 ^ (r' - 2))
    (hnc : let k3 := min (min a b) (min c (2 ^ (r' - 2)))
      k3 + (a - k3) / 4 + (b - k3) / 3 < 2 ^ (r' - 2))
    (ih : ∀ a' b' c' : ℕ, 3 * a' + 4 * b' + 5 * c' = 2 ^ r' - 1 →
      P345 (univ.erase (0 : Fin r' → ZMod 2)) a' b' c') :
    P345 (univ.erase (0 : Fin (r' + 2) → ZMod 2)) a b c := by
  set M := 2 ^ (r' - 2)
  have hM46 : M = 4 ∨ 6 ≤ M := by
    by_cases h4 : r' = 4
    · left; subst h4; rfl
    · right; have : 2 ^ 3 ≤ 2 ^ (r' - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [M]; omega
  have h4M : 2 ^ r' = 4 * M := by
    rw [show r' = (r' - 2) + 2 by omega, pow_add]; dsimp only [M]; ring
  have h16M : 2 ^ (r' + 2) = 16 * M := by rw [pow_add, h4M]; ring
  have ha : a < 4 * M := by dsimp only at hnc; omega
  rcases f2wiex hM46 (by omega) ha hb hc hnc with
    ⟨s3, x1, x2, x3, y1, y2, B, z1, hs3, hs', ha', hb', hc'⟩
  exact p345_e (isf2li hs3 (ih _ _ _ (by omega))) rfl ha'.symm hb'.symm hc'.symm
private lemma isuner :
    ∀ (r : ℕ), 2 ≤ r → ∀ {a b c : ℕ}, 3 * a + 4 * b + 5 * c = 2 ^ r - 1 →
      P345 (univ.erase (0 : Fin r → ZMod 2)) a b c := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr a b c hsum
    by_cases hr2 : r = 2
    · subst hr2
      obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 0 ∧ c = 0 := by omega
      exact isbatw
    by_cases hr3 : r = 3
    · subst hr3
      obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 0 := by omega
      exact isbath
    by_cases hr4 : r = 4
    · subst hr4
      have h2 := isbatw
      have h15 : 3 * a + 4 * b + 5 * c = 15 := hsum
      have ha5 : a ≤ 5 := by omega
      have hcases : (a = 0 ∧ b = 0 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 1) ∨
          (a = 1 ∧ b = 3 ∧ c = 0) ∨ (a = 5 ∧ b = 0 ∧ c = 0) := by
        interval_cases a <;> omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact p345_e (isf2li (s3 := 1) (x1 := 0) (x2 := 0) (x3 := 0)
          (y1 := 0) (y2 := 0) (B := 0) (z1 := 0) le_rfl (by simpa using h2))
          rfl (by omega) (by omega) (by omega)
      · exact p345_e (isf2li (s3 := 0) (x1 := 0) (x2 := 0) (x3 := 1)
          (y1 := 0) (y2 := 0) (B := 0) (z1 := 0) (by omega) (by simpa using h2))
          rfl (by omega) (by omega) (by omega)
      · exact p345_e (ispeP1 (m := 3) (by omega) isbath)
          rfl rfl (by omega) rfl
      · exact p345_e (isf2li (s3 := 0) (x1 := 1) (x2 := 0) (x3 := 0)
          (y1 := 0) (y2 := 0) (B := 0) (z1 := 0) (by omega) (by simpa using h2))
          rfl (by omega) (by omega) (by omega)
    by_cases hP1 : 2 ^ (r - 3) ≤ b
    · have hpow : 2 ^ r = 2 * 2 ^ (r - 1) ∧ 2 ^ (r - 1) = 4 * 2 ^ (r - 3) := by
        refine ⟨?_, ?_⟩
        · conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
          ring
        · rw [show r - 1 = (r - 3) + 2 by omega, pow_add]; ring
      have hrec := ih (r - 1) (by omega) (by omega) (a := a) (b := b - 2 ^ (r - 3)) (c := c)
        (by omega)
      have hstep := ispeP1 (m := r - 1) (by omega) hrec
      have hr1 : r - 1 + 1 = r := by omega
      have hr3 : r - 1 - 2 = r - 3 := by omega
      rw [hr3] at hstep
      rcases r with _ | r'
      · omega
      · exact p345_e hstep rfl rfl (by omega) rfl
    let M := 2 ^ (r - 4)
    have hMpos : 1 ≤ M := Nat.one_le_two_pow
    have hpowM : 2 ^ r = 16 * M ∧ 2 ^ (r - 2) = 4 * M ∧ 2 ^ (r - 3) = 2 * M := by
      refine ⟨?_, ?_, ?_⟩
      · rw [show r = (r - 4) + 4 by omega, pow_add]; ring
      · rw [show r - 2 = (r - 4) + 2 by omega, pow_add]; ring
      · rw [show r - 3 = (r - 4) + 1 by omega, pow_add]; ring
    by_cases hcos :
        let k3 := min (min a b) (min c M)
        M ≤ k3 + (a - k3) / 4 + (b - k3) / 3
    · dsimp only at hcos
      set k3 := min (min a b) (min c M)
      have hk3b : k3 ≤ a ∧ k3 ≤ b ∧ k3 ≤ c ∧ k3 ≤ M := by omega
      clear_value k3
      set k1 := min ((a - k3) / 4) (M - k3)
      have hk1b : 4 * k1 + k3 ≤ a ∧ k1 ≤ M - k3 ∧ 3 * (M - k3 - k1) + k3 ≤ b := by omega
      clear_value k1
      let k2 := M - k3 - k1
      have hkM : k1 + k2 + k3 = M := by omega
      have hrec := ih (r - 2) (by omega) (by omega)
        (a := a - 4 * k1 - k3) (b := b - 3 * k2 - k3) (c := c - k3) (by omega)
      rcases r with _ | _ | r'
      · omega
      · omega
      · exact p345_e
          (ispeP2 (k := r') (k1 := k1) (k2 := k2) (k3 := k3) (by omega) hkM hrec)
          rfl (by omega) (by omega) (by omega)
    by_cases hr5 : r = 5
    · subst hr5
      have h31 : 3 * a + 4 * b + 5 * c = 31 := hsum
      have hM2 : M = 2 := rfl
      have hb4 : b < 4 := by omega
      have hnc2 : min (min a b) (min c 2) +
          (a - min (min a b) (min c 2)) / 4 + (b - min (min a b) (min c 2)) / 3 < 2 := by
        dsimp only at hcos; rw [hM2] at hcos; exact Nat.lt_of_not_ge hcos
      clear hcos hP1 hpowM hMpos hsum hM2
      rcases (by clear ih hnc2; omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl
      · rcases (by clear ih hnc2; omega : a = 2 ∧ c = 5 ∨ a = 7 ∧ c = 2) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact isr5sp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · exact isr5sp (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
      · rcases (by clear ih hnc2; omega : a = 4 ∧ c = 3 ∨ a = 9 ∧ c = 0) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact isr5sp (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        · exact absurd hnc2 (by simp)
      · rcases (by clear ih hnc2; omega : a = 1 ∧ c = 4 ∨ a = 6 ∧ c = 1) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact isr5sp (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact absurd hnc2 (by simp)
      · obtain ⟨rfl, rfl⟩ : a = 3 ∧ c = 2 := by clear ih hnc2; omega
        exact absurd hnc2 (by simp)
    by_cases hP3 : 3 * M ≤ c
    · have h4_003 : P345 (univ.erase (0 : Fin 4 → ZMod 2)) 0 0 3 :=
        ih 4 (by omega) (by omega) (by omega)
      have hrec := ih (r - 4) (by omega) (by omega) (a := a) (b := b) (c := c - 3 * M) (by omega)
      rcases r with _ | _ | _ | _ | r'
      · omega
      · omega
      · omega
      · omega
      · exact p345_e (ispeP3 (k := r') (by omega) h4_003 hrec)
          rfl rfl rfl (by change c - 3 * M + 3 * M = c; omega)
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
      have hMr : M = 2 ^ (r' - 2) := congrArg (2 ^ ·) (by omega)
      exact isf2ca (by omega) hsum (hMr ▸ Nat.lt_of_not_ge (by omega))
        (hMr ▸ Nat.lt_of_not_ge hP3) (hMr ▸ Nat.lt_of_not_ge hcos)
        fun a' b' c' hs' => ih r' (by omega) (by omega) hs'
private def sp10 : (n : ℕ) → List ℕ
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => [3]
  | 4 => [4]
  | 5 => [5]
  | n + 6 => 3 :: sp10 (n + 3)
private lemma spsp : ∀ n : ℕ, 3 ≤ n →
    sp10 n = (sp10 n) ∧ (sp10 n).sum = n ∧
      ∀ x ∈ sp10 n, x = 3 ∨ x = 4 ∨ x = 5 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    match n with
    | 3 => simp [sp10]
    | 4 => simp [sp10]
    | 5 => simp [sp10]
    | m + 6 =>
      rcases ih (m + 3) (by omega) (by omega) with ⟨_, hs, hm⟩
      refine ⟨rfl, by simp [sp10, hs]; omega, fun x hx => ?_⟩
      simp only [sp10, List.mem_cons] at hx
      exact hx.elim Or.inl (hm x)
private lemma re34 {V : Type*} [AddCommGroup V] [DecidableEq V]
    {t : ℕ} (sz : Fin t → ℕ) (hsz : ∀ i, 3 ≤ sz i) :
    ∀ {U : Finset V}, (∃ a b c, P345 U a b c ∧
        a = ∑ i : Fin t, ((sp10 (sz i)).filter (· = 3)).length ∧
        b = ∑ i : Fin t, ((sp10 (sz i)).filter (· = 4)).length ∧
        c = ∑ i : Fin t, ((sp10 (sz i)).filter (· = 5)).length) →
      ∃ B : Fin t → Finset V, (∀ i, (B i).card = sz i ∧ ∑ x ∈ B i, x = 0) ∧
        Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        univ.biUnion B = U := by
  have peel_list : ∀ (L : List ℕ), (∀ x ∈ L, x = 3 ∨ x = 4 ∨ x = 5) →
      ∀ (P : Finset (Finset V)), (P : Set (Finset V)).PairwiseDisjoint id →
        (∀ s ∈ P, ∑ x ∈ s, x = 0) →
        (L.filter (· = 3)).length ≤ (P.filter fun s => s.card = 3).card →
        (L.filter (· = 4)).length ≤ (P.filter fun s => s.card = 4).card →
        (L.filter (· = 5)).length ≤ (P.filter fun s => s.card = 5).card →
        ∃ Q ⊆ P, (Q.biUnion id).card = L.sum ∧ ∑ x ∈ Q.biUnion id, x = 0 ∧
          ((P \ Q).filter fun s => s.card = 3).card =
            (P.filter fun s => s.card = 3).card - (L.filter (· = 3)).length ∧
          ((P \ Q).filter fun s => s.card = 4).card =
            (P.filter fun s => s.card = 4).card - (L.filter (· = 4)).length ∧
          ((P \ Q).filter fun s => s.card = 5).card =
            (P.filter fun s => s.card = 5).card - (L.filter (· = 5)).length := by
    intro L hL
    induction L with
    | nil =>
      intro P _ _ _ _ _
      exact ⟨∅, Finset.empty_subset P, by simp, by simp, by simp, by simp, by simp⟩
    | cons d L ih =>
      intro P hpd hz h3 h4 h5
      have hd := hL d List.mem_cons_self
      have hpos : 0 < (P.filter fun s => s.card = d).card := by
        rcases hd with rfl | rfl | rfl
        · simp at h3; omega
        · simp at h4; omega
        · simp at h5; omega
      rcases Finset.card_pos.1 hpos with ⟨s₀, hs₀⟩
      have hs₀P : s₀ ∈ P := (mem_filter.1 hs₀).1
      have hs₀c : s₀.card = d := (mem_filter.1 hs₀).2
      let P' := P.erase s₀
      have hf_erase : ∀ k : ℕ, (P'.filter fun s => s.card = k).card =
          (P.filter fun s => s.card = k).card - (if d = k then 1 else 0) := fun k => by
        by_cases hdk : d = k
        · subst hdk
          have : P'.filter (fun s => s.card = d) = (P.filter fun s => s.card = d).erase s₀ :=
            Finset.filter_erase _ _ _
          rw [this, card_erase_of_mem hs₀]; simp
        · have : P'.filter (fun s => s.card = k) = P.filter fun s => s.card = k := by
            ext s; simp only [P', mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
              fun ⟨h1, h2⟩ => ⟨⟨fun he => hdk (hs₀c.symm.trans (he ▸ h2)), h1⟩, h2⟩⟩
          simp [this, hdk]
      rcases ih (fun x hx => hL x (List.mem_cons_of_mem d hx)) P'
        (hpd.subset (Finset.erase_subset s₀ P))
        (fun s hs => hz s (Finset.erase_subset s₀ P hs))
        (by rw [hf_erase 3]; rcases hd with rfl | rfl | rfl <;> simp at h3 ⊢ <;> omega)
        (by rw [hf_erase 4]; rcases hd with rfl | rfl | rfl <;> simp at h4 ⊢ <;> omega)
        (by rw [hf_erase 5]; rcases hd with rfl | rfl | rfl <;> simp at h5 ⊢ <;> omega)
        with ⟨Q, hQP', hQc, hQz, hr3, hr4, hr5⟩
      have hs₀Q : s₀ ∉ Q := fun h => (mem_erase.1 (hQP' h)).1 rfl
      have hdisj : Disjoint s₀ (Q.biUnion id) :=
        dj_biR fun s hs =>
          hpd hs₀P (Finset.erase_subset s₀ P (hQP' hs)) (fun he => hs₀Q (he ▸ hs))
      have hsdiff : P \ insert s₀ Q = P' \ Q := by
        ext s; simp [P', Finset.mem_sdiff, mem_erase, mem_insert]; tauto
      refine ⟨insert s₀ Q, Finset.insert_subset_iff.2
        ⟨hs₀P, hQP'.trans (Finset.erase_subset s₀ P)⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.biUnion_insert, id_eq, Finset.card_union_of_disjoint hdisj, hs₀c, hQc,
          List.sum_cons]
      · rw [Finset.biUnion_insert, id_eq, Finset.sum_union hdisj, hz s₀ hs₀P, hQz, add_zero]
      · rw [hsdiff, hr3, hf_erase 3]
        rcases hd with rfl | rfl | rfl
        · simp; omega
        · simp
        · simp
      · rw [hsdiff, hr4, hf_erase 4]
        rcases hd with rfl | rfl | rfl
        · simp
        · simp; omega
        · simp
      · rw [hsdiff, hr5, hf_erase 5]
        rcases hd with rfl | rfl | rfl
        · simp
        · simp
        · simp; omega
  induction t with
  | zero =>
    rintro U ⟨a, b, c, ⟨P, hu, _, _, hPsz, ha, hb, hc⟩, rfl, rfl, rfl⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at ha hb hc
    have hP0 : P = ∅ := Finset.eq_empty_of_forall_notMem fun s hs => by
      rcases hPsz s hs with h3 | h4 | h5
      · exact Finset.notMem_empty s (Finset.card_eq_zero.1 ha ▸ mem_filter.2 ⟨hs, h3⟩)
      · exact Finset.notMem_empty s (Finset.card_eq_zero.1 hb ▸ mem_filter.2 ⟨hs, h4⟩)
      · exact Finset.notMem_empty s (Finset.card_eq_zero.1 hc ▸ mem_filter.2 ⟨hs, h5⟩)
    rw [hP0, Finset.biUnion_empty] at hu
    subst hu
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | succ t ih =>
    rintro U ⟨a, b, c, ⟨P, hu, hpd, hz, hPsz, ha, hb, hc⟩, hae, hbe, hce⟩
    have hsp0 := spsp (sz 0) (hsz 0)
    rw [Fin.sum_univ_succ] at hae hbe hce
    rcases peel_list (sp10 (sz 0)) hsp0.2.2 P hpd hz
      (by omega) (by omega) (by omega) with ⟨Q, hQP, hQc, hQz, hr3, hr4, hr5⟩
    let P' := P \ Q
    have hdisj_U : Disjoint (Q.biUnion id) (P'.biUnion id) :=
      dj_biL fun s₁ h1 => dj_biR fun s₂ h2 =>
        hpd (hQP h1) (Finset.mem_sdiff.1 h2).1
          (fun he => (Finset.mem_sdiff.1 h2).2 (he ▸ h1))
    have hP'part : P345 (P'.biUnion id)
        (∑ i : Fin t, ((sp10 (sz i.succ)).filter (· = 3)).length)
        (∑ i : Fin t, ((sp10 (sz i.succ)).filter (· = 4)).length)
        (∑ i : Fin t, ((sp10 (sz i.succ)).filter (· = 5)).length) :=
      ⟨P', rfl, hpd.subset Finset.sdiff_subset, fun s hs => hz s (Finset.sdiff_subset hs),
        fun s hs => hPsz s (Finset.sdiff_subset hs),
        by rw [hr3]; omega, by rw [hr4]; omega, by rw [hr5]; omega⟩
    rcases ih (fun i => sz i.succ) (fun i => hsz i.succ) ⟨_, _, _, hP'part, rfl, rfl, rfl⟩ with
      ⟨B', hB', hpdB', huB'⟩
    let B : Fin (t + 1) → Finset V := Fin.cases (Q.biUnion id) B'
    refine ⟨B, fun i => Fin.cases ⟨hQc.trans hsp0.2.1, hQz⟩ hB' i, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => (h rfl).elim) (fun j' _ => ?_) j
        exact Finset.disjoint_of_subset_right
          (huB' ▸ Finset.subset_biUnion_of_mem B' (mem_univ j')) hdisj_U
      · refine Fin.cases (fun _ => ?_) (fun j' h => hpdB' fun he => h (congrArg Fin.succ he)) j
        exact (Finset.disjoint_of_subset_right
          (huB' ▸ Finset.subset_biUnion_of_mem B' (mem_univ i')) hdisj_U).symm
    · have : univ.biUnion B = Q.biUnion id ∪ univ.biUnion B' := by
        ext x; simp [Fin.exists_fin_succ, B]
      rw [this, huB', ← bi_un, Finset.union_sdiff_of_subset hQP, hu]
private lemma suunf2 {r : ℕ} (hr : 2 ≤ r) :
    ∑ x : Fin r → ZMod 2, x = 0 := by
  ext i; rw [Finset.sum_apply, Pi.zero_apply]
  let j : Fin r := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := fun h => by
    have hv := congrArg Fin.val h
    by_cases h0 : i.1 = 0
    · simp only [j, h0, ↓reduceIte] at hv; omega
    · simp only [j, h0, ↓reduceIte] at hv
  let S0 : Finset (Fin r → ZMod 2) := univ.filter fun x => x j = 0
  let S1 : Finset (Fin r → ZMod 2) := univ.filter fun x => x j ≠ 0
  have hun : S0 ∪ S1 = univ := Finset.filter_union_filter_not_eq _ _
  have hdj : Disjoint S0 S1 := Finset.disjoint_filter_filter_not _ _ _
  have heq : ∑ x ∈ S1, x i = ∑ x ∈ S0, x i :=
    (sum_bij (fun (x : Fin r → ZMod 2) _ => x + Pi.single j 1)
      (fun x hx => mem_filter.2 ⟨mem_univ _, by
        simp [(mem_filter.1 hx).2]⟩)
      (fun _ _ _ _ h => add_right_cancel h)
      (fun y hy => ⟨y + Pi.single j 1, mem_filter.2 ⟨mem_univ _, by
        rcases z2_01 (y j) with h0 | h1
        · exact ((mem_filter.1 hy).2 h0).elim
        · simp [h1, z2_11]⟩, funext fun t => by simp [add_assoc, z2_2]⟩)
      (fun x _ => by simp [Pi.single_eq_of_ne hij])).symm
  rw [← hun, Finset.sum_union hdj, heq, z2_2]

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
  have hpart : ∀ {t : ℕ} (sz : Fin t → ℕ), (∀ i, 3 ≤ sz i) → ∑ i : Fin t, sz i = 2 ^ r - 1 →
      ∃ B : Fin t → Finset (Fin r → ZMod 2),
        (∀ i, (B i).card = sz i ∧ (0 : Fin r → ZMod 2) ∉ B i ∧ ∑ x ∈ B i, x = 0) ∧
        Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        univ.biUnion B = univ.erase 0 := by
    intro t sz hsz hsum
    have hLsum : ∀ L : List ℕ, (∀ x ∈ L, x = 3 ∨ x = 4 ∨ x = 5) →
        3 * (L.filter (· = 3)).length + 4 * (L.filter (· = 4)).length +
          5 * (L.filter (· = 5)).length = L.sum := by
      intro L hL; induction L with
      | nil => simp
      | cons d L ih =>
        have ih' := ih (fun x hx => hL x (List.mem_cons_of_mem d hx))
        rcases hL d List.mem_cons_self with rfl | rfl | rfl <;>
          simp only [List.filter_cons, List.sum_cons] <;>
          simp at * <;> omega
    let a := ∑ i : Fin t, ((sp10 (sz i)).filter (· = 3)).length
    let b := ∑ i : Fin t, ((sp10 (sz i)).filter (· = 4)).length
    let c := ∑ i : Fin t, ((sp10 (sz i)).filter (· = 5)).length
    have habc : 3 * a + 4 * b + 5 * c = 2 ^ r - 1 := by
      simp only [a, b, c, mul_sum, ← sum_add_distrib]
      rw [← hsum]
      refine sum_congr rfl fun i _ => ?_
      have hsp := spsp (sz i) (hsz i)
      exact (hLsum _ hsp.2.2).trans hsp.2.1
    rcases re34 sz hsz
      ⟨a, b, c, isuner r hr habc, rfl, rfl, rfl⟩ with ⟨B, hB, hpd, hu⟩
    refine ⟨B, fun i => ⟨(hB i).1, fun h0 => ?_, (hB i).2⟩, hpd, hu⟩
    have : (0 : Fin r → ZMod 2) ∈ univ.erase 0 :=
      hu ▸ mem_biUnion.2 ⟨i, mem_univ i, h0⟩
    exact (mem_erase.1 this).1 rfl
  refine ⟨hpart, fun {s m} hs _ => ⟨?_, ?_⟩⟩
  · rintro ⟨B, hB, hpd⟩
    let U := univ.biUnion B
    have hUsub : U ⊆ univ.erase 0 :=
      Finset.biUnion_subset.2 fun j _ x hx =>
        mem_erase.2 ⟨fun h0 => (hB j).2.1 (h0 ▸ hx), mem_univ x⟩
    have hUcard : U.card = s * m := by
      rw [Finset.card_biUnion fun i _ j _ hij => hpd hij]
      simp [(hB _).1, mul_comm]
    have hEcard : (univ.erase (0 : Fin r → ZMod 2)).card = 2 ^ r - 1 := by
      simp
    have hle : s * m ≤ 2 ^ r - 1 := hUcard ▸ hEcard ▸ card_le_card hUsub
    let R := univ.erase (0 : Fin r → ZMod 2) \ U
    have hRcard : R.card = 2 ^ r - 1 - s * m := by
      rw [Finset.card_sdiff_of_subset hUsub, hEcard, hUcard]
    have hRsum : ∑ x ∈ R, x = 0 := by
      have hUsum : ∑ x ∈ U, x = 0 := by
        rw [Finset.sum_biUnion fun i _ j _ hij => hpd hij]
        exact sum_eq_zero fun j _ => (hB j).2.2
      have hEsum : ∑ x ∈ univ.erase (0 : Fin r → ZMod 2), x = 0 := by
        rw [Finset.sum_erase _ (by simp)]; exact suunf2 hr
      have hun := Finset.sum_union (Finset.disjoint_sdiff (s := U)
        (t := univ.erase (0 : Fin r → ZMod 2))) (f := id)
      rw [Finset.union_sdiff_of_subset hUsub] at hun
      simp only [id_eq, hUsum, zero_add] at hun
      exact hun.symm.trans hEsum
    have h0notR : (0 : Fin r → ZMod 2) ∉ R := fun h =>
      (mem_erase.1 (Finset.mem_sdiff.1 h).1).1 rfl
    refine ⟨hle, fun h1 => ?_, fun h2 => ?_⟩
    · rcases Finset.card_eq_one.1 (hRcard.trans h1) with ⟨x, hx⟩
      rw [hx, sum_singleton] at hRsum
      exact h0notR (hRsum ▸ hx ▸ Finset.mem_singleton_self x)
    · rcases Finset.card_eq_two.1 (hRcard.trans h2) with ⟨x, y, hxy, hx⟩
      rw [hx, Finset.sum_pair hxy] at hRsum
      apply hxy
      ext i
      have hi := congrFun hRsum i
      have := congrArg (· + y i) hi
      simpa [add_assoc, z2_2] using this
  · rintro ⟨hle, hne1, hne2⟩
    by_cases hrem0 : 2 ^ r - 1 - s * m = 0
    · rcases hpart (fun _ : Fin m => s) (fun _ => hs) (by simp [mul_comm]; omega) with
        ⟨B, hB, hpd, _⟩
      exact ⟨B, hB, hpd⟩
    · have hrem3 : 3 ≤ 2 ^ r - 1 - s * m := by omega
      let sz : Fin (m + 1) → ℕ := Fin.snoc (fun _ : Fin m => s) (2 ^ r - 1 - s * m)
      rcases hpart sz (fun i => Fin.lastCases (by simpa [sz] using hrem3)
          (fun j => by simpa [sz] using hs) i)
        (by rw [Fin.sum_univ_castSucc]; simp [sz, mul_comm]; omega) with ⟨B, hB, hpd, _⟩
      exact ⟨fun j => B j.castSucc, fun j => by simpa [sz] using hB j.castSucc,
        fun i j hij => hpd (fun h => hij (Fin.castSucc_inj.1 h))⟩

private def SFCol (r s m : ℕ) (col : Fin (s * m) → Fin r → ZMod 2) : Prop :=
  (∀ i, col i ≠ 0) ∧ Injective col ∧
    ∀ j : Fin m, ∑ a : Fin s, col ⟨a.1 * m + j.1, by
      have : a.1 * m + m ≤ s * m := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right m (Nat.succ_le_of_lt a.2)
      omega⟩ = 0
private lemma fiidlt {s m : ℕ} (a : Fin s) (j : Fin m) : a.1 * m + j.1 < s * m := by
  have : (a.1 + 1) * m ≤ s * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt a.2)
  linarith [j.2]
private lemma pasfif {r s m : ℕ} (col : Fin (s * m) → Fin r → ZMod 2) :
    (HasMinDist (pcC col) 3 ∧
        foldDiagSubspace (ZMod 2) s m ≤ pcC col) ↔
      SFCol r s m col := by
  have hmd3 : HasMinDist (pcC col) 3 ↔
      (∀ i, col i ≠ 0) ∧ Injective col := by
    refine ⟨fun hC => ⟨fun i h0 => ?_, fun i j hij => ?_⟩, fun ⟨h1, h2⟩ => bipami col h1 h2⟩
    · have hm : (Pi.single i 1 : Fin (s * m) → ZMod 2) ∈ pcC col := by
        rw [mem_pc]; simp [Pi.single_apply, h0]
      have hw := hC _ hm (fun h => (one_ne_zero (α := ZMod 2)) (by simpa using congrFun h i))
      have hw1 : hammingNorm (Pi.single i (1 : ZMod 2) : Fin (s * m) → ZMod 2) = 1 := by
        have : (univ.filter fun t => (Pi.single i (1 : ZMod 2) : Fin _ → ZMod 2) t ≠ 0) =
            {i} := by ext t; simp [Pi.single_apply, one_ne_zero]
        rw [hammingNorm, this, card_singleton]
      omega
    · by_contra hne
      let c : Fin (s * m) → ZMod 2 := Pi.single i 1 + Pi.single j 1
      have hm : c ∈ pcC col := by
        rw [mem_pc]
        simp only [c, Pi.add_apply, add_smul, sum_add_distrib, Pi.single_apply,
          ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ↓reduceIte, hij]
        exact funext fun t => z2_2 (col j t)
      have hji : j ≠ i := fun h => hne h.symm
      have hc0 : c ≠ 0 := fun h => (one_ne_zero (α := ZMod 2)) (by
        simpa [c, Pi.single_apply, hji] using congrFun h i)
      have hw := hC c hm hc0
      have hle : hammingNorm c ≤ 2 :=
        (card_le_card (s := _) (t := {i, j}) fun t ht => by
          simp only [mem_filter, mem_univ, true_and, c, Pi.add_apply, Pi.single_apply] at ht
          by_contra hn; simp only [mem_insert, mem_singleton, not_or] at hn
          simp [hn.1, hn.2] at ht).trans Finset.card_le_two
      omega
  rw [hmd3, and_assoc]; refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro hle j
    have hmem : foldDiagMap (ZMod 2) s m (Pi.single j 1) ∈ pcC col :=
      hle ⟨Pi.single j 1, rfl⟩
    rw [mem_pc] at hmem
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 j
    let eqv : Fin s × Fin m ≃ Fin (s * m) :=
      { toFun := fun p => ⟨p.1.1 * m + p.2.1, fiidlt p.1 p.2⟩
        invFun := fun i => (⟨i.1 / m, (Nat.div_lt_iff_lt_mul hm).2 i.2⟩,
          ⟨i.1 % m, Nat.mod_lt i.1 hm⟩)
        left_inv := fun ⟨a, b⟩ => by
          have hd : (a.1 * m + b.1) / m = a.1 := by
            rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt b.2, add_zero]
          have hr : (a.1 * m + b.1) % m = b.1 := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
          exact Prod.ext (Fin.ext hd) (Fin.ext hr)
        right_inv := fun i => Fin.ext (by
          simpa [mul_comm] using Nat.div_add_mod i.1 m) }
    change ∑ i : Fin (s * m), foldDiagMap (ZMod 2) s m (Pi.single j 1) i • col i = 0 at hmem
    rw [← sum_comp eqv, Fintype.sum_prod_type_right] at hmem
    have hinner : ∀ b : Fin m,
        ∑ a : Fin s, foldDiagMap (ZMod 2) s m (Pi.single j 1) (eqv (a, b)) • col (eqv (a, b)) =
          if b = j then ∑ a : Fin s, col (eqv (a, j)) else 0 := fun b => by
      have hfd : ∀ a : Fin s, foldDiagMap (ZMod 2) s m (Pi.single j 1) (eqv (a, b)) =
          (Pi.single j (1 : ZMod 2) : Fin m → ZMod 2) b := fun a => by
        change (Pi.single j (1 : ZMod 2) : Fin m → ZMod 2) ⟨(a.1 * m + b.1) % m, _⟩ = _
        congr 1; apply Fin.ext
        change (a.1 * m + b.1) % m = b.1
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      simp_rw [hfd]
      by_cases hbj : b = j
      · subst hbj; simp
      · simp [hbj]
    simp only [hinner, sum_ite_eq', mem_univ, ↓reduceIte] at hmem
    exact hmem
  · rintro hzero _ ⟨u, rfl⟩
    by_cases hm0 : m = 0
    · subst hm0
      rw [mem_pc]
      exact sum_eq_zero fun i _ => Fin.elim0 (Fin.cast (Nat.mul_zero s) i)
    · have hmp : 0 < m := Nat.pos_of_ne_zero hm0
      let eqv : Fin s × Fin m ≃ Fin (s * m) :=
        { toFun := fun p => ⟨p.1.1 * m + p.2.1, fiidlt p.1 p.2⟩
          invFun := fun i => (⟨i.1 / m, (Nat.div_lt_iff_lt_mul hmp).2 i.2⟩,
            ⟨i.1 % m, Nat.mod_lt i.1 hmp⟩)
          left_inv := fun ⟨a, b⟩ => Prod.ext
            (Fin.ext (by dsimp only; rw [mul_comm, Nat.mul_add_div hmp, Nat.div_eq_of_lt b.2,
              add_zero]))
            (Fin.ext (by dsimp only; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]))
          right_inv := fun i => Fin.ext (by simpa [mul_comm] using Nat.div_add_mod i.1 m) }
      rw [mem_pc]
      rw [← sum_comp eqv, Fintype.sum_prod_type_right]
      refine sum_eq_zero fun j _ => ?_
      have hfd : ∀ a : Fin s, foldDiagMap (ZMod 2) s m u (eqv (a, j)) = u j := fun a => by
        change u ⟨(a.1 * m + j.1) % m, _⟩ = u j
        congr 1; apply Fin.ext
        change (a.1 * m + j.1) % m = j.1
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      have hz : ∑ a : Fin s, col (eqv (a, j)) = 0 := hzero j
      rw [sum_congr rfl fun a _ => by rw [hfd a], ← Finset.smul_sum, hz, smul_zero]
private lemma exsfco {r s m : ℕ} (hs : 3 ≤ s) (hm : 1 ≤ m) :
    (∃ col : Fin (s * m) → Fin r → ZMod 2, SFCol r s m col) ↔
      ∃ B : Fin m → Finset (Fin r → ZMod 2),
        (∀ j, (B j).card = s ∧ (0 : Fin r → ZMod 2) ∉ B j ∧ ∑ x ∈ B j, x = 0) ∧
        Pairwise (fun i j => Disjoint (B i) (B j)) := by
  have _ := hs
  have hmp : 0 < m := by omega
  constructor
  · rintro ⟨col, hne, hinj, hzero⟩
    let emb : Fin m → Fin s ↪ (Fin r → ZMod 2) := fun j =>
      ⟨fun a => col ⟨a.1 * m + j.1, fiidlt a j⟩, fun a₁ a₂ h => by
        have he := Fin.mk.inj (hinj h)
        have : a₁.1 = a₂.1 := by
          have d1 : (a₁.1 * m + j.1) / m = a₁.1 := by
            rw [mul_comm, Nat.mul_add_div hmp, Nat.div_eq_of_lt j.2, add_zero]
          have d2 : (a₂.1 * m + j.1) / m = a₂.1 := by
            rw [mul_comm, Nat.mul_add_div hmp, Nat.div_eq_of_lt j.2, add_zero]
          rw [← d1, he, d2]
        exact Fin.ext this⟩
    refine ⟨fun j => univ.map (emb j), fun j => ⟨by simp, ?_, ?_⟩, fun j₁ j₂ hjj => ?_⟩
    · intro h0; rcases Finset.mem_map.1 h0 with ⟨a, _, ha⟩; exact hne _ ha
    · rw [Finset.sum_map]; exact hzero j
    · refine disjoint_left.2 fun x hx₁ hx₂ => hjj ?_
      rcases Finset.mem_map.1 hx₁ with ⟨a₁, _, rfl⟩
      rcases Finset.mem_map.1 hx₂ with ⟨a₂, _, h⟩
      have heq := Fin.mk.inj (hinj h)
      have r1 : (a₁.1 * m + j₁.1) % m = j₁.1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.2]
      have r2 : (a₂.1 * m + j₂.1) % m = j₂.1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.2]
      exact Fin.ext (by rw [← r1, ← heq, r2])
  · rintro ⟨B, hB, hpd⟩
    have heqv : ∀ j : Fin m, Nonempty (Fin s ≃ ↥(B j)) := fun j =>
      ⟨(equivFinOfCardEq (by simp [(hB j).1])).symm⟩
    let f : ∀ j : Fin m, Fin s ≃ ↥(B j) := fun j => Classical.choice (heqv j)
    let col : Fin (s * m) → Fin r → ZMod 2 := fun i =>
      (f ⟨i.1 % m, Nat.mod_lt i.1 hmp⟩ ⟨i.1 / m, (Nat.div_lt_iff_lt_mul hmp).2 i.2⟩).1
    have hcol_at : ∀ (a : Fin s) (j : Fin m),
        col ⟨a.1 * m + j.1, fiidlt a j⟩ = (f j a).1 := fun a j => by
      have hd : (a.1 * m + j.1) / m = a.1 := by
        rw [mul_comm, Nat.mul_add_div hmp, Nat.div_eq_of_lt j.2, add_zero]
      have hr : (a.1 * m + j.1) % m = j.1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      dsimp only [col]
      have hj : (⟨(a.1 * m + j.1) % m, Nat.mod_lt _ hmp⟩ : Fin m) = j := Fin.ext hr
      have ha : (⟨(a.1 * m + j.1) / m, (Nat.div_lt_iff_lt_mul hmp).2 (fiidlt a j)⟩ :
          Fin s) = a := Fin.ext hd
      rw [hj, ha]
    refine ⟨col, fun i h0 => (hB ⟨i.1 % m, Nat.mod_lt i.1 hmp⟩).2.1 (by
      have hm := (f ⟨i.1 % m, Nat.mod_lt i.1 hmp⟩
        ⟨i.1 / m, (Nat.div_lt_iff_lt_mul hmp).2 i.2⟩).2
      rwa [show (f _ _).1 = col i from rfl, h0] at hm), fun i₁ i₂ heq => ?_, fun j => ?_⟩
    · let j₁ : Fin m := ⟨i₁.1 % m, Nat.mod_lt i₁.1 hmp⟩
      let j₂ : Fin m := ⟨i₂.1 % m, Nat.mod_lt i₂.1 hmp⟩
      let a₁ : Fin s := ⟨i₁.1 / m, (Nat.div_lt_iff_lt_mul hmp).2 i₁.2⟩
      let a₂ : Fin s := ⟨i₂.1 / m, (Nat.div_lt_iff_lt_mul hmp).2 i₂.2⟩
      have hjj : j₁ = j₂ := by
        by_contra hne
        have hfv : (f j₁ a₁).1 = (f j₂ a₂).1 := heq
        exact disjoint_left.1 (hpd hne) (f j₁ a₁).2 (hfv.symm ▸ (f j₂ a₂).2)
      have haa : a₁ = a₂ := by
        have : (f j₁ a₁).1 = (f j₁ a₂).1 := by
          dsimp only [col] at heq
          change (f j₁ a₁).1 = (f j₂ a₂).1 at heq
          rwa [← hjj] at heq
        exact (f j₁).injective (Subtype.ext this)
      have h1 := Nat.div_add_mod i₁.1 m
      have h2 := Nat.div_add_mod i₂.1 m
      have hjv : i₁.1 % m = i₂.1 % m := congrArg Fin.val hjj
      have hav : i₁.1 / m = i₂.1 / m := congrArg Fin.val haa
      rw [hjv, hav] at h1; exact Fin.ext (h1.symm.trans h2)
    · simp_rw [hcol_at]
      have : ∑ a : Fin s, (f j a).1 = ∑ x ∈ B j, x := by
        rw [← Finset.sum_attach (B j)]
        exact sum_comp (f j) fun x => x.1
      exact this.trans (hB j).2.2
private lemma hatwsp {n : ℕ} (hn : 4 ≤ n) :
    3 ≤ hammingRedundancy 2 n ∧ n ≤ 2 ^ hammingRedundancy 2 n - 1 ∧
      2 ^ (hammingRedundancy 2 n - 1) ≤ n := by
  rcases hatwbo (n := n) (by omega) with ⟨hr2, hlo, hhi⟩
  have hr3 : 3 ≤ hammingRedundancy 2 n := by
    by_contra hlt
    have heq : hammingRedundancy 2 n = 2 := by omega
    rw [heq] at hhi; omega
  exact ⟨hr3, hhi, hlo⟩
private lemma card_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    card {x : α // x ≠ a} = card α - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
private lemma bimath {n : ℕ} (hn : 4 ≤ n) :
    maxCodeDim (ZMod 2) n 3 = n - hammingRedundancy 2 n := by
  rcases hatwsp hn with ⟨hr3, hhi, hlo⟩
  set r := hammingRedundancy 2 n
  refine le_antisymm ?_ ?_
  · rw [maleif]; intro C hC
    have hsp := bin_sp (e := 1) C hC
    simp only [sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right] at hsp
    by_contra hgt
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 2)
      (show n - finrank (ZMod 2) C ≤ r - 1 by omega)
    omega
  · let nz : Finset (Fin r → ZMod 2) := univ.erase 0
    have hnz_card : nz.card = 2 ^ r - 1 := by simp [nz]
    let eNZ : Fin (2 ^ r - 1) ≃ ↥nz := (equivFinOfCardEq (by simp [hnz_card])).symm
    let col : Fin n → Fin r → ZMod 2 := fun i => (eNZ ⟨i.1, lt_of_lt_of_le i.2 hhi⟩).1
    have hnz : ∀ i, col i ≠ 0 := fun i => (mem_erase.1 (eNZ _).2).1
    have hinj : Injective col := fun a b h =>
      Fin.ext (Fin.mk.inj (eNZ.injective (Subtype.ext h)))
    have hspan : span (ZMod 2) (Set.range col) = ⊤ := by
      by_contra hne
      let S := span (ZMod 2) (Set.range col)
      have hSlt : finrank (ZMod 2) S ≤ r - 1 := by
        have h1 : finrank (ZMod 2) S ≤ r := by simpa using finrank_le S
        have h2 : finrank (ZMod 2) S ≠ r := fun he =>
          hne (eq_top_of_finrank_eq (by simpa using he))
        omega
      let f : Fin n → {x : S // x ≠ 0} := fun i =>
        ⟨⟨col i, subset_span ⟨i, rfl⟩⟩, fun h => hnz i (congrArg Subtype.val h)⟩
      classical
      have hle := card_le_of_injective f fun a b h =>
        hinj (congrArg (fun z : {x : S // x ≠ 0} => z.1.1) h)
      rw [Fintype.card_fin] at hle
      rw [card_ne (0 : S), card_eq_pow_finrank (K := ZMod 2), cz2] at hle
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hSlt
      omega
    have hC := bipami col hnz hinj
    have hfr := fr_pc col hspan
    exact hfr ▸ le_mCD (pcC col) hC
private lemma sfcosp {s m : ℕ} (hs : 3 ≤ s) (hm : 2 ≤ m)
    {col : Fin (s * m) → Fin (sfoldRedundancy s m) → ZMod 2}
    (hcol : SFCol (sfoldRedundancy s m) s m col) :
    span (ZMod 2) (Set.range col) = ⊤ := by
  let r₀ := hammingRedundancy 2 (s * m)
  let r := sfoldRedundancy s m
  have hspec := hatwsp (n := s * m) (by nlinarith)
  change 3 ≤ r₀ ∧ s * m ≤ 2 ^ r₀ - 1 ∧ 2 ^ (r₀ - 1) ≤ s * m at hspec
  by_contra hne
  let S := span (ZMod 2) (Set.range col)
  have hlt : finrank (ZMod 2) S < r := by
    have hle : finrank (ZMod 2) S ≤ r := by
      simpa [r] using finrank_le S
    exact lt_of_le_of_ne hle fun heq =>
      hne (eq_top_of_finrank_eq (by simpa [r] using heq))
  have hle_sub : finrank (ZMod 2) S ≤ r - 1 := by omega
  let bS := Module.finBasis (ZMod 2) S
  let embS : S →ₗ[ZMod 2] (Fin (r - 1) → ZMod 2) :=
    { toFun := fun x t =>
        if h : t.1 < finrank (ZMod 2) S then bS.repr x ⟨t.1, h⟩ else 0
      map_add' := fun x y => funext fun t => by
        by_cases h : t.1 < finrank (ZMod 2) S <;> simp [h]
      map_smul' := fun a x => funext fun t => by
        by_cases h : t.1 < finrank (ZMod 2) S <;> simp [h] }
  have hemb_inj : Injective embS := fun x y h => bS.repr.injective (Finsupp.ext fun i => by
    have hi := congrFun h ⟨i.1, Nat.lt_of_lt_of_le i.2 hle_sub⟩
    simpa [embS, i.2] using hi)
  let col' : Fin (s * m) → Fin (r - 1) → ZMod 2 :=
    fun i => embS ⟨col i, subset_span ⟨i, rfl⟩⟩
  have hcol' : SFCol (r - 1) s m col' :=
    ⟨fun i h0 => hcol.1 i (congrArg Subtype.val (hemb_inj (h0.trans (map_zero embS).symm))),
     fun i₁ i₂ h => hcol.2.1 (congrArg Subtype.val (hemb_inj h)), fun j => by
       have hz : (⟨∑ a : Fin s, col ⟨a.1 * m + j.1, fiidlt a j⟩,
           S.sum_mem fun a _ => subset_span ⟨_, rfl⟩⟩ : S) = 0 :=
         Subtype.ext (hcol.2.2 j)
       have h1 : embS (∑ a : Fin s, ⟨col ⟨a.1 * m + j.1, fiidlt a j⟩,
           subset_span ⟨_, rfl⟩⟩) = 0 := by
         rw [← map_zero embS]; exact congrArg embS (Subtype.ext (by simpa using hcol.2.2 j))
       rwa [map_sum] at h1⟩
  have hr1_ge2 : 2 ≤ r - 1 := by
    dsimp only [r, sfoldRedundancy, r₀]; split_ifs <;> omega
  have hpack := (f2_zero_sum_partition hr1_ge2).2 hs (by omega : 1 ≤ m) |>.1
    ((exsfco hs (by omega)).1 ⟨col', hcol'⟩)
  by_cases hbad : 2 ^ r₀ - 1 - s * m = 1 ∨ 2 ^ r₀ - 1 - s * m = 2
  · have hreq : r = r₀ + 1 := if_pos hbad
    rw [hreq, Nat.add_sub_cancel] at hpack
    exact hbad.elim hpack.2.1 hpack.2.2
  · have hreq : r = r₀ := if_neg hbad
    rw [hreq] at hpack
    have := hspec.2.2; have : 1 ≤ 2 ^ (r₀ - 1) := Nat.one_le_two_pow; omega
private lemma eqpaof {F : Type*} [Field F] {n r : ℕ}
    (C : Submodule F (Fin n → F)) (hr : r = n - finrank F C) :
    ∃ col : Fin n → Fin r → F, C = pcC col ∧ span F (Set.range col) = ⊤ := by
  have hd : finrank F ↥(dualCode C) = r := by
    have := fr_dual C; have := fr_le C; omega
  let b := (Module.finBasis F ↥(dualCode C)).reindex (finCongr hd)
  let col : Fin n → Fin r → F := fun i t => (b t).1 i
  refine ⟨col, ?_, eq_top_of_finrank_eq ?_⟩
  · conv_lhs => rw [← dudu C]
    ext c; rw [mem_pc]
    refine ⟨fun hc => funext fun t => ?_, fun hc x hx => ?_⟩
    · have h1 : ∑ i : Fin n, c i * (b t).1 i = 0 := hc (b t).1 (b t).2
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col] using h1
    have hx_eq : ∀ i, x i = ∑ t : Fin r, b.repr ⟨x, hx⟩ t * (b t).1 i := fun i => by
      have h1 := congrFun (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)) i
      rw [Submodule.coe_sum, Finset.sum_apply] at h1
      exact h1.symm
    change ∑ i : Fin n, c i * x i = 0
    simp_rw [hx_eq, mul_sum]; rw [Finset.sum_comm]
    refine sum_eq_zero fun t _ => ?_
    have ht : ∑ i, c i * (b t).1 i = 0 := by
      simpa [smul_eq_mul, Finset.sum_apply, col] using congrFun hc t
    calc ∑ i, c i * (b.repr ⟨x, hx⟩ t * (b t).1 i)
        = b.repr ⟨x, hx⟩ t * ∑ i, c i * (b t).1 i := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [ht, mul_zero]
  · rw [finrank_fin_fun]; by_contra hne
    let S := span F (Set.range col)
    have hlt : finrank F S < r :=
      lt_of_le_of_ne (by simpa using finrank_le S) hne
    have hpos : 0 < finrank F ↥(dualCode S) := by
      have := fr_dual S; omega
    rcases Module.finrank_pos_iff_exists_ne_zero.1 hpos with ⟨⟨w, hw⟩, hw0⟩
    rcases Function.ne_iff.1 (fun h => hw0 (Subtype.ext h) : w ≠ 0) with ⟨t₀, ht₀⟩
    refine ht₀ (Fintype.linearIndependent_iff.1 b.linearIndependent w (Subtype.ext (funext
      fun i => ?_)) t₀)
    simpa [Finset.sum_apply, smul_eq_mul, col, mul_comm] using
      hw (col i) (subset_span ⟨i, rfl⟩)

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
  have hsm : 6 ≤ s * m := by nlinarith
  let r₀ := hammingRedundancy 2 (s * m)
  let r := sfoldRedundancy s m
  have hspec := hatwsp (n := s * m) (by omega)
  change 3 ≤ r₀ ∧ s * m ≤ 2 ^ r₀ - 1 ∧ 2 ^ (r₀ - 1) ≤ s * m at hspec
  have hr₀_lt : r₀ + 1 ≤ s * m := by
    have haux : ∀ k : ℕ, 3 ≤ k → k + 1 ≤ 2 ^ (k - 1) := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => omega
      | succ k hk ih =>
        have h1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        simp only [Nat.add_sub_cancel]; omega
    have := haux r₀ hspec.1
    omega
  have hk3 : maxCodeDim (ZMod 2) (s * m) 3 = s * m - r₀ :=
    bimath (by omega)
  have hbdd : BddAbove {k : ℕ | ∃ C : Submodule (ZMod 2) (Fin (s * m) → ZMod 2),
      IsSFoldDiagCoherent s m 3 C ∧ finrank (ZMod 2) C = k} :=
    ⟨s * m, fun _ ⟨C, _, hk⟩ => hk ▸ fr_le C⟩
  have hex : ∃ C : Submodule (ZMod 2) (Fin (s * m) → ZMod 2),
      IsSFoldDiagCoherent s m 3 C ∧ finrank (ZMod 2) C = s * m - r := by
    have hr2 : 2 ≤ r := by dsimp only [r, sfoldRedundancy, r₀]; split_ifs <;> omega
    have hcond : s * m ≤ 2 ^ r - 1 ∧ 2 ^ r - 1 - s * m ≠ 1 ∧ 2 ^ r - 1 - s * m ≠ 2 := by
      by_cases hbad : 2 ^ r₀ - 1 - s * m = 1 ∨ 2 ^ r₀ - 1 - s * m = 2
      · have hreq : r = r₀ + 1 := if_pos hbad
        have h2 : 2 ^ (r₀ + 1) = 2 * 2 ^ r₀ := by rw [pow_succ]; ring
        have hge : 8 ≤ 2 ^ r₀ :=
          le_trans (show 8 ≤ 2 ^ 3 by omega) (Nat.pow_le_pow_right (by omega) hspec.1)
        rw [hreq]; omega
      · have hreq : r = r₀ := if_neg hbad; rw [hreq]; omega
    rcases (exsfco hs (by omega)).2
      (((f2_zero_sum_partition hr2).2 hs (by omega)).2 hcond) with ⟨col, hcol⟩
    have hspan := sfcosp hs hm hcol
    rcases (pasfif col).2 hcol with ⟨hdist, hdiag⟩
    have hcoh := ((sfold_diagonal_intersection_bound (by omega) (by omega)).2 hs _ hdist).2 hdiag
    exact ⟨pcC col, hcoh, fr_pc col hspan⟩
  have hub : ∀ C : Submodule (ZMod 2) (Fin (s * m) → ZMod 2),
      IsSFoldDiagCoherent s m 3 C → finrank (ZMod 2) C ≤ s * m - r := by
    intro C hC
    have hle0 : finrank (ZMod 2) C ≤ s * m - r₀ := hk3 ▸ le_mCD C hC.1
    dsimp only [r, sfoldRedundancy]
    change finrank (ZMod 2) C ≤
      s * m - if 2 ^ r₀ - 1 - s * m = 1 ∨ 2 ^ r₀ - 1 - s * m = 2 then r₀ + 1 else r₀
    split_ifs with hbad
    · by_contra hgt
      have hdim : finrank (ZMod 2) C = s * m - r₀ := by omega
      rcases eqpaof C (r := r₀) (by omega) with ⟨col, hCeq, _⟩
      have hdiag := ((sfold_diagonal_intersection_bound (by omega) (by omega)).2 hs C hC.1).1 hC
      rw [hCeq] at hdiag
      have hcol := (pasfif col).1 ⟨hCeq ▸ hC.1, hdiag⟩
      have hpack := ((f2_zero_sum_partition (by omega : 2 ≤ r₀)).2 hs (by omega)).1
        ((exsfco hs (by omega)).1 ⟨col, hcol⟩)
      rcases hbad with h1 | h2
      · exact hpack.2.1 h1
      · exact hpack.2.2 h2
    · exact hle0
  have hmax : maxSFoldDiagDim s m 3 = s * m - r := by
    refine le_antisymm ?_ ?_
    · rcases hex with ⟨C₀, hC₀, hd₀⟩
      exact csSup_le ⟨_, C₀, hC₀, hd₀⟩ fun _ ⟨C, hC, hk⟩ => hk ▸ hub C hC
    · rcases hex with ⟨C₀, hC₀, hd₀⟩
      exact hd₀ ▸ le_csSup hbdd ⟨C₀, hC₀, rfl⟩
  refine ⟨hk3, hmax, ?_, ?_⟩
  · rw [hmax, hk3]
    by_cases hbad : 2 ^ r₀ - 1 - s * m = 1 ∨ 2 ^ r₀ - 1 - s * m = 2
    · rw [show r = r₀ + 1 from if_pos hbad]
      exact iff_of_false (by omega) (fun h => hbad.elim h.1 h.2)
    · rw [show r = r₀ from if_neg hbad]
      exact iff_of_true rfl ⟨fun h => hbad (Or.inl h), fun h => hbad (Or.inr h)⟩
  · intro hbad
    rw [hmax, hk3]
    have hreq : r = r₀ + 1 := if_pos hbad
    rw [hreq]; omega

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
  have hmod3 : ∀ r : ℕ, 2 ^ r % 3 = if r % 2 = 0 then 1 else 2 := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ]
      by_cases he : r % 2 = 0
      · have he1 : (r + 1) % 2 ≠ 0 := by omega
        simp only [he, ↓reduceIte] at ih; simp only [he1, ↓reduceIte]; omega
      · have he1 : (r + 1) % 2 = 0 := by omega
        simp only [he, ↓reduceIte] at ih; simp only [he1, ↓reduceIte]; omega
  have hd3 := problem_6_31_sfold_d3_dichotomy (s := 3) (by omega) hm
  have hd4 := problem_6_31_sfold_d3_dichotomy (s := 4) (by omega) hm
  have hiff3 : (2 ^ hammingRedundancy 2 (3 * m) - 1 - 3 * m = 1 ∨
      2 ^ hammingRedundancy 2 (3 * m) - 1 - 3 * m = 2) ↔
      ∃ t : ℕ, 1 ≤ t ∧ 3 * m + 2 = 2 ^ (2 * t + 1) := by
    let r₀ := hammingRedundancy 2 (3 * m)
    have hsp := hatwsp (n := 3 * m) (by omega)
    change 3 ≤ r₀ ∧ 3 * m ≤ 2 ^ r₀ - 1 ∧ 2 ^ (r₀ - 1) ≤ 3 * m at hsp
    have hm3 := hmod3 r₀
    constructor
    · rintro (h1 | h2)
      · have h2r : 2 ^ r₀ = 3 * m + 2 := by
          have : 1 ≤ 2 ^ r₀ := Nat.one_le_two_pow; dsimp only [r₀] at *; omega
        have hodd : r₀ % 2 = 1 := by split_ifs at hm3 <;> omega
        exact ⟨r₀ / 2, by omega, by rw [show 2 * (r₀ / 2) + 1 = r₀ by omega, h2r]⟩
      · have h2r : 2 ^ r₀ = 3 * m + 3 := by
          have : 1 ≤ 2 ^ r₀ := Nat.one_le_two_pow; dsimp only [r₀] at *; omega
        split_ifs at hm3 <;> omega
    · rintro ⟨t, ht, heq⟩
      left
      have hge8 : 8 ≤ 2 ^ (2 * t + 1) :=
        le_trans (show 8 = 2 ^ 3 from rfl).le (Nat.pow_le_pow_right (by omega) (by omega))
      have hdouble : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [pow_succ]; ring
      have hr_eq : r₀ = 2 * t + 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 2 ^ r₀ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · have : 2 ^ (2 * t + 1) ≤ 2 ^ (r₀ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      change 2 ^ r₀ - 1 - 3 * m = 1
      rw [hr_eq]; omega
  refine ⟨⟨?_, fun hex => hd3.2.2.2 (hiff3.2 hex)⟩, ?_⟩
  · rw [hd3.2.2.1]
    exact ⟨fun ⟨h1, h2⟩ hex => (hiff3.2 hex).elim h1 h2,
      fun hnex => ⟨fun h1 => hnex (hiff3.1 (Or.inl h1)), fun h2 => hnex (hiff3.1 (Or.inr h2))⟩⟩
  · refine hd4.2.2.1.2 ?_
    let r₀ := hammingRedundancy 2 (4 * m)
    have hsp := hatwsp (n := 4 * m) (by omega)
    change 3 ≤ r₀ ∧ 4 * m ≤ 2 ^ r₀ - 1 ∧ 2 ^ (r₀ - 1) ≤ 4 * m at hsp
    rcases (show 4 ∣ 2 ^ r₀ by
      rw [show r₀ = 2 + (r₀ - 2) by omega, pow_add]; exact dvd_mul_right 4 _) with ⟨u, hu⟩
    dsimp only [r₀] at *; omega
private lemma li_cd (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    Nat.card {v : Fin r → (Fin r → F) // LinearIndependent F v} =
      ∏ i : Fin r, (card F ^ r - card F ^ i.1) := by
  classical
  rw [card_eq_fintype_card]
  let V := Fin r → F
  have hVfin : finrank F V = r := finrank_fin_fun F
  have hli_card : ∀ k : ℕ, k ≤ r →
      card {v : Fin k → V // LinearIndependent F v} =
        ∏ i : Fin k, (card F ^ r - card F ^ i.1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : Unique {v : Fin 0 → V // LinearIndependent F v} :=
        { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
          uniq := fun ⟨v, _⟩ => Subtype.ext (funext fun i => i.elim0) }
      simp [Fintype.card_unique]
    | succ k ih =>
      intro hk
      let prev := {v : Fin k → V // LinearIndependent F v}
      let fiber : prev → Type _ := fun u =>
        {w : V // w ∉ span F (Set.range u.1)}
      have hfib_card : ∀ u : prev, card (fiber u) =
            card F ^ r - card F ^ k := fun u => by
        let S := span F (Set.range u.1)
        have hScard : card S = card F ^ k := by
          rw [card_eq_pow_finrank (K := F), finrank_span_eq_card u.2, Fintype.card_fin]
        have hVcard : card V = card F ^ r :=
          by rw [card_eq_pow_finrank (K := F), hVfin]
        have hcompl : card (fiber u) + card S = card V := by
          simpa [fiber, S, Fintype.card_subtype_compl] using
            Nat.sub_add_cancel (Fintype.card_subtype_le fun w : V => w ∈ S)
        omega
      let eqv : (Σ u : prev, fiber u) ≃ {v : Fin (k + 1) → V // LinearIndependent F v} :=
        { toFun := fun ⟨u, w⟩ => ⟨Fin.snoc u.1 w.1, by
            refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
            rw [Fin.sum_univ_castSucc] at hg
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
            have hgl : g (Fin.last k) = 0 := by
              by_contra hne
              apply w.2
              have hw : w.1 = -(g (Fin.last k))⁻¹ • ∑ j : Fin k, g j.castSucc • u.1 j := by
                have h1 : g (Fin.last k) • w.1 = -∑ j : Fin k, g j.castSucc • u.1 j :=
                  eq_neg_of_add_eq_zero_right hg
                rw [neg_smul, ← smul_neg, ← h1, inv_smul_smul₀ hne]
              rw [hw]
              exact Submodule.smul_mem _ _
                (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
                  (subset_span ⟨j, rfl⟩))
            refine Fin.lastCases hgl (fun j => ?_) i
            rw [hgl, zero_smul, add_zero] at hg
            exact Fintype.linearIndependent_iff.1 u.2 (fun t => g t.castSucc) hg j⟩
          invFun := fun ⟨v, hv⟩ =>
            ⟨⟨fun j => v j.castSucc, hv.comp _ (Fin.castSucc_injective k)⟩,
             ⟨v (Fin.last k), fun hmem => by
               rw [Submodule.mem_span_range_iff_exists_fun] at hmem
               rcases hmem with ⟨c, hc⟩
               let g : Fin (k + 1) → F := Fin.snoc c (-1)
               have hg : ∑ i : Fin (k + 1), g i • v i = 0 := by
                 rw [Fin.sum_univ_castSucc]
                 simp only [g, Fin.snoc_castSucc, Fin.snoc_last, neg_one_smul, hc, add_neg_cancel]
               have := Fintype.linearIndependent_iff.1 hv g hg (Fin.last k)
               simp [g] at this⟩⟩
          left_inv := fun ⟨u, w⟩ => by
            have hu : (fun j : Fin k => @Fin.snoc k (fun _ => V) u.1 w.1 j.castSucc) = u.1 :=
              funext fun j => by simp only [Fin.snoc_castSucc]
            refine Sigma.ext (Subtype.ext hu) ((Subtype.heq_iff_coe_eq fun x => ?_).2
              (by dsimp only; simp only [Fin.snoc_last]))
            dsimp only [fiber]; rw [hu]
          right_inv := fun ⟨v, _⟩ => Subtype.ext (Fin.snoc_init_self v) }
      rw [← card_congr eqv, card_sigma,
        sum_congr rfl fun u _ => hfib_card u, sum_const, card_univ,
        smul_eq_mul, ih (by omega), Fin.prod_univ_castSucc]; rfl
  exact hli_card r le_rfl
private lemma calieq (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    Nat.card ((Fin r → F) ≃ₗ[F] (Fin r → F)) = glOrder (card F) r := by
  let toBasis : ((Fin r → F) ≃ₗ[F] (Fin r → F)) ≃
      {v : Fin r → (Fin r → F) // LinearIndependent F v} :=
    { toFun := fun g => ⟨fun t => g (Pi.single t 1),
        have hli := (Pi.basisFun F (Fin r)).linearIndependent.map' g.toLinearMap
          (LinearEquiv.ker g)
        have hfn : (g.toLinearMap ∘ ⇑(Pi.basisFun F (Fin r))) = fun t => g (Pi.single t 1) :=
          funext fun t => by simp [Pi.basisFun_apply]
        hfn ▸ hli⟩
      invFun := fun ⟨v, hv⟩ =>
        let b : Module.Basis (Fin r) F (Fin r → F) :=
          Module.Basis.mk hv (by
            have : span F (Set.range v) = ⊤ :=
              eq_top_of_finrank_eq
                (by rw [finrank_span_eq_card hv, Fintype.card_fin, finrank_fin_fun])
            exact this.ge)
        (Pi.basisFun F (Fin r)).equiv b (Equiv.refl (Fin r))
      left_inv := fun g => LinearEquiv.toLinearMap_inj.1 ((Pi.basisFun F (Fin r)).ext fun t => by
        simp only [LinearEquiv.coe_coe]
        rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.mk_apply, Pi.basisFun_apply])
      right_inv := fun ⟨v, hv⟩ => Subtype.ext (funext fun t => by
        dsimp only
        have hbt : (Pi.single t 1 : Fin r → F) = Pi.basisFun F (Fin r) t :=
          (Pi.basisFun_apply F (Fin r) t).symm
        rw [hbt, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.mk_apply]) }
  rw [Nat.card_congr toBasis, li_cd F r]; rfl
private lemma capaqu (F : Type*) [Field F] [Fintype F] {n r : ℕ}
    (hr : r ≤ n)
    (P : (Fin n → Fin r → F) → Prop) (Q : Submodule F (Fin n → F) → Prop)
    (hspan : ∀ {col}, P col → span F (Set.range col) = ⊤)
    (hGL : ∀ (g : (Fin r → F) ≃ₗ[F] (Fin r → F)) {col}, P col → P (fun i => g (col i)))
    (hcode : ∀ {col}, P col → Q (pcC col))
    (hrep : ∀ C, Q C → ∃ col, P col ∧ C = pcC col) :
    Nat.card {C // Q C} * glOrder (card F) r = Nat.card {col // P col} := by
  classical
  let GLT : Type _ := (Fin r → F) ≃ₗ[F] (Fin r → F)
  let pick : {C // Q C} → {col // P col} := fun C =>
    ⟨Classical.choose (hrep C.1 C.2), (Classical.choose_spec (hrep C.1 C.2)).1⟩
  have hpick : ∀ C : {C // Q C}, C.1 = pcC (pick C).1 :=
    fun C => (Classical.choose_spec (hrep C.1 C.2)).2
  have hker_g : ∀ (c : Fin n → Fin r → F) (g : GLT), pcC (fun i => g (c i)) = pcC c := fun c g => by
    ext x; simp only [mem_pc, ← map_smul g, ← map_sum g]
    exact ⟨fun h => g.injective (h.trans (map_zero g).symm), fun h => by rw [h, map_zero]⟩
  let act : {C // Q C} × GLT → {col // P col} :=
    fun ⟨C, g⟩ => ⟨fun i => g ((pick C).1 i), hGL g (pick C).2⟩
  have hbij : Function.Bijective act := by
    refine ⟨?_, fun col => ?_⟩
    · rintro ⟨C₁, g₁⟩ ⟨C₂, g₂⟩ heq
      have hfn := congrArg Subtype.val heq
      have hC : C₁ = C₂ := Subtype.ext (by
        have hfn' : (fun i => g₁ ((pick C₁).1 i)) = fun i => g₂ ((pick C₂).1 i) := hfn
        rw [hpick C₁, hpick C₂, ← hker_g (pick C₁).1 g₁, ← hker_g (pick C₂).1 g₂, hfn'])
      subst hC
      refine Prod.ext rfl (LinearEquiv.ext fun v => ?_)
      have hv : v ∈ span F (Set.range (pick C₁).1) :=
        (hspan (pick C₁).2) ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ hx hy => by rw [map_add, map_add, hx, hy])
        (fun _ _ _ hx => by rw [map_smul, map_smul, hx]) hv
      rintro _ ⟨i, rfl⟩; exact congrFun hfn i
    · let C : {C // Q C} := ⟨pcC col.1, hcode col.2⟩
      let rowMap : (Fin n → Fin r → F) → (Fin r → F) →ₗ[F] (Fin n → F) := fun c =>
        { toFun := fun w i => ∑ t : Fin r, w t * c i t
          map_add' := fun _ _ => funext fun _ => by simp [add_mul, sum_add_distrib]
          map_smul' := fun _ _ => funext fun _ => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
            exact sum_congr rfl fun _ _ => by ring }
      have hrinj : ∀ {c : Fin n → Fin r → F}, span F (Set.range c) = ⊤ → Injective (rowMap c) :=
        fun {c} hsp => LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun w hw => funext fun t
          => by
          have hpt : (Pi.single t 1 : Fin r → F) ∈ span F (Set.range c) :=
            hsp ▸ Submodule.mem_top
          have hz : ∑ u : Fin r, w u * (Pi.single t (1 : F) : Fin r → F) u = 0 :=
            Submodule.span_induction (p := fun v _ => ∑ u, w u * v u = 0)
              (by rintro _ ⟨i, rfl⟩; exact congrFun hw i) (by simp)
              (fun _ _ _ _ hx hy => by simp [mul_add, sum_add_distrib, hx, hy])
              (fun a x _ hx => by
                simp only [Pi.smul_apply, smul_eq_mul]
                calc ∑ u, w u * (a * x u) = a * ∑ u, w u * x u := by
                      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
                  _ = 0 := by rw [hx, mul_zero]) hpt
          simpa [Pi.single_apply] using hz)
      have hrrng : ∀ {c}, span F (Set.range c) = ⊤ →
          LinearMap.range (rowMap c) = dualCode (pcC c) := fun {c} hsp =>
        eq_of_le_of_finrank_eq
          (fun _ ⟨w, hw⟩ x hx => by
            subst hw; rw [mem_pc] at hx
            change ∑ i, (∑ t, w t * c i t) * x i = 0
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine sum_eq_zero fun t _ => ?_
            have ht : ∑ i, x i * c i t = 0 := by
              simpa [Finset.sum_apply, smul_eq_mul] using congrFun hx t
            calc ∑ i, w t * c i t * x i = w t * ∑ i, x i * c i t := by
                  rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
              _ = 0 := by rw [ht, mul_zero])
          (by have := fr_dual (pcC c)
              have := fr_pc c hsp
              rw [finrank_range_of_inj (hrinj hsp), finrank_fin_fun]; omega)
      have hrng : LinearMap.range (rowMap (pick C).1) = LinearMap.range (rowMap col.1) := by
        rw [hrrng (hspan (pick C).2), hrrng (hspan col.2), ← hpick C]
      let e1 := LinearEquiv.ofInjective _ (hrinj (hspan (pick C).2))
      let e2 := LinearEquiv.ofInjective _ (hrinj (hspan col.2))
      let h : GLT := e2.trans ((LinearEquiv.ofEq _ _ hrng.symm).trans e1.symm)
      let gfn : (Fin r → F) →ₗ[F] (Fin r → F) :=
        { toFun := fun v t => ∑ u : Fin r, h (Pi.single t 1) u * v u
          map_add' := fun _ _ => funext fun _ => by simp [mul_add, sum_add_distrib]
          map_smul' := fun _ _ => funext fun _ => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
            exact sum_congr rfl fun _ _ => by ring }
      have hginj : Injective gfn := LinearMap.ker_eq_bot.1
        ((Submodule.eq_bot_iff _).2 fun v hv => funext fun u => by
          have hall : ∀ w : Fin r → F, ∑ s, h w s * v s = 0 := fun w => by
            conv_lhs => rw [show w = ∑ t, w t • Pi.single t 1 from
              funext fun i => by simp [Finset.sum_apply, Pi.single_apply], map_sum]
            simp_rw [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine sum_eq_zero fun t _ => ?_
            have hgt : ∑ s, h (Pi.single t 1) s * v s = 0 := congrFun hv t
            calc ∑ s, w t * h (Pi.single t 1) s * v s
                = w t * ∑ s, h (Pi.single t 1) s * v s := by
                  rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
              _ = 0 := by rw [hgt, mul_zero]
          have hu0 := hall (h.symm (Pi.single u 1))
          rw [h.apply_symm_apply] at hu0
          simpa [Pi.single_apply] using hu0)
      refine ⟨(C, LinearEquiv.ofBijective gfn ⟨hginj, Finite.surjective_of_injective hginj⟩),
        Subtype.ext (funext fun i => funext fun t => ?_)⟩
      have hht : rowMap (pick C).1 (h (Pi.single t 1)) = rowMap col.1 (Pi.single t 1) := by
        change (e1 (e1.symm _)).1 = _; rw [e1.apply_symm_apply]; rfl
      have hhi : ∑ s, h (Pi.single t 1) s * (pick C).1 i s =
          ∑ s, (Pi.single t (1 : F) : Fin r → F) s * col.1 i s := congrFun hht i
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
        mem_univ, ↓reduceIte] at hhi
      exact hhi
  have : Finite GLT := Finite.of_injective (fun g : GLT => (g : (Fin r → F) → (Fin r → F)))
    fun _ _ h => LinearEquiv.ext (congrFun h)
  have : Finite {C // Q C} := Finite.of_injective (fun C : {C // Q C} => (C.1 : Set (Fin n → F)))
    fun _ _ h => Subtype.ext (SetLike.coe_injective h)
  rw [← calieq F r, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective act hbij)
private lemma casfco {r s m : ℕ} (hs : 3 ≤ s) (hm : 2 ≤ m) :
    let Pack := {B : Fin m → Finset (Fin r → ZMod 2) //
      (∀ j, (B j).card = s ∧ (0 : Fin r → ZMod 2) ∉ B j ∧ ∑ x ∈ B j, x = 0) ∧
        Pairwise fun j₁ j₂ => Disjoint (B j₁) (B j₂)}
    Nat.card {col : Fin (s * m) → Fin r → ZMod 2 // SFCol r s m col} =
      Nat.factorial s ^ m * Nat.card Pack := by
  classical
  intro Pack
  have _ := hs
  have hmp : 0 < m := by omega
  let Cols := {col : Fin (s * m) → Fin r → ZMod 2 // SFCol r s m col}
  have hd : ∀ (a : Fin s) (j : Fin m), (a.1 * m + j.1) / m = a.1 := fun a j => by
    rw [mul_comm, Nat.mul_add_div hmp, Nat.div_eq_of_lt j.2, add_zero]
  have hrm : ∀ (a : Fin s) (j : Fin m), (a.1 * m + j.1) % m = j.1 := fun a j => by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  let toPack : Cols → Pack := fun col =>
    have hinj : ∀ j : Fin m, Injective
        (fun a : Fin s => col.1 ⟨a.1 * m + j.1, fiidlt a j⟩) := fun j a₁ a₂ he =>
      Fin.ext (by have h := Fin.mk.inj (col.2.2.1 he); rw [← hd a₁ j, ← hd a₂ j, h])
    ⟨fun j => univ.image fun a : Fin s => col.1 ⟨a.1 * m + j.1, fiidlt a j⟩,
     fun j => ⟨by rw [Finset.card_image_of_injective _ (hinj j), Finset.card_fin],
       fun h0 => let ⟨a, _, ha⟩ := Finset.mem_image.1 h0; col.2.1 _ ha,
       by rw [Finset.sum_image fun _ _ _ _ h => hinj j h]; exact col.2.2.2 j⟩,
     fun j₁ j₂ hne => disjoint_left.2 fun _ h1 h2 => by
       rcases Finset.mem_image.1 h1 with ⟨a₁, _, rfl⟩
       rcases Finset.mem_image.1 h2 with ⟨a₂, _, he⟩
       have h := Fin.mk.inj (col.2.2.1 he)
       exact hne (Fin.ext (by rw [← hrm a₁ j₁, ← hrm a₂ j₂, h]))⟩
  have hfib : ∀ B : Pack, card {col : Cols // toPack col = B} =
      Nat.factorial s ^ m := fun B => by
    let F_B := {e : ∀ j : Fin m, Fin s → Fin r → ZMod 2 //
      ∀ j, Injective (e j) ∧ ∀ a, e j a ∈ B.1 j}
    have hFB : card F_B = Nat.factorial s ^ m := by
      let eq1 : F_B ≃ ∀ j : Fin m, Fin s ≃ ↥(B.1 j) :=
        { toFun := fun ⟨e, he⟩ j => Equiv.ofBijective (fun a => ⟨e j a, (he j).2 a⟩)
            ((Fintype.bijective_iff_injective_and_card _).2
              ⟨fun _ _ h => (he j).1 (congrArg Subtype.val h),
               by rw [Fintype.card_fin, card_coe, (B.2.1 j).1]⟩)
          invFun := fun g => ⟨fun j a => (g j a).1,
            fun j => ⟨fun _ _ h => (g j).injective (Subtype.ext h), fun a => (g j a).2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun g => funext fun j => Equiv.ext fun a => Subtype.ext rfl }
      rw [card_congr eq1, Fintype.card_pi, Finset.prod_congr rfl fun j _ =>
        (card_congr (Equiv.equivCongr (Equiv.refl _)
          (equivFinOfCardEq ((card_coe _).trans (B.2.1 j).1)))).trans
            (by rw [Fintype.card_perm, Fintype.card_fin]),
        Finset.prod_const, card_univ, Fintype.card_fin]
    let eq2 : {col : Cols // toPack col = B} ≃ F_B :=
      { toFun := fun ⟨col, hB⟩ => ⟨fun j a => col.1 ⟨a.1 * m + j.1, fiidlt a j⟩,
          fun j => ⟨fun a₁ a₂ he => Fin.ext (by
              have h := Fin.mk.inj (col.2.2.1 he); rw [← hd a₁ j, ← hd a₂ j, h]),
            fun a => by rw [← congrFun (congrArg Subtype.val hB) j]
                        exact Finset.mem_image_of_mem _ (mem_univ a)⟩⟩
        invFun := fun ⟨e, he⟩ =>
          let col : Fin (s * m) → Fin r → ZMod 2 := fun i =>
            e ⟨i.1 % m, Nat.mod_lt i.1 hmp⟩ ⟨i.1 / m, (Nat.div_lt_iff_lt_mul hmp).2 i.2⟩
          have hat : ∀ (a : Fin s) (j : Fin m),
              col ⟨a.1 * m + j.1, fiidlt a j⟩ = e j a := fun a j => by
            dsimp only [col]
            exact congrArg₂ e (Fin.ext (hrm a j)) (Fin.ext (hd a j))
          have himg : ∀ j, univ.image (e j) = B.1 j := fun j =>
            Finset.eq_of_subset_of_card_le (fun _ hx =>
              let ⟨a, _, ha⟩ := Finset.mem_image.1 hx; ha ▸ (he j).2 a)
              (by rw [(B.2.1 j).1, Finset.card_image_of_injective _ (he j).1, Finset.card_fin])
          ⟨⟨col, fun i h0 => (B.2.1 _).2.1 (by
              have hm' := (he ⟨i.1 % m, Nat.mod_lt i.1 hmp⟩).2
                ⟨i.1 / m, (Nat.div_lt_iff_lt_mul hmp).2 i.2⟩
              rwa [show e _ _ = col i from rfl, h0] at hm'), fun i₁ i₂ h12 => by
              let j₁ : Fin m := ⟨i₁.1 % m, Nat.mod_lt i₁.1 hmp⟩
              let j₂ : Fin m := ⟨i₂.1 % m, Nat.mod_lt i₂.1 hmp⟩
              let a₁ : Fin s := ⟨i₁.1 / m, (Nat.div_lt_iff_lt_mul hmp).2 i₁.2⟩
              let a₂ : Fin s := ⟨i₂.1 / m, (Nat.div_lt_iff_lt_mul hmp).2 i₂.2⟩
              change e j₁ a₁ = e j₂ a₂ at h12
              have hjj : j₁ = j₂ := by
                by_contra hne
                exact disjoint_left.1 (B.2.2 hne) ((he j₁).2 a₁) (h12.symm ▸ (he j₂).2 a₂)
              have haa : a₁.1 = a₂.1 := congrArg Fin.val ((he j₁).1 (h12.trans
                (congrArg (fun j' => e j' a₂) hjj.symm)))
              have d1 := Nat.div_add_mod i₁.1 m; have d2 := Nat.div_add_mod i₂.1 m
              change m * a₁.1 + j₁.1 = i₁.1 at d1; change m * a₂.1 + j₂.1 = i₂.1 at d2
              rw [show j₁.1 = j₂.1 from congrArg Fin.val hjj, haa] at d1
              exact Fin.ext (d1.symm.trans d2), fun j => by
              simp_rw [hat]
              have hsi : ∑ x ∈ univ.image (e j), x = ∑ a : Fin s, e j a :=
                Finset.sum_image fun _ _ _ _ h => (he j).1 h
              rw [← hsi, himg j]; exact (B.2.1 j).2.2⟩,
           Subtype.ext (funext fun j => by simp_rw [toPack, hat]; exact himg j)⟩
        left_inv := fun ⟨col, _⟩ => Subtype.ext (Subtype.ext (funext fun i =>
          congrArg col.1 (Fin.ext (by dsimp only; rw [mul_comm]; exact Nat.div_add_mod i.1 m))))
        right_inv := fun ⟨e, _⟩ => Subtype.ext (funext fun j => funext fun a => by
          dsimp only
          exact congrArg₂ e (Fin.ext (hrm a j)) (Fin.ext (hd a j))) }
    rw [card_congr eq2, hFB]
  rw [card_eq_fintype_card, card_eq_fintype_card,
    ← card_congr (Equiv.sigmaFiberEquiv toPack), card_sigma,
    sum_congr rfl fun B _ => hfib B, sum_const, card_univ, smul_eq_mul, mul_comm]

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
  classical
  let r := sfoldRedundancy s m
  let Codes := {C : Submodule (ZMod 2) (Fin (s * m) → ZMod 2) //
    IsSFoldDiagCoherent s m 3 C ∧ finrank (ZMod 2) C = s * m - r}
  let Cols := {col : Fin (s * m) → Fin r → ZMod 2 // SFCol r s m col}
  let GL := (Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2)
  let Pack := {B : Fin m → Finset (Fin r → ZMod 2) //
    (∀ j : Fin m, (B j).card = s ∧ (0 : Fin r → ZMod 2) ∉ B j ∧ ∑ x ∈ B j, x = 0) ∧
      Pairwise fun i j => Disjoint (B i) (B j)}
  have hmp : 0 < m := by omega
  have hr_le : r ≤ s * m := by
    have hsp := hatwsp (n := s * m) (by nlinarith)
    have haux : ∀ k : ℕ, 3 ≤ k → k + 1 ≤ 2 ^ (k - 1) := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => omega
      | succ k hk ih =>
        have : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        simp only [Nat.add_sub_cancel]; omega
    have h1 := haux _ hsp.1
    dsimp only [r, sfoldRedundancy]; split_ifs <;> omega
  have hstep1 : Nat.card Cols = Nat.card Codes * glOrder 2 r := by
    have hq := capaqu (ZMod 2) hr_le (SFCol r s m)
      (fun C => IsSFoldDiagCoherent s m 3 C ∧ finrank (ZMod 2) C = s * m - r)
      (fun hc => sfcosp hs hm hc)
      (fun g _ hc => ⟨fun i h0 => hc.1 i (g.injective (h0.trans (map_zero g).symm)),
        fun _ _ h => hc.2.1 (g.injective h), fun j => by rw [← map_sum g, hc.2.2 j, map_zero]⟩)
      (fun {c} hc => by
        rcases (pasfif c).2 hc with ⟨hd, hle⟩
        exact ⟨((sfold_diagonal_intersection_bound (by omega) (by omega)).2 hs _ hd).2 hle,
          fr_pc c (sfcosp hs hm hc)⟩)
      (fun C hC => by
        rcases eqpaof C (r := r) (by omega) with ⟨c, rfl, _⟩
        exact ⟨c, (pasfif c).1 ⟨hC.1.1,
          ((sfold_diagonal_intersection_bound (by omega) (by omega)).2 hs _ hC.1.1).1 hC.1⟩, rfl⟩)
    simpa [Cols, Codes, cz2] using hq.symm
  change Nat.card Codes * glOrder 2 r = Nat.factorial s ^ m * Nat.card Pack
  exact hstep1.symm.trans (casfco hs hm)

private def wSum {F : Type*} [Field F] {m : ℕ} (a : Fin m → F) :
    (Fin m → F) →ₗ[F] F where
  toFun u := ∑ j : Fin m, a j * u j
  map_add' u v := by simp [mul_add, sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
private lemma core_hp {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) (T : Submodule F (Fin m → F)) :
    (HasMinDist T 2 ∧ finrank F T = m - 1) ↔
      ∃ a : Fin m → F, a ⟨0, by omega⟩ = 1 ∧ (∀ j, a j ≠ 0) ∧
        T = LinearMap.ker (wSum a) := by
  constructor
  · rintro ⟨hT, hdim⟩
    have hd1 : finrank F ↥(dualCode T) = 1 := by
      have := fr_dual T; omega
    rcases exists_mem_ne_zero_of_ne_bot
      (fun h : dualCode T = ⊥ => by rw [h, finrank_bot F (Fin m → F)] at hd1; omega) with ⟨b, hb,
        hb0⟩
    have hspan : span F {b} = dualCode T :=
      eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).2 hb)
        ((finrank_span_singleton hb0).trans hd1.symm)
    have hbnz : ∀ j : Fin m, b j ≠ 0 := fun j hbj => by
      have hmem : (Pi.single j 1 : Fin m → F) ∈ T := by
        rw [← dudu T]
        intro x hx
        rw [← hspan, mem_span_singleton] at hx
        rcases hx with ⟨c, rfl⟩
        simp [Pi.single_apply, hbj]
      have hne : (Pi.single j 1 : Fin m → F) ≠ 0 := fun h =>
        (one_ne_zero (α := F)) (by simpa using congrFun h j)
      have hw := hT _ hmem hne
      have hw1 : hammingNorm (Pi.single j (1 : F) : Fin m → F) = 1 :=
        (congrArg Finset.card (show (univ.filter fun t : Fin m =>
          (Pi.single j (1 : F) : Fin m → F) t ≠ 0) = {j} by
            ext t; simp [Pi.single_apply])).trans (card_singleton j)
      omega
    let a : Fin m → F := (b ⟨0, by omega⟩)⁻¹ • b
    have ha0 : a ⟨0, by omega⟩ = 1 := inv_mul_cancel₀ (hbnz ⟨0, by omega⟩)
    have hanz : ∀ j, a j ≠ 0 := fun j =>
      mul_ne_zero (inv_ne_zero (hbnz ⟨0, by omega⟩)) (hbnz j)
    have ha_dual : a ∈ dualCode T := Submodule.smul_mem _ _ hb
    refine ⟨a, ha0, hanz, eq_of_le_of_finrank_eq (fun u hu => ha_dual u hu) ?_⟩
    have hsurj : Surjective (wSum a) := fun c =>
      ⟨c • Pi.single ⟨0, by omega⟩ 1, by simp [wSum, Pi.single_apply, ha0]⟩
    have hrn := finrank_range_add_finrank_ker (wSum a)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_eq topEquiv,
      Module.finrank_self, finrank_fin_fun] at hrn
    omega
  · rintro ⟨a, ha0, hanz, rfl⟩
    have hsurj : Surjective (wSum a) := fun c =>
      ⟨c • Pi.single ⟨0, by omega⟩ 1, by simp [wSum, Pi.single_apply, ha0]⟩
    have hrn := finrank_range_add_finrank_ker (wSum a)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_eq topEquiv,
      Module.finrank_self, finrank_fin_fun] at hrn
    refine ⟨fun u hu hu0 => ?_, by omega⟩
    by_contra hlt
    have hpos : 0 < hammingNorm u := hammingNorm_pos_iff.2 hu0
    have hw1 : (univ.filter fun j : Fin m => u j ≠ 0).card = 1 := by
      change hammingNorm u = 1; omega
    rcases Finset.card_eq_one.1 hw1 with ⟨j₀, hj₀⟩
    have hzero : ∀ j ≠ j₀, u j = 0 := fun j hj => by
      by_contra hne
      have : j ∈ ({j₀} : Finset (Fin m)) := hj₀ ▸ mem_filter.2 ⟨mem_univ j, hne⟩
      exact hj (mem_singleton.1 this)
    have hsum : ∑ j : Fin m, a j * u j = 0 := hu
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hzero j hj]) (by simp)] at hsum
    have huj₀ : u j₀ ≠ 0 :=
      by have hm : j₀ ∈ univ.filter (fun j => u j ≠ 0) :=
           hj₀ ▸ Finset.mem_singleton_self j₀
         exact (mem_filter.1 hm).2
    exact mul_ne_zero (hanz j₀) huj₀ hsum
private lemma wehyun {F : Type*} [Field F] {m : ℕ} (hm : 2 ≤ m)
    {a₁ a₂ : Fin m → F} (h10 : a₁ ⟨0, by omega⟩ = 1) (h20 : a₂ ⟨0, by omega⟩ = 1)
    (heq : LinearMap.ker (wSum a₁) = LinearMap.ker (wSum a₂)) :
    a₁ = a₂ := by
  ext j
  let j0 : Fin m := ⟨0, by omega⟩
  by_cases hj : j = j0
  · subst hj; exact h10.trans h20.symm
  · let u : Fin m → F := Pi.single j 1 - (a₁ j) • Pi.single j0 1
    have hu1 : u ∈ LinearMap.ker (wSum a₁) := by
      change ∑ t : Fin m, a₁ t * u t = 0
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [show a₁ j0 = 1 from h10, one_mul, sub_self]
    have hu1' : u ∈ LinearMap.ker (wSum a₂) := heq ▸ hu1
    have hu2 : ∑ t : Fin m, a₂ t * u t = 0 := hu1'
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at hu2
    rw [show a₂ j0 = 1 from h20, one_mul] at hu2
    exact (sub_eq_zero.1 hu2).symm
private noncomputable def co10 {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) {T : Submodule F (Fin m → F)}
    (hT : HasMinDist T 2 ∧ finrank F T = m - 1) :
    {Φ : (Fin (2 * m) → F) ≃ₗ[F] (Fin (2 * m) → F) //
      (∀ x, hammingNorm (Φ x) = hammingNorm x) ∧
        ((zeroSumHyperplane F m).map (doublingMap F m)).map Φ.toLinearMap =
          T.map (doublingMap F m)} := by
  have hex := (core_hp hm T).1 hT
  let a : Fin m → F := Classical.choose hex
  have ha := Classical.choose_spec hex
  have hmp : 0 < m := by omega
  let Φ : (Fin (2 * m) → F) ≃ₗ[F] (Fin (2 * m) → F) :=
    { toFun := fun x i => (a ⟨i.1 % m, Nat.mod_lt i.1 hmp⟩)⁻¹ * x i
      invFun := fun y i => a ⟨i.1 % m, Nat.mod_lt i.1 hmp⟩ * y i
      left_inv := fun x => funext fun i => by
        dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (ha.2.1 _), one_mul]
      right_inv := fun y => funext fun i => by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (ha.2.1 _), one_mul]
      map_add' := fun x y => funext fun i => mul_add _ _ _
      map_smul' := fun c x => funext fun i => by simp [mul_left_comm] }
  refine ⟨Φ, fun x => ?_, ?_⟩
  · unfold hammingNorm; congr 1; ext i
    have hnz : a ⟨i.1 % m, Nat.mod_lt i.1 hmp⟩ ≠ 0 := ha.2.1 _
    simp only [mem_filter, mem_univ, true_and, Φ, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, ne_eq, mul_eq_zero, inv_eq_zero, hnz, false_or]
  · ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨fun j => (a j)⁻¹ * u j, ?_, funext fun i => rfl⟩
      rw [ha.2.2]
      change ∑ j : Fin m, a j * ((a j)⁻¹ * u j) = 0
      have : ∀ j : Fin m, a j * ((a j)⁻¹ * u j) = u j := fun j => by
        rw [← mul_assoc, mul_inv_cancel₀ (ha.2.1 j), one_mul]
      simp_rw [this]
      exact hu
    · rintro ⟨v, hv, rfl⟩
      refine ⟨doublingMap F m (fun j => a j * v j), ⟨fun j => a j * v j, ?_, rfl⟩,
        funext fun i => ?_⟩
      · rw [ha.2.2] at hv; exact hv
      · change (a ⟨i.1 % m, _⟩)⁻¹ * (a ⟨i.1 % m, _⟩ * v ⟨i.1 % m, _⟩) = v ⟨i.1 % m, _⟩
        rw [← mul_assoc, inv_mul_cancel₀ (ha.2.1 _), one_mul]
private noncomputable def comaco {F : Type*} [Field F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) {T : Submodule F (Fin m → F)}
    (hT : HasMinDist T 2 ∧ finrank F T = m - 1) (d k : ℕ) :
    {C : Submodule F (Fin (2 * m) → F) //
        HasMinDist C d ∧ (zeroSumHyperplane F m).map (doublingMap F m) ≤ C ∧
          finrank F C = k} ≃
      {C : Submodule F (Fin (2 * m) → F) //
        HasMinDist C d ∧ T.map (doublingMap F m) ≤ C ∧ finrank F C = k} := by
  rcases co10 hm hT with ⟨Φ, hwt, hmap⟩
  have hwt_symm : ∀ y, hammingNorm (Φ.symm y) = hammingNorm y := fun y => by
    conv_rhs => rw [← Φ.apply_symm_apply y, hwt]
  refine
    { toFun := fun ⟨C, hd, hle, hfr⟩ =>
        ⟨C.map Φ.toLinearMap,
         by rintro _ ⟨c, hc, rfl⟩ hne
            rw [show Φ.toLinearMap c = Φ c from rfl, hwt c]
            exact hd c hc (fun h0 => hne (by simp [h0])), hmap ▸ Submodule.map_mono hle,
         (fr_map Φ.injective).trans hfr⟩
      invFun := fun ⟨C, hd, hle, hfr⟩ =>
        ⟨C.map Φ.symm.toLinearMap,
         by rintro _ ⟨c, hc, rfl⟩ hne
            rw [show Φ.symm.toLinearMap c = Φ.symm c from rfl, hwt_symm c]
            exact hd c hc (fun h0 => hne (by simp [h0])),
         by intro z hz
            have : Φ z ∈ C := hle (hmap ▸ ⟨z, hz, rfl⟩)
            exact ⟨Φ z, this, Φ.symm_apply_apply z⟩, (fr_map Φ.symm.injective).trans hfr⟩
      left_inv := fun ⟨C, _, _, _⟩ => Subtype.ext (by
        ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
        exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, h⟩ => by rw [← h]; simpa using hc,
          fun hx => ⟨Φ x, ⟨x, hx, rfl⟩, Φ.symm_apply_apply x⟩⟩)
      right_inv := fun ⟨C, _, _, _⟩ => Subtype.ext (by
        ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
        exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, h⟩ => by rw [← h]; simpa using hc,
          fun hx => ⟨Φ.symm x, ⟨x, hx, rfl⟩, Φ.apply_symm_apply x⟩⟩) }
private lemma qcoh3_ex
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} (hm : 2 ≤ m)
    (C : Submodule F (Fin (2 * m) → F)) :
    IsQDiagCoherent F m 3 C ↔
      HasMinDist C 3 ∧ ∃ T : Submodule F (Fin m → F), (HasMinDist T 2 ∧ finrank F T = m - 1) ∧
          C ⊓ diagonalSubspace F m = T.map (doublingMap F m) := by
  have hk2 : maxCodeDim F m ((3 + 1) / 2) = m - 1 := maditw F (by omega)
  rw [isiffi, hk2]
  refine and_congr_right fun hC => ⟨fun hfr => ?_, fun ⟨T, hT, heq⟩ => ?_⟩
  · let T := C.comap (doublingMap F m)
    have hTd : HasMinDist T 2 := by
      exact sfprha (s := 2) (d := 3) (by omega) hC
    have hTf : finrank F T = m - 1 :=
      (cofofi (s := 2) (by omega) C).symm.trans hfr
    refine ⟨T, ⟨hTd, hTf⟩, ?_⟩
    ext x; simp only [mem_inf, diagonalSubspace, foldDiagSubspace,
      LinearMap.mem_range, Submodule.mem_map, T, mem_comap, doublingMap]
    exact ⟨fun ⟨hx, u, hux⟩ => ⟨u, hux.symm ▸ hx, hux⟩, fun ⟨u, hu, hux⟩ => ⟨hux ▸ hu, u, hux⟩⟩
  · rw [heq, fr_map (dbl_inj F m), hT.2]
private lemma isthco
    {F : Type*} [Field F] [Finite F] [DecidableEq F] {m : ℕ} (hm : 2 ≤ m)
    {T : Submodule F (Fin m → F)} (hT : HasMinDist T 2 ∧ finrank F T = m - 1)
    (C : Submodule F (Fin (2 * m) → F)) (hC : HasMinDist C 3) :
    C ⊓ diagonalSubspace F m = T.map (doublingMap F m) ↔ T.map (doublingMap F m) ≤ C := by
  have hsub : T.map (doublingMap F m) ≤ diagonalSubspace F m :=
    fun _ ⟨u, _, hu⟩ => hu ▸ LinearMap.mem_range_self (doublingMap F m) u
  refine ⟨fun heq => heq ▸ inf_le_left,
    fun hle => (eq_of_le_of_finrank_eq (le_inf hle hsub) ?_).symm⟩
  have h1 : finrank F ↥(T.map (doublingMap F m)) = m - 1 :=
    (fr_map (dbl_inj F m)).trans hT.2
  have h2 : finrank F ↥(C ⊓ diagonalSubspace F m) ≤ m - 1 := by
    change finrank F ↥(C ⊓ foldDiagSubspace F 2 m) ≤ m - 1
    rw [cofofi (s := 2) (by omega) C]
    let _ : Fintype F := ofFinite F
    exact (le_mCD _ (sfprha (s := 2) (d := 3) (by omega) hC)).trans_eq
      (maditw F (by omega))
  have h3 := Submodule.finrank_mono (le_inf hle hsub)
  omega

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
  classical
  refine ⟨maditw F (by omega), ?_, ?_, ?_⟩
  · let Weights := {w : Fin (m - 1) → {x : F // x ≠ 0} // True}
    let mkA : (Fin (m - 1) → {x : F // x ≠ 0}) → (Fin m → F) := fun w j =>
      if h0 : j.1 = 0 then 1 else (w ⟨j.1 - 1, by omega⟩).1
    have hmk0 : ∀ w, mkA w ⟨0, by omega⟩ = 1 := fun _ => by simp [mkA]
    have hmknz : ∀ w j, mkA w j ≠ 0 := fun w j => by
      dsimp only [mkA]; split_ifs with h0
      · exact one_ne_zero
      · exact (w _).2
    let eqv : (Fin (m - 1) → {x : F // x ≠ 0}) ≃
        {T : Submodule F (Fin m → F) // HasMinDist T 2 ∧ finrank F T = m - 1} :=
      { toFun := fun w => ⟨LinearMap.ker (wSum (mkA w)),
          (core_hp hm _).2 ⟨mkA w, hmk0 w, hmknz w, rfl⟩⟩
        invFun := fun ⟨T, hT⟩ =>
          let a := Classical.choose ((core_hp hm T).1 hT)
          have ha := Classical.choose_spec ((core_hp hm T).1 hT)
          fun t => ⟨a ⟨t.1 + 1, by omega⟩, ha.2.1 _⟩
        left_inv := fun w => funext fun t => Subtype.ext (by
          let T := LinearMap.ker (wSum (mkA w))
          have hT : HasMinDist T 2 ∧ finrank F T = m - 1 :=
            (core_hp hm T).2 ⟨mkA w, hmk0 w, hmknz w, rfl⟩
          have ha := Classical.choose_spec ((core_hp hm T).1 hT)
          have heq := wehyun hm ha.1 (hmk0 w) ha.2.2.symm
          have ht := congrFun heq ⟨t.1 + 1, by omega⟩
          simpa [mkA, Nat.succ_ne_zero] using ht)
        right_inv := fun ⟨T, hT⟩ => Subtype.ext (by
          have ha := Classical.choose_spec ((core_hp hm T).1 hT)
          have hmk_eq : mkA (fun t => ⟨_, ha.2.1 ⟨t.1 + 1, by omega⟩⟩) =
              Classical.choose ((core_hp hm T).1 hT) := funext fun j => by
            by_cases h0 : j.1 = 0
            · simp only [mkA, h0, ↓reduceDIte]
              rw [show j = ⟨0, by omega⟩ from Fin.ext h0]; exact ha.1.symm
            · simp only [mkA, h0, ↓reduceDIte]
              exact congrArg _ (Fin.ext (by dsimp only; omega))
          dsimp only; rw [hmk_eq, ← ha.2.2]) }
    classical
    rw [← Nat.card_congr eqv, card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    exact congrArg (· ^ (m - 1)) (card_ne (0 : F))
  · intro C hC
    rcases (qcoh3_ex hm C).1 hC with ⟨_, T, hT, heq⟩
    refine ⟨T, ⟨hT, heq⟩, fun T' ⟨_, heq'⟩ => ?_⟩
    have hmap_eq : T'.map (doublingMap F m) = T.map (doublingMap F m) := heq'.symm.trans heq
    ext u
    constructor
    · intro hu
      rcases (hmap_eq ▸ ⟨u, hu, rfl⟩ : doublingMap F m u ∈ T.map (doublingMap F m)) with
        ⟨v, hv, hvu⟩
      exact dbl_inj F m hvu ▸ hv
    · intro hu
      rcases (hmap_eq.symm ▸ ⟨u, hu, rfl⟩ : doublingMap F m u ∈ T'.map (doublingMap F m)) with
        ⟨v, hv, hvu⟩
      exact dbl_inj F m hvu ▸ hv
  · intro T hTd hTf d k
    have hE : HasMinDist (zeroSumHyperplane F m) 2 ∧
        finrank F ↥(zeroSumHyperplane F m) = m - 1 :=
      (core_hp hm _).2
        ⟨fun _ => 1, rfl, fun _ => one_ne_zero, by
          ext u; simp [zeroSumHyperplane, wSum]⟩
    have hrew : ∀ (S : Submodule F (Fin m → F)), (HasMinDist S 2 ∧ finrank F S = m - 1) →
        ∀ C : Submodule F (Fin (2 * m) → F), (IsQDiagCoherent F m 3 C ∧ HasMinDist C d ∧
            C ⊓ diagonalSubspace F m = S.map (doublingMap F m) ∧ finrank F C = k) ↔
          (HasMinDist C (max 3 d) ∧ S.map (doublingMap F m) ≤ C ∧ finrank F C = k) := by
      intro S hS C
      have hd_iff : HasMinDist C 3 ∧ HasMinDist C d ↔ HasMinDist C (max 3 d) :=
        ⟨fun ⟨h3, hd'⟩ c hc h0 => max_le (h3 c hc h0) (hd' c hc h0),
         fun h => ⟨hamo h (le_max_left 3 d), hamo h (le_max_right 3 d)⟩⟩
      constructor
      · rintro ⟨hcoh, hd', heq, hfr⟩
        exact ⟨hd_iff.1 ⟨hcoh.1, hd'⟩, heq ▸ inf_le_left, hfr⟩
      · rintro ⟨hmd, hle, hfr⟩
        rcases hd_iff.2 hmd with ⟨h3, hd'⟩
        have heq := (isthco hm hS C h3).2 hle
        exact ⟨(qcoh3_ex hm C).2 ⟨h3, S, hS, heq⟩, hd', heq, hfr⟩
    symm
    exact Nat.card_congr
      ((Equiv.subtypeEquivRight (hrew _ hE)).trans
        ((comaco hm ⟨hTd, hTf⟩ (max 3 d) k).trans
          (Equiv.subtypeEquivRight (hrew T ⟨hTd, hTf⟩)).symm))

private lemma qpc_d3 {F : Type*} [Field F] [DecidableEq F]
    {n r : ℕ} (col : Fin n → Fin r → F) :
    HasMinDist (pcC col) 3 ↔
      (∀ i, col i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ a : F, col i ≠ a • col j := by
  constructor
  · intro hC
    refine ⟨fun i h0 => ?_, fun i j hij a ha => ?_⟩
    · have hmem : (Pi.single i 1 : Fin n → F) ∈ pcC col := by
        rw [mem_pc]; simp [Pi.single_apply, h0]
      have hne : (Pi.single i 1 : Fin n → F) ≠ 0 := fun h =>
        (one_ne_zero (α := F)) (by simpa using congrFun h i)
      have hw := hC _ hmem hne
      have hw1 : hammingNorm (Pi.single i (1 : F) : Fin n → F) = 1 :=
        (congrArg Finset.card (show (univ.filter fun t : Fin n =>
          (Pi.single i (1 : F) : Fin n → F) t ≠ 0) = {i} by
            ext t; simp [Pi.single_apply])).trans (card_singleton i)
      omega
    · let c : Fin n → F := Pi.single i 1 - a • Pi.single j 1
      have hmem : c ∈ pcC col := by
        rw [mem_pc]
        simp [c, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ha]
      have hne : c ≠ 0 := fun h => (one_ne_zero (α := F)) (by
        simpa [c, Pi.single_apply, hij.symm] using congrFun h i)
      have hw := hC c hmem hne
      have hle : hammingNorm c ≤ 2 := by
        have hsub : (univ.filter fun t : Fin n => c t ≠ 0) ⊆ {i, j} := fun t ht => by
          simp only [mem_filter, mem_univ, true_and, c, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, Pi.single_apply] at ht
          by_contra hnot
          simp only [mem_insert, mem_singleton, not_or] at hnot
          simp [hnot.1, hnot.2] at ht
        exact (card_le_card hsub).trans Finset.card_le_two
      omega
  · rintro ⟨hnz, hnprop⟩ c hc hc0
    rw [mem_pc] at hc
    by_contra hlt
    have hpos : 0 < hammingNorm c := hammingNorm_pos_iff.2 hc0
    let S := univ.filter fun i : Fin n => c i ≠ 0
    have hsum : ∑ i ∈ S, c i • col i = 0 := by
      rw [← hc, ← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin n => c i ≠ 0)]
      have h0 : ∑ i ∈ univ.filter (fun i : Fin n => ¬c i ≠ 0), c i • col i = 0 :=
        sum_eq_zero fun i hi => by simp [not_not.1 (mem_filter.1 hi).2]
      rw [h0, add_zero]
    have h12 : S.card = 1 ∨ S.card = 2 := by change hammingNorm c = 1 ∨ hammingNorm c = 2; omega
    rcases h12 with h1 | h2
    · rcases Finset.card_eq_one.1 h1 with ⟨i, hi⟩
      rw [hi, sum_singleton] at hsum
      have hci : c i ≠ 0 := (mem_filter.1 (show i ∈ S from hi ▸ Finset.mem_singleton_self
        i)).2
      exact hnz i ((smul_eq_zero.1 hsum).resolve_left hci)
    · rcases Finset.card_eq_two.1 h2 with ⟨i, j, hij, hi⟩
      rw [hi, Finset.sum_pair hij] at hsum
      have hci : c i ≠ 0 := (mem_filter.1 (show i ∈ S from hi ▸ Finset.mem_insert_self i
        _)).2
      have hrel : col i = (-(c i)⁻¹ * c j) • col j := by
        have h1 : c i • col i = -(c j • col j) := eq_neg_of_add_eq_zero_left hsum
        have := congrArg ((c i)⁻¹ • ·) h1
        simpa [inv_smul_smul₀ hci, smul_smul, neg_mul] using this
      exact hnprop i j hij _ hrel
private def PGPt (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : Type _ :=
  {L : Submodule F V // finrank F L = 1}
private instance instFiniteProjPoints (F V : Type*) [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] : Finite (PGPt F V) := by
  have : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (fun L : PGPt F V => (L.1 : Set V))
    fun _ _ h => Subtype.ext (SetLike.coe_injective h)
private lemma card_pg (F V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Nat.card (PGPt F V) * (card F - 1) =
      card F ^ finrank F V - 1 := by
  classical
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype V := ofFinite V
  let _ : Fintype (PGPt F V) := ofFinite _
  rw [card_eq_fintype_card]
  let unitsF := {a : F // a ≠ 0}
  let nzV := {v : V // v ≠ 0}
  have hgen : ∀ L : PGPt F V, ∃ v : V, v ≠ 0 ∧ span F {v} = L.1 := fun L => by
    rcases exists_mem_ne_zero_of_ne_bot
      (fun h : L.1 = ⊥ => by have := L.2; rw [h, finrank_bot F V] at this; omega) with ⟨v, hv, hv0⟩
    exact ⟨v, hv0, eq_of_le_of_finrank_eq
      ((span_singleton_le_iff_mem _ _).2 hv)
      ((finrank_span_singleton hv0).trans L.2.symm)⟩
  let gen : PGPt F V → V := fun L => Classical.choose (hgen L)
  have hgen_spec : ∀ L, gen L ≠ 0 ∧ span F {gen L} = L.1 :=
    fun L => Classical.choose_spec (hgen L)
  let eqv : PGPt F V × unitsF ≃ nzV :=
    { toFun := fun ⟨L, a⟩ => ⟨a.1 • gen L, smul_ne_zero a.2 (hgen_spec L).1⟩
      invFun := fun v =>
        let L : PGPt F V := ⟨span F {v.1}, finrank_span_singleton v.2⟩
        have hmem : v.1 ∈ span F {gen L} := by
          rw [(hgen_spec L).2]; exact subset_span (Set.mem_singleton v.1)
        let a := Classical.choose (mem_span_singleton.1 hmem)
        have ha : a • gen L = v.1 := Classical.choose_spec (mem_span_singleton.1 hmem)
        ⟨L, ⟨a, fun h0 => v.2 (by rw [← ha, h0, zero_smul])⟩⟩
      left_inv := fun ⟨L, a⟩ => by
        have hL : (⟨span F {a.1 • gen L},
            finrank_span_singleton (smul_ne_zero a.2 (hgen_spec L).1)⟩ : PGPt F V) = L :=
          Subtype.ext (by
            refine eq_of_le_of_finrank_eq
              ((span_singleton_le_iff_mem _ _).2
                ((hgen_spec L).2 ▸ Submodule.smul_mem _ a.1
                  (subset_span (Set.mem_singleton _))))
              ((finrank_span_singleton (smul_ne_zero a.2 (hgen_spec L).1)).trans L.2.symm))
        ext1
        · exact hL
        · refine Subtype.ext ?_
          set L' : PGPt F V := ⟨span F {a.1 • gen L},
            finrank_span_singleton (smul_ne_zero a.2 (hgen_spec L).1)⟩
          have hmem : a.1 • gen L ∈ span F {gen L'} := by
            rw [(hgen_spec L').2]; exact subset_span (Set.mem_singleton _)
          have ha' : Classical.choose (mem_span_singleton.1 hmem) • gen L =
              a.1 • gen L := by
            let c := Classical.choose (mem_span_singleton.1 hmem)
            have h0 : c • gen L' = a.1 • gen L :=
              Classical.choose_spec (mem_span_singleton.1 hmem)
            rwa [congrArg gen hL] at h0
          exact smul_left_injective F (hgen_spec L).1 ha'
      right_inv := fun v => Subtype.ext (by
        let L : PGPt F V := ⟨span F {v.1}, finrank_span_singleton v.2⟩
        have hmem : v.1 ∈ span F {gen L} := by
          rw [(hgen_spec L).2]; exact subset_span (Set.mem_singleton v.1)
        exact Classical.choose_spec (mem_span_singleton.1 hmem)) }
  have h1 := card_congr eqv
  have hVc : card V = card F ^ finrank F V := by
    rw [← card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
      card_eq_fintype_card]
  rw [card_prod, card_ne (0 : F), card_ne (0 : V), hVc] at h1
  exact h1
private lemma qsuon {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    (q - 1) ∣ (q ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    have hpos : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    refine ⟨q * t + 1, ?_⟩
    have : q ^ (k + 1) - 1 = q * (q ^ k - 1) + (q - 1) := by
      rw [pow_succ]; zify [hpos, show 1 ≤ q by omega,
        show 1 ≤ q ^ k * q from Nat.one_le_iff_ne_zero.2 (by positivity)]
      ring
    rw [this, ht]; ring
private lemma qamath (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 4 ≤ n) :
    maxCodeDim F n 3 = n - hammingRedundancy (card F) n := by
  classical
  let q := card F
  have hq : 2 ≤ q := one_lt_card
  set r₀ := hammingRedundancy q n
  rcases habo1 (q := q) (n := n) hq (by omega) with ⟨hr₀2, hlo, hhi⟩
  have hsp : ∀ C : Submodule F (Fin n → F), HasMinDist C 3 →
      n * (q - 1) ≤ q ^ (n - finrank F C) - 1 := fun C hC => by
    let ball : Finset (Fin n → F) := univ.filter fun v => hammingNorm v ≤ 1
    have hball : ball.card = 1 + n * (q - 1) := by
      have h0 : (0 : Fin n → F) ∈ ball := by simp [ball]
      rw [← Finset.card_erase_add_one h0, add_comm]
      congr 1
      let eqv : (Fin n × {a : F // a ≠ 0}) ≃ ↥(ball.erase 0) :=
        { toFun := fun ⟨i, a⟩ => ⟨Pi.single i a.1, mem_erase.2
            ⟨fun h => a.2 (by simpa using congrFun h i), mem_filter.2 ⟨mem_univ _, by
               have : hammingNorm (Pi.single i a.1 : Fin n → F) = 1 := by
                 rw [hammingNorm, show (univ.filter fun j : Fin n =>
                   (Pi.single i a.1 : Fin n → F) j ≠ 0) = {i} by
                   ext j; by_cases h : j = i <;> simp [h, a.2], card_singleton]
               omega⟩⟩⟩
          invFun := fun ⟨v, hv⟩ =>
            have hne : v ≠ 0 := (mem_erase.1 hv).1
            have hle1 : hammingNorm v ≤ 1 := (mem_filter.1 (mem_erase.1 hv).2).2
            have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.2 hne
            have hex : ∃ i, v i ≠ 0 := Function.ne_iff.1 hne
            let i := Classical.choose hex
            ⟨i, ⟨v i, Classical.choose_spec hex⟩⟩
          left_inv := fun ⟨i, a⟩ => by
            dsimp only
            have hne' : (Pi.single i a.1 : Fin n → F) ≠ 0 :=
              fun h => a.2 (by simpa using congrFun h i)
            let j := Classical.choose (Function.ne_iff.1 hne')
            have hj : (Pi.single i a.1 : Fin n → F) j ≠ 0 :=
              Classical.choose_spec (Function.ne_iff.1 hne')
            have hji : j = i := by
              by_contra hne; rw [Pi.single_eq_of_ne hne] at hj; exact hj rfl
            refine Prod.ext hji (Subtype.ext ?_)
            change (Pi.single i a.1 : Fin n → F) j = a.1; rw [hji, Pi.single_eq_same]
          right_inv := fun ⟨v, hv⟩ => Subtype.ext (funext fun j => by
            have hne : v ≠ 0 := (mem_erase.1 hv).1
            have hle1 : hammingNorm v ≤ 1 := (mem_filter.1 (mem_erase.1 hv).2).2
            have hi : v (Classical.choose (Function.ne_iff.1 hne)) ≠ 0 :=
              Classical.choose_spec (Function.ne_iff.1 hne)
            by_cases hji : j = Classical.choose (Function.ne_iff.1 hne)
            · subst hji; simp
            · simp only [Pi.single_eq_of_ne hji]
              by_contra hj
              have hj' : v j ≠ 0 := fun h => hj h.symm
              have h2 : 2 ≤ hammingNorm v := by
                have hpair : ({j, Classical.choose (Function.ne_iff.1 hne)} : Finset (Fin n)) ⊆
                    univ.filter (fun t => v t ≠ 0) := fun t ht => by
                  simp only [mem_insert, mem_singleton] at ht
                  rcases ht with rfl | rfl
                  · exact mem_filter.2 ⟨mem_univ _, hj'⟩
                  · exact mem_filter.2 ⟨mem_univ _, hi⟩
                have hc2 : ({j, Classical.choose (Function.ne_iff.1 hne)} : Finset _).card = 2 :=
                  card_pair hji
                exact hc2 ▸ card_le_card hpair
              omega) }
      rw [← card_coe, ← card_congr eqv, card_prod, Fintype.card_fin, card_ne (0 : F)]
    have hinj : Injective (fun x : ball => mkQ C x.1) := fun a b hab => by
      by_contra hne
      have hsub : a.1 - b.1 ≠ 0 := sub_ne_zero.2 fun h => hne (Subtype.ext h)
      have hmem : a.1 - b.1 ∈ C := (Submodule.Quotient.eq C).1 hab
      have hw := hC _ hmem hsub
      have ha : hammingNorm a.1 ≤ 1 := (mem_filter.1 a.2).2
      have hb : hammingNorm b.1 ≤ 1 := (mem_filter.1 b.2).2
      have htri : hammingNorm (a.1 - b.1) ≤ hammingNorm a.1 + hammingNorm b.1 := by
        have hd : hammingNorm (a.1 - b.1) = hammingDist a.1 b.1 := by
          simp only [hammingNorm, hammingDist, Pi.sub_apply, sub_ne_zero]
        rw [hd, ← hammingDist_zero_right a.1, ← hammingDist_zero_right b.1, hammingDist_comm b.1 0]
        exact hammingDist_triangle a.1 0 b.1
      omega
    have hle : ball.card ≤ q ^ (n - finrank F C) := by
      have h1 : ball.card ≤ card ((Fin n → F) ⧸ C) := by
        rw [← card_coe]; exact card_le_of_injective _ hinj
      have h2 : q ^ n = card ((Fin n → F) ⧸ C) * q ^ finrank F C := by
        have h0 := Submodule.card_eq_card_quotient_mul_card C
        have hA : Nat.card (Fin n → F) = q ^ n := by
          simp [card_eq_fintype_card, q]
        have hB : Nat.card ↥C = q ^ finrank F C := by
          rw [card_eq_fintype_card, card_eq_pow_finrank (K := F)]
        rw [hA, hB, card_eq_fintype_card] at h0; linarith
      have hqpos : 0 < q ^ finrank F C := Nat.pos_of_ne_zero (by positivity)
      have h3 : card ((Fin n → F) ⧸ C) = q ^ (n - finrank F C) := by
        rw [← Nat.pow_div (fr_le C) (by omega)]
        change card ((Fin n → F) ⧸ C) = q ^ n / q ^ finrank F C
        rw [h2, Nat.mul_div_cancel _ hqpos]
      exact h3 ▸ h1
    omega
  refine le_antisymm ?_ ?_
  · rw [maleif]
    intro C hC
    have h1 := hsp C hC
    by_contra hgt
    have hred : n - finrank F C ≤ r₀ - 1 := by omega
    have hpow : q ^ (n - finrank F C) ≤ q ^ (r₀ - 1) :=
      Nat.pow_le_pow_right (by omega) hred
    change n * (q - 1) ≤ q ^ r₀ - 1 at hlo
    change 3 ≤ r₀ → q ^ (r₀ - 1) - 1 < n * (q - 1) at hhi
    by_cases hr2 : r₀ = 2
    · rw [hr2, show 2 - 1 = 1 from rfl, pow_one] at hpow
      have h1 : n * (q - 1) ≤ 1 * (q - 1) := by omega
      have := Nat.le_of_mul_le_mul_right h1 (by omega); omega
    · have := hhi (by omega); omega
  · let PG := PGPt F (Fin r₀ → F)
    have : Fintype PG := ofFinite PG
    have hPG : card PG * (q - 1) = q ^ r₀ - 1 := by
      simpa [card_eq_fintype_card, finrank_fin_fun] using
        card_pg F (Fin r₀ → F)
    have hn_le : n ≤ card PG := by
      have : n * (q - 1) ≤ card PG * (q - 1) := by
        change n * (q - 1) ≤ q ^ r₀ - 1 at hlo; omega
      exact Nat.le_of_mul_le_mul_right this (by omega)
    let embPG : Fin n ↪ PG :=
      (Fin.castLEEmb hn_le).trans (equivFin PG).symm.toEmbedding
    have hgen : ∀ i : Fin n, ∃ v : Fin r₀ → F, v ≠ 0 ∧ span F {v} = (embPG i).1 :=
      fun i => by
        rcases exists_mem_ne_zero_of_ne_bot
          (fun h => by have hi : finrank F ↥(⊥ : Submodule F (Fin r₀ → F)) = 1 :=
                         h ▸ (embPG i).2
                       rw [finrank_bot] at hi; omega)
          with ⟨v, hv, hv0⟩
        exact ⟨v, hv0, eq_of_le_of_finrank_eq
          ((span_singleton_le_iff_mem _ _).2 hv)
          ((finrank_span_singleton hv0).trans (embPG i).2.symm)⟩
    let col : Fin n → Fin r₀ → F := fun i => Classical.choose (hgen i)
    have hcol : ∀ i, col i ≠ 0 ∧ span F {col i} = (embPG i).1 :=
      fun i => Classical.choose_spec (hgen i)
    have hdist : HasMinDist (pcC col) 3 :=
      (qpc_d3 col).2
        ⟨fun i => (hcol i).1, fun i j hij a ha => hij (embPG.injective (Subtype.ext (by
          have ha0 : a ≠ 0 := fun h0 => (hcol i).1 (by simp [ha, h0])
          rw [← (hcol i).2, ← (hcol j).2]
          refine eq_of_le_of_finrank_eq
            ((span_singleton_le_iff_mem _ _).2
              (ha ▸ Submodule.smul_mem _ a (subset_span (Set.mem_singleton _))))
            ((finrank_span_singleton (hcol i).1).trans
              (finrank_span_singleton (hcol j).1).symm))))⟩
    have hspan : span F (Set.range col) = ⊤ := by
      by_contra hne
      let W := span F (Set.range col)
      have hWlt : finrank F W ≤ r₀ - 1 := by
        have hle : finrank F W ≤ r₀ := by simpa using finrank_le W
        have hneq : finrank F W ≠ r₀ := fun he =>
          hne (eq_top_of_finrank_eq (by simpa using he))
        omega
      let toPGW : Fin n → PGPt F W := fun i =>
        let w : W := ⟨col i, subset_span ⟨i, rfl⟩⟩
        have hw0 : w ≠ 0 := fun h => (hcol i).1 (congrArg Subtype.val h)
        ⟨span F {w}, finrank_span_singleton hw0⟩
      have hto_inj : Injective toPGW := fun i j h => by
        have hmem : (⟨col i, subset_span ⟨i, rfl⟩⟩ : W) ∈
            span F {(⟨col j, subset_span ⟨j, rfl⟩⟩ : W)} := by
          change _ ∈ (toPGW j).1; rw [← h]
          exact subset_span (Set.mem_singleton _)
        rcases mem_span_singleton.1 hmem with ⟨a, ha⟩
        by_contra hij
        exact ((qpc_d3 col).1 hdist).2 i j hij a
          (congrArg Subtype.val ha).symm
      have : Fintype (PGPt F W) := ofFinite _
      have hn_leW : n ≤ card (PGPt F W) := by
        simpa using card_le_of_injective toPGW hto_inj
      have hPGW := card_pg F W
      rw [card_eq_fintype_card] at hPGW
      have hmul : n * (q - 1) ≤ q ^ (r₀ - 1) - 1 :=
        (Nat.mul_le_mul_right (q - 1) hn_leW).trans
          (hPGW.le.trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hWlt) 1))
      by_cases hr2 : r₀ = 2
      · rw [hr2, show 2 - 1 = 1 from rfl, pow_one] at hmul
        have := Nat.le_of_mul_le_mul_right (show n * (q - 1) ≤ 1 * (q - 1) by omega) (by omega)
        omega
      · exact absurd hmul (not_le.2 (hhi (by omega)))
    have hfr := fr_pc col hspan
    exact hfr ▸ le_mCD (pcC col) hdist
private def QDCol {F : Type*} [Field F] (r m : ℕ) (col : Fin (2 * m) → Fin r → F) : Prop :=
  (∀ i, col i ≠ 0) ∧
    (∀ i j, i ≠ j → ∀ a : F, col i ≠ a • col j) ∧
    ∀ j₁ j₂ : Fin m, col ⟨j₁.1, by omega⟩ + col ⟨m + j₁.1, by omega⟩ =
        col ⟨j₂.1, by omega⟩ + col ⟨m + j₂.1, by omega⟩
private lemma paqdEm {F : Type*} [Field F] [DecidableEq F]
    {r m : ℕ} (hm : 2 ≤ m) (col : Fin (2 * m) → Fin r → F) :
    (HasMinDist (pcC col) 3 ∧
        (zeroSumHyperplane F m).map (doublingMap F m) ≤ pcC col) ↔
      QDCol r m col := by
  have _ := hm
  rw [qpc_d3]
  refine ⟨fun ⟨⟨h1, h2⟩, hle⟩ => ⟨h1, h2, fun j₁ j₂ => ?_⟩, fun ⟨h1, h2, heq⟩ => ⟨⟨h1, h2⟩, ?_⟩⟩
  · by_cases hjj : j₁ = j₂
    · subst hjj; rfl
    · let u : Fin m → F := Pi.single j₁ 1 - Pi.single j₂ 1
      have hu : u ∈ zeroSumHyperplane F m := by
        change ∑ j : Fin m, u j = 0; simp [u, Finset.sum_sub_distrib]
      have hmem : doublingMap F m u ∈ pcC col := hle ⟨u, hu, rfl⟩
      rw [mem_pc] at hmem
      let eqv : Fin (m + m) ≃ Fin (2 * m) := finCongr (by omega)
      rw [← sum_comp eqv, Fin.sum_univ_add, ← sum_add_distrib] at hmem
      have hterm : ∀ j : Fin m,
          doublingMap F m u (eqv (Fin.castAdd m j)) • col (eqv (Fin.castAdd m j)) +
            doublingMap F m u (eqv (Fin.natAdd m j)) • col (eqv (Fin.natAdd m j)) =
          u j • (col ⟨j.1, by omega⟩ + col ⟨m + j.1, by omega⟩) := fun j => by
        have d1 : doublingMap F m u (eqv (Fin.castAdd m j)) = u j := dbl_fst u j
        have d2 : doublingMap F m u (eqv (Fin.natAdd m j)) = u j := dbl_snd u j
        rw [d1, d2, ← smul_add]; rfl
      simp only [hterm, u, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply,
        ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ↓reduceIte] at hmem
      exact sub_eq_zero.1 hmem
  · rintro _ ⟨u, hu, rfl⟩
    change ∑ j : Fin m, u j = 0 at hu
    rw [mem_pc]
    let e := col ⟨0, by omega⟩ + col ⟨m + 0, by omega⟩
    let eqv : Fin (m + m) ≃ Fin (2 * m) := finCongr (by omega)
    rw [← sum_comp eqv, Fin.sum_univ_add, ← sum_add_distrib]
    have hterm : ∀ j : Fin m,
        doublingMap F m u (eqv (Fin.castAdd m j)) • col (eqv (Fin.castAdd m j)) +
          doublingMap F m u (eqv (Fin.natAdd m j)) • col (eqv (Fin.natAdd m j)) =
        u j • e := fun j => by
      have d1 : doublingMap F m u (eqv (Fin.castAdd m j)) = u j := dbl_fst u j
      have d2 : doublingMap F m u (eqv (Fin.natAdd m j)) = u j := dbl_snd u j
      rw [d1, d2, ← smul_add]
      exact congrArg (u j • ·) (heq j ⟨0, by omega⟩)
    simp_rw [hterm, ← Finset.sum_smul, hu, zero_smul]
private abbrev OrdCM (F : Type*) (L m : ℕ) : Type _ :=
  {f : Fin m → Fin L × {p : F × F // p.1 ≠ p.2} //
    ∀ i j : Fin m, i ≠ j → (f i).1 = (f j).1 →
      (f i).2.1.1 ≠ (f j).2.1.1 ∧ (f i).2.1.1 ≠ (f j).2.1.2 ∧
      (f i).2.1.2 ≠ (f j).2.1.1 ∧ (f i).2.1.2 ≠ (f j).2.1.2}
private lemma caor (F : Type*) [Field F] [Fintype F] (L m : ℕ) :
    Nat.card (OrdCM F L m) =
      2 ^ m * Nat.factorial m * cliqueMatchingCount L (card F) m := by
  classical
  rw [card_eq_fintype_card]
  let q := card F
  let OrdK (k : ℕ) := OrdCM F 1 k
  have hsingle_ord : ∀ k : ℕ, 2 * k ≤ q →
      card (OrdK k) * Nat.factorial (q - 2 * k) = Nat.factorial q := fun k hkq => by
    let seq2k := {g : Fin (2 * k) → F // Injective g}
    have hseq : card seq2k * Nat.factorial (q - 2 * k) = Nat.factorial q := by
      have hinj_card : ∀ m : ℕ, m ≤ q →
          card (Fin m ↪ F) * Nat.factorial (q - m) = Nat.factorial q := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          have hstep : card (Fin (m + 1) ↪ F) =
              card (Fin m ↪ F) * (q - m) := by
            let eqE : (Fin (m + 1) ↪ F) ≃ Σ e : Fin m ↪ F, {x : F // x ∉ Set.range e} :=
              { toFun := fun f => ⟨⟨fun i => f i.castSucc, fun _ _ h => Fin.castSucc_inj.1 (f.2 h)⟩,
                  ⟨f (Fin.last m), fun ⟨i, hi⟩ => Fin.castSucc_ne_last i (f.2 hi)⟩⟩
                invFun := fun ⟨e, x⟩ => ⟨@Fin.lastCases m (fun _ => F) x.1 (fun i => e i),
                  fun a b => Fin.lastCases (Fin.lastCases (fun _ => rfl) fun j h => by
                      rw [Fin.lastCases_last, Fin.lastCases_castSucc] at h
                      exact (x.2 ⟨j, h.symm⟩).elim)
                    (fun i => Fin.lastCases (fun h => by
                        rw [Fin.lastCases_castSucc, Fin.lastCases_last] at h
                        exact (x.2 ⟨i, h⟩).elim)
                      fun j h => by
                        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at h
                        exact congrArg Fin.castSucc (e.2 h)) a b⟩
                left_inv := fun f => Function.Embedding.ext fun i => Fin.lastCases
                  (@Fin.lastCases_last m (fun _ => F) _ _)
                  (fun j => @Fin.lastCases_castSucc m (fun _ => F) _ _ j) i
                right_inv := fun ⟨e, x⟩ => by
                  have he' : (⟨fun i : Fin m =>
                      @Fin.lastCases m (fun _ => F) x.1 (fun j => e j) i.castSucc,
                      fun _ _ h => e.2 (show e _ = e _ by
                        simpa only [Fin.lastCases_castSucc] using h)⟩ : Fin m ↪ F) = e :=
                    Function.Embedding.ext fun i =>
                      @Fin.lastCases_castSucc m (fun _ => F) _ _ i
                  refine Sigma.ext he' ((Subtype.heq_iff_coe_eq fun y => ?_).2
                    (@Fin.lastCases_last m (fun _ => F) _ _))
                  have hf : (fun i : Fin m =>
                      @Fin.lastCases m (fun _ => F) x.1 (fun j => e j) i.castSucc) = ⇑e :=
                    funext fun i => @Fin.lastCases_castSucc m (fun _ => F) _ _ i
                  exact iff_of_eq (congrArg (fun g => y ∉ Set.range g) hf) }
            have hfc : ∀ e : Fin m ↪ F, card {x : F // x ∉ Set.range e} = q - m :=
              fun e => by
                rw [Fintype.card_subtype_compl, Fintype.card_range, Fintype.card_fin]
            rw [card_congr eqE, card_sigma,
              sum_congr rfl fun e _ => hfc e, sum_const, card_univ, smul_eq_mul]
          have hfac : (q - m) * Nat.factorial (q - (m + 1)) = Nat.factorial (q - m) := by
            obtain ⟨t, ht⟩ : ∃ t, q - m = t + 1 := ⟨q - (m + 1), by omega⟩
            rw [show q - (m + 1) = t by omega, ht, Nat.factorial_succ]
          rw [hstep, mul_assoc, hfac, ihm (by omega)]
      have hc : card {g : Fin (2 * k) → F // Injective g} =
          card (Fin (2 * k) ↪ F) :=
        card_congr ⟨fun g => ⟨g.1, g.2⟩, fun e => ⟨e, e.2⟩, fun _ => rfl, fun _ => rfl⟩
      rw [hc]; exact hinj_card (2 * k) hkq
    let eqOS : OrdK k ≃ seq2k :=
      { toFun := fun f => ⟨fun t =>
          let j : Fin k := ⟨t.1 / 2, by omega⟩
          if t.1 % 2 = 0 then (f.1 j).2.1.1 else (f.1 j).2.1.2, fun t₁ t₂ heq => by
            dsimp only at heq
            let j₁ : Fin k := ⟨t₁.1 / 2, by omega⟩
            let j₂ : Fin k := ⟨t₂.1 / 2, by omega⟩
            by_cases hjj : j₁ = j₂
            · change (if t₁.1 % 2 = 0 then (f.1 j₁).2.1.1 else (f.1 j₁).2.1.2) =
                (if t₂.1 % 2 = 0 then (f.1 j₂).2.1.1 else (f.1 j₂).2.1.2) at heq
              rw [← hjj] at heq
              have hdiv : t₁.1 / 2 = t₂.1 / 2 := Fin.mk.inj hjj
              by_cases p1 : t₁.1 % 2 = 0 <;> by_cases p2 : t₂.1 % 2 = 0 <;>
                simp only [p1, p2, ↓reduceIte] at heq
              · exact Fin.ext (by omega)
              · exact ((f.1 j₁).2.2 heq).elim
              · exact ((f.1 j₁).2.2 heq.symm).elim
              · exact Fin.ext (by omega)
            · have hd := f.2 j₁ j₂ hjj (Subsingleton.elim _ _)
              by_cases p1 : t₁.1 % 2 = 0 <;> by_cases p2 : t₂.1 % 2 = 0 <;>
                simp [p1, p2] at heq <;> tauto⟩
        invFun := fun g => ⟨fun j => (0, ⟨(g.1 ⟨2 * j.1, by omega⟩, g.1 ⟨2 * j.1 + 1, by omega⟩),
          fun h => by have := Fin.mk.inj (g.2 h); omega⟩), fun i j hij _ => by
            have hne_idx : ∀ a b : ℕ, (ha : a < 2 * k) → (hb : b < 2 * k) → a ≠ b →
                g.1 ⟨a, ha⟩ ≠ g.1 ⟨b, hb⟩ :=
              fun a b ha hb h he => h (Fin.mk.inj (g.2 he))
            have hijv : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
            exact ⟨hne_idx _ _ _ _ (by omega), hne_idx _ _ _ _ (by omega),
              hne_idx _ _ _ _ (by omega), hne_idx _ _ _ _ (by omega)⟩⟩
        left_inv := fun f => Subtype.ext (funext fun j => Prod.ext
          (Subsingleton.elim _ _) (Subtype.ext (Prod.ext
            (by dsimp only; have : (2 * j.1) % 2 = 0 := by omega
                have hd : (2 * j.1) / 2 = j.1 := by omega
                simp [this, hd])
            (by dsimp only; have : (2 * j.1 + 1) % 2 = 1 := by omega
                have hd : (2 * j.1 + 1) / 2 = j.1 := by omega
                simp [this, hd]))))
        right_inv := fun g => Subtype.ext (funext fun t => by
          dsimp only
          by_cases hp : t.1 % 2 = 0
          · simp only [hp, ↓reduceIte]; exact congrArg g.1 (Fin.ext (by dsimp only; omega))
          · simp only [hp, ↓reduceIte]; exact congrArg g.1 (Fin.ext (by dsimp only; omega))) }
    rwa [card_congr eqOS]
  have hsingle_formula : ∀ k : ℕ, k ≤ q / 2 →
      card (OrdK k) =
        2 ^ k * Nat.factorial k *
          (Nat.factorial q / (Nat.factorial (q - 2 * k) * 2 ^ k * Nat.factorial k)) := by
    intro k hk
    have h1 := hsingle_ord k (by omega)
    have h2k : 2 ^ k * Nat.factorial k ∣ Nat.factorial (2 * k) := by
      clear h1 hk; induction k with
      | zero => simp
      | succ k ih =>
        rcases ih with ⟨t, ht⟩
        refine ⟨(2 * k + 1) * t, ?_⟩
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
          ht, pow_succ, Nat.factorial_succ]
        ring
    rcases h2k with ⟨t, ht⟩
    have hqf : Nat.factorial q =
        (Nat.choose q (2 * k) * t) * (Nat.factorial (q - 2 * k) * 2 ^ k * Nat.factorial k) := by
      rw [← Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ q), ht]; ring
    have hpos : 0 < Nat.factorial (q - 2 * k) * 2 ^ k * Nat.factorial k := by positivity
    rw [hqf, Nat.mul_div_cancel _ hpos]
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) (h1.trans (by rw [hqf]; ring))
  induction L generalizing m with
  | zero =>
    cases m with
    | zero =>
      have : Unique (OrdCM F 0 0) :=
        { default := ⟨Fin.elim0, fun i => i.elim0⟩
          uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun i => i.elim0) }
      rw [Fintype.card_unique]; simp [cliqueMatchingCount]
    | succ m =>
      have : IsEmpty (OrdCM F 0 (m + 1)) := ⟨fun f => Fin.elim0 (f.1 0).1⟩
      rw [Fintype.card_eq_zero]; simp [cliqueMatchingCount]
  | succ L ih =>
    let lastSet : OrdCM F (L + 1) m → Finset (Fin m) :=
      fun f => univ.filter fun j => (f.1 j).1 = Fin.last L
    have htotal : card (OrdCM F (L + 1) m) =
        ∑ S : Finset (Fin m), Nat.card {f // lastSet f = S} := by
      rw [← card_eq_fintype_card,
        Nat.card_congr (Equiv.sigmaFiberEquiv lastSet).symm, Nat.card_sigma]
    have hfibS : ∀ S : Finset (Fin m), Nat.card {f // lastSet f = S} =
          card (OrdK S.card) * card (OrdCM F L (m - S.card)) := by
      intro S
      let eS : Fin S.card ≃ ↥S := (equivFinOfCardEq (card_coe S)).symm
      have hcSc : card ↥(univ \ S) = m - S.card := by
        rw [card_coe, Finset.card_sdiff_of_subset (subset_univ S), Finset.card_fin]
      let eSc : Fin (m - S.card) ≃ ↥(univ \ S) := (equivFinOfCardEq hcSc).symm
      let eqS : {f // lastSet f = S} ≃ OrdK S.card × OrdCM F L (m - S.card) :=
        { toFun := fun x =>
            (⟨fun a => (0, (x.1.1 (eS a).1).2), fun a b hab _ => by
                have ha : (x.1.1 (eS a).1).1 = Fin.last L := by
                  have hs : (eS a).1 ∈ lastSet x.1 := by rw [x.2]; exact (eS a).2
                  exact (mem_filter.1 hs).2
                have hb : (x.1.1 (eS b).1).1 = Fin.last L := by
                  have hs : (eS b).1 ∈ lastSet x.1 := by rw [x.2]; exact (eS b).2
                  exact (mem_filter.1 hs).2
                exact x.1.2 _ _ (fun h => hab (eS.injective (Subtype.ext h))) (ha.trans hb.symm)⟩,
             ⟨fun a =>
                have hne : (x.1.1 (eSc a).1).1 ≠ Fin.last L := fun hl => by
                  have hs : (eSc a).1 ∈ lastSet x.1 := mem_filter.2 ⟨mem_univ _, hl⟩
                  rw [x.2] at hs; exact (Finset.mem_sdiff.1 (eSc a).2).2 hs
                ((x.1.1 (eSc a).1).1.castPred hne, (x.1.1 (eSc a).1).2),
              fun a b hab he => x.1.2 _ _ (fun h => hab (eSc.injective (Subtype.ext h)))
                (by simpa using congrArg Fin.castSucc he)⟩)
          invFun := fun ⟨g, h⟩ =>
            ⟨⟨fun j => if hj : j ∈ S then (Fin.last L, (g.1 (eS.symm ⟨j, hj⟩)).2)
                else ((h.1 (eSc.symm ⟨j, Finset.mem_sdiff.2 ⟨mem_univ j, hj⟩⟩)).1.castSucc,
                  (h.1 (eSc.symm ⟨j, Finset.mem_sdiff.2 ⟨mem_univ j, hj⟩⟩)).2), fun i j hij he => by
                dsimp only at he ⊢
                split_ifs at he ⊢ with hi hj hj
                · exact g.2 _ _ (fun h' => hij (congrArg Subtype.val (eS.symm.injective h')))
                    (Subsingleton.elim _ _)
                · exact absurd he.symm (Fin.castSucc_ne_last _)
                · exact absurd he (Fin.castSucc_ne_last _)
                · exact h.2 _ _ (fun h' => hij (congrArg Subtype.val (eSc.symm.injective h')))
                    (Fin.castSucc_inj.1 he)⟩,
             by ext j; dsimp only [lastSet]
                by_cases hj : j ∈ S <;> simp [hj, Fin.castSucc_ne_last]⟩
          left_inv := fun ⟨f, hf⟩ => Subtype.ext (Subtype.ext (funext fun j => by
            by_cases hj : j ∈ S
            · have hl : (f.1 j).1 = Fin.last L :=
                (mem_filter.1 (show j ∈ lastSet f from hf ▸ hj)).2
              change (if h' : j ∈ S then (Fin.last L, (f.1 (eS (eS.symm ⟨j, h'⟩)).1).2) else _) = _
              rw [dif_pos hj, Equiv.apply_symm_apply]; exact Prod.ext hl.symm rfl
            · change (if h' : j ∈ S then _ else _) = f.1 j
              rw [dif_neg hj]; simp only [Equiv.apply_symm_apply, Fin.castSucc_castPred,
                Prod.mk.eta]))
          right_inv := fun ⟨g, h⟩ => Prod.ext
            (Subtype.ext (funext fun a => Prod.ext (Subsingleton.elim _ _) (by
              dsimp only; simp only [dif_pos (eS a).2, Subtype.coe_eta, Equiv.symm_apply_apply])))
            (Subtype.ext (funext fun a => by
              have hnot : (eSc a).1 ∉ S := (Finset.mem_sdiff.1 (eSc a).2).2
              dsimp only; simp only [dif_neg hnot, Subtype.coe_eta, Equiv.symm_apply_apply,
                Fin.castPred_castSucc, Prod.mk.eta])) }
      rw [← card_eq_fintype_card, ← card_eq_fintype_card (α := OrdCM _ _ _),
        ← Nat.card_prod]
      exact Nat.card_congr eqS
    have hvanish : ∀ k : ℕ, q / 2 < k → card (OrdK k) = 0 := fun k hk => by
      refine Fintype.card_eq_zero_iff.2 ⟨fun f => ?_⟩
      let g : Fin k × Bool → F := fun ⟨j, b⟩ => if b then (f.1 j).2.1.1 else (f.1 j).2.1.2
      have hginj : Injective g := by
        rintro ⟨i, b₁⟩ ⟨j, b₂⟩ heq
        by_cases hij : i = j
        · subst hij
          cases b₁ <;> cases b₂ <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at heq
          exacts [rfl, ((f.1 i).2.2 heq.symm).elim, ((f.1 i).2.2 heq).elim, rfl]
        · have hd := f.2 i j hij (Subsingleton.elim _ _)
          cases b₁ <;> cases b₂ <;> simp [g] at heq <;> tauto
      have hle := card_le_of_injective g hginj
      simp only [card_prod, Fintype.card_fin, Fintype.card_bool] at hle
      change k * 2 ≤ q at hle; omega
    rw [htotal]
    have hgrp : ∑ S : Finset (Fin m), Nat.card {f // lastSet f = S} =
        ∑ k ∈ Finset.range (m + 1), Nat.choose m k *
            (card (OrdK k) * card (OrdCM F L (m - k))) := by
      have hpart : (univ : Finset (Finset (Fin m))) =
          (Finset.range (m + 1)).biUnion
            (fun k => powersetCard k (univ : Finset (Fin m))) := by
        ext S; simp only [mem_univ, mem_biUnion, Finset.mem_range,
          mem_powersetCard, subset_univ, true_and, true_iff]
        exact ⟨S.card, Nat.lt_succ_of_le (by simpa using card_le_univ S), rfl⟩
      rw [hpart, Finset.sum_biUnion fun a _ b _ hne => disjoint_left.2 fun S ha hb =>
        hne ((mem_powersetCard.1 ha).2.symm.trans (mem_powersetCard.1 hb).2)]
      refine sum_congr rfl fun k _ => ?_
      have hcongr : ∀ S ∈ powersetCard k (univ : Finset (Fin m)), Nat.card {f // lastSet f = S} =
            card (OrdK k) * card (OrdCM F L (m - k)) := by
        intro S hS
        rw [hfibS S, (mem_powersetCard.1 hS).2]
      rw [sum_congr rfl hcongr, sum_const, Finset.card_powersetCard,
        Finset.card_fin, smul_eq_mul]
    rw [hgrp, cliqueMatchingCount, mul_sum]
    have hsub_rng : Finset.range (min (q / 2) m + 1) ⊆ Finset.range (m + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub_rng fun k hk hnot => by
      have hgt : q / 2 < k := by
        simp only [Finset.mem_range] at hk hnot; omega
      simp [hvanish k hgt]]
    refine sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hkq : k ≤ q / 2 := by omega
    have hkm : k ≤ m := by omega
    rw [hsingle_formula k hkq, ih (m - k)]
    have hch : Nat.choose m k * (Nat.factorial k * Nat.factorial (m - k)) = Nat.factorial m := by
      rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hkm
    have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
    set A := Nat.factorial q / (Nat.factorial (q - 2 * k) * 2 ^ k * Nat.factorial k)
    set B := cliqueMatchingCount L q (m - k)
    calc Nat.choose m k * (2 ^ k * Nat.factorial k * A * (2 ^ (m - k) * Nat.factorial (m - k) * B))
        = (2 ^ k * 2 ^ (m - k)) * (Nat.choose m k * (Nat.factorial k * Nat.factorial (m - k))) *
            (A * B) := by ring
      _ = 2 ^ m * Nat.factorial m * (A * B) := by rw [← hpow, hch]
private lemma clpoif {L q m : ℕ} :
    0 < cliqueMatchingCount L q m ↔ m ≤ L * (q / 2) := by
  induction L generalizing m with
  | zero =>
    cases m <;> simp [cliqueMatchingCount]
  | succ L ih =>
    rw [cliqueMatchingCount, Finset.sum_pos_iff]
    have hterm_pos : ∀ k ≤ q / 2,
        0 < Nat.factorial q / (Nat.factorial (q - 2 * k) * 2 ^ k * Nat.factorial k) := by
      intro k hk
      exact Nat.div_pos (by
        have hfact : ∀ Q K : ℕ, 2 * K ≤ Q →
            Nat.factorial (Q - 2 * K) * 2 ^ K * Nat.factorial K ≤ Nat.factorial Q := by
          intro Q K; induction K generalizing Q with
          | zero => intro _; simp
          | succ K ihK =>
            intro hKQ
            have h1 := ihK (Q - 2) (by omega)
            rw [show Q - 2 - 2 * K = Q - 2 * (K + 1) by omega] at h1
            have hQ : Nat.factorial Q = Q * (Q - 1) * Nat.factorial (Q - 2) := by
              obtain ⟨d, rfl⟩ : ∃ d, Q = d + 2 := ⟨Q - 2, by omega⟩
              simp [Nat.factorial_succ]; ring
            have h2K : 2 * (K + 1) ≤ Q * (Q - 1) :=
              (Nat.mul_one (2 * (K + 1))) ▸ Nat.mul_le_mul hKQ (by omega : 1 ≤ Q - 1)
            calc Nat.factorial (Q - 2 * (K + 1)) * 2 ^ (K + 1) * Nat.factorial (K + 1)
                = 2 * (K + 1) * (Nat.factorial (Q - 2 * (K + 1)) * 2 ^ K * Nat.factorial K) := by
                  rw [pow_succ, Nat.factorial_succ]; ring
              _ ≤ (Q * (Q - 1)) * Nat.factorial (Q - 2) := Nat.mul_le_mul h2K h1
              _ = Nat.factorial Q := hQ.symm
        exact hfact q k (by omega)) (by positivity)
    constructor
    · rintro ⟨k, hk, hpos⟩
      simp only [Finset.mem_range] at hk
      have h2 : 0 < cliqueMatchingCount L q (m - k) :=
        Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
      have hih := (ih (m := m - k)).1 h2
      rw [Nat.succ_mul]; omega
    · intro hle
      let k := min (q / 2) m
      refine ⟨k, Finset.mem_range.2 (by omega),
        Nat.mul_pos (hterm_pos k (min_le_left _ _)) ((ih (m := m - k)).2 ?_)⟩
      rw [Nat.succ_mul] at hle; omega
private lemma cais (F : Type*) [Field F] [Fintype F]
    {r m : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ m) :
    Nat.card {col : Fin (2 * m) → Fin r → F // QDCol r m col} =
      (card F ^ r - 1) *
        (2 ^ m * Nat.factorial m *
          cliqueMatchingCount ((card F ^ (r - 1) - 1) / (card F - 1))
            (card F) m) := by
  classical
  rw [card_eq_fintype_card]
  let q := card F
  have hq : 2 ≤ q := one_lt_card
  let L := (q ^ (r - 1) - 1) / (q - 1)
  let V := Fin r → F
  have he_ne : ∀ col : {c : Fin (2 * m) → V // QDCol r m c},
      col.1 ⟨0, by omega⟩ + col.1 ⟨m + 0, by omega⟩ ≠ 0 := fun col h0 => by
    have : col.1 ⟨0, by omega⟩ = (-1 : F) • col.1 ⟨m + 0, by omega⟩ := by
      simpa using eq_neg_of_add_eq_zero_left h0
    exact col.2.2.1 ⟨0, by omega⟩ ⟨m + 0, by omega⟩ (fun h => by have := Fin.mk.inj h; omega)
      (-1) this
  have hfiber : ∀ e : {v : V // v ≠ 0}, card {col : {c : Fin (2 * m) → V // QDCol r m c} //
        col.1 ⟨0, by omega⟩ + col.1 ⟨m + 0, by omega⟩ = e.1} =
      card (OrdCM F L m) := fun ⟨e, he0⟩ => by
    let E : Submodule F V := span F {e}
    let Q := V ⧸ E
    have hQdim : finrank F Q = r - 1 := by
      have h := finrank_quotient_add_finrank E
      have hV : finrank F V = r := finrank_fin_fun F
      change finrank F Q + finrank F E = finrank F V at h
      rw [finrank_span_singleton he0, hV] at h; omega
    let PG := PGPt F Q
    have : Fintype PG := ofFinite PG
    have hPGcard : card PG = L := by
      have hc := card_pg F Q
      rw [card_eq_fintype_card, hQdim] at hc
      exact (Nat.div_eq_of_eq_mul_left (by omega : 0 < q - 1) hc.symm).symm
    let ePG : Fin L ≃ PG := (equivFinOfCardEq hPGcard).symm
    have hlift : ∀ ℓ : Fin L, ∃ v : V, mkQ E v ≠ 0 ∧
        span F {mkQ E v} = (ePG ℓ).1 := fun ℓ => by
      rcases exists_mem_ne_zero_of_ne_bot
        (fun h : (ePG ℓ).1 = ⊥ => by have := (ePG ℓ).2; rw [h, finrank_bot F Q] at this; omega)
        with ⟨u, hu, hu0⟩
      rcases Submodule.Quotient.mk_surjective E u with ⟨v, rfl⟩
      exact ⟨v, hu0, eq_of_le_of_finrank_eq
        ((span_singleton_le_iff_mem _ _).2 hu)
        ((finrank_span_singleton hu0).trans (ePG ℓ).2.symm)⟩
    let vL : Fin L → V := fun ℓ => Classical.choose (hlift ℓ)
    have hvL : ∀ ℓ : Fin L, mkQ E (vL ℓ) ≠ 0 ∧
        span F {mkQ E (vL ℓ)} = (ePG ℓ).1 :=
      fun ℓ => Classical.choose_spec (hlift ℓ)
    let mkVec : Fin L → {p : F × F // p.1 ≠ p.2} → V :=
      fun ℓ p => (p.1.1 - p.1.2)⁻¹ • (vL ℓ + p.1.1 • e)
    have hmk_comp : ∀ (ℓ : Fin L) (p : {p : F × F // p.1 ≠ p.2}),
        e - mkVec ℓ p = (p.1.2 - p.1.1)⁻¹ • (vL ℓ + p.1.2 • e) := fun ℓ p => by
      have hd : p.1.1 - p.1.2 ≠ 0 := sub_ne_zero.2 p.2
      have hneg : (p.1.2 - p.1.1)⁻¹ = -(p.1.1 - p.1.2)⁻¹ := by
        rw [show p.1.2 - p.1.1 = -(p.1.1 - p.1.2) by ring, inv_neg]
      rw [hneg]
      dsimp only [mkVec]
      rw [smul_add, neg_smul, smul_add, smul_smul, smul_smul]
      have hcoeff : 1 - (p.1.1 - p.1.2)⁻¹ * p.1.1 = -((p.1.1 - p.1.2)⁻¹ * p.1.2) := by
        field_simp [hd]; ring
      calc e - ((p.1.1 - p.1.2)⁻¹ • vL ℓ + ((p.1.1 - p.1.2)⁻¹ * p.1.1) • e)
          = -((p.1.1 - p.1.2)⁻¹ • vL ℓ) + (1 - (p.1.1 - p.1.2)⁻¹ * p.1.1) • e := by
            rw [sub_smul, one_smul]; abel
        _ = -((p.1.1 - p.1.2)⁻¹ • vL ℓ + ((p.1.1 - p.1.2)⁻¹ * p.1.2) • e) := by
            rw [hcoeff, neg_smul, neg_add]
    have hray_eq : ∀ (ℓ₁ ℓ₂ : Fin L) (c₁ c₂ t₁ t₂ : F) (a : F), c₁ ≠ 0 → c₂ ≠ 0 →
        c₁ • (vL ℓ₁ + t₁ • e) = a • (c₂ • (vL ℓ₂ + t₂ • e)) →
        ℓ₁ = ℓ₂ ∧ t₁ = t₂ := by
      intro ℓ₁ ℓ₂ c₁ c₂ t₁ t₂ a hc₁ hc₂ heq
      have hq_eq := congrArg (mkQ E) heq
      have hmk_e : mkQ E e = 0 :=
        (Submodule.Quotient.mk_eq_zero E).2 (subset_span (Set.mem_singleton e))
      simp only [map_smul, map_add, hmk_e, smul_zero, add_zero] at hq_eq
      have ha0 : a ≠ 0 := fun h0 => by
        rw [h0, zero_smul] at hq_eq
        exact (hvL ℓ₁).1 ((smul_eq_zero.1 hq_eq).resolve_left hc₁)
      have hℓ : ℓ₁ = ℓ₂ := ePG.injective (Subtype.ext (by
        rw [← (hvL ℓ₁).2, ← (hvL ℓ₂).2]
        have hrel : mkQ E (vL ℓ₁) = (c₁⁻¹ * (a * c₂)) • mkQ E (vL ℓ₂) := by
          have := congrArg (c₁⁻¹ • ·) hq_eq
          simpa [inv_smul_smul₀ hc₁, smul_smul] using this
        exact eq_of_le_of_finrank_eq
          ((span_singleton_le_iff_mem _ _).2
            (hrel ▸ Submodule.smul_mem _ _ (subset_span (Set.mem_singleton _))))
          ((finrank_span_singleton (hvL ℓ₁).1).trans
            (finrank_span_singleton (hvL ℓ₂).1).symm)))
      subst hℓ
      have hca : c₁ = a * c₂ := smul_left_injective F (hvL ℓ₁).1 (by simpa [smul_smul] using hq_eq)
      rw [smul_smul, ← hca] at heq
      have hinner := add_left_cancel (smul_right_injective V hc₁ heq)
      exact ⟨rfl, smul_left_injective F he0 hinner⟩
    have hray_nz : ∀ (ℓ : Fin L) (c t : F), c ≠ 0 → c • (vL ℓ + t • e) ≠ 0 := fun ℓ c t hc h0 => by
      have hq0 := congrArg (mkQ E) h0
      have hmk_e : mkQ E e = 0 :=
        (Submodule.Quotient.mk_eq_zero E).2 (subset_span (Set.mem_singleton e))
      simp only [map_smul, map_add, hmk_e, smul_zero, add_zero, map_zero] at hq0
      exact (hvL ℓ).1 ((smul_eq_zero.1 hq0).resolve_left hc)
    have hdecomp : ∀ v : V, mkQ E v ≠ 0 → (∀ a : F, v ≠ a • (e - v)) →
        ∃ (ℓ : Fin L) (p : {p : F × F // p.1 ≠ p.2}), mkVec ℓ p = v := fun v hv hnprop => by
      let ℓ : Fin L := ePG.symm ⟨span F {mkQ E v}, finrank_span_singleton hv⟩
      have hmem : mkQ E v ∈ span F {mkQ E (vL ℓ)} := by
        rw [(hvL ℓ).2]
        have he : (ePG ℓ).1 = span F {mkQ E v} :=
          congrArg Subtype.val (ePG.apply_symm_apply _)
        rw [he]; exact subset_span (Set.mem_singleton _)
      rcases mem_span_singleton.1 hmem with ⟨α, hα⟩
      have hα0 : α ≠ 0 := fun h0 => hv (by rw [← hα, h0, zero_smul])
      have hdiffE : α⁻¹ • v - vL ℓ ∈ E := (Submodule.Quotient.eq E).1 (by
        change mkQ E (α⁻¹ • v) = mkQ E (vL ℓ)
        rw [map_smul, ← hα, inv_smul_smul₀ hα0])
      rcases mem_span_singleton.1 hdiffE with ⟨t, ht⟩
      have hv_eq : v = α • (vL ℓ + t • e) := by
        have : α⁻¹ • v = vL ℓ + t • e := by rw [ht]; abel
        have := congrArg (α • ·) this
        rwa [smul_inv_smul₀ hα0] at this
      let t' : F := t - α⁻¹
      have htt' : t ≠ t' := fun h => (inv_ne_zero hα0) (by
        have h1 : t - t = t - t' := congrArg (t - ·) h; simpa [t'] using h1.symm)
      have hinv : (t - t')⁻¹ = α := by simp [t']
      exact ⟨ℓ, ⟨(t, t'), htt'⟩, by dsimp only [mkVec]; rw [hinv, hv_eq]⟩
    have hexPair : ∀ (col : {c : Fin (2 * m) → V // QDCol r m c}),
        col.1 ⟨0, by omega⟩ + col.1 ⟨m + 0, by omega⟩ = e → ∀ j : Fin m,
        ∃ x : Fin L × {p : F × F // p.1 ≠ p.2}, mkVec x.1 x.2 = col.1 ⟨j.1, by omega⟩ := by
      intro col hce j
      have hcj : col.1 ⟨m + j.1, by omega⟩ = e - col.1 ⟨j.1, by omega⟩ :=
        eq_sub_of_add_eq' ((col.2.2.2 j ⟨0, by omega⟩).trans hce)
      rcases hdecomp (col.1 ⟨j.1, by omega⟩)
        (fun hq0 => by
          rcases mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero E).1 hq0)
            with ⟨t, ht⟩
          have ht0 : t ≠ 0 := fun h0 => col.2.1 ⟨j.1, by omega⟩ (by simp [← ht, h0])
          exact col.2.2.1 ⟨m + j.1, by omega⟩ ⟨j.1, by omega⟩
            (fun h => by have := Fin.mk.inj h; omega) ((1 - t) * t⁻¹)
            (by rw [hcj, ← ht, smul_smul, mul_assoc, inv_mul_cancel₀ ht0, mul_one,
                  sub_smul, one_smul]))
        (fun a ha => col.2.2.1 ⟨j.1, by omega⟩ ⟨m + j.1, by omega⟩
          (fun h => by have := Fin.mk.inj h; omega) a (by rwa [hcj])) with ⟨ℓ, p, hp⟩
      exact ⟨(ℓ, p), hp⟩
    let invPair (col : {c : Fin (2 * m) → V // QDCol r m c})
        (hce : col.1 ⟨0, by omega⟩ + col.1 ⟨m + 0, by omega⟩ = e) (j : Fin m) :=
      Classical.choose (hexPair col hce j)
    have hinvPair (col : {c : Fin (2 * m) → V // QDCol r m c})
        (hce : col.1 ⟨0, by omega⟩ + col.1 ⟨m + 0, by omega⟩ = e) (j : Fin m) :
        mkVec (invPair col hce j).1 (invPair col hce j).2 = col.1 ⟨j.1, by omega⟩ :=
      Classical.choose_spec (hexPair col hce j)
    let fwd : OrdCM F L m →
        {col : {c : Fin (2 * m) → V // QDCol r m c} //
          col.1 ⟨0, by omega⟩ + col.1 ⟨m + 0, by omega⟩ = e} := fun f =>
          let col : Fin (2 * m) → V := fun i =>
            if h : i.1 < m then mkVec (f.1 ⟨i.1, h⟩).1 (f.1 ⟨i.1, h⟩).2
            else e - mkVec (f.1 ⟨i.1 - m, by omega⟩).1 (f.1 ⟨i.1 - m, by omega⟩).2
          have hrep : ∀ i : Fin (2 * m),
              let j : Fin m := if h : i.1 < m then ⟨i.1, h⟩ else ⟨i.1 - m, by omega⟩
              let t : F := if i.1 < m then (f.1 j).2.1.1 else (f.1 j).2.1.2
              ∃ c : F, c ≠ 0 ∧ col i = c • (vL (f.1 j).1 + t • e) := fun i => by
            by_cases hi : i.1 < m
            · simp only [hi, ↓reduceDIte, ↓reduceIte, col]
              exact ⟨_, inv_ne_zero (sub_ne_zero.2 (f.1 ⟨i.1, hi⟩).2.2), rfl⟩
            · simp only [hi, ↓reduceDIte, ↓reduceIte, col, hmk_comp]
              exact ⟨_, inv_ne_zero (sub_ne_zero.2 (f.1 ⟨i.1 - m, by omega⟩).2.2.symm), rfl⟩
          have hsum_j : ∀ j : Fin m, col ⟨j.1, by omega⟩ + col ⟨m + j.1, by omega⟩ = e :=
            fun j => by
              have hge : ¬(m + j.1 < m) := by omega
              simp [col, j.2, hge]
          ⟨⟨col, fun i => by
              rcases hrep i with ⟨c, hc, hci⟩; rw [hci]; exact hray_nz _ _ _ hc,
            fun i₁ i₂ hne a ha => by
              rcases hrep i₁ with ⟨c₁, hc₁, hi₁⟩
              rcases hrep i₂ with ⟨c₂, hc₂, hi₂⟩
              rw [hi₁, hi₂] at ha
              rcases hray_eq _ _ _ _ _ _ a hc₁ hc₂ ha with ⟨hℓ, ht⟩
              by_cases b1 : i₁.1 < m <;> by_cases b2 : i₂.1 < m <;>
                simp only [b1, b2, ↓reduceDIte, ↓reduceIte] at hℓ ht
              · by_cases hjj : (⟨i₁.1, b1⟩ : Fin m) = ⟨i₂.1, b2⟩
                · exact hne (Fin.ext (Fin.mk.inj hjj))
                · exact (f.2 _ _ hjj hℓ).1 ht
              · by_cases hjj : (⟨i₁.1, b1⟩ : Fin m) = ⟨i₂.1 - m, by omega⟩
                · rw [← hjj] at ht; exact (f.1 _).2.2 ht
                · exact (f.2 _ _ hjj hℓ).2.1 ht
              · by_cases hjj : (⟨i₁.1 - m, by omega⟩ : Fin m) = ⟨i₂.1, b2⟩
                · rw [← hjj] at ht; exact (f.1 _).2.2 ht.symm
                · exact (f.2 _ _ hjj hℓ).2.2.1 ht
              · by_cases hjj : (⟨i₁.1 - m, by omega⟩ : Fin m) = ⟨i₂.1 - m, by omega⟩
                · have := Fin.mk.inj hjj; exact hne (Fin.ext (by omega))
                · exact (f.2 _ _ hjj hℓ).2.2.2 ht, fun j₁ j₂ => (hsum_j j₁).trans (hsum_j j₂).symm⟩,
           hsum_j ⟨0, by omega⟩⟩
    let eqv : OrdCM F L m ≃
        {col : {c : Fin (2 * m) → V // QDCol r m c} //
          col.1 ⟨0, by omega⟩ + col.1 ⟨m + 0, by omega⟩ = e} :=
      { toFun := fwd
        invFun := fun ⟨col, hce⟩ =>
          let fn : Fin m → Fin L × {p : F × F // p.1 ≠ p.2} := fun j => invPair col hce j
          have hcomp_j : ∀ j : Fin m, col.1 ⟨m + j.1, by omega⟩ = e - col.1 ⟨j.1, by omega⟩ :=
            fun j => eq_sub_of_add_eq' ((col.2.2.2 j ⟨0, by omega⟩).trans hce)
          have hfn : ∀ j : Fin m, mkVec (fn j).1 (fn j).2 = col.1 ⟨j.1, by omega⟩ :=
            fun j => hinvPair col hce j
          ⟨fn, fun i j hij hℓ => by
            have hij1 : (⟨i.1, by omega⟩ : Fin (2 * m)) ≠ ⟨j.1, by omega⟩ :=
              fun h => hij (Fin.ext (Fin.mk.inj h))
            have hij2 : (⟨i.1, by omega⟩ : Fin (2 * m)) ≠ ⟨m + j.1, by omega⟩ :=
              fun h => by have := Fin.mk.inj h; omega
            have hij3 : (⟨m + i.1, by omega⟩ : Fin (2 * m)) ≠ ⟨j.1, by omega⟩ :=
              fun h => by have := Fin.mk.inj h; omega
            have hij4 : (⟨m + i.1, by omega⟩ : Fin (2 * m)) ≠ ⟨m + j.1, by omega⟩ :=
              fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega))
            have mk_prop : ∀ {ℓ : Fin L} {c₁ c₂ t : F}, c₁ ≠ 0 → c₂ ≠ 0 →
                c₁ • (vL ℓ + t • e) = (c₁ * c₂⁻¹) • (c₂ • (vL ℓ + t • e)) :=
              fun hc₁ hc₂ => by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc₂, mul_one]
            have ci1 : ((fn i).2.1.1 - (fn i).2.1.2)⁻¹ ≠ 0 :=
              inv_ne_zero (sub_ne_zero.2 (fn i).2.2)
            have ci2 : ((fn i).2.1.2 - (fn i).2.1.1)⁻¹ ≠ 0 :=
              inv_ne_zero (sub_ne_zero.2 (fn i).2.2.symm)
            have cj1 : ((fn j).2.1.1 - (fn j).2.1.2)⁻¹ ≠ 0 :=
              inv_ne_zero (sub_ne_zero.2 (fn j).2.2)
            have cj2 : ((fn j).2.1.2 - (fn j).2.1.1)⁻¹ ≠ 0 :=
              inv_ne_zero (sub_ne_zero.2 (fn j).2.2.symm)
            have hnp : ∀ {i₁ i₂ : Fin (2 * m)} {ℓ₁ ℓ₂ : Fin L} {c₁ c₂ t₁ t₂ : F},
                i₁ ≠ i₂ → c₁ ≠ 0 → c₂ ≠ 0 → col.1 i₁ = c₁ • (vL ℓ₁ + t₁ • e) →
                col.1 i₂ = c₂ • (vL ℓ₂ + t₂ • e) → ℓ₁ = ℓ₂ → t₁ ≠ t₂ :=
              fun {_ _ _ _ c₁ c₂ _ _} hij' hc₁ hc₂ h1 h2 hℓ' ht => col.2.2.1 _ _ hij' (c₁ * c₂⁻¹)
                (by rw [h1, h2, hℓ', ht]; exact mk_prop hc₁ hc₂)
            exact ⟨hnp hij1 ci1 cj1 (hfn i).symm (hfn j).symm hℓ,
              hnp hij2 ci1 cj2 (hfn i).symm ((hcomp_j j).trans ((congrArg (e - ·) (hfn
                j).symm).trans
                (hmk_comp _ _))) hℓ,
              hnp hij3 ci2 cj1 ((hcomp_j i).trans ((congrArg (e - ·) (hfn i).symm).trans
                (hmk_comp _ _))) (hfn j).symm hℓ,
              hnp hij4 ci2 cj2 ((hcomp_j i).trans ((congrArg (e - ·) (hfn i).symm).trans
                (hmk_comp _ _))) ((hcomp_j j).trans ((congrArg (e - ·) (hfn j).symm).trans
                (hmk_comp _ _))) hℓ⟩⟩
        left_inv := fun f => Subtype.ext (funext fun j => by
          have hmk_inj : ∀ ℓ₁ p₁ ℓ₂ p₂, mkVec ℓ₁ p₁ = mkVec ℓ₂ p₂ → ℓ₁ = ℓ₂ ∧ p₁ = p₂ := by
            intro ℓ₁ p₁ ℓ₂ p₂ heq
            have c1 : (p₁.1.1 - p₁.1.2)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 p₁.2)
            have c2 : (p₂.1.1 - p₂.1.2)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 p₂.2)
            rcases hray_eq ℓ₁ ℓ₂ _ _ p₁.1.1 p₂.1.1 1 c1 c2
              (by dsimp only [mkVec] at heq; rw [one_smul]; exact heq) with ⟨rfl, ht1⟩
            have hc := congrArg (e - ·) heq
            rw [hmk_comp, hmk_comp] at hc
            have c1' : (p₁.1.2 - p₁.1.1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 p₁.2.symm)
            have c2' : (p₂.1.2 - p₂.1.1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 p₂.2.symm)
            rcases hray_eq ℓ₁ ℓ₁ _ _ p₁.1.2 p₂.1.2 1 c1' c2'
              (by rw [one_smul]; exact hc) with ⟨_, ht2⟩
            exact ⟨rfl, Subtype.ext (Prod.ext ht1 ht2)⟩
          have h1 : mkVec (invPair (fwd f).1 (fwd f).2 j).1 (invPair (fwd f).1 (fwd f).2 j).2 =
              mkVec (f.1 j).1 (f.1 j).2 := (hinvPair (fwd f).1 (fwd f).2 j).trans (dif_pos j.2)
          rcases hmk_inj _ _ _ _ h1 with ⟨hℓ, hp⟩
          exact Prod.ext hℓ hp)
        right_inv := fun ⟨col, hce⟩ => Subtype.ext (Subtype.ext (funext fun i => by
          dsimp only [fwd]
          by_cases hi : i.1 < m
          · simp only [hi, ↓reduceDIte]; exact hinvPair col hce ⟨i.1, hi⟩
          · simp only [hi, ↓reduceDIte]
            have hge : m ≤ i.1 := Nat.le_of_not_lt hi
            have hlt : i.1 - m < m := by have := i.2; omega
            have h1 := hinvPair col hce ⟨i.1 - m, hlt⟩
            have hsum : col.1 ⟨i.1 - m, by omega⟩ + col.1 ⟨m + (i.1 - m), by omega⟩ = e :=
              (col.2.2.2 ⟨i.1 - m, hlt⟩ ⟨0, by omega⟩).trans hce
            have hci : col.1 ⟨m + (i.1 - m), by omega⟩ = col.1 i :=
              congrArg col.1 (Fin.ext (by dsimp only; omega))
            exact (congrArg (e - ·) h1).trans ((eq_sub_of_add_eq' hsum).symm.trans hci))) }
    exact (card_congr eqv).symm
  rw [← card_congr
      (Equiv.sigmaFiberEquiv fun col : {c : Fin (2 * m) → V // QDCol r m c} =>
        (⟨col.1 ⟨0, by omega⟩ + col.1 ⟨m + 0, by omega⟩, he_ne col⟩ : {v : V // v ≠ 0})),
    card_sigma]
  have hfib' : ∀ e : {v : V // v ≠ 0}, card {col : {c : Fin (2 * m) → V // QDCol r m c} //
        (⟨col.1 ⟨0, by omega⟩ + col.1 ⟨m + 0, by omega⟩, he_ne col⟩ : {v : V // v ≠ 0}) = e} =
      card (OrdCM F L m) := fun e =>
    (card_congr (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff)).trans (hfiber e)
  rw [sum_congr rfl fun e _ => hfib' e, sum_const, card_univ, smul_eq_mul,
    card_ne (0 : V), show card V = card F ^ r by simp [V],
    ← card_eq_fintype_card (α := OrdCM F L m), caor]
private lemma qalica {q r m : ℕ} (hq : 2 ≤ q) (hr : 2 ≤ r) :
    m ≤ ((q ^ (r - 1) - 1) / (q - 1)) * (q / 2) ↔
      (if q % 2 = 0 then 2 * m * (q - 1) ≤ q ^ r - 1 else 2 * m ≤ q ^ (r - 1) - 1) := by
  rcases qsuon hq (r - 1) with ⟨L, hL⟩
  have hLdiv : (q ^ (r - 1) - 1) / (q - 1) = L := by
    rw [hL, Nat.mul_div_cancel_left _ (by omega)]
  rw [hLdiv]
  have hpos1 : 1 ≤ q ^ (r - 1) := Nat.one_le_pow (r - 1) q (by omega)
  have hqr : q ^ r = q * q ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  have hqr1 : q ^ r - 1 = q * (q ^ (r - 1) - 1) + (q - 1) := by
    rw [hqr]; zify [hpos1, show 1 ≤ q by omega,
      show 1 ≤ q * q ^ (r - 1) from Nat.one_le_iff_ne_zero.2 (by positivity)]
    ring
  split_ifs with hev
  · have hq2 : q = 2 * (q / 2) := by omega
    rw [hqr1, hL]
    have hrhs : q * ((q - 1) * L) + (q - 1) = (q * L + 1) * (q - 1) := by ring
    rw [hrhs]
    constructor
    · intro hm
      have : 2 * m ≤ q * L + 1 := by nlinarith
      exact Nat.mul_le_mul_right (q - 1) this
    · intro hm
      have h1 : 2 * m ≤ q * L + 1 := Nat.le_of_mul_le_mul_right hm (by omega)
      have heven_qL : 2 * (L * (q / 2)) = q * L := by
        calc 2 * (L * (q / 2)) = (2 * (q / 2)) * L := by ring
          _ = q * L := by rw [← hq2]
      omega
  · have hq2 : q - 1 = 2 * (q / 2) := by omega
    rw [hL]
    have : (q - 1) * L = 2 * (L * (q / 2)) := by rw [hq2]; ring
    omega
private lemma exisif (F : Type*) [Field F] [Fintype F]
    {r m : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ m) :
    (∃ col : Fin (2 * m) → Fin r → F, QDCol r m col) ↔
      (if card F % 2 = 0 then
        2 * m * (card F - 1) ≤ card F ^ r - 1
      else
        2 * m ≤ card F ^ (r - 1) - 1) := by
  classical
  have hq : 2 ≤ card F := one_lt_card
  have hcard := cais F hr hm
  rw [← nonempty_subtype, ← Fintype.card_pos_iff, ← card_eq_fintype_card, hcard]
  have hqr : 0 < card F ^ r - 1 := by
    have : 4 ≤ card F ^ r :=
      le_trans (show 4 = 2 ^ 2 from rfl).le
        ((Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) hr))
    omega
  have h2m : 0 < 2 ^ m * Nat.factorial m :=
    Nat.mul_pos (by positivity) (Nat.factorial_pos m)
  rw [Nat.mul_pos_iff_of_pos_left hqr, Nat.mul_pos_iff_of_pos_left h2m, clpoif, qalica hq hr]
private lemma qadico {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 2 ≤ m)
    {col : Fin (2 * m) → Fin (qaryDiagRedundancy (card F) m) → F}
    (hcol : QDCol (qaryDiagRedundancy (card F) m) m col) :
    span F (Set.range col) = ⊤ := by
  let q := card F
  have hq : 2 ≤ q := one_lt_card
  let r₀ := hammingRedundancy q (2 * m)
  let r := qaryDiagRedundancy q m
  rcases habo1 (q := q) (n := 2 * m) hq (by omega) with ⟨hr₀2, hlo, hhi⟩
  change 2 ≤ r₀ at hr₀2
  change 2 * m * (q - 1) ≤ q ^ r₀ - 1 at hlo
  change 3 ≤ r₀ → q ^ (r₀ - 1) - 1 < 2 * m * (q - 1) at hhi
  by_contra hne
  let S := span F (Set.range col)
  have hSlt : finrank F S ≤ r - 1 := by
    have hle : finrank F S ≤ r := by simpa [r] using finrank_le S
    have hneq : finrank F S ≠ r := fun he =>
      hne (eq_top_of_finrank_eq (by simpa [r] using he))
    omega
  let bS := Module.finBasis F S
  let emb : S →ₗ[F] (Fin (r - 1) → F) :=
    { toFun := fun x t => if h : t.1 < finrank F S then bS.repr x ⟨t.1, h⟩ else 0
      map_add' := fun x y => funext fun t => by
        by_cases h : t.1 < finrank F S <;> simp [h]
      map_smul' := fun a x => funext fun t => by
        by_cases h : t.1 < finrank F S <;> simp [h] }
  have hemb_inj : Injective emb := fun x y h => bS.repr.injective (Finsupp.ext fun i => by
    simpa [emb, i.2] using congrFun h ⟨i.1, Nat.lt_of_lt_of_le i.2 hSlt⟩)
  let col' : Fin (2 * m) → Fin (r - 1) → F :=
    fun i => emb ⟨col i, subset_span ⟨i, rfl⟩⟩
  have hcol' : QDCol (r - 1) m col' :=
    ⟨fun i h0 => hcol.1 i (congrArg Subtype.val (hemb_inj (h0.trans (map_zero emb).symm))),
     fun i j hij a ha => hcol.2.1 i j hij a (congrArg Subtype.val (hemb_inj
       (ha.trans (map_smul emb a ⟨col j, subset_span ⟨j, rfl⟩⟩).symm))), fun j₁ j₂ => by
       have h12 := congrArg emb (show (⟨col ⟨j₁.1, by omega⟩, subset_span ⟨_, rfl⟩⟩ : S) +
           ⟨col ⟨m + j₁.1, by omega⟩, subset_span ⟨_, rfl⟩⟩ =
           ⟨col ⟨j₂.1, by omega⟩, subset_span ⟨_, rfl⟩⟩ +
           ⟨col ⟨m + j₂.1, by omega⟩, subset_span ⟨_, rfl⟩⟩ from
         Subtype.ext (hcol.2.2 j₁ j₂))
       rwa [map_add, map_add] at h12⟩
  by_cases hr1 : r - 1 = 1
  · have h0 : col' ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := fun h =>
      hcol'.1 ⟨0, by omega⟩ (funext fun t => by
      have ht : t = ⟨0, by omega⟩ := Fin.ext (by omega); subst ht; exact h)
    have h1 : col' ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := fun h =>
      hcol'.1 ⟨1, by omega⟩ (funext fun t => by
      have ht : t = ⟨0, by omega⟩ := Fin.ext (by omega); subst ht; exact h)
    refine hcol'.2.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by have := Fin.mk.inj h; omega)
      (col' ⟨0, by omega⟩ ⟨0, by omega⟩ * (col' ⟨1, by omega⟩ ⟨0, by omega⟩)⁻¹)
      (funext fun t => ?_)
    have ht : t = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst ht
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel₀ h1, mul_one]
  · have hr1_ge2 : 2 ≤ r - 1 := by
      have : 2 ≤ r := by dsimp only [r, qaryDiagRedundancy]; split_ifs <;> omega
      omega
    have hex := (exisif F hr1_ge2 hm).1 ⟨col', hcol'⟩
    have hr_def : r = if q % 2 = 0 ∨ 2 * m ≤ q ^ (r₀ - 1) - 1 then r₀ else r₀ + 1 := rfl
    change 3 ≤ r₀ → q ^ (r₀ - 1) - 1 < 2 * m * (q - 1) at hhi
    by_cases hev : q % 2 = 0
    · have hrr : r = r₀ := hr_def.trans (if_pos (Or.inl hev))
      have hex' : 2 * m * (q - 1) ≤ q ^ (r - 1) - 1 := by
        simpa only [show card F = q from rfl, if_pos hev] using hex
      rw [hrr] at hex' hr1_ge2; exact absurd hex' (not_le.2 (hhi (by omega)))
    · have hex' : 2 * m ≤ q ^ (r - 1 - 1) - 1 := by
        simpa only [show card F = q from rfl, if_neg hev] using hex
      rw [show r - 1 - 1 = r - 2 by omega] at hex'
      by_cases hcap : 2 * m ≤ q ^ (r₀ - 1) - 1
      · have hrr : r = r₀ := hr_def.trans (if_pos (Or.inr hcap))
        rw [hrr] at hex' hr1_ge2
        have hlt := hhi (by omega)
        have hqpow : q ^ (r₀ - 1) = q * q ^ (r₀ - 2) := by
          conv_lhs => rw [show r₀ - 1 = (r₀ - 2) + 1 by omega, pow_succ]
          ring
        have hpos : 1 ≤ q ^ (r₀ - 2) := Nat.one_le_pow _ q (by omega)
        have hpr : (q ^ (r₀ - 2) - 1) * (q - 1) ≤ q ^ (r₀ - 1) - 1 := by
          rw [hqpow]; zify [hpos, show 1 ≤ q by omega,
            show 1 ≤ q * q ^ (r₀ - 2) from Nat.one_le_iff_ne_zero.2 (by positivity)]
          linarith [show (0 : ℤ) ≤ q - 1 by omega]
        exact absurd ((Nat.mul_le_mul_right (q - 1) hex').trans hpr) (not_le.2 hlt)
      · have hrr : r = r₀ + 1 := hr_def.trans (if_neg fun h => h.elim hev hcap)
        rw [hrr, show r₀ + 1 - 2 = r₀ - 1 by omega] at hex'; exact hcap hex'
private lemma qar0pl {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    hammingRedundancy q (2 * m) + 1 ≤ 2 * m := by
  set r₀ := hammingRedundancy q (2 * m)
  rcases habo1 (q := q) (n := 2 * m) hq (by omega) with ⟨hr₀2, _, hhi⟩
  by_cases hr2 : r₀ = 2
  · omega
  · have hlt := hhi (by omega)
    by_cases hr3 : r₀ = 3
    · omega
    · have hr4 : 4 ≤ r₀ := by omega
      have hpow : r₀ * (q - 1) ≤ q ^ (r₀ - 1) - 1 := by
        have h2 : ∀ k : ℕ, 4 ≤ k → k * (q - 1) + 1 ≤ q ^ (k - 1) := by
          intro k hk; induction k, hk using Nat.le_induction with
          | base =>
            change 4 * (q - 1) + 1 ≤ q ^ 3
            have h1 : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
            have h2 : 2 * (q * q) ≤ q * (q * q) := Nat.mul_le_mul_right _ hq
            rw [show q ^ 3 = q * (q * q) by ring]; omega
          | succ k hk ih =>
            simp only [Nat.add_sub_cancel]
            have hqk : q ^ k = q * q ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
              ring
            rw [hqk]
            have : 2 * (k * (q - 1) + 1) ≤ q * q ^ (k - 1) :=
              (Nat.mul_le_mul_left 2 ih).trans (Nat.mul_le_mul_right _ hq)
            have : 1 * (q - 1) ≤ k * (q - 1) := Nat.mul_le_mul_right (q - 1) (by omega)
            rw [add_mul]; omega
        have := h2 r₀ hr4; omega
      have : r₀ * (q - 1) < 2 * m * (q - 1) := lt_of_le_of_lt hpow hlt
      have : r₀ < 2 * m := by
        by_contra hge
        exact not_le.2 this (Nat.mul_le_mul_right (q - 1) (by omega))
      omega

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
  let q := card F
  have hq : 2 ≤ q := one_lt_card
  let r₀ := hammingRedundancy q (2 * m)
  let r := qaryDiagRedundancy q m
  rcases habo1 (q := q) (n := 2 * m) hq (by omega) with ⟨hr₀2, hlo, _⟩
  have hr₀_lt : r₀ + 1 ≤ 2 * m := qar0pl hq hm
  have hk3 : maxCodeDim F (2 * m) 3 = 2 * m - r₀ := qamath F (by omega)
  have hE : HasMinDist (zeroSumHyperplane F m) 2 ∧
      finrank F ↥(zeroSumHyperplane F m) = m - 1 :=
    (core_hp hm _).2
      ⟨fun _ => 1, rfl, fun _ => one_ne_zero, by ext u; simp [zeroSumHyperplane, wSum]⟩
  have hex : ∃ C : Submodule F (Fin (2 * m) → F),
      IsQDiagCoherent F m 3 C ∧ finrank F C = 2 * m - r := by
    have hr2 : 2 ≤ r := by
      dsimp only [r, qaryDiagRedundancy, r₀]; split_ifs <;> omega
    have hcond : if q % 2 = 0 then 2 * m * (q - 1) ≤ q ^ r - 1 else 2 * m ≤ q ^ (r - 1) - 1 := by
      split_ifs with hev
      · have hr_eq : r = r₀ := if_pos (Or.inl hev)
        rw [hr_eq]; exact hlo
      · by_cases hcap : 2 * m ≤ q ^ (r₀ - 1) - 1
        · have hr_eq : r = r₀ := if_pos (Or.inr hcap)
          rw [hr_eq]; exact hcap
        · have hr_eq : r = r₀ + 1 := if_neg (by tauto)
          rw [hr_eq, Nat.add_sub_cancel]
          have : 2 * m ≤ 2 * m * (q - 1) := Nat.le_mul_of_pos_right _ (by omega)
          exact this.trans hlo
    rcases (exisif F hr2 hm).2 hcond with ⟨col, hcol⟩
    have hspan := qadico hm hcol
    rcases (paqdEm hm col).2 hcol with ⟨hdist, hle⟩
    have hcoh := qcoh_le (d := 3) hdist hle
      (hE.2.trans (maditw F (by omega)).symm)
    exact ⟨pcC col, hcoh, fr_pc col hspan⟩
  have hub : ∀ C : Submodule F (Fin (2 * m) → F),
      IsQDiagCoherent F m 3 C → finrank F C ≤ 2 * m - r := fun C hC => by
    have hle0 : finrank F C ≤ 2 * m - r₀ := hk3 ▸ le_mCD C hC.1
    by_cases hgood : q % 2 = 0 ∨ 2 * m ≤ q ^ (r₀ - 1) - 1
    · have hr_eq : r = r₀ := if_pos hgood
      rwa [hr_eq]
    · have hr_eq : r = r₀ + 1 := if_neg hgood
      rw [hr_eq]
      by_contra hgt
      have hdim : finrank F C = 2 * m - r₀ := by omega
      rcases (qcoh3_ex hm C).1 hC with ⟨h3, T, hT, heq⟩
      let C' := ((comaco hm hT 3 (2 * m - r₀)).symm ⟨C, h3, heq ▸ inf_le_left, hdim⟩)
      rcases eqpaof C'.1 (r := r₀) (by have := C'.2.2.2; omega) with
        ⟨col, hC'eq, _⟩
      have hcol := (paqdEm hm col).1 ⟨hC'eq ▸ C'.2.1, hC'eq ▸ C'.2.2.1⟩
      have hcap := (exisif F hr₀2 hm).1 ⟨col, hcol⟩
      have hne0 : q % 2 ≠ 0 := fun h => hgood (Or.inl h)
      simp only [show card F = q from rfl, hne0, ↓reduceIte] at hcap
      exact hgood (Or.inr hcap)
  have hmax : maxDiagCoherentDim F m 3 = 2 * m - r := by
    refine le_antisymm ?_ ?_
    · rcases hex with ⟨C₀, hC₀, hd₀⟩
      exact csSup_le ⟨_, C₀, hC₀, hd₀⟩ fun _ ⟨C, hC, hk⟩ => hk ▸ hub C hC
    · rcases hex with ⟨C₀, hC₀, hd₀⟩
      exact hd₀ ▸ lema C₀ hC₀
  refine ⟨hk3, hmax, fun hev => ?_, fun hodd => ⟨?_, fun hge => ?_⟩⟩
  · rw [hmax, hk3, show r = r₀ from if_pos (Or.inl hev)]
  · rw [hmax, hk3]
    have hne0 : q % 2 ≠ 0 := by omega
    by_cases hcap : 2 * m ≤ q ^ (r₀ - 1) - 1
    · rw [show r = r₀ from if_pos (Or.inr hcap)]; exact iff_of_true rfl hcap
    · rw [show r = r₀ + 1 from if_neg (by tauto)]
      exact iff_of_false (by omega) hcap
  · rw [hmax, hk3]
    have hpos : 1 ≤ q ^ (r₀ - 1) := Nat.one_le_pow _ q (by omega)
    have hncap : ¬(2 * m ≤ q ^ (r₀ - 1) - 1) := by dsimp only [q, r₀] at *; omega
    have hne0 : q % 2 ≠ 0 := by omega
    rw [show r = r₀ + 1 from if_neg (by tauto)]; omega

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
  classical
  intro q r L
  have hq : 2 ≤ q := one_lt_card
  have hr₀_lt : hammingRedundancy q (2 * m) + 1 ≤ 2 * m := qar0pl hq hm
  rcases habo1 (q := q) (n := 2 * m) hq (by omega) with ⟨hr₀2, _, _⟩
  have hr2 : 2 ≤ r := by dsimp only [r, qaryDiagRedundancy]; split_ifs <;> omega
  have hr_le : r ≤ 2 * m := by dsimp only [r, qaryDiagRedundancy]; split_ifs <;> omega
  have hE : HasMinDist (zeroSumHyperplane F m) 2 ∧
      finrank F ↥(zeroSumHyperplane F m) = m - 1 :=
    (core_hp hm _).2
      ⟨fun _ => 1, rfl, fun _ => one_ne_zero, by ext u; simp [zeroSumHyperplane, wSum]⟩
  let CodesE := {C : Submodule F (Fin (2 * m) → F) //
    IsQDiagCoherent F m 3 C ∧
      C ⊓ diagonalSubspace F m = (zeroSumHyperplane F m).map (doublingMap F m) ∧
      finrank F C = 2 * m - r}
  have : Finite (Submodule F (Fin (2 * m) → F)) :=
    Finite.of_injective (SetLike.coe : Submodule F (Fin (2 * m) → F) → Set (Fin (2 * m) → F))
      SetLike.coe_injective
  have : Finite (Submodule F (Fin m → F)) :=
    Finite.of_injective (SetLike.coe : Submodule F (Fin m → F) → Set (Fin m → F))
      SetLike.coe_injective
  let _ : Fintype (Submodule F (Fin (2 * m) → F)) := ofFinite _
  let _ : Fintype (Submodule F (Fin m → F)) := ofFinite _
  have hcanon : card CodesE * glOrder q r =
      (q ^ r - 1) * (2 ^ m * Nat.factorial m * cliqueMatchingCount L q m) := by
    rw [← card_eq_fintype_card (α := CodesE)]
    refine (capaqu F hr_le (QDCol r m)
      (fun C => IsQDiagCoherent F m 3 C ∧
        C ⊓ diagonalSubspace F m = (zeroSumHyperplane F m).map (doublingMap F m) ∧
        finrank F C = 2 * m - r)
      (fun hc => qadico hm hc)
      (fun g _ hc => ⟨fun i h0 => hc.1 i (g.injective (h0.trans (map_zero g).symm)),
        fun i j hij a ha => hc.2.1 i j hij a (g.injective (ha.trans (map_smul g a _).symm)),
        fun j₁ j₂ => by simp only [← map_add g, hc.2.2 j₁ j₂]⟩)
      (fun {c} hc => by
        rcases (paqdEm hm c).2 hc with ⟨hd, hle⟩
        have heqE := (isthco hm hE _ hd).2 hle
        exact ⟨(qcoh3_ex hm _).2 ⟨hd, _, hE, heqE⟩, heqE, fr_pc c (qadico hm hc)⟩)
      (fun C hC => by
        rcases eqpaof C (r := r) (by omega) with ⟨c, rfl, _⟩
        exact ⟨c, (paqdEm hm c).1 ⟨hC.1.1, hC.2.1 ▸ inf_le_left⟩, rfl⟩)).trans
      (cais F hr2 hm)
  have hcls := qary_d3_diagonal_core_classification F hm
  have hfixed : ∀ (T : Submodule F (Fin m → F)), HasMinDist T 2 → finrank F T = m - 1 →
      Nat.card {C : Submodule F (Fin (2 * m) → F) //
          IsQDiagCoherent F m 3 C ∧ C ⊓ diagonalSubspace F m = T.map (doublingMap F m) ∧
            finrank F C = 2 * m - r} = card CodesE := by
    intro T hTd hTf
    have heq := hcls.2.2.2 T hTd hTf 3 (2 * m - r)
    have hdrop : ∀ S : Submodule F (Fin m → F), Nat.card {C : Submodule F (Fin (2 * m) → F) //
            IsQDiagCoherent F m 3 C ∧ HasMinDist C 3 ∧
              C ⊓ diagonalSubspace F m = S.map (doublingMap F m) ∧
              finrank F C = 2 * m - r} =
          Nat.card {C : Submodule F (Fin (2 * m) → F) //
            IsQDiagCoherent F m 3 C ∧ C ⊓ diagonalSubspace F m = S.map (doublingMap F m) ∧
              finrank F C = 2 * m - r} := fun S => by
      rw [card_eq_fintype_card, card_eq_fintype_card]
      exact card_congr (Equiv.subtypeEquivRight fun C =>
        ⟨fun ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h1.1, h2, h3⟩⟩)
    rw [hdrop T, hdrop (zeroSumHyperplane F m)] at heq
    exact heq.trans (card_eq_fintype_card (α := CodesE))
  refine ⟨fun T hTd hTf => by rw [hfixed T hTd hTf]; exact hcanon, ?_, ?_, ?_⟩
  · let Cores := {T : Submodule F (Fin m → F) // HasMinDist T 2 ∧ finrank F T = m - 1}
    let AllC := {C : Submodule F (Fin (2 * m) → F) //
      IsQDiagCoherent F m 3 C ∧ finrank F C = 2 * m - r}
    let coreOf : AllC → Cores := fun C =>
      let hex := hcls.2.2.1 C.1 C.2.1
      ⟨Classical.choose hex, (Classical.choose_spec hex).1.1⟩
    have hfibC : ∀ T : Cores, card {C : AllC // coreOf C = T} = card CodesE :=
      fun T => by
        let eqT : {C : AllC // coreOf C = T} ≃
            {C : Submodule F (Fin (2 * m) → F) //
              IsQDiagCoherent F m 3 C ∧ C ⊓ diagonalSubspace F m = T.1.map (doublingMap F m) ∧
                finrank F C = 2 * m - r} :=
          { toFun := fun ⟨C, hCT⟩ => ⟨C.1, C.2.1, by
              have hsp := (Classical.choose_spec (hcls.2.2.1 C.1 C.2.1)).1.2
              have : Classical.choose (hcls.2.2.1 C.1 C.2.1) = T.1 := congrArg Subtype.val hCT
              rwa [this] at hsp, C.2.2⟩
            invFun := fun ⟨C, h1, h2, h3⟩ => ⟨⟨C, h1, h3⟩, Subtype.ext
              ((Classical.choose_spec (hcls.2.2.1 C h1)).2 T.1 ⟨T.2, h2⟩).symm⟩
            left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl }
        rw [card_congr eqT, ← card_eq_fintype_card, hfixed T.1 T.2.1 T.2.2]
    have htot : Nat.card AllC = (q - 1) ^ (m - 1) * card CodesE := by
      rw [card_eq_fintype_card, ← card_congr (Equiv.sigmaFiberEquiv coreOf), card_sigma]
      simp_rw [hfibC, sum_const, card_univ, smul_eq_mul]
      have hcc := hcls.2.1
      rw [card_eq_fintype_card] at hcc
      rw [hcc]
    rw [htot, mul_assoc, hcanon]
  · have hq2 : ∀ A B : ℕ, cliqueMatchingCount A 2 B = Nat.choose A B := by
      intro A; induction A with
      | zero => intro B; cases B <;> simp [cliqueMatchingCount]
      | succ A ih =>
        intro B; cases B with
        | zero => rw [cliqueMatchingCount]; simp [ih]
        | succ B =>
          rw [cliqueMatchingCount]
          have : min (2 / 2) (B + 1) + 1 = 2 := by omega
          rw [this, sum_range_succ, Finset.sum_range_one]
          simp [ih, Nat.choose_succ_succ, add_comm]
    exact hq2 L m
  · have hq3 : ∀ A B : ℕ, cliqueMatchingCount A 3 B = 3 ^ B * Nat.choose A B := by
      intro A; induction A with
      | zero => intro B; cases B <;> simp [cliqueMatchingCount]
      | succ A ih =>
        intro B; cases B with
        | zero => rw [cliqueMatchingCount]; simp [ih]; simp [Nat.div_self (Nat.factorial_pos 3)]
        | succ B =>
          rw [cliqueMatchingCount]
          have : min (3 / 2) (B + 1) + 1 = 2 := by omega
          rw [this, sum_range_succ, Finset.sum_range_one]
          simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, Nat.factorial_zero, mul_one,
            Nat.div_self (Nat.factorial_pos 3), one_mul, pow_one, Nat.factorial_one,
            ih, Nat.add_sub_cancel]
          have hd : Nat.factorial 3 / (Nat.factorial 1 * 2) = 3 := rfl
          rw [hd, Nat.choose_succ_succ, pow_succ]
          ring
    exact hq3 L m

private lemma qapami {F : Type*} [Field F] [DecidableEq F]
    {n r : ℕ} (col : Fin n → Fin r → F) :
    HasMinDist (pcC col) 4 ↔
      HasMinDist (pcC col) 3 ∧
        ∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
          ∀ a₁ a₂ a₃ : F, a₁ • col i₁ + a₂ • col i₂ + a₃ • col i₃ = 0 →
            a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
  constructor
  · intro h4
    refine ⟨hamo h4 (by omega), fun i₁ i₂ i₃ h12 h13 h23 a₁ a₂ a₃ hsum => ?_⟩
    by_contra hnot
    let c : Fin n → F := a₁ • Pi.single i₁ 1 + a₂ • Pi.single i₂ 1 + a₃ • Pi.single i₃ 1
    have hmem : c ∈ pcC col := by
      rw [mem_pc]
      simp [c, add_smul, sum_add_distrib, Pi.single_apply, smul_eq_mul, hsum]
    have hc_at : c i₁ = a₁ ∧ c i₂ = a₂ ∧ c i₃ = a₃ := by
      simp [c, h12, h12.symm, h13, h13.symm, h23, h23.symm]
    have hc0 : c ≠ 0 := fun h => hnot
      ⟨hc_at.1.symm.trans (congrFun h i₁), hc_at.2.1.symm.trans (congrFun h i₂),
       hc_at.2.2.symm.trans (congrFun h i₃)⟩
    have hw := h4 c hmem hc0
    have hle : hammingNorm c ≤ 3 := by
      have hsub : (univ.filter fun i : Fin n => c i ≠ 0) ⊆ {i₁, i₂, i₃} := fun i hi => by
        simp only [mem_filter, mem_univ, true_and, c, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply] at hi
        by_contra hn
        simp only [mem_insert, mem_singleton, not_or] at hn
        simp [hn.1, hn.2.1, hn.2.2] at hi
      exact (card_le_card hsub).trans Finset.card_le_three
    omega
  · rintro ⟨h3, hno3⟩ c hc hc0
    by_contra hlt
    have hge3 := h3 c hc hc0
    have hw3 : (univ.filter fun i : Fin n => c i ≠ 0).card = 3 := by
      change hammingNorm c = 3; omega
    rcases Finset.card_eq_three.1 hw3 with ⟨i₁, i₂, i₃, h12, h13, h23, hS⟩
    rw [mem_pc] at hc
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin n => c i ≠ 0)] at hc
    have h0 : ∑ i ∈ univ.filter (fun i : Fin n => ¬c i ≠ 0), c i • col i = 0 :=
      sum_eq_zero fun i hi => by simp [not_not.1 (mem_filter.1 hi).2]
    have hm1 : i₁ ∉ ({i₂, i₃} : Finset (Fin n)) := by simp [h12, h13]
    have hm2 : i₂ ∉ ({i₃} : Finset (Fin n)) := by simp [h23]
    rw [h0, add_zero, hS, sum_insert hm1, sum_insert hm2, sum_singleton, ← add_assoc] at hc
    have hci₁ : c i₁ ≠ 0 :=
      (mem_filter.1 (show i₁ ∈ univ.filter (fun i => c i ≠ 0) from
        hS ▸ Finset.mem_insert_self i₁ _)).2
    exact hci₁ (hno3 i₁ i₂ i₃ h12 h13 h23 (c i₁) (c i₂) (c i₃) hc).1
private lemma ff_two0 (F : Type*) [Field F] [Fintype F] :
    (2 : F) = 0 ↔ card F % 2 = 0 := by
  rcases FiniteField.card F (ringChar F) with ⟨k, hp, hcard⟩
  have h2 : (2 : F) = 0 ↔ ringChar F = 2 := by
    rw [show (2 : F) = ((2 : ℕ) : F) by norm_num, CharP.cast_eq_zero_iff F (ringChar F)]
    exact ⟨fun hd => (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd, fun he => by rw [he]⟩
  rw [h2, hcard]
  refine ⟨?_, ?_⟩
  · intro he; rw [he, show (k : ℕ) = (k - 1) + 1 from (Nat.sub_add_cancel k.2).symm, pow_succ]
    omega
  · intro hev
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
      (Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hev))).symm
private lemma lecomk {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (U : Submodule F V) (W : Submodule F (V ⧸ U)) :
    U ≤ W.comap (mkQ U) := fun u hu => by
  change Submodule.Quotient.mk u ∈ W
  rw [(Submodule.Quotient.mk_eq_zero U).2 hu]; exact W.zero_mem
private lemma ficomk {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (U : Submodule F V) (W : Submodule F (V ⧸ U)) :
    finrank F ↥(W.comap (mkQ U)) =
      finrank F U + finrank F W := by
  let P := W.comap (mkQ U)
  let rP : P →ₗ[F] (V ⧸ U) := (mkQ U).comp P.subtype
  have hrng : LinearMap.range rP = W := by
    ext y; simp only [rP, P, mem_comap, LinearMap.mem_range, LinearMap.coe_comp,
      Function.comp_apply, coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, hx, hxy⟩ => hxy ▸ hx, fun hy =>
      by rcases Submodule.Quotient.mk_surjective U y with ⟨x, rfl⟩; exact ⟨x, hy, rfl⟩⟩
  have hk : (LinearMap.ker rP).map P.subtype = U := by
    ext u; simp only [Submodule.mem_map, mem_ker, rP, LinearMap.coe_comp,
      Function.comp_apply, coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, hx, hxu⟩ => hxu ▸ (Submodule.Quotient.mk_eq_zero U).1 hx,
      fun hu => ⟨u, lecomk U W hu, (Submodule.Quotient.mk_eq_zero U).2 hu, rfl⟩⟩
  have hker : finrank F (LinearMap.ker rP) = finrank F U := by
    rw [← fr_map (f := P.subtype) Subtype.val_injective, hk]
  have hrn := finrank_range_add_finrank_ker rP
  rw [hrng, hker] at hrn; exact hrn.symm.trans (add_comm _ _)
private lemma fimamk {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {U P : Submodule F V} (hUP : U ≤ P) :
    finrank F ↥(P.map (mkQ U)) =
      finrank F P - finrank F U := by
  let rP : P →ₗ[F] (V ⧸ U) := (mkQ U).comp P.subtype
  have hrng : LinearMap.range rP = P.map (mkQ U) := by ext y; simp [rP]
  have hk : (LinearMap.ker rP).map P.subtype = U := by
    ext u; simp only [Submodule.mem_map, mem_ker, rP, LinearMap.coe_comp,
      Function.comp_apply, coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, hx, hxu⟩ => hxu ▸ (Submodule.Quotient.mk_eq_zero U).1 hx,
      fun hu => ⟨u, hUP hu, (Submodule.Quotient.mk_eq_zero U).2 hu, rfl⟩⟩
  have hker : finrank F (LinearMap.ker rP) = finrank F U := by
    rw [← fr_map (f := P.subtype) Subtype.val_injective, hk]
  have hrn := finrank_range_add_finrank_ker rP
  rw [hrng, hker] at hrn; omega
private lemma caprsm (F V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    (finrank F V = 2 → Nat.card (PGPt F V) = card F + 1) ∧
      (finrank F V = 3 →
        Nat.card (PGPt F V) = card F ^ 2 + card F + 1) ∧
      (finrank F V = 4 →
        Nat.card (PGPt F V) =
          card F ^ 3 + card F ^ 2 + card F + 1) := by
  have hq : 2 ≤ card F := one_lt_card
  have hc := card_pg F V
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at hc <;>
    refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < card F - 1) (hc.trans ?_)
  · zify [show 1 ≤ card F by omega, show 1 ≤ card F ^ 2 from Nat.one_le_pow 2 _ (by omega)]; ring
  · zify [show 1 ≤ card F by omega, show 1 ≤ card F ^ 3 from Nat.one_le_pow 3 _ (by omega)]; ring
  · zify [show 1 ≤ card F by omega, show 1 ≤ card F ^ 4 from Nat.one_le_pow 4 _ (by omega)]; ring
private lemma mkfica {F V ι : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (U : Submodule F V) [Fintype (PGPt F (V ⧸ U))]
    (S : Finset ι) (v : ι → V) (hmiss : ∀ a ∈ S, v a ∉ U)
    [∀ π : PGPt F (V ⧸ U), DecidablePred fun a => v a ∈ π.1.comap (mkQ U)] :
    S.card = ∑ π : PGPt F (V ⧸ U), (S.filter fun a => v a ∈ π.1.comap (mkQ U)).card := by
  let fib : PGPt F (V ⧸ U) → Finset ι := fun π =>
    S.filter fun a => v a ∈ π.1.comap (mkQ U)
  have hnz : ∀ {a}, a ∈ S → mkQ U (v a) ≠ 0 := fun ha hz =>
    hmiss _ ha ((Submodule.Quotient.mk_eq_zero U).1 hz)
  have hpd : (↑(univ : Finset (PGPt F (V ⧸ U))) : Set _).PairwiseDisjoint fib :=
    fun π₁ _ π₂ _ hne => disjoint_left.2 fun a h1 h2 => hne (Subtype.ext (by
      rcases mem_filter.1 h1 with ⟨ha, m1⟩
      have m2 := (mem_filter.1 h2).2
      have h1' : span F {mkQ U (v a)} = π₁.1 :=
        eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).2 m1)
          ((finrank_span_singleton (hnz ha)).trans π₁.2.symm)
      have h2' : span F {mkQ U (v a)} = π₂.1 :=
        eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).2 m2)
          ((finrank_span_singleton (hnz ha)).trans π₂.2.symm)
      exact h1'.symm.trans h2'))
  let _ : DecidableEq ι := Classical.decEq ι
  have hbi : univ.biUnion fib = S := by
    ext a; simp only [fib, mem_biUnion, mem_univ, true_and, mem_filter, mem_comap]
    exact ⟨fun ⟨_, ha, _⟩ => ha, fun ha =>
      ⟨⟨span F {mkQ U (v a)}, finrank_span_singleton (hnz ha)⟩,
        ha, subset_span (Set.mem_singleton _)⟩⟩
  convert (congrArg Finset.card hbi).symm.trans (Finset.card_biUnion hpd)
private lemma casppa {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 3 ≤ n) {col : Fin n → V}
    (hcap : ∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      ∀ a₁ a₂ a₃ : F, a₁ • col i₁ + a₂ • col i₂ + a₃ • col i₃ = 0 →
        a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0)
    {a b : Fin n} (hab : a ≠ b) :
    finrank F ↥(span F ({col a, col b} : Set V)) = 2 := by
  classical
  have hlt : ({a, b} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    have := Finset.card_le_two (a := a) (b := b); simp; omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨l, _, hl⟩
  simp only [mem_insert, mem_singleton, not_or] at hl
  have hli : LinearIndependent F ![col a, col b] :=
    Fintype.linearIndependent_iff.2 fun g hg t => by
      rw [Fin.sum_univ_two] at hg
      have h3 := hcap a b l hab (Ne.symm hl.1) (Ne.symm hl.2) (g 0) (g 1) 0 (by simpa using hg)
      fin_cases t; exacts [h3.1, h3.2.1]
  have hrng : Set.range ![col a, col b] = ({col a, col b} : Set V) := by
    ext x; simp [or_comm]
  rw [← hrng, finrank_span_eq_card hli, Fintype.card_fin]
private lemma plcabo {F P : Type*} [Field F] [Fintype F]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P] (hP : finrank F P = 3)
    {k : ℕ} (v : Fin k → P) (hnz : ∀ i, v i ≠ 0)
    (hcap : ∀ i₁ i₂ i₃ : Fin k, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      ∀ a₁ a₂ a₃ : F, a₁ • v i₁ + a₂ • v i₂ + a₃ • v i₃ = 0 → a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) :
    k ≤ card F + 2 ∧ (card F % 2 = 1 → k ≤ card F + 1) := by
  classical
  let q := card F
  have hq : 2 ≤ q := one_lt_card
  have hmk : 3 ≤ k → ∀ (i₀ j : Fin k), j ≠ i₀ →
      mkQ (span F {v i₀}) (v j) ≠ 0 := fun hk3 i₀ j hj h0 => by
    rcases mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 h0) with ⟨a, ha⟩
    have hlt : ({j, i₀} : Finset (Fin k)).card < (univ : Finset (Fin k)).card := by
      have := Finset.card_le_two (a := j) (b := i₀); simp; omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨l, _, hl⟩
    simp only [mem_insert, mem_singleton, not_or] at hl
    exact one_ne_zero (hcap j i₀ l hj (Ne.symm hl.1) (Ne.symm hl.2) 1 (-a) 0
      (by rw [one_smul, neg_smul, zero_smul, add_zero, ← ha]; abel)).1
  have hsec_fn : ∀ (hk3 : 3 ≤ k) (i₀ : Fin k), let Q := P ⧸ span F {v i₀}
      ∃ f : {j : Fin k // j ≠ i₀} → PGPt F Q, Injective f ∧
        (∀ j, mkQ (span F {v i₀}) (v j.1) ∈ (f j).1) ∧
        Nat.card (PGPt F Q) = q + 1 := fun hk3 i₀ => by
    let E := span F {v i₀}
    refine ⟨fun j => ⟨span F {mkQ E (v j.1)},
        finrank_span_singleton (hmk hk3 i₀ j.1 j.2)⟩, fun a b h => ?_,
      fun _ => subset_span (Set.mem_singleton _), (caprsm F (P ⧸ E)).1 (by
        have := finrank_quotient_add_finrank E
        rw [finrank_span_singleton (hnz i₀), hP] at this; omega)⟩
    by_contra hne
    have heqS : span F {mkQ E (v a.1)} =
        span F {mkQ E (v b.1)} := congrArg Subtype.val h
    have hm : mkQ E (v a.1) ∈ span F {mkQ E (v b.1)} :=
      heqS ▸ subset_span (Set.mem_singleton _)
    rcases mem_span_singleton.1 hm with ⟨c, hc⟩
    have hqe : v a.1 - c • v b.1 ∈ E := (Submodule.Quotient.eq E).1 (by
      change mkQ E (v a.1) = mkQ E (c • v b.1); rw [map_smul, hc])
    rcases mem_span_singleton.1 hqe with ⟨d, hd⟩
    exact one_ne_zero (hcap a.1 b.1 i₀ (fun e => hne (Subtype.ext e)) a.2 b.2 1 (-c) (-d)
      (by rw [one_smul, neg_smul, neg_smul, hd]; abel)).1
  have hle : k ≤ q + 2 := by
    by_cases hk3 : 3 ≤ k
    · rcases hsec_fn hk3 ⟨0, by omega⟩ with ⟨f, hfi, _, hqc⟩
      have : Fintype (PGPt F (P ⧸ span F {v ⟨0, by omega⟩})) := ofFinite _
      have hc := card_le_of_injective f hfi
      rw [card_ne (⟨0, by omega⟩ : Fin k), Fintype.card_fin,
        ← card_eq_fintype_card, hqc] at hc; omega
    · omega
  refine ⟨hle, fun hodd => ?_⟩
  by_contra hgt
  have hkeq : k = q + 2 := by omega
  have : Fintype (PGPt F P) := ofFinite _
  let pts : Finset (PGPt F P) := univ.image fun i : Fin k =>
    ⟨span F {v i}, finrank_span_singleton (hnz i)⟩
  rcases Finset.exists_mem_notMem_of_card_lt_card (s := pts) (t := univ) (by
    have h1 : pts.card ≤ k := Finset.card_image_le.trans (by simp)
    have h2 : card (PGPt F P) = q ^ 2 + q + 1 :=
      (card_eq_fintype_card.symm).trans ((caprsm F P).2.1 hP)
    have h3 : 2 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q (by omega)
    rw [card_univ, h2]; omega) with ⟨L₀, _, hL₀⟩
  have hmiss : ∀ i ∈ (univ : Finset (Fin k)), v i ∉ L₀.1 := fun i _ hm => hL₀
    (Finset.mem_image.2 ⟨i, mem_univ _, Subtype.ext (eq_of_le_of_finrank_eq
      ((span_singleton_le_iff_mem _ _).2 hm)
      ((finrank_span_singleton (hnz i)).trans L₀.2.symm))⟩)
  have : Fintype (PGPt F (P ⧸ L₀.1)) := ofFinite _
  have hdvd : 2 ∣ k := by
    rw [← Fintype.card_fin k, ← card_univ, mkfica L₀.1 univ v hmiss]
    refine Finset.dvd_sum fun ℓ _ => ?_
    let M := ℓ.1.comap (mkQ L₀.1)
    have hM2 : finrank F M = 2 := by rw [ficomk, L₀.2, ℓ.2]
    set Fℓ := (univ : Finset (Fin k)).filter fun i => v i ∈ M
    by_cases hem : Fℓ = ∅
    · simp [hem]
    · rcases Finset.nonempty_iff_ne_empty.2 hem with ⟨i, hi⟩
      have hiM : v i ∈ M := (mem_filter.1 hi).2
      let Ei := span F {v i}
      have hEiM : Ei ≤ M := (span_singleton_le_iff_mem _ _).2 hiM
      rcases hsec_fn (by omega) i with ⟨f, hfi, hfm, hqc⟩
      have : Fintype (PGPt F (P ⧸ Ei)) := ofFinite _
      have hsurj := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfi, by
        rw [card_ne i, Fintype.card_fin, ← card_eq_fintype_card, hqc]; omega⟩).2
      rcases hsurj ⟨M.map (mkQ Ei),
        by rw [fimamk hEiM, hM2, finrank_span_singleton (hnz i)]⟩ with ⟨j, hj⟩
      have hjM : v j.1 ∈ M := by
        have hm : mkQ Ei (v j.1) ∈ M.map (mkQ Ei) := by
          have hfe : (f j).1 = M.map (mkQ Ei) := congrArg Subtype.val hj
          exact hfe ▸ hfm j
        rcases hm with ⟨ym, hym, hyj⟩
        simpa using M.add_mem (hEiM ((Submodule.Quotient.eq Ei).1 hyj.symm)) hym
      have heqF : Fℓ = {i, j.1} := by
        refine (Finset.eq_of_subset_of_card_le (fun a ha => by
          simp only [mem_insert, mem_singleton] at ha
          rcases ha with rfl | rfl
          exacts [hi, mem_filter.2 ⟨mem_univ _, hjM⟩]) ?_).symm
        rw [card_pair j.2.symm]; by_contra hgt2
        rcases Finset.exists_mem_notMem_of_card_lt_card (s := {i, j.1}) (t := Fℓ)
          (by rw [card_pair j.2.symm]; omega) with ⟨l, hlF, hln⟩
        simp only [mem_insert, mem_singleton, not_or] at hln
        have hli : LinearIndependent F ![(⟨v i, hiM⟩ : M), ⟨v j.1, hjM⟩,
            ⟨v l, (mem_filter.1 hlF).2⟩] :=
          Fintype.linearIndependent_iff.2 fun g hg t => by
            have hg' := congrArg Subtype.val hg; rw [Fin.sum_univ_three] at hg'
            have h3 := hcap i j.1 l j.2.symm (Ne.symm hln.1) (Ne.symm hln.2) (g 0) (g 1) (g 2)
              (by simpa using hg')
            fin_cases t; exacts [h3.1, h3.2.1, h3.2.2]
        have := hli.fintype_card_le_finrank; rw [Fintype.card_fin, hM2] at this; omega
      rw [heqF, card_pair j.2.symm]
  omega
private lemma caplpe {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {r n : ℕ} (_hr : 3 ≤ r) (hn3 : 3 ≤ n)
    (hV : finrank F V = r) (v : Fin n → V) (hnz : ∀ i, v i ≠ 0)
    (hcap : ∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      ∀ a₁ a₂ a₃ : F, a₁ • v i₁ + a₂ • v i₂ + a₃ • v i₃ = 0 → a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0)
    (i₀ i₁ : Fin n) (h01 : i₀ ≠ i₁) :
    let q := card F
    let U := span F ({v i₀, v i₁} : Set V)
    let Planes := PGPt F (V ⧸ U)
    let fibN : Planes → ℕ := fun π =>
      Nat.card {j : Fin n // j ≠ i₀ ∧ j ≠ i₁ ∧ mkQ U (v j) ∈ π.1}
    Nat.card Planes = (q ^ (r - 2) - 1) / (q - 1) ∧
      (∀ π : Planes, fibN π ≤ (if q % 2 = 0 then q else q - 1)) ∧
      n ≤ 2 + ((q ^ (r - 2) - 1) / (q - 1)) * (if q % 2 = 0 then q else q - 1) ∧
      (n = 2 + ((q ^ (r - 2) - 1) / (q - 1)) * (if q % 2 = 0 then q else q - 1) →
        ∀ π : Planes, fibN π = (if q % 2 = 0 then q else q - 1)) := by
  classical
  intro q U Planes fibN
  let fib : Planes → Finset (Fin n) := fun π =>
    univ.filter fun j => j ≠ i₀ ∧ j ≠ i₁ ∧ mkQ U (v j) ∈ π.1
  have hfibN : ∀ π, fibN π = (fib π).card := fun π => by
    simp only [fibN, fib, card_eq_fintype_card, Fintype.card_subtype]
  have hq : 2 ≤ q := one_lt_card
  have : Fintype Planes := ofFinite Planes
  have hU2 : finrank F U = 2 := casppa hn3 hcap h01
  have hPc : card Planes = (q ^ (r - 2) - 1) / (q - 1) := by
    have hc := card_pg F (V ⧸ U)
    have hQd := finrank_quotient_add_finrank U
    rw [card_eq_fintype_card, show finrank F (V ⧸ U) = r - 2 by omega] at hc
    exact (Nat.div_eq_of_eq_mul_left (by omega : 0 < q - 1) hc.symm).symm
  have hfle : ∀ π : Planes, (fib π).card ≤ (if q % 2 = 0 then q else q - 1) := fun π => by
    let P := π.1.comap (mkQ U)
    have hP3 : finrank F P = 3 := by rw [ficomk, hU2, π.2]
    let S : Finset (Fin n) := insert i₀ (insert i₁ (fib π))
    have hmem : ∀ j ∈ S, v j ∈ P := fun j hj => by
      simp only [S, mem_insert, fib, mem_filter, mem_univ, true_and] at hj
      rcases hj with rfl | rfl | ⟨_, _, hm⟩
      exacts [lecomk U π.1 (subset_span (by simp)), lecomk U π.1 (subset_span (by simp)), hm]
    let eS : Fin S.card ≃ ↥S := (equivFinOfCardEq (card_coe S)).symm
    have hpb := plcabo hP3 (fun t => (⟨v (eS t).1, hmem _ (eS t).2⟩ : P))
      (fun _ h0 => hnz _ (congrArg Subtype.val h0))
      (fun _ _ _ d12 d13 d23 a₁ a₂ a₃ hs =>
        hcap _ _ _ (fun h => d12 (eS.injective (Subtype.ext h)))
          (fun h => d13 (eS.injective (Subtype.ext h)))
          (fun h => d23 (eS.injective (Subtype.ext h))) a₁ a₂ a₃
          (by simpa using congrArg Subtype.val hs))
    have hSc : S.card = (fib π).card + 2 := by
      have c1 : S.card = (insert i₁ (fib π)).card + 1 := card_insert_of_notMem
        fun h => (mem_insert.1 h).elim h01 fun h' => (mem_filter.1 h').2.1 rfl
      have c2 : (insert i₁ (fib π)).card = (fib π).card + 1 :=
        card_insert_of_notMem fun h => (mem_filter.1 h).2.2.1 rfl
      omega
    split_ifs <;> [omega; (have := hpb.2 (by omega); omega)]
  let S' : Finset (Fin n) := (univ.erase i₀).erase i₁
  have hsum : ∑ π : Planes, (fib π).card = n - 2 := by
    have h1 := mkfica U S' v fun j hj hm => by
      rcases Submodule.mem_span_pair.1 hm with ⟨ca, cb, hcab⟩
      exact one_ne_zero (hcap j i₀ i₁ (mem_erase.1 (mem_erase.1 hj).2).1
        (mem_erase.1 hj).1 h01 1 (-ca) (-cb)
        (by rw [one_smul, neg_smul, neg_smul, ← hcab]; abel)).1
    have hS' : S'.card = n - 2 := by
      have c1 : S'.card = (univ.erase i₀).card - 1 :=
        card_erase_of_mem (mem_erase.2 ⟨h01.symm, mem_univ _⟩)
      have c2 : (univ.erase i₀).card = n - 1 :=
        (card_erase_of_mem (mem_univ i₀)).trans (by rw [Finset.card_fin])
      omega
    have hfeq : ∀ π : Planes, (S'.filter fun j => v j ∈ π.1.comap (mkQ U)) = fib π :=
      fun π => by ext j; simp only [S', fib, mem_filter, mem_erase,
        mem_univ, mem_comap, true_and]; tauto
    exact (sum_congr rfl fun π _ => (congrArg Finset.card (hfeq π)).symm).trans
      (h1.symm.trans hS')
  let M := if q % 2 = 0 then q else q - 1
  have hsle : ∑ π : Planes, (fib π).card ≤ card Planes * M :=
    (sum_le_sum fun π _ => hfle π).trans (by simp [M])
  refine ⟨card_eq_fintype_card.trans hPc, fun π => (hfibN π) ▸ hfle π,
    by rw [hsum, hPc] at hsle; dsimp only [M] at hsle; omega, fun hne π => ?_⟩
  rw [hfibN]
  by_contra hneM
  have := Finset.sum_lt_sum (s := (univ : Finset Planes)) (fun π' _ => hfle π')
    ⟨π, mem_univ π, lt_of_le_of_ne (hfle π) hneM⟩
  simp only [hsum, sum_const, card_univ, hPc, smul_eq_mul] at this; omega
private lemma casepl {F : Type*} [Field F] [Fintype F]
    {r n : ℕ} (hr : 3 ≤ r) (hn : 3 ≤ n) {col : Fin n → Fin r → F}
    (hnz : ∀ i, col i ≠ 0)
    (hcap : ∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      ∀ a₁ a₂ a₃ : F, a₁ • col i₁ + a₂ • col i₂ + a₃ • col i₃ = 0 →
        a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0)
    (a b : Fin n) (hab : a ≠ b)
    (heq : n = 2 + ((card F ^ (r - 2) - 1) / (card F - 1)) *
      (if card F % 2 = 0 then card F else card F - 1))
    (P : Submodule F (Fin r → F)) (hP : finrank F P = 3)
    (haP : col a ∈ P) (hbP : col b ∈ P)
    [DecidablePred fun i : Fin n => col i ∈ P] :
    (univ.filter fun i : Fin n => col i ∈ P).card =
      2 + (if card F % 2 = 0 then card F else card F - 1) := by
  classical
  rw [Finset.filter_congr_decidable]
  have hpab := caplpe hr hn (finrank_fin_fun F) col hnz hcap a b hab
  let U := span F ({col a, col b} : Set (Fin r → F))
  have hUP : U ≤ P := Submodule.span_le.2 fun x hx => by rcases hx with rfl | rfl; exacts [haP, hbP]
  have hU2 : finrank F U = 2 := casppa hn hcap hab
  have hπ1 : finrank F ↥(P.map (mkQ U)) = 1 := by
    rw [fimamk hUP, hP, hU2]
  have hfeq : (univ.filter fun j : Fin n => j ≠ a ∧ j ≠ b ∧
      mkQ U (col j) ∈ P.map (mkQ U)).card =
      (if card F % 2 = 0 then card F else card F - 1) := by
    simpa [card_eq_fintype_card, Fintype.card_subtype] using
      hpab.2.2.2 heq ⟨P.map (mkQ U), hπ1⟩
  have hset : (univ.filter fun i : Fin n => col i ∈ P) =
      insert a (insert b (univ.filter fun j : Fin n =>
        j ≠ a ∧ j ≠ b ∧ mkQ U (col j) ∈ P.map (mkQ U))) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Submodule.mem_map]
    refine ⟨fun hj => ?_, fun h => ?_⟩
    · by_cases hja : j = a
      · exact Or.inl hja
      · by_cases hjb : j = b
        · exact Or.inr (Or.inl hjb)
        · exact Or.inr (Or.inr ⟨hja, hjb, col j, hj, rfl⟩)
    · rcases h with rfl | rfl | ⟨_, _, x, hx, hxj⟩
      · exact haP
      · exact hbP
      · simpa using P.add_mem (hUP ((Submodule.Quotient.eq U).1 hxj.symm)) hx
  rw [hset, card_insert_of_notMem (by simp [hab]), card_insert_of_notMem (by simp), hfeq]; omega
private lemma pgsuca {F : Type*} [Field F] [Fintype F]
    {r n : ℕ} (hr : 4 ≤ r) (hn : 3 ≤ n) {col : Fin n → Fin r → F}
    (hcap : ∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      ∀ a₁ a₂ a₃ : F, a₁ • col i₁ + a₂ • col i₂ + a₃ • col i₃ = 0 →
        a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0)
    (a b : Fin n) (hab : a ≠ b) (s : ℕ)
    [∀ P : Submodule F (Fin r → F), DecidablePred fun i : Fin n => col i ∈ P]
    (hsec : ∀ P : Submodule F (Fin r → F), finrank F P = 3 →
      col a ∈ P → col b ∈ P →
      (univ.filter fun i : Fin n => col i ∈ P).card = 2 + s) :
    ∃ H : Submodule F (Fin r → F), finrank F H = 4 ∧ col a ∈ H ∧ col b ∈ H ∧
        (univ.filter fun i : Fin n => col i ∈ H).card =
          2 + (card F + 1) * s := by
  classical
  let U := span F ({col a, col b} : Set (Fin r → F))
  have hU2 : finrank F U = 2 := casppa hn hcap hab
  have hQd : 2 ≤ finrank F ((Fin r → F) ⧸ U) := by
    have := finrank_quotient_add_finrank U
    rw [hU2, finrank_fin_fun] at this; omega
  rcases ex_sub (⊤ : Submodule F ((Fin r → F) ⧸ U)) (k := 2)
    (by rwa [finrank_eq topEquiv]) with ⟨W, _, hW2⟩
  let H := W.comap (mkQ U)
  have hUH : U ≤ H := lecomk U W
  have hH4 : finrank F H = 4 := by rw [ficomk, hU2, hW2]
  have haH : col a ∈ H := hUH (subset_span (by simp))
  have hbH : col b ∈ H := hUH (subset_span (by simp))
  refine ⟨H, hH4, haH, hbH, ?_⟩
  convert_to (univ.filter fun i => col i ∈ H).card = _
  let SH : Finset (Fin n) := univ.filter fun i => col i ∈ H
  have haS : a ∈ SH := mem_filter.2 ⟨mem_univ _, haH⟩
  have hbS : b ∈ SH := mem_filter.2 ⟨mem_univ _, hbH⟩
  let xa : H := ⟨col a, haH⟩
  let xb : H := ⟨col b, hbH⟩
  let UH : Submodule F H := span F ({xa, xb} : Set H)
  have hUH_map : UH.map H.subtype = U := by
    rw [Submodule.map_span]; congr 1; ext x; simp [xa, xb, eq_comm]
  have hUH2 : finrank F UH = 2 := by
    rw [← fr_map (f := H.subtype) Subtype.val_injective, hUH_map, hU2]
  let S' := (SH.erase a).erase b
  let vH : Fin n → H := fun i => if hi : col i ∈ H then ⟨col i, hi⟩ else 0
  have hvH : ∀ {i}, i ∈ SH → (vH i).1 = col i := fun hi => by
    simp [vH, (mem_filter.1 hi).2]
  have hmiss : ∀ i ∈ S', vH i ∉ UH := fun i hi hm => by
    rcases mem_erase.1 hi with ⟨hib, hia'⟩
    rcases mem_erase.1 hia' with ⟨hia, hiS⟩
    have hmU : col i ∈ U := hUH_map ▸ ⟨vH i, hm, hvH hiS⟩
    rcases Submodule.mem_span_pair.1 hmU with ⟨ca, cb, hcab⟩
    exact one_ne_zero (hcap i a b hia hib hab 1 (-ca) (-cb)
      (by rw [one_smul, neg_smul, neg_smul, ← hcab]; abel)).1
  have : Fintype (PGPt F (H ⧸ UH)) := ofFinite _
  have hsum := mkfica UH S' vH hmiss
  have hfib : ∀ π : PGPt F (H ⧸ UH),
      (S'.filter fun i => vH i ∈ π.1.comap (mkQ UH)).card = s := fun π => by
    let P := π.1.comap (mkQ UH)
    have hUP : UH ≤ P := lecomk UH π.1
    have hP3 : finrank F ↥(P.map H.subtype) = 3 := by
      rw [fr_map (f := H.subtype) Subtype.val_injective, ficomk, hUH2, π.2]
    have haP : col a ∈ P.map H.subtype := ⟨xa, hUP (subset_span (by simp)), rfl⟩
    have hbP : col b ∈ P.map H.subtype := ⟨xb, hUP (subset_span (by simp)), rfl⟩
    have htot : (univ.filter fun i : Fin n => col i ∈ P.map H.subtype).card = 2 + s := by
      convert hsec (P.map H.subtype) hP3 haP hbP
    have hset : (univ.filter fun i : Fin n => col i ∈ P.map H.subtype) =
        insert a (insert b (S'.filter fun i => vH i ∈ P)) := by
      ext i; simp only [S', SH, mem_filter, mem_univ, true_and, mem_insert, mem_erase]
      refine ⟨fun hc => ?_, fun h => ?_⟩
      · by_cases hia : i = a
        · exact Or.inl hia
        · by_cases hib : i = b
          · exact Or.inr (Or.inl hib)
          · rcases hc with ⟨x, hx, hxi⟩
            have hiH : col i ∈ H := hxi ▸ x.2
            have hxv : vH i = x := Subtype.ext (by
              dsimp only [vH]; rw [dif_pos hiH]; exact hxi.symm)
            exact Or.inr (Or.inr ⟨⟨hib, hia, hiH⟩, hxv ▸ hx⟩)
      · rcases h with rfl | rfl | ⟨⟨_, _, hiH⟩, hv⟩
        · exact haP
        · exact hbP
        · exact ⟨vH i, hv, by simp [vH, hiH]⟩
    have hfe : (insert a (insert b (S'.filter fun i =>
        vH i ∈ π.1.comap (mkQ UH)))).card = 2 + s := by
      rw [← hset, ← htot]
    rw [card_insert_of_notMem (by simp [S', hab]), card_insert_of_notMem (by simp [S'])] at hfe
    omega
  have hPcard : card (PGPt F (H ⧸ UH)) = card F + 1 := by
    rw [← card_eq_fintype_card]
    exact (caprsm F (H ⧸ UH)).1 (by
      have := finrank_quotient_add_finrank UH; omega)
  have hS' : S'.card = (card F + 1) * s := by
    rw [hsum, sum_congr rfl fun π _ => hfib π, sum_const, card_univ, hPcard, smul_eq_mul]
  have hge2 : 2 ≤ SH.card := (card_pair hab) ▸ card_le_card (fun x hx => by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl; exacts [haS, hbS])
  dsimp only [S'] at hS'
  rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hbS⟩), card_erase_of_mem haS] at hS'
  have hSHc : SH.card = 2 + (card F + 1) * s := by omega
  rw [← hSHc]
private lemma cohytr {F : Type*} [Field F]
    (u : Fin 3 → Fin 3 → F)
    (hshape : ∀ k : Fin 3,
      ((2 : F) = 0 ∧ u k = ![0, 1, 0]) ∨ u k = ![0, 0, 1] ∨ ∃ t : F, u k = ![1, t, t ^ 2])
    (hdist : Injective u)
    {a : Fin 3 → F} (hs : ∑ k : Fin 3, a k • u k = 0) :
    ∀ k : Fin 3, a k = 0 := by
  have he12 : ∀ {t x y z : F},
      x • (![0, 1, 0] : Fin 3 → F) + y • ![0, 0, 1] + z • ![1, t, t ^ 2] = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 := fun {t x y z} h => by
    have hz : z = 0 := by simpa using congrFun h 0
    exact ⟨by simpa [hz] using congrFun h 1, by simpa [hz] using congrFun h 2, hz⟩
  have he1c : ∀ {t₁ t₂ x y z : F}, (2 : F) = 0 → t₁ ≠ t₂ →
      x • (![0, 1, 0] : Fin 3 → F) + y • ![1, t₁, t₁ ^ 2] + z • ![1, t₂, t₂ ^ 2] = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 := fun {t₁ t₂ x y z} h2 d h => by
    have e0 : y + z = 0 := by simpa using congrFun h 0
    have e1 : x + y * t₁ + z * t₂ = 0 := by simpa using congrFun h 1
    have e2 : y * t₁ ^ 2 + z * t₂ ^ 2 = 0 := by simpa using congrFun h 2
    have hself : ∀ w : F, w + w = 0 := fun w => by rw [← two_mul, h2, zero_mul]
    have hyz : z = y := by
      have := congrArg (· + y) e0; rwa [add_comm y z, add_assoc, hself, add_zero, zero_add] at this
    have hyf : y * (t₁ + t₂) ^ 2 = 0 := by
      rw [hyz] at e2
      calc y * (t₁ + t₂) ^ 2 = (y * t₁ ^ 2 + y * t₂ ^ 2) + 2 * (y * t₁ * t₂) := by ring
        _ = 0 := by rw [e2, h2, zero_mul, add_zero]
    have htnz : t₁ + t₂ ≠ 0 := fun h0 => d (by
      have := congrArg (· + t₂) h0; rwa [add_assoc, hself, add_zero, zero_add] at this)
    have hy0 : y = 0 := (mul_eq_zero.1 hyf).resolve_right (pow_ne_zero 2 htnz)
    exact ⟨by simpa [hy0, hyz] using e1, hy0, hyz.trans hy0⟩
  have he2c : ∀ {t₁ t₂ x y z : F}, t₁ ≠ t₂ →
      x • (![0, 0, 1] : Fin 3 → F) + y • ![1, t₁, t₁ ^ 2] + z • ![1, t₂, t₂ ^ 2] = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 := fun {t₁ t₂ x y z} d h => by
    have e0 : y + z = 0 := by simpa using congrFun h 0
    have e1 : y * t₁ + z * t₂ = 0 := by simpa using congrFun h 1
    have e2 : x + y * t₁ ^ 2 + z * t₂ ^ 2 = 0 := by simpa using congrFun h 2
    have hy0 : y = 0 := (mul_eq_zero.1 (show y * (t₁ - t₂) = 0 by
      linear_combination e1 - t₂ * e0)).resolve_right (sub_ne_zero.2 d)
    have hz0 : z = 0 := by simpa only [hy0, zero_add] using e0
    exact ⟨by simpa [hy0, hz0] using e2, hy0, hz0⟩
  by_cases h010 : ∃ i : Fin 3, (2 : F) = 0 ∧ u i = ![0, 1, 0]
  · rcases h010 with ⟨i, h2, hi⟩
    obtain ⟨j, l, hij, hil, hjl⟩ : ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
      fin_cases i
      · exact ⟨1, 2, by simp, by simp, by simp⟩
      · exact ⟨0, 2, by simp, by simp, by simp⟩
      · exact ⟨0, 1, by simp, by simp, by simp⟩
    have hperm : a i • u i + a j • u j + a l • u l = 0 := by
      have huniv : (univ : Finset (Fin 3)) = {i, j, l} := by
        symm; refine Finset.eq_of_subset_of_card_le (subset_univ _) ?_
        rw [card_insert_of_notMem (by simp [hij, hil]), card_pair hjl, Finset.card_fin]
      rw [huniv, sum_insert (by simp [hij, hil]), Finset.sum_pair hjl, ← add_assoc] at hs
      exact hs
    have htrip : a i = 0 ∧ a j = 0 ∧ a l = 0 := by
      rcases hshape j with ⟨_, hj⟩ | hj | ⟨t₁, hj⟩ <;>
        rcases hshape l with ⟨_, hl⟩ | hl | ⟨t₂, hl⟩
      · exact (hij (hdist (hi.trans hj.symm))).elim
      · exact (hij (hdist (hi.trans hj.symm))).elim
      · exact (hij (hdist (hi.trans hj.symm))).elim
      · exact (hil (hdist (hi.trans hl.symm))).elim
      · exact (hjl (hdist (hj.trans hl.symm))).elim
      · rw [hi, hj, hl] at hperm; exact he12 hperm
      · exact (hil (hdist (hi.trans hl.symm))).elim
      · rw [hi, hj, hl] at hperm
        rcases he12 (show a i • _ + a l • _ + a j • _ = 0 by rw [← hperm]; abel) with ⟨p, q, r⟩
        exact ⟨p, r, q⟩
      · rw [hi, hj, hl] at hperm
        exact he1c h2 (fun h => hjl (hdist (by rw [hj, hl, h]))) hperm
    intro k
    have : k = i ∨ k = j ∨ k = l := by
        have hkm : k ∈ (univ : Finset (Fin 3)) := mem_univ k
        have hu : (univ : Finset (Fin 3)) = {i, j, l} := (Finset.eq_of_subset_of_card_le
          (subset_univ _) (by rw [card_insert_of_notMem (by simp [hij, hil]),
            card_pair hjl, Finset.card_fin])).symm
        rwa [hu, mem_insert, mem_insert, mem_singleton] at hkm
    rcases this with rfl | rfl | rfl; exacts [htrip.1, htrip.2.1, htrip.2.2]
  · by_cases h001 : ∃ i : Fin 3, u i = ![0, 0, 1]
    · rcases h001 with ⟨i, hi⟩
      obtain ⟨j, l, hij, hil, hjl⟩ : ∃ j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
        fin_cases i
        · exact ⟨1, 2, by simp, by simp, by simp⟩
        · exact ⟨0, 2, by simp, by simp, by simp⟩
        · exact ⟨0, 1, by simp, by simp, by simp⟩
      have hperm : a i • u i + a j • u j + a l • u l = 0 := by
        have huniv : (univ : Finset (Fin 3)) = {i, j, l} := by
          symm; refine Finset.eq_of_subset_of_card_le (subset_univ _) ?_
          rw [card_insert_of_notMem (by simp [hij, hil]), card_pair hjl, Finset.card_fin]
        rw [huniv, sum_insert (by simp [hij, hil]), Finset.sum_pair hjl, ← add_assoc] at hs
        exact hs
      obtain ⟨t₁, hj⟩ : ∃ t, u j = ![1, t, t ^ 2] := by
        rcases hshape j with h | hj | h
        · exact (h010 ⟨j, h⟩).elim
        · exact (hij (hdist (hi.trans hj.symm))).elim
        · exact h
      obtain ⟨t₂, hl⟩ : ∃ t, u l = ![1, t, t ^ 2] := by
        rcases hshape l with h | hl | h
        · exact (h010 ⟨l, h⟩).elim
        · exact (hil (hdist (hi.trans hl.symm))).elim
        · exact h
      rw [hi, hj, hl] at hperm
      have htrip := he2c (fun h => hjl (hdist (by rw [hj, hl, h]))) hperm
      intro k
      have : k = i ∨ k = j ∨ k = l := by
        have hkm : k ∈ (univ : Finset (Fin 3)) := mem_univ k
        have hu : (univ : Finset (Fin 3)) = {i, j, l} := (Finset.eq_of_subset_of_card_le
          (subset_univ _) (by rw [card_insert_of_notMem (by simp [hij, hil]),
            card_pair hjl, Finset.card_fin])).symm
        rwa [hu, mem_insert, mem_insert, mem_singleton] at hkm
      rcases this with rfl | rfl | rfl; exacts [htrip.1, htrip.2.1, htrip.2.2]
    · have ht : ∀ k : Fin 3, ∃ t : F, u k = ![1, t, t ^ 2] := fun k => by
        rcases hshape k with h | h | h
        · exact (h010 ⟨k, h⟩).elim
        · exact (h001 ⟨k, h⟩).elim
        · exact h
      rcases ht 0 with ⟨t₀, h0⟩; rcases ht 1 with ⟨t₁, h1⟩; rcases ht 2 with ⟨t₂, h2⟩
      have d01 : t₀ ≠ t₁ := fun h => (by simp : (0 : Fin 3) ≠ 1) (hdist (by rw [h0, h1, h]))
      have d02 : t₀ ≠ t₂ := fun h => (by simp : (0 : Fin 3) ≠ 2) (hdist (by rw [h0, h2, h]))
      have d12 : t₁ ≠ t₂ := fun h => (by simp : (1 : Fin 3) ≠ 2) (hdist (by rw [h1, h2, h]))
      rw [Fin.sum_univ_three, h0, h1, h2] at hs
      have e0 : a 0 + a 1 + a 2 = 0 := by simpa using congrFun hs 0
      have e1 : a 0 * t₀ + a 1 * t₁ + a 2 * t₂ = 0 := by simpa using congrFun hs 1
      have e2 : a 0 * t₀ ^ 2 + a 1 * t₁ ^ 2 + a 2 * t₂ ^ 2 = 0 := by simpa using congrFun hs 2
      intro k; fin_cases k
      · exact (mul_eq_zero.1 (show a 0 * ((t₀ - t₁) * (t₀ - t₂)) = 0 by
          linear_combination t₁ * t₂ * e0 - (t₁ + t₂) * e1 + e2)).resolve_right
          (mul_ne_zero (sub_ne_zero.2 d01) (sub_ne_zero.2 d02))
      · exact (mul_eq_zero.1 (show a 1 * ((t₁ - t₀) * (t₁ - t₂)) = 0 by
          linear_combination t₀ * t₂ * e0 - (t₀ + t₂) * e1 + e2)).resolve_right
          (mul_ne_zero (sub_ne_zero.2 d01.symm) (sub_ne_zero.2 d12))
      · exact (mul_eq_zero.1 (show a 2 * ((t₂ - t₀) * (t₂ - t₁)) = 0 by
          linear_combination t₀ * t₁ * e0 - (t₀ + t₁) * e1 + e2)).resolve_right
          (mul_ne_zero (sub_ne_zero.2 d02.symm) (sub_ne_zero.2 d12.symm))
private lemma evhyca {F : Type*} [Field F] [Fintype F]
    {r n : ℕ} (hq4 : 4 ≤ card F) (hev : card F % 2 = 0)
    (hr4 : 4 ≤ r) (hn : 3 ≤ n) {col : Fin n → Fin r → F} (hnz : ∀ i, col i ≠ 0)
    (hcap : ∀ i₁ i₂ i₃ : Fin n, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      ∀ a₁ a₂ a₃ : F, a₁ • col i₁ + a₂ • col i₂ + a₃ • col i₃ = 0 →
        a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0)
    (heq : n = 2 + (card F ^ (r - 2) - 1) / (card F - 1) * card F) :
    False := by
  classical
  set q := card F
  have hsec : ∀ a b : Fin n, a ≠ b → ∀ P : Submodule F (Fin r → F),
      finrank F P = 3 → col a ∈ P → col b ∈ P →
      (univ.filter fun i => col i ∈ P).card = 2 + q := fun a b hab P hP haP hbP => by
    simpa only [show card F = q from rfl, if_pos hev] using
      casepl (by omega) hn hnz hcap a b hab
        (by simpa only [show card F = q from rfl, if_pos hev] using heq) P hP haP hbP
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
  rcases pgsuca hr4 hn hcap ⟨0, by omega⟩ ⟨1, by omega⟩ h01 q
    (hsec _ _ h01) with ⟨H, hH4, _, _, hSH0⟩
  let SH : Finset (Fin n) := univ.filter fun i => col i ∈ H
  have hSH : SH.card = q ^ 2 + q + 2 := by
    have : SH.card = 2 + (q + 1) * q := by simpa [SH, q, Finset.filter_congr_decidable] using hSH0
    linarith [show (q + 1) * q = q ^ 2 + q by ring]
  let vH : Fin n → H := fun i => if h : col i ∈ H then ⟨col i, h⟩ else 0
  have hvH : ∀ {i}, i ∈ SH → (vH i : Fin r → F) = col i := fun {i} hi => by
    dsimp only [vH]; rw [dif_pos (mem_filter.1 hi).2]
  have hvH0 : ∀ {i}, i ∈ SH → vH i ≠ 0 := fun hi h0 =>
    hnz _ ((hvH hi).symm.trans (congrArg Subtype.val h0))
  have hno_tan : ∀ M : Submodule F H, finrank F M = 2 →
      ∀ a ∈ SH, vH a ∈ M → ∃ b ∈ SH, b ≠ a ∧ vH b ∈ M := fun M hM2 a ha haM => by
    let Ea := span F {vH a}
    have hEa1 : finrank F Ea = 1 := finrank_span_singleton (hvH0 ha)
    have hEaM : Ea ≤ M := (span_singleton_le_iff_mem _ _).2 haM
    have : Fintype (PGPt F (H ⧸ Ea)) := ofFinite _
    have hQc : card (PGPt F (H ⧸ Ea)) = q ^ 2 + q + 1 :=
      card_eq_fintype_card.symm.trans ((caprsm F (H ⧸ Ea)).2.1
        (by have := finrank_quotient_add_finrank Ea; omega))
    have hnzQ : ∀ b ∈ SH.erase a, mkQ Ea (vH b) ≠ 0 := fun b hb hz => by
      rcases mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero Ea).1 hz) with ⟨c, hc⟩
      have hc' : c • col a = col b := by
        simpa only [SetLike.val_smul, hvH ha, hvH (mem_erase.1 hb).2] using
          congrArg Subtype.val hc
      exact one_ne_zero (hcap b a ⟨if a.1 = 0 ∧ b.1 = 1 ∨ a.1 = 1 ∧ b.1 = 0 then 2 else
          if a.1 = 0 ∨ b.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
        (mem_erase.1 hb).1 (fun h => by have := Fin.mk.inj h; split_ifs at this <;> omega)
        (fun h => by have := Fin.mk.inj h; split_ifs at this <;> omega)
        1 (-c) 0 (by simp only [one_smul, neg_smul, zero_smul, hc']; abel)).1
    let sec : ↥(SH.erase a) → PGPt F (H ⧸ Ea) := fun b =>
      ⟨span F {mkQ Ea (vH b.1)}, finrank_span_singleton (hnzQ b.1 b.2)⟩
    have hinj : Injective sec := fun b₁ b₂ heq => by
      by_contra hne
      have hm : mkQ Ea (vH b₁.1) ∈ (sec b₂).1 :=
        congrArg Subtype.val heq ▸ subset_span (Set.mem_singleton _)
      rcases mem_span_singleton.1 hm with ⟨c, hc⟩
      have hsubE : c • vH b₂.1 - vH b₁.1 ∈ Ea := (Submodule.Quotient.mk_eq_zero Ea).1
        (by rw [← Submodule.mkQ_apply, map_sub, map_smul]; exact sub_eq_zero.2 hc)
      rcases mem_span_singleton.1 hsubE with ⟨d, hd⟩
      have hd' : d • col a = c • col b₂.1 - col b₁.1 := by
        have h0 := congrArg Subtype.val hd
        change d • (vH a : Fin r → F) = c • (vH b₂.1 : Fin r → F) - (vH b₁.1 : Fin r → F) at h0
        rwa [hvH ha, hvH (mem_erase.1 b₂.2).2, hvH (mem_erase.1 b₁.2).2] at h0
      exact one_ne_zero (hcap b₁.1 b₂.1 a (fun h => hne (Subtype.ext h))
        (mem_erase.1 b₁.2).1 (mem_erase.1 b₂.2).1 1 (-c) d
        (by simp only [one_smul, neg_smul, hd']; abel)).1
    rcases ((Fintype.bijective_iff_injective_and_card sec).2
      ⟨hinj, by rw [card_coe, card_erase_of_mem ha, hSH, hQc]; omega⟩).2
      ⟨M.map (mkQ Ea), by rw [fimamk hEaM, hM2, hEa1]⟩ with ⟨b, hb⟩
    have hmb : mkQ Ea (vH b.1) ∈ M.map (mkQ Ea) := by
      have hbe : (sec b).1 = M.map (mkQ Ea) := congrArg Subtype.val hb
      rw [← hbe]; exact subset_span (Set.mem_singleton _)
    rcases hmb with ⟨ym, hym, hyb⟩
    exact ⟨b.1, (mem_erase.1 b.2).2, (mem_erase.1 b.2).1,
      by simpa using M.add_mem (hEaM ((Submodule.Quotient.eq Ea).1 hyb.symm)) hym⟩
  have : Fintype (PGPt F H) := ofFinite _
  let shPts : Finset (PGPt F H) := SH.attach.image fun a =>
    ⟨span F {vH a.1}, finrank_span_singleton (hvH0 a.2)⟩
  have hPGH : card (PGPt F H) = q ^ 3 + q ^ 2 + q + 1 :=
    card_eq_fintype_card.symm.trans ((caprsm F H).2.2 hH4)
  rcases Finset.exists_mem_notMem_of_card_lt_card (s := shPts) (t := univ) (by
    have h1 : shPts.card ≤ q ^ 2 + q + 2 := hSH ▸ (Finset.card_attach (s := SH) ▸
      Finset.card_image_le)
    have h2 : 4 * q ^ 2 ≤ q ^ 3 := by
      rw [show q ^ 3 = q * q ^ 2 by ring]; exact Nat.mul_le_mul_right _ hq4
    have h3 : 4 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hq4
    rw [card_univ, hPGH]; omega) with ⟨L₀, _, hL₀⟩
  have hmissL : ∀ a ∈ SH, vH a ∉ L₀.1 := fun a ha hm => hL₀ (Finset.mem_image.2
    ⟨⟨a, ha⟩, mem_univ _, Subtype.ext (eq_of_le_of_finrank_eq
      ((span_singleton_le_iff_mem _ _).2 hm)
      ((finrank_span_singleton (hvH0 ha)).trans L₀.2.symm))⟩)
  have : Fintype (PGPt F (H ⧸ L₀.1)) := ofFinite _
  have hQ₀c : card (PGPt F (H ⧸ L₀.1)) = q ^ 2 + q + 1 :=
    card_eq_fintype_card.symm.trans ((caprsm F (H ⧸ L₀.1)).2.1
      (by have := finrank_quotient_add_finrank L₀.1; have := L₀.2; omega))
  have hex_pass : ∃ ℓ₀ : PGPt F (H ⧸ L₀.1),
      (SH.filter fun a => vH a ∈ ℓ₀.1.comap (mkQ L₀.1)) = ∅ := by
    by_contra hall
    have hge2 : ∀ ℓ : PGPt F (H ⧸ L₀.1),
        2 ≤ (SH.filter fun a => vH a ∈ ℓ.1.comap (mkQ L₀.1)).card := fun ℓ => by
      rcases Finset.nonempty_iff_ne_empty.2 (fun h => hall ⟨ℓ, h⟩) with ⟨a, ha⟩
      rcases mem_filter.1 ha with ⟨haS, haM⟩
      rcases hno_tan _ (by rw [ficomk, L₀.2, ℓ.2]) a haS haM with ⟨b, hbS, hba, hbM⟩
      have hsub : ({a, b} : Finset (Fin n)) ⊆
          SH.filter (fun i => vH i ∈ ℓ.1.comap (mkQ L₀.1)) := fun i hi => by
        rcases mem_insert.1 hi with rfl | hi
        · exact ha
        · exact (mem_singleton.1 hi) ▸ mem_filter.2 ⟨hbS, hbM⟩
      exact (card_pair hba.symm) ▸ card_le_card hsub
    have hle := (sum_le_sum (s := (univ : Finset (PGPt F (H ⧸ L₀.1))))
      fun ℓ _ => hge2 ℓ)
    rw [sum_const, card_univ, hQ₀c, smul_eq_mul, ← mkfica L₀.1 SH vH hmissL, hSH,
      show (q ^ 2 + q + 1) * 2 = 2 * q ^ 2 + 2 * q + 2 by ring] at hle
    have : 4 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hq4
    omega
  rcases hex_pass with ⟨ℓ₀, hℓ₀⟩
  let M₀ := ℓ₀.1.comap (mkQ L₀.1)
  have hM₀2 : finrank F M₀ = 2 := by rw [ficomk, L₀.2, ℓ₀.2]
  have hmissM : ∀ a ∈ SH, vH a ∉ M₀ := fun a ha hm =>
    Finset.notMem_empty a (hℓ₀ ▸ mem_filter.2 ⟨ha, hm⟩)
  have : Fintype (PGPt F (H ⧸ M₀)) := ofFinite _
  have hdvd : (q + 2) ∣ q ^ 2 + q + 2 := by
    rw [← hSH, mkfica M₀ SH vH hmissM]
    refine Finset.dvd_sum fun π _ => ?_
    let P := π.1.comap (mkQ M₀)
    let Fπ := SH.filter fun a => vH a ∈ P
    change (q + 2) ∣ Fπ.card
    by_cases hem : Fπ = ∅
    · simp [hem]
    rcases Finset.nonempty_iff_ne_empty.2 hem with ⟨a, ha⟩
    rcases mem_filter.1 ha with ⟨haS, haP⟩
    have hP3 : finrank F P = 3 := by rw [ficomk, hM₀2, π.2]
    have hLP : L₀.1 ≤ P := (lecomk L₀.1 ℓ₀.1).trans (lecomk M₀ π.1)
    have hnzL : mkQ L₀.1 (vH a) ≠ 0 := fun hz =>
      hmissL a haS ((Submodule.Quotient.mk_eq_zero L₀.1).1 hz)
    let M₁ := (span F {mkQ L₀.1 (vH a)}).comap (mkQ L₀.1)
    have hM₁2 : finrank F M₁ = 2 := by
      rw [ficomk, L₀.2, finrank_span_singleton hnzL]
    have hM₁P : M₁ ≤ P := fun x hx => by
      rcases mem_span_singleton.1 hx with ⟨c, hc⟩
      simpa using P.add_mem (hLP ((Submodule.Quotient.eq L₀.1).1 hc.symm)) (P.smul_mem c haP)
    rcases hno_tan M₁ hM₁2 a haS (subset_span (Set.mem_singleton _))
      with ⟨b, hbS, hba, hbM₁⟩
    have hfeq : Fπ = univ.filter fun i => col i ∈ P.map H.subtype := by
      ext i; simp only [Fπ, SH, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hiH, hv⟩ => ⟨vH i, hv, hvH (mem_filter.2 ⟨mem_univ i, hiH⟩)⟩,
        fun ⟨x, hx, hxi⟩ => ⟨hxi ▸ x.2, (show vH i = x from Subtype.ext
          ((hvH (mem_filter.2 ⟨mem_univ i, hxi ▸ x.2⟩)).trans hxi.symm)) ▸ hx⟩⟩
    rw [hfeq, hsec a b hba.symm (P.map H.subtype)
      ((fr_map Subtype.val_injective).trans hP3)
      ⟨vH a, haP, hvH haS⟩ ⟨vH b, hM₁P hbM₁, hvH hbS⟩, add_comm]
  rcases hdvd with ⟨t, ht⟩
  have hgt : q ≤ t + 1 := by nlinarith
  have hdvd4 : (q + 2) ∣ 4 := ⟨t + 1 - q, by zify [hgt]; linarith⟩
  have := Nat.le_of_dvd (by omega) hdvd4; omega
private lemma qamadi {F : Type*} [Field F] [DecidableEq F]
    {m r : ℕ} (hm : 2 ≤ m) (hr3 : r = 3)
    (c : Fin (2 * m) → F) (u : Fin (2 * m) → Fin 3 → F) (e : Fin 3 → F)
    (hc : ∀ i, c i ≠ 0)
    (hu : ∀ i, ((2 : F) = 0 ∧ u i = ![0, 1, 0]) ∨ u i = ![0, 0, 1] ∨ ∃ t : F, u i = ![1, t, t ^ 2])
    (hinj : Injective u)
    (hsum : ∀ j : Fin m, c ⟨j.1, by omega⟩ • u ⟨j.1, by omega⟩ +
      c ⟨m + j.1, by omega⟩ • u ⟨m + j.1, by omega⟩ = e) :
    ∃ col : Fin (2 * m) → Fin r → F, QDCol r m col ∧ HasMinDist (pcC col) 4 := by
  classical
  let col : Fin (2 * m) → Fin r → F := fun i s => c i * u i (s.cast hr3)
  have hcap' : ∀ i₁ i₂ i₃ : Fin (2 * m), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      ∀ a₁ a₂ a₃ : F, a₁ • col i₁ + a₂ • col i₂ + a₃ • col i₃ = 0 →
        a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := fun i₁ i₂ i₃ d12 d13 d23 a₁ a₂ a₃ hs => by
    let idx : Fin 3 → Fin (2 * m) := ![i₁, i₂, i₃]
    have hidx : Injective idx := fun x y h => by
      fin_cases x <;> fin_cases y
      exacts [rfl, (d12 h).elim, (d13 h).elim, (d12 h.symm).elim, rfl, (d23 h).elim,
        (d13 h.symm).elim, (d23 h.symm).elim, rfl]
    have hall := cohytr (u := fun k => u (idx k))
      (a := ![a₁ * c i₁, a₂ * c i₂, a₃ * c i₃])
      (fun k => hu (idx k)) (hinj.comp hidx)
      (funext fun (t : Fin 3) => by
        have ht := congrFun hs (Fin.cast hr3.symm t)
        simpa [Fin.sum_univ_three, idx, col, mul_assoc] using ht)
    exact ⟨(mul_eq_zero.1 (hall 0)).resolve_right (hc i₁),
      (mul_eq_zero.1 (hall 1)).resolve_right (hc i₂),
      (mul_eq_zero.1 (hall 2)).resolve_right (hc i₃)⟩
  have hnz : ∀ i, col i ≠ 0 := fun i h0 =>
    one_ne_zero (hcap' i ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
      ⟨if i.1 ≤ 1 then 2 else 1, by split_ifs <;> omega⟩
      (fun h => by have := Fin.mk.inj h; split_ifs at this <;> omega)
      (fun h => by have := Fin.mk.inj h; split_ifs at this <;> omega)
      (fun h => by have := Fin.mk.inj h; split_ifs at this <;> omega)
      1 0 0 (by simp [h0])).1
  have hnprop : ∀ i j : Fin (2 * m), i ≠ j → ∀ a : F, col i ≠ a • col j := fun i j hij a ha => by
    rcases Finset.exists_mem_notMem_of_card_lt_card (s := ({i, j} : Finset (Fin (2 * m))))
      (t := univ) (by rw [card_pair hij, Finset.card_fin]; omega) with ⟨l, _, hl⟩
    simp only [mem_insert, mem_singleton, not_or] at hl
    exact one_ne_zero (hcap' i j l hij (Ne.symm hl.1) (Ne.symm hl.2) 1 (-a) 0
      (by simp only [one_smul, neg_smul, zero_smul, add_zero, ha]; abel)).1
  exact ⟨col, ⟨hnz, hnprop, fun j₁ j₂ => funext fun s =>
      (congrFun (hsum j₁) (s.cast hr3)).trans (congrFun (hsum j₂) (s.cast hr3)).symm⟩,
    (qapami col).2
      ⟨(qpc_d3 col).2 ⟨hnz, hnprop⟩, hcap'⟩⟩
private lemma qm_suf (F : Type*) [Field F] [Fintype F] [DecidableEq F] {m : ℕ} (hm : 2 ≤ m)
    (h : (card F = 2 ∧ ∃ k : ℕ, 1 ≤ k ∧ m = 2 ^ k) ∨
      (card F % 2 = 0 ∧ 4 ≤ card F ∧ m = card F / 2 + 1) ∨
      (card F % 2 = 1 ∧ m = (card F + 1) / 2)) :
    ∃ col : Fin (2 * m) → Fin (qaryDiagRedundancy (card F) m) → F,
      QDCol (qaryDiagRedundancy (card F) m) m col ∧ HasMinDist (pcC col) 4 := by
  classical
  let q := card F
  have hq : 2 ≤ q := one_lt_card
  let r₀ := hammingRedundancy q (2 * m)
  let r := qaryDiagRedundancy q m
  rcases habo1 (q := q) (n := 2 * m) hq (by omega) with ⟨hr₀2, hlo, hhi⟩
  change 2 * m * (q - 1) ≤ q ^ r₀ - 1 at hlo
  change 3 ≤ r₀ → q ^ (r₀ - 1) - 1 < 2 * m * (q - 1) at hhi
  have hlift3 := fun {r : ℕ} (hr3 : r = 3) => qamadi (F := F) (r := r) hm hr3
  rcases h with (⟨hq2, k, hk1, rfl⟩ | ⟨hev, hq4, hmeq⟩ | ⟨hodd, hmeq⟩)
  · have hself : ∀ x : F, x + x = 0 := fun x => by
      rw [← two_mul, (ff_two0 F).2 (by omega), zero_mul]
    have h01 : ∀ x : F, x = 0 ∨ x = 1 := fun x => by
      have hu : (univ : Finset F) = {0, 1} := (Finset.eq_of_subset_of_card_le
        (subset_univ _) (by rw [card_univ, hq2, card_pair zero_ne_one])).symm
      have hx : x ∈ ({0, 1} : Finset F) := by rw [← hu]; exact mem_univ x
      simpa using hx
    have hr_eq : r = k + 2 := by
      rw [show r = r₀ from if_pos (Or.inl (by omega))]
      by_contra hne
      have h2m : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.pow_le_pow_right (n := 2) (by omega) (show r₀ ≤ k + 1 by omega)
        rw [show q = 2 from hq2] at hlo; omega
      · have hlt' := hhi (by omega); rw [show q = 2 from hq2] at hlt'
        have := Nat.pow_le_pow_right (n := 2) (by omega) (show k + 2 ≤ r₀ - 1 by omega)
        have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
        have : 2 ≤ 2 ^ (k + 1) := le_trans (by omega)
          (Nat.pow_le_pow_right (by omega) (show 1 ≤ k + 1 by omega))
        omega
    let emb : Fin (2 ^ k) ≃ (Fin k → F) :=
      (equivFinOfCardEq (by simp [show card F = 2 from hq2])).symm
    let col : Fin (2 * 2 ^ k) → Fin r → F := fun i t =>
      if t.1 = 0 then 1 else if ht1 : t.1 = 1 then (if i.1 < 2 ^ k then 0 else 1)
      else emb ⟨i.1 % 2 ^ k, Nat.mod_lt _ (by positivity)⟩ ⟨t.1 - 2, by omega⟩
    have hinj : Injective col := fun i₁ i₂ heq => by
      have hb := congrFun heq ⟨1, by omega⟩
      simp only [col, show ¬((1 : ℕ) = 0) by omega, ↓reduceIte, ↓reduceDIte] at hb
      have hmod : i₁.1 % 2 ^ k = i₂.1 % 2 ^ k := Fin.mk.inj (emb.injective (funext fun s => by
        simpa [col, show ¬(s.1 + 2 = 0) by omega, show ¬(s.1 + 2 = 1) by omega] using
          congrFun heq ⟨s.1 + 2, by omega⟩))
      by_cases b1 : i₁.1 < 2 ^ k <;> by_cases b2 : i₂.1 < 2 ^ k <;> simp [b1, b2] at hb
      · rw [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at hmod; exact Fin.ext hmod
      · have e1 : i₁.1 % 2 ^ k = i₁.1 - 2 ^ k := by
          conv_lhs => rw [show i₁.1 = 2 ^ k + (i₁.1 - 2 ^ k) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have e2 : i₂.1 % 2 ^ k = i₂.1 - 2 ^ k := by
          conv_lhs => rw [show i₂.1 = 2 ^ k + (i₂.1 - 2 ^ k) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        exact Fin.ext (by omega)
    have hcol : QDCol r (2 ^ k) col :=
      ⟨fun i h0 => by
         have h : col i ⟨0, by omega⟩ = 0 := congrFun h0 ⟨0, by omega⟩
         dsimp only [col] at h; rw [if_pos rfl] at h; exact one_ne_zero h,
       fun i j hij a ha => by
         rcases h01 a with ha0 | ha1
         · rw [ha0, zero_smul] at ha
           have h0 : col i ⟨0, by omega⟩ = 0 := congrFun ha ⟨0, by omega⟩
           dsimp only [col] at h0; rw [if_pos rfl] at h0; exact (one_ne_zero h0).elim
         · rw [ha1, one_smul] at ha; exact hij (hinj ha), fun j₁ j₂ => funext fun t => by
         have hsj : ∀ j : Fin (2 ^ k), col ⟨j.1, by omega⟩ t + col ⟨2 ^ k + j.1, by omega⟩ t =
               if t.1 = 1 then 1 else 0 := fun j => by
           have hm2 : (2 ^ k + j.1) % 2 ^ k = j.1 % 2 ^ k := Nat.add_mod_left _ _
           dsimp only [col]
           by_cases ht0 : t.1 = 0
           · simp [ht0, hself]
           · by_cases ht1 : t.1 = 1
             · simp [ht1, j.2, show ¬(2 ^ k + j.1 < 2 ^ k) by omega]
             · simp only [ht0, ↓reduceIte, ht1, ↓reduceDIte, Nat.add_mod_left]
               exact hself _
         simp only [Pi.add_apply, hsj]⟩
    refine ⟨col, hcol, (qapami col).2
      ⟨(qpc_d3 col).2 ⟨hcol.1, hcol.2.1⟩, fun i₁ i₂ i₃ h12 h13 h23 a₁ a₂ a₃ hs => ?_⟩⟩
    have hs0 : a₁ + a₂ + a₃ = 0 := by simpa [col] using congrFun hs ⟨0, by omega⟩
    have h2ne : ∀ {x y : Fin (2 * 2 ^ k)}, x ≠ y → col x + col y ≠ 0 := fun {x y} hne h0 =>
      hne (hinj (funext fun t => by
        have := congrArg (· + col y t) (congrFun h0 t); simpa [add_assoc, hself] using this))
    rcases h01 a₁ with rfl | rfl <;> rcases h01 a₂ with rfl | rfl <;>
      rcases h01 a₃ with rfl | rfl <;> simp only [zero_add, add_zero, hself, one_ne_zero] at hs0 <;>
        simp only [zero_add, add_zero, one_smul, zero_smul] at hs
    exacts [⟨rfl, rfl, rfl⟩, (h2ne h23 hs).elim, (h2ne h13 hs).elim, (h2ne h12 hs).elim]
  · have h2 : (2 : F) = 0 := (ff_two0 F).2 hev
    have hself : ∀ x : F, x + x = 0 := fun x => by rw [← two_mul, h2, zero_mul]
    have hr3 : r = 3 := by
      rw [show r = r₀ from if_pos (Or.inl hev)]; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [show r₀ = 2 by omega, show 2 * m = q + 2 by omega] at hlo
        have : q ^ 2 - 1 = (q + 1) * (q - 1) := by
          zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]; ring
        rw [this] at hlo
        have := Nat.le_of_mul_le_mul_right hlo (by omega); omega
      · have hlt' := hhi (by omega); rw [show 2 * m = q + 2 by omega] at hlt'
        have := Nat.pow_le_pow_right (n := q) (by omega) (show 3 ≤ r₀ - 1 by omega)
        have hle3 : (q + 2) * (q - 1) ≤ q ^ 3 - 1 := by
          have h1 : q + 2 ≤ q * q + q + 1 := by
            have := Nat.mul_le_mul_right q (show 1 ≤ q by omega); omega
          have h2 := Nat.mul_le_mul_right (q - 1) h1
          have h3 : (q * q + q + 1) * (q - 1) = q ^ 3 - 1 := by
            zify [show 1 ≤ q by omega, show 1 ≤ q ^ 3 from Nat.one_le_pow 3 q (by omega)]; ring
          omega
        omega
    have hinv : ∀ x : F, x + 1 + 1 = x := fun x => by rw [add_assoc, hself, add_zero]
    let half : Finset F := univ.filter fun x : F =>
      (equivFin F x).1 < (equivFin F (x + 1)).1
    have hhc : half.card = m - 1 := by
      have hcomp := Finset.card_filter_add_card_filter_not (s := (univ : Finset F))
        (p := fun x => (equivFin F x).1 < (equivFin F (x + 1)).1)
      have hbij : half.card = (univ.filter fun x : F =>
          ¬((equivFin F x).1 < (equivFin F (x + 1)).1)).card :=
        card_bij (fun x _ => x + 1)
          (fun x hx => mem_filter.2 ⟨mem_univ _,
            by rw [hinv]; exact not_lt.2 (le_of_lt (mem_filter.1 hx).2)⟩)
          (fun _ _ _ _ h => add_right_cancel h)
          (fun y hy => ⟨y + 1, mem_filter.2 ⟨mem_univ _, by
            rw [hinv]; have := (mem_filter.1 hy).2
            have hne : (equivFin F y).1 ≠ (equivFin F (y + 1)).1 := fun h =>
              one_ne_zero (add_left_cancel
                (((equivFin F).injective (Fin.ext h)).symm.trans
                (add_zero y).symm))
            omega⟩, hinv y⟩)
      change half.card + _ = _ at hcomp; rw [← hbij, card_univ] at hcomp
      change half.card + half.card = q at hcomp; omega
    let eH : Fin (m - 1) ≃ ↥half := (equivFinOfCardEq (by simp [hhc])).symm
    let u : Fin (2 * m) → Fin 3 → F := fun i =>
      if i.1 = 0 then ![0, 1, 0] else if i.1 = m then ![0, 0, 1]
      else let t := if h : i.1 < m then (eH ⟨i.1 - 1, by omega⟩).1
        else (eH ⟨i.1 - m - 1, by omega⟩).1 + 1; ![1, t, t ^ 2]
    refine hlift3 hr3 (fun _ => 1) u ![0, 1, 1] (fun _ => one_ne_zero)
      (fun i => by
        dsimp only [u]; split_ifs
        exacts [Or.inl ⟨h2, rfl⟩, Or.inr (Or.inl rfl),
          Or.inr (Or.inr ⟨_, rfl⟩), Or.inr (Or.inr ⟨_, rfl⟩)])
      (fun i₁ i₂ he => ?_) (fun j => ?_)
    · have h0 := congrFun he 0; have h1 := congrFun he 1
      dsimp only [u] at h0 h1
      have hm0 : m ≠ 0 := by omega
      by_cases a0 : i₁.1 = 0
      · by_cases b0 : i₂.1 = 0
        · exact Fin.ext (a0.trans b0.symm)
        · by_cases bm : i₂.1 = m
          · simp [a0, bm, hm0] at h1
          · simp [a0, b0, bm] at h0
      · by_cases b0 : i₂.1 = 0
        · by_cases am : i₁.1 = m
          · simp [am, b0, hm0] at h1
          · simp [a0, b0, am] at h0
        · by_cases am : i₁.1 = m
          · by_cases bm : i₂.1 = m
            · exact Fin.ext (am.trans bm.symm)
            · simp [am, b0, bm, hm0] at h0
          · by_cases bm : i₂.1 = m
            · simp [a0, am, bm, hm0] at h0
            · simp only [a0, b0, am, bm, ↓reduceIte] at h1
              change (if h : i₁.1 < m then _ else _) = (if h : i₂.1 < m then _ else _) at h1
              split_ifs at h1 with l1 l2 l2
              · have := Fin.mk.inj (eH.injective (Subtype.ext h1)); exact Fin.ext (by omega)
              · have p1 := (mem_filter.1 (eH ⟨i₁.1 - 1, by omega⟩).2).2
                have p2 := (mem_filter.1 (eH ⟨i₂.1 - m - 1, by omega⟩).2).2
                rw [h1, hinv] at p1; omega
              · have p1 := (mem_filter.1 (eH ⟨i₁.1 - m - 1, by omega⟩).2).2
                have p2 := (mem_filter.1 (eH ⟨i₂.1 - 1, by omega⟩).2).2
                rw [← h1, hinv] at p2; omega
              · have := Fin.mk.inj (eH.injective (Subtype.ext (add_right_cancel h1)))
                exact Fin.ext (by omega)
    · simp only [one_smul]
      by_cases hj0 : j.1 = 0
      · ext s; fin_cases s <;> simp [u, hj0, show m ≠ 0 by omega]
      · have hsq : ∀ t : F, t ^ 2 + (t + 1) ^ 2 = 1 := fun t => by
          calc t ^ 2 + (t + 1) ^ 2 = (t ^ 2 + t ^ 2) + 2 * t + 1 := by ring
            _ = 1 := by rw [hself, h2, zero_mul, add_zero, zero_add]
        have hidx : (⟨m + j.1 - m - 1, by omega⟩ : Fin (m - 1)) = ⟨j.1 - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        ext s; fin_cases s <;>
          simp only [u, hj0, j.2, show j.1 ≠ m by omega, show m + j.1 ≠ 0 by omega,
            show m + j.1 ≠ m by omega, show ¬(m + j.1 < m) by omega, ↓reduceIte, ↓reduceDIte,
            hidx, Pi.add_apply]
        · exact hself 1
        · change (eH _).1 + ((eH _).1 + 1) = 1; rw [← add_assoc, hself, zero_add]
        · exact hsq _
  · have h2ne : (2 : F) ≠ 0 := fun h => by have := (ff_two0 F).1 h; omega
    have hr₀2 : r₀ = 2 := by
      by_contra hne; have hlt := hhi (by omega)
      have := Nat.pow_le_pow_right (n := q) (by omega) (show 2 ≤ r₀ - 1 by omega)
      have : q ^ 2 - 1 = (q + 1) * (q - 1) := by
        zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]; ring
      rw [show 2 * m = q + 1 by omega] at hlt; omega
    have hr3 : r = 3 := by
      have : r = r₀ + 1 := if_neg (by
        change ¬(q % 2 = 0 ∨ 2 * m ≤ q ^ (r₀ - 1) - 1); rw [hr₀2]; simp; omega)
      omega
    obtain ⟨η, hη0, hη_nsq⟩ : ∃ η : F, η ≠ 0 ∧ ∀ t : F, t ^ 2 ≠ η := by
      have hns : ¬Surjective (fun x : F => x ^ 2) := fun hs => by
        have h1 : (1 : F) = -1 := (Finite.injective_iff_surjective.2 hs)
          (show (1 : F) ^ 2 = (-1) ^ 2 by ring)
        exact h2ne (by linear_combination h1)
      have hex : ∃ η : F, ∀ t : F, t ^ 2 ≠ η := by
        by_contra hall; exact hns fun y => by
          by_contra hny; exact hall ⟨y, fun t ht => hny ⟨t, ht⟩⟩
      rcases hex with ⟨η, hη⟩; exact ⟨η, fun h0 => hη 0 (by simp [h0]), hη⟩
    have hinv : ∀ {t : F}, t ≠ 0 → η * (η * t⁻¹)⁻¹ = t := fun ht => by field_simp [hη0, ht]
    let half : Finset F := univ.filter fun t : F =>
      t ≠ 0 ∧ (equivFin F t).1 < (equivFin F (η * t⁻¹)).1
    have hhc : half.card = m - 1 := by
      let oth : Finset F := univ.filter fun t : F =>
        t ≠ 0 ∧ ¬((equivFin F t).1 < (equivFin F (η * t⁻¹)).1)
      have hbij : half.card = oth.card := card_bij (fun t _ => η * t⁻¹)
        (fun t ht => mem_filter.2 ⟨mem_univ _,
          mul_ne_zero hη0 (inv_ne_zero (mem_filter.1 ht).2.1),
          by rw [hinv (mem_filter.1 ht).2.1]
             exact not_lt.2 (le_of_lt (mem_filter.1 ht).2.2)⟩)
        (fun a ha b hb h => by
          rw [← hinv (mem_filter.1 ha).2.1, h, hinv (mem_filter.1 hb).2.1])
        (fun y hy => by
          rcases (mem_filter.1 hy).2 with ⟨hy0, hnl⟩
          have hne : (equivFin F y).1 ≠ (equivFin F (η * y⁻¹)).1 := fun h =>
            hη_nsq y (by
              have he := ((equivFin F).injective (Fin.ext h)).symm
              have := congrArg (· * y) he
              rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one] at this
              rw [this]; ring)
          exact ⟨η * y⁻¹, mem_filter.2 ⟨mem_univ _,
            mul_ne_zero hη0 (inv_ne_zero hy0), by rw [hinv hy0]; omega⟩, hinv hy0⟩)
      have hun : half ∪ oth = univ.erase (0 : F) := by
        ext t; simp only [half, oth, mem_union, mem_filter, mem_univ,
          true_and, mem_erase, and_true]; tauto
      have htot := Finset.card_union_of_disjoint (s := half) (t := oth)
        (disjoint_left.2 fun _ h1 h2 =>
          (mem_filter.1 h2).2.2 (mem_filter.1 h1).2.2)
      rw [hun, card_erase_of_mem (mem_univ 0), card_univ, ← hbij] at htot
      change q - 1 = half.card + half.card at htot; omega
    let eH : Fin (m - 1) ≃ ↥half := (equivFinOfCardEq (by simp [hhc])).symm
    have htnz : ∀ s, (eH s).1 ≠ 0 := fun s => (mem_filter.1 (eH s).2).2.1
    have hdnz : ∀ t : F, η - t ^ 2 ≠ 0 := fun t h => hη_nsq t (sub_eq_zero.1 h).symm
    let c : Fin (2 * m) → F := fun i =>
      if i.1 = 0 then 1 else if i.1 = m then -η
      else if h : i.1 < m then η * (η - (eH ⟨i.1 - 1, by omega⟩).1 ^ 2)⁻¹
      else -((eH ⟨i.1 - m - 1, by omega⟩).1 ^ 2) *
        (η - (eH ⟨i.1 - m - 1, by omega⟩).1 ^ 2)⁻¹
    let u : Fin (2 * m) → Fin 3 → F := fun i =>
      if i.1 = 0 then ![1, 0, 0 ^ 2] else if i.1 = m then ![0, 0, 1]
      else let t := if h : i.1 < m then (eH ⟨i.1 - 1, by omega⟩).1
        else η * (eH ⟨i.1 - m - 1, by omega⟩).1⁻¹; ![1, t, t ^ 2]
    refine hlift3 hr3 c u ![1, 0, -η]
      (fun i => by
        dsimp only [c]; split_ifs
        exacts [one_ne_zero, neg_ne_zero.2 hη0, mul_ne_zero hη0 (inv_ne_zero (hdnz _)),
          mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 (htnz _))) (inv_ne_zero (hdnz _))])
      (fun i => by
        dsimp only [u]; split_ifs
        exacts [Or.inr (Or.inr ⟨0, rfl⟩), Or.inr (Or.inl rfl),
          Or.inr (Or.inr ⟨_, rfl⟩), Or.inr (Or.inr ⟨_, rfl⟩)])
      (fun i₁ i₂ he => ?_) (fun j => ?_)
    · have h0 := congrFun he 0; have h1 := congrFun he 1
      dsimp only [u] at h0 h1
      by_cases am : i₁.1 = m <;> by_cases bm : i₂.1 = m
      · exact Fin.ext (am.trans bm.symm)
      · have hm0 : m ≠ 0 := by omega
        by_cases b0 : i₂.1 = 0
        · simp [am, b0, hm0] at h0
        · simp [am, bm, b0, hm0] at h0
      · have hm0 : m ≠ 0 := by omega
        by_cases a0 : i₁.1 = 0
        · simp [bm, a0, hm0] at h0
        · simp [am, bm, a0, hm0] at h0
      · by_cases a0 : i₁.1 = 0 <;> by_cases b0 : i₂.1 = 0 <;>
          simp only [a0, b0, am, bm, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        · exact Fin.ext (a0.trans b0.symm)
        · split_ifs at h1 with l2
          · exact (htnz _ h1.symm).elim
          · exact (mul_ne_zero hη0 (inv_ne_zero (htnz ⟨i₂.1 - m - 1, by omega⟩)) h1.symm).elim
        · split_ifs at h1 with l1
          · exact (htnz _ h1).elim
          · exact (mul_ne_zero hη0 (inv_ne_zero (htnz ⟨i₁.1 - m - 1, by omega⟩)) h1).elim
        · split_ifs at h1 with l1 l2 l2
          · have := Fin.mk.inj (eH.injective (Subtype.ext h1)); exact Fin.ext (by omega)
          · have p1 := (mem_filter.1 (eH ⟨i₁.1 - 1, by omega⟩).2).2.2
            have p2 := (mem_filter.1 (eH ⟨i₂.1 - m - 1, by omega⟩).2).2.2
            rw [h1, hinv (htnz _)] at p1; omega
          · have p1 := (mem_filter.1 (eH ⟨i₁.1 - m - 1, by omega⟩).2).2.2
            have p2 := (mem_filter.1 (eH ⟨i₂.1 - 1, by omega⟩).2).2.2
            rw [← h1, hinv (htnz _)] at p2; omega
          · have := Fin.mk.inj (eH.injective (Subtype.ext
              (inv_injective (mul_left_cancel₀ hη0 h1))))
            exact Fin.ext (by omega)
    · by_cases hj0 : j.1 = 0
      · ext s; fin_cases s <;> simp [c, u, hj0, show m ≠ 0 by omega]
      · set t := (eH ⟨j.1 - 1, by omega⟩).1
        have ht0 : t ≠ 0 := htnz _
        have hd0 : η - t ^ 2 ≠ 0 := hdnz t
        have hidx : (⟨m + j.1 - m - 1, by omega⟩ : Fin (m - 1)) = ⟨j.1 - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        ext s; fin_cases s <;>
          simp only [c, u, hj0, j.2, show j.1 ≠ m by omega, show m + j.1 ≠ 0 by omega,
            show m + j.1 ≠ m by omega, show ¬(m + j.1 < m) by omega, ↓reduceIte, ↓reduceDIte,
            hidx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · change η * (η - t ^ 2)⁻¹ * 1 + -(t ^ 2) * (η - t ^ 2)⁻¹ * 1 = 1
          field_simp [hd0]; ring
        · change η * (η - t ^ 2)⁻¹ * t + -(t ^ 2) * (η - t ^ 2)⁻¹ * (η * t⁻¹) = 0
          field_simp [hd0, ht0]; ring
        · change η * (η - t ^ 2)⁻¹ * t ^ 2 + -(t ^ 2) * (η - t ^ 2)⁻¹ * (η * t⁻¹) ^ 2 = -η
          field_simp [hd0, ht0]; ring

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
  classical
  let q := card F
  have hq : 2 ≤ q := one_lt_card
  have hE : HasMinDist (zeroSumHyperplane F m) 2 ∧
      finrank F ↥(zeroSumHyperplane F m) = m - 1 :=
    (core_hp hm _).2
      ⟨fun _ => 1, rfl, fun _ => one_ne_zero, by ext u; simp [zeroSumHyperplane, wSum]⟩
  refine ⟨fun C hC => ⟨hC.1, fun h5 => ?_⟩, ?_⟩
  · rcases (qcoh3_ex hm C).1 hC with ⟨_, T, hT, heq⟩
    rcases (core_hp hm T).1 hT with ⟨a, ha0, hanz, rfl⟩
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨1, by omega⟩
    have hj01 : j1 ≠ j0 := fun h => by have := Fin.mk.inj h; omega
    let u : Fin m → F := Pi.single j1 1 - (a j1) • Pi.single j0 1
    have huT : u ∈ LinearMap.ker (wSum a) := by
      change ∑ j : Fin m, a j * u j = 0
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [show a j0 = 1 from ha0, one_mul, sub_self]
    have hu_wt : hammingNorm u = 2 := by
      have : (univ.filter fun j : Fin m => u j ≠ 0) = {j1, j0} := by
        ext j
        by_cases h1 : j = j1
        · subst h1; simp [u, Pi.single_apply, hj01]
        · by_cases h0 : j = j0
          · subst h0; simp [u, Pi.single_apply, hj01.symm, hanz j1]
          · simp [u, Pi.single_apply, h1, h0]
      rw [hammingNorm, this, card_pair hj01]
    have hmem : doublingMap F m u ∈ C :=
      (heq ▸ ⟨u, huT, rfl⟩ : doublingMap F m u ∈ C ⊓ diagonalSubspace F m).1
    have hne : doublingMap F m u ≠ 0 := fun h => by
      have := dbl_inj F m (h.trans (map_zero _).symm); simp [this] at hu_wt
    have hw := h5 _ hmem hne
    rw [wt_dbl, hu_wt] at hw; omega
  have hmax_eq : maxDiagCoherentDim F m 3 = 2 * m - qaryDiagRedundancy q m :=
    (problem_6_32_qary_nocost_dichotomy F hm).2.1
  let r₀ := hammingRedundancy q (2 * m)
  let r := qaryDiagRedundancy q m
  rcases habo1 (q := q) (n := 2 * m) hq (by omega) with ⟨hr₀2, hlo, hhi⟩
  change 2 ≤ r₀ at hr₀2
  change 2 * m * (q - 1) ≤ q ^ r₀ - 1 at hlo
  change 3 ≤ r₀ → q ^ (r₀ - 1) - 1 < 2 * m * (q - 1) at hhi
  have hr_le : r ≤ 2 * m := by
    have := qar0pl hq hm
    dsimp only [r, qaryDiagRedundancy]; split_ifs <;> omega
  have hex_iff_col :
      (∃ C : Submodule F (Fin (2 * m) → F),
        IsQDiagCoherent F m 3 C ∧ finrank F C = maxDiagCoherentDim F m 3 ∧
          HasMinDist C 4) ↔
      ∃ col : Fin (2 * m) → Fin r → F, QDCol r m col ∧ HasMinDist (pcC col) 4 := by
    rw [hmax_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨C, hcoh, hdim, h4⟩
      rcases (qcoh3_ex hm C).1 hcoh with ⟨_, T, hT, heq⟩
      let C' := (comaco hm hT 4 (2 * m - r)).symm ⟨C, h4, heq ▸ inf_le_left, hdim⟩
      rcases eqpaof C'.1 (r := r) (by have := C'.2.2.2; omega) with
        ⟨col, hC'eq, _⟩
      exact ⟨col, (paqdEm hm col).1
        ⟨hamo (hC'eq ▸ C'.2.1) (by omega), hC'eq ▸ C'.2.2.1⟩, hC'eq ▸ C'.2.1⟩
    · rintro ⟨col, hcol, h4⟩
      rcases (paqdEm hm col).2 hcol with ⟨h3, hle⟩
      exact ⟨pcC col, qcoh_le (d := 3) h3 hle
          (hE.2.trans (maditw F (by omega)).symm), fr_pc col (qadico hm hcol), h4⟩
  rw [hex_iff_col]
  constructor
  · rintro ⟨col, hcol, h4⟩
    have hcap := ((qapami col).1 h4).2
    have hr3 : 3 ≤ r := by
      by_contra hlt
      have hli : LinearIndependent F ![col ⟨0, by omega⟩, col ⟨1, by omega⟩, col ⟨2, by omega⟩] :=
        Fintype.linearIndependent_iff.2 fun g hg t => by
          rw [Fin.sum_univ_three] at hg
          have h := hcap ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (by intro h; have := Fin.mk.inj h; omega) (by intro h; have := Fin.mk.inj h; omega)
            (by intro h; have := Fin.mk.inj h; omega) (g 0) (g 1) (g 2) (by simpa using hg)
          fin_cases t; exacts [h.1, h.2.1, h.2.2]
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_fin, finrank_fin_fun] at hle; omega
    by_cases hq2 : q = 2
    · left; refine ⟨hq2, r - 2, by omega, ?_⟩
      have hreq : r = r₀ := if_pos (Or.inl (by omega))
      have hp := (caplpe hr3 (by omega) (finrank_fin_fun F) col
        hcol.1 hcap ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have := Fin.mk.inj h; omega)).2.2.1
      change 2 * m ≤ 2 + (q ^ (r - 2) - 1) / (q - 1) *
        (if q % 2 = 0 then q else q - 1) at hp
      simp only [hq2, Nat.mod_self, ↓reduceIte, show 2 - 1 = 1 from rfl, Nat.div_one] at hp
      have hpow : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
        conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
        ring
      have : 1 ≤ 2 ^ (r - 2) := Nat.one_le_two_pow
      have hlb := hhi (by omega); rw [← hreq] at hlb; simp only [hq2] at hlb
      omega
    · by_cases hev : q % 2 = 0
      · have hq4 : 4 ≤ q := by omega
        have hreq : r = r₀ := if_pos (Or.inl hev)
        rcases qsuon hq (r - 2) with ⟨L₂, hL₂⟩
        have hL₂div : (q ^ (r - 2) - 1) / (q - 1) = L₂ := by
          rw [hL₂, Nat.mul_div_cancel_left _ (by omega)]
        have hp := (caplpe hr3 (by omega) (finrank_fin_fun F) col
          hcol.1 hcap ⟨0, by omega⟩ ⟨1, by omega⟩
          (by intro h; have := Fin.mk.inj h; omega)).2.2.1
        have hub : 2 * m ≤ 2 + L₂ * q := by
          simpa [show card F = q from rfl, hev, hL₂div] using hp
        have hqr1 : q ^ (r - 1) - 1 = (q * L₂ + 1) * (q - 1) := by
          have hpos : 1 ≤ q ^ (r - 2) := Nat.one_le_pow _ q (by omega)
          have hqp : q ^ (r - 1) = q * q ^ (r - 2) := by
            conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
            ring
          have h1 : q ^ (r - 1) - 1 = q * (q ^ (r - 2) - 1) + (q - 1) := by
            rw [hqp]; zify [hpos, show 1 ≤ q by omega,
              show 1 ≤ q * q ^ (r - 2) from Nat.one_le_iff_ne_zero.2 (by positivity)]; ring
          rw [h1, hL₂]; ring
        have hlb : q * L₂ + 2 ≤ 2 * m := by
          have hlt := hhi (by omega); rw [← hreq, hqr1] at hlt
          by_contra hnot; exact not_le.2 hlt (Nat.mul_le_mul_right (q - 1) (by omega))
        have h2m_eq : 2 * m = 2 + L₂ * q := by
          change 2 * m ≤ 2 + (q ^ (r - 2) - 1) / (q - 1) *
            (if q % 2 = 0 then q else q - 1) at hp
          rw [hL₂div, if_pos hev] at hp; rw [mul_comm q L₂] at hlb; omega
        by_cases hr_eq3 : r = 3
        · right; left
          rw [hr_eq3, show 3 - 2 = 1 from rfl, pow_one] at hL₂
          have hL1 : L₂ = 1 :=
            Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) (hL₂.symm.trans (mul_one _).symm)
          exact ⟨hev, hq4, by rw [hL1] at h2m_eq; omega⟩
        · exact (evhyca hq4 hev (by omega) (by omega) hcol.1 hcap
            (by rw [hL₂div]; exact h2m_eq)).elim
      · have hodd : q % 2 = 1 := by omega
        have hq3 : 3 ≤ q := by omega
        right; right; refine ⟨hodd, ?_⟩
        have h0m : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨m + 0, by omega⟩ :=
          fun h => by have := Fin.mk.inj h; omega
        have hmd : ((q ^ (r - 2) - 1) / (q - 1)) * (q - 1) = q ^ (r - 2) - 1 :=
          Nat.div_mul_cancel (qsuon hq (r - 2))
        have hpr2 : 1 ≤ q ^ (r - 2) := Nat.one_le_pow _ q (by omega)
        have hub : 2 * m ≤ q ^ (r - 2) + 1 := by
          have hp := (caplpe hr3 (by omega) (finrank_fin_fun F) col
            hcol.1 hcap ⟨0, by omega⟩ ⟨m + 0, by omega⟩ h0m).2.2.1
          simp only [show card F = q from rfl, show q % 2 ≠ 0 by omega, ↓reduceIte,
            hmd] at hp; omega
        have hloss : ¬(2 * m ≤ q ^ (r₀ - 1) - 1) := fun hc0 => by
          have hreq : r = r₀ := if_pos (Or.inr hc0)
          have hlt := hhi (by omega); rw [← hreq] at hlt
          have hqp : q ^ (r - 1) = q * q ^ (r - 2) := by
            conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
            ring
          have hge3 : 3 ≤ q ^ (r - 2) := le_trans hq3 (Nat.le_self_pow (by omega) q)
          have hprod : (q ^ (r - 2) + 1) * (q - 1) ≤ q ^ (r - 1) - 1 := by
            have hlt_qr : q ≤ q ^ (r - 2) := Nat.le_self_pow (by omega) q
            have hexp : (q ^ (r - 2) + 1) * (q - 1) + (q ^ (r - 2) - q) = q * q ^ (r - 2) - 1 := by
              zify [show 1 ≤ q by omega, hlt_qr,
                show 1 ≤ q * q ^ (r - 2) from Nat.one_le_iff_ne_zero.2 (by positivity)]
              ring
            rw [hqp, ← hexp]; omega
          exact not_le.2 hlt ((Nat.mul_le_mul_right (q - 1) hub).trans hprod)
        have hreq : r = r₀ + 1 := if_neg (by rintro (h | h); exacts [by omega, hloss h])
        have hqodd : q ^ (r - 2) % 2 = 1 := by
          have : ∀ t : ℕ, q ^ t % 2 = 1 := fun t => by
            induction t with
            | zero => simp
            | succ t ih => rw [pow_succ, Nat.mul_mod, ih, hodd]
          exact this (r - 2)
        have h2m_eq : 2 * m = q ^ (r - 2) + 1 := by
          rw [show r₀ - 1 = r - 2 by omega] at hloss; omega
        by_cases hr_eq3 : r = 3
        · rw [hr_eq3] at h2m_eq; simp at h2m_eq; omega
        · exfalso
          let e : Fin r → F := col ⟨0, by omega⟩ + col ⟨m + 0, by omega⟩
          have he_sum : ∀ j : Fin m, col ⟨j.1, by omega⟩ + col ⟨m + j.1, by omega⟩ = e :=
            fun j => hcol.2.2 j ⟨0, by omega⟩
          have he0 : e ≠ 0 := fun h0 => hcol.2.1 _ _ h0m (-1)
            (by simpa using eq_neg_of_add_eq_zero_left h0)
          have hnot_e : ∀ (i : Fin (2 * m)) (c : F), col i ≠ c • e := fun i c hce => by
            have hc0 : c ≠ 0 := fun h0 => hcol.1 i (by simp [hce, h0])
            by_cases hi : i.1 < m
            · have hs := he_sum ⟨i.1, hi⟩; simp only [Fin.eta] at hs; rw [hce] at hs
              exact hcol.2.1 ⟨m + i.1, by omega⟩ i (fun h => by have := Fin.mk.inj h; omega)
                ((1 - c) * c⁻¹) (by rw [eq_sub_of_add_eq' hs, hce, smul_smul, mul_assoc,
                  inv_mul_cancel₀ hc0, mul_one, sub_smul, one_smul])
            · have hs := he_sum ⟨i.1 - m, by omega⟩
              have : m ≤ i.1 ∧ i.1 < 2 * m := ⟨Nat.le_of_not_lt hi, i.2⟩
              have hm_eq : (⟨m + (i.1 - m), by omega⟩ : Fin (2 * m)) = i :=
                Fin.ext (by dsimp only; omega)
              rw [hm_eq, hce] at hs
              exact hcol.2.1 ⟨i.1 - m, by omega⟩ i (fun h => by have := Fin.mk.inj h; omega)
                ((1 - c) * c⁻¹) (by rw [eq_sub_of_add_eq hs, hce, smul_smul, mul_assoc,
                  inv_mul_cancel₀ hc0, mul_one, sub_smul, one_smul])
          have hpsec : ∀ (j : Fin m) (P : Submodule F (Fin r → F)),
              finrank F P = 3 → col ⟨j.1, by omega⟩ ∈ P → col ⟨m + j.1, by omega⟩ ∈ P →
              (univ.filter fun i : Fin (2 * m) => col i ∈ P).card = 2 + (q - 1) :=
            fun j P hP ha hb => by
              have h := casepl hr3 (by omega) hcol.1 hcap
                ⟨j.1, by omega⟩ ⟨m + j.1, by omega⟩ (fun h => by have := Fin.mk.inj h; omega)
                (by simp only [show card F = q from rfl, show q % 2 ≠ 0 by omega,
                  ↓reduceIte, hmd]; omega) P hP ha hb
              simpa [show card F = q from rfl, show q % 2 ≠ 0 by omega] using h
          rcases pgsuca (by omega) (by omega) hcap ⟨0, by omega⟩ ⟨m + 0, by omega⟩
            h0m (q - 1) (hpsec ⟨0, by omega⟩) with ⟨H, hH4, h0H, hmH, hSHc⟩
          set SH := univ.filter fun i : Fin (2 * m) => col i ∈ H
          have hSH : SH.card = q ^ 2 + 1 := by
            change SH.card = 2 + (q + 1) * (q - 1) at hSHc
            zify [show 1 ≤ q by omega] at hSHc ⊢; linarith
          let vH : Fin (2 * m) → H := fun i => if hi : col i ∈ H then ⟨col i, hi⟩ else 0
          let xe : H := ⟨e, H.add_mem h0H hmH⟩
          have hxe0 : xe ≠ 0 := fun h => he0 (congrArg Subtype.val h)
          let Ee := span F {xe}
          have hmissE : ∀ a ∈ SH, vH a ∉ Ee := fun a ha hm => by
            rcases mem_span_singleton.1 hm with ⟨c, hc⟩
            exact hnot_e a c (by
              have := congrArg Subtype.val hc.symm
              simpa [vH, (mem_filter.1 ha).2, xe] using this)
          have : Fintype (PGPt F (H ⧸ Ee)) := ofFinite _
          have hQec : card (PGPt F (H ⧸ Ee)) = q ^ 2 + q + 1 := by
            rw [← card_eq_fintype_card]
            exact (caprsm F (H ⧸ Ee)).2.1 (by
              have := finrank_quotient_add_finrank Ee
              rw [finrank_span_singleton hxe0, hH4] at this; omega)
          have hex_pass : ∃ ℓ₀ : PGPt F (H ⧸ Ee),
              (SH.filter fun a => vH a ∈ ℓ₀.1.comap (mkQ Ee)) = ∅ := by
            by_contra hall
            have hle := sum_le_sum (s := (univ : Finset (PGPt F (H ⧸ Ee))))
              fun ℓ _ => Nat.succ_le_of_lt
                (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun h => hall ⟨ℓ, h⟩))
            simp only [sum_const, card_univ, hQec, smul_eq_mul] at hle
            have hsum := mkfica Ee SH vH hmissE; omega
          rcases hex_pass with ⟨ℓ₀, hℓ₀⟩
          let M₀ := ℓ₀.1.comap (mkQ Ee)
          have hM₀2 : finrank F M₀ = 2 := by
            rw [ficomk, finrank_span_singleton hxe0, ℓ₀.2]
          have hmissM : ∀ a ∈ SH, vH a ∉ M₀ := fun a ha hm => by
            have : a ∈ (∅ : Finset _) := hℓ₀ ▸ mem_filter.2 ⟨ha, hm⟩; simp at this
          have : Fintype (PGPt F (H ⧸ M₀)) := ofFinite _
          have hdvd : (q + 1) ∣ q ^ 2 + 1 := by
            rw [← hSH, mkfica M₀ SH vH hmissM]
            refine Finset.dvd_sum fun π _ => ?_
            set Fπ := SH.filter fun a => vH a ∈ π.1.comap (mkQ M₀)
            by_cases hem : Fπ = ∅
            · simp [hem]
            · rcases Finset.nonempty_iff_ne_empty.2 hem with ⟨a, ha⟩
              rcases mem_filter.1 ha with ⟨haS, haP⟩
              let P := π.1.comap (mkQ M₀)
              have hP3 : finrank F P = 3 := by rw [ficomk, hM₀2, π.2]
              have heP : e ∈ P.map H.subtype :=
                ⟨xe, lecomk M₀ π.1 (lecomk Ee ℓ₀.1
                  (subset_span (Set.mem_singleton xe))), rfl⟩
              have haPm : col a ∈ P.map H.subtype :=
                ⟨vH a, haP, by simp [vH, (mem_filter.1 haS).2]⟩
              let j : Fin m := if h : a.1 < m then ⟨a.1, h⟩ else ⟨a.1 - m, by omega⟩
              have hjP : col ⟨j.1, by omega⟩ ∈ P.map H.subtype ∧
                  col ⟨m + j.1, by omega⟩ ∈ P.map H.subtype := by
                have hs := he_sum j
                by_cases hlt' : a.1 < m
                · have heq' : (⟨j.1, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by simp [j, hlt'])
                  rw [heq'] at hs ⊢
                  exact ⟨haPm, eq_sub_of_add_eq' hs ▸ (P.map H.subtype).sub_mem heP haPm⟩
                · have heq' : (⟨m + j.1, by omega⟩ : Fin (2 * m)) = a :=
                    Fin.ext (by simp [j, hlt']; omega)
                  rw [heq'] at hs ⊢
                  exact ⟨eq_sub_of_add_eq hs ▸ (P.map H.subtype).sub_mem heP haPm, haPm⟩
              have hfeq : Fπ = univ.filter fun i => col i ∈ P.map H.subtype := by
                ext i; simp only [Fπ, SH, mem_filter, mem_univ, true_and]
                exact ⟨fun ⟨hiH, hv⟩ => ⟨vH i, hv, by simp [vH, hiH]⟩, fun ⟨x, hx, hxi⟩ =>
                    have hiH : col i ∈ H := hxi ▸ x.2
                    have hvi : vH i = x := Subtype.ext (by
                      dsimp only [vH]; rw [dif_pos hiH]; exact hxi.symm)
                    ⟨hiH, hvi ▸ hx⟩⟩
              rw [hfeq, hpsec j (P.map H.subtype)
                ((fr_map Subtype.val_injective).trans hP3) hjP.1 hjP.2,
                show 2 + (q - 1) = q + 1 by omega]
          rcases hdvd with ⟨t, ht⟩
          have hdvd2 : (q + 1) ∣ 2 :=
            ⟨t + 1 - q, by have : q ≤ t + 1 := by nlinarith
                           zify [this]; linarith⟩
          have := Nat.le_of_dvd (by omega) hdvd2; omega
  · exact qm_suf F hm

end Arxiv261033676

end
