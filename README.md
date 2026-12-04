# arxiv-2610-33676

Lean 4 / Mathlib formalization resolving Problems 6.30, 6.31, and 6.32 posed by
Jon-Lark Kim (*Extremal diagonal-coherent binary codes: shortened Hamming cores,
deep holes, and the 64 I-Ching hexagrams*,
[arXiv:2610.33676v1](https://arxiv.org/abs/2610.33676), 2026).

## Main results

For a finite field `F_q` of order `q >= 2`, a fold count `s >= 2`, and a block
length `m >= 1`, the `s`-fold diagonal map `iota_s : F_q^m -> F_q^{s m}` has
image `Delta_m^{(s)}` (with `iota = iota_2` and `Delta_m = Delta_m^{(2)}`) and
multiplies Hamming weight by `s`, so every linear code `C <= F_q^{s m}` with
`d(C) >= d` satisfies `|C cap Delta_m^{(s)}| <= q^{kappa_q(m, ceil(d / s))}`,
where `kappa_q(n, d)` is the largest dimension of a linear code in `F_q^n` of
minimum distance at least `d`. Codes attaining this bound are
`d`-diagonal-coherent, with maximum dimensions `kappa_q^{diag}(m, d)` (for
`s = 2`) and `kappa_2^{(s, diag)}(m, d)` (for general `s` over `F_2`). The
module `Arxiv261033676.lean` proves:

1. **Dual sphere-packing obstruction and disproof of Problem 6.30**
   (`dual_sphere_packing_obstruction`, `maxCodeDim_sixteen_six`,
   `gold_code_parameters`, `maxCodeDim_twentyeight_twelve`,
   `optimal_32_12_max_diagonal_intersection`, `no_optimal_12_diagCoherent_32`,
   `problem_6_30_disproof`, `problem_6_30_disproof_ge_three`): whenever
   `C <= F_2^{2 m}` has `d(C^perp) >= 4 e + 1`,
   `sum_{j = 0}^e C(m, j) <= 2^{dim C - dim(C cap Delta_m)}`. Combined with
   Krawtchouk moment bounds, the extended BCH `[16, 7, 6]_2` code, and the
   extended Gold family `[2^{2 t + 1}, 4 t + 3, >= 2^{2 t} - 2^t]_2`, this gives
   `kappa_2(16, 6) = 7`, `kappa_2(28, 12) = 7`, `kappa_2(32, 12) = 11`, and the
   sharp maximum `|C cap Delta_{16}| <= 64 < 128 = 2^{kappa_2(16, 6)}` across
   all `[32, 11, >= 12]_2` codes (attained by a trace-hyperplane-ordered
   extended Gold code), so `8 <= kappa_2^{diag}(16, 12) <= 10 < 11` and Problem
   6.30 is false at `(m, d) = (16, 12)`.
2. **Sharp no-loss regimes and sandwich bounds for binary `d`-diagonal-coherent
   codes** (`diagCoherent_d4_exact_dimension`, `diagCoherent_no_loss_le_four`,
   `diagCoherent_no_loss_high_distance`, `diagCoherent_no_loss_of_gap_le_one`,
   `diagCoherent_plotkin_and_covering_bounds`): zero dimension loss holds for
   all `m >= 2` and `1 <= d <= 4` (with
   `kappa_2^{diag}(m, 4) = kappa_2(2 m, 4) = 2 m - r_4`), for all `m >= 1` and
   `m < d <= 2 m`, and whenever `kappa_2(2 m, d) <= kappa_2(m, ceil(d / 2)) + 1`,
   alongside general Plotkin and covering-radius bounds.
3. **Multi-fold binary zero-sum dichotomy and enumeration (Problem 6.31)**
   (`sfold_diagonal_intersection_bound`, `f2_zero_sum_partition`,
   `problem_6_31_sfold_d3_dichotomy`, `sfold_three_and_four_specializations`,
   `problem_6_31_sfold_d3_enumeration`): constructive proof of Tannenbaum's
   zero-sum partition theorem for `F_2^r \ {0}`, exact `d = 3` dimension formula
   `kappa_2^{(s, diag)}(m, 3) = s m - r_*(s, m)` for all `s >= 3` and `m >= 2`
   (zero loss iff `2^{r_0} - 1 - s m` is outside `{1, 2}`, exact one-bit loss
   otherwise; loss at `s = 3` iff `3 m + 2 = 2^{2 t + 1}` with `t >= 1`, never
   at `s = 4`), and exact enumeration
   `N^{(s)}(m) |GL_{r_*}(F_2)| = (s!)^m P(r_*, s, m)`.
4. **Finite-field diagonal-coherent codes at `d = 3` (Problem 6.32)**
   (`qary_d3_diagonal_core_classification`, `problem_6_32_qary_nocost_dichotomy`,
   `problem_6_32_qary_enumeration`, `problem_6_32_qary_max_distance`):
   classification of all `(q - 1)^{m - 1}` diagonal cores and monomial
   core-independence, characteristic-parity no-loss dichotomy (universal zero
   loss for even `q`; for odd `q >= 3`, zero loss iff `2 m <= q^{r_0 - 1} - 1`
   and one-symbol loss otherwise), exact enumeration via `m`-edge matchings in
   `L K_q`, and the exact maximum-distance `d = 4` trichotomy (`q = 2` with
   `m = 2^k`, `k >= 1`; even `q >= 4` with `m = q / 2 + 1`; odd `q >= 3` with
   `m = (q + 1) / 2`).

## Repository layout

- `Arxiv261033676.lean` - self-contained definitions and proofs in namespace
  `Arxiv261033676` (no `sorry`, standard Lean axioms only).
- `Challenge.lean` and `Solution.lean` - statement/solution pair with
  `comparator.json` for kernel-level verification via `comparator`.
- `paper/arxiv_2610_33676.tex` and `paper/arxiv_2610_33676.pdf` - mathematical
  exposition.
- `formalization.yaml` - Palomar metadata (`v0.4`).

## Building

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0 (see `LICENSE`).
