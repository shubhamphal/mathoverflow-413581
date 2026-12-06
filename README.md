# mathoverflow-413581

Lean 4 formalization resolving MathOverflow question 413581, *Coxeter's braid group quotients*,
posed by Hauke Reddmann (<https://mathoverflow.net/questions/413581>), on the finite-dimensionality,
universal freeness, Wedderburn-Artin structure, and parameter degenerations of regular-isotopy
braid-tangle algebras governed by a cubic crossing-resolution skein relation
`(sigma_i - a)(sigma_i - b)(sigma_i - c) = mu * tau_i`.

Authors: Shubham Milind Phal and Gemini (Google DeepMind).

## Main Results

For any commutative ring `R`, invertible parameters `a, b, c, w : R^x`, and scalars
`mu, delta : R`, let `T_n(R) = QuarticTangleAlgebra R n a b c w mu delta` denote the `n`-strand
quartic regular-isotopy braid-tangle algebra and `H_{n,3}(R) = CubicHeckeAlgebra R n a b c` its
cubic Hecke quotient (`Mathoverflow413581.lean`, with `p = a * b * c`, `s_1 = a + b + c`,
`s_2 = a * b + b * c + c * a`, and `P_0(X) = (X - a)(X - b)(X - c)`):

- `bakshi_cubicSkein_equivalence`, `spinThreeHalf_selfConsistent`, `cupRight3_braid_defect`,
  `reidemeister_selfConsistency_of_linearIndependent`, `reidemeister_selfConsistency_iff`, and
  `cupRight3_five_strata`: exact equivalence of `IsSelfConsistent` (`w = p^3`,
  `mu = p^4 * (p * s_2 - s_1)`, `mu * delta = P_0(w)`) with the unoriented cubic skein laws and
  spin-`3/2` specialization, characterization via linear independence of the four right-cup words
  in `tau_0 T_3(R)` over every nontrivial commutative ring, and rational realization of all five
  dimension strata `dim_Q(tau_0 T_3(Q)) in {4, 3, 2, 1, 0}`.
- `cubicHecke_span_le_four`, `quarticTangle_span_le_four`, `quarticTangle4_module_finite`,
  `univLift_gen_injective`, `quarticTangle4_free_basis`, `quarticTangle_free_bases_le_four`,
  `cubicHecke_free_bases_le_four`, `quarticTangle4_finrank_bounds_and_iff`, and
  `quarticTangle4_filtration_and_closure`: unconditional module-finiteness of `T_4(R)` for all
  parameters over every commutative ring and every field (with `24 <= finrank_K T_3(K) <= 40` and
  `648 <= finrank_K T_4(K) <= 1096`, top dimension attained precisely on `IsSelfConsistent`), exact
  free `R`-bases of ranks `1, 4, 40, 1096` for `T_1, ..., T_4` on the self-consistent locus and
  `1, 3, 24, 648` for `H_{1,3}, ..., H_{4,3}`, and free two-sided cup filtration `0 subset I_0
  subset I_1 subset T_4(R)` of ranks `16` and `448 = 16 + 3 * 12^2` with unique two-cup closure
  functional `cl_4 : T_4(R) -> R`.
- `wedderburn_of_mod61`, `quarticTangle4_wedderburn28_F61`, `quarticTangle4_wedderburn28_generic`,
  and `quarticTangle4_wedderburn28_Q_omega`: split `28`-block Wedderburn-Artin matrix-product
  algebra isomorphisms (`648 + 3 * 12^2 + 4^2 = 1096`) and semisimplicity of `T_4` over `ZMod 61`,
  `Q(omega)`, and the generic function field `Q(omega)(a, b, c)` (together with `24`-block
  splitting of `H_{4,3}`).
- `e7_hypersurface_radical_and_nonsemisimple`, `e7_hypersurface_exact_gram_ranks`, and
  `e7_subexceptional_classical_limit`: non-semisimplicity and radical rank drops of `T_4(K)`
  (retaining dimension `1096`) along the Freudenthal-Deligne `E_7` hypersurface `a * b^3 = -1`,
  exact cup-cell Gram ranks `(10, 12, 9, 4)` (`10^2 + 12^2 + 9^2 + 4^2 = 341`, defect `107`) over
  `ZMod 37`, `Q`, and `Q(b, c)`, and classical loop limit `7 - 3 * m` along `(u^3, -u^(-1), u^(-m))`
  (with `-4` along spin-`3/2`).
- `coxeter_braid_infinite_above_threshold`, `degreeKTangle_infinite_above_shifted_threshold`, and
  `quarticTangle_infinite_ge_six`: infinite-order elements in `B_n / <sigma_i^d = 1>` for all
  `1/n + 1/d <= 1/2`, infinite-dimensional complex specializations with `tau_i != 0` of degree-`k`
  tangle algebras (`k >= 4`) for all `1/n + 1/(k - 1) <= 1/2`, and module non-finiteness for all
  `n >= 6` both on a self-consistent complex `E_7` specialization with `tau_i != 0` and over the
  universal self-consistent ring `UnivRing` (while `T_5` and generic `n >= 6` remain open).

## Repository Layout

- `Mathoverflow413581.lean`: complete self-contained formalization and exported theorems.
- `Challenge.lean` and `Solution.lean`: standalone statement specification and solution entry point
  verified by `comparator` via `comparator.json`.
- `paper/mathoverflow_413581.tex` and `paper/mathoverflow_413581.pdf`: 25-page mathematical
  exposition.
- `formalization.yaml`: metadata formatted for the Palomar registry
  (<https://submit.palomar-registry.org/>).

## Building and Verification

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`.

## License

Apache License 2.0 (see `LICENSE`).
