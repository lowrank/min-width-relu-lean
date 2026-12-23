# min-width-relu-lean

A Lean 4 proof of Theorem 1.1 of Y. Zhong and J. Zhou, *Minimal width for uniform
approximation by ReLU networks via antipodal coincidences*.

Let `W_σ(n,m)` be the smallest width for which fully connected networks
`ℝ^n → ℝ^m` with activation `σ` and arbitrary depth are uniformly dense in
`C(K, ℝ^m)` for every compact `K`. Let `ρ` be the Radon-Hurwitz number and
`R(n) = max{ρ(n), ρ(n+1)}`. For `n ≥ 2` and `m ≥ 1`:

| Lean theorem | Statement |
|---|---|
| `minWidth_lower_bound` | `W_σ(n,m) ≥ n + min{m, R(n)}` for every continuous monotone `σ` |
| `minWidth_relu` | `W_ReLU(n,m) = n + m` if `m ≤ R(n)` |
| `minWidth_leakyRelu` | `W_σ(n,m) = n + m` if `m ≤ R(n)`, for leaky ReLU with slope in `(0,1)` |

The only topological input is the Borsuk-Ulam theorem, which is also proved here.
The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The
other results of the paper are not formalized.

## Getting started

Install [elan](https://github.com/leanprover/elan), then run

```text
lake exe cache get
lake build
```

The project uses Lean 4.35.0 and Mathlib v4.35.0. The build reports three `sorry`
warnings, all from `Challenge.lean`, which only states the theorems.

## Two proofs

- The **main proof** follows Sections 2 and 3 of the paper. The theorems are in
  `Solution.lean`.
- The **side proof** is written out in [`PROOF.md`](PROOF.md) and formalized in
  `MinWidthReLU/Direct.lean`, as `MinWidthReLU.Direct.minWidth_lower_bound`,
  `minWidth_relu` and `minWidth_leakyRelu`.

Both need only Borsuk-Ulam and share most steps. They differ in how the pairs of
points in step 4 below are obtained: the main proof uses a right inverse of the
differential, and the side proof an explicit formula.

## Main proof

Numbers refer to the paper.

1. **Lift** (`Lift.lean`, Lemma 2.1). A network of width `w` is a locally uniform limit of
   projections of continuous injective maps into `ℝ^w`.
2. **Frame** (`HurwitzRadon.lean`, Lemma 3.1). There are `R(n)` linear maps
   `u ↦ (P_α u, b_α·u) ∈ ℝ^(n+1)` with orthonormal values at unit vectors.
3. **Target** (`Corrugation.lean`, `Target.lean`; Lemma 3.2 and Proposition
   3.3). Put `w_i(x) = ((P_αᵀ x)_i)_α`, `C₀(x) = (b_α·x)_α`,
   `G₀ = 0`, and for `i = 1, …, n`

   ```text
   G_i = G_(i-1) + σ_i(x_i) w_i + φ_i(x_i) C_(i-1)
   C_i = C_(i-1) + ψ_i(x_i) w_i
   φ_i = δ sin(Nt),  ψ_i = 2/(δN) cos(Nt),  σ_i = t + sin(2Nt)/(2N)
   ```

   Since `ψ_i φ_i' = σ_i'`, one gets `DG ≈ ∑ x_i dw_i + C ⊗ dΦ` and `C ≈ C₀`
   when `δ` and then `1/N` are small at each step. The function
   `f = G + ½(|x|² - 1) C` satisfies `f(u) = f(-u)` and
   `im Df_u + im Df_(-u) = ℝ^m` on the unit sphere.
4. **Obstruction** (`Obstruction.lean`, Proposition 2.2). This applies to any `f`
   with the two properties in step 3, however it is obtained. The right inverse
   `Q_u = L_uᵀ(L_u L_uᵀ)⁻¹` of `L_u(v,w) = Df_u v - Df_(-u) w` gives the pairs
   `(u,-u) + r Q_u t`. If `g ≈ f` and `(g,h)` is injective into `ℝ^(n+m-1)`, the
   differences at these pairs give an odd map
   `S^(n+m-1) → ℝ^(n+m-1)` without zeros, against Borsuk-Ulam.
5. **Borsuk-Ulam** (`BorsukUlam/`). By approximation, it suffices to find real
   zeros of odd-degree systems `∏_(k<d) (z_j - k) + s h_j(z) = 0` for large `s`.
   For small `s` multiplication by the coordinates gives commuting
   `d^n × d^n` matrices, rational in `s`. The identities persist for all but
   finitely many `s`, and commuting real matrices of odd size have a common
   eigenvector, whose eigenvalues are a zero.
6. **Upper bound** (`UpperRelu.lean`, `UpperLeaky.lean`). Width `n + m` carries
   the input and `m` running outputs, which are clamped between affine functions
   at the points of a finite net ordered by norm.

## Layout

- `Challenge.lean`: the statements and definitions, without proofs.
- `Solution.lean`: the same statements, proved.
- `MinWidthReLU/`: the proof development.
- `PROOF.md`: the side proof in mathematical language.
- `comparator.json`, `scripts/`: configuration and scripts for the checks below.
- `formalization.yaml`: provenance metadata.

## Checks

`lake build` checks all proofs. Two further checks run in CI:

- `python3 scripts/check-lean-sources.py` checks the module headers and file sizes.
- `./scripts/verify-comparator.sh` checks that `Solution.lean` proves exactly the
  statements in `Challenge.lean`, using Lean's kernel and two independent ones. It
  needs `bubblewrap`.

## License

Apache-2.0, see [`LICENSE`](LICENSE).
