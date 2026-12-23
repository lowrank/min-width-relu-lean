# min-width-relu-lean

Lean 4.35 formalization, in [Palomar](https://palomar-registry.org/) format, of
Theorem 1.1 of Y. Zhong and J. Zhou, *Minimal width for uniform approximation by
ReLU networks via antipodal coincidences*.

For `n ≥ 2`, `m ≥ 1` and `R(n) = max{ρ(n), ρ(n+1)}`, with `ρ` the Radon-Hurwitz
number:

- `minWidth_lower_bound`: `W_σ(n,m) ≥ n + min{m, R(n)}` for every continuous
  monotone activation `σ`;
- `minWidth_relu`, `minWidth_leakyRelu`: `W_σ(n,m) = n + m` for `m ≤ R(n)`.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Proof

Numbers refer to the revised manuscript. [`PROOF.md`](PROOF.md) is a self-contained
note with a second proof from Borsuk-Ulam alone, formalized in
`MinWidthReLU/Direct.lean`. The two proofs differ only in how the pairs in step 4
are obtained.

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

- `Challenge.lean`: the statements to audit, with deliberate `sorry`s.
- `Solution.lean`: the same statements, proved.
- `MinWidthReLU/`: the proof development. `Direct.lean` is the side proof; nothing
  in `Solution.lean` depends on it.
- `PROOF.md`: the side proof in mathematical language.
- `comparator.json`: the declarations compared by `lake comparator`.
- `formalization.yaml`: provenance and review metadata.

## Checks

```text
lake exe cache get
python3 scripts/check-lean-sources.py
lake build
./scripts/verify-comparator.sh
```

Submissions go through <https://submit.palomar-registry.org/>.
