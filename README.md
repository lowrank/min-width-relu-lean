# min-width-relu-lean

A Lean 4 proof of Theorem 1.1 of Y. Zhong and J. Zhou, *Minimal width for uniform
approximation by ReLU networks via antipodal coincidences*, with a Palomar challenge for the
threshold results in *The first output dimension that saves a ReLU neuron*.

Let `W_σ(n,m)` be the smallest width for which fully connected networks
`ℝ^n → ℝ^m` with activation `σ` and arbitrary depth are uniformly dense in
`C(K, ℝ^m)` for every compact `K`. Let `ρ` be the Radon-Hurwitz number and
`R(n) = max{ρ(n), ρ(n+1)}`. For `n ≥ 2` and `m ≥ 1`:

| Lean theorem | Statement |
|---|---|
| `minWidth_lower_bound` | `W_σ(n,m) ≥ n + min{m, R(n)}` for every continuous monotone `σ` |
| `minWidth_relu` | `W_ReLU(n,m) = n + m` if `m ≤ R(n)` |
| `minWidth_leakyRelu` | `W_σ(n,m) = n + m` if `m ≤ R(n)`, for leaky ReLU with slope in `(0,1)` |

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The additional threshold statements and their hypotheses are listed below.

## Getting started

Install [elan](https://github.com/leanprover/elan), then run

```text
lake exe cache get
lake build
```

The project uses Lean 4.35.0 and Mathlib v4.35.0. The build reports eighteen `sorry`
warnings, all from `Challenge.lean`, which only states the theorems.

## The first width saving

Let `m(d)` be the first positive output dimension `r` for which `W_ReLU(d,r) < d+r`.
The conjecture asks whether the lower limit of `m(d)/log₂(d)` is finite and at
least two. It proposes `d = 2^k+1` as a sequence on which one can save a neuron
by `Ck+O(1)` outputs. The standalone note states the conjecture, proves the
current bounds and gives an equivalent embedding problem for the finite upper
side. [Research note (PDF)](notes/width-thresholds.pdf) · [LaTeX source](notes/width-thresholds.tex)

For every integer `s ≥ 1`, the note proves full width through `2s+2` outputs when
`d ≥ 64·3^s`. Thus `m(d) ≥ 2⌊log₃(d/64)⌋+3` for `d ≥ 192`, with lower
asymptotic coefficient `2/log₂(3)`. Hwang's bound gives `m(d) ≤ d+3` for every
`d ≥ 2`. The note improves this to `m(2^k+1) ≤ 2^k+3` for `k ≥ 2`. Below powers
of two, at `d = 2^k − ⌊ak⌋` for fixed `0 < a < 1`, it gives
`m(d) ≤ d − min(a/2,1−a) k + 6` for all sufficiently large `k`.
Whether `m(2^k+1) = O(k)` remains open.

For inputs congruent to 1 or 2 modulo 4 the antipodal cutoff is exactly two.
At input dimension 257 the two lower bounds on the first saving are 3 and 5,
respectively. In either residue class the second bound grows with the input
dimension. The combined bound takes the larger of the two.

| Lean result | What the proof checks |
|---|---|
| [`dyadic_le_firstSaving`](MinWidthReLU/Threshold.lean) | The unconditional bounds `m(2^k−1), m(2^k) ≥ 2k+1` for `k ≥ 2`, from the repository's Hurwitz–Radon theorem. |
| [`minWidth_general_position` and `firstSaving_le_add_three`](MinWidthReLU/GeneralPositionUpper.lean) | Unconditional proof of Hwang's bound `W(d,r) ≤ max(2d+1,r)+1` and hence `m(d) ≤ d+3`. A small linear perturbation embeds all intermediate states and one extra neuron updates one coordinate. |
| [`minWidth_add_output`](MinWidthReLU/OutputExtension.lean) | A ReLU network for one more output with one extra hidden neuron, uniformly on arbitrary compact input sets. |
| [`ambientProjectionDensity_of_universal`](MinWidthReLU/SmoothNetworkLift.lean) | End-to-end passage from width-limited ReLU approximation to projections of smooth bijections of the ambient Euclidean space with nonsingular derivative. |
| [`firstSaving_le_iff_saved`, `radon_cutoff_one_two` and `combined_threshold_lower`](MinWidthReLU/ThresholdComparison.lean) | Savings persist at all larger output counts. The residue calculation is unconditional. Given the periodic inputs, the maximum of the antipodal and logarithmic lower bounds holds in every dimension at least 192. |
| [`logarithmic_le_firstSaving` and `logarithmic_slope`](MinWidthReLU/LogLower.lean) | From the explicit hypothesis `PeriodicObstructions`, the finite bound and every asymptotic coefficient below `2/log₂(3)`. [`firstSaving_log_liminf`](MinWidthReLU/ThresholdLiminf.lean) states the liminf itself, allowing the value infinity. Lean verifies the exact 3-adic indices, the order and suspension calculations from the tower data, and propagation to all smaller outputs. The [topological inputs](MinWidthReLU/PeriodicData.lean) give sphere-homotopy data and the framed and labeled implications for projections of smooth ambient coordinate changes. |
| [`universal_of_projected`](MinWidthReLU/ProjectedWidth.lean) | Given projected embeddings and network approximations to the embeddings themselves, one further output costs one neuron. |
| [`networkApproxOn_embedding`](MinWidthReLU/EmbeddedApproximation.lean) | Every C¹ embedding of a closed ball into ℝᵠ is uniformly approximable on that ball by width q+1 networks. The proof uses scaled copies of the embedding and changes one coordinate at a time. |
| [`above_power_firstSaving`, `block_firstSaving` and `near_power_real_firstSaving`](MinWidthReLU/ThresholdBounds.lean) | The `2^k+1` bound, the full retraction block, and the real-parameter estimate with additive constant six. The hypotheses specify only smooth projected lifts of continuous targets. Lean constructs all the networks. The double-point and lifting constructions are in the written note. |
| [`near_power_firstSaving` and `exact_width_of_fiberPairing`](MinWidthReLU/WidthBounds.lean) | The bounds on the interval below a power of two and the exact-width criterion, with the required geometric data as hypotheses. The note constructs the data for `W(11,19)=23` and `W(23,39)=47`. |
| [`integral_lift_iff_kills_torsion`](MinWidthReLU/Orientation.lean) | The integral lift criterion for a character of any finitely generated abelian group, including the obstruction on an order-four summand. |
| [`wu_ratio_cluster_iff` and `half_ratio_of_bounds`](MinWidthReLU/WidthRatios.lean) | The explicit Wu exponent has normalized cluster set `[1/2,1]`. For the actual width threshold, matching bounds along a subsequence would give the limit `1/2` there. |

## Two proofs

The repository contains two complete proofs of the three statements of Theorem 1.1.

| | Explicit construction | Through Phillips' theorem |
|---|---|---|
| Theorems | `Solution.lean` | `MinWidthReLU/PhillipsRoute.lean` |
| Note | [`PROOF.md`](PROOF.md) | [`PHILLIPS.md`](PHILLIPS.md) |
| Target function `f` | explicit formula | from a submersion `P` on a bundle over `ℝP^(n-1)` |
| Relation to the paper | shorter alternative | follows the paper |

They share the approximation by injective maps, the Radon-Hurwitz matrices, the
Borsuk-Ulam obstruction and the upper bound. The Borsuk-Ulam theorem and the case of
Phillips' theorem that is needed, near the zero section of the bundle, are proved
here and not assumed.

### Explicit construction

1. **Lift** (`Lift.lean`). A network of width `w` is a locally uniform limit of
   projections of continuous injective maps into `ℝ^w`.
2. **Frame** (`HurwitzRadon.lean`). There are `R(n)` linear maps
   `u ↦ (P_α u, b_α·u) ∈ ℝ^(n+1)` with orthonormal values at unit vectors.
3. **Target** (`Corrugation.lean`, `Target.lean`). Put `w_i(x) = ((P_αᵀ x)_i)_α`, `C₀(x) = (b_α·x)_α`,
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
4. **Obstruction** (`Obstruction.lean`). This applies to any `f`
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

[`PROOF.md`](PROOF.md) is a self-contained write-up. It follows a variant of this
proof, formalized in `MinWidthReLU/Direct.lean`, in which the pairs of points in
step 4 come from an explicit formula instead of the right inverse `Q_u`.
`Solution.lean` does not depend on this variant.

### Through Phillips' theorem

Steps 1, 2, 4, 5 and 6 are the same. In step 3, the Radon-Hurwitz matrices give
sections of `(n+1)γ` over `ℝP^(n-1)`, hence a bundle epimorphism `TE → ℝ^m`, where
`E` is the total space of `1 ⊕ γ`. Phillips' theorem turns it into a submersion `P`
near the zero section, and `f(u + su) = P([u], s, s ℓ_u)`.

## Layout

- `Challenge.lean`: the independent statements. The challenge imports the fixed geometric definitions from [ProjectionGeometry](MinWidthReLU/ProjectionGeometry.lean) and the homotopy hypotheses from [PeriodicData](MinWidthReLU/PeriodicData.lean).
- `Solution.lean`: the same statements, proved.
- `MinWidthReLU/`: the proof development.
- `PROOF.md`, `PHILLIPS.md`: the two proofs in mathematical language.
- `comparator.json`, `scripts/`: configuration and scripts for the checks below.
- `formalization.yaml`: provenance metadata.

## Checks

`lake build` checks all proofs. Two further checks run in CI:

- `python3 scripts/check-lean-sources.py` checks the module headers and file sizes.
- `./scripts/verify-comparator.sh` checks that `Solution.lean` proves exactly the
  eighteen statements in `Challenge.lean`. The challenge fixes all definitions and
  permits only the three axioms listed above. The
  [Palomar configuration](comparator.json) lists each declaration. The script uses
  the toolchain's comparator with NanoDa and con-ron and requires `bubblewrap`.

## License

Apache-2.0, see [`LICENSE`](LICENSE).
