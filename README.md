# min-width-relu-lean

Lean 4.35 formalization, in [Palomar](https://palomar-registry.org/) format, of
a theorem on the minimum width of deep ReLU networks.

**Status: scaffold only.** `Challenge.lean` and `Solution.lean` still hold the
template's toy statement, and `formalization.yaml` still holds `TEMPLATE`
values, so the CI metadata check is expected to fail until they are replaced.

## Layout

- `Challenge.lean`: the statement to audit, with a deliberate `sorry`.
- `Solution.lean`: the same statement, proved from the library.
- `MinWidthReLU/`: the proof development.
- `comparator.json`: the declarations compared by `lake comparator`.
- `formalization.yaml`: provenance and review metadata.

## Checks

```text
lake exe cache get
python3 scripts/check-lean-sources.py
lake build
(cd docbuild && lake build MinWidthReLU:docs)
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions go through <https://submit.palomar-registry.org/>.
