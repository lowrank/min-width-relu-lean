# Contributing

- Run `lake build` and `python3 scripts/check-lean-sources.py` before committing.
- Every `.lean` file uses Lean's module system (`module` header, `public import`)
  and has at most 10,000 lines.
- New files in `MinWidthReLU/` are imported in `MinWidthReLU.lean`.
- The definitions in `Challenge.lean` and `MinWidthReLU/Defs.lean` must agree, and
  so must the statements in `Challenge.lean` and `Solution.lean`. CI checks this
  with `scripts/verify-comparator.sh`.
- `sorry` appears only in `Challenge.lean`.
