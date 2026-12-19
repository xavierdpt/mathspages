# Lean proofs for mathspages

Lean 4 proofs, using Mathlib, of the theorems stated on some pages of the site.

| Folder | Page |
|---|---|
| `MathsPages/Homelessness/` | [Is homelessness mathematically necessary?](../docs/economics/homelessness.md) |

## Building

Install Lean with [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake exe cache get   # download the compiled Mathlib (a few GB) instead of building it
lake build
```

A successful build means every proof has been checked. None uses `sorry`.
