# Brianchon's theorem

**Statement.** If a hexagon is circumscribed about a non-degenerate conic in the real projective plane, its three principal diagonals (joining opposite vertices) pass through one point. The point may lie at infinity; degenerate conics and other fields are not covered.

**Source.** Wikipedia, "Brianchon's theorem"; Coxeter, *Projective Geometry*, Thm 9.15; C. J. Brianchon (1806).

**Status.** verified, Tier 3.

This is a machine-checked proof in Lean 4 and Mathlib, from [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

## What is here

| File | What it is |
|---|---|
| [`Theorems/BrianchonTheorem/A.lean`](Theorems/BrianchonTheorem/A.lean) | The statement, formalized independently by one agent |
| [`Theorems/BrianchonTheorem/B.lean`](Theorems/BrianchonTheorem/B.lean) | The statement, formalized independently by a second agent, blind to the first |
| [`Theorems/BrianchonTheorem/Equiv.lean`](Theorems/BrianchonTheorem/Equiv.lean) | Proof that A and B say the same thing |
| [`Theorems/BrianchonTheorem/Proof.lean`](Theorems/BrianchonTheorem/Proof.lean) | The proof of the theorem |
| [`data/tasks/BrianchonTheorem.json`](data/tasks/BrianchonTheorem.json) | Metadata: attempts, Mathlib lemmas used, notes |
| [`locked.txt`](locked.txt) | Hashes of A, B and Equiv. They may never change once locked |

## How it was proved

Proof via the dual Pascal identity: with covectors l_i = M p_i and N = adj M (the dual conic), the diagonal-concurrency 3x3 determinant equals minus the 6x6 determinant of quadratic monomials of the l_i (polynomial identity, ring), which vanishes since the coefficient vector of N is a nonzero null vector. Distinctness of opposite vertices uses that three distinct points of a nondegenerate conic are never collinear. Statement B is proved and transported to A via the locked equivalence. Hard part: expanding the 6x6 determinant symbolically (simp with a raised maxSteps, then ring; ~27s).

Mathlib lemmas used: `Matrix.adjugate_mul`, `Matrix.mul_adjugate`, `Matrix.adjugate_transpose`, `Matrix.exists_mulVec_eq_zero_iff`, `Matrix.det_succ_row_zero`, `Matrix.smul_mulVec`, `dotProduct_self_eq_zero`.

## Checking it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

The gate rejects any `sorry`, any axiom beyond Lean's three standard ones, any proof that does not prove exactly statement A, and any change to a locked file. CI runs it on every push. Toolchain and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`.
