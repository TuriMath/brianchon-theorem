# Brianchon's theorem

If a hexagon is circumscribed about a conic, its three long diagonals meet in one point.

**Source:** Wikipedia, "Brianchon's theorem".
**Status:** verified, Tier 3.

## What is checked

`Theorems/BrianchonTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Proof via the dual Pascal identity: with covectors l_i = M p_i and N = adj M (the dual conic), the diagonal-concurrency 3x3 determinant equals minus the 6x6 determinant of quadratic monomials of the l_i (polynomial identity, ring), which vanishes since the coefficient vector of N is a nonzero null vector. Distinctness of opposite vertices uses that three distinct points of a nondegenerate conic are never collinear. Statement B is proved and transported to A via the locked equivalence. Hard part: expanding the 6x6 determinant symbolically (simp with a raised maxSteps, then ring; ~27s).

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
