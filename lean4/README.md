# R(C₄, K₁,₅₁) = 59 — Lean 4 formalization checkpoint

This package formalizes parts of the six-page spectral proof. **The full
59-vertex upper bound and the Ramsey equality are not yet Lean theorems here.**
The proof modules contain no `sorry`, `admit`, custom axioms, or native evaluation
certificates. Their assumptions are in the theorem statements.

## Replay

Use Lean 4.33.0 (the pinned `lean-toolchain`), Mathlib v4.33.0 (the pinned
manifest), and run `lake build` from this directory. On a clean machine,
`lake exe cache get` can fetch the compiled Mathlib dependencies first. The
finite lower witness uses kernel `decide` and can take tens of seconds on the
first build. The build reports the axiom dependencies of the main lemmas.

| Module | What is proved |
| --- | --- |
| `LowerWitness` | Explicit simple graph on 58 vertices, minimum degree at least 7, no four-cycle (induced or not), and maximum complement degree at most 50. |
| `NormCertificates` | Table satisfies the Fibonacci product identities of Eq. (6), and every one of the 57 tabulated integers is strictly between consecutive squares. |
| `UpperCounting` | From unique common neighbors and minimum degree 8, prove 8-regularity, Eq. (3) `A² + B = J + 7I`, and row sum 2 for B. |
| `NormObstruction`, `CertificateBridge` | Over ℚ, a monic irreducible polynomial with nonsquare signed constant coefficient stays irreducible upon substituting X². Instantiate the nonsquareness hypothesis with the corresponding verified integer whenever its equality with that coefficient is supplied. |
| `CharpolySquare` | Determinant identity connecting the characteristic polynomials of A, −A and A². |
| `TraceObstruction`, `Assembly` | The shape of Eq. (8) contradicts trace zero, because 8 cannot be a multiple of 3. The spectral factorization is an explicit hypothesis of the assembly theorem. |

## Remaining obligations

1. Identify the relevant real cyclotomic polynomials and show that the
   signed constant coefficients for the shifted polynomials are the actual
   tabulated norms. The current numerical lemma checks the table's product
   identities; it does not assert that identification.
2. Decompose the auxiliary graph into cycles, derive Eq. (7) using the cycle
   spectrum and the all-ones direction, and formalize the rational polynomial
   factor matching that gives Eq. (8). This discharges the hypothesis of
   `no_59_graph_of_factorization`.
3. Connect the finite lower witness and the completed nonexistence theorem to
   the standard Ramsey-number definition (cycle and star embedded as subgraphs).

The explicit lower witness is encoded from the public
[c4-star-ramsey companion data](https://github.com/zach7036/c4-star-ramsey/blob/main/lower_bound_58.json);
it is rechecked by Lean rather than assumed. The upper-bound route remains
the spectral proof, not a SAT certificate route.

## Revised manuscript

See [PDF](paper/ramsey-c4-star51-paper-revised.pdf) and [LaTeX source](paper/main.tex).
This is based on the repository manuscript with its prior-work discussion retained.
The conclusion now refers to the coefficient of X⁵⁸ (the trace coefficient), not
the linear coefficient. The argument and theorem are unchanged.
