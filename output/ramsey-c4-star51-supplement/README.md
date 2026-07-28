# The Ramsey number R(C4, K1,51)

This project contains a proof manuscript and two independent certificate
checkers for the exact value

```text
R(C4, K_{1,51}) = 59.
```

The main proof is spectral. If a 59-vertex, minimum-degree-8, C4-free graph
existed, it would be 8-regular. The graph joining pairs with no common
neighbor would be a disjoint union of cycles, with adjacency matrix `B`
satisfying

```text
A^2 + B = J + 7I.
```

The resulting characteristic-polynomial factorization contradicts
`trace(A)=0`.

## Verification

The main arithmetic certificate uses only the Python standard library:

```powershell
python code/verify_norms.py
```

An independent symbolic check uses SymPy:

```powershell
python code/independent_sympy_check.py
```

The LaTeX source and bibliography are in `paper/`. The final rendered PDF is
written to `output/pdf/`.
