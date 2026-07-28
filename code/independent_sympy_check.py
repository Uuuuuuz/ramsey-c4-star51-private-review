#!/usr/bin/env python3
"""Independent symbolic check of the finite spectral lemma.

This optional checker constructs the real cyclotomic polynomial Psi_d,
forms Q_d(x)=Psi_d(7-x^2), and asks SymPy to factor it over Q.  For every
3 <= d <= 59 it checks that Q_d is an even irreducible polynomial.
"""

from __future__ import annotations

import sympy as sp


def real_cyclotomic_polynomial(d: int, t: sp.Symbol, z: sp.Symbol) -> sp.Poly:
    phi = int(sp.totient(d))
    resultant = sp.resultant(
        sp.cyclotomic_poly(d, z),
        z * z - t * z + 1,
        z,
    )
    factors = sp.factor_list(sp.Poly(resultant, t, domain=sp.ZZ).as_expr())[1]
    candidates = [
        sp.Poly(factor, t, domain=sp.ZZ)
        for factor, _ in factors
        if sp.degree(factor, t) == phi // 2
    ]
    assert len(candidates) == 1, (d, factors)
    return candidates[0]


def main() -> None:
    x, t, z = sp.symbols("x t z")
    for d in range(3, 60):
        psi = real_cyclotomic_polynomial(d, t, z)
        q = sp.Poly(
            (-1) ** psi.degree() * psi.as_expr().subs(t, 7 - x * x),
            x,
            domain=sp.ZZ,
        )
        assert q.LC() == 1
        assert q.as_expr().subs(x, -x) == q.as_expr()
        factorization = sp.factor_list(q.as_expr())[1]
        assert len(factorization) == 1
        factor, exponent = factorization[0]
        assert exponent == 1 and sp.Poly(factor, x) == q
    print("PASS: Q_d is even and irreducible over Q for 3 <= d <= 59.")


if __name__ == "__main__":
    main()
