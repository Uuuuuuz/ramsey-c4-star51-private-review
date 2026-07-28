#!/usr/bin/env python3
"""Exact certificate checker for R(C4, K_{1,51}) = 59.

The proof reduces the only finite arithmetic step to showing that the
integers N_d = Psi_d(7), 3 <= d <= 59, are nonsquares, where Psi_d is the
minimal polynomial of 2*cos(2*pi/d).  The identity

    F_{2m} = 3^[2|m] * product_{d|m, d>=3} N_d

computes all N_d recursively using integer arithmetic only.

This script checks:
  1. exact divisibility in the recurrence;
  2. the displayed modular/valuation certificates;
  3. nonsquareness independently using math.isqrt; and
  4. the product identity for every m <= 59.

No third-party package is required.
"""

from __future__ import annotations

from math import isqrt


def fibonacci(n: int) -> int:
    """Return F_n with F_0=0 and F_1=1."""
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def proper_divisors_at_least_three(n: int) -> list[int]:
    return [d for d in range(3, n) if n % d == 0]


def divisors_at_least_three(n: int) -> list[int]:
    return [d for d in range(3, n + 1) if n % d == 0]


def valuation(n: int, p: int) -> int:
    value = 0
    while n % p == 0:
        n //= p
        value += 1
    return value


# Each tuple is one of:
#   ("mod", modulus, nonsquare residue)
#   ("valuation", prime, odd valuation)
# These compact data are the finite certificate printed in the paper.
CERTIFICATES: dict[int, tuple[str, int, int]] = {
    3: ("valuation", 2, 3),
    4: ("mod", 8, 7),
    5: ("mod", 8, 7),
    6: ("valuation", 2, 1),
    7: ("mod", 3, 2),
    8: ("mod", 8, 7),
    9: ("mod", 8, 3),
    10: ("mod", 3, 2),
    11: ("mod", 8, 7),
    12: ("valuation", 2, 1),
    13: ("mod", 5, 3),
    14: ("mod", 3, 2),
    15: ("mod", 8, 3),
    16: ("mod", 8, 7),
    17: ("mod", 8, 7),
    18: ("valuation", 3, 1),
    19: ("mod", 3, 2),
    20: ("mod", 7, 5),
    21: ("mod", 8, 7),
    22: ("mod", 7, 6),
    23: ("mod", 8, 7),
    24: ("valuation", 2, 1),
    25: ("mod", 8, 7),
    26: ("mod", 7, 6),
    27: ("mod", 8, 3),
    28: ("valuation", 7, 1),
    29: ("mod", 8, 7),
    30: ("mod", 11, 2),
    31: ("mod", 3, 2),
    32: ("mod", 8, 7),
    33: ("mod", 8, 5),
    34: ("mod", 3, 2),
    35: ("mod", 11, 6),
    36: ("mod", 11, 6),
    37: ("mod", 5, 2),
    38: ("mod", 3, 2),
    39: ("mod", 8, 5),
    40: ("mod", 11, 8),
    41: ("mod", 8, 7),
    42: ("mod", 13, 11),
    43: ("mod", 3, 2),
    44: ("mod", 7, 3),
    45: ("mod", 17, 12),
    46: ("mod", 11, 6),
    47: ("mod", 8, 7),
    48: ("valuation", 2, 1),
    49: ("mod", 3, 2),
    50: ("mod", 3, 2),
    51: ("mod", 8, 7),
    52: ("mod", 7, 6),
    53: ("mod", 8, 7),
    54: ("valuation", 3, 1),
    55: ("valuation", 11, 1),
    56: ("mod", 11, 6),
    57: ("mod", 8, 3),
    58: ("mod", 3, 2),
    59: ("mod", 8, 7),
}


def compute_norms(limit: int = 59) -> dict[int, int]:
    norms: dict[int, int] = {}
    for d in range(3, limit + 1):
        target = fibonacci(2 * d)
        if d % 2 == 0:
            assert target % 3 == 0
            target //= 3
        denominator = 1
        for e in proper_divisors_at_least_three(d):
            denominator *= norms[e]
        quotient, remainder = divmod(target, denominator)
        assert remainder == 0, (d, target, denominator)
        norms[d] = quotient
    return norms


def check_modular_certificate(n: int, certificate: tuple[str, int, int]) -> None:
    kind, modulus_or_prime, expected = certificate
    if kind == "mod":
        actual = n % modulus_or_prime
        assert actual == expected, (n, certificate, actual)
        square_residues = {
            (x * x) % modulus_or_prime for x in range(modulus_or_prime)
        }
        assert expected not in square_residues, certificate
    elif kind == "valuation":
        actual = valuation(n, modulus_or_prime)
        assert actual == expected, (n, certificate, actual)
        assert expected % 2 == 1, certificate
    else:
        raise ValueError(f"unknown certificate kind: {kind}")


def main() -> None:
    norms = compute_norms()
    assert set(norms) == set(CERTIFICATES)

    for d, norm in norms.items():
        check_modular_certificate(norm, CERTIFICATES[d])
        root = isqrt(norm)
        assert root * root != norm, (d, norm)

    for m in range(3, 60):
        product = 3 if m % 2 == 0 else 1
        for d in divisors_at_least_three(m):
            product *= norms[d]
        assert product == fibonacci(2 * m), (m, product, fibonacci(2 * m))

    print("PASS: exact recurrence and all 57 nonsquare certificates verified.")
    print("PASS: F_(2m) product identity verified for 3 <= m <= 59.")
    print("Certificate rows: 57; largest N_d:", max(norms.values()))


if __name__ == "__main__":
    main()
