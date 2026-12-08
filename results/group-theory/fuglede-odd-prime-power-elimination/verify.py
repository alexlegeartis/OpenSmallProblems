#!/usr/bin/env python3
"""Worked examples of digit truncation, using exact cyclotomic arithmetic.

The examples are spectral pairs on (Z/q x Z/r) x Z/p^a: the two lifted
p^a coordinates depend on different base coordinates. They test both
valuation cases and the entire digit sequence. The proof in the note
handles arbitrary spectral pairs.
"""

from functools import cache
from itertools import product
from math import lcm


def trim(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def exact_monic_quotient(f, g):
    f = list(f)
    quotient = [0] * (len(f) - len(g) + 1)
    while len(f) >= len(g):
        offset = len(f) - len(g)
        coeff = f[-1]
        quotient[offset] = coeff
        for j, c in enumerate(g):
            f[j + offset] -= coeff * c
        trim(f)
    assert not f
    return tuple(quotient)


@cache
def cyclotomic(n):
    f = (-1,) + (0,) * (n - 1) + (1,)
    for d in range(1, n):
        if n % d == 0:
            f = exact_monic_quotient(f, cyclotomic(d))
    return f


@cache
def root_powers(n):
    phi = cyclotomic(n)
    degree = len(phi) - 1
    powers = [(1,) + (0,) * (degree - 1)]
    for _ in range(1, n + 1):
        top = powers[-1][-1]
        nxt = [0] + list(powers[-1][:-1])
        powers.append(tuple(x - top * c for x, c in zip(nxt, phi)))
    assert powers.pop() == powers[0]
    return tuple(powers)


def exact_sum(n, exponents):
    powers = root_powers(n)
    terms = [powers[u % n] for u in exponents]
    return tuple(map(sum, zip(*terms))) if terms else (0,) * len(powers[0])


def check(q, r, p, a, spatial, spectral):
    order = lcm(q, r, p**a)
    m = q * r
    zero = (0,) * len(root_powers(order)[0])
    m_one = (m,) + zero[1:]
    rows = [(x, y, spatial[x]) for x, y in product(range(q), range(r))]
    cols = [(u, v, spectral[v]) for u, v in product(range(q), range(r))]
    strict_count = boundary_count = 0

    def delta(row, col, b):
        x, y, i = row
        u, v, j = col
        return (order // q) * x * u + (order // r) * y * v + (
            order // p**a
        ) * i * (j % p**b)

    for b in range(a, -1, -1):
        # Verify unnormalized F_b F_b^* = m I exactly.
        for row in rows:
            for other in rows:
                got = exact_sum(
                    order,
                    (delta(row, col, b) - delta(other, col, b) for col in cols),
                )
                assert got == (m_one if row == other else zero)

        if b == 0:
            continue

        h = p ** (b - 1)
        split = p ** (a - b + 1)
        columns = [
            [col for col in cols if (col[2] % p**b) // h == d]
            for d in range(p)
        ]
        # At the same transition, verify exact column orthogonality of W_d.
        for block in columns:
            for col in block:
                for other in block:
                    got = exact_sum(
                        order,
                        (delta(row, col, b - 1) - delta(row, other, b - 1)
                         for row in rows),
                    )
                    assert got == (m_one if col == other else zero)

        # Independently check the two valuation cases of the coefficient
        # argument, then the consequent common off-diagonal Gram entries.
        for row in rows:
            for other in rows:
                diff = row[2] - other[2]
                if diff % split == 0:  # Same row block.
                    continue
                common = [
                    exact_sum(
                        order,
                        (delta(row, col, b - 1) - delta(other, col, b - 1)
                         for col in block),
                    )
                    for block in columns
                ]
                assert all(val == common[0] for val in common)
                coeff = [
                    exact_sum(
                        order,
                        (delta(row, col, 0) - delta(other, col, 0)
                         for col in cols if col[2] % p**b == j),
                    )
                    for j in range(p**b)
                ]
                if diff % (split // p):
                    assert all(val == zero for val in coeff)
                    strict_count += 1
                else:
                    assert all(coeff[s + d*h] == coeff[s]
                               for s in range(h) for d in range(p))
                    boundary_count += 1
    assert strict_count > 0 and boundary_count > 0
    print(f"PASS: m={m}, p={p}, a={a}; "
          f"{strict_count} strict, {boundary_count} boundary comparisons")


if __name__ == "__main__":
    check(5, 2, 3, 3, (0, 1, 3, 4, 9), (26, 1))
    check(3, 2, 5, 2, (0, 1, 5), (24, 3))
    check(3, 5, 7, 2, (0, 1, 7), (48, 22, 0, 9, 35))

