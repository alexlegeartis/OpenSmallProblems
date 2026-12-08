"""Verify the entire finite remainder of the conditional Brown-number proof."""
from math import factorial, isqrt

BOUND = 1024
EXPECTED = [(4, 5), (5, 11), (7, 71)]
MODULI = (1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093)
COUNTS = (519, 252, 135, 79, 41, 16, 11, 5, 5, 5, 3)


def direct():
    out = []
    f = 1
    for n in range(BOUND):
        if n:
            f *= n
        m = isqrt(f + 1)
        if m * m == f + 1:
            out.append((n, m))
    return out


def sieve():
    candidates = set(range(BOUND))
    counts = []
    for p in MODULI:
        squares = {a * a % p for a in range(p)}
        f = 1
        survivors = set()
        for n in range(BOUND):
            if n:
                f = f * n % p
            if n in candidates and (f + 1) % p in squares:
                survivors.add(n)
        candidates = survivors
        counts.append(len(candidates))
    return candidates, tuple(counts)


if __name__ == "__main__":
    if direct() != EXPECTED:
        raise SystemExit("Direct finite check failed.")
    candidates, counts = sieve()
    if candidates != {n for n, _ in EXPECTED} or counts != COUNTS:
        raise SystemExit("Modular sieve failed.")
    if not all(factorial(n) + 1 == m * m for n, m in EXPECTED):
        raise SystemExit("A listed pair does not solve the equation.")
    print("Direct and modular checks agree:", EXPECTED)
    print("Cumulative survivor counts:", counts)
