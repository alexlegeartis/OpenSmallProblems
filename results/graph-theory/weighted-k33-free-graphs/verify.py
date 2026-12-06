#!/usr/bin/env python3
"""Verify the finite inequalities in the K3,3 pressure note using integers."""

from math import factorial


def floor_cuberoot(n: int) -> int:
    low, high = 0, 1
    while high**3 <= n:
        high *= 2
    while high - low > 1:
        middle = (low + high) // 2
        if middle**3 <= n:
            low = middle
        else:
            high = middle
    assert low**3 <= n < (low + 1)**3
    return low


def scaled_exp_sum(a: int, b: int, order: int) -> int:
    """Return b**order * order! times the truncated series for exp(a/b)."""
    return sum(
        a**j * b**(order - j) * (factorial(order) // factorial(j))
        for j in range(order + 1)
    )


def main() -> None:
    base = 10**6
    den = 2 * base * 324
    order = 12
    normalization = den**order * factorial(order)
    powers = [floor_cuberoot(k * k * base**3) for k in range(8)]
    row_bounds = {3: 997, 4: 980, 5: 969, 6: 959, 7: 952}

    def increments(k: int) -> int:
        return powers[k] - powers[k - 1] - 1

    cases = 0
    for degree, bound in row_bounds.items():
        for neighbor in range(1, degree + 1):
            delta_d, delta_s = increments(degree), increments(neighbor)
            a_num = 109 * (delta_d + delta_s)
            b_num = 109 * (
                powers[degree]
                + powers[neighbor]
                + (degree - 1) * delta_s
                + (neighbor - 1) * delta_d
            )
            p_a = scaled_exp_sum(a_num, den, order)
            p_b = scaled_exp_sum(b_num, den, order)
            assert a_num > 0 and b_num > 0
            assert (
                1000 * normalization * (5 * p_b + 2 * p_a)
                < bound * 5 * p_a * p_b
            ), (degree, neighbor)
            cases += 1
    assert cases == 25

    # Tail bound at d=8, and f_2(2/5)>f_1(2/5).
    assert 147 * 10**3 > 64 * 13**3
    assert 2 * scaled_exp_sum(23, 15, 5) > 9 * 15**5 * factorial(5)
    assert 127**3 - 32 * 40**3 == 383
    assert 73**40 * 5**47 > 7**127
    print("Verified 25 small-degree cases, the large-degree base, and the crossing bound.")


if __name__ == "__main__":
    main()
