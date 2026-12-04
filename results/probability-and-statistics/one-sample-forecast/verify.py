"""Independent enumeration of data probabilities for the two experiments."""
from fractions import Fraction as Q
from itertools import product
from math import isclose, log


def atoms(params, sample):
    weights = [Q(1, 4)] * 4
    for bit in sample:
        weights = [w * (p if bit else 1 - p) for w, p in zip(weights, params)]
    mass = sum(weights)
    return mass, sum(weights[:2]) / mass


def check():
    a = (Q(0), Q(1), Q(1, 2), Q(1, 2))
    b = (Q(1, 2),) * 4
    for x in product((0, 1), repeat=1):
        assert atoms(a, x) == atoms(b, x) == (Q(1, 2), Q(1, 2))
    for x in product((0, 1), repeat=2):
        assert atoms(a, x) == ((Q(3, 8), Q(2, 3)) if x[0] == x[1] else (Q(1, 8), Q(0)))
        assert atoms(b, x) == (Q(1, 4), Q(1, 2))

    def entropy(p):
        return -sum(float(q) * log(float(q)) for q in (p, 1-p) if q)

    def gain(experiment):
        return log(2) - sum(m * entropy(y) for m, y in
                            (atoms(experiment, bits) for bits in product((0, 1), repeat=2)))

    assert isclose(gain(a), 0.75 * log(4 / 3))
    assert isclose(gain(b), 0.0, abs_tol=1e-15)
    print(f"Exact atom checks passed; gains: {gain(a):.12f} and {gain(b):.12f} nats.")


if __name__ == "__main__":
    check()
