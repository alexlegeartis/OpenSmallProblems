#!/usr/bin/env python3
"""Replay a finite certificate for exponential growth of binary Ulam words."""
from functools import lru_cache

S = "110110010110100110010"
A = "110100110010"
B = "11010010110100110010110100110010"
P = ["1101001","110100101101001","110100101100110100101101001","11010010110","1101001011010010110","11010010110011010010110"]
Q = ["10010","10010110100110010","10010110100110010","100110010110100110010","100110010110100110010","100110010110100110010"]
T = ["","1","11010011000101","11010011000"]
PADDING = [A * 4, A * 3, A * 3, B, B, B]
EDGES = [
    [[3,"0110"],[0,"100101101001"]],
    [[4,"0110"],[0,"100101101001"]],
    [[4,"0110"],[0,"100101101001"]],
    [[1,"1001"],[5,"011010010110"]],
    [[1,"1001"],[5,"011010010110"]],
    [[2,"1001"],[5,"011010010110"]],
]


def require(condition, description):
    if not condition:
        raise SystemExit("Certificate failed: " + description)


@lru_cache(maxsize=None)
def prefix_indicators(word):
    """Return the Ulam indicators of prefixes, including the empty prefix."""
    n = len(word)
    u = [bytearray(n + 1) for _ in range(n + 1)]
    for i in range(n):
        u[i][i + 1] = 1
    for length in range(2, n + 1):
        for a in range(n - length + 1):
            b = a + length
            count = 0
            for c in range(a + 1, b):
                if u[a][c] and u[c][b]:
                    if c - a != b - c or word[a:c] != word[c:b]:
                        count += 1
                        if count > 1:
                            break
            u[a][b] = count == 1
    return bytes(u[0])


def is_ulam(word):
    return bool(prefix_indicators(word)[-1])


def safe(word):
    # The first letter is not part of the tail.
    return all(not is_ulam(word[i:i + k])
               for k in range(11, 21)
               for i in range(1, len(word) - k + 1))


def state(word):
    return word[-19:], "".join(map(str, prefix_indicators(word)[-10:]))


def main():
    words = [S, A, B, *P, *Q, *T, *(w for row in EDGES for _, w in row)]
    require(all(set(w) <= {"0", "1"} for w in words), "binary alphabet")
    require(len(S) == 21 and len(S + P[0]) == 28, "seed lengths")
    require(safe(S) and is_ulam(S), "seed")
    for loop, length in [(A, 12), (B, 32)]:
        require(len(loop) == length and safe(S + loop) and
                state(S + loop) == state(S), "seed loop")
    states = [state(S + p) for p in P]
    require(len(set(states)) == 6, "six distinct states")
    for i, edges in enumerate(EDGES):
        rep = S + P[i]
        require(safe(rep), f"representative {i}")
        returned = rep + Q[i]
        require(safe(returned) and state(returned) == state(S), f"return {i}")
        require(len(Q[i] + PADDING[i]) == 53, f"return length {i}")
        # Test the complete composed return as well.
        completed = returned + PADDING[i]
        require(safe(completed) and state(completed) == state(S),
                f"padded return {i}")
        require(sorted(len(w) for _, w in edges) == [4, 12],
                f"branch lengths {i}")
        require(edges[0][1][0] != edges[1][1][0], f"branch first letters {i}")
        for j, block in edges:
            word = rep + block
            require(safe(word) and state(word) == states[j], f"edge {i}->{j}")
        print(f"state {i}: " + ":".join(states[i]))
    require([len(t) for t in T] == [0, 1, 14, 11], "terminal lengths")
    for d, suffix in enumerate(T):
        word = S + suffix
        require(len(suffix) % 4 == d and safe(word) and is_ulam(word),
                f"terminal {d}")
    print("Verified: 6 states, 12 branches, 6 padded returns, and 4 endings.")


if __name__ == "__main__":
    main()
