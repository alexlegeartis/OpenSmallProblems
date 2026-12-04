"""Independent exact audit of the GJ-Xarles finite extension.

Only Python's standard library is used.  No implementation from extend_patterns
is imported.  Every rejection is supported by an actual five-subset whose
primitive mask is in gjx_forbidden_five_patterns.json.  The higher TB tables
are used to enumerate possible prefixes/tails and as a search heuristic for
finding these witnesses; a table rejection alone is never accepted here.

Mathematical inputs: the published GJ-Xarles forbidden five-tuples, completeness
of their TB tables (separately regenerated), and Q(L) through L=52.  This script
does not purport to rerun their genus-five rational-point computations.

Usage: python audit_extension_independent.py N[:target] ...
Outputs include a compact shared dictionary of explicit five-point witnesses.
"""
import ast
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from math import gcd, isqrt
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
TABLES = {
    k: frozenset(ast.literal_eval((HERE / 'gjx_data' / f'TB{k}.sage')
                                  .read_text().split('=', 1)[1]))
    for k in range(5, 13)
}
FORBIDDEN = frozenset(json.loads((HERE / 'gjx_forbidden_five_patterns.json')
                               .read_text())['forbidden_masks'])
WINDOW = (1 << 52) - 1
WITNESSES = {}


def indices(mask):
    answer = []
    while mask:
        bit = mask & -mask
        answer.append(bit.bit_length() - 1)
        mask ^= bit
    return tuple(answer)


def pack(points):
    return sum(1 << x for x in points)


def normalize(points):
    points = tuple(points)
    lo = points[0]
    divisor = 0
    for x in points[1:]:
        divisor = gcd(divisor, x - lo)
    reduced = tuple((x - lo) // divisor for x in points)
    hi = reduced[-1]
    return min(pack(reduced), pack(hi - x for x in reduced))


@lru_cache(maxsize=None)
def orbits(size, length):
    """All size-element subsets allowed by the tables in [0,length)."""
    if size <= 4:
        return tuple(pack(I) for I in combinations(range(length), size))
    result = set()
    for representative in TABLES[size]:
        points = indices(representative)
        diameter = points[-1]
        for multiplier in range(1, (length - 1) // diameter + 1):
            scaled = tuple(multiplier * x for x in points)
            end = scaled[-1]
            reflected = tuple(end - x for x in scaled)
            for orientation in (scaled, reflected):
                initial = pack(orientation)
                for displacement in range(length - end):
                    result.add(initial << displacement)
    return tuple(sorted(result))


def square_count(length):
    return sum(isqrt(24 * i + 1) ** 2 == 24 * i + 1
               for i in range(length))


def known_bound(length):
    assert 0 <= length <= 52
    return (0, 1, 2, 3, 3, 4, 4)[length] if length <= 6 else square_count(length)


def find_witness(canonical_mask):
    """Return a forbidden five-subset of this particular canonical set."""
    if canonical_mask in WITNESSES:
        return WITNESSES[canonical_mask]
    points = indices(canonical_mask)
    if len(points) == 5:
        assert canonical_mask in FORBIDDEN, ('Invalid forbidden five', points)
        answer = canonical_mask
    else:
        answer = None
        # Deleting a point retains concrete coordinates, so descendants can be
        # lifted from their normalized coordinates without ambiguity.
        for omitted in range(len(points)):
            smaller = points[:omitted] + points[omitted + 1:]
            normalized = normalize(smaller)
            if len(smaller) in TABLES and normalized in TABLES[len(smaller)]:
                continue
            small_witness = find_witness(normalized)
            lo = smaller[0]
            d = 0
            for x in smaller[1:]:
                d = gcd(d, x - lo)
            reduced = tuple((x - lo) // d for x in smaller)
            forward = pack(reduced)
            if forward == normalized:
                lifted = tuple(lo + d * j for j in indices(small_witness))
            else:
                lifted = tuple(sorted(smaller[-1] - d * j
                                      for j in indices(small_witness)))
            answer = pack(lifted)
            break
        assert answer is not None, ('No explicit five-point witness', points)
    assert answer.bit_count() == 5
    assert answer & canonical_mask == answer
    assert normalize(indices(answer)) in FORBIDDEN
    WITNESSES[canonical_mask] = answer
    return answer


@lru_cache(maxsize=None)
def reject_window(mask):
    """Return an explicit five-point obstruction, or None if not rejected."""
    count = mask.bit_count()
    if count < 5:
        return None
    canonical = normalize(indices(mask))
    if count in TABLES and canonical in TABLES[count]:
        return None
    witness = find_witness(canonical)
    # The subset assertion and membership test are repeated at this public
    # boundary; memoized higher-table exclusions cannot bypass a leaf check.
    assert witness & canonical == witness
    assert normalize(indices(witness)) in FORBIDDEN
    return canonical, witness


def audit(length, target):
    assert 52 < length <= 104
    tail_length = length - 52
    start = time.monotonic()
    inspected = 0
    surviving = []
    rejected_at = Counter()
    group_counts = {}
    lower = max(0, target - known_bound(tail_length))
    assert lower >= 5, 'This checker requires at least five prefix positions.'
    for prefix_size in range(lower, min(12, target) + 1):
        tail_size = target - prefix_size
        if tail_size > known_bound(tail_length):
            continue
        prefixes = orbits(prefix_size, 52)
        tails = tuple(x << 52 for x in orbits(tail_size, tail_length))
        group_counts[str(prefix_size)] = len(prefixes) * len(tails)
        for prefix in prefixes:
            for tail in tails:
                inspected += 1
                candidate = prefix | tail
                assert candidate.bit_count() == target
                for first in range(1, length - 51):
                    window = (candidate >> first) & WINDOW
                    if reject_window(window) is not None:
                        rejected_at[first] += 1
                        break
                else:
                    surviving.append(indices(candidate))
        print(json.dumps({'progress_N': length, 'prefix_size': prefix_size,
                          'inspected': inspected, 'survivors': len(surviving),
                          'witnesses': len(WITNESSES)}), flush=True)
    result = {
        'N': length, 'target': target,
        'candidates': inspected,
        'candidate_counts_by_prefix_size': group_counts,
        'excluded_by_explicit_five_witness': inspected - len(surviving),
        'first_rejecting_window_counts': dict(sorted(rejected_at.items())),
        'survivors': surviving,
        'seconds': round(time.monotonic() - start, 3),
    }
    (HERE / f'independent_extension_{length}_{target}.json').write_text(
        json.dumps(result, indent=2) + '\n')
    print(json.dumps(result), flush=True)
    return result


if __name__ == '__main__':
    for argument in sys.argv[1:]:
        fields = argument.split(':')
        n = int(fields[0])
        target = int(fields[1]) if len(fields) == 2 else square_count(n) + 1
        audit(n, target)
    proof = {
        'description': 'Each pair [set_mask,five_subset_mask] is a concrete '
                       'containment witness. Normalize the five-subset and '
                       'check membership in the imported forbidden-five list.',
        'forbidden_file_sha256': sha256((HERE / 'gjx_forbidden_five_patterns.json')
                                      .read_bytes()).hexdigest(),
        'witness_count': len(WITNESSES),
        'witness_pairs': sorted(WITNESSES.items()),
    }
    destination = HERE / 'independent_extension_five_witnesses.json'
    destination.write_text(json.dumps(proof, separators=(',', ':')) + '\n')
    print(json.dumps({'witness_file': str(destination),
                      'witness_count': len(WITNESSES)}), flush=True)
