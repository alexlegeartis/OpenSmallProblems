"""Audit every finite-extension exclusion against the original published data.

This program is independent of classify_survivors.py.  It reconstructs all
complete five-tuple models from the original Magma text, uses Fraction for
every affine substitution, and verifies a nonsquare obstruction for every
nonconstant model.  It also matches the complete input survivor file exactly.

The imported mathematical input is the correctness/completeness of the
published genus-one/genus-five calculations.  The program checks the arithmetic
consequences and all certificate data, not those original curve computations.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'gjx_data' / '5tuples_output.m'
FORBIDDEN_FILE = HERE / 'gjx_forbidden_five_patterns.json'
FORBIDDEN = set(json.loads(FORBIDDEN_FILE.read_text())['forbidden_masks'])


def is_square_rational(x):
    x = Fraction(x)
    return (x >= 0 and isqrt(x.numerator) ** 2 == x.numerator
            and isqrt(x.denominator) ** 2 == x.denominator)


def bitmask(points):
    return sum(1 << x for x in points)


COMPLETE = {}
for line in SOURCE.read_text().splitlines():
    if ', true,' not in line:
        continue
    parsed = re.fullmatch(r'<(\d+),\s*\{([^}]*)\},\s*true,\s*<(.*)>>,?\s*', line)
    assert parsed, ('Unparsed complete record', line)
    key = int(parsed.group(1))
    points = tuple(map(int, re.findall(r'\d+', parsed.group(2))))
    assert len(points) == 5 and points == tuple(sorted(set(points)))
    assert points[0] == 0 and points[-1] <= 51
    assert bitmask(points) == key
    g = 0
    for j in points[1:]:
        g = gcd(g, j)
    assert g == 1
    assert key <= bitmask(points[-1] - j for j in points)
    models = set()
    lists = re.findall(r'\[([^]]*)\]', parsed.group(3))
    assert lists
    constant_seen = False
    for text in lists:
        values = tuple(Fraction(x.strip()) for x in text.split(','))
        assert len(values) == 5 and all(is_square_rational(x) for x in values)
        slope = (values[1] - values[0]) / (points[1] - points[0])
        intercept = values[0] - slope * points[0]
        assert all(intercept + slope * x == y for x, y in zip(points, values))
        if slope == 0:
            assert values == (1, 1, 1, 1, 1)
            constant_seen = True
        else:
            models.add((intercept, slope))
    assert constant_seen
    assert key not in COMPLETE
    COMPLETE[key] = (points, frozenset(models))
assert len(COMPLETE) == 26589
assert sum(bool(models) for points, models in COMPLETE.values()) == 424


def audit(n, target):
    certificate = HERE / f'classified_{n}_{target}.json'
    window_file = HERE / f'windows_{n}_{target}.txt'
    data = json.loads(certificate.read_text())
    assert data['N'] == n and data['target'] == target
    incoming = [tuple(map(int, line.split()))
                for line in window_file.read_text().splitlines()]
    assert len(incoming) == len(set(incoming)) == data['input_count']
    assert not data['survivors']
    records = data['excluded']
    assert len(records) == len(incoming)
    assert {tuple(r['positions']) for r in records} == set(incoming)
    assert len({tuple(r['positions']) for r in records}) == len(records)
    stats = Counter()
    model_checks = 0
    for record in records:
        points = tuple(record['positions'])
        subset = tuple(record['five_subset'])
        assert points == tuple(sorted(set(points))) and len(points) == target
        assert 0 <= points[0] < points[-1] < n
        assert len(subset) == 5 and subset == tuple(sorted(set(subset)))
        assert set(subset).issubset(points)
        low = subset[0]
        divisor = 0
        for x in subset[1:]:
            divisor = gcd(divisor, x - low)
        reduced = tuple((x - low) // divisor for x in subset)
        forward = bitmask(reduced)
        reverse = bitmask(reduced[-1] - x for x in reduced)
        key = min(forward, reverse)
        reflected = reverse < forward
        assert key == record['canonical_mask']
        assert divisor == record['gcd']
        assert reflected == record['reflected']
        if key in FORBIDDEN:
            assert not record['failures']
            stats['published_forbidden_five'] += 1
            continue
        assert key in COMPLETE, ('No complete source classification', key)
        source_points, models = COMPLETE[key]
        assert models, ('Empty models should have been in forbidden list', key)
        origin = subset[-1] if reflected else subset[0]
        direction = -1 if reflected else 1
        mapped = tuple(sorted(Fraction(direction * (x - origin), divisor)
                              for x in subset))
        assert mapped == source_points
        failures = record['failures']
        observed_models = [(Fraction(f['a']), Fraction(f['q'])) for f in failures]
        assert len(observed_models) == len(set(observed_models)) == len(models)
        assert set(observed_models) == models
        for failure in failures:
            intercept = Fraction(failure['a'])
            slope = Fraction(failure['q'])
            extra = failure['index']
            assert extra in points
            j = Fraction(direction * (extra - origin), divisor)
            value = intercept + slope * j
            assert value == Fraction(failure['value'])
            assert not is_square_rational(value)
            # A nonzero source coordinate proves that the overall common
            # multiplier is a rational square: actual_square/source_square.
            assert any(intercept + slope * j > 0 for j in source_points)
            model_checks += 1
        stats['published_complete_nonconstant_models'] += 1
    return {'N': n, 'target': target, 'input_candidates': len(incoming),
            'all_candidates_excluded': True,
            'exclusion_types': dict(stats), 'nonconstant_model_checks': model_checks,
            'certificate_sha256': sha256(certificate.read_bytes()).hexdigest(),
            'window_survivors_sha256': sha256(window_file.read_bytes()).hexdigest()}


if __name__ == '__main__':
    results = []
    for arg in sys.argv[1:]:
        n, target = map(int, arg.split(':'))
        result = audit(n, target)
        results.append(result)
        print(json.dumps(result), flush=True)
    report = {'published_complete_classes': len(COMPLETE),
              'published_classes_with_nonconstant_models': 424,
              'source_sha256': sha256(SOURCE.read_bytes()).hexdigest(),
              'forbidden_list_sha256': sha256(FORBIDDEN_FILE.read_bytes()).hexdigest(),
              'audits': results}
    (HERE / 'independent_classification_audit.json').write_text(
        json.dumps(report, indent=2) + '\n')
