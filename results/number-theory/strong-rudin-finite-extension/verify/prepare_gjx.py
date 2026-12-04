"""Extract the relevant public tables from the pinned publisher supplement."""
import argparse
import ast
import hashlib
from itertools import combinations
import json
from math import gcd
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
DATA = HERE / "finite_extension" / "gjx_data"
ARCHIVE_SHA256 = "ba50b834e2d571f9c39f6ce0939131cfaf961ac3bdb65edd7a22233c25ec6637"
SOURCE_FILES = [
    "5tuples_output.m", "Ms_52.sage", "Ms_true_trivial_52.sage",
    *[f"TB{k}.sage" for k in range(5, 13)],
]


def prepare(archive):
    if hashlib.sha256(archive.read_bytes()).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("Publisher archive differs from the pinned version")
    DATA.mkdir(parents=True, exist_ok=True)
    with ZipFile(archive) as zf:
        for name in SOURCE_FILES:
            (DATA / name).write_bytes(zf.read("JCM121230sup/" + name))
    src = ast.parse((DATA / "TB5.sage").read_text())
    survivors = set(ast.literal_eval(src.body[0].value))
    total = set()
    for tail in combinations(range(1, 52), 4):
        if gcd(*tail) != 1:
            continue
        positions = (0, *tail)
        m = tail[-1]
        total.add(min(sum(1 << i for i in positions), sum(1 << (m-i) for i in positions)))
    assert len(total) == 117449 and len(survivors) == 85173 and survivors <= total
    forbidden = sorted(total - survivors)
    assert len(forbidden) == 32276
    (DATA.parent / "gjx_forbidden_five_patterns.json").write_text(
        json.dumps({"forbidden_masks": forbidden}) + "\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    prepare(parser.parse_args().archive)
