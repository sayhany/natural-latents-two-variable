"""Combine the exhaustive 10-bit subtrees of families 812 and 813."""
from argparse import ArgumentParser
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")


def rows(paths):
    return [
        line.split()
        for path in paths
        for line in Path(path).read_text().splitlines()
    ]


def total(family, parts):
    case = {812: ["0", "1", "33"], 813: ["0", "2", "0"]}[family]
    assert len(parts) == 1024
    counts = [1023, 0, 0, 0, 0]
    depth, margin = 0, 2**63 - 1
    for j, record in enumerate(sorted(parts, key=lambda x: int(x[0]))):
        assert 12 <= len(record) <= 13
        assert record[:5] == [str(j)] + case + ["PASS"]
        n, k, l, s, t, d, m = map(int, record[5:12])
        assert n == 2 * (k + l) - 1 and min(k, l) >= 0
        assert s >= t >= k and 0 <= d <= 850 - 10 and m > 0
        depth, margin = max(depth, d + 10), min(margin, m)
        counts = [x + y for x, y in zip(counts, (n, k, l, s, t))]
    return [str(family)] + case + ["PASS"] + list(map(str, counts + [depth, margin]))


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("base", nargs="+")
    parser.add_argument("--single", nargs="+", required=True)
    parser.add_argument("--split", nargs="+", required=True)
    args = parser.parse_args()
    result = rows(args.base)
    result.append(total(812, rows(args.single)))
    result.append(total(813, rows(args.split)))
    for line in sorted(result, key=lambda s: int(s[0])):
        print(*line[:12])
