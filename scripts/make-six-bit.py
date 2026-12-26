#!/usr/bin/env python3
"""Generate an ordinary Q-resolution trace on the original six-input QParity matrix."""

import argparse
from itertools import product
from pathlib import Path

UNIVERSAL = 12


def xor_clauses(a, b, c):
    return [frozenset(row) for row in [(a, b, -c), (a, -b, c),
                                       (-a, b, c), (-a, -b, -c)]]


def matrix():
    clauses = xor_clauses(1, 2, 7)
    for output in range(8, 12):
        clauses.extend(xor_clauses(output - 1, output - 5, output))
    return clauses + [frozenset({UNIVERSAL, 11}), frozenset({-UNIVERSAL, -11})]


def term_options(start):
    for bits in product((0, 1), repeat=3):
        if sum(bits) % 2 == 0:
            yield frozenset((i if b == 0 else -i)
                            for i, b in zip(range(start, start + 3), bits)), 0
    yield frozenset(), 1


class Trace:
    def __init__(self, clauses):
        self.lines = []
        self.indices = {}
        for clause in clauses:
            self.add(clause, ("ax",))

    def add(self, clause, rule):
        if clause not in self.indices:
            assert all(-x not in clause for x in clause)
            self.indices[clause] = len(self.lines)
            self.lines.append((clause, rule))
        return self.indices[clause]

    def resolve(self, left, right, pivot):
        assert 1 <= pivot < UNIVERSAL
        a, _ = self.lines[left]
        b, _ = self.lines[right]
        assert pivot in a and -pivot in b
        return self.add((a - {pivot}) | (b - {-pivot}),
                        ("res", left, right, pivot))

    def blocked_entailment(self, target, available):
        # Temporarily falsify the target literals. The keys are simplified
        # clauses, but each value references an actual ordinary proof line.
        available = list(available)
        restricted = {}
        satisfied = {-s for s in target}
        assert not (satisfied & target)
        for i in available:
            clause, _ = self.lines[i]
            if satisfied.isdisjoint(clause):
                restricted.setdefault(clause - target, i)
        pivots = set(range(1, UNIVERSAL)) - set(map(abs, target))
        while frozenset() not in restricted and pivots:
            def pair_count(v):
                return (sum(v in c for c in restricted) * sum(-v in c for c in restricted), v)

            pivot = min(pivots, key=pair_count)
            pivots.remove(pivot)
            pos = [(c, i) for c, i in restricted.items() if pivot in c]
            neg = [(c, i) for c, i in restricted.items() if -pivot in c]
            new = {c: i for c, i in restricted.items() if pivot not in c and -pivot not in c}
            for a, i in pos:
                for b, j in neg:
                    child = (a - {pivot}) | (b - {-pivot})
                    if child in new or any(-v in child for v in child):
                        continue
                    new[child] = self.resolve(i, j, pivot)
            restricted = new
        final = restricted[frozenset()]
        assert self.lines[final][0] <= target
        return final

    def trim(self, sink):
        reachable = set()
        pending = [sink]
        while pending:
            i = pending.pop()
            if i in reachable:
                continue
            reachable.add(i)
            _, rule = self.lines[i]
            if rule[0] == "res":
                pending.extend(rule[1:3])
            elif rule[0] == "ur":
                pending.append(rule[1])
        ordering = sorted(reachable)
        renumber = {old: new for new, old in enumerate(ordering)}
        result = []
        for i in ordering:
            c, rule = self.lines[i]
            if rule[0] == "res":
                rule = ("res", renumber[rule[1]], renumber[rule[2]], rule[3])
            elif rule[0] == "ur":
                rule = ("ur", renumber[rule[1]], rule[2])
            result.append((c, rule))
        return result


def derive():
    axioms = matrix()
    trace = Trace(axioms)
    available = list(range(len(axioms)))
    for (a, x), (b, y) in product(term_options(1), term_options(4)):
        literal = UNIVERSAL if x == y else -UNIVERSAL
        reference = trace.blocked_entailment(a | b | {literal}, available)
        clause, _ = trace.lines[reference]
        assert literal in clause
        sink = trace.add(clause - {literal}, ("ur", reference, int(literal > 0)))
        available.append(sink)
    lines = trace.trim(sink)
    assert lines[-1][0] == frozenset()
    assert sum(rule[0] == "ur" for _, rule in lines) == 25
    return lines


def variable(v):
    if v < 7:
        return f".early {v - 1}"
    if v < UNIVERSAL:
        return f".late {v - 7}"
    return ".z"


def render_line(clause, rule):
    literals = ", ".join(f"({variable(abs(literal))}, {int(literal > 0)})"
                         for literal in sorted(clause, key=abs))
    if rule[0] == "res":
        command = f".res {rule[1]} {rule[2]} ({variable(rule[3])})"
    elif rule[0] == "ur":
        command = f".ur {rule[1]} {rule[2]}"
    else:
        command = ".ax"
    return f"  ⟨[{literals}], {command}⟩"


def render(lines):
    return (
        "module\n\npublic import TreeQRes.DAGCheck\n\n"
        "@[expose] public section\n\nnamespace TreeQRes.SixBit\n\n"
        "/-- Generated by scripts/make-six-bit.py. The Lean checker validates every line. -/\n"
        "def certificate : Array (CertificateLine (Fin 6) (Fin 5)) := #[\n"
        + ",\n".join(render_line(c, rule) for c, rule in lines)
        + "\n]\n\nend TreeQRes.SixBit\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    lines = derive()
    source = Path(__file__).resolve().parents[1] / "TreeQRes" / "SixBitData.lean"
    expected = render(lines)
    if args.check:
        assert source.read_text() == expected
    else:
        source.write_text(expected)
    print(f"{len(lines)} reachable lines, 25 universal reductions.")
