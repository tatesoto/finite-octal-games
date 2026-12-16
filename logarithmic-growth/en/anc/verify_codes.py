#!/usr/bin/env python3
"""Check both literal codes and finite samples of the two shifted families.
Python 3.9+, standard library. Provide main.tex and/or ../ja/main.tex, or the
output of pdftotext -layout on a typeset manuscript. This is a consistency
check, not a substitute for the induction or the separate Lean proofs.
"""
import argparse
import re
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def code(length):
    word = Path(__file__).with_name("game%d.octal" % length).read_text("ascii").strip()
    require(re.fullmatch(r"0\.[0-7]+", word) and len(word) == length + 2, "malformed code")
    require(sum(c != "0" for c in word[2:]) == {286: 21, 466: 26}[length], "wrong weight")
    return word


def literals(path):
    text = path.read_text("utf-8")
    lines = text.splitlines()
    strings = []
    for i, line in enumerate(lines):
        if not re.fullmatch(r"\s*0\.[0-7 ]{60,}\s*", line):
            continue
        digits = line.split()
        j = i + 1
        while j < len(lines) and re.fullmatch(r"\s*[0-7 ]{40,}\s*", lines[j]):
            digits.extend(lines[j].split())
            j += 1
        strings.append("".join(digits))
    require(strings == [code(286), code(466)], "%s: check printed codes" % path)
    print("%s: both printed codes agree, including all zeros" % path.name)


def rules(length, shift):
    digits = code(length)[2:]
    take, keep, split = [{i for i, c in enumerate(digits, 1) if int(c) & bit}
                         for bit in (1, 2, 4)]
    movers = {286: {276, 282, 286}, 466: {460, 462, 466}}[length]
    require(movers <= take and split == {286: {107, 115}, 466: {199, 203}}[length],
            "unexpected moving digits")
    return (take - movers) | {i + shift for i in movers}, keep, {i + shift for i in split}


def solve(take, keep, split, nmax):
    # Direct backwards recurrence, one representative per unordered split.
    g = [0]
    for n in range(1, nmax + 1):
        options = {g[n - h] for h in keep if h < n}
        if n in take:
            options.add(0)
        for h in split:
            total = n - h
            options.update(g[j] ^ g[total - j] for j in range(1, total // 2 + 1))
        v = 0
        while v in options:
            v += 1
        g.append(v)
    return g


def predicted(length, shift, nmax):
    if length == 286:
        R, C, d, L = 20, 400, 107, 132
        E = {10, 16}
        offsets = {-17: 0, -12: 0, -11: 1, -8: 0, -7: 1, -4: 1}
    else:
        R, C, d, L = 32, 672, 199, 225
        E = {16, 24, 26}
        offsets = {-13: 0, -12: 1, -11: 0, -8: 0, -7: 1, -4: 1, 0: 2}
    g = solve(*rules(length, 0), L)
    for n in range(L + 1, nmax + 1):
        q, r = divmod(n - 1, R)
        g.append(((n & 1) + 2 * (r + 1 in E)) ^ (2 * (q & 1)))
    k, center = 2, C + 2 * shift
    while center - d - shift + min(offsets) <= nmax:
        for t, f in offsets.items():
            n = center - d - shift + t
            if n <= nmax:
                g[n] = 4 * k + f
        center *= 2
        k += 1
    return g


def check(length, shift, nmax):
    take, keep, split = rules(length, shift)
    g = solve(take, keep, split, nmax)
    expected = predicted(length, shift, nmax)
    require(g == expected, "shifted exact formula disagrees with mex")
    if length == 286:
        require([g[276 + shift], g[285 + shift], g[676 + 3 * shift]] == [8, 8, 12],
                "translated example")
    else:
        no = solve(take, keep, set(), nmax)
        require(max(no) == 5 and all((x == 0) == (y == 0) for x, y in zip(no, g)),
                "split-free shadow")
        start = 467 + shift
        require(no[start:start+96] == no[start+64:start+160], "split-free period window")
        losses = [v == 0 for v in g]
        failures = [i for i in range(nmax + 1 - 64) if losses[i] != losses[i + 64]]
        require(failures and failures[-1] == 466 + shift, "last failed comparison")
        for h in split:
            n = 862 + 2 * shift
            y = h + 262
            one = solve(take, keep, {h}, n)
            if shift == 0:
                changes = [i for i, v in enumerate(one) if bool(v) != bool(g[i])]
                require(changes and changes[0] == {199: 706, 203: 862}[h], "first outcome change")
            require(g[n] == 0 < one[n] and one[y] == one[n - h - y] == 5,
                    "one-permission control")
            require(all((u == v or min(u, v) >= 4) for u, v in zip(one[:y], no)),
                    "single-split prefix mismatch")
            require({one[y - t] for t in keep if one[y - t] < 4} == {0, 2, 3},
                    "single-split low options")
            require(one[38] ^ one[224] == 4 and one[68] ^ one[194] == 1,
                    "single-split witnesses")
        m = 1132 + 3 * shift
        require(no[6] == no[m] == 2 and g[m] == 12 and g[6] == 2,
                "fixed second heap")
    print("G_%d, s=%d: direct recurrence through n=%d PASS" % (length, shift, nmax))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true", help="test larger heaps and shift 3P")
    parser.add_argument("sources", nargs="*", type=Path)
    args = parser.parse_args()
    for source in args.sources:
        literals(source)
    for length, period, limit in [(286, 40, 1500), (466, 64, 1800)]:
        for multiplier in ([0, 1, 2, 3, 5] if args.extended else [0, 1, 2, 5]):
            shift = period * multiplier
            nmax = limit + 3 * shift
            if args.extended:
                nmax = 7000 if shift else 14000
            check(length, shift, nmax)
