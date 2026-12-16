"""Direct play of 0.ab2204 and a separate local mex calculation from Section 6.4."""
from itertools import product


def mex(options):
    return next(v for v in range(len(options) + 1) if v not in options)


def play(a, b, split):
    values = [0]
    for n in range(1, 9):
        options = {values[n - h] for h in (3, 4) if n > h}
        if (n == 1 and a) or (n == 2 and b):
            options.add(0)
        if split:
            options.update(values[x] ^ values[n - 6 - x] for x in range(1, n - 6))
        values.append(mex(options))
    return values


def check_gate():
    # Section 6.3. Assume the background options from the coverage proof.
    switch = set(range(8)) | {9, 10}
    for left, right, twin in product((False, True), repeat=3):
        y = mex(switch | ({8} if left or right or twin else set()))
        u = mex((set(range(8)) - {1}) | {y ^ 9})
        x = mex(switch | {u})
        primary = mex((set(range(8)) - {2}) | {x ^ 9})
        auxiliary = mex((set(range(11)) - {2}) | {x ^ 9})
        if not (left or right or twin):
            assert (y, u, x, primary, auxiliary) == (8, 8, 11, 8, 11)
        else:
            assert (y, u, x, primary, auxiliary) == (11, 1, 8, 2, 2)
    for first, second in product((2, 8), (2, 11)):
        k = mex({0, 1, 2, first ^ second})
        output = mex((set(range(8)) - {2}) | {k ^ 6})
        assert (k, output) == ((4, 8) if (first, second) == (8, 11) else (3, 2))


def check_pairs():
    # Section 6.2. Scale distances by R and cap high values at four.
    for h, stride in product((0, 1), (8, 10, 12)):
        m = stride - 1
        for extras in product((False, True), repeat=4):
            values = {i: h ^ (2 * (i % 2)) for i in range(-m, 0)}
            seeds = {0, stride - 2}
            seeds.update(i for i, extra in zip(
                (stride, 2 * stride - 2, 2 * stride, 3 * stride - 2), extras
            ) if extra)
            for i in range(5 * stride):
                options = {1 - h, 3 - h, values[i - 1], values[i - m]}
                if i in seeds:
                    options.add(h)
                values[i] = min(4, mex(options))
                offset = i % stride
                if offset in (0, stride - 2):
                    assert values[i] == 4
                elif offset == stride - 1:
                    assert values[i] == h
                else:
                    assert values[i] == h ^ (2 * (i % 2))


def terminal_groups(times, gap):
    # Assume the lower options and the permitted contacts proved in Section 6.4.
    groups = {}
    for t in times:
        options = set(range(16))
        for y, labels in groups.items():
            if t - y > gap:
                options.update(v ^ partner for v, partner in zip(labels, (1, 2, 1, 2)))
        first = mex(options)
        second = mex(options | {first})
        groups[t] = (first, first, second, second)
    return groups


if __name__ == "__main__":
    for a, b in product((0, 1), repeat=2):
        g = play(a, b, True)
        x, y, z = (int(g[n] == 0) for n in (1, 2, 5))
        assert z == int(not (x or y))
        print(f"0.{a}{b}2204: NOR({x}, {y}) = {z}")
    assert play(0, 0, False)[8] == 0 and play(0, 0, True)[8] == 2
    check_gate()
    check_pairs()
    print("Switch, sum and pair checks passed")
    result = terminal_groups([54, 56, 57], 2)
    assert result == {54: (16, 16, 17, 17), 56: (16, 16, 17, 17), 57: (20, 20, 21, 21)}
    print("Local terminal labels:", result)
