"""Check the eight-value example and its split-free counterpart by direct play."""


def values(code, limit):
    whole, unary, split = (
        [i for i, digit in enumerate(code, 1) if int(digit) & bit]
        for bit in (1, 2, 4)
    )
    g = [0]
    for n in range(1, limit + 1):
        options = {0} if n in whole else set()
        options.update(g[n - u] for u in unary if u < n)
        for s in split:
            options.update(g[i] ^ g[n - s - i] for i in range(1, (n - s) // 2 + 1))
        g.append(next(v for v in range(len(options) + 1) if v not in options))
    return g


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    g = values("733333", 4096)
    assert all(v == n % 8 for n, v in enumerate(g))
    assert {a ^ b for a, b in zip(g[1:], g[3:])} == {2, 6}
    assert all(v == n % 7 for n, v in enumerate(values("333333", 4096)))
    print("0.733333 and 0.333333 through 4096 PASS")
