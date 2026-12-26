"""Exhaustive finite regression for the incidence count. Requires Python 3.10+."""

from __future__ import annotations

from collections.abc import Iterator


def require(ok: bool, where: object) -> None:
    if not ok:
        raise ValueError(where)


def members(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def paths(
    rows: list[int], near: list[int], suffix: tuple[int, ...] = ()
) -> Iterator[tuple[int, ...]]:
    if len(rows) == len(suffix):
        yield suffix
        return
    choices = rows[-1 - len(suffix)]
    if suffix:
        choices &= near[suffix[0]]
    require(bool(choices), ("no predecessor", rows, suffix))
    for v in members(choices):
        yield from paths(rows, near, (v, *suffix))


def check_trace(
    near: list[int], times: list[int], r: int, path: tuple[int, ...]
) -> int:
    cols = [0] * len(near)
    unfiltered = cols.copy()
    for i, v in enumerate(path, 1):
        require(times[v] == i, ("wrong round", v, i))
        if i >= 2:
            require((v ^ path[i - 2]).bit_count() == 1, ("edge", path))
        common = near[v] & near[path[i - 3]] if i >= 3 else 0
        require(common.bit_count() <= 2, ("intersection", path, i))
        early = 0
        for x in members(near[v]):
            if times[x] + 2 <= i:
                early += 1
            else:
                unfiltered[x] += 1
                if common & (1 << x) == 0:
                    cols[x] += 1
        require(early < r, ("early", path, i))
    d = near[0].bit_count()
    require((d - r - 1) * len(path) <= sum(cols), ("row loss", path))
    require(max(cols) <= r, ("column excess", path, cols))
    return int(max(unfiltered) > r)


def exhaustive(d: int, r: int) -> tuple[int, int, int, int]:
    n = 1 << d
    full = (1 << n) - 1
    near = [sum(1 << (v ^ (1 << j)) for j in range(d)) for v in range(n)]
    for u in range(n):
        for v in range(u):
            overlap = (near[u] & near[v]).bit_count()
            require(overlap == (2 if (u ^ v).bit_count() == 2 else 0), (d, u, v))
    count = traces = maximum = counterexamples = 0
    for seeds in range(full + 1):
        infected = seeds
        rows: list[int] = []
        while infected != full:
            new = sum(
                1 << x
                for x in members(full ^ infected)
                if (near[x] & infected).bit_count() >= r
            )
            if not new:
                break
            rows.append(new)
            infected |= new
        if infected != full:
            continue
        count += 1
        maximum = max(maximum, len(rows))
        times = [0] * n
        for i, row in enumerate(rows, 1):
            for x in members(row):
                times[x] = i
        for path in paths(rows, near):
            counterexamples += check_trace(near, times, r, path)
            traces += 1
    require((d - r - 1) * maximum <= r * n, ("upper_trace", d, r, maximum))
    if r == 1:
        require((count, maximum) == (full, d), ("threshold one", d))
    if r > d:
        require((count, maximum) == (1, 0), ("threshold above degree", d, r))
    return count, traces, maximum, counterexamples


def main() -> None:
    cases = fills = seen = fails = 0
    print("dimension threshold fills traces maximum unfiltered_excesses")
    for d in range(5):
        for r in range(1, d + 2):
            count, traces, maximum, counterexamples = exhaustive(d, r)
            print(d, r, count, traces, maximum, counterexamples, flush=True)
            cases += 1 << (1 << d)
            fills += count
            seen += traces
            fails += counterexamples
            if (d, r) == (3, 1):
                require(counterexamples > 0, "mutation went undetected on the 3-cube")
    print(
        cases,
        "initial cases,",
        fills,
        "fills,",
        seen,
        "traces,",
        fails,
        "negative controls",
    )


if __name__ == "__main__":
    main()
