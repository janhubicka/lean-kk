#!/usr/bin/env python3
"""Independent, unquotiented K4-free independent-set history count (width <=3).

No external libraries, diary generator, precomputed profiles or numeric answers
enter the recurrence. A second cover implementation checks the efficient one.
This is a computational cross-check, NOT a Lean certificate or a BRD proof.
"""
from functools import lru_cache
from itertools import product


@lru_cache(None)
def supports(d):
    return tuple(range(1, 1 << d))


@lru_cache(None)
def weights(d):
    # Store all support masses of each vector; repeated labels are allowed.
    return tuple(
        tuple(sum(w[i] for i in range(d) if s >> i & 1) for s in supports(d))
        for w in product(range(4), repeat=d) if sum(w) <= 3
    )


@lru_cache(None)
def canonical(d, raw):
    feasible = tuple(w for w in weights(d) if all(x <= y for x, y in zip(w, raw)))
    return tuple(max(w[i] for w in feasible) for i in range(len(raw)))


def below(q, p):
    return q != p and all(x <= y for x, y in zip(q, p))


@lru_cache(None)
def profiles(d):
    return tuple(p for p in product(range(1, 4), repeat=(1 << d)-1)
                 if canonical(d, p) == p)


@lru_cache(None)
def covers(d, p):
    # Every strict lower age is below at least one of these clips.
    # The maximal distinct clips are precisely the Hasse predecessors.
    candidates = set()
    for i, a in enumerate(p):
        if a > 1:
            raw = p[:i] + (a-1,) + p[i+1:]
            q = canonical(d, raw)
            assert below(q, p)
            candidates.add(q)
    return tuple(sorted(q for q in candidates
                        if not any(below(q, r) for r in candidates)))


def exhaustive_covers(d, p):
    smaller = [q for q in profiles(d) if below(q, p)]
    return tuple(sorted(q for q in smaller
                        if not any(below(q, r) for r in smaller)))


def image(s, pi):
    return sum(1 << i for i in {pi[i] for i in range(len(pi)) if s >> i & 1})


def split(d, p, j):
    pi = tuple(i if i <= j else i-1 for i in range(d+1))
    q = tuple(min(p[(1 << j)-1], 2) if s == 1 << (j+1)
              else p[image(s, pi)-1] for s in supports(d+1))
    assert q in profiles(d+1)
    return q


def code(d, p, j):
    m = 1 << j
    if p[m-1] != 1 or any(p[(s|m)-1] != p[s-1] for s in supports(d) if not s&m):
        return None
    pi = tuple(i for i in range(d) if i != j)
    q = tuple(p[image(s, pi)-1] for s in supports(d-1))
    assert q in profiles(d-1)
    return q


@lru_cache(None)
def count(d, p, s):
    assert 0 <= d <= 3 and 0 <= s <= 3-d
    if not d:
        return int(s == 0)
    # Iterate labels, not a set of successor states; equal states reached
    # by different splits/codings are distinct histories.
    return (sum(count(d, q, s) for q in covers(d, p))
            + (sum(count(d+1, split(d, p, j), s-1) for j in range(d)) if s else 0)
            + sum(count(d-1, q, s) for j in range(d) if (q := code(d, p, j)) is not None))


def main():
    for d in range(1, 4):
        P = profiles(d)
        assert all(covers(d, p) == exhaustive_covers(d, p) for p in P)
        print(f"width {d}: {len(P)} ages, {sum(len(covers(d,p)) for p in P)} covers, "
              f"{sum(code(d,p,j) is not None for p in P for j in range(d))} labelled code transitions")
    for n in range(1, 4):
        result = count(1, (3,), n-1)
        print(f"independent {n}: {result}")
        if n > 1:
            subtotals = tuple(count(2, split(1, (r,), 0), n-2) for r in (3,2,1))
            assert sum(subtotals) == result
            print(f"  split subtotals (3,2,1): {subtotals}")
        assert result == (1, 24, 120487)[n-1]
    print(f"PASS: {count.cache_info().currsize} evaluated recurrence states")


if __name__ == '__main__':
    main()
