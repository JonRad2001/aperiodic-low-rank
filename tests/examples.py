"""Independent numerical checks. They are not part of the proofs.

1. Random strongly connected aperiodic automata. The shortest reset word is
   found by breadth-first search on sets of states, and all congruences are
   listed. Both theorems are compared with these exact values.
2. One automaton with 14 states and classes of size 5, 5 and 4.
"""
from collections import deque
from itertools import combinations
import random
import sys

def generated(maps, n, limit):
    """All word actions, or None if there are more than `limit`."""
    start = tuple(range(n)); seen = {start}; todo = [start]
    for g in todo:
        for f in maps:
            h = tuple(f[x] for x in g)
            if h not in seen:
                if len(seen) >= limit: return None
                seen.add(h); todo.append(h)
    return seen

def aperiodic(actions):
    for g in actions:
        for x in range(len(g)):
            seen = set(); y = x
            while y not in seen: seen.add(y); y = g[y]
            if g[y] != y: return False
    return True

def strong(maps, n):
    def reach(edges):
        seen = {0}; todo = [0]
        for x in todo:
            for y in edges[x]:
                if y not in seen: seen.add(y); todo.append(y)
        return len(seen) == n
    back = [[] for _ in range(n)]
    for f in maps:
        for x in range(n): back[f[x]].append(x)
    return reach([[f[x] for f in maps] for x in range(n)]) and reach(back)

def merge(maps, start):
    """Length of a shortest word that sends the set `start` to one state."""
    start = frozenset(start); dist = {start: 0}; todo = deque([start])
    while todo:
        s = todo.popleft()
        if len(s) == 1: return dist[s]
        for f in maps:
            t = frozenset(f[x] for x in s)
            if t not in dist: dist[t] = dist[s] + 1; todo.append(t)
    raise ValueError("not synchronizing")

def closure(maps, n, pairs):
    parent = list(range(n))
    def find(x):
        while parent[x] != x: x = parent[x]
        return x
    todo = list(pairs)
    for x, y in todo:
        a, b = find(x), find(y)
        if a != b:
            parent[max(a, b)] = min(a, b)
            todo.extend((f[x], f[y]) for f in maps)
    return tuple(find(x) for x in range(n))

def congruences(maps, n):
    base = {closure(maps, n, [p]) for p in combinations(range(n), 2)}
    found = set(base); todo = list(base)
    for e in todo:
        for d in base:
            j = closure(maps, n, [(x, e[x]) for x in range(n)] + [(x, d[x]) for x in range(n)])
            if j not in found: found.add(j); todo.append(j)
    return found

def check(maps, n):
    """Compare both theorems with exact values. Returns the data for the summary."""
    rt = merge(maps, range(n)); used = tight = 0
    if min(len(set(f)) for f in maps) <= 5 and rt > n - 1:
        raise SystemExit(f"Rank theorem fails for {maps}")
    for e in congruences(maps, n):
        classes = [[x for x in range(n) if e[x] == r] for r in sorted(set(e))]
        sizes = [len(b) for b in classes]
        if min(sizes) <= 3 or max(sizes) <= 5:
            cost = max(merge(maps, b) for b in classes); used += 1
            tight += cost == n - len(classes)
            if cost > n - len(classes): raise SystemExit(f"Merging theorem fails for {maps}, {e}")
    return rt, used, tight

def letter(rng, n, rank):
    image = rng.sample(range(n), rank)
    f = [rng.choice(image) for _ in range(n)]
    if rng.random() < .6: f.sort()
    return tuple(f)

def lifted(rng, n):
    """Build the states as pairs (class, position) to get proper congruences."""
    c = rng.choice([2, 3]); s = n // c; maps = []
    for _ in range(rng.choice([3, 4])):
        top = letter(rng, c, rng.randint(1, c)); f = []
        for t in range(c):
            f += [top[t] * s + y for y in letter(rng, s, rng.randint(1, s))]
        maps.append(tuple(f))
    return maps

def main():
    rng = random.Random(2608); total = 0; wanted = int(sys.argv[1]) if len(sys.argv) > 1 else 250
    for n in range(4, 11):
        count = used = tight = best = 0; tries = 0
        while count < wanted and tries < 400 * wanted:
            tries += 1
            if n % 2 == 0 and tries % 2 or n == 9 and tries % 2:
                m = c = None; maps = lifted(rng, n) if n % 2 == 0 or n == 9 else []
            else:
                maps = [letter(rng, n, rng.randint(2, min(5, n - 1)))]
                maps += [letter(rng, n, rng.randint(2, n)) for _ in range(rng.choice([1, 2]))]
            if any(len(f) != n for f in maps) or not strong(maps, n): continue
            actions = generated(maps, n, 1500)
            if actions is None or not aperiodic(actions): continue
            rt, u, t = check(maps, n)
            count += 1; used += u; tight += t; best = max(best, rt)
        total += count
        print(f"n={n} automata {count} longest shortest reset word {best} (bound {n-1}) "
              f"congruences checked {used}, bound attained {tight}")
    maps = [(0,1,3,3,4,5,6,7,8,9,10,11,12,13), (5,5,6,7,9,5,6,7,8,9,10,11,12,13),
            (6,5,6,8,7,5,6,7,8,9,10,11,12,13), (0,1,2,3,4,0,2,3,2,4,10,11,12,13),
            (0,1,2,3,4,1,0,4,3,1,10,11,12,13), (10,11,10,12,13,5,6,7,8,9,10,11,12,13),
            (0,1,2,3,4,5,6,7,8,9,0,1,3,4)]
    actions = generated(maps, 14, 10000)
    assert strong(maps, 14) and aperiodic(actions) and len(actions) == 2765
    blocks = [range(5), range(5, 10), range(10, 14)]
    costs = [merge(maps, b) for b in blocks]
    assert merge(maps, range(14)) == 6 and costs == [4, 4, 5]
    assert closure(maps, 14, [(0, 1)]) == (0,)*5 + (5,)*5 + (10,)*4
    print("14 states: reset length 6, classes merge in", costs, "steps, bound 11")
    print("Checked", total, "random automata without a violation.")

if __name__ == "__main__":
    main()
