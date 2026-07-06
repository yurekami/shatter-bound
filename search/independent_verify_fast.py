"""
Fast, fully independent exhaustive f(7) verification (vectorized with numpy).
Same definitions and method as independent_verify.py, but the candidate scan at
each search node is done in one numpy operation over all remaining permutations.

Goal: prove f(7) <= 26 directly (no extension lemma), which with the verified
sh=26 witness pins f(7)=26. Seed best=25 for strong pruning.
"""
import sys, time
import numpy as np
from itertools import permutations, combinations

def order_code(triple, pos):
    a, b, c = triple
    seq = sorted((a, b, c), key=lambda v: pos[v])
    perms = [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]
    return perms.index(tuple(seq))

def build(n):
    triples = list(combinations(range(n), 3))
    nt = len(triples)
    allperms = list(permutations(range(n)))
    ident = tuple(range(n))
    others = [p for p in allperms if p != ident]
    def codes_of(p):
        pos = [0]*n
        for i, v in enumerate(p):
            pos[v] = i
        return [order_code(triples[i], pos) for i in range(nt)]
    ident_codes = codes_of(ident)
    B = np.array([[1 << c for c in codes_of(p)] for p in others], dtype=np.uint8)  # [m, nt]
    ident_bits = np.array([1 << c for c in ident_codes], dtype=np.uint8)           # [nt]
    return triples, nt, others, ident_bits, B

def f7_upperbound(n=7, seed=25, report_every=200000):
    triples, nt, others, ident_bits, B = build(n)
    m = len(others)
    best = seed
    best_leaf = [None]
    nodes = 0
    t0 = time.time()

    def dfs(start, depth, masks, dead, alive, chosen):
        # depth = number of non-identity members chosen so far (0..5)
        nonlocal best, nodes
        nodes += 1
        if nodes % report_every == 0:
            print(f"    ...nodes={nodes}, best={best}, depth={depth}, t={time.time()-t0:.0f}s", flush=True)
        remaining = 5 - depth
        limit = m - remaining          # last legal start index (inclusive) for increasing picks
        if start > limit:
            return
        cand = B[start:limit+1]        # [ncand, nt]
        alive_row = ~dead              # [nt] bool
        coll = (masks[None, :] & cand) != 0            # [ncand, nt]
        new_death = (coll & alive_row[None, :]).sum(axis=1)   # [ncand]
        new_alive = alive - new_death                          # [ncand]
        if depth == 4:
            # leaves: these are complete 6-families; new_alive = sh
            mx = int(new_alive.max()) if new_alive.size else 0
            if mx > best:
                best = mx
                jrel = int(np.argmax(new_alive))
                best_leaf[0] = [tuple(range(n))] + [others[k] for k in chosen] + [others[start + jrel]]
            return
        surv = np.nonzero(new_alive > best)[0]         # candidate indices (relative) worth recursing
        for jr in surv:
            j = start + int(jr)
            cj = B[j]
            cj_coll = (masks & cj) != 0
            newly_dead = cj_coll & (~dead)
            child_dead = dead | newly_dead
            child_masks = masks.copy()
            upd = (~dead) & (~cj_coll)
            child_masks[upd] = masks[upd] | cj[upd]
            child_alive = alive - int(newly_dead.sum())
            if child_alive > best:
                chosen.append(j)
                dfs(j + 1, depth + 1, child_masks, child_dead, child_alive, chosen)
                chosen.pop()

    masks0 = ident_bits.copy()
    dead0 = np.zeros(nt, dtype=bool)
    dfs(0, 0, masks0, dead0, nt, [])
    dt = time.time() - t0
    print(f"  f({n}) exhaustive (seed={seed}): max sh found = {best}   [nodes={nodes}, time={dt:.1f}s]", flush=True)
    if best <= 26:
        print(f"  => No 6-family on [{n}] shatters more than {best} triples; with the verified sh=26 witness, f(7)=26.", flush=True)
    else:
        print(f"  => found a family with sh={best} (unexpected)", flush=True)
    if best_leaf[0] is not None:
        # independent recount
        fam = best_leaf[0]
        pos = [{v: i for i, v in enumerate(p)} for p in fam]
        cnt = sum(1 for T in combinations(range(n), 3)
                  if len({tuple(sorted(T, key=lambda v: pp[v])) for pp in pos}) == 6)
        print(f"  best family recount: sh={cnt}  words={[''.join(map(str,p)) for p in fam]}", flush=True)
    return best

if __name__ == "__main__":
    f7_upperbound()
