"""
Fully independent, from-scratch verification of BCC30 Problem 30.14 values.
Written by the main assistant (Opus 4.8), NOT reusing any agent code.

Definitions (0-based):
  [n] = {0,...,n-1}. A permutation p is a tuple listing values by position.
  For a triple T={a<b<c}, the induced order of T under p is the sequence of
  a,b,c sorted by their position in p (an element of S_3).
  A family F of 6 DISTINCT permutations shatters T iff the 6 induced orders
  are pairwise distinct (equivalently all 6 elements of S_3 appear).
  sh(F) = # shattered triples; f(n) = max over 6-subsets of S_n of sh(F).

Method for exact f(n):
  By relabelling values (replace v by g(v), g = p^{-1}), every family is
  equivalent to one containing the identity permutation, and sh is invariant.
  So fix identity as member 0 and choose the other 5 in strictly increasing
  index order from a fixed enumeration of S_n \ {id}. Branch-and-bound with the
  admissible bound alive(prefix) = #triples with no order-collision yet among
  chosen members; alive is monotone non-increasing and equals sh at 6 members,
  so sh(F) <= alive(prefix) and pruning prefixes with alive <= best loses no
  maximiser. This is a COMPLETE (exhaustive) search, not a heuristic.
"""
import sys, time
from itertools import permutations, combinations

def order_code(triple, pos):
    # rank of the induced order of `triple`=(a,b,c) (a<b<c) under position map pos, in 0..5
    a, b, c = triple
    seq = sorted((a, b, c), key=lambda v: pos[v])
    # index of seq within the 6 permutations of (a,b,c)
    perms = [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]
    return perms.index(tuple(seq))

def build(n):
    triples = list(combinations(range(n), 3))
    nt = len(triples)
    allperms = list(permutations(range(n)))
    ident = tuple(range(n))
    others = [p for p in allperms if p != ident]
    # codes[j][i] = order code (0..5) of triple i under perm others[j]
    def codes_of(p):
        pos = [0]*n
        for i, v in enumerate(p):
            pos[v] = i
        return [order_code(triples[i], pos) for i in range(nt)]
    ident_codes = codes_of(ident)   # all triples ascending -> code 0
    codes = [codes_of(p) for p in others]
    return triples, nt, others, ident_codes, codes

def f_of_n(n, verbose=True, seed=0):
    triples, nt, others, ident_codes, codes = build(n)
    m = len(others)
    # initial masks after placing identity
    base_mask = [1 << ident_codes[i] for i in range(nt)]
    # `seed`: only search for families with sh > seed (strong pruning). If the
    # returned max equals seed+k and a genuine witness with that sh is known,
    # the search proves no family exceeds it. seed=0 => plain exhaustive max.
    best = seed
    best_family = [None]
    nodes = 0

    # DFS: choose members with increasing index; `mask` current per-triple 6-bit sets,
    # `alive` = # triples not yet collided.
    def dfs(start, depth, mask, alive, chosen):
        nonlocal best, nodes
        # depth = number of NON-identity members chosen so far
        if alive <= best:
            return
        if depth == 5:
            # 6 members total; alive == sh
            if alive > best:
                best = alive
                best_family[0] = [tuple(range(n))] + [others[k] for k in chosen]
            return
        # need 5-depth more members; index room: start..m-1 must allow (5-depth) picks
        remaining = 5 - depth
        limit = m - remaining
        for j in range(start, limit + 1):
            cj = codes[j]
            # apply member j incrementally
            died = []
            for i in range(nt):
                if mask[i] == -1:       # already dead
                    continue
                bit = 1 << cj[i]
                if mask[i] & bit:
                    died.append((i, mask[i]))
                    mask[i] = -1
                else:
                    mask[i] |= bit
            new_alive = alive - len(died)
            nodes_local = None
            if new_alive > best:        # only recurse if it can beat best
                chosen.append(j)
                dfs(j + 1, depth + 1, mask, new_alive, chosen)
                chosen.pop()
            # undo
            for i in range(nt):
                if mask[i] != -1:
                    mask[i] &= ~(1 << cj[i]) if (mask[i] & (1 << cj[i])) else mask[i]
            for (i, old) in died:
                mask[i] = old
            # remove the bit we added on survivors: redo cleanly by restoring from a copy is simpler,
            # but we handle it above; ensure survivors lose exactly the added bit only if we added it.

        return

    # The incremental undo above is error-prone; use a robust copy-based DFS instead for safety.
    def dfs_safe(start, depth, mask, alive, chosen):
        nonlocal best, nodes
        nodes += 1
        if alive <= best:
            return
        if depth == 5:
            if alive > best:
                best = alive
                best_family[0] = [tuple(range(n))] + [others[k] for k in chosen]
            return
        remaining = 5 - depth
        limit = m - remaining
        for j in range(start, limit + 1):
            cj = codes[j]
            new_mask = mask[:]        # copy
            new_alive = alive
            for i in range(nt):
                mi = new_mask[i]
                if mi == -1:
                    continue
                bit = 1 << cj[i]
                if mi & bit:
                    new_mask[i] = -1
                    new_alive -= 1
                    if new_alive <= best:   # early-exit prune: cannot beat best
                        break
                else:
                    new_mask[i] = mi | bit
            if new_alive > best:
                chosen.append(j)
                dfs_safe(j + 1, depth + 1, new_mask, new_alive, chosen)
                chosen.pop()

    t0 = time.time()
    dfs_safe(0, 0, base_mask, nt, [])
    dt = time.time() - t0
    if verbose:
        print(f"  f({n}) = {best}   [nodes={nodes}, time={dt:.1f}s]")
        print(f"    witness family (0-based words): {best_family[0]}")
    return best, best_family[0]

def sh_bruteforce(fam):
    """Completely independent shatter counter (no bitmasks)."""
    n = len(fam[0])
    assert len(fam) == 6 and len(set(fam)) == 6
    pos = [{v: i for i, v in enumerate(p)} for p in fam]
    cnt = 0
    for T in combinations(range(n), 3):
        seen = set()
        for pp in pos:
            seen.add(tuple(sorted(T, key=lambda v: pp[v])))
        if len(seen) == 6:
            cnt += 1
    return cnt

def brute_f4():
    """Genuine brute force over ALL C(24,6) six-subsets of S_4 to anchor the machinery."""
    allp = list(permutations(range(4)))
    best = 0
    for combo in combinations(allp, 6):
        s = sh_bruteforce(list(combo))
        if s > best:
            best = s
    return best

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "anchor"):
        print("Anchor: brute force f(4) over all C(24,6) six-subsets of S_4 (validates machinery)")
        print(f"  f(4) = {brute_f4()}   (expected 4)")
    if which in ("all", "5"):
        f_of_n(5)
    if which in ("all", "6"):
        f_of_n(6)
    if which in ("all", "7"):
        print("Exhaustive f(7) (gap-closer). Seed=25 => proves no family reaches 27,")
        print("so with the verified sh=26 witness this establishes f(7)=26 directly.")
        best, fam = f_of_n(7, seed=25)
        if fam is not None:
            print(f"  independent recount of returned witness: sh={sh_bruteforce(fam)}")
        print(f"  => f(7) upper bound: {'<=26 CONFIRMED (max found = %d, none reached 27)' % best if best <= 26 else 'FAILED: found %d' % best}")
    if which == "7unseeded":
        print("Exhaustive f(7), no seed (plain max):")
        f_of_n(7, seed=0)
