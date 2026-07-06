# Lean formalization — BCC30 Problem 30.14 (shattering triples with six permutations)

This project accompanies a candidate result on **Johnson–Wickes / BCC30 Problem 30.14**:
for the maximum number `f(n)` of triples of `[n]` that six permutations can *shatter*
(a triple is shattered iff all `3! = 6` relative orders of its elements occur among the
six permutations), the limit `L = lim_n f(n)/C(n,3)` satisfies

> **17/42 ≤ L ≤ 19/28 ≈ 0.6786**, improving the published upper bound `47/60 ≈ 0.7833`,

via the exact values `f(6)=16, f(7)=26, f(8)=40, f(9)=57`.

Companion write-up: [*Shattering Triples with Six Permutations*](https://yurekami.github.io/blog/2026/shattering-triples-six-permutations/).

## What is formalized, and to what standard

The formalization is deliberately split so that the trust boundary is explicit.

### 1. `Certificate.lean` — the lower bounds, **zero axioms, no Mathlib**

Self-contained core Lean 4. Encodes permutations as `List Nat`, defines the shatter count
directly from the definition, and proves, **by `decide` (kernel reduction only)**:

| theorem | statement | meaning |
|---|---|---|
| `fam5_sh` | `shCount 5 fam5 = 8`  | `f(5) ≥ 8` (matches published `f(5)=8`) |
| `fam6_sh` | `shCount 6 fam6 = 16` | `f(6) ≥ 16` |
| `fam7_sh` | `shCount 7 fam7 = 26` | `f(7) ≥ 26` |
| `fam8_sh` | `shCount 8 fam8 = 40` | `f(8) ≥ 40` |
| `fam9_sh` | `shCount 9 fam9 = 57` | `f(9) ≥ 57` |
| `famN_valid` | each family is 6 valid permutations of `[n]` | witnesses are well-formed |
| `bccExample_sh` | the published BCC30 `[5]`-example shatters 8 | cross-check of the encoding |

`#print axioms fam9_sh` reports **"does not depend on any axioms"**. These are therefore
fully machine-checked, trusting only the Lean kernel (not `native_decide`, not Mathlib).

Verified with `lean Certificate.lean` on `leanprover/lean4:v4.30.0` (≈ 11 s, exit 0).

### 2. `ShatterBound.lean` — the reduction, **Mathlib layer** (builds, no `sorry`)

Defines the extremal function `f n := Finset.univ.sup shCount` (max shatter count over all
six-permutation families `Fin 6 → Equiv.Perm (Fin n)`), the ratio `Fr n = f n / C(n,3)`,
and `L := ⨅ n, Fr n`, and proves:

- **`f7_ge : 26 ≤ f 7`** and **`f9_ge : 57 ≤ f 9`** — explicit families (`fam7P`, `fam9P`)
  realize the counts (`native_decide`); mirrors the certificate.
- **`choose_step_id`** — the identity `(k+1)·C(k,3) = (k-2)·C(k+1,3)` (`k ≥ 3`).
- **`Fr_step (mono : Monotonicity) : Fr (k+1) ≤ Fr k`** (`k ≥ 4`) and
  **`Fr_le_of_mono (mono) (h9 : f 9 ≤ 57) : ∀ m ≥ 9, Fr m ≤ 19/28`** — the content-bearing
  statement ("the limiting ratio is `≤ 19/28`"), from Lemma 1.
- **`L_le_19_28 (h9 : f 9 ≤ 57) : L ≤ 19/28`** and
  **`L_le_26_35 (h7 : f 7 ≤ 26) : L ≤ 26/35`**, with **`improves : 19/28 < 47/60`**.

### 3. `Lemma1.lean` — **Lemma 1 fully proved** (builds, no `sorry`)

This file discharges the `Monotonicity` hypothesis with an actual proof of the
restriction/averaging argument, so the results above become unconditional in Lemma 1:

- **`restriction_bound (hn : 4 ≤ n) : (n-3)·f n ≤ n·f (n-1)`** — **Lemma 1**, proved via:
  `cmp3_congr` (order codes are invariant under order-preserving relabeling),
  `restrict F x` (delete a value from each permutation using `Fin.succAbove` and
  `Function.invFun`, with order-preservation from `Fin.succAbove_lt_succAbove_iff`),
  `shCount_restrict_eq` (a `Finset.card_bij` bijection: triples avoiding `x` ↔ triples of
  `[n-1]`), and `sum_shCountAvoiding` (the double-count `Σ_x sh(F|_x) = (n-3)·sh(F)`).
- **`monotonicity_holds : Monotonicity`**, hence the unconditional
  **`Fr_le (h9 : f 9 ≤ 57) : ∀ m ≥ 9, Fr m ≤ 19/28`** and **`Fr_antitone (k ≥ 4)`**.

`#print axioms restriction_bound` → **only `propext, Classical.choice, Quot.sound`** (the
three standard Mathlib axioms): Lemma 1 is fully kernel-checked, no `sorry`, no
`native_decide`.

## The trust boundary (read this)

`#print axioms` was run on every theorem. Findings:

- **No `sorry`** anywhere in any source file (`sorryAx` appears in nothing).
- `restriction_bound` (Lemma 1), `choose_step_id`, `Fr_step`, `Fr_antitone`, `improves` use
  only the **three standard Mathlib axioms** (`propext`, `Classical.choice`, `Quot.sound`) —
  fully kernel-checked.
- `f7_ge`, `f9_ge`, and the theorems using them additionally carry the `native_decide`
  axiom (`Lean.ofReduceBool`). **These same lower bounds are proved with ZERO axioms in
  `Certificate.lean`** (kernel `decide`), so the native-decide is only a convenience here.

**Exactly one input is not formalized** and enters only as an explicit hypothesis, so
every theorem is *unconditionally true as stated* ("if `f 9 ≤ 57` then …"):

- The **upper bounds** `f 6 ≤ 16, f 7 ≤ 26, f 8 ≤ 40, f 9 ≤ 57`, from an exhaustive
  symmetry-reduced computer search (`f 7 ≤ 26` reconfirmed by an independent ~9.55M-node
  search; the tower to `f 9 ≤ 57` by a clean-room reproduction). Formalizing this would
  require a verified exhaustive search in Lean — a separate project.

Everything else — the definitions, the lower-bound witnesses, **Lemma 1**, and the whole
reduction to `L ≤ 19/28` — is proved.

## Build

```
cd shatter-lean
lake exe cache get      # one-time: fetch prebuilt Mathlib oleans
lake build              # builds Certificate + ShatterBound + Lemma1
lean Certificate.lean   # or check the zero-axiom certificate alone (no Mathlib needed)
```

Toolchain: `leanprover/lean4:v4.30.0`; Mathlib pinned to tag `v4.30.0`.

## Search verifiers (`search/`)

Independent, from-scratch Python reproductions of the finite facts (no shared code
with the LLM pipeline that produced the result):

- `independent_verify.py` — brute force `f(4)=4` over all `C(24,6)` six-subsets of `S_4`
  (validates the shatter logic end-to-end), then exhaustive branch-and-bound for
  `f(5)=8`, `f(6)=16`, and a seeded exhaustive `f(7)` search. Also recounts every
  witness family and reproduces the published `f(5)=8` example.
- `independent_verify_fast.py` — numpy-vectorized exhaustive search that proves
  `f(7) ≤ 26` directly (no extension lemma): `9,554,802` nodes confirm no six-family of
  `S_7` shatters 27 triples, so with the verified `sh=26` witness, `f(7)=26`.

```
python search/independent_verify.py anchor   # f(4)=4 brute force
python search/independent_verify_fast.py      # exhaustive f(7) ≤ 26 (~hours)
```
