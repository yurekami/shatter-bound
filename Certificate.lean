/-
Self-contained (core Lean 4, no Mathlib) machine-checked certificate for the
lower-bound witnesses of BCC30 Problem 30.14 (Johnson-Wickes).

A permutation of [n] = {0,...,n-1} is encoded as a `List Nat` that is a
rearrangement of `0,1,...,n-1` (its k-th entry is the value in position k).
For a triple {a<b<c}, the induced order under a permutation p is the relative
order of a,b,c by their positions in p; it is one of the 3! = 6 linear orders.
A family of 6 permutations SHATTERS the triple iff the 6 induced orders are
pairwise distinct (equivalently all six linear orders occur).

`shCount n fam` is the number of triples of [n] shattered by `fam`.
Each theorem below is closed by `decide`, so it is checked by the Lean kernel.
Establishing `shCount n fam = k` for an explicit family certifies f(n) >= k,
where f(n) is the maximum shatter count over all 6-permutation families.
-/

namespace ShatterCert

/-- Position (0-based index) of value `v` in permutation word `p`
    (`p.length` if absent, which never happens for the valid families below). -/
def posOf (p : List Nat) (v : Nat) : Nat :=
  p.findIdx (fun x => x == v)

/-- Relative-order code (0..5) of three DISTINCT positions. -/
def cmp3 (pa pb pc : Nat) : Nat :=
  if pa < pb then
    (if pb < pc then 0 else if pa < pc then 1 else 2)
  else
    (if pa < pc then 3 else if pb < pc then 4 else 5)

/-- Induced-order code of triple (a,b,c) under permutation `p`. -/
def code (p : List Nat) (a b c : Nat) : Nat :=
  cmp3 (posOf p a) (posOf p b) (posOf p c)

/-- Does the family shatter the triple (a,b,c)? True iff the six induced-order
    codes are pairwise distinct. -/
def shatters (fam : List (List Nat)) (a b c : Nat) : Bool :=
  let cs := fam.map (fun p => code p a b c)
  -- with |fam| = 6 and codes in {0,…,5}, "all six codes present" ⟺ "pairwise distinct"
  cs.length == 6 && (List.range 6).all (fun k => cs.contains k)

/-- All triples {a<b<c} of [n]. -/
def triplesOf (n : Nat) : List (Nat × Nat × Nat) :=
  (List.range n).flatMap (fun a =>
    (List.range n).flatMap (fun b =>
      (List.range n).map (fun c => (a, b, c))))
  |>.filter (fun t => t.1 < t.2.1 && t.2.1 < t.2.2)

/-- Number of triples of [n] shattered by `fam`. -/
def shCount (n : Nat) (fam : List (List Nat)) : Nat :=
  (triplesOf n).countP (fun t => shatters fam t.1 t.2.1 t.2.2)

/-- Is `p` a valid permutation word of [n]? -/
def isPermOf (n : Nat) (p : List Nat) : Bool :=
  p.length == n && (List.range n).all (fun v => p.contains v)

/-- Is `fam` a family of exactly six valid permutations of [n]? -/
def validFamily (n : Nat) (fam : List (List Nat)) : Bool :=
  fam.length == 6 && fam.all (isPermOf n)

/-! ### The explicit extremal witness families (0-based words) -/

def fam5 : List (List Nat) :=
  [[0,1,2,3,4], [0,3,2,4,1], [2,1,0,4,3], [3,1,4,0,2], [4,1,3,2,0], [4,2,3,0,1]]

def fam6 : List (List Nat) :=
  [[0,1,2,3,4,5], [0,5,3,2,4,1], [2,1,5,0,4,3], [3,5,1,4,0,2], [4,1,3,2,0,5], [4,5,2,3,0,1]]

def fam7 : List (List Nat) :=
  [[0,1,2,3,4,5,6], [0,5,6,3,2,4,1], [2,1,6,4,0,5,3], [3,6,1,5,0,4,2], [4,6,2,3,5,0,1], [5,4,1,3,2,0,6]]

def fam8 : List (List Nat) :=
  [[0,1,2,3,4,5,6,7], [0,6,7,3,4,5,1,2], [3,2,7,1,6,0,5,4], [4,7,2,6,1,5,0,3], [5,1,7,4,3,0,6,2], [5,6,2,4,3,0,1,7]]

def fam9 : List (List Nat) :=
  [[0,1,2,8,3,4,5,6,7], [0,6,7,3,8,4,5,1,2], [3,2,7,1,6,0,5,4,8], [8,4,7,2,6,1,5,0,3], [5,1,7,4,8,3,0,6,2], [5,6,2,4,3,8,0,1,7]]

/-! ### Validity of the families -/

theorem fam5_valid : validFamily 5 fam5 = true := by decide
theorem fam6_valid : validFamily 6 fam6 = true := by decide
theorem fam7_valid : validFamily 7 fam7 = true := by decide
theorem fam8_valid : validFamily 8 fam8 = true := by decide
theorem fam9_valid : validFamily 9 fam9 = true := by decide

/-! ### The shatter counts (each certifies a lower bound f(n) >= value) -/

/-- f(5) >= 8 (matches the published value f(5) = 8). -/
theorem fam5_sh : shCount 5 fam5 = 8 := by decide
/-- f(6) >= 16. -/
theorem fam6_sh : shCount 6 fam6 = 16 := by decide
/-- f(7) >= 26. -/
theorem fam7_sh : shCount 7 fam7 = 26 := by decide
/-- f(8) >= 40. -/
theorem fam8_sh : shCount 8 fam8 = 40 := by decide
/-- f(9) >= 57  (the value driving the upper bound L <= 57/84 = 19/28). -/
theorem fam9_sh : shCount 9 fam9 = 57 := by decide

/-- Sanity check: the published BCC30 example on [5] (converted to 0-based)
    shatters exactly 8 triples. -/
def bccExample : List (List Nat) :=
  [[0,1,2,3,4], [2,4,1,3,0], [3,0,4,1,2], [1,4,0,3,2], [4,2,0,3,1], [3,2,1,0,4]]
theorem bccExample_sh : shCount 5 bccExample = 8 := by decide

end ShatterCert
