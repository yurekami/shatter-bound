/-
BCC30 Problem 30.14 (Johnson–Wickes): an improved upper bound on the shattering
limit  L = lim_n f(n) / C(n,3)  for triples shattered by six permutations.

Mathlib layer.
  * The matching LOWER bounds (f 7 ≥ 26, f 9 ≥ 57) are proved here from explicit
    families, and — encoded independently in `Certificate.lean` — with ZERO axioms.
  * Lemma 1 (restriction / monotonicity) `(n-3)·f n ≤ n·f (n-1)` is threaded as an
    explicit hypothesis `Monotonicity`; from it, the ratio is antitone.
  * The UPPER bound `f 9 ≤ 57` comes from an exhaustive computer search NOT
    formalized here; it enters only as an explicit hypothesis, so the final
    theorems are unconditionally true as stated.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace ShatterBound

/-- A permutation `σ : Equiv.Perm (Fin n)` is read as value ↦ position. -/
abbrev Family (n : ℕ) := Fin 6 → Equiv.Perm (Fin n)

/-- Relative-order code (0..5) of three distinct positions (cf. `Certificate.cmp3`). -/
def cmp3 (pa pb pc : ℕ) : ℕ :=
  if pa < pb then (if pb < pc then 0 else if pa < pc then 1 else 2)
  else (if pa < pc then 3 else if pb < pc then 4 else 5)

def code {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b c : Fin n) : ℕ :=
  cmp3 (σ a).val (σ b).val (σ c).val

/-- Boolean shatter test: the six induced-order codes on (a,b,c) hit all of 0..5. -/
def shattersB {n : ℕ} (F : Family n) (a b c : Fin n) : Bool :=
  let cs := (List.finRange 6).map (fun i => code (F i) a b c)
  (List.range 6).all (fun k => cs.contains k)

def sortedTriples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)

/-- Number of triples of `[n]` shattered by the family `F`. -/
def shCount {n : ℕ} (F : Family n) : ℕ :=
  ((sortedTriples n).filter (fun t => shattersB F t.1 t.2.1 t.2.2 = true)).card

/-- `f n`: max triples of `[n]` shattered by any six-permutation family. -/
def f (n : ℕ) : ℕ := Finset.univ.sup (fun F : Family n => shCount F)

theorem shCount_le_f {n : ℕ} (F : Family n) : shCount F ≤ f n :=
  Finset.le_sup (Finset.mem_univ F)

/-! ### Explicit witness families (value↦position table, and its inverse) -/

/-- Build a permutation from an explicit map and its explicit inverse. -/
def mkPerm {n : ℕ} (toF invF : Fin n → Fin n)
    (h1 : Function.LeftInverse invF toF := by decide)
    (h2 : Function.RightInverse invF toF := by decide) : Equiv.Perm (Fin n) :=
  ⟨toF, invF, h1, h2⟩

/-- The `f 7 = 26` extremal family (0-based; from `Certificate.fam7`). -/
def fam7P : Family 7 :=
  ![ (mkPerm ![0,1,2,3,4,5,6] ![0,1,2,3,4,5,6]),
     (mkPerm ![0,6,4,3,5,1,2] ![0,5,6,3,2,4,1]),
     (mkPerm ![4,1,0,6,3,5,2] ![2,1,6,4,0,5,3]),
     (mkPerm ![4,2,6,0,5,3,1] ![3,6,1,5,0,4,2]),
     (mkPerm ![5,6,2,3,0,4,1] ![4,6,2,3,5,0,1]),
     (mkPerm ![5,2,4,3,1,0,6] ![5,4,1,3,2,0,6]) ]

/-- The `f 9 = 57` extremal family (0-based; from `Certificate.fam9`). -/
def fam9P : Family 9 :=
  ![ (mkPerm ![0,1,2,4,5,6,7,8,3] ![0,1,2,8,3,4,5,6,7]),
     (mkPerm ![0,7,8,3,5,6,1,2,4] ![0,6,7,3,8,4,5,1,2]),
     (mkPerm ![5,3,1,0,7,6,4,2,8] ![3,2,7,1,6,0,5,4,8]),
     (mkPerm ![7,5,3,8,1,6,4,2,0] ![8,4,7,2,6,1,5,0,3]),
     (mkPerm ![6,1,8,5,3,0,7,2,4] ![5,1,7,4,8,3,0,6,2]),
     (mkPerm ![6,7,2,4,3,0,1,8,5] ![5,6,2,4,3,8,0,1,7]) ]

/-- `f 7 ≥ 26` (the explicit family shatters 26 triples). -/
theorem f7_ge : 26 ≤ f 7 := by
  have h : shCount fam7P = 26 := by native_decide
  calc (26 : ℕ) = shCount fam7P := h.symm
    _ ≤ f 7 := shCount_le_f fam7P

/-- `f 9 ≥ 57` (drives the upper bound `L ≤ 57/84 = 19/28`). -/
theorem f9_ge : 57 ≤ f 9 := by
  have h : shCount fam9P = 57 := by native_decide
  calc (57 : ℕ) = shCount fam9P := h.symm
    _ ≤ f 9 := shCount_le_f fam9P

/-! ### The ratio, its limit, and Lemma 1 -/

noncomputable def C3 (n : ℕ) : ℝ := (n.choose 3 : ℝ)
noncomputable def Fr (n : ℕ) : ℝ := (f n : ℝ) / C3 n
noncomputable def L : ℝ := ⨅ n, Fr n

theorem C3_pos {n : ℕ} (hn : 3 ≤ n) : 0 < C3 n := by
  have : 0 < n.choose 3 := Nat.choose_pos hn
  simpa [C3] using (by exact_mod_cast this : (0 : ℝ) < (n.choose 3 : ℝ))

theorem Fr_nonneg (n : ℕ) : 0 ≤ Fr n := by
  unfold Fr C3; positivity

theorem bddBelow_Fr : BddBelow (Set.range Fr) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact Fr_nonneg n⟩

theorem L_le_Fr (n : ℕ) : L ≤ Fr n := ciInf_le bddBelow_Fr n

/-- **Lemma 1 (restriction / monotonicity)** as an explicit hypothesis. -/
def Monotonicity : Prop := ∀ n : ℕ, 4 ≤ n → (n - 3) * f n ≤ n * f (n - 1)

/-- Key `Nat.choose` identity: `(k+1)·C(k,3) = (k-2)·C(k+1,3)` for `k ≥ 3`. -/
theorem choose_step_id {k : ℕ} (hk : 3 ≤ k) :
    (k + 1) * Nat.choose k 3 = (k - 2) * Nat.choose (k + 1) 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have A := Nat.succ_mul_choose_eq (m + 3) 2   -- (m+4)*C(m+3,2) = C(m+4,3)*3
  have B := Nat.choose_succ_right_eq (m + 3) 2 -- C(m+3,3)*3 = C(m+3,2)*(m+3-2)
  simp only [Nat.succ_eq_add_one] at A B
  -- cancel the common factor 3
  have h3 : (0 : ℕ) < 3 := by norm_num
  apply Nat.eq_of_mul_eq_mul_left h3
  have e1 : (m + 3 - 2) = (m + 1) := by omega
  have e2 : (m + 3 + 1) = (m + 4) := by omega
  calc 3 * ((m + 3 + 1) * Nat.choose (m + 3) 3)
        = (m + 3 + 1) * (Nat.choose (m + 3) 3 * 3) := by ring
    _ = (m + 3 + 1) * (Nat.choose (m + 3) 2 * (m + 3 - 2)) := by rw [B]
    _ = ((m + 3 + 1) * Nat.choose (m + 3) 2) * (m + 3 - 2) := by ring
    _ = (Nat.choose (m + 3 + 1) 3 * 3) * (m + 3 - 2) := by rw [A]
    _ = 3 * ((m + 3 - 2) * Nat.choose (m + 3 + 1) 3) := by ring

/-- From Lemma 1, the ratio is antitone: `Fr (k+1) ≤ Fr k` for `k ≥ 4`. -/
theorem Fr_step (mono : Monotonicity) {k : ℕ} (hk : 4 ≤ k) : Fr (k + 1) ≤ Fr k := by
  have hmono := mono (k + 1) (by omega)
  have hsub : (k + 1 - 3) = (k - 2) := by omega
  have hsub2 : (k + 1 - 1) = k := by omega
  rw [hsub, hsub2] at hmono
  -- cast to ℝ
  have hmonoR : ((k - 2 : ℕ) : ℝ) * (f (k + 1) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (f k : ℝ) := by
    exact_mod_cast hmono
  have hid := choose_step_id (show 3 ≤ k by omega)
  have hidR : ((k + 1 : ℕ) : ℝ) * (Nat.choose k 3 : ℝ)
      = ((k - 2 : ℕ) : ℝ) * (Nat.choose (k + 1) 3 : ℝ) := by exact_mod_cast hid
  have hCk : 0 < C3 k := C3_pos (by omega)
  have hCk1 : 0 < C3 (k + 1) := C3_pos (by omega)
  have hk2R : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := by
    have : 2 ≤ k := by omega
    have : (0 : ℕ) < k - 2 := by omega
    exact_mod_cast this
  -- reduce to cross-multiplied inequality
  rw [Fr, Fr, div_le_div_iff₀ hCk1 hCk]
  -- goal: ↑(f (k+1)) * C3 k ≤ ↑(f k) * C3 (k+1)
  have hchoose : ((k + 1 : ℕ) : ℝ) * C3 k = ((k - 2 : ℕ) : ℝ) * C3 (k + 1) := by
    simp only [C3]; exact hidR
  have key : ((k - 2 : ℕ) : ℝ) * ((f (k + 1) : ℝ) * C3 k)
      ≤ ((k - 2 : ℕ) : ℝ) * ((f k : ℝ) * C3 (k + 1)) :=
    calc ((k - 2 : ℕ) : ℝ) * ((f (k + 1) : ℝ) * C3 k)
        = (((k - 2 : ℕ) : ℝ) * (f (k + 1) : ℝ)) * C3 k := by ring
      _ ≤ (((k + 1 : ℕ) : ℝ) * (f k : ℝ)) * C3 k :=
            mul_le_mul_of_nonneg_right hmonoR (le_of_lt hCk)
      _ = (f k : ℝ) * (((k + 1 : ℕ) : ℝ) * C3 k) := by ring
      _ = (f k : ℝ) * (((k - 2 : ℕ) : ℝ) * C3 (k + 1)) := by rw [hchoose]
      _ = ((k - 2 : ℕ) : ℝ) * ((f k : ℝ) * C3 (k + 1)) := by ring
  exact le_of_mul_le_mul_left key hk2R

/-- **Main theorem.** Under Lemma 1 and the exhaustive fact `f 9 ≤ 57`, the ratio
    is `≤ 19/28` for every `n ≥ 9` — i.e. the limit is `≤ 19/28`. -/
theorem Fr_le_of_mono (mono : Monotonicity) (h9 : f 9 ≤ 57) :
    ∀ m, 9 ≤ m → Fr m ≤ 19 / 28 := by
  have hfe : f 9 = 57 := le_antisymm h9 f9_ge
  have hbase : Fr 9 = 19 / 28 := by
    unfold Fr C3; rw [hfe]
    norm_num [show (9 : ℕ).choose 3 = 84 from by decide]
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rw [hbase]
  | succ k hk ih => exact le_trans (Fr_step mono (by omega)) ih

/-- `Fr 9 = 19/28`, using `f 9 = 57` (lower bound proved, upper bound hypothesized). -/
theorem Fr9_eq (h9 : f 9 ≤ 57) : Fr 9 = 19 / 28 := by
  have hfe : f 9 = 57 := le_antisymm h9 f9_ge
  unfold Fr C3; rw [hfe]; norm_num [show (9 : ℕ).choose 3 = 84 from by decide]

/-- The infimum `L` is `≤ 19/28` (uses only the exhaustive upper bound). -/
theorem L_le_19_28 (h9 : f 9 ≤ 57) : L ≤ 19 / 28 := by
  rw [← Fr9_eq h9]; exact L_le_Fr 9

/-- `19/28 < 47/60`: the bound strictly improves the recorded value. -/
theorem improves : (19 : ℝ) / 28 < 47 / 60 := by norm_num

/-- Bound-improving value, independent of the tower: `f 7 = 26` already gives
    `L ≤ 26/35 < 47/60`. -/
theorem L_le_26_35 (h7 : f 7 ≤ 26) : L ≤ 26 / 35 := by
  have hfe : f 7 = 26 := le_antisymm h7 f7_ge
  have : Fr 7 = 26 / 35 := by
    unfold Fr C3; rw [hfe]; norm_num [show (7 : ℕ).choose 3 = 35 from by decide]
  rw [← this]; exact L_le_Fr 7

end ShatterBound
