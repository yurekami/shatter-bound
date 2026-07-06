import ShatterBound
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
open ShatterBound

namespace ShatterBound

/-- `cmp3` depends only on the three pairwise `<` relations, so any relabeling of
    the positions that preserves those relations (e.g. a strictly monotone map)
    leaves the order code unchanged. -/
theorem cmp3_congr {pa pb pc qa qb qc : ℕ}
    (h1 : (pa < pb) ↔ (qa < qb))
    (h2 : (pa < pc) ↔ (qa < qc))
    (h3 : (pb < pc) ↔ (qb < qc)) :
    cmp3 pa pb pc = cmp3 qa qb qc := by
  simp only [cmp3, ← h1, ← h2, ← h3]

/-! ### Piece 2 — the double-count identity -/

/-- Sorted triples of `[n]` shattered by `F`. -/
def shattered {n : ℕ} (F : Family n) : Finset (Fin n × Fin n × Fin n) :=
  (sortedTriples n).filter (fun t => shattersB F t.1 t.2.1 t.2.2 = true)

theorem shattered_card {n : ℕ} (F : Family n) : (shattered F).card = shCount F := rfl

/-- The three values of a triple, as a finset. -/
def avoidSet {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n) := {t.1, t.2.1, t.2.2}

/-- Triples shattered by `F` that avoid the value `x`. -/
def shCountAvoiding {n : ℕ} (F : Family n) (x : Fin n) : ℕ :=
  ((shattered F).filter (fun t => x ∉ avoidSet t)).card

theorem mem_sortedTriples {n : ℕ} {t : Fin n × Fin n × Fin n} :
    t ∈ sortedTriples n ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  simp [sortedTriples]

/-- A sorted triple has three distinct entries, so its value-set has card 3. -/
theorem avoidSet_card {n : ℕ} {t : Fin n × Fin n × Fin n} (ht : t ∈ sortedTriples n) :
    (avoidSet t).card = 3 := by
  obtain ⟨h12, h23⟩ := mem_sortedTriples.mp ht
  have h13 : t.1 < t.2.2 := lt_trans h12 h23
  simp only [avoidSet]
  rw [Finset.card_insert_of_notMem (by simp; exact ⟨ne_of_lt h12, ne_of_lt h13⟩),
      Finset.card_insert_of_notMem (by simp; exact ne_of_lt h23), Finset.card_singleton]

/-- `#{x : x ∉ T} = n - 3` for a sorted triple `T`. -/
theorem count_avoiding {n : ℕ} {t : Fin n × Fin n × Fin n} (ht : t ∈ sortedTriples n) :
    (Finset.univ.filter (fun x : Fin n => x ∉ avoidSet t)).card = n - 3 := by
  have : (Finset.univ.filter (fun x : Fin n => x ∉ avoidSet t)) = (avoidSet t)ᶜ := by
    ext x; simp [Finset.mem_compl]
  rw [this, Finset.card_compl, avoidSet_card ht, Fintype.card_fin]

/-- **Double-count identity.** `Σ_x shCountAvoiding F x = (n-3) · shCount F`. -/
theorem sum_shCountAvoiding {n : ℕ} (F : Family n) :
    ∑ x : Fin n, shCountAvoiding F x = (n - 3) * shCount F := by
  unfold shCountAvoiding
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ t ∈ shattered F,
      (∑ x : Fin n, if x ∉ avoidSet t then 1 else 0) = n - 3 := by
    intro t ht
    have htst : t ∈ sortedTriples n := Finset.mem_of_mem_filter t ht
    rw [← Finset.card_filter]
    exact count_avoiding htst
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, shattered_card, smul_eq_mul,
      Nat.mul_comm]

/-! ### Piece 3 — the restriction construction -/

open Function

variable {m : ℕ} [NeZero m]

/-- Every non-`x` value maps (under `F i`) into the range of `(F i x).succAbove`. -/
theorem exists_succAbove (F : Family (m + 1)) (x : Fin (m + 1)) (i : Fin 6) (a : Fin m) :
    ∃ y, (F i x).succAbove y = F i (x.succAbove a) := by
  have hne : F i (x.succAbove a) ≠ F i x := fun h => Fin.succAbove_ne x a ((F i).injective h)
  have hmem : F i (x.succAbove a) ∈ Set.range ((F i x).succAbove) := by
    rw [Fin.range_succAbove]; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact hne
  exact hmem

/-- The restriction of a family on `[m+1]` obtained by deleting the value `x`.
    Noncomputable (we only reason about it). -/
noncomputable def restrict (F : Family (m + 1)) (x : Fin (m + 1)) : Family m :=
  fun i => Equiv.ofBijective
    (fun a => invFun ((F i x).succAbove) (F i (x.succAbove a)))
    (by
      have hinj : Injective
          (fun a : Fin m => invFun ((F i x).succAbove) (F i (x.succAbove a))) := by
        intro a b hab
        have ha := invFun_eq (exists_succAbove F x i a)
        have hb := invFun_eq (exists_succAbove F x i b)
        have hcong := congrArg ((F i x).succAbove) hab
        rw [ha, hb] at hcong
        exact Fin.succAbove_right_injective ((F i).injective hcong)
      exact Finite.injective_iff_bijective.mp hinj)

theorem restrict_apply (F : Family (m + 1)) (x : Fin (m + 1)) (i : Fin 6) (a : Fin m) :
    restrict F x i a = invFun ((F i x).succAbove) (F i (x.succAbove a)) := rfl

/-- Order preservation: the restricted permutation reproduces the relative order of
    positions of the `succAbove`-relabeled values. -/
theorem restrict_lt_iff (F : Family (m + 1)) (x : Fin (m + 1)) (i : Fin 6) (a b : Fin m) :
    restrict F x i a < restrict F x i b ↔ F i (x.succAbove a) < F i (x.succAbove b) := by
  rw [restrict_apply, restrict_apply, ← Fin.succAbove_lt_succAbove_iff (p := F i x),
      invFun_eq (exists_succAbove F x i a), invFun_eq (exists_succAbove F x i b)]

/-- Shattering-code preservation under restriction. -/
theorem code_restrict (F : Family (m + 1)) (x : Fin (m + 1)) (i : Fin 6) (a b c : Fin m) :
    code (restrict F x i) a b c
      = code (F i) (x.succAbove a) (x.succAbove b) (x.succAbove c) := by
  apply cmp3_congr
  · exact restrict_lt_iff F x i a b
  · exact restrict_lt_iff F x i a c
  · exact restrict_lt_iff F x i b c

/-- The shatter test is preserved under restriction (via the code equation). -/
theorem shattersB_restrict (F : Family (m + 1)) (x : Fin (m + 1)) (a b c : Fin m) :
    shattersB (restrict F x) a b c
      = shattersB F (x.succAbove a) (x.succAbove b) (x.succAbove c) := by
  have hcs : (List.finRange 6).map (fun i => code (restrict F x i) a b c)
      = (List.finRange 6).map
          (fun i => code (F i) (x.succAbove a) (x.succAbove b) (x.succAbove c)) :=
    List.map_congr_left (fun i _ => code_restrict F x i a b c)
  simp only [shattersB, hcs]

/-- Any value `≠ x` is `x.succAbove` of something. -/
theorem exists_eq_succAbove {x q : Fin (m + 1)} (h : q ≠ x) : ∃ a, x.succAbove a = q := by
  have hmem : q ∈ Set.range (x.succAbove) := by
    rw [Fin.range_succAbove]; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact h
  exact Set.mem_range.mp hmem

/-- **The restriction bijection.** The triples of `[m+1]` avoiding `x` shattered by
    `F` correspond, via `x.succAbove`, to the triples of `[m]` shattered by the
    restricted family. -/
theorem shCount_restrict_eq (F : Family (m + 1)) (x : Fin (m + 1)) :
    shCount (restrict F x) = shCountAvoiding F x := by
  unfold shCountAvoiding
  rw [← shattered_card (restrict F x)]
  refine Finset.card_bij
    (fun t _ => (x.succAbove t.1, x.succAbove t.2.1, x.succAbove t.2.2)) ?_ ?_ ?_
  · -- maps into the target
    intro t ht
    rw [shattered, Finset.mem_filter, mem_sortedTriples] at ht
    obtain ⟨⟨h12, h23⟩, hsh⟩ := ht
    rw [Finset.mem_filter, shattered, Finset.mem_filter, mem_sortedTriples]
    refine ⟨⟨⟨Fin.strictMono_succAbove x h12, Fin.strictMono_succAbove x h23⟩, ?_⟩, ?_⟩
    · rw [← shattersB_restrict]; exact hsh
    · simp only [avoidSet, Finset.mem_insert, Finset.mem_singleton]
      push_neg
      exact ⟨(Fin.succAbove_ne x t.1).symm, (Fin.succAbove_ne x t.2.1).symm,
             (Fin.succAbove_ne x t.2.2).symm⟩
  · -- injective
    intro t1 _ t2 _ heq
    obtain ⟨a1, b1, c1⟩ := t1
    obtain ⟨a2, b2, c2⟩ := t2
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨Fin.succAbove_right_injective heq.1, Fin.succAbove_right_injective heq.2.1,
           Fin.succAbove_right_injective heq.2.2⟩
  · -- surjective
    intro t' ht'
    rw [Finset.mem_filter, shattered, Finset.mem_filter, mem_sortedTriples] at ht'
    obtain ⟨⟨⟨h12, h23⟩, hsh'⟩, havoid⟩ := ht'
    simp only [avoidSet, Finset.mem_insert, Finset.mem_singleton] at havoid
    push_neg at havoid
    obtain ⟨hx1, hx2, hx3⟩ := havoid
    obtain ⟨a1, ha1⟩ := exists_eq_succAbove (Ne.symm hx1)
    obtain ⟨a2, ha2⟩ := exists_eq_succAbove (Ne.symm hx2)
    obtain ⟨a3, ha3⟩ := exists_eq_succAbove (Ne.symm hx3)
    refine ⟨(a1, a2, a3), ?_, ?_⟩
    · rw [shattered, Finset.mem_filter, mem_sortedTriples]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← Fin.succAbove_lt_succAbove_iff (p := x), ha1, ha2]; exact h12
      · rw [← Fin.succAbove_lt_succAbove_iff (p := x), ha2, ha3]; exact h23
      · rw [shattersB_restrict, ha1, ha2, ha3]; exact hsh'
    · simp only [ha1, ha2, ha3]

/-- Each restriction shatters at most `f (m)` triples. -/
theorem shCountAvoiding_le (F : Family (m + 1)) (x : Fin (m + 1)) :
    shCountAvoiding F x ≤ f m := by
  rw [← shCount_restrict_eq]; exact shCount_le_f (restrict F x)

/-! ### Piece 4 — assembling Lemma 1 and discharging the hypothesis -/

/-- **Lemma 1 (restriction bound), fully proved.** For `n ≥ 4`,
    `(n-3) · f n ≤ n · f (n-1)`. -/
theorem restriction_bound {n : ℕ} (hn : 4 ≤ n) : (n - 3) * f n ≤ n * f (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨F₀, -, hF₀⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ : Finset (Family (m + 1)))
      Finset.univ_nonempty shCount
  have hstep : (m + 1 - 1) = m := by omega
  calc (m + 1 - 3) * f (m + 1)
      = (m + 1 - 3) * shCount F₀ := by rw [← hF₀]; rfl
    _ = ∑ x : Fin (m + 1), shCountAvoiding F₀ x := (sum_shCountAvoiding F₀).symm
    _ ≤ ∑ _x : Fin (m + 1), f m :=
          Finset.sum_le_sum (fun x _ => shCountAvoiding_le F₀ x)
    _ = (m + 1) * f m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = (m + 1) * f (m + 1 - 1) := by rw [hstep]

/-- The monotonicity hypothesis of `ShatterBound` is a theorem. -/
theorem monotonicity_holds : Monotonicity := fun _ hn => restriction_bound hn

/-- **Main theorem, now unconditional in Lemma 1.** Given only the exhaustive
    upper bound `f 9 ≤ 57`, the ratio is `≤ 19/28` for every `n ≥ 9`. -/
theorem Fr_le (h9 : f 9 ≤ 57) : ∀ m, 9 ≤ m → Fr m ≤ 19 / 28 :=
  Fr_le_of_mono monotonicity_holds h9

/-- `Fr (k+1) ≤ Fr k` for `k ≥ 4`, now unconditional. -/
theorem Fr_antitone {k : ℕ} (hk : 4 ≤ k) : Fr (k + 1) ≤ Fr k :=
  Fr_step monotonicity_holds hk

end ShatterBound
