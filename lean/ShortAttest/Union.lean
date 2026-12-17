/-
  ShortAttest.Union — all witness sets at once.

  `masks n k` lists every Boolean mask of length `n` with exactly `k` marks, i.e. every set of
  `k` chronological positions among `n` draws.  `cntU` counts the coin sequences for which
  *some* mask in a given family is `Good`.  The union bound and the one-mask bound give the
  main theorem `adaptive_soundness`.
-/
import ShortAttest.Game

namespace ShortAttest

/-- Binomial coefficient by Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

/-- All masks of length `n` with exactly `k` entries equal to `true`. -/
def masks : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _+1 => []
  | n+1, 0 => (masks n 0).map (fun bs => false :: bs)
  | n+1, k+1 => (masks n k).map (fun bs => true :: bs) ++ (masks n (k+1)).map (fun bs => false :: bs)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem masks_length : ∀ n k, (masks n k).length = choose n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k <;> rfl
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [masks, ih 0, choose_zero_right]
    | succ k => simp [masks, choose, ih k, ih (k+1)]

/-- Every listed mask has length `n` and exactly `k` marks. -/
theorem mem_masks : ∀ n k bs, bs ∈ masks n k → bs.length = n ∧ bs.count true = k := by
  intro n
  induction n with
  | zero =>
    intro k bs h
    cases k with
    | zero => simp [masks] at h; subst h; simp
    | succ k => simp [masks] at h
  | succ n ih =>
    intro k bs h
    cases k with
    | zero =>
      simp only [masks, List.mem_map] at h
      obtain ⟨bs', hbs', rfl⟩ := h
      have := ih 0 bs' hbs'
      simp [this.1, this.2]
    | succ k =>
      simp only [masks, List.mem_append, List.mem_map] at h
      rcases h with ⟨bs', hbs', rfl⟩ | ⟨bs', hbs', rfl⟩
      · have := ih k bs' hbs'
        simp [this.1, this.2]
      · have := ih (k+1) bs' hbs'
        simp [this.1, this.2]

/-- Conversely, every mask of length `n` with `k` marks is listed: no witness set is missed. -/
theorem masks_complete : ∀ n k bs, bs.length = n → bs.count true = k → bs ∈ masks n k := by
  intro n
  induction n with
  | zero =>
    intro k bs hl hc
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero hl
    subst hnil
    simp at hc
    subst hc
    simp [masks]
  | succ n ih =>
    intro k bs hl hc
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have hl' : bs.length = n := by simpa using hl
      cases b with
      | false =>
        have hc' : bs.count true = k := by simpa using hc
        cases k with
        | zero =>
          simp only [masks, List.mem_map]
          exact ⟨bs, ih 0 bs hl' hc', rfl⟩
        | succ k =>
          simp only [masks, List.mem_append, List.mem_map]
          exact Or.inr ⟨bs, ih (k+1) bs hl' hc', rfl⟩
      | true =>
        cases k with
        | zero => simp at hc
        | succ k =>
          have hc' : bs.count true = k := by simpa using hc
          simp only [masks, List.mem_append, List.mem_map]
          exact Or.inl ⟨bs, ih k bs hl' hc', rfl⟩

section Union

variable {I X Y : Type} {S : Nat}

open Classical in
/-- Number of coin sequences of length `t` after which *some* state in `ps` is `Good`. -/
noncomputable def cntU (c : I → X → Fin S → Y) (adv : Adv I X S) :
    Nat → List (Draw I X S) → List (List Bool × List (Draw I X S)) → Nat
  | 0, _, ps => if ∃ p ∈ ps, Good c p.2 then 1 else 0
  | t+1, h, ps =>
      sumFin S (fun u => cntU c adv t (nextDraw adv h u :: h) (ps.map (upd (nextDraw adv h u))))

open Classical in
/-- Indicator of a finite disjunction is at most the sum of the indicators. -/
theorem ind_exists_le {α : Type} (P : α → Prop) (ps : List α) :
    (if ∃ p ∈ ps, P p then 1 else 0) ≤ (ps.map (fun p => if P p then 1 else 0)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hp : P p
    · rw [ite_eq_left hp]
      split <;> omega
    · rw [ite_eq_right hp, Nat.zero_add]
      by_cases hex : ∃ q ∈ ps, P q
      · rw [ite_eq_left hex] at ih
        have : ∃ q ∈ p :: ps, P q := by
          obtain ⟨q, hq, hg⟩ := hex
          exact ⟨q, List.mem_cons_of_mem _ hq, hg⟩
        rw [ite_eq_left this]
        exact ih
      · have : ¬ ∃ q ∈ p :: ps, P q := by
          rintro ⟨q, hq, hg⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hp hg
          · exact hex ⟨q, hq', hg⟩
        rw [ite_eq_right this]
        exact Nat.zero_le _

/-- Union bound, in counting form. -/
theorem cntU_le_sum (c : I → X → Fin S → Y) (adv : Adv I X S) :
    ∀ (t : Nat) (h : List (Draw I X S)) (ps : List (List Bool × List (Draw I X S))),
      cntU c adv t h ps ≤ (ps.map (cnt1 c adv t h)).sum := by
  intro t
  induction t with
  | zero =>
    intro h ps
    simp only [cntU, cnt1]
    exact ind_exists_le (fun p => Good c p.2) ps
  | succ t ih =>
    intro h ps
    simp only [cntU, cnt1]
    refine Nat.le_trans (sumFin_le_sumFin (fun u => ih _ _)) ?_
    simp only [List.map_map]
    exact Nat.le_of_eq (sumFin_listSum
      (fun u p => cnt1 c adv t (nextDraw adv h u :: h) (upd (nextDraw adv h u) p)) ps)

/-- **Adaptive soundness (counting form).**

    Play `n` draws against any deterministic adaptive adversary in which every identity draws
    at most once (`valid`; it is required only for the histories that can occur, those of
    length `< n`, so it is satisfiable with exactly `n` identities — see `Sanity.lean`).  Among the `S ^ n` coin sequences, the number for which there exist `k` draws
    that are all compatible mismatches of one common claim is at most
    `choose n k * S ^ (n - (k - D)) * a ^ (k - D)`.

    Dividing by `S ^ n`: the probability is at most `choose n k * (a / S) ^ (k - D)`. -/
theorem adaptive_soundness [DecidableEq Y] (c : I → X → Fin S → Y) (D a n k : Nat)
    (agree : ∀ i x y, x ≠ y → countFin S (fun u => decide (c i x u = c i y u)) ≤ a)
    (freeze : ∀ w : List (Draw I X S), D ≤ w.length → (w.map (·.id)).Nodup →
        ∀ y y', (∀ d ∈ w, Agrees c y d) → (∀ d ∈ w, Agrees c y' d) → y = y')
    (adv : Adv I X S) (valid : ∀ h, h.length < n → (adv h).1 ∉ h.map (·.id)) :
    cntU c adv n [] ((masks n k).map (fun bs => (bs, [])))
      ≤ choose n k * (S ^ (n - (k - D)) * a ^ (k - D)) := by
  refine Nat.le_trans (cntU_le_sum c adv n [] _) ?_
  have hlen : ((masks n k).map (fun bs => ((bs, []) : List Bool × List (Draw I X S)))).length
      = choose n k := by
    simp [masks_length]
  rw [← hlen]
  apply listSum_le_mul
  intro p hp
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hl, hc⟩ := mem_masks n k bs hbs
  have := cnt1_le c D a n agree freeze adv valid n [] bs [] (by simp) hl (by simp) (by simp) (by simp)
  rw [bnd_eq, hl, hc] at this
  simpa using this

/-- The same bound cleared of the division: `#bad * S^(k-D) ≤ choose n k * a^(k-D) * S^n`. -/
theorem adaptive_soundness_prob [DecidableEq Y] (c : I → X → Fin S → Y) (D a n k : Nat)
    (hkn : k ≤ n)
    (agree : ∀ i x y, x ≠ y → countFin S (fun u => decide (c i x u = c i y u)) ≤ a)
    (freeze : ∀ w : List (Draw I X S), D ≤ w.length → (w.map (·.id)).Nodup →
        ∀ y y', (∀ d ∈ w, Agrees c y d) → (∀ d ∈ w, Agrees c y' d) → y = y')
    (adv : Adv I X S) (valid : ∀ h, h.length < n → (adv h).1 ∉ h.map (·.id)) :
    cntU c adv n [] ((masks n k).map (fun bs => (bs, []))) * S ^ (k - D)
      ≤ choose n k * a ^ (k - D) * S ^ n := by
  have h := adaptive_soundness c D a n k agree freeze adv valid
  have e : S ^ (n - (k - D)) * S ^ (k - D) = S ^ n := by
    rw [← Nat.pow_add]
    congr 1
    omega
  calc cntU c adv n [] ((masks n k).map (fun bs => (bs, []))) * S ^ (k - D)
      ≤ choose n k * (S ^ (n - (k - D)) * a ^ (k - D)) * S ^ (k - D) :=
        Nat.mul_le_mul_right _ h
    _ = choose n k * a ^ (k - D) * (S ^ (n - (k - D)) * S ^ (k - D)) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = choose n k * a ^ (k - D) * S ^ n := by rw [e]

end Union

end ShortAttest
