/-
  ShortAttest.Game — the adaptive tag game and its counting bound for one witness mask.

  Model.  There are identities `I`, statements `X`, private coins `Fin S` and tag values `Y`.
  A code `c i x u` is the value that identity `i` authenticates for statement `x` when its
  private coin is `u`; the authenticated tag is the pair `(u, c i x u)`.
  A deterministic adaptive adversary chooses, from the full history of previous draws, which
  identity signs next and on which statement.  Only then is the coin `u` drawn.

  A *mask* is a list of Booleans, one per step, that marks which draws form the witness set.
  `cnt1` counts the coin sequences for which all marked draws are compatible mismatches of one
  common target statement.  The main theorem bounds this count.
-/
import ShortAttest.Basic

namespace ShortAttest

/-- One honest contribution: identity, statement, private coin. -/
structure Draw (I X : Type) (S : Nat) where
  id : I
  inp : X
  coin : Fin S

section Game

variable {I X Y : Type} {S : Nat}

/-- The tag of draw `d` is a tag that identity `d.id` emits on statement `y` with the same coin. -/
def Agrees (c : I → X → Fin S → Y) (y : X) (d : Draw I X S) : Prop :=
  c d.id y d.coin = c d.id d.inp d.coin

/-- `d` is a compatible mismatch for the claim `y`: the signer endorsed something else,
    yet its tag passes the verifier's check for `y`. -/
def Mis (c : I → X → Fin S → Y) (y : X) (d : Draw I X S) : Prop :=
  d.inp ≠ y ∧ Agrees c y d

/-- The marked draws `w` are all compatible mismatches of one common claim. -/
def Good (c : I → X → Fin S → Y) (w : List (Draw I X S)) : Prop :=
  ∃ y, ∀ d ∈ w, Mis c y d

theorem Good.tail {c : I → X → Fin S → Y} {d : Draw I X S} {w : List (Draw I X S)}
    (h : Good c (d :: w)) : Good c w := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, fun e he => hy e (List.mem_cons_of_mem _ he)⟩

/-- A deterministic adaptive adversary: next identity and statement from the history
    (most recent draw first). -/
abbrev Adv (I X : Type) (S : Nat) := List (Draw I X S) → I × X

/-- The draw that results when the adversary's next move meets coin `u`. -/
def nextDraw (adv : Adv I X S) (h : List (Draw I X S)) (u : Fin S) : Draw I X S :=
  ⟨(adv h).1, (adv h).2, u⟩

/-- Consume one mask bit: a marked draw joins the witness list. -/
def upd (d : Draw I X S) : List Bool × List (Draw I X S) → List Bool × List (Draw I X S)
  | ([], w) => ([], w)
  | (b :: bs, w) => (bs, if b then d :: w else w)

open Classical in
/-- Number of coin sequences of length `t`, continuing history `h`, after which the marked
    draws (those already in `p.2` and those the remaining mask `p.1` will mark) are `Good`. -/
noncomputable def cnt1 (c : I → X → Fin S → Y) (adv : Adv I X S) :
    Nat → List (Draw I X S) → List Bool × List (Draw I X S) → Nat
  | 0, _, p => if Good c p.2 then 1 else 0
  | t+1, h, p =>
      sumFin S (fun u => cnt1 c adv t (nextDraw adv h u :: h) (upd (nextDraw adv h u) p))

/-- The bound: a step costs a factor `S` (all coins) unless it is a marked step taken after
    `j = 0` free marks remain, in which case it costs only `a`. -/
def bnd (S a : Nat) : List Bool → Nat → Nat
  | [], _ => 1
  | false :: bs, j => S * bnd S a bs j
  | true :: bs, 0 => a * bnd S a bs 0
  | true :: bs, j+1 => S * bnd S a bs j

/-- If the current witness list has no common claim, no continuation can create one. -/
theorem cnt1_zero (c : I → X → Fin S → Y) (adv : Adv I X S) :
    ∀ (t : Nat) (h : List (Draw I X S)) (bs : List Bool) (w : List (Draw I X S)),
      ¬ Good c w → cnt1 c adv t h (bs, w) = 0 := by
  intro t
  induction t with
  | zero =>
    intro h bs w hw
    simp [cnt1, hw]
  | succ t ih =>
    intro h bs w hw
    simp only [cnt1]
    apply sumFin_eq_zero
    intro u
    cases bs with
    | nil => exact ih _ [] w hw
    | cons b bs =>
      cases b with
      | false => exact ih _ bs w hw
      | true => exact ih _ bs _ (fun hg => hw hg.tail)

/-- **One-mask bound.**  Hypotheses on the code:
    * `agree`: two distinct statements agree on at most `a` coins of any one identity;
    * `freeze`: `D` draws by distinct identities are compatible with at most one statement.
    Hypothesis on the adversary: `valid`, every identity draws at most once.  It is required
    only for histories shorter than the total number of steps `N`, so that it can be met
    when there are exactly `N` identities.
    Conclusion: for every mask, the number of coin sequences that make the marked draws
    compatible mismatches of a common claim is at most `bnd`. -/
theorem cnt1_le [DecidableEq Y] (c : I → X → Fin S → Y) (D a N : Nat)
    (agree : ∀ i x y, x ≠ y → countFin S (fun u => decide (c i x u = c i y u)) ≤ a)
    (freeze : ∀ w : List (Draw I X S), D ≤ w.length → (w.map (·.id)).Nodup →
        ∀ y y', (∀ d ∈ w, Agrees c y d) → (∀ d ∈ w, Agrees c y' d) → y = y')
    (adv : Adv I X S) (valid : ∀ h, h.length < N → (adv h).1 ∉ h.map (·.id)) :
    ∀ (t : Nat) (h : List (Draw I X S)) (bs : List Bool) (w : List (Draw I X S)),
      h.length + t = N → bs.length = t →
      (h.map (·.id)).Nodup → (∀ d ∈ w, d ∈ h) → (w.map (·.id)).Nodup →
      cnt1 c adv t h (bs, w) ≤ bnd S a bs (D - w.length) := by
  intro t
  induction t with
  | zero =>
    intro h bs w _ hlen _ _ _
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [cnt1, bnd]
    split <;> omega
  | succ t ih =>
    intro h bs w hN hlen hh hsub hw
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : bs.length = t := by simpa using hlen
      have hN' : ∀ u, (nextDraw adv h u :: h).length + t = N := by
        intro u; simp only [List.length_cons]; omega
      have hid : ∀ u, (nextDraw adv h u).id ∉ h.map (·.id) := fun _ => valid h (by omega)
      have hh' : ∀ u, ((nextDraw adv h u :: h).map (·.id)).Nodup := by
        intro u
        simp only [List.map_cons, List.nodup_cons]
        exact ⟨hid u, hh⟩
      have hsub' : ∀ u, ∀ d ∈ w, d ∈ nextDraw adv h u :: h :=
        fun u d hd => List.mem_cons_of_mem _ (hsub d hd)
      simp only [cnt1]
      cases b with
      | false =>
        simp only [upd, bnd]
        exact sumFin_le_mul (n := S)
          (f := fun u => cnt1 c adv t (nextDraw adv h u :: h) (bs, w))
          (B := bnd S a bs (D - w.length))
          (fun u => ih _ bs w (hN' u) hlen' (hh' u) (hsub' u) hw)
      | true =>
        have hidw : ∀ u, (nextDraw adv h u).id ∉ w.map (·.id) := by
          intro u hmem
          obtain ⟨d, hd, hde⟩ := List.mem_map.mp hmem
          exact hid u (List.mem_map.mpr ⟨d, hsub d hd, hde⟩)
        have hw' : ∀ u, ((nextDraw adv h u :: w).map (·.id)).Nodup := by
          intro u
          simp only [List.map_cons, List.nodup_cons]
          exact ⟨hidw u, hw⟩
        have hsub'' : ∀ u, ∀ d ∈ nextDraw adv h u :: w, d ∈ nextDraw adv h u :: h := by
          intro u d hd
          rcases List.mem_cons.mp hd with h1 | h1
          · subst h1; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hsub d h1)
        have child : ∀ u, cnt1 c adv t (nextDraw adv h u :: h) (bs, nextDraw adv h u :: w)
            ≤ bnd S a bs (D - (w.length + 1)) := by
          intro u
          have := ih (nextDraw adv h u :: h) bs (nextDraw adv h u :: w) (hN' u) hlen'
            (hh' u) (hsub'' u) (hw' u)
          simpa using this
        simp only [upd, ↓reduceIte]
        by_cases hD : w.length < D
        · -- free marked step: the claim is not yet frozen
          obtain ⟨j, hj⟩ : ∃ j, D - w.length = j + 1 := ⟨D - w.length - 1, by omega⟩
          have hj' : D - (w.length + 1) = j := by omega
          rw [hj]
          simp only [bnd]
          exact sumFin_le_mul (n := S)
            (f := fun u => cnt1 c adv t (nextDraw adv h u :: h) (bs, nextDraw adv h u :: w))
            (B := bnd S a bs j)
            (fun u => by have := child u; rw [hj'] at this; exact this)
        · -- paying marked step: at least `D` marked draws already froze the claim
          have hDle : D ≤ w.length := Nat.le_of_not_lt hD
          have h0 : D - w.length = 0 := by omega
          have h0' : D - (w.length + 1) = 0 := by omega
          rw [h0]
          simp only [bnd]
          have B : ∀ u, cnt1 c adv t (nextDraw adv h u :: h) (bs, nextDraw adv h u :: w)
              ≤ bnd S a bs 0 := fun u => by have := child u; rw [h0'] at this; exact this
          by_cases hg : Good c w
          · obtain ⟨ystar, hy⟩ := hg
            have uniq : ∀ u y, (∀ d ∈ nextDraw adv h u :: w, Mis c y d) → y = ystar := by
              intro u y hyy
              exact freeze w hDle hw y ystar
                (fun d hd => (hyy d (List.mem_cons_of_mem _ hd)).2)
                (fun d hd => (hy d hd).2)
            by_cases hx : (adv h).2 = ystar
            · -- the signer endorses the frozen claim itself: never a mismatch
              have z : ∀ u, cnt1 c adv t (nextDraw adv h u :: h)
                  (bs, nextDraw adv h u :: w) = 0 := by
                intro u
                apply cnt1_zero
                rintro ⟨y, hyy⟩
                have e := uniq u y hyy
                have m : (adv h).2 ≠ y := (hyy (nextDraw adv h u) (List.mem_cons_self ..)).1
                exact m (by rw [e]; exact hx)
              rw [sumFin_eq_zero z]
              exact Nat.zero_le _
            · have hcount := agree (adv h).1 (adv h).2 ystar hx
              have z : ∀ u, decide (c (adv h).1 (adv h).2 u = c (adv h).1 ystar u) = false →
                  cnt1 c adv t (nextDraw adv h u :: h) (bs, nextDraw adv h u :: w) = 0 := by
                intro u hu
                apply cnt1_zero
                rintro ⟨y, hyy⟩
                have e := uniq u y hyy
                have m : c (adv h).1 y u = c (adv h).1 (adv h).2 u :=
                  (hyy (nextDraw adv h u) (List.mem_cons_self ..)).2
                rw [e] at m
                simp [m.symm] at hu
              exact Nat.le_trans
                (sumFin_le_sparse
                  (p := fun u => decide (c (adv h).1 (adv h).2 u = c (adv h).1 ystar u)) z B)
                (Nat.mul_le_mul_right _ hcount)
          · have z : ∀ u, cnt1 c adv t (nextDraw adv h u :: h)
                (bs, nextDraw adv h u :: w) = 0 :=
              fun u => cnt1_zero c adv t _ bs _ (fun hg' => hg hg'.tail)
            rw [sumFin_eq_zero z]
            exact Nat.zero_le _

/-- Closed form of the bound. -/
theorem bnd_eq (S a : Nat) : ∀ (bs : List Bool) (j : Nat),
    bnd S a bs j
      = S ^ (bs.length - (bs.count true - j)) * a ^ (bs.count true - j) := by
  intro bs
  induction bs with
  | nil => intro j; simp [bnd]
  | cons b bs ih =>
    intro j
    have hc : bs.count true ≤ bs.length := List.count_le_length
    cases b with
    | false =>
      simp only [bnd, ih j, List.length_cons, List.count_cons, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero, beq_iff_eq]
      have e : bs.length + 1 - (bs.count true - j) = (bs.length - (bs.count true - j)) + 1 := by
        omega
      rw [e, Nat.pow_succ]
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    | true =>
      cases j with
      | zero =>
        simp only [bnd, ih 0, List.length_cons, List.count_cons, beq_self_eq_true,
          ↓reduceIte, Nat.sub_zero]
        have e : bs.length + 1 - (bs.count true + 1) = bs.length - bs.count true := by omega
        rw [e, Nat.pow_succ]
        simp only [Nat.mul_assoc, Nat.mul_comm]
      | succ j =>
        simp only [bnd, ih j, List.length_cons, List.count_cons, beq_self_eq_true,
          ↓reduceIte]
        have e1 : bs.count true + 1 - (j + 1) = bs.count true - j := by omega
        have e2 : bs.length + 1 - (bs.count true - j) = (bs.length - (bs.count true - j)) + 1 := by
          omega
        rw [e1, e2, Nat.pow_succ]
        simp only [Nat.mul_comm, Nat.mul_left_comm]

end Game

end ShortAttest
