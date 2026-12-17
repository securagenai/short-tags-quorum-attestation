/-
  ShortAttest.Poly — the Reed–Solomon (polynomial evaluation) instance.

  Over any commutative ring without zero divisors, a coefficient list of length at most `D`
  that vanishes at `D` pairwise distinct points is the zero list (`roots_zero`).
  Consequently the evaluation code satisfies the two hypotheses of `adaptive_soundness`
  with `a = D - 1`, which gives `rs_adaptive_soundness`.

  The ring structure is Lean core's `Lean.Grind.CommRing`; ring identities are closed by
  the `grind` tactic.  No Mathlib.
-/
import ShortAttest.Union

namespace ShortAttest

open Lean Grind

section Poly

variable {F : Type} [CommRing F]

/-- Horner evaluation of a coefficient list (constant term first). -/
def eval : List F → F → F
  | [], _ => 0
  | c :: cs, b => c + b * eval cs b

/-- Synthetic division by `X - a`: quotient coefficients and remainder. -/
def divX (a : F) : List F → List F × F
  | [] => ([], 0)
  | [c] => ([], c)
  | c :: c' :: cs => ((divX a (c' :: cs)).2 :: (divX a (c' :: cs)).1, c + a * (divX a (c' :: cs)).2)

theorem divX_length (a : F) : ∀ p : List F, (divX a p).1.length = p.length - 1 := by
  intro p
  induction p with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons c' cs' =>
      simp only [divX, List.length_cons] at ih ⊢
      omega

/-- `p(b) = (b - a) · q(b) + r`. -/
theorem divX_eval (a b : F) : ∀ p : List F,
    eval p b = (b - a) * eval (divX a p).1 b + (divX a p).2 := by
  intro p
  induction p with
  | nil => simp only [divX, eval]; grind
  | cons c cs ih =>
    cases cs with
    | nil => simp only [divX, eval]; grind
    | cons c' cs' =>
      simp only [divX, eval] at ih ⊢
      grind

/-- If quotient and remainder vanish, so does the dividend. -/
theorem divX_zero (a : F) : ∀ p : List F,
    (∀ c ∈ (divX a p).1, c = 0) → (divX a p).2 = 0 → ∀ c ∈ p, c = 0 := by
  intro p
  induction p with
  | nil => intro _ _ c hc; simp at hc
  | cons c cs ih =>
    cases cs with
    | nil =>
      intro _ hr x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact hr
    | cons c' cs' =>
      intro hq hr x hx
      simp only [divX] at hq hr
      have hr' : (divX a (c' :: cs')).2 = 0 := hq _ (List.mem_cons_self ..)
      have hq' : ∀ e ∈ (divX a (c' :: cs')).1, e = 0 :=
        fun e he => hq e (List.mem_cons_of_mem _ he)
      have htail := ih hq' hr'
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [hr'] at hr; grind
      · exact htail x hx'

/-- **Root bound.**  A coefficient list no longer than a list of pairwise distinct roots
    is identically zero. -/
theorem roots_zero (nzd : ∀ x y : F, x * y = 0 → x = 0 ∨ y = 0) :
    ∀ (pts p : List F), p.length ≤ pts.length → pts.Pairwise (· ≠ ·) →
      (∀ b ∈ pts, eval p b = 0) → ∀ c ∈ p, c = 0 := by
  intro pts
  induction pts with
  | nil =>
    intro p hl _ _ c hc
    have : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    simp at hc
  | cons a pts ih =>
    intro p hl hpw hroots
    rw [List.pairwise_cons] at hpw
    obtain ⟨hne, hpw'⟩ := hpw
    have hra : (divX a p).2 = 0 := by
      have h1 := divX_eval a a p
      have h2 := hroots a (List.mem_cons_self ..)
      grind
    have hq : ∀ b ∈ pts, eval (divX a p).1 b = 0 := by
      intro b hb
      have h1 := divX_eval a b p
      have h2 := hroots b (List.mem_cons_of_mem _ hb)
      have h3 : (b - a) * eval (divX a p).1 b = 0 := by grind
      rcases nzd _ _ h3 with h4 | h4
      · exact absurd (show a = b by grind) (hne b hb)
      · exact h4
    have hlen : (divX a p).1.length ≤ pts.length := by
      rw [divX_length]
      simp only [List.length_cons] at hl
      omega
    exact divX_zero a p (ih _ hlen hpw' hq) hra

theorem eval_sub (b : F) : ∀ p q : List F, p.length = q.length →
    eval (List.zipWith (· - ·) p q) b = eval p b - eval q b := by
  intro p
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => simp only [List.zipWith, eval]; grind
    | cons _ _ => simp at h
  | cons x p ih =>
    intro q h
    cases q with
    | nil => simp at h
    | cons y q =>
      have h' : p.length = q.length := by simpa using h
      have := ih q h'
      simp only [List.zipWith, eval]
      grind

theorem eq_of_sub_zero : ∀ p q : List F, p.length = q.length →
    (∀ c ∈ List.zipWith (· - ·) p q, c = 0) → p = q := by
  intro p
  induction p with
  | nil =>
    intro q h _
    cases q with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x p ih =>
    intro q h hz
    cases q with
    | nil => simp at h
    | cons y q =>
      have h' : p.length = q.length := by simpa using h
      simp only [List.zipWith] at hz
      have hxy : x - y = 0 := hz _ (List.mem_cons_self ..)
      have htl := ih q h' (fun c hc => hz c (List.mem_cons_of_mem _ hc))
      have : x = y := by grind
      rw [this, htl]

/-- Two distinct coefficient lists of length `D` agree on fewer than `D` distinct points. -/
theorem agree_points (nzd : ∀ x y : F, x * y = 0 → x = 0 ∨ y = 0) (D : Nat)
    (p q : List F) (hp : p.length = D) (hq : q.length = D) (hne : p ≠ q)
    (pts : List F) (hpw : pts.Pairwise (· ≠ ·)) (hag : ∀ b ∈ pts, eval p b = eval q b) :
    pts.length < D := by
  apply Nat.lt_of_not_le
  intro hle
  have hlen : (List.zipWith (· - ·) p q).length ≤ pts.length := by
    simp only [List.length_zipWith, hp, hq, Nat.min_self]
    exact hle
  have hz := roots_zero nzd pts (List.zipWith (· - ·) p q) hlen hpw (by
    intro b hb
    rw [eval_sub b p q (hp.trans hq.symm), hag b hb]
    grind)
  exact hne (eq_of_sub_zero p q (hp.trans hq.symm) hz)

end Poly

/-- The coins `u : Fin n` with `p u = true`, as a list. -/
def listFin : (n : Nat) → (Fin n → Bool) → List (Fin n)
  | 0, _ => []
  | n+1, p => (if p 0 then [0] else []) ++ (listFin n (fun i => p i.succ)).map Fin.succ

theorem listFin_length : ∀ (n : Nat) (p : Fin n → Bool), (listFin n p).length = countFin n p := by
  intro n
  induction n with
  | zero => intro p; rfl
  | succ n ih =>
    intro p
    have := ih (fun i => p i.succ)
    unfold countFin at this ⊢
    simp only [listFin, sumFin, List.length_append, List.length_map, this]
    cases p 0 <;> simp

theorem listFin_mem : ∀ (n : Nat) (p : Fin n → Bool) (u : Fin n), u ∈ listFin n p → p u = true := by
  intro n
  induction n with
  | zero => intro p u h; simp [listFin] at h
  | succ n ih =>
    intro p u h
    simp only [listFin, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨v, hv, rfl⟩
    · cases hp : p 0 with
      | false => simp [hp] at h
      | true => simp [hp] at h; subst h; exact hp
    · exact ih _ v hv

theorem listFin_nodup : ∀ (n : Nat) (p : Fin n → Bool), (listFin n p).Pairwise (· ≠ ·) := by
  intro n
  induction n with
  | zero => intro p; simp [listFin]
  | succ n ih =>
    intro p
    simp only [listFin]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · cases p 0 <;> simp
    · rw [List.pairwise_map]
      exact (ih _).imp (fun h e => h (Fin.succ_inj.mp e))
    · intro a ha b hb
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
      have : a = 0 := by
        cases hp : p 0 with
        | false => simp [hp] at ha
        | true => simpa [hp] using ha
      subst this
      exact fun e => Fin.succ_ne_zero v e.symm

section RS

variable {F I X : Type} [CommRing F] [DecidableEq F] {S : Nat}

/-- *(agree)* for polynomial evaluation: two distinct statements agree on at most `D - 1`
    coins of any one identity. -/
theorem rs_agree
    (nzd : ∀ x y : F, x * y = 0 → x = 0 ∨ y = 0)
    (D : Nat) (enc : X → List F) (enc_len : ∀ x, (enc x).length = D)
    (enc_inj : ∀ x y, enc x = enc y → x = y)
    (pt : I → Fin S → F) (pt_inj : ∀ i j u v, pt i u = pt j v → i = j ∧ u = v) :
    ∀ i x y, x ≠ y →
      countFin S (fun u => decide (eval (enc x) (pt i u) = eval (enc y) (pt i u))) ≤ D - 1 := by
  intro i x y hxy
  have hne : enc x ≠ enc y := fun e => hxy (enc_inj x y e)
  let p : Fin S → Bool := fun u => decide (eval (enc x) (pt i u) = eval (enc y) (pt i u))
  have hpw : ((listFin S p).map (pt i)).Pairwise (· ≠ ·) := by
    rw [List.pairwise_map]
    exact (listFin_nodup S p).imp (fun h e => h (pt_inj i i _ _ e).2)
  have hag : ∀ b ∈ (listFin S p).map (pt i), eval (enc x) b = eval (enc y) b := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
    have := listFin_mem S p u hu
    simpa [p] using this
  have := agree_points nzd D (enc x) (enc y) (enc_len x) (enc_len y) hne _ hpw hag
  rw [List.length_map, listFin_length] at this
  show countFin S p ≤ D - 1
  omega

omit [DecidableEq F] in
/-- *(freeze)* for polynomial evaluation: `D` draws by distinct identities are compatible
    with at most one statement. -/
theorem rs_freeze
    (nzd : ∀ x y : F, x * y = 0 → x = 0 ∨ y = 0)
    (D : Nat) (enc : X → List F) (enc_len : ∀ x, (enc x).length = D)
    (enc_inj : ∀ x y, enc x = enc y → x = y)
    (pt : I → Fin S → F) (pt_inj : ∀ i j u v, pt i u = pt j v → i = j ∧ u = v) :
    ∀ w : List (Draw I X S), D ≤ w.length → (w.map (·.id)).Nodup →
      ∀ y y', (∀ d ∈ w, Agrees (fun i x u => eval (enc x) (pt i u)) y d) →
        (∀ d ∈ w, Agrees (fun i x u => eval (enc x) (pt i u)) y' d) → y = y' := by
  intro w hlen hnd y y' hy hy'
  apply enc_inj
  apply Classical.byContradiction
  intro hne
  have hpw : (w.map (fun d => pt d.id d.coin)).Pairwise (· ≠ ·) := by
    rw [List.pairwise_map]
    have : w.Pairwise (fun a b => a.id ≠ b.id) := List.pairwise_map.mp hnd
    exact this.imp (fun h e => h (pt_inj _ _ _ _ e).1)
  have hag : ∀ b ∈ w.map (fun d => pt d.id d.coin), eval (enc y) b = eval (enc y') b := by
    intro b hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
    exact (hy d hd).trans (hy' d hd).symm
  have := agree_points nzd D (enc y) (enc y') (enc_len y) (enc_len y') hne _ hpw hag
  rw [List.length_map] at this
  omega

/-- **Adaptive soundness of the private-evaluation-point construction.**

    Statements are encoded injectively as coefficient lists of length `D` over a commutative
    ring `F` without zero divisors (for instance a finite field).  Identity `i` with private
    coin `u` authenticates the evaluation at the point `pt i u`; all points are distinct.
    Then, against every valid deterministic adaptive adversary over `n` draws, the number of
    coin sequences that allow `k` compatible mismatches of a common claim is at most
    `choose n k * S^(n-(k-D)) * (D-1)^(k-D)`. -/
theorem rs_adaptive_soundness
    (nzd : ∀ x y : F, x * y = 0 → x = 0 ∨ y = 0)
    (D : Nat) (enc : X → List F) (enc_len : ∀ x, (enc x).length = D)
    (enc_inj : ∀ x y, enc x = enc y → x = y)
    (pt : I → Fin S → F) (pt_inj : ∀ i j u v, pt i u = pt j v → i = j ∧ u = v)
    (n k : Nat) (adv : Adv I X S) (valid : ∀ h, h.length < n → (adv h).1 ∉ h.map (·.id)) :
    cntU (fun i x u => eval (enc x) (pt i u)) adv n [] ((masks n k).map (fun bs => (bs, [])))
      ≤ choose n k * (S ^ (n - (k - D)) * (D - 1) ^ (k - D)) :=
  adaptive_soundness (fun i x u => eval (enc x) (pt i u)) D (D - 1) n k
    (rs_agree nzd D enc enc_len enc_inj pt pt_inj)
    (rs_freeze nzd D enc enc_len enc_inj pt pt_inj) adv valid

end RS

end ShortAttest
