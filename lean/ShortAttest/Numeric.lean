/-
  ShortAttest.Numeric — the two parameter sets of the paper, checked by the kernel.

  `choose` is defined by Pascal's rule, which the kernel cannot evaluate for large arguments
  in reasonable time.  `row n` builds row `n` of Pascal's triangle iteratively; `row_nth`
  proves it agrees with `choose`.  The numeric inequalities are then closed by `decide`.
-/
import ShortAttest.Poly

namespace ShortAttest

/-- Next row of Pascal's triangle. -/
def nextRow (r : List Nat) : List Nat := List.zipWith (· + ·) (0 :: r) (r ++ [0])

/-- Row `n` of Pascal's triangle. -/
def row : Nat → List Nat
  | 0 => [1]
  | n+1 => nextRow (row n)

/-- Entry `k` of a list of naturals, `0` past the end. -/
def nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k+1 => nth xs k

theorem nth_append_zero : ∀ (r : List Nat) (k : Nat), nth (r ++ [0]) k = nth r k := by
  intro r
  induction r with
  | nil => intro k; cases k <;> rfl
  | cons x r ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem nth_zipWith_add : ∀ (a b : List Nat) (k : Nat), a.length = b.length →
    nth (List.zipWith (· + ·) a b) k = nth a k + nth b k := by
  intro a
  induction a with
  | nil =>
    intro b k h
    cases b with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x a ih =>
    intro b k h
    cases b with
    | nil => simp at h
    | cons y b =>
      have h' : a.length = b.length := by simpa using h
      cases k with
      | zero => rfl
      | succ k => exact ih b k h'

theorem row_nth : ∀ n k, nth (row n) k = choose n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ n ih =>
    intro k
    have hlen : (0 :: row n).length = (row n ++ [0]).length := by simp
    show nth (List.zipWith (· + ·) (0 :: row n) (row n ++ [0])) k = choose (n+1) k
    rw [nth_zipWith_add _ _ k hlen, nth_append_zero]
    cases k with
    | zero =>
      show 0 + nth (row n) 0 = choose (n+1) 0
      rw [ih 0, choose_zero_right, choose_zero_right]
    | succ k =>
      show nth (row n) k + nth (row n) (k+1) = choose n k + choose n (k+1)
      rw [ih k, ih (k+1)]

set_option maxRecDepth 100000 in
theorem choose_125_32 : choose 125 32 = 618523425619392873709903437125 := by
  rw [← row_nth]; decide

set_option maxRecDepth 100000 in
theorem choose_94_17 : choose 94 17 = 2105674584108457986 := by
  rw [← row_nth]; decide

/-- Example A: `n = 125`, `k = 32`, `D = 11`, `a = D - 1 = 10`, `S = 2^16`.
    `choose n k * (a/S)^(k-D) < 2^(-167)`, cleared of fractions. -/
theorem exampleA_numeric : choose 125 32 * 10 ^ (32 - 11) * 2 ^ 167 < (2 ^ 16) ^ (32 - 11) := by
  rw [choose_125_32]; decide

/-- Example B: `n = 94`, `k = 17`, `D = 8`, `a = 7`, `S = 2^24`; bound below `2^(-129)`. -/
theorem exampleB_numeric : choose 94 17 * 7 ^ (17 - 8) * 2 ^ 129 < (2 ^ 24) ^ (17 - 8) := by
  rw [choose_94_17]; decide

set_option exponentiation.threshold 1024 in
/-- Example A to one decimal of the exponent: the bound is below `2^(-167.2)`, stated for
    fifth powers (`5 * 167.2 = 836`). -/
theorem exampleA_numeric_tenths :
    (choose 125 32 * 10 ^ (32 - 11)) ^ 5 * 2 ^ 836 < ((2 ^ 16) ^ (32 - 11)) ^ 5 := by
  rw [choose_125_32]; decide

set_option exponentiation.threshold 1024 in
/-- Example B to one decimal of the exponent: below `2^(-129.8)` (`5 * 129.8 = 649`). -/
theorem exampleB_numeric_tenths :
    (choose 94 17 * 7 ^ (17 - 8)) ^ 5 * 2 ^ 649 < ((2 ^ 24) ^ (17 - 8)) ^ 5 := by
  rw [choose_94_17]; decide

/-- Turn the counting bound into "probability `< 2^(-lam)`", cleared of fractions. -/
theorem clear_division (cnt C S a n e lam : Nat) (he : e ≤ n)
    (h : cnt ≤ C * (S ^ (n - e) * a ^ e)) (hnum : C * a ^ e * 2 ^ lam < S ^ e) (hS : 0 < S) :
    cnt * 2 ^ lam < S ^ n := by
  have e1 : S ^ e * S ^ (n - e) = S ^ n := by
    rw [← Nat.pow_add]; congr 1; omega
  calc cnt * 2 ^ lam
      ≤ C * (S ^ (n - e) * a ^ e) * 2 ^ lam := Nat.mul_le_mul_right _ h
    _ = C * a ^ e * 2 ^ lam * S ^ (n - e) := by
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ < S ^ e * S ^ (n - e) := Nat.mul_lt_mul_of_pos_right hnum (Nat.pow_pos hS)
    _ = S ^ n := e1

/-- `clear_division` for `p`-th powers: "probability `< 2^(-lam/p)`", cleared of fractions. -/
theorem clear_division_pow (cnt C S a n e lam p : Nat) (he : e ≤ n)
    (h : cnt ≤ C * (S ^ (n - e) * a ^ e)) (hnum : (C * a ^ e) ^ p * 2 ^ lam < (S ^ e) ^ p)
    (hS : 0 < S) :
    cnt ^ p * 2 ^ lam < (S ^ n) ^ p := by
  have e1 : S ^ e * S ^ (n - e) = S ^ n := by
    rw [← Nat.pow_add]; congr 1; omega
  have h1 : cnt ≤ C * a ^ e * S ^ (n - e) := by
    rw [Nat.mul_assoc, Nat.mul_comm (a ^ e)]; exact h
  have h2 : cnt ^ p ≤ (C * a ^ e) ^ p * (S ^ (n - e)) ^ p := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 p
  calc cnt ^ p * 2 ^ lam
      ≤ (C * a ^ e) ^ p * (S ^ (n - e)) ^ p * 2 ^ lam := Nat.mul_le_mul_right _ h2
    _ = (C * a ^ e) ^ p * 2 ^ lam * (S ^ (n - e)) ^ p := Nat.mul_right_comm _ _ _
    _ < (S ^ e) ^ p * (S ^ (n - e)) ^ p :=
        Nat.mul_lt_mul_of_pos_right hnum (Nat.pow_pos (Nat.pow_pos hS))
    _ = (S ^ n) ^ p := by rw [← Nat.mul_pow, e1]

section Corollaries

variable {I X Y : Type}

/-- **Example A, abstract code.**  For every code with `2^16` coins per identity that
    satisfies `agree` with `a = 10` and `freeze` with `D = 11`, and every valid adaptive
    adversary over 125 draws: fewer than a `2^(-167)` fraction of the `(2^16)^125` coin
    sequences allow 32 compatible mismatches of a common claim. -/
theorem exampleA [DecidableEq Y] (c : I → X → Fin (2 ^ 16) → Y)
    (agree : ∀ i x y, x ≠ y → countFin (2 ^ 16) (fun u => decide (c i x u = c i y u)) ≤ 10)
    (freeze : ∀ w : List (Draw I X (2 ^ 16)), 11 ≤ w.length → (w.map (·.id)).Nodup →
        ∀ y y', (∀ d ∈ w, Agrees c y d) → (∀ d ∈ w, Agrees c y' d) → y = y')
    (adv : Adv I X (2 ^ 16)) (valid : ∀ h, h.length < 125 → (adv h).1 ∉ h.map (·.id)) :
    cntU c adv 125 [] ((masks 125 32).map (fun bs => (bs, []))) * 2 ^ 167 < (2 ^ 16) ^ 125 :=
  clear_division _ (choose 125 32) (2 ^ 16) 10 125 (32 - 11) 167 (by decide)
    (adaptive_soundness c 11 10 125 32 agree freeze adv valid) exampleA_numeric (by decide)

/-- **Example B, abstract code** (94 identities, 17 mismatches, `2^24` coins, `2^(-129)`). -/
theorem exampleB [DecidableEq Y] (c : I → X → Fin (2 ^ 24) → Y)
    (agree : ∀ i x y, x ≠ y → countFin (2 ^ 24) (fun u => decide (c i x u = c i y u)) ≤ 7)
    (freeze : ∀ w : List (Draw I X (2 ^ 24)), 8 ≤ w.length → (w.map (·.id)).Nodup →
        ∀ y y', (∀ d ∈ w, Agrees c y d) → (∀ d ∈ w, Agrees c y' d) → y = y')
    (adv : Adv I X (2 ^ 24)) (valid : ∀ h, h.length < 94 → (adv h).1 ∉ h.map (·.id)) :
    cntU c adv 94 [] ((masks 94 17).map (fun bs => (bs, []))) * 2 ^ 129 < (2 ^ 24) ^ 94 :=
  clear_division _ (choose 94 17) (2 ^ 24) 7 94 (17 - 8) 129 (by decide)
    (adaptive_soundness c 8 7 94 17 agree freeze adv valid) exampleB_numeric (by decide)

end Corollaries

section RSCorollaries

open Lean Grind

variable {F I X : Type} [CommRing F] [DecidableEq F]

/-- **Example A for the polynomial construction, end to end.**  Statements are encoded as
    11 coefficients over a commutative ring without zero divisors; each of 125 identities owns
    `2^16` distinct evaluation points.  Then fewer than a `2^(-167)` fraction of the coin
    sequences allow 32 compatible mismatches of a common claim, for every valid adaptive
    adversary. -/
theorem exampleA_rs
    (nzd : ∀ x y : F, x * y = 0 → x = 0 ∨ y = 0)
    (enc : X → List F) (enc_len : ∀ x, (enc x).length = 11)
    (enc_inj : ∀ x y, enc x = enc y → x = y)
    (pt : I → Fin (2 ^ 16) → F) (pt_inj : ∀ i j u v, pt i u = pt j v → i = j ∧ u = v)
    (adv : Adv I X (2 ^ 16)) (valid : ∀ h, h.length < 125 → (adv h).1 ∉ h.map (·.id)) :
    cntU (fun i x u => eval (enc x) (pt i u)) adv 125 []
        ((masks 125 32).map (fun bs => (bs, []))) * 2 ^ 167 < (2 ^ 16) ^ 125 := by
  have h := rs_adaptive_soundness nzd 11 enc enc_len enc_inj pt pt_inj 125 32 adv valid
  have e : (11 : Nat) - 1 = 10 := rfl
  rw [e] at h
  exact clear_division _ (choose 125 32) (2 ^ 16) 10 125 (32 - 11) 167 (by decide)
    h exampleA_numeric (by decide)

/-- **Example B for the polynomial construction** (8 coefficients, `2^24` points each). -/
theorem exampleB_rs
    (nzd : ∀ x y : F, x * y = 0 → x = 0 ∨ y = 0)
    (enc : X → List F) (enc_len : ∀ x, (enc x).length = 8)
    (enc_inj : ∀ x y, enc x = enc y → x = y)
    (pt : I → Fin (2 ^ 24) → F) (pt_inj : ∀ i j u v, pt i u = pt j v → i = j ∧ u = v)
    (adv : Adv I X (2 ^ 24)) (valid : ∀ h, h.length < 94 → (adv h).1 ∉ h.map (·.id)) :
    cntU (fun i x u => eval (enc x) (pt i u)) adv 94 []
        ((masks 94 17).map (fun bs => (bs, []))) * 2 ^ 129 < (2 ^ 24) ^ 94 := by
  have h := rs_adaptive_soundness nzd 8 enc enc_len enc_inj pt pt_inj 94 17 adv valid
  have e : (8 : Nat) - 1 = 7 := rfl
  rw [e] at h
  exact clear_division _ (choose 94 17) (2 ^ 24) 7 94 (17 - 8) 129 (by decide)
    h exampleB_numeric (by decide)

/-- **Example A, as quoted in Table 1:** fewer than a `2^(-167.2)` fraction of the coin
    sequences, stated for fifth powers. -/
theorem exampleA_rs_tenths
    (nzd : ∀ x y : F, x * y = 0 → x = 0 ∨ y = 0)
    (enc : X → List F) (enc_len : ∀ x, (enc x).length = 11)
    (enc_inj : ∀ x y, enc x = enc y → x = y)
    (pt : I → Fin (2 ^ 16) → F) (pt_inj : ∀ i j u v, pt i u = pt j v → i = j ∧ u = v)
    (adv : Adv I X (2 ^ 16)) (valid : ∀ h, h.length < 125 → (adv h).1 ∉ h.map (·.id)) :
    (cntU (fun i x u => eval (enc x) (pt i u)) adv 125 []
        ((masks 125 32).map (fun bs => (bs, [])))) ^ 5 * 2 ^ 836 < ((2 ^ 16) ^ 125) ^ 5 := by
  have h := rs_adaptive_soundness nzd 11 enc enc_len enc_inj pt pt_inj 125 32 adv valid
  have e : (11 : Nat) - 1 = 10 := rfl
  rw [e] at h
  exact clear_division_pow _ (choose 125 32) (2 ^ 16) 10 125 (32 - 11) 836 5 (by decide)
    h exampleA_numeric_tenths (by decide)

/-- **Example B, as quoted in Table 1:** fewer than a `2^(-129.8)` fraction. -/
theorem exampleB_rs_tenths
    (nzd : ∀ x y : F, x * y = 0 → x = 0 ∨ y = 0)
    (enc : X → List F) (enc_len : ∀ x, (enc x).length = 8)
    (enc_inj : ∀ x y, enc x = enc y → x = y)
    (pt : I → Fin (2 ^ 24) → F) (pt_inj : ∀ i j u v, pt i u = pt j v → i = j ∧ u = v)
    (adv : Adv I X (2 ^ 24)) (valid : ∀ h, h.length < 94 → (adv h).1 ∉ h.map (·.id)) :
    (cntU (fun i x u => eval (enc x) (pt i u)) adv 94 []
        ((masks 94 17).map (fun bs => (bs, [])))) ^ 5 * 2 ^ 649 < ((2 ^ 24) ^ 94) ^ 5 := by
  have h := rs_adaptive_soundness nzd 8 enc enc_len enc_inj pt pt_inj 94 17 adv valid
  have e : (8 : Nat) - 1 = 7 := rfl
  rw [e] at h
  exact clear_division_pow _ (choose 94 17) (2 ^ 24) 7 94 (17 - 8) 649 5 (by decide)
    h exampleB_numeric_tenths (by decide)

end RSCorollaries

end ShortAttest
