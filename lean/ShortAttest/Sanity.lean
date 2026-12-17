/-
  ShortAttest.Sanity — the hypotheses are satisfiable and the bound is attained.

  Instance: lines over GF(7).  A statement `x : Fin 49` encodes the line
  `P_x(X) = b₀ + b₁·X` with `b₀ = x % 7`, `b₁ = x / 7`.  There are three identities; identity
  `i` owns the two evaluation points `2i` and `2i+1` (six distinct points of GF(7)), so each
  private coin is one bit.  Here `D = 2` (two points fix a line) and `a = 1`
  (two distinct lines meet in at most one point).

  With `n = k = 3` the theorem gives at most `choose 3 3 * 2^2 * 1 = 4` bad coin sequences
  out of `2^3 = 8`.  The adversary below reaches exactly 4.  So the theorem is not vacuous
  (its hypotheses hold for a concrete finite system) and is tight on this instance.
-/
import ShortAttest.Compute
import ShortAttest.Poly
import ShortAttest.Unique

namespace ShortAttest.Sanity

open ShortAttest

/-- Evaluate the line encoded by `x` at the point `p` of GF(7). -/
def ev (x : Fin 49) (p : Nat) : Fin 7 :=
  ⟨(x.val % 7 + (x.val / 7) * p) % 7, Nat.mod_lt _ (by decide)⟩

/-- The code: identity `i` with coin `u` evaluates at the point `2i + u`. -/
def code (i : Fin 3) (x : Fin 49) (u : Fin 2) : Fin 7 := ev x (2 * i.val + u.val)

set_option maxRecDepth 100000 in
/-- Two distinct lines agree on at most one of the two points of any identity. -/
theorem agree7 : ∀ (i : Fin 3) (x y : Fin 49), x ≠ y →
    countFin 2 (fun u => decide (code i x u = code i y u)) ≤ 1 := by
  decide

set_option maxRecDepth 100000 in
/-- Two points owned by different identities determine the line. -/
theorem two_points : ∀ (i j : Fin 3), i ≠ j → ∀ (u v : Fin 2) (y y' : Fin 49),
    code i y u = code i y' u → code j y v = code j y' v → y = y' := by
  decide

abbrev D7 := Draw (Fin 3) (Fin 49) 2

/-- `freeze` for this code with `D = 2`. -/
theorem freeze7 : ∀ w : List D7, 2 ≤ w.length → (w.map (·.id)).Nodup →
    ∀ y y', (∀ d ∈ w, Agrees code y d) → (∀ d ∈ w, Agrees code y' d) → y = y' := by
  intro w hl hn y y' hy hy'
  match w, hl, hn with
  | d1 :: d2 :: tl, _, hn =>
    have hne : d1.id ≠ d2.id := by
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hn
      exact fun e => hn.1 (Or.inl e)
    have m1 : d1 ∈ d1 :: d2 :: tl := List.mem_cons_self ..
    have m2 : d2 ∈ d1 :: d2 :: tl := List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have a1 : code d1.id y d1.coin = code d1.id y' d1.coin := (hy d1 m1).trans (hy' d1 m1).symm
    have a2 : code d2.id y d2.coin = code d2.id y' d2.coin := (hy d2 m2).trans (hy' d2 m2).symm
    exact two_points d1.id d2.id hne d1.coin d2.coin y y' a1 a2

/-- The line through `(p0, v0)` and `(p1, v1)`, found by search. -/
def lineThrough (p0 : Nat) (v0 : Fin 7) (p1 : Nat) (v1 : Fin 7) : Fin 49 :=
  ((List.finRange 49).find? (fun y => ev y p0 == v0 && ev y p1 == v1)).getD 0

/-- `y + (X - 4)`: a different line that meets `y` at the point 4 (identity 2, coin 0). -/
def shift (y : Fin 49) : Fin 49 :=
  ⟨(y.val % 7 + 3) % 7 + 7 * ((y.val / 7 + 1) % 7), by omega⟩

/-- First identity that has not drawn yet. -/
def freeId (h : List D7) : Fin 3 :=
  if (0 : Fin 3) ∉ h.map (·.id) then 0
  else if (1 : Fin 3) ∉ h.map (·.id) then 1 else 2

/-- The interpolation attack: two signers endorse the constant lines 0 and 1; the claim is
    the line through their two tags; the third signer endorses a line that meets the claim
    at one of its two points. -/
def attack : Adv (Fin 3) (Fin 49) 2 := fun h =>
  (freeId h,
    match h with
    | [] => 0
    | [_] => 1
    | d1 :: d0 :: _ =>
        shift (lineThrough (2 * d0.id.val + d0.coin.val) 0 (2 * d1.id.val + d1.coin.val) 1))

/-- The attack never reuses an identity during the three steps of the game. -/
theorem attack_valid : ∀ h : List D7, h.length < 3 → (attack h).1 ∉ h.map (·.id) := by
  intro h hl
  have key : ∀ (ids : List (Fin 3)), ids.length < 3 →
      (if (0 : Fin 3) ∉ ids then (0 : Fin 3) else if (1 : Fin 3) ∉ ids then 1 else 2) ∉ ids := by
    intro ids hlen
    match ids, hlen with
    | [], _ => simp
    | [a], _ => revert a; decide
    | [a, b], _ => revert a b; decide
    | _ :: _ :: _ :: _, hlen => simp at hlen; omega
  exact key (h.map (·.id)) (by simpa using hl)

/-- The single mask that marks all three draws. -/
def allMarked : List (List Bool × List D7) := (masks 3 3).map (fun bs => (bs, []))

set_option maxRecDepth 100000 in
/-- Executable count: the attack wins on exactly 4 of the 8 coin sequences. -/
theorem attack_count_exec : cntUB code (List.finRange 49) attack 3 [] allMarked = 4 := by
  decide

/-- The same count for the specification `cntU`. -/
theorem attack_count : cntU code attack 3 [] allMarked = 4 := by
  rw [cntU_eq_cntUB code (List.finRange 49) List.mem_finRange attack]
  exact attack_count_exec

/-- The theorem's bound for this instance is also 4 … -/
theorem bound_value : choose 3 3 * (2 ^ (3 - (3 - 2)) * 1 ^ (3 - 2)) = 4 := by decide

/-- … so `adaptive_soundness` is attained with equality: the bound is tight here, and its
    hypotheses (`agree7`, `freeze7`, `attack_valid`) hold for a concrete finite system. -/
theorem tight :
    cntU code attack 3 [] allMarked = choose 3 3 * (2 ^ (3 - (3 - 2)) * 1 ^ (3 - 2)) ∧
    cntU code attack 3 [] allMarked
      ≤ choose 3 3 * (2 ^ (3 - (3 - 2)) * 1 ^ (3 - 2)) :=
  ⟨attack_count.trans bound_value.symm,
   adaptive_soundness code 2 1 3 3 agree7 freeze7 attack attack_valid⟩

/-- For contrast: the count is strictly below the number of coin sequences `2^3 = 8`. -/
theorem below_total : cntU code attack 3 [] allMarked < 2 ^ 3 := by
  rw [attack_count]; decide

/-! ### The same instance as a Reed–Solomon code over `Fin 7`

`Fin 7` is a commutative ring in Lean core and has no zero divisors, so
`rs_adaptive_soundness` applies.  `code_eq` shows that the code used above is exactly the
polynomial evaluation code of that theorem. -/

def enc7 (x : Fin 49) : List (Fin 7) :=
  [⟨x.val % 7, Nat.mod_lt _ (by decide)⟩, ⟨x.val / 7, by omega⟩]

def pt7 (i : Fin 3) (u : Fin 2) : Fin 7 := ⟨2 * i.val + u.val, by omega⟩

theorem nzd7 : ∀ x y : Fin 7, x * y = 0 → x = 0 ∨ y = 0 := by decide

set_option maxRecDepth 100000 in
theorem enc7_inj : ∀ x y : Fin 49, enc7 x = enc7 y → x = y := by decide

theorem pt7_inj : ∀ (i j : Fin 3) (u v : Fin 2), pt7 i u = pt7 j v → i = j ∧ u = v := by decide

set_option maxRecDepth 100000 in
theorem code_eq : ∀ (i : Fin 3) (x : Fin 49) (u : Fin 2),
    code i x u = eval (enc7 x) (pt7 i u) := by decide

/-- `rs_adaptive_soundness` instantiated over GF(7): at most 4 of 8 coin sequences, for every
    valid adversary. -/
theorem rs_instance (adv : Adv (Fin 3) (Fin 49) 2)
    (valid : ∀ h, h.length < 3 → (adv h).1 ∉ h.map (·.id)) :
    cntU (fun i x u => eval (enc7 x) (pt7 i u)) adv 3 [] allMarked ≤ 4 := by
  have h := rs_adaptive_soundness nzd7 2 enc7 (fun _ => rfl) enc7_inj pt7 pt7_inj 3 3 adv valid
  have e : choose 3 3 * (2 ^ (3 - (3 - 2)) * (2 - 1) ^ (3 - 2)) = 4 := by decide
  rw [e] at h
  exact h

/-- And the interpolation attack meets that bound with equality. -/
theorem rs_instance_tight :
    cntU (fun i x u => eval (enc7 x) (pt7 i u)) attack 3 [] allMarked = 4 := by
  have hc : (fun i x u => eval (enc7 x) (pt7 i u)) = code := by
    funext i x u; exact (code_eq i x u).symm
  rw [hc]
  exact attack_count

/-! ### Uniqueness on the same instance

Three identities, no corruption, certificates of all three: the honest intersection is
`2·3 - 3 - 0 = 3 ≥ D = 2`, so `unique_claim` applies with `freeze7`. -/

theorem unique_instance (inC inC' : Fin 3 → Bool)
    (hC : ([0, 1, 2] : List (Fin 3)).countP inC = 3)
    (hC' : ([0, 1, 2] : List (Fin 3)).countP inC' = 3)
    (inp : Fin 3 → Fin 49) (coin : Fin 3 → Fin 2) (y y' : Fin 49)
    (acc : ∀ i ∈ ([0, 1, 2] : List (Fin 3)), inC i = true → false = false →
        code i y (coin i) = code i (inp i) (coin i))
    (acc' : ∀ i ∈ ([0, 1, 2] : List (Fin 3)), inC' i = true → false = false →
        code i y' (coin i) = code i (inp i) (coin i)) :
    y = y' :=
  unique_claim code 2 freeze7 [0, 1, 2] (by decide) inC inC' (fun _ => false) 3 0
    hC hC' (by decide) (by decide) inp coin y y' acc acc'

end ShortAttest.Sanity
