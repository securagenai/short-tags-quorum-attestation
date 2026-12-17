/-
  ShortAttest.Unique — two accepted certificates carry the same claim.

  Two certificates of `q` members out of a roster of `n` identities share at least `2q - n`
  members, of which at least `2q - n - f` are never corrupted.  An honest identity draws one
  tag per context, so it contributes the *same* tag to both certificates.  If the verifier
  accepts both claims, the two claims agree with all these common tags; when there are at
  least `D` of them, *(freeze)* forces the claims to be equal.

  This is a deterministic statement: it does not depend on the coins.
-/
import ShortAttest.Poly

namespace ShortAttest

theorem countP_inter {α : Type} (p p' : α → Bool) (l : List α) :
    l.countP p + l.countP p' ≤ l.length + l.countP (fun x => p x && p' x) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons, List.length_cons]
    cases hp : p x <;> cases hp' : p' x <;> simp <;> omega

theorem countP_split {α : Type} (p c : α → Bool) (l : List α) :
    l.countP p ≤ l.countP (fun x => p x && !c x) + l.countP c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons]
    cases hp : p x <;> cases hc : c x <;> simp <;> omega

/-- **Quorum intersection.**  Two sets of `q` members of a roster, with at most `f` corrupted
    members in the roster, have at least `2q - n - f` common uncorrupted members. -/
theorem honest_intersection {α : Type} (roster : List α) (inC inC' corrupt : α → Bool)
    (q f : Nat) (hC : roster.countP inC = q) (hC' : roster.countP inC' = q)
    (hf : roster.countP corrupt ≤ f) :
    2 * q ≤ roster.length + f
      + roster.countP (fun x => (inC x && inC' x) && !corrupt x) := by
  have h1 := countP_inter inC inC' roster
  have h2 := countP_split (fun x => inC x && inC' x) corrupt roster
  omega

section Unique

variable {I X Y : Type} {S : Nat}

/-- **Uniqueness of the accepted claim.**

    `roster` lists the identities without repetition.  Identity `i` drew the tag
    `(coin i, c i (inp i) (coin i))`; this is the tag it contributes wherever it is included
    and uncorrupted.  `inC`, `inC'` are two certificates with `q` members each, and at most
    `f` roster members are corrupted.  If the verifier accepts `y` on the first and `y'` on
    the second (stated here only for the uncorrupted members, which is all we need) and
    `D + n + f ≤ 2q`, then `y = y'`. -/
theorem unique_claim (c : I → X → Fin S → Y) (D : Nat)
    (freeze : ∀ w : List (Draw I X S), D ≤ w.length → (w.map (·.id)).Nodup →
        ∀ y y', (∀ d ∈ w, Agrees c y d) → (∀ d ∈ w, Agrees c y' d) → y = y')
    (roster : List I) (hnd : roster.Nodup)
    (inC inC' corrupt : I → Bool) (q f : Nat)
    (hC : roster.countP inC = q) (hC' : roster.countP inC' = q)
    (hf : roster.countP corrupt ≤ f)
    (hD : D + roster.length + f ≤ 2 * q)
    (inp : I → X) (coin : I → Fin S) (y y' : X)
    (acc : ∀ i ∈ roster, inC i = true → corrupt i = false →
        c i y (coin i) = c i (inp i) (coin i))
    (acc' : ∀ i ∈ roster, inC' i = true → corrupt i = false →
        c i y' (coin i) = c i (inp i) (coin i)) :
    y = y' := by
  let p : I → Bool := fun i => (inC i && inC' i) && !corrupt i
  let L : List I := roster.filter p
  let w : List (Draw I X S) := L.map (fun i => ⟨i, inp i, coin i⟩)
  have hint := honest_intersection roster inC inC' corrupt q f hC hC' hf
  have hLlen : L.length = roster.countP p := (List.countP_eq_length_filter).symm
  have hwlen : D ≤ w.length := by
    show D ≤ (L.map _).length
    rw [List.length_map, hLlen]
    show D ≤ roster.countP (fun i => (inC i && inC' i) && !corrupt i)
    omega
  have hwid : w.map (·.id) = L := by
    show (L.map _).map _ = L
    rw [List.map_map]
    exact List.map_id' L
  have hwnd : (w.map (·.id)).Nodup := by
    rw [hwid]
    exact hnd.sublist List.filter_sublist
  have hmem : ∀ d ∈ w, d.id ∈ roster ∧ inC d.id = true ∧ inC' d.id = true ∧
      corrupt d.id = false ∧ d.inp = inp d.id ∧ d.coin = coin d.id := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    have hi' := List.mem_filter.mp hi
    have hp : ((inC i && inC' i) && !corrupt i) = true := hi'.2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact ⟨hi'.1, hp.1.1, hp.1.2, hp.2, rfl, rfl⟩
  apply freeze w hwlen hwnd y y'
  · intro d hd
    obtain ⟨h1, h2, _, h4, h5, h6⟩ := hmem d hd
    show c d.id y d.coin = c d.id d.inp d.coin
    rw [h5, h6]
    exact acc d.id h1 h2 h4
  · intro d hd
    obtain ⟨h1, _, h3, h4, h5, h6⟩ := hmem d hd
    show c d.id y' d.coin = c d.id d.inp d.coin
    rw [h5, h6]
    exact acc' d.id h1 h3 h4

end Unique

section RSUnique

open Lean Grind

variable {F I X : Type} [CommRing F] {S : Nat}

/-- **Uniqueness for the polynomial construction**: if `D + n + f ≤ 2q`, two accepted
    certificates carry the same claim. -/
theorem rs_unique_claim
    (nzd : ∀ x y : F, x * y = 0 → x = 0 ∨ y = 0)
    (D : Nat) (enc : X → List F) (enc_len : ∀ x, (enc x).length = D)
    (enc_inj : ∀ x y, enc x = enc y → x = y)
    (pt : I → Fin S → F) (pt_inj : ∀ i j u v, pt i u = pt j v → i = j ∧ u = v)
    (roster : List I) (hnd : roster.Nodup)
    (inC inC' corrupt : I → Bool) (q f : Nat)
    (hC : roster.countP inC = q) (hC' : roster.countP inC' = q)
    (hf : roster.countP corrupt ≤ f)
    (hD : D + roster.length + f ≤ 2 * q)
    (inp : I → X) (coin : I → Fin S) (y y' : X)
    (acc : ∀ i ∈ roster, inC i = true → corrupt i = false →
        eval (enc y) (pt i (coin i)) = eval (enc (inp i)) (pt i (coin i)))
    (acc' : ∀ i ∈ roster, inC' i = true → corrupt i = false →
        eval (enc y') (pt i (coin i)) = eval (enc (inp i)) (pt i (coin i))) :
    y = y' :=
  unique_claim (fun i x u => eval (enc x) (pt i u)) D
    (rs_freeze nzd D enc enc_len enc_inj pt pt_inj)
    roster hnd inC inC' corrupt q f hC hC' hf hD inp coin y y' acc acc'

/-- Example A (`n = 125`, `f = 31`, `q = 94`, `D = 11`): the arithmetic condition holds,
    since the honest intersection `2q - n - f = 32` is at least `D`. -/
theorem exampleA_unique_condition : 11 + 125 + 31 ≤ 2 * 94 := by decide

/-- Example B (`n = 94`, `f = 31`, `q = 63`, `D = 8`): the condition fails; the honest
    intersection is a single identity. -/
theorem exampleB_unique_condition_fails : ¬ (8 + 94 + 31 ≤ 2 * 63) := by decide

end RSUnique

end ShortAttest
