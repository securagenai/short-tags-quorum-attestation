/-
  ShortAttest.Basic — finite sums over `Fin n` and lists of naturals.
  Lean 4 core only (no Mathlib, no Batteries).
-/
namespace ShortAttest

/-- Sum of `f` over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + sumFin n (fun i => f i.succ)

/-- Number of `i : Fin n` with `p i = true`. -/
def countFin (n : Nat) (p : Fin n → Bool) : Nat :=
  sumFin n (fun i => if p i then 1 else 0)

theorem sumFin_eq_zero {n : Nat} {f : Fin n → Nat} (h : ∀ i, f i = 0) :
    sumFin n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [h 0, ih (f := fun i => f i.succ) (fun i => h i.succ)]

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [sumFin]
    exact Nat.add_le_add (h 0) (ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ))

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem sumFin_le_mul {n : Nat} {f : Fin n → Nat} {B : Nat} (h : ∀ i, f i ≤ B) :
    sumFin n f ≤ n * B := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    have h0 := h 0
    have h1 := ih (f := fun i => f i.succ) (fun i => h i.succ)
    simp only [sumFin]
    rw [Nat.succ_mul]
    omega

/-- The constant function sums to `n * c`: there are exactly `n` coins. -/
theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, Nat.succ_mul]
    omega

/-- If `f` vanishes off the set `{i | p i}` and is bounded by `B` everywhere,
    its sum is at most `(#{i | p i}) * B`. -/
theorem sumFin_le_sparse {n : Nat} {f : Fin n → Nat} {p : Fin n → Bool} {B : Nat}
    (hz : ∀ i, p i = false → f i = 0) (hB : ∀ i, f i ≤ B) :
    sumFin n f ≤ countFin n p * B := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    have ih' : sumFin n (fun i => f i.succ)
        ≤ sumFin n (fun i => if p i.succ then 1 else 0) * B :=
      ih (f := fun i => f i.succ) (p := fun i => p i.succ)
        (fun i => hz i.succ) (fun i => hB i.succ)
    unfold countFin
    simp only [sumFin]
    cases hp : p 0 with
    | false =>
      rw [hz 0 hp]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih'
    | true =>
      have h0 := hB 0
      simp only [↓reduceIte]
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add h0 ih'

/-- Exchange a `Fin`-sum with a list sum. -/
theorem sumFin_listSum {α : Type} {n : Nat} (g : Fin n → α → Nat) (L : List α) :
    sumFin n (fun u => (L.map (g u)).sum)
      = (L.map (fun p => sumFin n (fun u => g u p))).sum := by
  induction L with
  | nil => simp [sumFin_eq_zero]
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sumFin_add (fun u => g u p) (fun u => (L.map (g u)).sum), ih]

theorem listSum_le_mul {α : Type} (f : α → Nat) (B : Nat) (L : List α)
    (h : ∀ x ∈ L, f x ≤ B) : (L.map f).sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := h x (List.mem_cons_self ..)
    have hL := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

theorem listSum_le_listSum {α : Type} (f g : α → Nat) (L : List α)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := h x (List.mem_cons_self ..)
    have hL := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons]
    omega

end ShortAttest
