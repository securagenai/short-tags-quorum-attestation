/-
  ShortAttest.Counting — why `k = q - f - L + 1` mismatches are forced.

  A certificate is a list of `q` contributions.  Each one is from a corrupted identity,
  or from an honest identity that endorsed the claim, or from an honest identity that
  endorsed something else (`bad`).  If at most `f` are corrupted and fewer than `L`
  honestly endorsed the claim, then at least `q - f - L + 1` are bad.
  (`f + L ≤ q` is the standing assumption `L ≤ q - f` of the model; without it the
  truncated subtraction would make the statement false.)
-/
namespace ShortAttest

theorem length_le_countP3 {α : Type} (p₁ p₂ p₃ : α → Bool) (l : List α)
    (cover : ∀ x ∈ l, p₁ x = true ∨ p₂ x = true ∨ p₃ x = true) :
    l.length ≤ l.countP p₁ + l.countP p₂ + l.countP p₃ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hl := ih (fun y hy => cover y (List.mem_cons_of_mem _ hy))
    have hx := cover x (List.mem_cons_self ..)
    simp only [List.length_cons, List.countP_cons]
    rcases hx with h | h | h <;> simp only [h, ↓reduceIte] <;> split <;> split <;> omega

/-- **Discrepancy count.** -/
theorem discrepancy_count {α : Type} (corrupt support bad : α → Bool) (cert : List α)
    (q f L : Nat) (hv : f + L ≤ q) (hq : cert.length = q) (hf : cert.countP corrupt ≤ f)
    (hL : cert.countP support < L)
    (cover : ∀ x ∈ cert, corrupt x = true ∨ support x = true ∨ bad x = true) :
    q - f - L + 1 ≤ cert.countP bad := by
  have := length_le_countP3 corrupt support bad cert cover
  omega

end ShortAttest
