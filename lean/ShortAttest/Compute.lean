/-
  ShortAttest.Compute — an executable twin of the counting functions.

  `cntU` uses classical logic for the leaf event (`∃ y, …` over an arbitrary statement type).
  When the statements are enumerated by a list `allX`, the same count is computable.
  `cntU_eq_cntUB` proves the two agree, so small instances can be evaluated by the kernel.
-/
import ShortAttest.Union

namespace ShortAttest

section Compute

variable {I X Y : Type} {S : Nat} [DecidableEq X] [DecidableEq Y]

def misB (c : I → X → Fin S → Y) (y : X) (d : Draw I X S) : Bool :=
  decide (d.inp ≠ y) && decide (c d.id y d.coin = c d.id d.inp d.coin)

def goodB (c : I → X → Fin S → Y) (allX : List X) (w : List (Draw I X S)) : Bool :=
  allX.any (fun y => w.all (misB c y))

theorem misB_iff (c : I → X → Fin S → Y) (y : X) (d : Draw I X S) :
    misB c y d = true ↔ Mis c y d := by
  simp [misB, Mis, Agrees]

theorem goodB_iff (c : I → X → Fin S → Y) (allX : List X) (complete : ∀ y, y ∈ allX)
    (w : List (Draw I X S)) : goodB c allX w = true ↔ Good c w := by
  unfold goodB Good
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, _, hy⟩
    rw [List.all_eq_true] at hy
    exact ⟨y, fun d hd => (misB_iff c y d).mp (hy d hd)⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, complete y, ?_⟩
    rw [List.all_eq_true]
    exact fun d hd => (misB_iff c y d).mpr (hy d hd)

/-- Executable version of `cntU`. -/
def cntUB (c : I → X → Fin S → Y) (allX : List X) (adv : Adv I X S) :
    Nat → List (Draw I X S) → List (List Bool × List (Draw I X S)) → Nat
  | 0, _, ps => if ps.any (fun p => goodB c allX p.2) then 1 else 0
  | t+1, h, ps =>
      sumFin S (fun u =>
        cntUB c allX adv t (nextDraw adv h u :: h) (ps.map (upd (nextDraw adv h u))))

theorem cntU_eq_cntUB (c : I → X → Fin S → Y) (allX : List X) (complete : ∀ y, y ∈ allX)
    (adv : Adv I X S) :
    ∀ (t : Nat) (h : List (Draw I X S)) (ps : List (List Bool × List (Draw I X S))),
      cntU c adv t h ps = cntUB c allX adv t h ps := by
  intro t
  induction t with
  | zero =>
    intro h ps
    simp only [cntU, cntUB]
    have key : (∃ p ∈ ps, Good c p.2) ↔ ps.any (fun p => goodB c allX p.2) = true := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨p, hp, hg⟩
        exact ⟨p, hp, (goodB_iff c allX complete p.2).mpr hg⟩
      · rintro ⟨p, hp, hg⟩
        exact ⟨p, hp, (goodB_iff c allX complete p.2).mp hg⟩
    by_cases hex : ∃ p ∈ ps, Good c p.2
    · rw [ite_eq_left hex, ite_eq_left (key.mp hex)]
    · rw [ite_eq_right hex, ite_eq_right (fun hb => hex (key.mpr hb))]
  | succ t ih =>
    intro h ps
    simp only [cntU, cntUB]
    congr 1
    funext u
    exact ih _ _

end Compute

end ShortAttest
