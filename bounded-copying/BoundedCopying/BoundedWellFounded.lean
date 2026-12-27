import BoundedCopying.BoundedForest
import BoundedCopying.BoundedSim

/-!
Well - foundedness for arbitrary fixed bounds and finite sets of
possible initial letters. No restriction on other letters or on the
growth of the number of copies. The induction is on the number of
possible initial letters, never on the length of the word being expanded.
-/
namespace OrdinalAnalysis.Bounded
set_option autoImplicit false
variable {a b c i j k n x y z d : Nat} {u v : Stream} {A B p q r t : Word}

theorem smaller (s : Layout d A u) :
    ∃ B : Word, B.length < A.length ∧ ¬ WellFounded (Move d B) := by
  obtain ⟨v, conv⟩ := compact s.many
  obtain ⟨B, h, ⟨f⟩⟩ := fence_for s conv
  obtain ⟨N, late⟩ := s.clear conv f.m
  refine ⟨B, h, fun wf => ?_⟩
  refine infinite_forest (n := N) wf.transGen f.image s.parent s.many s.tends ?_ (f.escape conv)
  intro a l high
  obtain ⟨e, ag, _, space, _⟩ := late a l high
  obtain ⟨k, g⟩ := s.above a e
  exact ⟨g.high high, k, s.compare_parent f e ag space⟩

/-- The bounded-copying theorem for finite sets of eligible initial letters. -/
theorem wellFounded (d : Nat) (A : Word) : WellFounded (Move d A) := by
  induction eq : A.length using Nat.strongRecOn generalizing A with
  | ind n ih =>
    constructor
    intro s
    apply Classical.byContradiction
    intro h
    obtain ⟨_, ⟨t⟩⟩ := layout_of_tip (bad_tip h)
    obtain ⟨B, k, b⟩ := smaller t
    exact b (ih B.length (by omega) B rfl)

end OrdinalAnalysis.Bounded
