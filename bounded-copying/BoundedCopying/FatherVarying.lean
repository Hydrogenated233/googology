import BoundedCopying.FatherDisplays
import BoundedCopying.BoundedScope

/-!
A bounded choice of degrees at each step is harmless. Always using
the first predecessor (degree one more than the current length)
already fails on the binary alphabet in the value - minus - one display.
-/
namespace OrdinalAnalysis.Father
open Bounded (Move exampleWord)
set_option autoImplicit false

def Mixed (D : Nat) (t s : Seq) := ∃ d, 0 < d ∧ d ≤ D ∧ Edge d t s

theorem mixed_wellFounded (D : Nat) : WellFounded (Mixed D) := by
  constructor
  intro s
  suffices ∀ t : Seq, t ⊆ s → Acc (Move D s) t → Acc (Mixed D) t from
    this s (fun _ h => h) ((Bounded.wellFounded D s).apply s)
  intro t h a
  induction a with
  | intro p _ ih =>
    constructor
    rintro y ⟨d, pos, le, e⟩
    obtain ⟨v, k⟩ := fits_move pos h e
    refine ih y ?_ k
    cases v with
    | cut u => exact .cut u
    | small l => exact .small l
    | grow patch =>
      obtain ⟨z, m, l, head, count, per⟩ := patch
      exact .grow ⟨z, m, l, head, Nat.le_trans count le, per⟩

def Earliest (t s : Seq) := Edge (s.length + 1) t s

theorem doubled (n : Nat) :
    step ((exampleWord n).length + 1) (exampleWord n) 2 =
      some (exampleWord (n + 1) ++ List.replicate n 0) := by
  let b : Seq := [0, 1] ++ List.replicate n 0
  have c : start ((exampleWord n).length + 1) 0 b = 0 := by
    simp [start, b, locate, exampleWord]
    omega
  have a : exampleWord (n + 1) ++ List.replicate n 0 = b ++ b := by
    simp [exampleWord, b, List.replicate_succ', List.append_assoc]
  rw [a]
  change step _ (b ++ [0 + 1]) 2 = _
  simp [step, List.dropLast_append_of_ne_nil, c, copies]

theorem varying_not_wellFounded : ¬ WellFounded Earliest := by
  have impossible (s : Seq) (a : Acc Earliest s) :
      ∀ n k, s ≠ exampleWord n ++ List.replicate k 0 := by
    induction a with
    | intro s _ ih =>
      rintro n k rfl
      cases k with
      | zero =>
        simp only [List.replicate_zero, List.append_nil] at ih
        exact ih _ ⟨2, doubled n⟩ (n + 1) n rfl
      | succ k =>
        rw [List.replicate_succ', ←List.append_assoc] at ih
        exact ih _ ⟨0, zero_step _ _⟩ n k rfl
  exact fun h => impossible _ (h.apply (exampleWord 0)) 0 0 (by simp)

namespace MainDisplay

/-- Original display, including Limit and arbitrary nonnegative words. -/
def MixedAll (D : Nat) (t s : Option Seq) := ∃ d, 0 < d ∧ d ≤ D ∧ All d t s

theorem mixed_total (D : Nat) : WellFounded (MixedAll D) := by
  have finite (s : Seq) : Acc (MixedAll D) (some s) := by
    have a := (mixed_wellFounded D).apply s
    induction a with
    | intro s _ ih =>
      constructor
      rintro (_ | q) ⟨d, pos, le, e⟩
      · contradiction
      exact ih q ⟨d, pos, le, included e⟩
  constructor
  rintro (_ | s)
  · constructor
    rintro (_ | q) ⟨_, _, _, e⟩
    · contradiction
    exact finite q
  exact finite s

def EarliestRaw (t s : Seq) := RawEdge (s.length + 1) t s

theorem varying_raw_not_wellFounded : ¬ WellFounded EarliestRaw := by
  intro h
  apply varying_not_wellFounded
  constructor
  intro s
  have lift (u : Seq) (a : Acc EarliestRaw u) :
      ∀ p : Seq, u = p.map Nat.succ → Acc Earliest p := by
    induction a with
    | intro u _ ih =>
      rintro p rfl
      constructor
      rintro t ⟨k, e⟩
      apply ih (t.map Nat.succ) _ t rfl
      refine ⟨k, ?_⟩
      rw [List.length_map, raw_shift, e]
      rfl
  exact lift _ (h.apply _) s rfl

end MainDisplay

end OrdinalAnalysis.Father
