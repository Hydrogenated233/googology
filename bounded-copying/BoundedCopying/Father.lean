import BoundedCopying.BoundedWords

/-!
n - FSS in the nonnegative value - minus - one display. A nonempty word ending
in 0 has just one edge (index 0). Positive final letters allow all
indices. For the original display, see MainDisplay in FatherWellFounded.
-/
namespace OrdinalAnalysis.Father
set_option autoImplicit false

abbrev Seq := Bounded.Word

def copies (b : Seq) : Nat → Seq
  | 0 => []
  | k + 1 => copies b k ++ b

/-- The first match with fewer than d later matches, or the length if absent. -/
def locate (d z : Nat) : Seq → Nat
  | [] => 0
  | v :: t =>
    if v = z ∧ t.count z < d then 0 else locate d z t + 1

/-- Used only when at least one letter is at most z. -/
def fallback (z : Nat) (p : Seq) : Nat :=
  p.length - (p.reverse.findIdx (· ≤ z) + 1)

/-- The length encodes that there is no eligible root. -/
def start (d z : Nat) (p : Seq) : Nat :=
  if z ∈ p then locate d z p
  else if p.any (· ≤ z) then fallback z p else p.length

def step (d : Nat) (s : Seq) (k : Nat) : Option Seq := do
  let x ← s.getLast?
  let p := s.dropLast
  if x = 0 then
    if k = 0 then return p else none
  else
    let i := start d (x - 1) p
    return p.take i ++ copies (p.drop i) k

/-- Edges are written with the child first, as required by WellFounded. -/
def Edge (d : Nat) (t s : Seq) : Prop := ∃ k, step d s k = some t

theorem copies_succ (b : Seq) (k : Nat) : copies b (k + 1) = copies b k ++ b := rfl

theorem copies_add (b : Seq) (i j : Nat) : copies b (i + j) = copies b i ++ copies b j := by
  induction j with
  | zero => simp [copies]
  | succ j ih => rw [←Nat.add_assoc, copies_succ, copies_succ b j, ih, List.append_assoc]

theorem zero_step (d : Nat) (p : Seq) :
    step d (p ++ [0]) 0 = some p := by simp [step, List.dropLast_append_of_ne_nil]

theorem first (d x : Nat) (p : Seq) : step d (p ++ [x + 1]) 1 = some p := by
  simp [step, copies, List.dropLast_append_of_ne_nil]

theorem parent (d x : Nat) (p : Seq) : Edge d p (p ++ [x]) := by
  cases x with
  | zero => exact ⟨0, zero_step _ _⟩
  | succ x => exact ⟨1, first _ _ _⟩

namespace Top

def Step (d : Nat) : Option Seq → Option Seq → Prop
  | some t, some s => Edge d t s
  | some t, none => ∃ k, t = List.range k
  | none, _ => False

end Top

/-- Induction from the right, used to reason about the final letter. -/
@[elab_as_elim]
theorem reverseInduction {motive : Seq → Prop} (p : Seq)
    (nil : motive []) (append_singleton : ∀ q x, motive q → motive (q ++ [x])) :
    motive p := by
  suffices ∀ q : Seq, motive q.reverse by simpa using this p.reverse
  intro q
  induction q with
  | nil => exact nil
  | cons x q ih => simpa using append_singleton q.reverse x ih

end OrdinalAnalysis.Father
