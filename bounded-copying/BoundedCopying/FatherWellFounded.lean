import BoundedCopying.Father
import BoundedCopying.BoundedWellFounded

/-!
Embedding the two n - FSS expansion relations into bounded copying.
The proof does not assume a canonical input or any cofinality property.
-/
namespace OrdinalAnalysis.Father
open Bounded (Move)
set_option autoImplicit false

variable {d x z k i : Nat} {s p t b A : Seq}

theorem located (d z : Nat) (p : Seq) :
    p.drop (locate d z p) = [] ∨
    ((p.drop (locate d z p)).head? = some z ∧
      (p.drop (locate d z p)).count z ≤ d) := by
  induction p with
  | nil => simp
  | cons v p ih =>
    rw [locate]
    split
    · rename_i h
      obtain ⟨rfl, lt⟩ := h
      right
      simp
      omega
    simpa using ih

theorem last_below (z : Nat) (p : Seq) (e : p.any (· ≤ z)) :
    ∃ y ≤ z, (p.drop (fallback z p)).head? = some y ∧
      (p.drop (fallback z p)).count y = 1 := by
  induction p using reverseInduction with
  | nil => simp at e
  | append_singleton p x ih =>
    by_cases h : x ≤ z
    · have eq : fallback z (p ++ [x]) = p.length := by simp [fallback, List.findIdx_cons, h]
      exact ⟨x, h, by simp [eq]⟩
    have eq : fallback z (p ++ [x]) = fallback z p := by
      simp [fallback, List.findIdx_cons, h]
    obtain ⟨y, l, head, c⟩ := ih (by simpa [h] using e)
    have small : fallback z p ≤ p.length := Nat.sub_le _ _
    have ne : x ≠ y := by omega
    rw [eq, List.drop_append_of_le_length small]
    refine ⟨y, l, ?_, by simp [ne, c]⟩
    cases u : p.drop (fallback z p) with
    | nil => rw [u] at head; contradiction
    | cons v t => rw [u] at head; exact head

theorem duplicate (d : Nat) (pos : 0 < d) (z : Nat) (p : Seq) :
    let b := p.drop (start d z p)
    b = [] ∨ ∃ y ≤ z, b.head? = some y ∧ b.count y ≤ d := by
  simp only [start]
  split
  · rcases located d z p with e | ⟨h, c⟩
    · exact .inl e
    exact .inr ⟨z, (Nat.le_refl _), h, c⟩
  split
  · rename_i e
    obtain ⟨y, l, h, c⟩ := last_below z p e
    exact .inr ⟨y, l, h, by omega⟩
  left; simp

theorem period_prefix (b : Seq) (k : Nat) : copies b k <+: b ++ copies b k := by
  have eq : b ++ copies b k = copies b k ++ b := by
    have e := copies_add b 1 k
    rw [Nat.add_comm 1 k, copies_succ b k] at e
    simpa [copies] using e.symm
  rw [eq]
  exact List.prefix_append _ _

theorem subcopies (h : b ⊆ A) (k : Nat) : copies b k ⊆ A := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    intro x e
    rw [copies_succ] at e
    exact (List.mem_append.mp e).elim (@ih x) (@h x)

theorem fits_move (pos : 0 < d) (h : s ⊆ A) (e : Edge d t s) :
    Move d A t s ∧ t ⊆ A := by
  obtain ⟨k, e⟩ := e
  cases s using reverseInduction with
  | nil => contradiction
  | append_singleton p x =>
    have sub : p ⊆ A := fun _ l => h (List.mem_append.mpr (.inl l))
    cases x with
    | zero =>
      by_cases z : k = 0
      · rw [z, zero_step] at e
        cases e
        exact ⟨.cut (List.prefix_refl _), sub⟩
      simp [step, z] at e
    | succ x =>
      let i := start d x p
      let b := p.drop i
      let q := p.take i
      have eq : p = q ++ b := (List.take_append_drop _ _).symm
      have out : t = q ++ copies b k := by
        simp [step, List.dropLast_append_of_ne_nil] at e
        exact e.symm
      have qb : q ⊆ A := fun _ l => sub (List.mem_of_mem_take l)
      have bs : b ⊆ A := fun _ l => sub (List.mem_of_mem_drop l)
      rw [out, eq]
      constructor
      · cases k with
        | zero => rw [copies, List.append_nil]; exact .cut (List.prefix_append _ _)
        | succ k =>
          have per : copies b (k + 1) = b ++ copies b k := by
            simpa [copies, Nat.add_comm] using copies_add b 1 k
          rw [per, ←List.append_assoc]
          rcases duplicate d pos x p with none | ⟨y, l, e, c⟩
          · have nb : b = [] := none
            rw [nb]
            have emp : ∀ r, copies [] r = [] := by
              intro r
              induction r with
              | zero => rfl
              | succ r ih => rw [copies_succ, ih]; rfl
            rw [emp, List.append_nil]
            exact .cut (List.prefix_refl _)
          have inc : y ∈ b := List.mem_of_mem_head? e
          exact .grow ⟨y, bs inc, by omega, e, c, period_prefix b k⟩
      intro y ymem
      exact (List.mem_append.mp ymem).elim (@qb y) (fun m => subcopies bs k m)

theorem accessible (pos : 0 < d) (s : Seq) : Acc (Edge d) s := by
  suffices ∀ t : Seq, t ⊆ s → Acc (Move d s) t → Acc (Edge d) t from
    this s (fun _ h => h) ((Bounded.wellFounded d s).apply s)
  intro t h a
  induction a with
  | intro p _ ih =>
    constructor
    intro y e
    obtain ⟨v, k⟩ := fits_move pos h e
    exact ih y v k

theorem wellFounded (pos : 0 < d) : WellFounded (Edge d) := ⟨accessible pos⟩

theorem all_top (pos : 0 < d) : WellFounded (Top.Step d) := by
  have finite (s : Seq) : Acc (Top.Step d) (some s) := by
    have a := accessible pos s
    induction a with
    | intro p _ ih =>
      constructor
      rintro (_ | q) e
      · contradiction
      exact ih q e
  constructor
  rintro (_ | p)
  · constructor
    rintro (_ | q) e
    · contradiction
    exact finite _
  exact finite _

namespace MainDisplay

-- In the literal input display both 0 and 1 remove one letter.
-- The case ending in 1 is a subrelation of the preceding system
-- because its index 1 always deletes exactly one letter.
def raw (d : Nat) (s : Seq) (k : Nat) : Option Seq :=
  if s.getLast? = some 1 then (if k = 0 then some s.dropLast else none)
  else step d s k

def RawEdge (d : Nat) (t s : Seq) := ∃ k, raw d s k = some t

def All (d : Nat) : Option Seq → Option Seq → Prop
  | some t, some s => RawEdge d t s
  | some t, none => ∃ k, t = (List.range k).map Nat.succ
  | none, _ => False

theorem included (e : RawEdge d t s) : Edge d t s := by
  obtain ⟨k, r⟩ := e
  unfold raw at r
  split at r
  · split at r
    · cases r
      cases s using reverseInduction with
      | nil => contradiction
      | append_singleton p x =>
        rw [List.dropLast_append_of_ne_nil (by simp)]
        simpa using parent d x p
    contradiction
  exact ⟨k, r⟩

theorem finite (pos : 0 < d) (s : Seq) : Acc (All d) (some s) := by
  have h := accessible pos s
  induction h with
  | intro p _ ih =>
    constructor
    rintro (_ | q) e
    · contradiction
    exact ih q (included e)

/-- Well-foundedness in the original display, including the external top. -/
theorem total (pos : 0 < d) : WellFounded (All d) := by
  constructor
  rintro (_ | p)
  · constructor
    rintro (_ | q) e
    · contradiction
    exact finite pos _
  exact finite pos _

end MainDisplay

end OrdinalAnalysis.Father
