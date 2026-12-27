import BoundedCopying.BoundedWords

/-! A finitely branching forest. No infinite set of late vertices may
be closed under predecessors if their images decrease weakly along
edges in a well - founded relation and each fixed image disappears. -/
namespace OrdinalAnalysis.Bounded
set_option autoImplicit false
variable {a b c i j k n x y z d : Nat} {u v : Stream} {A p q r s t : Word}

inductive Goes (R : Nat → Nat → Prop) : Nat → Nat → Prop where
  | single (i : Nat) : Goes R i i
  | next {i k n : Nat} : R k i → Goes R k n → Goes R i n

variable {R : Nat → Nat → Prop} {S : Nat → Prop}

theorem Goes.push (r : Goes R i j) (e : R k j) : Goes R i k := by
  induction r with
  | single => exact .next e (.single _)
  | next q _ ih => exact .next q (ih e)

theorem finite_cone (h : Acc R i) (bnd : ∀ i, ∃ B, ∀ k, R k i → k < B) :
    ¬ Often (Goes R i) := by
  induction h with
  | intro i _ ih =>
    obtain ⟨B, b⟩ := bnd i
    intro large
    have big : Often (fun n => ∃ k ∈ List.range B, R k i ∧ Goes R k n) := by
      intro N
      obtain ⟨n, hn, r⟩ := large (N + i + 1)
      refine ⟨n, by omega, ?_⟩
      cases r with
      | single => omega
      | next q l => exact ⟨_, List.mem_range.mpr (b _ q), q, l⟩
    obtain ⟨k, _, g⟩ := often_in (List.range B) (fun k n => R k i ∧ Goes R k n) big
    obtain ⟨_, _, e, _⟩ := g 0
    apply ih k e
    intro M
    obtain ⟨n, hn, _, l⟩ := g M
    exact ⟨n, hn, l⟩

theorem finite_forest (h : WellFounded R) (bnd : ∀ i, ∃ B, ∀ k, R k i → k < B)
    (roots : ∀ k ≥ n, S k → ∃ i < k, S i ∧ R k i) : ¬ Often S := by
  have anchored (k : Nat) (sk : S k) : ∃ i ∈ List.range n, Goes R i k := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases e : k < n
      · exact ⟨k, List.mem_range.mpr e, .single k⟩
      obtain ⟨j, l, sj, r⟩ := roots k (by omega) sk
      obtain ⟨i, w, a⟩ := ih j l sj
      exact ⟨i, w, a.push r⟩
  intro inf
  have u : Often (fun k => ∃ i ∈ List.range n, Goes R i k) := by
    intro B
    obtain ⟨k, lk, sk⟩ := inf B
    exact ⟨k, lk, anchored k sk⟩
  obtain ⟨i, _, l⟩ := often_in (List.range n) (Goes R) u
  exact finite_cone (h.apply i) bnd l

def Pull (E : Word → Word → Prop) (f : Nat → Word) (P : Nat → Nat) (S : Nat → Prop)
    (j i : Nat) := S j ∧ P j = i ∧ i < j ∧ (f j = f i ∨ E (f j) (f i))

theorem pull_wf {E : Word → Word → Prop} (h : WellFounded E)
    (f : Nat → Word) (P : Nat → Nat)
    (esc : ∀ w, ∃ B, ∀ j ≥ B, S j → f j ≠ w) : WellFounded (Pull E f P S) := by
  constructor
  intro i
  have lift (w : Word) (ac : Acc E w) : ∀ j, f j = w → Acc (Pull E f P S) j := by
    induction ac with
    | intro w _ ih =>
      obtain ⟨B, b⟩ := esc w
      have each (m : Nat) : ∀ j, f j = w → B - j ≤ m → Acc (Pull E f P S) j := by
        induction m using Nat.strongRecOn with
        | ind m rec =>
          intro j hj mj
          constructor
          rintro k ⟨sk, _, l, u⟩
          rw [hj] at u
          rcases u with eq | strict
          · have small : k < B := by
              apply Classical.byContradiction
              intro no
              exact b k (by omega) sk eq
            exact rec (B - k) (by omega) k eq (Nat.le_refl _)
          exact ih _ strict k rfl
      exact fun j e => each B j e (by omega)
  exact lift (f i) (h.apply _) i rfl

theorem infinite_forest {E : Word → Word → Prop} (h : WellFounded E) (f : Nat → Word)
    (P : Nat → Nat) (inf : Often S) (tends : ∀ B, ∃ N, ∀ j ≥ N, B ≤ P j)
    (after : ∀ j ≥ n, S j → S (P j) ∧ P j < j ∧ (f j = f (P j) ∨ E (f j) (f (P j))))
    (esc : ∀ w, ∃ B, ∀ j ≥ B, S j → f j ≠ w) : False := by
  refine finite_forest (n := n) (pull_wf h f P esc) ?_ ?_ inf
  · intro i
    obtain ⟨M, b⟩ := tends (i + 1)
    refine ⟨M, fun j e => ?_⟩
    apply Classical.byContradiction
    intro bad
    have a := b j (by omega)
    rw [e.2.1] at a
    omega
  intro j l sj
  obtain ⟨s, q, r⟩ := after j l sj
  exact ⟨_, q, s, sj, rfl, q, r⟩

end OrdinalAnalysis.Bounded
