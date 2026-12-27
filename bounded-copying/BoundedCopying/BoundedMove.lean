import BoundedCopying.BoundedWords

/-!
An enlarged relation. The copy may stop anywhere, the final symbol may
be lowered, and any proper prefix may be taken. The set A restricts
only the initial symbols of the duplicated intervals.
-/
namespace OrdinalAnalysis.Bounded
set_option autoImplicit false
variable {a b c i j k n x y z d : Nat} {u v : Stream} {A p q r s t : Word}

def Patch (d : Nat) (A : Word) (x : Nat) (b r : Word) : Prop :=
  ∃ z ∈ A, z < x ∧ b.head? = some z ∧ b.count z ≤ d ∧ r <+: b ++ r

theorem restrict {b w : Word} (h : Patch d A x b w) (v : r <+: w) : Patch d A x b r := by
  obtain ⟨z, a, l, e, c, f⟩ := h
  refine ⟨z, a, l, e, c, List.prefix_iff_getElem.mpr ⟨by simp, ?_⟩⟩
  intro i hi
  have g : b ++ r <+: b ++ w := by
    obtain ⟨q, rfl⟩ := v
    exact ⟨q, List.append_assoc _ _ _⟩
  rw [v.getElem hi, f.getElem, ←g.getElem (by simp; omega : i < (b ++ r).length)]

inductive Move (d : Nat) (A : Word) : Word → Word → Prop where
  | cut {p q : Word} {x : Nat} : p <+: q → Move d A p (q ++ [x])
  | small {p : Word} {x y : Nat} : y < x → Move d A (p ++ [y]) (p ++ [x])
  | grow {p b r : Word} {x : Nat} : Patch d A x b r → Move d A (p ++ b ++ r) (p ++ b ++ [x])

abbrev Good (d : Nat) (A p : Word) := Acc (Move d A) p

theorem prefix_good (h : Good d A s) (l : p <+: s) : Good d A p := by
  obtain ⟨w, rfl⟩ := l
  induction w generalizing p with
  | nil => simpa using h
  | cons x t ih =>
    have g := ih (p := p ++ [x]) (by simpa using h)
    exact g.inv (.cut (List.prefix_refl p))

structure Tip (d : Nat) (A : Word) where
  stem : Word
  last : Nat
  safe : Good d A stem
  bad : ¬ Good d A (stem ++ [last])
  earlier : ∀ y < last, Good d A (stem ++ [y])

theorem minimal_tip (h : Good d A p) (w : ¬ Good d A (p ++ [x])) :
    ∃ r : Tip d A, r.stem = p ∧ r.last ≤ x := by
  classical
  have ex : ∃ y, ¬ Good d A (p ++ [y]) := ⟨x, w⟩
  have early (z : Nat) (l : z < least ex) : Good d A (p ++ [z]) :=
    Classical.byContradiction (fun t => Nat.not_le_of_lt l (least_le ex t))
  exact ⟨⟨p, least ex, h, least_spec ex, early⟩, rfl, least_le ex w⟩

theorem boundary (h : Good d A p) (w : ¬ Good d A (p ++ r)) :
    ∃ q y, q ++ [y] <+: r ∧ Good d A (p ++ q) ∧ ¬ Good d A (p ++ q ++ [y]) := by
  induction r generalizing p with
  | nil => simp [h] at w
  | cons z r ih =>
    by_cases e : Good d A (p ++ [z])
    · obtain ⟨q, y, v, u, g⟩ := ih e (by simpa using w)
      refine ⟨z::q, y, ?_, by simpa using u, by simpa using g⟩
      obtain ⟨t, rfl⟩ := v
      exact ⟨t, rfl⟩
    exact ⟨[], z, ⟨r, rfl⟩, by simpa, by simpa⟩

theorem bad_tip (h : ¬ Good d A p) : Nonempty (Tip d A) := by
  have e : Good d A [] := by
    constructor
    intro q v
    generalize eq : ([] : Word) = t at v
    cases v <;> simp at eq
  obtain ⟨q, y, _, g, b⟩ := boundary (r := p) e (by simpa)
  exact ⟨(minimal_tip g b).choose⟩

def Follows (r t : Tip d A) :=
  ∃ p b q y, r.stem = p ++ b ∧ t.stem = r.stem ++ q ∧ 0 < q.length ∧
      t.last ≤ y ∧ Patch d A r.last b (q ++ [y])

theorem growing_bad (r : Tip d A) :
    ∃ p b w, r.stem = p ++ b ∧ Patch d A r.last b w ∧ ¬ Good d A (r.stem ++ w) := by
  have e : ∃ s, Move d A s (r.stem ++ [r.last]) ∧ ¬ Good d A s := by
    apply Classical.byContradiction
    intro z
    apply r.bad
    exact Acc.intro _ (fun s q => Classical.byContradiction (fun w => z ⟨s, q, w⟩))
  obtain ⟨s, rel, h⟩ := e
  generalize eq : r.stem ++ [r.last] = t at rel
  cases rel with
  | @cut p q x v =>
    have len : r.stem.length = q.length := by
      have := congrArg List.length eq
      simpa using this
    obtain ⟨rfl1, _⟩ := List.append_inj eq len
    exact False.elim (h (prefix_good r.safe (by rw [rfl1]; exact v)))
  | @small p x y l =>
    have len : r.stem.length = p.length := by
      have := congrArg List.length eq
      simp at this
      exact this
    obtain ⟨e, f⟩ := List.append_inj eq len
    simp at f
    exact False.elim (h (by rw [←e]; exact r.earlier y (by omega)))
  | @grow p b w x v =>
    have len : r.stem.length = (p ++ b).length := by
      have := congrArg List.length eq
      simp at this ⊢
      omega
    obtain ⟨e, f⟩ := List.append_inj eq len
    simp at f
    exact ⟨p, b, w, e, by rw [f]; exact v, by rw [e]; exact h⟩

theorem continuing (r : Tip d A) : ∃ t : Tip d A, Follows r t := by
  obtain ⟨p, b, w, e, c, g⟩ := growing_bad r
  obtain ⟨q, y, l, z, h⟩ := boundary r.safe g
  obtain ⟨t, eq, lt⟩ := minimal_tip z h
  have m := restrict c l
  refine ⟨t, p, b, q, y, e, eq, ?_, lt, m⟩
  cases q with
  | cons => simp
  | nil =>
    obtain ⟨v, _, s, a, _, j⟩ := m
    obtain ⟨u, hu⟩ := j
    cases b with
    | nil => contradiction
    | cons k b =>
      simp at a hu
      have low : y < r.last := by omega
      exact False.elim (h (by simpa using r.earlier y low))

end OrdinalAnalysis.Bounded
