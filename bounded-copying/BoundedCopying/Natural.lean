/-! Two elementary natural number lemmas used instead of an external dependency. -/

namespace OrdinalAnalysis.Bounded
set_option autoImplicit false

theorem hasLeast {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases s : ∃ m, m < n ∧ P m
    · obtain ⟨m, lt, hm⟩ := s
      exact ih m lt hm
    exact ⟨n, hn, fun m hm => Nat.le_of_not_lt (fun lt => s ⟨m, lt, hm⟩)⟩

noncomputable def least {P : Nat → Prop} (h : ∃ n, P n) : Nat :=
  (hasLeast h).choose

theorem least_spec {P : Nat → Prop} (h : ∃ n, P n) : P (least h) :=
  (hasLeast h).choose_spec.1

theorem least_le {P : Nat → Prop} (h : ∃ n, P n) {m : Nat} (hm : P m) : least h ≤ m :=
  (hasLeast h).choose_spec.2 m hm

@[elab_as_elim]
theorem from_le {n : Nat} {motive : (j : Nat) → n ≤ j → Prop} (j : Nat) (h : n ≤ j)
    (base : motive n (Nat.le_refl _))
    (succ : ∀ j (l : n ≤ j), motive j l → motive (j + 1) (Nat.le.step l)) : motive j h :=
  Nat.le.rec base (fun {_} => succ _) h

end OrdinalAnalysis.Bounded
