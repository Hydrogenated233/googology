import BoundedCopying.BoundedLayout
import BoundedCopying.BoundedHigh

/-! The source of each copied letter lies strictly earlier. The first
change after it is a decrease, including when one stage copies many
periods. All sufficiently late copies start beyond any fixed position. -/
namespace OrdinalAnalysis.Bounded
set_option autoImplicit false
variable {a b c i j k n x y z d : Nat} {u v : Stream} {A p q r s t : Word}

namespace Layout

variable (s : Layout d A u)

theorem abundant (i : Nat) : i ≤ s.atPos i := by
  induction i with
  | zero => omega
  | succ i ih => have := s.growth i; omega

theorem monotone (le : i ≤ j) : s.atPos i ≤ s.atPos j := by
  induction j, le using from_le with
  | base => exact Nat.le_refl _
  | succ j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (s.growth j))

theorem cover (a : Nat) (l : s.atPos 0 ≤ a) : ∃ i, s.atPos i ≤ a ∧ a < s.atPos (i + 1) := by
  have e : ∃ i, a < s.atPos (i + 1) := ⟨a, s.abundant (a + 1)⟩
  refine ⟨least e, ?_, least_spec e⟩
  generalize eq : least e = m
  cases m with
  | zero => exact l
  | succ m =>
    apply Classical.byContradiction
    intro w
    have le := least_le e (m := m) (by omega)
    omega

theorem info (i : Nat) :
    u (s.atPos i) ∈ A ∧ u (s.atPos i - s.len i) = u (s.atPos i) ∧
    (part u (s.atPos i - s.len i) (s.atPos i)).count (u (s.atPos i)) ≤ d ∧
    (∀ j, s.atPos i ≤ j → j < s.atPos (i + 1) → u j = u (j - s.len i)) ∧
    u (s.atPos (i + 1)) < u (s.atPos (i + 1) - s.len i) := by
  obtain ⟨x, y, ⟨z, a, _, head, cap, h⟩, low⟩ := s.region i
  have l := s.prior i
  have r := s.positive i
  have g := s.growth i
  have start : s.atPos i - s.len i < s.atPos i := by omega
  rw [front u start, List.head?_cons] at head
  have hz := Option.some.inj head
  rw [←List.append_assoc, ←join u (Nat.le_of_lt start) (Nat.le_of_lt g)] at h
  have back (j : Nat) (p : s.atPos i ≤ j) (q : j < s.atPos (i + 1)) : u j = u (j - s.len i) := by
    have e := h.getElem (i := j - s.atPos i) (by simp; omega)
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
       element, element, Nat.add_sub_of_le p,
       show s.atPos i - s.len i + (j - s.atPos i) = j - s.len i by omega] at e
    exact e
  have v : u (s.atPos i) = z := (back _ (Nat.le_refl _) g).trans hz
  have e := h.getElem (i := (part u (s.atPos i) (s.atPos (i + 1))).length) (by simp)
  rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_left (by simp; omega), element] at e
  simp only [Nat.sub_self, List.getElem_cons_zero, size] at e
  rw [show s.atPos i - s.len i + (s.atPos (i + 1) - s.atPos i) = s.atPos (i + 1) - s.len i by omega] at e
  exact ⟨v.symm ▸ a, hz.trans v.symm, by rw [v]; exact cap, back, by rw [e] at low; exact low⟩

theorem passes (B : Nat) : ∃ M, ∀ i ≥ M, B ≤ s.atPos i - s.len i := by
  have few (z : Nat) (_hz : z ∈ A) :
      ∃ N, ∀ i ≥ N, u (s.atPos i) = z → B ≤ s.atPos i - s.len i := by
    by_cases often : Often (fun k => u k = z)
    · obtain ⟨m, l, v⟩ := numerous often B d
      refine ⟨m, fun i hi e => ?_⟩
      apply Classical.byContradiction
      intro h
      have q := window u z (show s.atPos i - s.len i ≤ B by omega) l (Nat.le_trans hi (s.abundant i))
      have cap := (s.info i).2.2.1
      rw [e] at cap
      omega
    obtain ⟨m, l⟩ := bounded often
    exact ⟨m, fun i hi e => False.elim (l _ (Nat.le_trans hi (s.abundant i)) e)⟩
  obtain ⟨M, g⟩ := finite_union A
      (fun z i => u (s.atPos i) = z → B ≤ s.atPos i - s.len i) few
  exact ⟨M, fun i l => g i l _ (s.info i).1 rfl⟩

noncomputable def stage (a : Nat) : Nat :=
  if h : s.atPos 0 ≤ a then (s.cover a h).choose else 0

noncomputable def parent (a : Nat) : Nat := a - s.len (s.stage a)

theorem bounds (l : s.atPos 0 ≤ a) : s.atPos (s.stage a) ≤ a ∧ a < s.atPos (s.stage a + 1) := by
  rw [stage, dif_pos l]
  exact (s.cover a l).choose_spec

theorem tends (B : Nat) : ∃ N, ∀ a ≥ N, B ≤ s.parent a := by
  obtain ⟨M, p⟩ := s.passes B
  refine ⟨s.atPos 0 + s.atPos M, fun a h => ?_⟩
  obtain ⟨l, g⟩ := s.bounds (show s.atPos 0 ≤ a by omega)
  have m : M ≤ s.stage a := by
    apply Classical.byContradiction
    intro e
    have := s.monotone (i := s.stage a + 1) (j := M) (by omega)
    omega
  exact Nat.le_trans (p _ m) (Nat.sub_le_sub_right l _)

theorem above (a : Nat) (v : s.atPos 0 ≤ a) : s.parent a < a ∧ Greater u (s.parent a) a := by
  obtain ⟨l, h⟩ := s.bounds v
  have m := s.prior (s.stage a)
  have k := s.positive (s.stage a)
  obtain ⟨q, r⟩ := (s.info (s.stage a)).2.2.2
  unfold parent
  refine ⟨by omega, s.atPos (s.stage a + 1) - a, fun j hj => ?_, ?_⟩
  · rw [show a - s.len (s.stage a) + j = a + j - s.len (s.stage a) by omega]
    exact (q _ (by omega) (by omega)).symm
  rw [Nat.add_sub_of_le (Nat.le_of_lt h), show a - s.len (s.stage a) + (s.atPos (s.stage a + 1) - a) =
        s.atPos (s.stage a + 1) - s.len (s.stage a) by omega]
  exact r

theorem many (w : Layout d A u) : Often (High u) := plentiful w.parent w.tends w.above

end Layout

end OrdinalAnalysis.Bounded
