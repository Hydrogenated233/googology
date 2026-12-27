import BoundedCopying.BoundedIntervals
import BoundedCopying.BoundedAperiodic

/-! At a high position the copied period must grow without bound.
Its first symbol occurs at most d times in a full period. Thus some
active initial symbol disappears from the limiting stream. -/
namespace OrdinalAnalysis.Bounded
set_option autoImplicit false
variable {a b c i j k n x y z d : Nat} {u v : Stream} {A B p q r t : Word}

def Outside (A B : Word) (x : Nat) := x ∈ A ∧ x ∉ B
def Whole (B : Word) (d : Nat) (w : Word) := ∀ z ∈ B, d < w.count z

theorem agree_part (g : Agrees u v a n) : part u a (a + n) = part v 0 n := by
  apply List.ext_getElem
  · simp
  intro i li _
  rw [element, element, Nat.zero_add]
  exact g i (by simpa using li)

theorem large_block (d : Nat) (f : ∀ x ∈ B, Often (fun k => v k = x)) :
    ∃ m, Whole B d (part v 0 m) := by
  have hit (z : Nat) (l : z ∈ B) : ∃ M, ∀ n ≥ M, d < (part v 0 n).count z := by
    obtain ⟨M, r, h⟩ := numerous (f z l) 0 d
    exact ⟨M, fun n l => Nat.lt_of_lt_of_le h (window v z (Nat.le_refl _) r l)⟩
  obtain ⟨M, h⟩ := finite_union B (fun z n => d < (part v 0 n).count z) hit
  exact ⟨M, h M (Nat.le_refl _)⟩

theorem shorter {P : Nat → Bool} {x : Nat} (h : x ∈ A) (e : x ∉ A.filter P) :
    (A.filter P).length < A.length := by
  have neq : P x = false := by
    cases b : P x with
    | false => rfl
    | true => exact False.elim (e (List.mem_filter.mpr ⟨h, b⟩))
  simpa using (show ∃ y ∈ A, P y = false from ⟨x, h, neq⟩)

namespace Layout
variable (s : Layout d A u)

theorem slides (i : Nat) (l : s.atPos i ≤ j) (h : j ≤ s.atPos (i + 1)) :
    (part u (j - s.len i) j).count (u (s.atPos i)) ≤ d := by
  induction j, l using from_le with
  | base => exact (s.info i).2.2.1
  | succ j l ih =>
    have w := s.prior i
    have r := s.positive i
    have old := ih (by omega)
    rw [front u (show j - s.len i < j by omega)] at old
    rw [show j + 1 - s.len i = j - s.len i + 1 by omega, end_part u (by omega), List.count_append,
       (s.info i).2.2.2.1 _ l h]
    simpa [List.count_cons, Nat.add_comm] using old

theorem clear (s : Layout d A u) (conv : Converges u v) (m : Nat) :
    ∃ N, ∀ a ≥ N, High u a →
      s.atPos 0 ≤ a ∧ Agrees u v a m ∧ Agrees u v (s.parent a) m ∧
      a + m ≤ s.atPos (s.stage a + 1) ∧ m ≤ s.len (s.stage a) := by
  obtain ⟨M, diff⟩ := far s.many conv m
  obtain ⟨K, agree⟩ := conv m
  obtain ⟨L, left⟩ := s.tends (M + K)
  refine ⟨L + K + s.atPos 0, fun a h ha => ?_⟩
  have e : s.atPos 0 ≤ a := by omega
  obtain ⟨p, q⟩ := s.bounds e
  have r := s.prior (s.stage a)
  have pos := s.positive (s.stage a)
  have hp := (s.above a e).2.high ha
  have faraway := left a (by omega)
  have aa := agree a (by omega) ha
  have bb := agree _ (by omega) hp
  refine ⟨e, aa, bb, ?_, ?_⟩
  · apply Classical.byContradiction
    intro z
    have lt := (s.info (s.stage a)).2.2.2.2
    have b : s.atPos (s.stage a + 1) - a < m := by omega
    have pa := aa _ b
    have pb := bb _ b
    unfold parent at pb
    rw [Nat.add_sub_of_le (Nat.le_of_lt q)] at pa
    rw [show a - s.len (s.stage a) + (s.atPos (s.stage a + 1) - a) =
              s.atPos (s.stage a + 1) - s.len (s.stage a) by omega] at pb
    omega
  apply Classical.byContradiction
  intro z
  have no := diff _ (show M ≤ s.parent a by omega) hp _ pos (by omega)
  rw [show s.parent a + s.len (s.stage a) = a by
    unfold parent; omega] at no
  exact no ha

theorem missing (s : Layout d A u) (conv : Converges u v) {m : Nat}
    (whole : Whole B d (part v 0 m)) : Often (fun i => Outside A B (u i)) := by
  obtain ⟨N, c⟩ := s.clear conv m
  intro K
  obtain ⟨a, l, h⟩ := s.many (N + s.atPos K)
  obtain ⟨e, aa, _, space, wide⟩ := c a (by omega) h
  obtain ⟨p, _⟩ := s.bounds e
  have large : K ≤ s.atPos (s.stage a) := by
    apply Classical.byContradiction
    intro z
    have b := s.abundant (s.stage a)
    have q := s.monotone (i := s.stage a + 1) (j := K) (by omega)
    have high := (s.bounds e).2
    omega
  -- A long high block cannot contain d+1 of the current initial
  -- symbol, even if it straddles the seam between two copies.
  have low := s.slides (s.stage a) (show s.atPos (s.stage a) ≤ a + m by omega) space
  have k := window u (u (s.atPos (s.stage a))) (show a + m - s.len (s.stage a) ≤ a by omega)
    (Nat.le_add_right a m) (Nat.le_refl _)
  rw [agree_part aa] at k
  refine ⟨s.atPos (s.stage a), ?_, (s.info _).1, fun hb => ?_⟩
  · exact large
  exact Nat.not_lt_of_le (Nat.le_trans k low) (whole _ hb)

end Layout

end OrdinalAnalysis.Bounded
